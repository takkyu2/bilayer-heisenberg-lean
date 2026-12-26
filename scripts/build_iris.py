"""Bound memory in a fresh checkout by passing only a few tables per Lake call."""
from __future__ import annotations
import argparse
import os
from pathlib import Path
import resource
import subprocess
import time

DATA=Path('Bilayer/Iris')
BASE=Path('Single/XXZ/Atlas')


def stages(side):
    src = DATA / side
    for mode in ('Modes','Band','By','Form','Full'):
        def tag(path):
            for v in ('By','Band','Modes','Form','Full'):
                if v in path.stem:
                    return v
            raise ValueError(path)
        yield mode, sorted(f for f in src.glob('*.lean') if tag(f)==mode)


def budget(path):
    key = path.stem
    if 'By' in key:
        n=(BASE/path.name).stat().st_size
        if n>380000:return 31
        if n>235000:return 27
        if n>165000:return 15
        if n>100000:return 13
        if n>50000:return 10
        return 8
    if key.endswith('Form') or key=='Full':
        return 15
    return 5


def groups(side,jobs,gib,stageset):
    for mode,files in stages(side):
        if mode not in stageset:continue
        def size(f):
            return (BASE/f.name).stat().st_size if mode=='By' else f.stat().st_size
        files.sort(key=lambda p:(-budget(p),-size(p),p.name))
        batch=[]; need=0; heavy=0
        for f in files:
            b=budget(f)
            if b>gib:raise ValueError(f'{f.name} requests {b} GiB')
            # At most two tables of 16 GiB or more, even if more CPUs are free.
            if batch and (len(batch)>=jobs or need+b>gib or (b>=16 and heavy==2)):
                yield batch,need
                batch=[]; need=0; heavy=0
            batch.append('.'.join(f.with_suffix('').parts))
            need+=b
            heavy+=b>=16
        if batch:yield batch,need


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--jobs',type=int,default=6)
    p.add_argument('--gib',type=int,default=73)
    p.add_argument('--stage',default='Modes,Band,By,Form,Full')
    p.add_argument('--side',choices=['Left','Right','Both'],default='Both')
    p.add_argument('--start',type=int,default=1)
    p.add_argument('--stop',type=int)
    p.add_argument('--plan',action='store_true')
    q=p.parse_args()
    assert q.jobs>0 and q.gib>0 and q.start>0
    for side in (['Left','Right'] if q.side=='Both' else [q.side]):
        work=list(groups(side,q.jobs,q.gib,q.stage.split(',')))
        assert work
        print(side,'groups',len(work),'targets',sum(len(g) for g,b in work),flush=True)
        for i,(g,b) in enumerate(work,1):
            if i<q.start or (q.stop and i>q.stop):continue
            print(f'{side} {i}/{len(work)} {b} GiB',*g,flush=True)
            if q.plan:continue
            t=time.monotonic()
            env=dict(os.environ,LEAN_NUM_THREADS=str(min(q.jobs,len(g))))
            subprocess.run(['lake','build',*g],env=env,check=True)
            print('elapsed %.1f s cumulative peak child RSS %.1f MiB'%(
                time.monotonic()-t,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/1024),flush=True)


if __name__=='__main__': main()
