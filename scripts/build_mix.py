"""Order the two-sheet Gram proofs by size, including the mixed catalog.

Mix is independent of Left and Right after the common dependencies.
Limit simultaneous large panels even if the job count permits more.
"""
from pathlib import Path
import argparse
import os
import resource
import subprocess
import time

BASE=Path("Bilayer/Iris/Mix")


def stage(path):
    for v in ("By","Band","Modes","Form","Full"):
        if v in path.stem:return v
    return "Base"


def peak(path):
    kind=stage(path)
    if kind=="By":
        n=path.stat().st_size
        if n>380000:return 34
        if n>265000:return 28
        if n>200000:return 23
        if n>135000:return 15
        if n>80000:return 13
        return 10
    if kind in ["Form","Full"]:return 12
    return 6


def groups(args):
    for mode in args.stage.split(","):
        files=[p for p in BASE.glob("*.lean") if stage(p)==mode]
        if not files:raise ValueError(mode)
        files.sort(key=lambda p:(-peak(p),-p.stat().st_size,p.name))
        used=0
        big=0
        batch=[]
        for path in files:
            cost=peak(path)
            if cost>args.gib:
                raise ValueError(f"need at least {cost} GiB for {path}")
            if batch and (used+cost>args.gib or len(batch)>=args.jobs or
                          (cost>=16 and big>=args.large)):
                yield batch,used
                used=0
                big=0
                batch=[]
            used+=cost
            big+=int(cost>=16)
            batch.append(".".join(path.with_suffix("").parts))
        if batch:yield batch,used


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--jobs",type=int,default=6)
    ap.add_argument("--large",type=int,choices=(1,2),default=2)
    ap.add_argument("--gib",type=int,default=73)
    ap.add_argument("--stage",default="Base,Modes,Band,By,Form,Full")
    ap.add_argument("--start",type=int,default=1)
    ap.add_argument("--stop",type=int)
    ap.add_argument("--plan",action="store_true")
    args=ap.parse_args()
    assert min(args.gib,args.jobs,args.start)>0
    work=list(groups(args))
    print("Mix groups",len(work),"targets",sum(len(g) for g,b in work),flush=True)
    for i,(g,b) in enumerate(work,1):
        if i<args.start or (args.stop and i>args.stop):continue
        print(f"Mix {i}/{len(work)} {b} GiB",*g,flush=True)
        if args.plan:continue
        t=time.monotonic()
        env=dict(os.environ,LEAN_NUM_THREADS=str(len(g)))
        subprocess.run(["lake","build",*g],env=env,check=True)
        print("elapsed %.1f s cumulative peak child RSS %.1f MiB"%(
            time.monotonic()-t,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/1024),flush=True)


if __name__=="__main__": main()
