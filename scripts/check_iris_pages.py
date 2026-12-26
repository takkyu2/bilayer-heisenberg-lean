"""Inspect the generated endpoint tables before the kernel balance checks.
This optional calculation does not validate the operator identities. It counts
uncompressed summands to select peak-memory pilots, and separately checks
ordinary integer coefficients before the radix encoding. Lean verifies every
entry and the full expression trees, including the Gram multiplicities.
"""
from pathlib import Path
from scripts.iris import parse
import re

root = Path('Bilayer/Iris')
width = 512


def check(tag, side, last):
    text = Path('Bilayer/Duplex/Receipt.lean').read_text()
    eq = 'endPage' if last else 'startPage'
    body = text.split('def '+eq+' ',1)[1].split('theorem ',1)[0]
    signs = {key:int(c) for c,key in re.findall(r'Atlas\.times \((-?\d+)\) (\w+)',body)}
    slots = re.findall(r'\(slot (\d+) (\d+) (\d+)\)',body)
    print(tag,len(signs),'terms,',len(slots),'constants')
    assert len(signs)==(9 if last else 3) and len(slots)==(3 if last else 2)
    coef = [0]*(width*width)
    size = [0]*width
    count = [0]*width
    cached = [0]*width

    def add(i,v):
        coef[i] += v
        size[i//width] += abs(v)
        count[i//width] += 1

    def blocks(src,name,factor,shift=0):
        data = parse(re.sub(r"(OutData)Sub(\d+)",r"\1P\2_0",src),name+'Data')
        offsets = parse(src,name+'Head')
        bias = int(src.split(name+'Data i) 18)) (Int.ofNat ')[1].split(')')[0])
        assert offsets[0]==0 and offsets[width-shift]<=len(data)
        for k in range(width-shift):
            assert offsets[k]<=offsets[k+1]
            for j in range(offsets[k],offsets[k+1]):
                v = data[j]
                ix = v&262143
                assert ix//width==k
                add(ix+shift*width, factor*((v>>18)-bias))
                if name.endswith('Out') and 199 <= k+shift <= 201:
                    cached[k+shift] += 1

    for xyz in slots:
        k,i,c = map(int,xyz)
        add(width*k+i,c)
    for j,b in enumerate('pqrstu' if last else 'p'):
        path = root/'Trace'/f'Basis{j}.lean'
        blocks(path.read_text(),f'basis{j}',signs[b])
    for path in (root/'Station').glob('Rows*.lean'):
        blocks(path.read_text(),path.stem+('R' if last else 'L'),signs['z'])
    # The two orders of a pair of different regions contribute equally.
    # Use this multiplicity instead of parsing the tree of joins in each Form.
    for group in ([side,'Mix'] if last else [side]):
        for path in (root/group).glob('*By*.lean'):
            x,y = re.match(r'^\w+Band(\d+)By(\d+)$',path.stem).groups()
            factor = signs['a' if group!= 'Mix' else 'b']*(1 if x==y else 2)
            blocks(path.read_text(),path.stem+'Out',factor,199 if group!='Mix' else 0)
    for i in range(0,width*width,8192):
        src = (root/tag/f'Pack{i}.lean').read_text()
        if f'entry{i}Key' not in src:
            assert f'entry{i} (_ : ℕ) : ℤ := 0' in src
            for k in range(i//width,(i+8192)//width):
                count[k] += width
            continue
        bias = int(src.split(f'entry{i}Key i)) (Int.ofNat ')[1].split(')')[0])
        values = parse(src,f'entry{i}Key')
        assert len(values)==8192
        for j,x in enumerate(values):
            add(i+j,x-bias)
    print('nonzero',sum(x!=0 for x in coef),'max page cost',max(size),'at',size.index(max(size)))
    remaining = [x-y for x,y in zip(count,cached)]
    peaks = [(sum(remaining[k:k+8]),k) for k in range(0,width,8)]
    print('max raw entries',max(count), 'at',count.index(max(count)))
    print('cached entries',cached[199:202])
    print('largest remaining page',max(remaining),'at',remaining.index(max(remaining)))
    print('largest remaining block',max(peaks)[0],'at',max(peaks)[1])
    assert not any(coef), next((i,x) for i,x in enumerate(coef) if x!=0)
    assert max(size) < 2**128


if __name__=='__main__':
    check("Start","Left",False)
    check("End","Right",True)
