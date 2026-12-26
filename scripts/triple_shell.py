"""Enlarge the centred triples without changing the target kernel inequalities.

All triples include the fixed site and two other sites. The extra condition
selects only proposals. The resulting rows still use Triad.ready, checked
in Lean and independent of which lattice symmetries generated the list.
"""
from itertools import combinations
from scripts import triad, moments as m


def extend(shape, mode):
    ops = list(triad.features(*shape))
    seen = set(ops)
    sites = sorted(set.union(*(m.orbit(p) for p in m.ball(2))))
    for pair in combinations(sites, 2):
        if m.root in pair:
            continue
        points = (m.root,) + pair
        ds = sorted(m.dist(x,y) for x,y in combinations(points,2))
        rung = any(x[:2]==y[:2] for x,y in combinations(points,2))
        options = {
            "face": ds == [2,2,2],
            "rung": rung and ds == [1,2,3],
            "plane": ds == [1,2,3] and all(x[2] == 0 for x in pair),
            "cross": ds == [1,2,3] and any(x[2] for x in pair) and not rung,
        }
        if any(options[label] for label in mode.split("+")):
            for a in points:
                b,c = sorted(p for p in points if p != a)
                if (a,b,c) not in seen:
                    ops.append((a,b,c))
                    seen.add((a,b,c))
    return ops


if __name__ == "__main__":
    import argparse
    from pathlib import Path
    from scripts import reach
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("node",type=int)
    p.add_argument("mode",help="one or more of face, plane, rung, cross joined by +")
    p.add_argument("--check",type=int,help="only screen on a grid of this order")
    p.add_argument("--shape",nargs=3,type=int,default=(3,2,2))
    p.add_argument("--out",type=Path)
    q = p.parse_args()
    ops = extend(q.shape,q.mode)
    print("features",q.mode,len(ops),[len(v) for v in triad.bases(ops)])
    if q.check:
        from scripts import dual as dl, station as st, angular as ang
        m.radial_pts = reach.paths
        dl.R = ang.R = st.R = 96 * 2**43
        st.trial = (lambda _: (52416435,23059368)) if q.node>1000 else reach.field_trial
        patch = triad.Patch(q.node>1000,q.shape)
        patch.ops = ops
        ans = ang.model(q.node,n=q.check,orders=(2,-1,9),third=11,
                        patch=patch,sharp=True)
        print("provisional",q.node,q.mode,ans.x[ans.pk],ans.H)
        raise SystemExit(0)
    original = triad.features
    triad.features = lambda *s: iter(ops)
    high = q.node > 1000
    try:
        w,text = reach.run((q.node,not high,(52416435,23059368) if high else None,
                           "prime","slab" if high else "flat",True,True,True,
                           tuple(q.shape)))
    finally:
        triad.features = original
    if q.out:
        q.out.mkdir(parents=True,exist_ok=True)
        name=("SlabW" if high else "FlatW")+str(q.node)
        args=f"scripts/triple_shell.py {q.node} {q.mode} --shape " + " ".join(map(str,q.shape))
        import re
        text=re.sub(r"scripts/reach\.py .+?\. Each finite",args+". Each finite",text)
        with (q.out/(name+".lean")).open("x") as t:
            t.write(text)
