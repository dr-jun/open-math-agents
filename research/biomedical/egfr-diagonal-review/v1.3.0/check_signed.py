"""Compare signed partial-order extensions with independent full-grid witnesses for Example 6."""
from collections import Counter
from itertools import product, permutations

states = list(product(range(3), repeat=3))
u = [(2,1,1),(0,0,2),(2,0,0),(2,0,1)]
design = u + [(2,0,2)]
given = (0,2,0,0)


def comparable(a,b,sig):
    return all(v*(a[i]-b[i])<=0 for i,v in sig)


def systems(points):
    masks=[frozenset((i,v) for i,v in enumerate(s) if v) for s in product((-1,0,1), repeat=3)]
    return sorted([(s,[(i,j) for i,j in permutations(range(len(points)),2)
                      if comparable(points[i],points[j],s)]) for s in masks],key=lambda e:len(e[0]))


def minsets(systems,values):
    keep=[]
    for s,comparisons in systems:
        if not any(t<=s for t in keep) and all(values[i]<=values[j] for i,j in comparisons):
            keep.append(s)
    return keep


def direction(i,before,after):
    return {(i,1)} if after>before else {(i,-1)} if after<before else set()


def chain_rule(values):
    a,b,c,d,e = values
    if not min(c,e)<=d<=max(c,e):
        return []
    return [frozenset(direction(0,b,e)|direction(1,d,a)|direction(2,c,e))]


def certify_extension(sig,values):
    # Extend by taking the greatest observed output below each grid point, or 0.
    table=[max((y for p,y in zip(design,values) if comparable(p,q,sig)),default=0) for q in states]
    assert all(table[states.index(p)]==y for p,y in zip(design,values))
    for n,(x,y,z) in enumerate(states):
        for i in range(3):
            if states[n][i]==2: continue
            dest=list(states[n]);dest[i]+=1
            v=table[states.index(tuple(dest))]-table[n]
            if (i,1) in sig: assert v>=0
            elif (i,-1) in sig: assert v<=0
            else: assert v==0


def main():
    summary=Counter()
    constraints=systems(design)
    for t in product(range(3),repeat=5):
        actual=minsets(constraints,t)
        assert actual==chain_rule(t)
        summary[len(actual)]+=1
        if actual: certify_extension(actual[0],t)
        else:
            a,b,c,d,e=t
            revised=(a,b,c,sorted((c,d,e))[1],e)
            assert revised!=t and len(minsets(constraints,revised))==1
    assert summary=={0:90,1:153}
    assert set(minsets(systems(u),given))=={frozenset({(0,-1)}),frozenset({(2,1)})}
    candidates=[]
    for p in states:
        if p in u:continue
        m=systems(u+[p])
        if all(len(minsets(m,given+(v,)))==1 for v in range(3)):candidates.append(p)
    assert candidates==[(0,0,0),(0,0,1),(2,0,2)]
    print("243 output tables: 153 unique signed models at the level of minimal inputs, 90 incompatible.")
    print("For the 153, all 27 grid states checked against a monotone extension. All 90 admit a one-label middle-state repair.")
    print("Fixed four labels: 23 candidate additions tested, universal resolving additions 000, 001, 202.")


if __name__=='__main__':
    main()
