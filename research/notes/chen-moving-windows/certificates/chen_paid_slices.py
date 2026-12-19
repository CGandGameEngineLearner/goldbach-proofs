"""Directed debit for suppressing positive marks slightly before f0 vanishes."""
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict
import numpy as np
from ml_pointwise_mean import cell_curves


def debit(data, mesh, c, cut, grid, *, row_levels=None, assigned=None):
    # Match exactly the left endpoint used in free_credit on its own grid.
    assert mesh % grid == 0 and grid % 1000 == 0
    edges = [v*(mesh//1000) for v in data['edges']]
    rows = defaultdict(list)
    for m,j,w in data["weights"]:
        if w<=0:
            continue
        z = F(data['edges'][j],1000)
        local_cut = cut if row_levels is None else row_levels.get((tuple(m),j),cut)
        left = max(sum(edges[i] for i in m), -(-(local_cut-2*z)*grid//1)*(mesh//grid))
        right = min(sum(edges[i+1] for i in m), -(-(c-2*z)*mesh//1))
        if left >= right:
            continue
        assert m and (c-F(left,mesh))/z <= 4
        rows[tuple(m)].append((j,w,z,int(left),int(right)))
    needed = {p for m in rows for r in range(1,len(m)+1) for p in combinations(m,r)}
    previous = {}
    result = 0
    for r in range(1,max(map(len,needed),default=0)+1):
        current = {}
        for m in sorted(p for p in needed if len(p)==r):
            start = sum(edges[i] for i in m)
            t = np.arange(start,sum(edges[i+1] for i in m),dtype=np.int64)
            lo,hi,width = cell_curves(m,t,previous,edges,mesh)
            assert np.all(0<=lo) and int(hi.max())*len(t)<2**62
            current[m]=(start,np.r_[np.int64(0),np.cumsum(lo)],
                        np.r_[np.int64(0),np.cumsum(hi)],width)
            for j,w,z,left,right in rows.get(m,()):
                row_debit=0
                for i in range(left,right):
                    s=(c-F(i,mesh))/z
                    # On 2<=s<=4, f0(s)=2 log(s-1)/s <= 2(s-2)/s.
                    # The rational majorant increases with s.
                    bound=2*max(s-2,0)/(s*z)
                    n=int(hi[i-start])*w*bound.numerator
                    row_debit += -(-n//(mesh*bound.denominator))
                result+=row_debit
                if assigned is not None:
                    assigned[m,j]+=row_debit
        previous=current
    return result
