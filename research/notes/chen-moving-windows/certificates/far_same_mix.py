"""Combine two certified tables, keeping the original Richert triple observable."""
from bisect import bisect_right
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import numpy as np
from ml_pointwise_mean import cell_curves
from pw_step_certificate import full_weights


ROOT = Path(__file__).resolve().parent


DEN = 1000


def weights(data, edges, paths):
    remap = [bisect_right(data['edges'], v)-1 for v in edges[:-1]]
    out = np.zeros(len(paths), dtype=np.int64)
    by_last = defaultdict(list)
    for i, path in enumerate(paths):
        p = tuple(remap[j] for j in path)
        if min(p) >= 0:
            by_last[p[-1]].append((i,p[:-1]))
    for last, group in by_last.items():
        idx, short = zip(*group)
        out[list(idx)] = full_weights(short,last,data)
    return out


def cancellation(edges, data, co, grid, order, trim=None):
    e=[v*(grid//1000) for v in edges]
    paths=[]
    def visit(first, path, lo, hi):
        if len(path)==order:
            if hi>grid:
                paths.append(path)
            return
        for i in range(first,len(e)-1):
            if lo+(order-len(path))*e[i]>=grid:
                break
            visit(i,path+(i,),lo+e[i],hi+e[i+1])
    visit(0,(),0,0)
    vals=[a*weights(d,edges,paths) for a,d in zip(co,data)]
    if trim is None:
        credit=sum(np.maximum(v,0) for v in vals)-np.maximum(sum(vals),0)
    else:
        changed=co[0]*weights(trim,edges,paths)+sum(vals[1:])
        assert np.all(changed<=sum(vals))
        credit=np.maximum(sum(vals),0)-np.maximum(changed,0)
    needed={p for p,w in zip(paths,credit) if w>0}
    pay={p:int(w) for p,w in zip(paths,credit) if w>0}
    prev={}
    for r in range(1,order):
        cur={}
        for p in sorted({q for p in needed for q in combinations(p,r)}):
            start=sum(e[i] for i in p)
            stop=min(grid,sum(e[i+1] for i in p))
            lo,hi,osc=cell_curves(p,np.arange(start,stop,dtype=np.int64),prev,e,grid)
            assert int(hi.max())*len(hi)<2**62
            cur[p]=(start,np.r_[np.int64(0),np.cumsum(lo)],
                    np.r_[np.int64(0),np.cumsum(hi)],osc)
        prev=cur
    total=0
    for p,w in pay.items():
        lower=0
        for i in set(p):
            j=p.index(i)
            start,lo,_,_=prev[p[:j]+p[j+1:]]
            left=max(0,min(len(lo)-1,grid-e[i+1]-start))
            right=max(0,min(len(lo)-1,grid-e[i]-start))
            lower+=int(lo[right]-lo[left])
        total+=w*lower//(grid*DEN)
    return total
