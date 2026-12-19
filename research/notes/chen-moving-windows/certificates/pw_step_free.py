"""Additional switching credit from deleting zero-direct-price slices."""
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, prod
from fractions import Fraction as F
import numpy as np
from pw_step_certificate import full_weights, S


def free_credit(data, grid, order, c, reserve=None, *, row_levels=None, assigned=None, excluded=()):
    assert grid%1000==0 and 3*data['edges'][-2]>1000
    e=[v*(grid//1000) for v in data['edges']]
    outer=len(e)-2
    if reserve is None:
        reserve={outer:250}
    def visit(path,i,left,lo,hi,low_bound,high_bound):
        if left==0:
            if lo<high_bound and hi>low_bound:
                yield path
            return
        for k in range(i,len(e)-1):
            if lo+left*e[k]>=high_bound:
                break
            yield from visit(path+(k,),k,left-1,lo+e[k],hi+e[k+1],low_bound,high_bound)

    @lru_cache(None)
    def curve(path,limit):
        # Return integer cell lower bounds in units of 1/S.
        lo=sum(e[i] for i in path)
        hi=min(limit,sum(e[i+1] for i in path))
        assert lo<hi
        j=np.arange(lo,hi,dtype=np.int64)
        if len(path)==1:
            return lo,S*grid//(j+1)
        v=np.zeros(len(j),dtype=np.int64)
        w=np.zeros(len(j),dtype=np.int64)
        for i in set(path):
            at=path.index(i)
            start,h=curve(path[:at]+path[at+1:],limit)
            assert int(h.max())*len(h)<2**61
            pre=np.r_[np.int64(0),np.cumsum(h)]
            for t,p in ((j,v),(j+1,w)):
                inc=pre[np.clip(t-start-e[i],0,len(pre)-1)]-pre[np.clip(t-start-e[i+1],0,len(pre)-1)]
                assert int(p.max())+int(inc.max())<2**61
                p+=inc
        return lo,np.minimum(v//j,w//(j+1))

    slices=[]
    for mark,j,w in data['weights']:
        if w<=0 or not mark or len(mark)>=order:continue
        # Optionally advance individual endpoints (the direct debit is separate).
        level=c if row_levels is None else row_levels.get((tuple(mark),j),c)
        t_start=max(sum(e[i] for i in mark),-(-(level*grid-2*e[j])//1))
        t_end=sum(e[i+1] for i in mark)
        if t_start<t_end:
            slices.append((tuple(mark),j,w,int(t_start),t_end))
    if not slices:return 0
    lim1=max(end for m,j,w,start,end in slices)
    lim2=grid-min(start for m,j,w,start,end in slices)
    total=0;per_order=[]
    for r in range(3,order+1):
        paths=defaultdict(list)
        for mark,j,w,start,end in slices:
            if len(mark)>=r:continue
            for rem in visit((),j,r-len(mark),0,0,grid-end,grid-start):
                p=tuple(sorted(mark+rem))
                paths[p].append((mark,rem,j,w,start,end))
        items=list(paths)
        inc=0
        # full_weights takes a list of paths with one distinguished factor.
        # Group by the last bin so it can restore that distinguished factor.
        groups=defaultdict(list)
        for p in items:groups[p[-1]].append(p[:-1])
        for last,partial in groups.items():
            for short, weight in zip(partial,full_weights(partial,last,data)):
                p=short+(last,)
                if p in excluded:continue
                # At most 250 units per factor have already been claimed by
                # the one-mark correction. Retain the entire remaining mass.
                avail=int(weight)-sum(b*p.count(i) for i,b in reserve.items())
                if avail<=0:continue
                offers=[]
                for mark,rem,j,w,start,end in paths[p]:
                    n=prod(comb(p.count(i),k) for i,k in Counter(mark).items())
                    start1,h1=curve(mark,lim1)
                    start2,h2=curve(rem,lim2)
                    a=max(start,start1,grid-start2-len(h2))
                    b=min(end,start1+len(h1),grid-start2)
                    if a>=b:continue
                    u=h1[a-start1:b-start1]
                    v=h2[grid-b-start2:grid-a-start2][::-1]
                    # Split multiplication before dividing to avoid overflow.
                    assert int(u.max())*max(1,int(v.max())//S)<2**61
                    assert int(v.max())*max(1,int(u.max())//S)<2**61
                    vals=(u//S)*v+(u%S)*(v//S)+(u%S)*(v%S)//S
                    assert int(vals.max())*len(vals)<2**61
                    # Each of the n possible choices receives one n-th of
                    # the allocated type budget, capped at the actual debit w.
                    offers.append((F(int(vals.sum()),n),w*n,mark,j))
                rebate=F(0)
                for unit,cap,mark,j in sorted(offers,reverse=True):
                    allocated=min(cap,avail)
                    rebate+=unit*allocated
                    if assigned is not None:
                        assigned[mark,j]+=unit.numerator*allocated*10**13//(unit.denominator*grid*S*10000)
                    avail-=allocated
                    if not avail:break
                inc+=rebate.numerator*10**13//(rebate.denominator*grid*S*10000)
        total+=inc;per_order.append(inc)
    print('eligible positive rows',len(slices),'credit by total number of factors',per_order,
          'additive switching integral saving in units 1e-13',total,flush=True)
    return total
