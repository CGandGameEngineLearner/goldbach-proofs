"""Certify a localized negative mark against the exact old positive part."""
from collections import Counter
from fractions import Fraction as F
from math import comb, lcm
import numpy as np
from chen_fixed_weight_stability import ceil_div
from ml_pointwise_mean import sieve_chords


S = 10**9


def full_weights(paths, marked, data):
    """All values are integer weights in units of 1/10000."""
    degree = len(paths[0])+1
    counts = np.array([[p.count(i)+int(i==marked) for p in paths]
                       for i in range(len(data['edges'])-1)],dtype=np.int64)
    choose = [[comb(n,k) for n in range(degree+1)] for k in range(degree+1)]
    out = np.zeros(len(paths),dtype=np.int64)
    assert sum(abs(w)*comb(degree,len(m)) for m,j,w in data['weights']
               if len(m)<=degree) < 2**61
    for m,j,w in data['weights']:
        if len(m)>degree:
            continue
        v = np.full(len(paths),w,dtype=np.int64)
        if j:
            v *= counts[:j].sum(axis=0)==sum(i<j for i in m)
        for i,n in Counter(m).items():
            v *= np.asarray(choose[n])[counts[i]]
        out += v
    return out


def credit(data, grid, max_order, bands, marked=None, per_cell=False, cut=0, reserve=None, by_order=False):
    assert grid%1000==0
    e = [v*(grid//1000) for v in data['edges']]
    if marked is None:
        marked = len(e)-2
    smallest = min(a for a,b,w in bands)*grid//1000
    largest = max(b for a,b,w in bands)*grid//1000
    assert e[marked]<=smallest<largest<=e[marked+1]
    needed = [set() for _ in range(max_order)]
    paid = {}
    def visit(path, i, low, high, remaining):
        if remaining==0:
            if high>grid-largest and low<grid-smallest:
                yield path
            return
        for k in range(i,len(e)-1):
            if low+remaining*e[k]>=grid-smallest:
                break
            yield from visit(path+(k,),k,low+e[k],high+e[k+1],remaining-1)
    for r in range(2,max_order):
        ps=list(visit((),cut,0,0,r))
        if not ps:
            continue
        for p,w in zip(ps,full_weights(ps,marked,data)):
            if reserve:
                w-=sum(b*(p.count(i)+int(i==marked)) for i,b in reserve.items())
            if w>0:
                needed[r].add(p)
                paid[p]=int(w)
    for r in reversed(range(2,max_order)):
        for p in needed[r]:
            for i in set(p):
                at=p.index(i)
                needed[r-1].add(p[:at]+p[at+1:])
    t=np.arange(smallest,largest,dtype=np.int64)
    steps=np.zeros(len(t),dtype=np.int64)
    for a,b,w in bands:
        mask=(t>=a*grid//1000)&(t<b*grid//1000)
        assert (steps[mask]==0).all()
        steps[mask]=w
    # Common denominator for all possible numbers of same-bin factors.
    common=lcm(*range(1,grid//e[marked]+1))
    saved=[np.zeros(len(t),dtype=np.int64) for _ in range(max_order)]
    prev={}
    for r in range(1,max_order):
        cur={}
        for p in sorted(needed[r]):
            low=sum(e[i] for i in p)
            high=min(grid-smallest,sum(e[i+1] for i in p))
            j=np.arange(low,high,dtype=np.int64)
            if r==1:
                h=(S*grid)//(j+1)
            else:
                left=np.zeros(len(j),dtype=np.int64)
                right=np.zeros(len(j),dtype=np.int64)
                for i in set(p):
                    at=p.index(i)
                    start,pre=prev[p[:at]+p[at+1:]]
                    a,b=e[i:i+2]
                    for endpoint,numerator in [(j,left),(j+1,right)]:
                        inc=pre[np.clip(endpoint-a-start,0,len(pre)-1)]-pre[np.clip(endpoint-b-start,0,len(pre)-1)]
                        assert inc.max()+int(numerator.max())<2**61
                        numerator+=inc
                # For lower step parents the integrated sliding interval is
                # affine on each cell. Its quotient by t has endpoint extrema.
                h=np.minimum(left//j,right//(j+1))
            pre=np.r_[np.int64(0),np.cumsum(h)]
            assert (h>=0).all() and int(h.max())*len(h)<2**61
            cur[p]=low,pre
            if p in paid:
                k=grid-t-1-low
                mask=(k>=0)&(k<len(h))
                n=1+p.count(marked)
                assert common%n==0
                amount=np.minimum(common*steps,(common*paid[p])//n)
                assert int(h.max())*int(amount.max())+int(saved[r].max())<2**61
                saved[r][mask]+=h[k[mask]]*amount[mask]
        prev=cur
    # dx/x has lower mass 1/(t+1) on [t/grid,(t+1)/grid].
    if by_order:
        return {r+1:sum(int(v)*10**13//(10000*common*S*(int(x)+1)) for x,v in zip(t,row))
                for r,row in enumerate(saved) if r>=2}
    terms=[sum(int(row[i])*10**13//(10000*common*S*(int(x)+1)) for row in saved)
           for i,x in enumerate(t)]
    return terms if per_cell else sum(terms)


def direct_cost(c, bands, grid, z=F(26,1000)):
    # Bound s*F0(s) by its right-hand endpoint and c-x by its lower bound.
    g=8000
    fs,Fs=sieve_chords(g,6)
    total=0
    for a,b,w in bands:
        assert F(b,1000)<c
        for t in range(a*grid//1000,b*grid//1000):
            ymax=c-F(t,grid)
            ymin=c-F(t+1,grid)
            arg=g*ymax/z
            B=F(int(Fs[ceil_div(arg.numerator,arg.denominator)]),S)
            penny=B/ymin*F(w,10000*t)*10**13
            total+=ceil_div(penny.numerator,penny.denominator)
    return total
