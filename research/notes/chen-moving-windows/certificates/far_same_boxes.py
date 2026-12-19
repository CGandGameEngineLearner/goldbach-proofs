"""Integer lower bounds for convexity savings on selected simplex cells."""
from collections import Counter
from fractions import Fraction as F
from math import comb, factorial, prod
import numpy as np
from far_same_mix import weights


def box_volume(path, edges):
    # Coordinates are in thousandths. Integrate on sum(x_i)=1000 with
    # dx_1 ... dx_{r-1}; first find the exact projected cross-section volume.
    r=len(path)
    lo=[edges[i] for i in path]
    hi=[edges[i+1] for i in path]
    a=1000-sum(lo)
    if a<=0 or sum(hi)<=1000:
        return 0
    shifts={0:1}
    for width,count in Counter(h-l for l,h in zip(lo,hi)).items():
        out={}
        for v,c in shifts.items():
            for j in range(min(count,(a-v-1)//width)+1):
                key=v+j*width
                out[key]=out.get(key,0)+c*(-1)**j*comb(count,j)
        shifts={v:c for v,c in out.items() if c}
    volume=sum(n*(a-v)**(r-1) for v,n in shifts.items())
    assert volume>=0
    # For any t>0 the product of the coordinates is maximized at water
    # filling if their sum is fixed. Determine the rational common height.
    num=sum(lo); cnt=0; before=0
    change=Counter(lo); change.subtract(hi)
    for edge in sorted(change):
        increment=(edge-before)*cnt
        if num+increment>=1000:
            assert cnt>0
            t=F(before*cnt+1000-num,cnt)
            break
        num+=increment; cnt+=change[edge]; before=edge
    else:
        raise AssertionError("the slice must meet the box interior")
    upper=[min(h*t.denominator,max(l*t.denominator,t.numerator))
           for l,h in zip(lo,hi)]
    permutations=prod(factorial(n) for n in Counter(path).values())
    return (10**13*1000*volume*t.denominator**r//
            (prod(upper)*permutations*factorial(r-1)))


def discover(edges,data,r,n,seed,trim=None,co=(650,175),trim_only=False):
    rng=np.random.default_rng(seed)
    edges_a=np.array(edges)
    masses={}
    for j in range((n+49999)//50000):
        k=min(n-j*50000,50000)
        shape=[1.,.55,1.6,.8][j%4]
        sample=rng.gamma(shape=shape,size=(k,r))
        sample=edges[0]+(1000-r*edges[0])*sample/sample.sum(axis=1)[:,None]
        bins=np.sort(np.searchsorted(edges_a,sample,side='right')-1,axis=1)
        u,counts=np.unique(bins.astype(np.uint8),axis=0,return_counts=True)
        for row,count in zip(u,counts):
            key=bytes(row)
            masses[key]=masses.get(key,0)+int(count)
    output=[]
    keys=list(masses)
    for start in range(0,len(keys),5000):
        batch=keys[start:start+5000]
        paths=list(map(tuple,batch))
        a,b=(weights(d,edges,paths) for d in data)
        t=a if trim is None else weights(trim,edges,paths)
        assert np.all(t<=a)
        ga,gb=co
        change=np.maximum(ga*a,0)+np.maximum(gb*b,0)-np.maximum(ga*t+gb*b,0)
        if trim_only:
            change=np.maximum(ga*a+gb*b,0)-np.maximum(ga*t+gb*b,0)
        for p,va,vb,gain in zip(paths,a,b,change):
            if gain>0:
                v=box_volume(p,edges)
                if v>0:output.append((p,int(va),int(vb),v,int(gain)))
    return output
