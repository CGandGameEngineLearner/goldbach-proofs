"""Directed integer bounds for the prime-factor cell inequality.

Run with Python and NumPy. The listed weights are fixed rationals. No floating
point operation or optimizer enters the verification."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, islice
from math import comb, prod, factorial
import numpy as np


SCALE=10**7


def ceildiv(a,b):
    return -((-a)//b)


def weight(path,rules,holes=None):
    counts=Counter(path)
    value=0
    for n,(chosen,cut,coeff) in enumerate(rules):
        hole=-1 if holes is None else holes[n]
        if any(counts[i]>chosen[i] for i in range(cut) if i!=hole):
            continue
        value+=coeff*prod(comb(counts[i],n) for i,n in chosen.items())
    return value


def sieve_profiles(h,limit,guard=1):
    # sf(s), sF(s) with exp(gamma) removed, at grid points i/h.
    # Keep guard digits through the cumulative recurrence. Divide only once
    # per output height, toward the same side as its enclosure.
    assert guard>=1
    low=[0]*(limit*h+1)
    high=[2*SCALE*guard]*len(low)
    low_up=low.copy()
    high_down=high.copy()
    for i in range(2*h,limit*h):
        low[i+1]=low[i]+high_down[i-h]//(i+1-h)
        low_up[i+1]=low_up[i]+ceildiv(high[i+1-h],i-h)
        if i>=3*h:
            high_down[i+1]=high_down[i]+low[i-h]//(i+1-h)
            high[i+1]=high[i]+ceildiv(low_up[i+1-h],i-h)
    return (np.array([v//guard for v in low],dtype=np.int64),
            np.array([ceildiv(v,guard) for v in high],dtype=np.int64))


def certify(h, eta, c, sieve_grid, edges_1000, weights, switch_cap=None,part="both",guard=1,excluded=(),switch_holes=None,switch_orders=None,mean_curves=None):
    assert h%1000==0 and 5000<eta<=10000
    # eta and c are in ten-thousandths. A logarithmic loss permits 2*c = eta.
    assert 0<c<=5000 and sieve_grid<=50000 and SCALE<=10**9
    low_order_only=part=="switch" and switch_orders and max(switch_orders)<=4
    assert h<=(2000000 if part=="direct" or low_order_only else 200000)
    assert c*h%10000==0
    cut_level=c*h//10000
    edges=[v*h//1000 for v in edges_1000]
    cells=range(len(edges)-1)
    if switch_holes is not None:
        assert part=="switch" and len(switch_holes)==len(weights)
        assert all(-1<=hole<cut or hole==-1 for hole,(_,cut,_) in zip(switch_holes,weights))
    if mean_curves is not None:
        assert part=="switch" and SCALE==10**9
    direct_rules={}
    for mark,cut,coeff in weights:
        assert 0<=cut<len(cells) and mark==tuple(sorted(mark))
        assert all(i in cells for i in mark) and type(coeff) is int
        assert sum(edges[i+1] for i in mark)<cut_level
        direct_rules.setdefault(mark,[]).append((cut,coeff))
    lower_s,upper_s=sieve_profiles(sieve_grid,ceildiv(cut_level,edges[0])+1,guard)
    def profile(j,cut,coeff):
        # j denotes grid cells for the sum of the marked log exponents.
        z=edges[cut]
        if coeff>0:
            v=(cut_level-j-1)*sieve_grid//z
            return (lower_s[v]*h)//(cut_level-j)
        v=ceildiv((cut_level-j)*sieve_grid,z)
        return ceildiv(upper_s[v]*h,cut_level-j-1)
    # For an empty mark use the point v=0. Cell bounds remain valid.
    if part=="switch":
        direct_rules={}
    direct=sum(coeff*int(profile(0,cut,coeff)) for cut,coeff in direct_rules.get((),[]))
    switch=0
    rules=[(Counter(mark),cut,coeff) for mark,cut,coeff in weights]
    max_good=max(weight(path,rules,switch_holes) for r in [1,2]
                 for path in combinations_with_replacement(cells,r))
    previous={}
    prev_lo={}
    needed_lo={tuple(q) for mark,_,coeff in weights if coeff>0
               for n in range(1,len(mark)+1)
               for q in combinations(mark,n)}
    if part=="switch":
        needed_lo=set()

    def candidates(first,remaining,low,path):
        if not remaining:
            yield path
            return
        for i in range(first,len(cells)):
            if low+remaining*edges[i]>=h:
                break
            yield from candidates(i,remaining-1,low+edges[i],(*path,i))

    max_r=(h-1)//edges[0]
    needed=[set() for _ in range(max_r+1)]
    for mark in direct_rules:
        needed[len(mark)].add(mark)
    paid={}
    type_upper={}
    for mark,cut,w in weights:
        type_upper[mark]=type_upper.get(mark,0)+max(0,w)
    max_by_degree={}
    for mark,w in type_upper.items():
        degree=len(mark)
        max_by_degree[degree]=max(max_by_degree.get(degree,0),w)
    # The trapezoid bounds the convex function 1/t from above on each bin.
    log_mass=[ceildiv(SCALE*(b-a)*(a+b),2*a*b) for a,b in zip(edges,edges[1:])]
    max_degree=max(max_by_degree)
    choose=np.array([[comb(n,d) if d<=n else 0 for n in range(max_r+1)]
                     for d in range(max_degree+1)],dtype=np.int64)
    def weighted_full_types(r):
        stream=(path for path in candidates(0,r,0,())
                if sum(edges[i+1] for i in path)>=h)
        while paths:=list(islice(stream,8192)):
            counts=np.zeros((len(cells),len(paths)),dtype=np.int16)
            for k,path in enumerate(paths):
                for i,n in Counter(path).items():
                    counts[i,k]=n
            cumulative=np.cumsum(counts,axis=0)
            total=np.zeros(len(paths),dtype=np.int64)
            assert sum(abs(w)*comb(r,sum(chosen.values()))
                       for chosen,cut,w in rules if sum(chosen.values())<=r)<2**62
            for rule_index,(chosen,cut,w) in enumerate(rules):
                selections=np.full(len(paths),w,dtype=np.int64)
                if cut:
                    hole=-1 if switch_holes is None else switch_holes[rule_index]
                    marked_small=sum(n for i,n in chosen.items() if i<cut and i!=hole)
                    forbidden=cumulative[cut-1] if hole<0 else cumulative[cut-1]-counts[hole]
                    selections*=forbidden==marked_small
                for i,n in chosen.items():
                    selections*=choose[n,counts[i]]
                total+=selections
            for k in np.flatnonzero(total>0):
                yield paths[k],int(total[k])
    for r in range(3,max_r+1) if part!="direct" else ():
        if switch_orders is not None and r not in switch_orders:
            continue
        # The density over all assignments of r factors to cells equals the
        # symmetric single-bin convolution divided by r!. Giving this entire
        # tail the largest possible positive weight avoids enumerating its cells.
        k=edges[0]
        universal=sum(comb(r,d)*w for d,w in max_by_degree.items() if d<=r)
        tail=ceildiv(SCALE*universal*h*(h-r*k)**(r-1),
                     factorial(r)*factorial(r-1)*k**(r-1)*(h-(r-1)*k))
        if tail<=1000000:
            switch+=tail
            continue
        for path,w in weighted_full_types(r):
            if path in excluded:
                continue
            freq=Counter(path)
            perms=prod(factorial(n) for n in freq.values())
            start=sum(edges[i] for i in path)
            largest=edges[path[-1]]
            cap=ceildiv(w*SCALE*h*(h-start)**(r-1)*largest,
                        factorial(r-1)*prod(edges[k] for k in path)*perms*(largest+h-start))
            # Young's L-infinity/L1 convolution bound with the best distinguished bin.
            massprod=prod(log_mass[i] for i in path)
            cap=min(cap,ceildiv(w*SCALE*h*massprod,
                     SCALE**(r-1)*perms*max(edges[i]*log_mass[i] for i in path)))
            if cap<=3000:
                switch+=cap
            else:
                needed[r].add(path)
                paid[path]=(w,cap)
    used_as_parent=set()
    for r in range(max_r,1,-1):
        for path in needed[r]:
            for i in set(path):
                at=path.index(i)
                parent=path[:at]+path[at+1:]
                needed[r-1].add(parent)
                used_as_parent.add(parent)

    # Curves store prefixes of a step envelope, restricted to its support.
    # A(j)=sum of grid heights up to, but excluding, j, in units of SCALE.
    def prefix(curve,points):
        start,arr=curve
        return arr[np.clip(points-start,0,len(arr)-1)]
    def store_curve(start,values):
        assert int(values.min())>=0
        assert int(values.max())*len(values)<2**62
        return start,np.r_[np.int64(0),np.cumsum(values,dtype=np.int64)]
    for r in range(1,max_r+1):
        current={}
        current_lo={}
        for path in needed[r]:
            if mean_curves is not None:
                if path in paid:
                    endpoint=0
                    for i in set(path):
                        at=path.index(i)
                        start,_,hi,_=previous[path[:at]+path[at+1:]]
                        a,b=edges[i:i+2]
                        endpoint+=int(prefix((start,hi),h-a)-prefix((start,hi),h-b))
                    w,cap=paid[path]
                    switch+=min(ceildiv(w*endpoint,h),cap)
                if path in used_as_parent:
                    start=sum(edges[i] for i in path)
                    end=min(h,sum(edges[i+1] for i in path))
                    j=np.arange(start,end,dtype=np.int64)
                    ml,mu,width=mean_curves(path,j,previous,edges,h)
                    current[path]=(start,store_curve(start,ml)[1],store_curve(start,mu)[1],width)
                continue
            if path in paid and path not in used_as_parent and path not in direct_rules:
                endpoint=0
                for i in set(path):
                    at=path.index(i)
                    parent=previous[path[:at]+path[at+1:]]
                    a,b=edges[i:i+2]
                    endpoint+=int(prefix(parent,h-a)-prefix(parent,h-b))
                w,cap=paid[path]
                switch+=min(ceildiv(w*endpoint,h),cap)
                continue
            start=sum(edges[i] for i in path)
            end=min(h,sum(edges[i+1] for i in path))
            j=np.arange(start,end,dtype=np.int64)
            low_needed=path in needed_lo
            if r==1:
                upper=ceildiv(SCALE*h,j)
                if low_needed:
                    lower=(SCALE*h)//(j+1)
            else:
                upper=np.zeros(len(j),dtype=np.int64)
                upper_end=np.zeros_like(upper)
                if low_needed:
                    lower=np.zeros_like(upper)
                    lower_end=np.zeros_like(upper)
                endpoint=0
                for i in set(path):
                    at=path.index(i)
                    parent=path[:at]+path[at+1:]
                    a,b=edges[i:i+2]
                    p=previous[parent]
                    upper+=prefix(p,j-a)-prefix(p,j-b)
                    upper_end+=prefix(p,j+1-a)-prefix(p,j+1-b)
                    endpoint+=int(prefix(p,h-a)-prefix(p,h-b))
                    if low_needed:
                        p=prev_lo[parent]
                        lower+=prefix(p,j-a)-prefix(p,j-b)
                        lower_end+=prefix(p,j+1-a)-prefix(p,j+1-b)
                # Max prefix at most SCALE*h*100, at most 9 summands.
                # The translated interval integrated against a step envelope is
                # affine throughout a grid cell, since both endpoints slide by
                # the same fraction. After division by s the extrema occur at
                # one of the two endpoints. This retains the edge cancellation.
                upper=np.maximum(ceildiv(upper,j),ceildiv(upper_end,j+1))
                if low_needed:
                    lower=np.minimum(lower//j,lower_end//(j+1))
                if path in paid:
                    w,cap=paid[path]
                    switch+=min(ceildiv(w*endpoint,h),cap)
            assert int(upper.max())<100*SCALE
            if start+edges[0]<h:
                current[path]=store_curve(start,upper)
                if low_needed:
                    current_lo[path]=store_curve(start,lower)
            for cut,coeff in direct_rules.get(path,()):
                f=profile(j,cut,coeff)
                density=lower if coeff>0 else upper
                # Divide before multiplying for the two integral parts. The
                # final product of two remainders is less than 10**18.
                main=density*(f//SCALE)+(density//SCALE)*(f%SCALE)
                rem=(density%SCALE)*(f%SCALE)
                assert int(density.max())*(int(f.max())//SCALE+2)<2**61
                assert int(main.max()+SCALE)*len(j)<2**62
                if coeff>0:
                    mass=int((main+rem//SCALE).sum())//h
                else:
                    mass=ceildiv(int((main+ceildiv(rem,SCALE)).sum()),h)
                direct+=coeff*mass
        previous=current
        prev_lo=current_lo
    # 2/beta = 2eta/(eta-1/2).
    numerator,denominator=(2*eta,eta-5000) if switch_cap is None else switch_cap
    assert numerator>0 and denominator>0
    total=direct-ceildiv(numerator*switch,denominator)
    print("grid",h,"eta",eta,"c",c,"direct",direct,"switch integral",switch,
          "net",total,"units 1/",10000*SCALE,"max good / 10000",max_good,
          "switch multiplier",numerator,"/",denominator,flush=True)
    return total,max_good
