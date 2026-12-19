"""Quadrature for [V - W_+]_+ on the fixed Richert triple simplex."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
import numpy as np
from far_same_mix import weights


def loss(data, co, grid, *, upper_table=False):
    assert grid in (2000,4000,8000) and len(data)==len(co) and min(co)>=0
    edges=sorted(set.union(*(set(t['edges']) for t in data)))
    assert edges[0]<=71
    e=np.array(edges)*(grid//1000)
    cell=np.searchsorted(e,np.arange(grid),side='right')-1
    n=len(e)-1
    paths=list(combinations_with_replacement(range(n),3))
    tab=np.zeros((n,n,n),dtype=np.int64)
    for path, w in zip(paths,sum(a*weights(t,edges,paths) for a,t in zip(co,data))):
        tab[path]=int(w) if upper_table else max(0,int(w))
    scale=10**6; value_den=10**7
    k0=143*grid//2000; b=358*grid//1000; den=4*b-grid
    total=0
    for d in (1,2):
        for i in range(int(e[0]),(grid-d)//3+1):
            j=np.arange(i,(grid-d-i)//2+1,dtype=np.int64)
            k=grid-d-i-j
            v=tab[cell[i],cell[j],cell[k]]
            g=[]; f=[]
            for one in range(3):
                inc=[int(t==one) if d==1 else int(t!=one) for t in range(3)]
                vs=[i+inc[0],j+inc[1],k+inc[2]]
                ds=vs[0]*vs[1]*vs[2]
                g.append((grid**3*scale+ds-1)//ds)
                # Keep the affine Richert numerator signed before taking (v-l)_+.
                raw=b-sum(np.maximum(0,t-b) for t in vs) if i>=k0 else 0
                numer=(np.maximum(0,value_den*np.maximum(raw,0)-v*den) if upper_table else
                       np.maximum(0,v*den-value_den*raw))
                assert int(numer.max(initial=0))*scale+value_den*den<2**62
                f.append((numer*scale+value_den*den-1)//(value_den*den))
            gsum=sum(g)
            v_up=(v*scale+value_den-1)//value_den
            max_g=int(gsum.max(initial=0))
            max_f=int(sum(f).max(initial=0))
            assert 4*int(v_up.max(initial=0))*max_g<2**62
            assert 2*max_f*max_g<2**62
            capped=v_up*(4*gsum)
            tilted=sum(f)*gsum+sum(h*t for h,t in zip(f,g))
            # The integral is bounded both by v times the linear interpolant of g
            # and by the product of the linear interpolants of g and (v-l)_+.
            term=tilted if upper_table else np.minimum(capped,tilted)
            mult=np.where((i==j)&(j==k),1,np.where((i==j)|(j==k),3,6))
            assert 6*int(term.max(initial=0))<2**62
            total+=sum(map(int,term*mult))
    return F(total,2*grid**2*6*12*scale**2)
