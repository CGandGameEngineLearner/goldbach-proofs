"""Two-sided rational cubature for the natural Richert triple mass."""
from fractions import Fraction as F
import numpy as np


def reference(grid):
    assert grid in (2000,4000)
    scale=10**6
    k0=143*grid//2000
    b=358*grid//1000
    den=4*b-grid
    lo=hi=0
    # All per-cell numerators use a common denominator 12*scale^2.
    # A second factor 6 accounts for symmetry when lower indices coincide.
    for d in (1,2):
        for i in range(k0,(grid-d)//3+1):
            j=np.arange(i,(grid-d-i)//2+1,dtype=np.int64)
            k=grid-d-i-j
            g=[]
            w=[]
            for one in range(3):
                inc=[int(t==one) if d==1 else int(t!=one) for t in range(3)]
                vs=[i+inc[0],j+inc[1],k+inc[2]]
                ds=vs[0]*vs[1]*vs[2]
                g.append((scale*grid**3+ds-1)//ds)
                raw=np.maximum(0,b-sum(np.maximum(0,v-b) for v in vs))
                w.append((raw*scale+den-1)//den)
            upper=sum(w)*sum(g)+sum(v*t for v,t in zip(w,g))
            ds=(3*i+d)*(3*j+d)*(3*k+d)
            gc=scale*(3*grid)**3//ds
            rc=np.maximum(0,3*b-sum(np.maximum(0,3*(v-b)+d) for v in (i,j,k)))
            wc=rc*scale//(3*den)
            # Gruss' inequality. For g the coordinatewise low at (i+1,j+1,k+1)
            # is valid even when the minimizing point is inside the triangle.
            gwidth=np.maximum.reduce(g)-scale*grid**3//((i+1)*(j+1)*(k+1))
            # The affine numerator's minimum is attained at a vertex; clipping
            # at zero preserves that minimum. One extra unit covers rounding.
            wwidth=np.maximum.reduce(w)-np.minimum.reduce(w)+1
            lower=np.maximum(0,12*wc*gc-3*gwidth*wwidth)
            mult=np.where((i==j)&(j==k),1,np.where((i==j)|(j==k),3,6))
            assert np.all(lower<=upper)
            # Python accumulators sum rows without overflowing int64.
            lo+=sum(map(int,mult*lower))
            hi+=sum(map(int,mult*upper))
    denom=2*grid**2*6*12*scale**2
    return F(lo,denom),F(hi,denom)
