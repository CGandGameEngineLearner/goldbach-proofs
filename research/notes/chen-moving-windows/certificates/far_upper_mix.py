"""Upper certificate for the original triple sum with several auxiliary tables."""
from itertools import combinations_with_replacement
from fractions import Fraction as F
import argparse
import json
import numpy as np
from far_same_mix import weights, cancellation, ROOT, DEN
from far_fixed_triples import SCALE, upper_table
from far_fixed_reference import reference
from far_fixed_loss import loss
from ml_pointwise_mean import verify


HIGH = {'fixed_richert_u1':36290592023,'far_good_x':37378117720,'far_good_y':46718135514}


def triangles(edges, data, co, grid):
    # Pay at each vertex. The triple loss is convex within each triangle:
    # its formula there is the maximum of three affine functions.
    assert grid%2000==0 and 2000<=grid<=40000
    e=np.array(edges)*(grid//1000)
    cell=np.searchsorted(e,np.arange(grid),side='right')-1
    n=len(e)-1
    paths=list(combinations_with_replacement(range(n),3))
    tab=np.zeros((n,n,n),dtype=np.int64)
    for path, w in zip(paths,sum(a*weights(t,edges,paths) for a,t in zip(co,data))):
        tab[path]=w
    b=358*grid//1000
    den=4*b-grid
    k0=143*grid//2000
    factor=10000*DEN
    unit=10**6
    upper=lower=0
    for d in (1,2):
        for i in range(int(e[0]),(grid-d)//3+1):
            j=np.arange(i,(grid-d-i)//2+1,dtype=np.int64)
            k=grid-d-i-j
            row=tab[cell[i],cell[j],cell[k]]
            numer=np.zeros_like(j)
            for one in range(3):
                inc=[int(t==one) if d==1 else int(t!=one) for t in range(3)]
                raw=(np.maximum(0,b-max(0,i+inc[0]-b)-np.maximum(0,j+inc[1]-b)
                                -np.maximum(0,k+inc[2]-b)) if i>=k0 else 0)
                numer+=np.maximum(0,factor*raw-den*row)
            divide=3*den*factor
            assert int(numer.max(initial=0))*unit+divide<2**62
            value=(numer*unit+divide-1)//divide
            repeat=np.where((i==j)&(j==k),6,np.where((i==j)|(j==k),2,1))
            ds=2*i*j*k*repeat
            assert int(value.max(initial=0))*grid*(SCALE//unit)<2**62
            fee=(value*grid*(SCALE//unit)+ds-1)//ds
            assert int(fee.max(initial=0))*len(fee)<2**62
            upper+=int(fee.sum())
            if i>=k0:
                # Jensen at the centroid for the convex positive part.
                raw=np.maximum(0,3*b-max(0,3*(i-b)+d)
                               -np.maximum(0,3*(j-b)+d)-np.maximum(0,3*(k-b)+d))
                lo=raw*unit//(3*den)
                mass=lo*grid*(SCALE//unit)//(2*(i+1)*(j+1)*(k+1)*repeat)
                lower+=int(mass.sum())
    return upper,lower


def proof(names, co, grid, upto, eta, alpha):
    assert len(co)==len(names)>0 and min(co)>=0
    assert F(697,800)<=eta<=alpha<=1
    level=eta-alpha/2
    k=2*alpha/(eta-F(1,2))
    data=[upper_table(json.loads((ROOT/(name+'.json')).read_text()))[0] for name in names]
    negative=[dict(t,weights=[[m,j,-w] for m,j,w in t['weights']]) for t in data]
    upper=sum(F(a,DEN)*(-int(verify(t,20000*level,100000,15000,64,False)))
              for t,a in zip(negative,co))
    high=sum(F(a,DEN)*HIGH[name] for a,name in zip(co,names))
    edges=sorted(set.union(*(set(t['edges']) for t in data)))
    triple,ref=triangles(edges,data,co,grid)
    vertex_bound=loss(data,co,8000,upper_table=True)
    triple=min(triple,-(-vertex_bound*SCALE//1))
    print('direct',upper,'high',high,'triple',triple,'J_lower',ref,flush=True)
    for order in range(4,upto+1):
        gain=cancellation(edges,negative,co,2000,order)
        print('positive-part credit',order,gain,flush=True)
        high-=gain
    j_lower=max(F(ref,SCALE),reference(4000)[0])
    bound=(upper+k*(high+triple))/(SCALE*j_lower)
    print('upper multiplier, millionths rounded up',-(-bound*10**6//1),flush=True)
    return bound


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--names',nargs='+',default=['fixed_richert_u1','far_good_y'])
    p.add_argument('--co',nargs='+',type=int,default=[500,500])
    p.add_argument('--grid',type=int,default=16000)
    p.add_argument('--order',type=int,default=5)
    p.add_argument('--eta',type=F,default=F(697,800))
    p.add_argument('--alpha',type=F,default=F(1))
    a=p.parse_args()
    proof(a.names,a.co,a.grid,a.order,a.eta,a.alpha)
