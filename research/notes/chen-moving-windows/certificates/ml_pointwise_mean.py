"""Rational enclosures of per-cell *means* for the Chen direct integrals.

In units of one grid step let N(u) be the numerator of the convolution
recurrence on a cell, so the density is N(u)/(j+u), 0<u<1.
If the range of N' has width at most D, the identity comparing the average
derivatives to the left and right of u gives a chord error <=u(1-u)D.
The parent's pointwise density oscillations bound D while full cell means
bound both integer-grid endpoint numerators."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import numpy as np
import critical_dispersion_certificate as ref


S=10**9


up=ref.ceildiv


def sieve_chords(g,limit):
    # A=sf0, B=sF0. Their derivatives have magnitude <=2 when nonzero.
    # On an open unit interval of x>=1, both f0 and F0 have first
    # derivative <=4 in magnitude, and second derivative <=12.
    # Thus per step the trapezoid error for f0 or F0 is <=1/g^3.
    unit=S*1000000
    count=g*limit+1
    al=[0]*count;au=al.copy();bl=[2*unit]*count;bu=bl.copy()
    err=up(unit,g**3)
    def advance(i,lo,hi,fromlo,fromhi):
        j=i-g
        dlo=(fromlo[j]//j+fromlo[j+1]//(j+1))//2
        dhi=up(up(fromhi[j],j)+up(fromhi[j+1],j+1),2)
        lo[i+1]=lo[i]+max(0,dlo-err)
        hi[i+1]=hi[i]+dhi+err
    for i in range(2*g,count-1):
        advance(i,al,au,bl,bu)
        if i>=3*g:advance(i,bl,bu,al,au)
    return np.array([v//1000000 for v in al],dtype=np.int64),np.array([up(v,1000000) for v in bu],dtype=np.int64)


def cell_curves(mark,t,previous,edges,h):
    if len(mark)==1:
        low=S*h//(t+1); high=up(S*h,t)
        avg_low=2*S*h//(2*t+1)  # Jensen for the reciprocal.
        avg_high=(high+up(S*h,t+1)+1)//2  # Trapezoid for the reciprocal.
        return avg_low,avg_high,high-low
    l0,l1,u0,u1,dwidth=(np.zeros_like(t) for _ in range(5))
    for i in set(mark):
        k=mark.index(i);parent=mark[:k]+mark[k+1:]
        base,p_lo,p_hi,width=previous[parent]
        a,b=edges[i:i+2]
        for x in (t-a-base,t-b-base):
            contribution=width[np.clip(x,0,len(width)-1)]*((x>=0)&(x<len(width)))
            assert int(dwidth.max())+int(contribution.max())<2**62
            dwidth+=contribution
        for out,p,x in ((l0,p_lo,t),(l1,p_lo,t+1),(u0,p_hi,t),(u1,p_hi,t+1)):
            addition=p[np.clip(x-a-base,0,len(p)-1)]-p[np.clip(x-b-base,0,len(p)-1)]
            assert int(out.max())+int(addition.max())<2**62
            out+=addition
    # Endpoint density bounds of each bounding chord after division by j+u.
    ll=l0//t;lr=l1//(t+1);ul=up(u0,t);ur=up(u1,t+1)
    bend=up(dwidth,4*t)
    point_low=np.maximum(0,np.minimum(ll,lr)-bend)
    point_high=np.maximum(ul,ur)+bend
    # For a chord C divided by t+u, its trapezoid error is bounded by
    # |C(1)/(t+1)-C(0)/t|*(t+1)/(6*t^2) <= endpoint difference / t.
    # The extra two units cover rounding the two endpoints.
    avg_low=np.maximum(point_low,(ll+lr)//2-up(np.abs(ll-lr)+2,t)-bend)
    avg_high=np.minimum(point_high,(ul+ur+1)//2+up(np.abs(ul-ur)+2,t)+bend)
    assert np.all(avg_low<=avg_high)
    return avg_low,avg_high,point_high-point_low


def verify(data,eta,h,ng,chunk,terminal_switch=False,*,switching_multiplier=None):
    assert h%1000==0 and h<=1000000 and 0<eta<=10000
    D=eta*h/20000;assert D.denominator==1;D=int(D)
    edges=[v*(h//1000) for v in data['edges']]
    assert edges==sorted(set(edges)) and edges[0]>0
    rules=defaultdict(list)
    for mark,j,w in data['weights']:
        upper=sum(edges[i+1] for i in mark)
        assert type(w)==int
        assert upper<D or (terminal_switch and
              (w>0 or (len(mark)>=2 and h-upper>=2*edges[j])))
        rules[tuple(mark)].append((j,w))
    fs,Fs=sieve_chords(ng,up(D,edges[0])+1)
    def price(t,j,w):
        z=edges[j]
        y=D-t
        i,r=divmod(y*ng,z)
        # The numerators have |A''|, |B''| <=4 between integer knots.
        # Chord interpolation therefore incurs <=S/(2*ng^2).
        error=up(S,2*ng**2)
        if w>0:
            g=np.maximum(0,(fs[i]*(z-r)+fs[i+1]*r)//z-error)
            assert int(np.max(g))*h<2**62
            return g*h//y
        g=up(Fs[i]*(z-r)+Fs[i+1]*r,z)+error
        assert int(np.max(g))*h<2**62
        return up(g*h,y)
    total=sum(w*int(price(0,j,w)) for j,w in rules.pop((),[]))
    keys=sorted(rules)
    for k in range(0,len(keys),chunk):
        group=set(keys[k:k+chunk]);prev={};maxlen=max(map(len,group))
        needed={q for m in group for d in range(1,len(m)+1) for q in combinations(m,d)}
        for d in range(1,maxlen+1):
            cur={}
            for m in sorted(q for q in needed if len(q)==d):
                low=sum(edges[i] for i in m);hi=sum(edges[i+1] for i in m)
                t=np.arange(low,hi,dtype=np.int64)
                ml,mu,width=cell_curves(m,t,prev,edges,h)
                assert int(ml.min())>=0 and int(mu.max())*len(mu)<2**62
                if d<maxlen:
                    cur[m]=low,np.r_[np.int64(0),np.cumsum(ml)],np.r_[np.int64(0),np.cumsum(mu)],width
                for j,w in rules[m] if m in group else ():
                    ts=t
                    if terminal_switch and w>0:
                        # Above this grid line the linear lower sieve is zero.
                        ts=t[:max(0,D-2*edges[j]-low)]
                    if terminal_switch and w<0 and len(m)>=2 and h-hi>=2*edges[j]:
                        # Switch the whole upper tail on a grid line while the
                        # direct sieve still has a fixed positive level margin.
                        # omega((1-t)/z)<=4/7, z=edges[j]/h. The switched
                        # multiplier in units of U depends on the window.
                        split=min(len(t),max(0,D-up(7*edges[j],9)-low))
                        if split<len(t):
                            multiplier = (2*eta/(eta-5000) if switching_multiplier is None
                                          else Fraction(switching_multiplier))
                            assert multiplier > 0
                            switched=Fraction(4*h,7*edges[j])*multiplier
                            density_sum=int(mu[split:].sum())
                            total+=w*up(density_sum*switched.numerator,h*switched.denominator)
                        ts=t[:split]
                    if not len(ts):
                        continue
                    yl=D-ts-1;smax=up(D-ts,edges[j])
                    assert int(yl.max())**3<2**62
                    assert S*h*(4+8*int(smax.max())+4*int(smax.max())**2)<2**62
                    spread=up(S*h*(2+4*smax),yl**2)
                    # Trapezoid bound, dropping a factor 12 conservatively.
                    bend=up(S*h*(4+8*smax+4*smax**2),yl**3)
                    pair=price(ts,j,w)+price(ts+1,j,w)
                    f=np.maximum(0,pair//2-bend) if w>0 else up(pair,2)+bend
                    g=(ml if w>0 else mu)[:len(ts)]
                    assert int(g.max())*(2+int(f.max())//S)<2**62
                    high=g*(f//S)+(g//S)*(f%S);rem=(g%S)*(f%S)
                    val=high+(rem//S if w>0 else up(rem,S))
                    # Grüss' bound on |E(gp)-E(g)E(p)|. Split the integer
                    # multiplication to keep the product of remainders <S^2.
                    active_width=width[:len(ts)]
                    maxwidth=int(active_width.max());maxspread=int(spread.max())
                    assert maxwidth*(2+maxspread//S)<2**62
                    top=active_width*(spread//S)+(active_width//S)*(spread%S)+up((active_width%S)*(spread%S),S)
                    cov=up(top,4)
                    val=np.maximum(0,val-cov) if w>0 else val+cov
                    step=(2**62-1)//(1+int(val.max()));assert step>=1
                    s=sum(int(val[z:z+step].sum()) for z in range(0,len(val),step))
                    total+=w*(s//h if w>0 else up(s,h))
            prev=cur
    print('direct lower in 1/10^13',total,'eta',eta,'mesh',h,'sieve grid',ng,flush=True)
    return total
