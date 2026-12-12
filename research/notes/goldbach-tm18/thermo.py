"""Unit tests for an alternative unbounded-length descending trial machine.
A binary tape is represented by the finite set of positions currently marked.
The tests exercise exits only, not the entire 18-state conjecture."""
from math import isqrt
ROWS='A0RK1RA B0LM1RB C---0LO F1RF1LM G0LH0LG H1LI1LH I0RA0RL K0RN1RX L0RF1RL M0RB1LG N1RN1RB O???0RJ X0RO??? J1RB1RC'
CARD={w[0]:w[1:] for w in ROWS.split()}
def go(s,h,w,target,limit):
    for j in range(limit):
        if j and (s==target or s=='C' and h not in w):return j,s,h,w
        b=3*(h in w);c,d,s=CARD[s][b:b+3]
        assert c in "01"
        (w.add if c=="1" else w.discard)(h)
        h+=1 if d=='R' else -1
    raise RuntimeError((s,h,w))
def tape(n,x,k,out):return (set(range(n+1))-set(range(x,x+k+1)))|out
def test(m):
    counts=[0]*4
    for n in range(1,m+1):
        for mask in range(4):
            u={i for b,i in enumerate((-2,n+2)) if (mask>>b)&1}
            raw=set(range(n+1))|u
            j,s,h,w=go('O',0,raw.copy(),'X',8*(n+3)**3)
            if n==1:
                assert (j,s,h,w)==(2,'C',2,raw-{0})
            else:
                d=n//next((p for p in range(2,isqrt(n)+1) if n%p==0),n)
                assert (s,h,w)==('X',n-d+2,raw-{n-d})
                _,s,h,w=go('O',0,raw.copy(),'I',2*n+10)
                assert (s,h,w)==('I',-1,tape(n,1,n-2,u))
            counts[0]+=1
    for n in range(2,17):
        for mask in range(4):
            u={i for b,i in enumerate((-2,n+2)) if (mask>>b)&1}
            for x in range(1,n):
                d=n-x
                for k in range(d):
                    w=tape(n,x,k,u)
                    if k==0:
                        _,s,h,v=go('I',-1,w.copy(),'X',4*n+8)
                        assert (s,h,v)==('X',x+2,w)
                    else:
                        _,s,h,v=go('I',-1,w.copy(),'I',4*n+8)
                        assert (s,h,v)==('I',x-1,tape(n,x+1,d-2,u))
                    counts[1]+=1
                    for y in range(x-1):
                        _,s,h,v=go('I',y,w.copy(),'I',4*n+8)
                        exp=tape(n,x,(k-1)%d,u)
                        assert (s,h,v)==('I',y-1,exp)
                        counts[2+(k==0)]+=1
    print(dict(zip(['full','decide','decrement','wrap'],counts)))
if __name__=='__main__':test(48)
