"""A 19-state variant of the Cryptids Goldbach19 machine.
Uses a two-way marker move instead of erasing and restoring whole blocks.
Reference: Teruhashisama/Gemini-neon, google-deepmind/cryptids, goldbach_19.
Independent standard library replay. No macro jumps."""
from collections import Counter
from math import isqrt
ROWS='A1LK1LA B0RM1LB C---1RD D0RO0LE E1LS0LN F1RM1LF G0RH1RG H1RI1RH I0LA0LL J1LQ1RC K1RP1RJ L0LF1LL M0LB0RG N1LB1LN O0RE0RJ P0RR1RP Q0RD0LK R0LJ1LE S1LI0LQ'
T={x[0]:x[1:] for x in ROWS.split()}
def prime(x): return x>=2 and all(x%d for d in range(2,isqrt(x)+1))
def pair(p,q): return ((1<<(p+q+3))-1)^(1<<(p+1))
def output(q): return (1|(((1<<(q+1))-1)<<2))
def run(M,s,h,t,u,b,x,cap=500000):
    for i in range(cap+1):
        if (s,h,t)==(u,b,x): return i
        j=(t>>h&1)*3; w,d,s=M[s][j:j+3]
        if w=='-':break
        if w=='0':t&=~(1<<h)
        else:t|=1<<h
        h+=1 if d=='R' else -1
        assert h>=0
    raise AssertionError((i,s,h,t,u,b,x))
def replay(M=T,N=28):
    assert len(M)==19 and M["C"][:3]=='---'
    print("boot",run(M,'A',20,0,'O',18,pair(2,2)<<18,100))
    counts=Counter()
    for p in range(1,N+1):
        for q in range(2,N+1):
            if p==1:case,s,h,w='halt','C',22,output(q)<<21
            elif not prime(p):case,s,h,w='L','O',20,pair(p-1,q+1)<<20
            elif not prime(q):case,s,h,w='R','O',21,pair(p-1,q+1)<<21
            else:case,s,h,w='D','O',21,pair(p+q,2)<<21
            a=run(M,'O',20,pair(p,q)<<20,s,h,w)
            assert a>=1
            counts[case]+=1
    print("pairs",sum(counts.values()),dict(counts))
ORIG="A1LK1LA B0RM0LB C---1RD D0RO0LE E1LS1LN F1RM0LF G1RG0RH H1RI1RH I0LA0LL J1LQ1RC K1RP1RJ L1LF1LL M0RG1LB N0LB0LN O0RE0RJ P0RR1RP Q0RD0LK R0LJ1LE S1LI0LQ"
OLD={x[0]:x[1:] for x in ORIG.split()}
def measure(M,s,h,t,goal):
    writes=0
    steps=0
    while steps<5000:
        b=(t>>h)&1
        a,l,s=M[s][3*b:3*b+3]
        assert a!='-'
        if int(a)!=b:t^=1<<h;writes+=1
        h+=1 if l=='R' else -1
        steps+=1
        if s=='I':
            assert (h,t)==goal
            return steps,writes
    raise AssertionError("overrun")
def timing(size=20):
    count=0
    for d in range(2,size+1):
        for k in range(d-1):
            for exterior in range(4):
                v=(((1<<(d+2))-1)<<2)|(exterior&1)|((exterior>>1)<<(d+5))
                args=('D',d+3,v^(1<<(k+2)),(d+4,v^4^(1<<(d+2))))
                assert measure(T,*args)==(2*d+5,5),(d,k,measure(T,*args))
                assert measure(OLD,*args)==(2*d+5,2*d+1),(d,k,measure(OLD,*args))
                count+=1
        for r in range(d):
            for tail in (0,1,2,9):
                for exterior in range(4):
                    y=d+2+tail
                    v=((((1<<(y+1))-1)<<2)|(exterior&1)|((exterior>>1)<<(y+4)))^(1<<(d+2))
                    args=('I',y+2,v^(1<<(r+2)),(y+3,v^(1<<((r+1)%d+2))))
                    steps=2*y+5 if r==d-1 else 2*(y-r)+1
                    assert measure(T,*args)==(steps,4),(d,r,y,measure(T,*args))
                    u=2*d+4 if r==d-1 else 2*(d-r)+2
                    assert measure(OLD,*args)==(steps,u),(d,r,y,measure(OLD,*args))
                    count+=1
    print("timing checks",count)
if __name__=='__main__':
    timing()
    replay()
