"""A short blank initialization and a single-hole 16-state and 18-state both-prime controller."""
T=dict(H='1LI1LH',A='0RK1RA',B='0LM0RB',C='---0RB',D='1LX1LD',
       E='1LJ1LE',F='1LM0RF',G='1LG0LH',I='0RA0RL',J='1LD1LJ',
       K='1RX1RN',L='1RF1RL',M='0LG1RC',N='0RB0RN',O='0LJ0RM',
       X='0RO0LE')
def pair(p,q):return set(range(p+q+3))-{p+1}
def divisor(n):return next(n//i for i in range(2,n+1) if n%i==0)

U=T|dict(J="1LD1LY",Y="0LQ1RY",Q="0RX0RE")

def run(p,q,t):
    x=0
    s='O' if p else 'H'
    w=pair(p,q) if p else set()
    if p>1:d,r=divisor(p),divisor(q)
    for n in range(200000):
        yield n,s,x,w
        idx=3*int(x in w)
        b,move,s=t[s][idx:idx+3]
        if b=='-':return
        if b=='1':w.add(x)
        else:w.discard(x)
        x+=1 if move=='R' else -1
    raise AssertionError(('timeout',p,q))

def relative(x,w):return {j-x for j in w}
def verify(p,q,t):
    if p>1:
        d,r=divisor(p),divisor(q)
        if d!=1:kind='L'
        elif r!=1:kind='R'
        else:kind='both'
    for n,s,x,w in run(p,q,t):
        if p==0:
            if n==15:
                assert s=='O' and x==-3 and relative(x,w)==pair(2,2)
                return 'boot',n
        elif p==1:
            if n==2:
                assert s=='C' and x==2 and relative(x,w)=={-1}|set(range(1,q+2))
                return 'edge',n
        elif s=='O' and x==p+q+4 and kind=='both':
            assert w==pair(p,q)-{p-1,p+q+1}
            phase=n
        elif s=='O' and n and x<=0:
            if kind=='both':
                assert x==-1
                assert relative(x,w)==pair(p+q,2)
                assert n-phase==p+q+(7 if t is T else 9)
            elif t is U:
                if kind=='L':
                    assert x==-1 and relative(x,w)==pair(p+1,q)
                elif p==2:
                    assert x==0 and relative(x,w)==pair(1,q+1)
                    kind='right p=2'
                else:
                    assert x==-1 and relative(x,w)==set(range(p+q+4))
            return kind,n
    raise AssertionError((p,q))
def check_halves(t):
    # Print the first return on the left, before the inverse checks.
    for p,q in ((4,2),(2,4),(3,4)):
        for n,s,x,w in run(p,q,t):
            if n and s=='O' and x<=0:break
        print('example',p,q,n,x,sorted(relative(x,w)))

def inverse(t,p,q):
    todo=[('O',frozenset(pair(p-1,q+1)))]
    seen=set(todo)
    for s,w in todo:
        assert (s,w)!=('O',pair(p,q))
        for a,r in t.items():
            for bit in (0,1):
                val,dr,b=r[bit*3:bit*3+3]
                if b!=s:continue
                k=1 if dr=='R' else -1
                if (-k in w)!=(val=='1'):continue
                u=(a,frozenset({i+k for i in w if i!=-k}|({0} if bit else set())))
                if u in seen:continue
                if len(seen)>=3000:raise AssertionError('open search frontier')
                todo.append(u)
                seen.add(u)
    return len(seen)

if __name__=='__main__':
    if not __debug__:raise ValueError('Do not run with -O')
    for t in (T,U):
        assert len(t)==(16 if t is T else 18) and next(iter(t))=='H' and t['C'][:3]=='---'
        print('states',len(t),verify(0,0,t))
        results={}
        for p in range(1,41):
            for q in range(2,41):
                if t is T and p>1 and not (divisor(p)==divisor(q)==1):continue
                k,n=verify(p,q,t)
                results.setdefault(k,[]).append((n,p,q))
        print({k:len(v) for k,v in results.items()})
        check_halves(t)

        print('closed predecessor sets',inverse(t,4,2),inverse(t,3,4))
