"""Finite checks for the table in Controllers.lean. Run under python without -O."""
from pathlib import Path
import re
if not __debug__:
    raise ValueError("enable assertions")
T = dict(re.findall(r'-- ([A-Z]) ([01A-Z-]{6})',Path(__file__).with_name("Controllers.lean").read_text(encoding="utf-8-sig").split("namespace GoldbachPartial.Fifteen")[1].split("end GoldbachPartial.Fifteen")[0]))
assert len(T)==15 and T["C"][:3]=="---"
def pair(p,q):
    return 'O',frozenset(range(p+q+3))-{p+1}
def step(c):
    s,w=c
    i=3*int(0 in w)
    a,d,z=T[s][i:i+3]
    if a=='-':return None
    m=1 if d=='R' else -1
    t=(w-{0})|({0} if a=='1' else set())
    return z,frozenset(x-m for x in t)
def prior(c):
    s,w=c
    for k,row in T.items():
        for b in (0,1):
            a,l,v=row[3*b:3*b+3]
            if v!=s:continue
            d=1 if l=='R' else -1
            if (-d in w)!=(a=='1'):continue
            u=frozenset(i+d for i in w if i!=-d)
            if b:u=u|{0}
            assert step((k,u))==c
            yield k,u
def audit():
    dist={pair(2,2):0}
    queue=list(dist)
    for c in queue:
        for p in prior(c):
            if p not in dist:
                dist[p]=dist[c]+1
                queue.append(p)
    assert all(p in dist for c in dist for p in prior(c))
    info=len(dist),max(dist.values()),min(len(w) for s,w in dist)
    assert info==(107,72,2)
    print('inverse closure, max distance, min ones:',info)
    z=pair(3,2)
    for t in range(68):
        assert z!=pair(5,2)
        if t==65:assert z==pair(1,6)
        if t==67:assert z==('C',frozenset({-1,*range(1,8)}))
        z=step(z)
    assert z is None
    print('C(3,2) -> C(1,6) at 65 -> halt at 67, no C(5,2)')
if __name__=="__main__":
    audit()
