"""Recheck two 105-residue claims using only the Python standard library."""
from collections import Counter
from math import gcd
from pathlib import Path
import hashlib, os, subprocess, sys, tempfile

def require(cond, msg):
    if not cond: raise ValueError(msg)

def hits(p,q,L):
    return [i for i in range(L) if gcd(p+2*i,105)==gcd(q-2*i,105)==1]

def cm_hits(n,s,a,L):
    out=[]
    for i in range(L):
        x=(1<<s)*(2*(a+i)+1)
        y=(n+1+105-x%105)%105
        if gcd(x+104,105)==gcd(y,105)==1:
            out.append(i)
    return out

def best(H):
    return max(sum(i%3 == r for i in H) for r in range(3))

def display(d):
    return ' '.join(f'{k}:{v}' for k,v in sorted(d.items()))

def verify():
    hist=Counter(); small=Counter(); old=Counter()
    for p in range(105):
        # Covers each q mod 105 exactly once, with q>=65.
        for q in range(65,170):
            h=hits(p,q,33)
            hist[best(h)]+=1
            small[len([i for i in h if i<32])]+=1
            old[best([i for i in h if i<24])]+=1
            require(best(h)>=3, (p,q,h))
    require(min(hist)==3 and hist[3]==456 and sum(hist.values())==11025, hist)
    require(min(old)==2 and min(small)==2, (old,small))
    require(hits(105,359,23)==[11] and hits(11,57,24)==[10,13], 'Local24 controls')
    h=hits(115,177,33)
    require(h==[14,17,32],h)
    pairs=[(115+2*i,177-2*i) for i in h]
    require(len({tuple(sorted(t)) for t in pairs[:2]})==1 and
            len({tuple(sorted(t)) for t in pairs})==2,pairs)
    print('Local24 best class over 11025:',display(old))
    print('32 total hits over 11025:',display(small))
    print('33 best class over 11025:',display(hist))
    print('Sharpness: p=115 q=177',h,pairs)
    # Powers of 2 repeat mod 105 after 12 steps. Even n from 0 to 208
    # runs through all 105 residue classes because gcd(2,105)=1.
    require(pow(2,12,105)==1,'2^12')
    c=Counter()
    for s in range(1,13):
        for n in range(0,210,2):
            for a in range(105):
                h=cm_hits(n,s,a,33)
                c[best(h)]+=1
    require(c==Counter({k:12*v for k,v in hist.items()}), c)
    print('E05 33 best class over 132300:',display(c))
    h=cm_hits(374,1,31,33)
    require(h==[14,17,32],h)
    print('E05 sharpness: n=374 s=1 a=31',h,[(125+4*i,249-4*i) for i in h])
    print('Independent arithmetic tests: PASS')

def run(argv,wd):
    print('$',' '.join(argv),flush=True)
    p=subprocess.run(argv,cwd=wd,env=dict(os.environ,LEAN_PATH='.'),text=True,
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
    if p.stdout: print(p.stdout.rstrip())
    print('exit',p.returncode)
    require(p.returncode==0 and 'sorryAx' not in p.stdout, argv)
    return p.stdout

def proof():
    with tempfile.TemporaryDirectory() as td:
        dst=Path(td)
        version=run(['lean','--version'],td)
        require('version 4.36.0,' in version,'Expected Lean 4.36.0')
        for name in ('Local33','E05Short','Residues'):
            src=Path(__file__).with_name(name+'.lean')
            raw=src.read_bytes(); (dst/src.name).write_bytes(raw)
            print('SHA256',src.name,hashlib.sha256(raw).hexdigest())
            run(['lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],td)
            run(['leanchecker',name],td)
        print('Fresh builds and leanchecker replays: PASS')

if __name__=='__main__':
    verify()
    if '--lean' in sys.argv: proof()
