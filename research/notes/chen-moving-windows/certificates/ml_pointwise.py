"""Exact pointwise comparison of the fixed table with its baseline."""
import json
from collections import Counter
from math import comb
from pathlib import Path


HERE=Path(__file__).parent


def column(m,j,h,kind):
    """Return coefficients of an everywhere nonpositive difference."""
    rows=Counter()
    if kind=='partition':
        rows[m,j]-=1
        for s in range(h+1):
            rows[tuple(sorted(m+(j,)*s)),j+1]+=comb(m.count(j)+s,s)
    else:
        # The partial expansion of (1-1)^n is an upper bound for h even.
        sign=1 if h%2==0 else -1
        rows[m,j+1]+=sign
        for s in range(h+1):
            rows[tuple(sorted(m+(j,)*s)),j]-=sign*(-1)**s*comb(m.count(j)+s,s)
    return {k:v for k,v in rows.items() if v}


def check(path):
    data=json.loads(path.read_text())
    ref=json.loads((HERE/data['reference']).read_text())
    assert ref['edges']==data['edges']
    w=Counter({(tuple(m),j):v for m,j,v in ref['weights']})
    for m,j,v in data['removed']:
        assert w.pop((tuple(m),j))==v and v>=0, "removing a negative rule requires a separate switching bill"
    for m,j,h,kind,v in data['choices']:
        assert type(v)==int and v>=0 and kind in ('bonferroni','partition') and h>=0
        for k,a in column(tuple(m),j,h,kind).items():w[k]+=v*a
    assert {k:n for k,n in w.items() if n}=={(tuple(m),j):v for m,j,v in data['weights']}
    return data
