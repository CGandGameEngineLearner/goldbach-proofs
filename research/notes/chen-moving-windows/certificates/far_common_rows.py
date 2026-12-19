"""Sum the actual signed weights before applying upper/lower linear sieves."""
from collections import Counter
from itertools import product


def refine(data, coeff):
    edges=sorted(set.union(*(set(t['edges']) for t in data)))
    rows=Counter()
    for a,t in zip(coeff,data):
        idx=[edges.index(v) for v in t['edges']]
        children=[range(l,h) for l,h in zip(idx,idx[1:])]
        for mark,j,w in t['weights']:
            paths={tuple(sorted(p)) for p in product(*(children[i] for i in mark))}
            for p in paths:
                rows[p,idx[j]]+=a*w
    return dict(edges=edges,weights=[[m,j,w] for (m,j),w in sorted(rows.items()) if w])
