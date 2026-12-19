"""Use extra divisor tests while keeping the previous Richert triple sum fixed."""
from collections import Counter
from itertools import combinations_with_replacement
from critical_dispersion_certificate import weight
from t24_step import switch_units


SCALE = 10**13


def upper_table(data):
    edges = data['edges']
    assert data['majorant'] and edges[0] <= 71
    rules = [(Counter(m), j, w) for m, j, w in data['weights']]
    good_min = min(
        weight(p, rules)
        for r in (1, 2)
        for p in combinations_with_replacement(range(len(edges)-1), r)
        if sum(edges[i] for i in p) <= 1000 <= sum(edges[i+1] for i in p)
    )
    adjustment = max(0, -good_min)
    if adjustment:
        data = dict(data, weights=data['weights'] + [[[], 0, adjustment]])
    return data, adjustment


def higher_orders(data):
    """Add disjoint factor counts, retaining only their required parent curves."""
    if all(w <= 0 for _, _, w in data['weights']):
        return 0
    max_order = 1000 // data['edges'][0]
    cutoffs = [4, 7, 9, 11, 14, max_order+1]
    total = 0
    for start, stop in zip(cutoffs, cutoffs[1:]):
        orders = set(range(start, min(stop, max_order+1)))
        if orders:
            total += switch_units(data, 12000, set(), orders)
    return total
