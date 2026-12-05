"""Reproduce the critical-endpoint certificate for the original fixed Richert weight."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
import json
from critical_dispersion_certificate import weight
from far_common_rows import refine
from far_fixed_loss import loss
from far_fixed_reference import reference
from far_fixed_triples import higher_orders
from far_same_boxes import discover
from far_same_mix import ROOT, cancellation
from ml_pointwise_mean import verify
from pw_step_free import free_credit
from t24_step import switch_units


class Triples:
    def __contains__(self, path):
        return len(path) == 3


DIRECT = 20959719711133000  # lower, units 1e-16


FREE = 1618699355871        # lower, units 1e-16


RESIDUAL = 652312622021     # upper, units 1e-13


REFERENCE = F(729530695, 10**9)


OTHER = (676483356992, 767901826060)  # source bounds, upper in 1e-13


MIX = {4: 7584340310, 5: 2191216654, 6: 4957621495, 7: 3159886557}


TRIM = {4: 20213819465, 5: 571401577, 6: 1563856365}


BOXES = {7: (1600000, 1038988198), 8: (1000000, 1346360300),
         9: (200000, 272798319), 10: (200000, 91529794)}


CO = (650, 175)


LEVEL = F(297, 800)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("part", choices=["types", "other", "direct", "reference", "triples",
                                      "convexity", "trim", "boxes", "free", "total"])
    ap.add_argument("--order", type=int)
    args = ap.parse_args()
    old, alt, trim = [json.loads((ROOT / (name + ".json")).read_text()) for name in
                      ("fixed_richert_e", "far_alt_259", "far_same_low6")]
    data, sources = [trim, alt], [old, alt]
    edges = sorted(set(old["edges"]) | set(alt["edges"]))
    assert trim["edges"] == old["edges"]
    before, after = [{(tuple(m), j): w for m, j, w in t["weights"]} for t in (old, trim)]
    changed = [a for a in set(before) | set(after) if before.get(a, 0) != after.get(a, 0)]
    assert len(changed) == 14 and all(after.get(a, 0) < before.get(a, 0) for a in changed)
    r = args.order
    if args.part == "types":
        merged = refine(data, CO)
        rules = [(Counter(m), j, w) for m, j, w in merged["weights"]]
        good = max(weight(p, rules) for degree in (1, 2)
                   for p in combinations_with_replacement(range(len(edges)-1), degree))
        max_product = max(sum(edges[i+1] for i in m) for m, _, _ in merged["weights"])
        assert good <= 8250000 and F(max_product, 1000) < LEVEL
        print("good weight / 1e7", good, "marked endpoint / 1000", max_product)
    elif args.part == "other":
        for index, (t, upper) in enumerate(zip(sources, OTHER)):
            orders = set(range(4, 1+1000//t["edges"][0]))
            value = higher_orders(t) if index == 0 else switch_units(t, 8000, set(), orders)
            print("higher-order source upper / 1e13", value, flush=True)
            assert value <= upper
    elif args.part == "direct":
        value = verify(refine(data, CO), 20000*LEVEL, 200000, 20000, 48, False)
        assert value >= DIRECT
        print("direct lower / 1e16", value)
    elif args.part == "reference":
        lo, hi = reference(4000)
        assert hi <= REFERENCE
        print("reference upper", hi)
    elif args.part == "triples":
        value = loss(data, CO, 8000)
        assert value <= F(RESIDUAL, 10**13)
        print("residual upper", value)
    elif args.part in ("convexity", "trim"):
        debits = MIX if args.part == "convexity" else TRIM
        use_trim = None if args.part == "convexity" else trim
        for degree in debits if r is None else [r]:
            value = cancellation(edges, sources, CO, 2000, degree, trim=use_trim)
            assert value >= debits[degree]
            print(args.part, degree, value, flush=True)
    elif args.part == "boxes":
        for degree in BOXES if r is None else [r]:
            draws, expected = BOXES[degree]
            cells = discover(edges, sources, degree, draws, 8470+degree, trim, CO, degree == 7)
            value = sum(m*gain//10**7 for _, _, _, m, gain in cells)
            assert value >= expected
            print("selected disjoint cells, credit / 1e13", degree, len(cells), value, flush=True)
    elif args.part == "free":
        value = free_credit(refine(data, CO), 2000, 7, LEVEL, {}, excluded=Triples())
        assert value >= FREE
        print("zero lower-sieve price, savings / 1e16", value)
    else:
        source = sum(F(a,1000)*x for a,x in zip(CO, OTHER)) / 10**13
        for limit in (8, 10):
            gain = sum(MIX.values()) + sum(TRIM.values()) + sum(d for k,(_,d) in BOXES.items() if k<=limit)
            debit = source + F(RESIDUAL-gain, 10**13) - F(FREE, 10**16)
            lower = F(DIRECT,10**16) - 2*debit/LEVEL
            assert lower > 2*REFERENCE
            print("through degree", limit, "sufficient threshold", lower/REFERENCE,
                  "lower margin on 0.825 R2 / U at factor 2", lower-2*REFERENCE)


if __name__ == "__main__":
    main()
