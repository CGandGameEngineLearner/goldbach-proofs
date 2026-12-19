"""Recompute the old grid bounds and the final constants at the published parameters."""
import argparse
from fractions import Fraction
import json
from pathlib import Path

import critical_dispersion_certificate as sieve
from chen_far_step import certify
from far_fixed_triples import higher_orders, upper_table
from far_upper_mix import proof
from ml_pointwise import check
from ml_pointwise_mean import cell_curves
from t24_step import rules_of


ROOT = Path(__file__).resolve().parent


def baseline():
    check(ROOT / "ml_pointwise_ml_all.json")
    table = json.loads((ROOT / "critical_dispersion_916.json").read_text())
    sieve.SCALE = 10**9
    # At price one, minus the returned margin equals the full switching integral.
    margin, good = sieve.certify(
        20000, 9148, 4574, 1000, table["edges"], rules_of(table),
        switch_cap=(1, 1), part="switch", mean_curves=cell_curves)
    assert -margin <= 4792631429917 and good <= 10000
    print("baseline numerator / 1e13", -margin, "and six pointwise corrections verified")


def upper_sources():
    for name, cap in [("fixed_richert_u1", 36290592023), ("far_good_y", 46718135514)]:
        table, _ = upper_table(json.loads((ROOT / (name + ".json")).read_text()))
        opposite = dict(table, weights=[[m, j, -w] for m, j, w in table["weights"]])
        value = higher_orders(opposite)
        assert value <= cap
        print(name, "higher-order numerator / 1e13", value, flush=True)


def windows():
    for level, multiplier, floor in [
        (".45675", "1893/430", 26765686971),
        (".45650", "967/220", 20935740599),
        (".45625", "79/18", 13192513588),
    ]:
        margin = certify(Fraction(level), Fraction(multiplier), True)
        assert margin >= floor


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("part", choices=["baseline", "upper-sources", "upper", "windows"])
    part = parser.parse_args().part
    if part == "baseline":
        baseline()
    elif part == "upper-sources":
        upper_sources()
    elif part == "upper":
        bound = proof(["fixed_richert_u1", "far_good_y"], [500, 500], 8000, 6,
                      Fraction(697,800), Fraction(1))
        assert bound <= Fraction(4696041, 10**6)
    else:
        windows()
