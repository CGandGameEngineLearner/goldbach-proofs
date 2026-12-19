"""Integer enclosures for separate direct and switching levels in moving windows."""
import argparse
import json
from fractions import Fraction as F
from pathlib import Path
from chen_paid_slices import debit
from ml_pointwise_mean import verify
from pw_step_certificate import credit, direct_cost
from pw_step_free import free_credit
from pw_step_tuned import bands, split


def certify(c, multiplier, fine):
    root = Path(__file__).resolve().parent
    data = json.loads((root / "ml_pointwise_ml_all.json").read_text())
    shifts = json.loads((root / "chen_slice_advances.json").read_text())
    levels = {(tuple(m), j): c-F(v) for m, j, v in shifts}
    assert all(value <= c for value in levels.values())
    mesh, chords, trim_grid, tag_grid = ((300000, 40000, 24000, 40000) if fine
                                          else (100000, 16000, 8000, 12000))
    mixed = verify(data, 20000*c, mesh, chords, 96, True, switching_multiplier=multiplier)
    band = bands()
    coarse = dict(data, edges=data["edges"][:-1] + [band[-1][1], 1000])
    tagged = len(data["edges"])-2
    tag_credit = credit(coarse, tag_grid, 14, band, marked=tagged)
    tag_cost = direct_cost(c, band, tag_grid)
    fine_data, reserve = split(data)
    trim_cost = debit(data, 3*trim_grid, c, c, trim_grid, row_levels=levels)
    trim_credit = free_credit(fine_data, trim_grid, 14, c, reserve, row_levels=levels)
    base_upper = 4792631429917  # prior directed switching certificate, scale 10^13
    direct = int(mixed-tag_cost-trim_cost)
    integral = int(base_upper-tag_credit-trim_credit)
    margin = (direct-multiplier*integral)//1
    print(f"level={c} K={multiplier} mixed={mixed} tag_cost={tag_cost} trim_cost={trim_cost}")
    print(f"base_upper={base_upper} tag_credit={tag_credit} trim_credit={trim_credit}")
    print(f"direct_lower={direct} switching_upper={integral} net_lower={margin} scale=10000000000000")
    return margin


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("level", type=F)
    parser.add_argument("--multiplier", type=F)
    parser.add_argument("--fine", action="store_true")
    args = parser.parse_args()
    k = args.multiplier if args.multiplier is not None else 2/args.level
    certify(args.level, k, args.fine)
