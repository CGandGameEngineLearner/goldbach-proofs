module

public import EHP.Certificates.Generated.PeeledRoots.Degree003
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace EHP.Certificates.PeeledRoots

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def caps4 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 94088894128799438476562500000000000000000000000000, 55807261051587915851271372362711073250297864023317, 11112414929549715515761406247641354371475298322690]

def cover4 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (13/16), .translated (105/128) (1/3) (11/16), .translated (53/64) (1/3) (87/128), .translated (107/128) (1/3) (43/64), .translated (109/128) (1/2) (53/80), .translated (7/8) (1/2) (51/80), .translated (117/128) (1/2) (3/5), .translated (125/128) (1/2) (43/80), .translated (1) (3/4) (41/104)]
  | 3 => .intervals [.newton (27/32), .translated (109/128) (1/2) (13/20), .translated (111/128) (1/2) (51/80), .translated (115/128) (1/2) (49/80), .translated (123/128) (1/2) (9/16), .translated (1) (2/3) (7/16)]
  | 4 => .mean
  | _ => .mean

private theorem cert4_2 : (cover4 2).valid 3 2 caps3 caps4 := by
  decide +kernel

private theorem cert4_3 : (cover4 3).valid 3 3 caps3 caps4 := by
  decide +kernel

private theorem cert4_4 : (cover4 4).valid 3 4 caps3 caps4 := by
  decide +kernel

theorem checked4 (j : ℕ) (hl : 2≤j) (hh : j≤4) :
    (cover4 j).valid 3 j caps3 caps4 := by
  interval_cases j
  · exact cert4_2
  · exact cert4_3
  · exact cert4_4

end EHP.Certificates.PeeledRoots
