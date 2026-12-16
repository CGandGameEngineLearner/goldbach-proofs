module

public import EHP.Certificates.Generated.PeeledRoots.Degree002
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace EHP.Certificates.PeeledRoots

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def caps3 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 104151916503906250000000000000000000000000000000000, 45621813707804698721893346656983290717381254387909]

def cover3 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (115/128), .translated (29/32) (1/2) (167/256), .translated (117/128) (1/2) (41/64), .translated (59/64) (1/2) (161/256), .translated (15/16) (1/2) (79/128), .translated (61/64) (1/2) (19/32), .translated (125/128) (3/4) (91/160), .translated (1) (3/4) (31/64)]
  | 3 => .mean
  | _ => .mean

private theorem cert3_2 : (cover3 2).valid 2 2 caps2 caps3 := by
  decide +kernel

private theorem cert3_3 : (cover3 3).valid 2 3 caps2 caps3 := by
  decide +kernel

theorem checked3 (j : ℕ) (hl : 2≤j) (hh : j≤3) :
    (cover3 j).valid 2 j caps2 caps3 := by
  interval_cases j
  · exact cert3_2
  · exact cert3_3

end EHP.Certificates.PeeledRoots
