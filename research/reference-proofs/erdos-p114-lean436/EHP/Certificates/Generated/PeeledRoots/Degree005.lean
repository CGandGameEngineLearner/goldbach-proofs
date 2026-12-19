module

public import EHP.Certificates.Generated.PeeledRoots.Degree004
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace EHP.Certificates.PeeledRoots

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def caps5 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 83736082063114736229181289672851562500000000000000, 49847726917340261739799846035411855273287143956890, 22758225775717817376279359995169493752781410964870, 2102376515077858418132042493780091801642624569503]

def cover5 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (23/32), .translated (93/128) (1/4) (47/64), .translated (47/64) (1/4) (559/768), .translated (95/128) (1/4) (277/384), .translated (3/4) (1/4) (183/256), .translated (97/128) (1/4) (17/24), .translated (99/128) (1/4) (539/768), .translated (101/128) (1/4) (529/768), .translated (103/128) (1/4) (173/256), .translated (53/64) (1/2) (253/384), .translated (111/128) (1/2) (119/192), .translated (119/128) (1/2) (71/128), .translated (1) (1/2) (173/384)]
  | 3 => .intervals [.newton (103/128), .translated (13/16) (1/2) (253/384), .translated (107/128) (1/2) (31/48), .translated (113/128) (1/2) (233/384), .translated (31/32) (1/2) (203/384), .translated (1) (3/4) (47/128)]
  | 4 => .mean
  | 5 => .mean
  | _ => .mean

private theorem cert5_2 : (cover5 2).valid 4 2 caps4 caps5 := by
  decide +kernel

private theorem cert5_3 : (cover5 3).valid 4 3 caps4 caps5 := by
  decide +kernel

private theorem cert5_4 : (cover5 4).valid 4 4 caps4 caps5 := by
  decide +kernel

private theorem cert5_5 : (cover5 5).valid 4 5 caps4 caps5 := by
  decide +kernel

theorem checked5 (j : ℕ) (hl : 2≤j) (hh : j≤5) :
    (cover5 j).valid 4 j caps4 caps5 := by
  interval_cases j
  · exact cert5_2
  · exact cert5_3
  · exact cert5_4
  · exact cert5_5

end EHP.Certificates.PeeledRoots
