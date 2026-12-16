module

public import EHP.Certificates.Generated.PeeledRoots.Degree008
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace EHP.Certificates.PeeledRoots

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def caps9 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 58068442544233535679162991473283955064484828353425, 33440921098100251151224968103506196034479745845224, 21662393221591783977833517467148876406742068874520, 11747964616750519698130855069465407050105923850506, 2398263243115630779501932916763522366378143742960, 263748294634953346475523250496373294443873720770, 16919957315560260872178807447804291406458411649, 482421159169739140426504931081010789110096418]

def cover9 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (1/2), .translated (35/64) (1/8) (23/28), .translated (77/128) (1/4) (151/192), .translated (43/64) (1/4) (281/384), .translated (95/128) (1/4) (127/192), .translated (103/128) (1/4) (227/384), .translated (55/64) (3/8) (263/512), .translated (29/32) (3/8) (563/1280), .translated (15/16) (1/2) (59/160), .translated (123/128) (1/2) (5/16), .translated (125/128) (5/8) (203/768), .translated (63/64) (5/8) (173/768), .translated (127/128) (3/4) (13/64), .translated (1) (3/4) (155/896)]
  | 3 => .intervals [.newton (21/32), .translated (103/128) (1/4) (65/96), .translated (117/128) (3/8) (263/512), .translated (31/32) (1/2) (227/640), .translated (63/64) (5/8) (47/192), .translated (127/128) (3/4) (13/64), .translated (1) (3/4) (155/896)]
  | 4 => .intervals [.newton (15/32), .translated (61/128) (1/8) (377/448), .translated (31/64) (1/8) (1499/1792), .translated (1/2) (1/8) (745/896), .translated (67/128) (1/8) (23/28), .translated (9/16) (1/8) (1445/1792), .translated (81/128) (1/4) (37/48), .translated (49/64) (1/4) (269/384), .translated (61/64) (3/8) (145/256), .translated (1) (5/8) (109/384)]
  | 5 => .intervals [.newton (51/128), .translated (13/32) (1/8) (227/256), .translated (53/128) (1/8) (395/448), .translated (55/128) (1/8) (1571/1792), .translated (29/64) (1/8) (1553/1792), .translated (63/128) (1/8) (109/128), .translated (35/64) (1/8) (1481/1792), .translated (41/64) (1/4) (151/192), .translated (53/64) (1/4) (133/192), .translated (1) (3/8) (617/1280)]
  | 6 => .mean
  | 7 => .mean
  | 8 => .mean
  | 9 => .mean
  | _ => .mean

private theorem cert9_2 : (cover9 2).valid 8 2 caps8 caps9 := by
  decide +kernel

private theorem cert9_3 : (cover9 3).valid 8 3 caps8 caps9 := by
  decide +kernel

private theorem cert9_4 : (cover9 4).valid 8 4 caps8 caps9 := by
  decide +kernel

private theorem cert9_5 : (cover9 5).valid 8 5 caps8 caps9 := by
  decide +kernel

private theorem cert9_6 : (cover9 6).valid 8 6 caps8 caps9 := by
  decide +kernel

private theorem cert9_7 : (cover9 7).valid 8 7 caps8 caps9 := by
  decide +kernel

private theorem cert9_8 : (cover9 8).valid 8 8 caps8 caps9 := by
  decide +kernel

private theorem cert9_9 : (cover9 9).valid 8 9 caps8 caps9 := by
  decide +kernel

theorem checked9 (j : ℕ) (hl : 2≤j) (hh : j≤9) :
    (cover9 j).valid 8 j caps8 caps9 := by
  interval_cases j
  · exact cert9_2
  · exact cert9_3
  · exact cert9_4
  · exact cert9_5
  · exact cert9_6
  · exact cert9_7
  · exact cert9_8
  · exact cert9_9

end EHP.Certificates.PeeledRoots
