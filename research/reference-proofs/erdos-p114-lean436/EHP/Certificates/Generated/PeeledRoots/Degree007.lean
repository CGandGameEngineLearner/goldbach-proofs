module

public import EHP.Certificates.Generated.PeeledRoots.Degree006
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace EHP.Certificates.PeeledRoots

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def caps7 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 66758083140877598152424942263279445727482678983834, 33898976762156075851216985026928611066394216310006, 29133093418824321026833574236355199505037628874228, 8208987850418543386084089287458709138025658200371, 902781023910540348189166313368383277029105707728, 42549890366712558240522520307695870152665584566]

def cover7 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (37/64), .translated (75/128) (1/4) (127/160), .translated (19/32) (1/4) (151/192), .translated (39/64) (1/4) (187/240), .translated (81/128) (1/4) (367/480), .translated (85/128) (1/4) (713/960), .translated (45/64) (1/4) (137/192), .translated (95/128) (1/4) (65/96), .translated (101/128) (1/3) (487/768), .translated (27/32) (1/3) (445/768), .translated (57/64) (1/3) (33/64), .translated (121/128) (1/2) (113/256), .translated (127/128) (1/2) (177/512), .translated (1) (3/4) (149/704)]
  | 3 => .intervals [.newton (21/32), .translated (43/64) (1/4) (173/240), .translated (89/128) (1/4) (113/160), .translated (93/128) (1/4) (219/320), .translated (49/64) (1/3) (167/256), .translated (13/16) (1/3) (233/384), .translated (55/64) (1/3) (53/96), .translated (57/64) (1/2) (127/256), .translated (59/64) (1/2) (113/256), .translated (121/128) (1/2) (99/256), .translated (123/128) (1/2) (177/512), .translated (125/128) (2/3) (99/320), .translated (63/64) (2/3) (17/64), .translated (127/128) (3/4) (85/352), .translated (1) (3/4) (149/704)]
  | 4 => .intervals [.newton (17/32), .translated (69/128) (1/6) (53/64), .translated (71/128) (1/6) (1053/1280), .translated (37/64) (1/6) (1039/1280), .translated (5/8) (1/4) (127/160), .translated (23/32) (1/4) (3/4), .translated (113/128) (1/3) (127/192), .translated (1) (1/2) (233/512)]
  | 5 => .mean
  | 6 => .mean
  | 7 => .mean
  | _ => .mean

private theorem cert7_2 : (cover7 2).valid 6 2 caps6 caps7 := by
  decide +kernel

private theorem cert7_3 : (cover7 3).valid 6 3 caps6 caps7 := by
  decide +kernel

private theorem cert7_4 : (cover7 4).valid 6 4 caps6 caps7 := by
  decide +kernel

private theorem cert7_5 : (cover7 5).valid 6 5 caps6 caps7 := by
  decide +kernel

private theorem cert7_6 : (cover7 6).valid 6 6 caps6 caps7 := by
  decide +kernel

private theorem cert7_7 : (cover7 7).valid 6 7 caps6 caps7 := by
  decide +kernel

theorem checked7 (j : ℕ) (hl : 2≤j) (hh : j≤7) :
    (cover7 j).valid 6 j caps6 caps7 := by
  interval_cases j
  · exact cert7_2
  · exact cert7_3
  · exact cert7_4
  · exact cert7_5
  · exact cert7_6
  · exact cert7_7

end EHP.Certificates.PeeledRoots
