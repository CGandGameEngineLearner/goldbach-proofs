module

public import EHP.Certificates.Generated.PeeledRoots.Degree011
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace EHP.Certificates.PeeledRoots

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def caps12 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 55624642596782717576531393590498516877351187550115, 33342716576441604704016484057160021650373055323126, 15948987232355007995530613332293905656326546209184, 9050217186413516400862976533274336466153883680176, 3957328187704085326613971594009477299294604482885, 774535244632943439472859233055572795951693127510, 93164843705848662369233452782858544547692110219, 7968937105966013375180348369075232618911308718, 460100294801732873855678312302265162754694499, 16099807362367306104544695650579647377517479, 258208355182950123565317802966699502462110]

def cover12 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (61/128), .translated (77/128) (2/11) (115/144), .translated (93/128) (2/11) (11/16), .translated (107/128) (3/11) (571/1024), .translated (29/32) (4/11) (17/40), .translated (61/64) (5/11) (31/96), .translated (125/128) (1/2) (25/104), .translated (63/64) (7/11) (191/1024), .translated (127/128) (7/11) (85/512), .translated (1) (3/4) (41/296)]
  | 3 => .intervals [.newton (21/32), .translated (55/64) (1/4) (19/30), .translated (123/128) (4/11) (11/28), .translated (127/128) (1/2) (47/208), .translated (1) (3/4) (41/296)]
  | 4 => .intervals [.newton (49/128), .translated (25/64) (1/11) (557/640), .translated (51/128) (1/11) (277/320), .translated (13/32) (1/11) (551/640), .translated (27/64) (1/11) (137/160), .translated (7/16) (1/11) (271/320), .translated (15/32) (2/11) (5/6), .translated (67/128) (2/11) (29/36), .translated (39/64) (2/11) (109/144), .translated (93/128) (2/11) (49/72), .translated (111/128) (3/11) (571/1024), .translated (1) (4/11) (107/280)]
  | 5 => .intervals [.newton (11/32), .translated (45/128) (1/11) (143/160), .translated (23/64) (1/11) (569/640), .translated (3/8) (1/11) (283/320), .translated (51/128) (1/11) (7/8), .translated (55/128) (1/11) (551/640), .translated (61/128) (2/11) (121/144), .translated (9/16) (2/11) (115/144), .translated (45/64) (2/11) (13/18), .translated (59/64) (1/4) (7/12), .translated (1) (5/11) (19/64)]
  | 6 => .intervals [.newton (5/16), .translated (41/128) (1/11) (73/80), .translated (21/64) (1/11) (581/640), .translated (11/32) (1/11) (289/320), .translated (47/128) (1/11) (143/160), .translated (13/32) (1/11) (563/640), .translated (59/128) (1/11) (137/160), .translated (71/128) (2/11) (13/16), .translated (93/128) (2/11) (35/48), .translated (1) (3/11) (571/1024)]
  | 7 => .mean
  | 8 => .mean
  | 9 => .mean
  | 10 => .mean
  | 11 => .mean
  | 12 => .mean
  | _ => .mean

private theorem cert12_2 : (cover12 2).valid 11 2 caps11 caps12 := by
  decide +kernel

private theorem cert12_3 : (cover12 3).valid 11 3 caps11 caps12 := by
  decide +kernel

private theorem cert12_4 : (cover12 4).valid 11 4 caps11 caps12 := by
  decide +kernel

private theorem cert12_5 : (cover12 5).valid 11 5 caps11 caps12 := by
  decide +kernel

private theorem cert12_6 : (cover12 6).valid 11 6 caps11 caps12 := by
  decide +kernel

private theorem cert12_7 : (cover12 7).valid 11 7 caps11 caps12 := by
  decide +kernel

private theorem cert12_8 : (cover12 8).valid 11 8 caps11 caps12 := by
  decide +kernel

private theorem cert12_9 : (cover12 9).valid 11 9 caps11 caps12 := by
  decide +kernel

private theorem cert12_10 : (cover12 10).valid 11 10 caps11 caps12 := by
  decide +kernel

private theorem cert12_11 : (cover12 11).valid 11 11 caps11 caps12 := by
  decide +kernel

private theorem cert12_12 : (cover12 12).valid 11 12 caps11 caps12 := by
  decide +kernel

theorem checked12 (j : ℕ) (hl : 2≤j) (hh : j≤12) :
    (cover12 j).valid 11 j caps11 caps12 := by
  interval_cases j
  · exact cert12_2
  · exact cert12_3
  · exact cert12_4
  · exact cert12_5
  · exact cert12_6
  · exact cert12_7
  · exact cert12_8
  · exact cert12_9
  · exact cert12_10
  · exact cert12_11
  · exact cert12_12

end EHP.Certificates.PeeledRoots
