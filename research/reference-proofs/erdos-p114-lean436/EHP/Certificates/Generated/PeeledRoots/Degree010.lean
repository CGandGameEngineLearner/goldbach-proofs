module

public import EHP.Certificates.Generated.PeeledRoots.Degree009
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace EHP.Certificates.PeeledRoots

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def caps10 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 57026903793506587058717635862995055794077415110345, 33383654992370203150100466285725948449717528105715, 19239777048013355564774229613198808839439300872273, 11015917678748892598773079365521508232231848691650, 3186338540461534842723216828044307724775917722255, 420499972347282724212895655301129359917640082119, 36417434094741575422594889315917669738825642216, 1868998413894871717864762089603164985313094289, 43163935655770709419509517080904503125013725]

def cover10 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (63/128), .translated (73/128) (2/9) (183/224), .translated (85/128) (2/9) (499/672), .translated (97/128) (1/4) (407/624), .translated (107/128) (1/3) (283/512), .translated (115/128) (1/3) (233/512), .translated (15/16) (4/9) (29/80), .translated (123/128) (1/2) (13/44), .translated (125/128) (5/9) (127/512), .translated (63/64) (5/9) (331/1536), .translated (127/128) (3/4) (47/248), .translated (1) (7/9) (163/1024)]
  | 3 => .intervals [.newton (21/32), .translated (53/64) (1/4) (103/156), .translated (15/16) (1/3) (119/256), .translated (63/64) (1/2) (13/44), .translated (127/128) (3/4) (47/248), .translated (1) (7/9) (163/1024)]
  | 4 => .intervals [.newton (7/16), .translated (57/128) (1/9) (109/128), .translated (29/64) (1/9) (867/1024), .translated (15/32) (1/9) (431/512), .translated (63/128) (1/9) (213/256), .translated (67/128) (2/9) (183/224), .translated (75/128) (2/9) (529/672), .translated (89/128) (2/9) (163/224), .translated (109/128) (1/4) (129/208), .translated (1) (1/3) (223/512)]
  | 5 => .intervals [.newton (49/128), .translated (25/64) (1/9) (907/1024), .translated (51/128) (1/9) (451/512), .translated (53/128) (1/9) (897/1024), .translated (7/16) (1/9) (887/1024), .translated (61/128) (1/9) (109/128), .translated (17/32) (1/9) (847/1024), .translated (41/64) (2/9) (131/168), .translated (27/32) (2/9) (227/336), .translated (1) (1/3) (57/128)]
  | 6 => .mean
  | 7 => .mean
  | 8 => .mean
  | 9 => .mean
  | 10 => .mean
  | _ => .mean

private theorem cert10_2 : (cover10 2).valid 9 2 caps9 caps10 := by
  decide +kernel

private theorem cert10_3 : (cover10 3).valid 9 3 caps9 caps10 := by
  decide +kernel

private theorem cert10_4 : (cover10 4).valid 9 4 caps9 caps10 := by
  decide +kernel

private theorem cert10_5 : (cover10 5).valid 9 5 caps9 caps10 := by
  decide +kernel

private theorem cert10_6 : (cover10 6).valid 9 6 caps9 caps10 := by
  decide +kernel

private theorem cert10_7 : (cover10 7).valid 9 7 caps9 caps10 := by
  decide +kernel

private theorem cert10_8 : (cover10 8).valid 9 8 caps9 caps10 := by
  decide +kernel

private theorem cert10_9 : (cover10 9).valid 9 9 caps9 caps10 := by
  decide +kernel

private theorem cert10_10 : (cover10 10).valid 9 10 caps9 caps10 := by
  decide +kernel

theorem checked10 (j : ℕ) (hl : 2≤j) (hh : j≤10) :
    (cover10 j).valid 9 j caps9 caps10 := by
  interval_cases j
  · exact cert10_2
  · exact cert10_3
  · exact cert10_4
  · exact cert10_5
  · exact cert10_6
  · exact cert10_7
  · exact cert10_8
  · exact cert10_9
  · exact cert10_10

end EHP.Certificates.PeeledRoots
