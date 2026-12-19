module

public import EHP.Certificates.Generated.PeeledRoots.Degree014
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace EHP.Certificates.PeeledRoots

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def caps15 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 54326805647381926471403329234043610841959588701996, 33325280274376641501536793051229336205075378445384, 12768571621798636037063181464547418008234188045862, 6937178317147449886810180032512409766640942391910, 2993787242354185362572093134411126847258021146867, 1143180462256463112293630625547085609545049482877, 203196071839704251344361180929296456911892868502, 24332777399331618499880733324866567417385169439, 2247831630423244203222238644329475050104865538, 157312032362183791953407421396142140814953149, 8073494090951182548288807872524615900177221, 286853582908196217739875923699577754491996, 6309327678614235516108565351359897822325, 64760869167197695828674009251833695893]

def cover15 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (15/32), .translated (5/8) (1/7) (149/192), .translated (99/128) (3/14) (223/352), .translated (113/128) (2/7) (151/320), .translated (121/128) (5/14) (253/768), .translated (125/128) (1/2) (233/1024), .translated (127/128) (9/14) (209/1280), .translated (1) (3/4) (173/1472)]
  | 3 => .intervals [.newton (21/32), .translated (57/64) (3/14) (77/128), .translated (125/128) (5/14) (367/1152), .translated (127/128) (9/14) (209/1280), .translated (1) (3/4) (173/1472)]
  | 4 => .intervals [.newton (43/128), .translated (11/32) (1/14) (2939/3328), .translated (45/128) (1/14) (731/832), .translated (23/64) (1/7) (671/768), .translated (3/8) (1/7) (111/128), .translated (51/128) (1/7) (41/48), .translated (7/16) (1/7) (641/768), .translated (1/2) (1/7) (77/96), .translated (37/64) (1/7) (3/4), .translated (43/64) (3/14) (1919/2816), .translated (25/32) (3/14) (1649/2816), .translated (113/128) (2/7) (37/80), .translated (31/32) (5/14) (253/768), .translated (1) (1/2) (47/256)]
  | 5 => .intervals [.newton (37/128), .translated (19/64) (1/14) (233/256), .translated (39/128) (1/14) (1507/1664), .translated (5/16) (1/14) (2999/3328), .translated (21/64) (1/14) (373/416), .translated (11/32) (1/14) (1477/1664), .translated (47/128) (1/14) (731/832), .translated (13/32) (1/7) (661/768), .translated (59/128) (1/7) (53/64), .translated (69/128) (1/7) (601/768), .translated (41/64) (1/7) (551/768), .translated (101/128) (3/14) (1739/2816), .translated (127/128) (2/7) (29/64), .translated (1) (3/4) (173/1472)]
  | 6 => .intervals [.newton (9/32), .translated (37/128) (1/14) (761/832), .translated (19/64) (1/14) (233/256), .translated (5/16) (1/14) (1507/1664), .translated (43/128) (1/14) (373/416), .translated (47/128) (1/14) (2939/3328), .translated (27/64) (1/7) (661/768), .translated (33/64) (1/7) (313/384), .translated (21/32) (1/7) (283/384), .translated (111/128) (3/14) (77/128), .translated (1) (5/14) (809/2304)]
  | 7 => .intervals [.newton (1/4), .translated (33/128) (1/14) (97/104), .translated (17/64) (1/14) (3089/3328), .translated (9/32) (1/14) (1537/1664), .translated (39/128) (1/14) (761/832), .translated (43/128) (1/14) (2999/3328), .translated (49/128) (1/14) (2939/3328), .translated (15/32) (1/7) (217/256), .translated (79/128) (1/7) (149/192), .translated (7/8) (3/14) (3613/5632), .translated (1) (5/14) (49/144)]
  | 8 => .mean
  | 9 => .mean
  | 10 => .mean
  | 11 => .mean
  | 12 => .mean
  | 13 => .mean
  | 14 => .mean
  | 15 => .mean
  | _ => .mean

private theorem cert15_2 : (cover15 2).valid 14 2 caps14 caps15 := by
  decide +kernel

private theorem cert15_3 : (cover15 3).valid 14 3 caps14 caps15 := by
  decide +kernel

private theorem cert15_4 : (cover15 4).valid 14 4 caps14 caps15 := by
  decide +kernel

private theorem cert15_5 : (cover15 5).valid 14 5 caps14 caps15 := by
  decide +kernel

private theorem cert15_6 : (cover15 6).valid 14 6 caps14 caps15 := by
  decide +kernel

private theorem cert15_7 : (cover15 7).valid 14 7 caps14 caps15 := by
  decide +kernel

private theorem cert15_8 : (cover15 8).valid 14 8 caps14 caps15 := by
  decide +kernel

private theorem cert15_9 : (cover15 9).valid 14 9 caps14 caps15 := by
  decide +kernel

private theorem cert15_10 : (cover15 10).valid 14 10 caps14 caps15 := by
  decide +kernel

private theorem cert15_11 : (cover15 11).valid 14 11 caps14 caps15 := by
  decide +kernel

private theorem cert15_12 : (cover15 12).valid 14 12 caps14 caps15 := by
  decide +kernel

private theorem cert15_13 : (cover15 13).valid 14 13 caps14 caps15 := by
  decide +kernel

private theorem cert15_14 : (cover15 14).valid 14 14 caps14 caps15 := by
  decide +kernel

private theorem cert15_15 : (cover15 15).valid 14 15 caps14 caps15 := by
  decide +kernel

theorem checked15 (j : ℕ) (hl : 2≤j) (hh : j≤15) :
    (cover15 j).valid 14 j caps14 caps15 := by
  interval_cases j
  · exact cert15_2
  · exact cert15_3
  · exact cert15_4
  · exact cert15_5
  · exact cert15_6
  · exact cert15_7
  · exact cert15_8
  · exact cert15_9
  · exact cert15_10
  · exact cert15_11
  · exact cert15_12
  · exact cert15_13
  · exact cert15_14
  · exact cert15_15

end EHP.Certificates.PeeledRoots
