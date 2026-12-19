module

public import EHP.Certificates.Generated.PeeledRoots.Degree010
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace EHP.Certificates.PeeledRoots

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def caps11 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 56248744976305252016609182254950981666000656119124, 33357923477568363136962108849694758274355278652402, 17404461619003541078735386951958367649540493465169, 10000122761637140480000026230766183881269756945886, 3946612078573503113620393498835031449858266773733, 593403179945938531347347981950846400318194070257, 62293006502827895375535165016884988486058583903, 4359507768411218096125352720056336236689662251, 183057223111955410292897447829365367906347355, 3493925202068127618057707095019666136818800]

def cover11 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (31/64), .translated (75/128) (1/5) (619/768), .translated (45/64) (1/5) (365/512), .translated (103/128) (1/4) (401/672), .translated (113/128) (3/10) (1721/3584), .translated (15/16) (2/5) (119/320), .translated (31/32) (1/2) (9/32), .translated (63/64) (1/2) (43/192), .translated (127/128) (7/10) (269/1536), .translated (1) (3/4) (161/1088)]
  | 3 => .intervals [.newton (21/32), .translated (27/32) (1/4) (31/48), .translated (61/64) (2/5) (103/240), .translated (63/64) (1/2) (97/384), .translated (127/128) (7/10) (269/1536), .translated (1) (3/4) (161/1088)]
  | 4 => .intervals [.newton (13/32), .translated (53/128) (1/10) (497/576), .translated (27/64) (1/10) (659/768), .translated (55/128) (1/10) (983/1152), .translated (57/128) (1/10) (1955/2304), .translated (15/32) (1/10) (1933/2304), .translated (65/128) (1/5) (105/128), .translated (37/64) (1/5) (1205/1536), .translated (11/16) (1/5) (553/768), .translated (107/128) (1/4) (103/168), .translated (1) (2/5) (141/320)]
  | 5 => .intervals [.newton (47/128), .translated (3/8) (1/10) (227/256), .translated (49/128) (1/10) (127/144), .translated (51/128) (1/10) (2021/2304), .translated (27/64) (1/10) (1999/2304), .translated (59/128) (1/10) (983/1152), .translated (33/64) (1/5) (1271/1536), .translated (5/8) (1/5) (199/256), .translated (103/128) (1/5) (65/96), .translated (1) (3/10) (1721/3584)]
  | 6 => .intervals [.newton (39/128), .translated (5/16) (1/10) (2131/2304), .translated (41/128) (1/10) (265/288), .translated (21/64) (1/10) (703/768), .translated (11/32) (1/10) (1049/1152), .translated (47/128) (1/10) (173/192), .translated (51/128) (1/10) (227/256), .translated (7/16) (1/10) (1999/2304), .translated (63/128) (1/10) (27/32), .translated (75/128) (1/5) (409/512), .translated (97/128) (1/5) (365/512), .translated (1) (3/10) (1919/3584)]
  | 7 => .mean
  | 8 => .mean
  | 9 => .mean
  | 10 => .mean
  | 11 => .mean
  | _ => .mean

private theorem cert11_2 : (cover11 2).valid 10 2 caps10 caps11 := by
  decide +kernel

private theorem cert11_3 : (cover11 3).valid 10 3 caps10 caps11 := by
  decide +kernel

private theorem cert11_4 : (cover11 4).valid 10 4 caps10 caps11 := by
  decide +kernel

private theorem cert11_5 : (cover11 5).valid 10 5 caps10 caps11 := by
  decide +kernel

private theorem cert11_6 : (cover11 6).valid 10 6 caps10 caps11 := by
  decide +kernel

private theorem cert11_7 : (cover11 7).valid 10 7 caps10 caps11 := by
  decide +kernel

private theorem cert11_8 : (cover11 8).valid 10 8 caps10 caps11 := by
  decide +kernel

private theorem cert11_9 : (cover11 9).valid 10 9 caps10 caps11 := by
  decide +kernel

private theorem cert11_10 : (cover11 10).valid 10 10 caps10 caps11 := by
  decide +kernel

private theorem cert11_11 : (cover11 11).valid 10 11 caps10 caps11 := by
  decide +kernel

theorem checked11 (j : ℕ) (hl : 2≤j) (hh : j≤11) :
    (cover11 j).valid 10 j caps10 caps11 := by
  interval_cases j
  · exact cert11_2
  · exact cert11_3
  · exact cert11_4
  · exact cert11_5
  · exact cert11_6
  · exact cert11_7
  · exact cert11_8
  · exact cert11_9
  · exact cert11_10
  · exact cert11_11

end EHP.Certificates.PeeledRoots
