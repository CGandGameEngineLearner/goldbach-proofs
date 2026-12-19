module

public import EHP.Certificates.Generated.PeeledRoots.Degree015
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace EHP.Certificates.PeeledRoots

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def caps16 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 54017792254963197254932646415103353836444236106443, 33323573791931469996769784532210543948120005677803, 12012534883363515357393743784155944828631788784448, 6418343122221161674091864361778805153595220342032, 2700029022021154385914470007378349962334769590050, 1065964176695761001276279533145446823758214147714, 242502106146330259993256496832530329593087864894, 31113947414207115729183538213052390248022564139, 3143730252590210884877089600048596012357938063, 247511829670654856567060382115940269711154057, 14885959732886767258892680795079163642173912, 661128074830643420629449315823377315783173, 20448946557364836913233544493052333670298, 393551704337275537206188308180375936688, 3550372621402962048987697641638784071]

def cover16 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (59/128), .translated (5/8) (2/15) (121/156), .translated (25/32) (1/5) (5/8), .translated (57/64) (4/15) (5/11), .translated (61/64) (1/3) (5/16), .translated (63/64) (1/2) (7/34), .translated (127/128) (3/5) (11/80), .translated (1) (3/4) (11/98)]
  | 3 => .intervals [.newton (21/32), .translated (57/64) (1/5) (19/32), .translated (125/128) (1/3) (5/16), .translated (127/128) (3/5) (5/32), .translated (1) (3/4) (11/98)]
  | 4 => .intervals [.newton (41/128), .translated (21/64) (1/15) (199/224), .translated (43/128) (1/15) (99/112), .translated (11/32) (2/15) (137/156), .translated (23/64) (2/15) (34/39), .translated (49/128) (2/15) (67/78), .translated (27/64) (2/15) (131/156), .translated (61/128) (2/15) (21/26), .translated (35/64) (2/15) (119/156), .translated (81/128) (1/5) (45/64), .translated (47/64) (1/5) (79/128), .translated (107/128) (1/4) (29/57), .translated (59/64) (1/3) (37/96), .translated (125/128) (7/15) (67/256), .translated (1) (3/5) (5/32)]
  | 5 => .intervals [.newton (35/128), .translated (9/32) (1/15) (205/224), .translated (37/128) (1/15) (51/56), .translated (19/64) (1/15) (29/32), .translated (5/16) (1/15) (101/112), .translated (21/64) (1/15) (25/28), .translated (45/128) (1/15) (99/112), .translated (49/128) (2/15) (45/52), .translated (55/128) (2/15) (131/156), .translated (1/2) (2/15) (125/156), .translated (75/128) (2/15) (29/39), .translated (45/64) (1/5) (85/128), .translated (55/64) (1/4) (31/57), .translated (1) (1/3) (17/48)]
  | 6 => .intervals [.newton (17/64), .translated (35/128) (1/15) (103/112), .translated (9/32) (1/15) (205/224), .translated (19/64) (1/15) (51/56), .translated (41/128) (1/15) (101/112), .translated (45/128) (1/15) (199/224), .translated (51/128) (2/15) (45/52), .translated (61/128) (2/15) (43/52), .translated (19/32) (2/15) (119/156), .translated (97/128) (1/5) (21/32), .translated (1) (4/15) (53/110)]
  | 7 => .intervals [.newton (1/4), .translated (33/128) (1/15) (13/14), .translated (17/64) (1/15) (207/224), .translated (9/32) (1/15) (103/112), .translated (39/128) (1/15) (51/56), .translated (11/32) (1/15) (201/224), .translated (13/32) (2/15) (34/39), .translated (67/128) (2/15) (32/39), .translated (91/128) (2/15) (113/156), .translated (1) (1/4) (61/114)]
  | 8 => .mean
  | 9 => .mean
  | 10 => .mean
  | 11 => .mean
  | 12 => .mean
  | 13 => .mean
  | 14 => .mean
  | 15 => .mean
  | 16 => .mean
  | _ => .mean

private theorem cert16_2 : (cover16 2).valid 15 2 caps15 caps16 := by
  decide +kernel

private theorem cert16_3 : (cover16 3).valid 15 3 caps15 caps16 := by
  decide +kernel

private theorem cert16_4 : (cover16 4).valid 15 4 caps15 caps16 := by
  decide +kernel

private theorem cert16_5 : (cover16 5).valid 15 5 caps15 caps16 := by
  decide +kernel

private theorem cert16_6 : (cover16 6).valid 15 6 caps15 caps16 := by
  decide +kernel

private theorem cert16_7 : (cover16 7).valid 15 7 caps15 caps16 := by
  decide +kernel

private theorem cert16_8 : (cover16 8).valid 15 8 caps15 caps16 := by
  decide +kernel

private theorem cert16_9 : (cover16 9).valid 15 9 caps15 caps16 := by
  decide +kernel

private theorem cert16_10 : (cover16 10).valid 15 10 caps15 caps16 := by
  decide +kernel

private theorem cert16_11 : (cover16 11).valid 15 11 caps15 caps16 := by
  decide +kernel

private theorem cert16_12 : (cover16 12).valid 15 12 caps15 caps16 := by
  decide +kernel

private theorem cert16_13 : (cover16 13).valid 15 13 caps15 caps16 := by
  decide +kernel

private theorem cert16_14 : (cover16 14).valid 15 14 caps15 caps16 := by
  decide +kernel

private theorem cert16_15 : (cover16 15).valid 15 15 caps15 caps16 := by
  decide +kernel

private theorem cert16_16 : (cover16 16).valid 15 16 caps15 caps16 := by
  decide +kernel

theorem checked16 (j : ℕ) (hl : 2≤j) (hh : j≤16) :
    (cover16 j).valid 15 j caps15 caps16 := by
  interval_cases j
  · exact cert16_2
  · exact cert16_3
  · exact cert16_4
  · exact cert16_5
  · exact cert16_6
  · exact cert16_7
  · exact cert16_8
  · exact cert16_9
  · exact cert16_10
  · exact cert16_11
  · exact cert16_12
  · exact cert16_13
  · exact cert16_14
  · exact cert16_15
  · exact cert16_16

end EHP.Certificates.PeeledRoots
