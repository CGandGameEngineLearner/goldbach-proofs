module

public import EHP.Certificates.Generated.PeeledRoots.Degree016
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace EHP.Certificates.PeeledRoots

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def caps17 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 53750080928153775296452194998940489841537388825398, 33322741257448684276593578014668246277789122563949, 11363236515664537246147849692508977582630005601742, 5979614243170841252203822987475496435709784971793, 2426467026075059411709976145252485770045375709621, 968652705904498501294947853801882688926479524313, 281414627753825579576875948894187974360102340576, 38313656322983185512206942978373635927541489654, 4163962105472972206190131012457398280401194366, 359977457834419797746488459907890330646878025, 24451668104498016420764057866315061176937782, 1277610070982099862098798128719711012139749, 49589926484448924334768107156236963616735, 1347369283642138957608153977889878103974, 22880201121487212294663666245922396821, 182841215000257416229122212023001965]

def cover17 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (59/128), .translated (81/128) (1/8) (2069/2688), .translated (101/128) (3/16) (4061/6656), .translated (115/128) (5/16) (3703/8448), .translated (123/128) (7/16) (2699/9216), .translated (63/64) (1/2) (71/384), .translated (127/128) (9/16) (601/4480), .translated (1) (3/4) (179/1664)]
  | 3 => .intervals [.newton (21/32), .translated (115/128) (3/16) (977/1664), .translated (63/64) (7/16) (2699/9216), .translated (127/128) (9/16) (601/4480), .translated (1) (3/4) (179/1664)]
  | 4 => .intervals [.newton (39/128), .translated (5/16) (1/16) (3433/3840), .translated (41/128) (1/16) (427/480), .translated (21/64) (1/8) (2375/2688), .translated (11/32) (1/8) (393/448), .translated (47/128) (1/8) (83/96), .translated (13/32) (1/8) (2273/2688), .translated (59/128) (1/8) (547/672), .translated (17/32) (1/8) (2069/2688), .translated (39/64) (3/16) (1181/1664), .translated (45/64) (3/16) (2107/3328), .translated (51/64) (1/4) (103/192), .translated (7/8) (5/16) (603/1408), .translated (119/128) (5/16) (173/528), .translated (31/32) (7/16) (247/1024), .translated (63/64) (9/16) (377/2240), .translated (127/128) (9/16) (601/4480), .translated (1) (3/4) (179/1664)]
  | 5 => .intervals [.newton (33/128), .translated (17/64) (1/16) (707/768), .translated (35/128) (1/16) (1759/1920), .translated (9/32) (1/16) (1167/1280), .translated (37/128) (1/16) (871/960), .translated (39/128) (1/16) (3467/3840), .translated (41/128) (1/16) (3433/3840), .translated (11/32) (1/8) (2375/2688), .translated (49/128) (1/8) (83/96), .translated (7/16) (1/8) (2239/2688), .translated (65/128) (1/8) (265/336), .translated (75/128) (1/8) (281/384), .translated (89/128) (3/16) (4367/6656), .translated (107/128) (1/4) (349/640), .translated (1) (5/16) (3193/8448)]
  | 6 => .intervals [.newton (33/128), .translated (17/64) (1/16) (707/768), .translated (35/128) (1/16) (1759/1920), .translated (37/128) (1/16) (1167/1280), .translated (39/128) (1/16) (3467/3840), .translated (21/64) (1/16) (3433/3840), .translated (47/128) (1/8) (393/448), .translated (55/128) (1/8) (2273/2688), .translated (67/128) (1/8) (2137/2688), .translated (41/64) (3/16) (4775/6656), .translated (13/16) (3/16) (2005/3328), .translated (1) (5/16) (431/1056)]
  | 7 => .intervals [.newton (31/128), .translated (1/4) (1/16) (3569/3840), .translated (33/128) (1/16) (37/40), .translated (35/128) (1/16) (707/768), .translated (19/64) (1/16) (1167/1280), .translated (43/128) (1/16) (115/128), .translated (51/128) (1/8) (2341/2688), .translated (65/128) (1/8) (105/128), .translated (87/128) (1/8) (281/384), .translated (123/128) (1/4) (1081/1920), .translated (1) (1/2) (71/384)]
  | 8 => .intervals [.newton (27/128), .translated (7/32) (1/16) (3637/3840), .translated (29/128) (1/16) (181/192), .translated (31/128) (1/16) (1201/1280), .translated (17/64) (1/16) (3569/3840), .translated (19/64) (1/16) (1759/1920), .translated (43/128) (1/16) (115/128), .translated (51/128) (1/8) (2341/2688), .translated (1/2) (1/8) (105/128), .translated (43/64) (1/8) (31/42), .translated (1) (3/16) (1903/3328)]
  | 9 => .mean
  | 10 => .mean
  | 11 => .mean
  | 12 => .mean
  | 13 => .mean
  | 14 => .mean
  | 15 => .mean
  | 16 => .mean
  | 17 => .mean
  | _ => .mean

private theorem cert17_2 : (cover17 2).valid 16 2 caps16 caps17 := by
  decide +kernel

private theorem cert17_3 : (cover17 3).valid 16 3 caps16 caps17 := by
  decide +kernel

private theorem cert17_4 : (cover17 4).valid 16 4 caps16 caps17 := by
  decide +kernel

private theorem cert17_5 : (cover17 5).valid 16 5 caps16 caps17 := by
  decide +kernel

private theorem cert17_6 : (cover17 6).valid 16 6 caps16 caps17 := by
  decide +kernel

private theorem cert17_7 : (cover17 7).valid 16 7 caps16 caps17 := by
  decide +kernel

private theorem cert17_8 : (cover17 8).valid 16 8 caps16 caps17 := by
  decide +kernel

private theorem cert17_9 : (cover17 9).valid 16 9 caps16 caps17 := by
  decide +kernel

private theorem cert17_10 : (cover17 10).valid 16 10 caps16 caps17 := by
  decide +kernel

private theorem cert17_11 : (cover17 11).valid 16 11 caps16 caps17 := by
  decide +kernel

private theorem cert17_12 : (cover17 12).valid 16 12 caps16 caps17 := by
  decide +kernel

private theorem cert17_13 : (cover17 13).valid 16 13 caps16 caps17 := by
  decide +kernel

private theorem cert17_14 : (cover17 14).valid 16 14 caps16 caps17 := by
  decide +kernel

private theorem cert17_15 : (cover17 15).valid 16 15 caps16 caps17 := by
  decide +kernel

private theorem cert17_16 : (cover17 16).valid 16 16 caps16 caps17 := by
  decide +kernel

private theorem cert17_17 : (cover17 17).valid 16 17 caps16 caps17 := by
  decide +kernel

theorem checked17 (j : ℕ) (hl : 2≤j) (hh : j≤17) :
    (cover17 j).valid 16 j caps16 caps17 := by
  interval_cases j
  · exact cert17_2
  · exact cert17_3
  · exact cert17_4
  · exact cert17_5
  · exact cert17_6
  · exact cert17_7
  · exact cert17_8
  · exact cert17_9
  · exact cert17_10
  · exact cert17_11
  · exact cert17_12
  · exact cert17_13
  · exact cert17_14
  · exact cert17_15
  · exact cert17_16
  · exact cert17_17

end EHP.Certificates.PeeledRoots
