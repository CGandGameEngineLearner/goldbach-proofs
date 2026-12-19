module

public import EHP.Certificates.Generated.PeeledRoots.Degree007
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace EHP.Certificates.PeeledRoots

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def caps8 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 60764818713481381053191099380475823893837750650684, 33574136249354476240717284357847895830460923357394, 25000041220995293863100602809967543387871804149070, 11227901920734412328280866589706911172102639760224, 1620655589020556052003589288352614199206501120125, 133673341225713960079477836386721725437685674706, 4823662717440601908179771809567036859038888378]

def cover8 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (67/128), .translated (17/32) (1/7) (157/192), .translated (69/128) (1/7) (13/16), .translated (35/64) (1/7) (155/192), .translated (71/128) (1/7) (77/96), .translated (9/16) (1/4) (35/44), .translated (37/64) (1/4) (26/33), .translated (77/128) (1/4) (17/22), .translated (81/128) (1/4) (3/4), .translated (43/64) (1/4) (95/132), .translated (23/32) (1/4) (15/22), .translated (49/64) (2/7) (19/30), .translated (13/16) (2/7) (7/12), .translated (109/128) (3/7) (17/32), .translated (57/64) (3/7) (121/256), .translated (59/64) (3/7) (53/128), .translated (61/64) (1/2) (13/36), .translated (125/128) (4/7) (3/10), .translated (127/128) (5/7) (47/192), .translated (1) (3/4) (19/100)]
  | 3 => .intervals [.newton (21/32), .translated (49/64) (1/4) (23/33), .translated (55/64) (2/7) (7/12), .translated (119/128) (3/7) (59/128), .translated (31/32) (1/2) (25/72), .translated (63/64) (4/7) (4/15), .translated (127/128) (5/7) (7/32), .translated (1) (3/4) (19/100)]
  | 4 => .intervals [.newton (1/2), .translated (65/128) (1/7) (5/6), .translated (33/64) (1/7) (53/64), .translated (17/32) (1/7) (79/96), .translated (71/128) (1/7) (13/16), .translated (19/32) (1/4) (35/44), .translated (87/128) (1/4) (25/33), .translated (107/128) (1/4) (89/132), .translated (1) (3/7) (127/256)]
  | 5 => .mean
  | 6 => .mean
  | 7 => .mean
  | 8 => .mean
  | _ => .mean

private theorem cert8_2 : (cover8 2).valid 7 2 caps7 caps8 := by
  decide +kernel

private theorem cert8_3 : (cover8 3).valid 7 3 caps7 caps8 := by
  decide +kernel

private theorem cert8_4 : (cover8 4).valid 7 4 caps7 caps8 := by
  decide +kernel

private theorem cert8_5 : (cover8 5).valid 7 5 caps7 caps8 := by
  decide +kernel

private theorem cert8_6 : (cover8 6).valid 7 6 caps7 caps8 := by
  decide +kernel

private theorem cert8_7 : (cover8 7).valid 7 7 caps7 caps8 := by
  decide +kernel

private theorem cert8_8 : (cover8 8).valid 7 8 caps7 caps8 := by
  decide +kernel

theorem checked8 (j : ℕ) (hl : 2≤j) (hh : j≤8) :
    (cover8 j).valid 7 j caps7 caps8 := by
  interval_cases j
  · exact cert8_2
  · exact cert8_3
  · exact cert8_4
  · exact cert8_5
  · exact cert8_6
  · exact cert8_7
  · exact cert8_8

end EHP.Certificates.PeeledRoots
