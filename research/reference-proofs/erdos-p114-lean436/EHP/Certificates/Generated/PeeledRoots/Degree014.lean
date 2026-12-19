module

public import EHP.Certificates.Generated.PeeledRoots.Degree013
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace EHP.Certificates.PeeledRoots

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def caps14 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 54687392233035332056783622751968510818899768129600, 33328376069970167372857575536908828465628030017983, 13656440993135509524652829287441548699360168510884, 7548247819300415959910094209941290832360543824050, 3330694883784037147044125411033402303523458299244, 1137811335854266456246297129639758424772482251253, 164675077288897296163973740726053048277763566133, 18110093180347222716812244663593208872513314213, 1493739127379348623953500879544144578729240698, 89603738782840864038481202096166556415778813, 3695304304802081162919878014523530040241621, 93782308575541993323347918039832754872513, 1105037335338902687978365438561445478538]

def cover14 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (15/32), .translated (79/128) (2/13) (69/88), .translated (97/128) (3/13) (1669/2560), .translated (111/128) (1/4) (409/816), .translated (15/16) (5/13) (369/1024), .translated (31/32) (1/2) (1/4), .translated (63/64) (7/13) (145/768), .translated (127/128) (9/13) (191/1280), .translated (1) (3/4) (85/688)]
  | 3 => .intervals [.newton (21/32), .translated (113/128) (3/13) (391/640), .translated (125/128) (5/13) (1037/3072), .translated (127/128) (7/13) (177/1024), .translated (1) (3/4) (85/688)]
  | 4 => .intervals [.newton (45/128), .translated (23/64) (1/13) (1349/1536), .translated (47/128) (1/13) (671/768), .translated (3/8) (1/13) (445/512), .translated (25/64) (2/13) (19/22), .translated (53/128) (2/13) (449/528), .translated (29/64) (2/13) (877/1056), .translated (33/64) (2/13) (421/528), .translated (77/128) (2/13) (131/176), .translated (45/64) (3/13) (1711/2560), .translated (105/128) (1/4) (229/408), .translated (119/128) (4/13) (61/144), .translated (1) (1/2) (127/480)]
  | 5 => .intervals [.newton (39/128), .translated (5/16) (1/13) (1391/1536), .translated (41/128) (1/13) (173/192), .translated (21/64) (1/13) (459/512), .translated (11/32) (1/13) (685/768), .translated (47/128) (1/13) (113/128), .translated (25/64) (1/13) (445/512), .translated (55/128) (2/13) (449/528), .translated (1/2) (2/13) (863/1056), .translated (77/128) (2/13) (25/33), .translated (95/128) (3/13) (1711/2560), .translated (121/128) (1/4) (141/272), .translated (1) (1/2) (113/480)]
  | 6 => .intervals [.newton (19/64), .translated (39/128) (1/13) (233/256), .translated (5/16) (1/13) (1391/1536), .translated (21/64) (1/13) (173/192), .translated (45/128) (1/13) (685/768), .translated (25/64) (1/13) (1349/1536), .translated (29/64) (2/13) (449/528), .translated (9/16) (2/13) (421/528), .translated (47/64) (2/13) (31/44), .translated (1) (1/4) (215/408)]
  | 7 => .intervals [.newton (31/128), .translated (1/4) (1/13) (1447/1536), .translated (33/128) (1/13) (15/16), .translated (17/64) (1/13) (1433/1536), .translated (9/32) (1/13) (713/768), .translated (39/128) (1/13) (353/384), .translated (43/128) (1/13) (1391/1536), .translated (3/8) (1/13) (1363/1536), .translated (55/128) (2/13) (19/22), .translated (67/128) (2/13) (863/1056), .translated (11/16) (2/13) (779/1056), .translated (127/128) (3/13) (37/64), .translated (1) (3/4) (85/688)]
  | 8 => .mean
  | 9 => .mean
  | 10 => .mean
  | 11 => .mean
  | 12 => .mean
  | 13 => .mean
  | 14 => .mean
  | _ => .mean

private theorem cert14_2 : (cover14 2).valid 13 2 caps13 caps14 := by
  decide +kernel

private theorem cert14_3 : (cover14 3).valid 13 3 caps13 caps14 := by
  decide +kernel

private theorem cert14_4 : (cover14 4).valid 13 4 caps13 caps14 := by
  decide +kernel

private theorem cert14_5 : (cover14 5).valid 13 5 caps13 caps14 := by
  decide +kernel

private theorem cert14_6 : (cover14 6).valid 13 6 caps13 caps14 := by
  decide +kernel

private theorem cert14_7 : (cover14 7).valid 13 7 caps13 caps14 := by
  decide +kernel

private theorem cert14_8 : (cover14 8).valid 13 8 caps13 caps14 := by
  decide +kernel

private theorem cert14_9 : (cover14 9).valid 13 9 caps13 caps14 := by
  decide +kernel

private theorem cert14_10 : (cover14 10).valid 13 10 caps13 caps14 := by
  decide +kernel

private theorem cert14_11 : (cover14 11).valid 13 11 caps13 caps14 := by
  decide +kernel

private theorem cert14_12 : (cover14 12).valid 13 12 caps13 caps14 := by
  decide +kernel

private theorem cert14_13 : (cover14 13).valid 13 13 caps13 caps14 := by
  decide +kernel

private theorem cert14_14 : (cover14 14).valid 13 14 caps13 caps14 := by
  decide +kernel

theorem checked14 (j : ℕ) (hl : 2≤j) (hh : j≤14) :
    (cover14 j).valid 13 j caps13 caps14 := by
  interval_cases j
  · exact cert14_2
  · exact cert14_3
  · exact cert14_4
  · exact cert14_5
  · exact cert14_6
  · exact cert14_7
  · exact cert14_8
  · exact cert14_9
  · exact cert14_10
  · exact cert14_11
  · exact cert14_12
  · exact cert14_13
  · exact cert14_14

end EHP.Certificates.PeeledRoots
