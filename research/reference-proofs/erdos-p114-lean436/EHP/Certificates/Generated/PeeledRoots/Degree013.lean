module

public import EHP.Certificates.Generated.PeeledRoots.Degree012
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace EHP.Certificates.PeeledRoots

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def caps13 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 55113514602080285569554779481513720583410103720857, 33333709060588122309981663768298538034756190780175, 14706193838345847361515028589982017800956784443213, 8257385961823884940241463944655348979261705225584, 3686517518693970996869798035887280424203799351360, 958293501114320033451054766888936968314685935016, 127681670960337542207903903920181688796591659489, 12601574283999283690403259304019037207772414628, 895475166743598059364239424694904047452294520, 43386125425649545019989313039369371959445139, 1284601333145305413039299847201082843591081, 17554714365788504762962404132460784721854]

def cover13 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (61/128), .translated (79/128) (1/6) (1511/1920), .translated (3/4) (1/4) (1021/1536), .translated (55/64) (1/4) (25/48), .translated (119/128) (1/3) (49/128), .translated (31/32) (1/2) (35/128), .translated (63/64) (7/12) (251/1280), .translated (127/128) (7/12) (411/2560), .translated (1) (3/4) (167/1280)]
  | 3 => .intervals [.newton (21/32), .translated (111/128) (1/4) (239/384), .translated (31/32) (5/12) (667/1792), .translated (127/128) (7/12) (251/1280), .translated (1) (3/4) (167/1280)]
  | 4 => .intervals [.newton (47/128), .translated (3/8) (1/12) (2461/2816), .translated (49/128) (1/12) (153/176), .translated (25/64) (1/12) (2435/2816), .translated (13/32) (1/12) (1211/1408), .translated (55/128) (1/6) (407/480), .translated (15/32) (1/6) (1589/1920), .translated (17/32) (1/6) (127/160), .translated (5/8) (1/6) (71/96), .translated (47/64) (1/4) (21/32), .translated (111/128) (1/4) (413/768), .translated (63/64) (5/12) (667/1792), .translated (1) (7/12) (411/2560)]
  | 5 => .intervals [.newton (41/128), .translated (21/64) (1/12) (2539/2816), .translated (43/128) (1/12) (1263/1408), .translated (45/128) (1/12) (2513/2816), .translated (47/128) (1/12) (2487/2816), .translated (25/64) (1/12) (2461/2816), .translated (27/64) (1/12) (1211/1408), .translated (61/128) (1/6) (267/320), .translated (73/128) (1/6) (1511/1920), .translated (45/64) (1/6) (271/384), .translated (29/32) (1/4) (439/768), .translated (1) (5/12) (419/1344)]
  | 6 => .intervals [.newton (39/128), .translated (5/16) (1/12) (2565/2816), .translated (41/128) (1/12) (29/32), .translated (43/128) (1/12) (2539/2816), .translated (23/64) (1/12) (2513/2816), .translated (51/128) (1/12) (1237/1408), .translated (29/64) (1/6) (547/640), .translated (71/128) (1/6) (155/192), .translated (93/128) (1/6) (1381/1920), .translated (1) (1/4) (839/1536)]
  | 7 => .mean
  | 8 => .mean
  | 9 => .mean
  | 10 => .mean
  | 11 => .mean
  | 12 => .mean
  | 13 => .mean
  | _ => .mean

private theorem cert13_2 : (cover13 2).valid 12 2 caps12 caps13 := by
  decide +kernel

private theorem cert13_3 : (cover13 3).valid 12 3 caps12 caps13 := by
  decide +kernel

private theorem cert13_4 : (cover13 4).valid 12 4 caps12 caps13 := by
  decide +kernel

private theorem cert13_5 : (cover13 5).valid 12 5 caps12 caps13 := by
  decide +kernel

private theorem cert13_6 : (cover13 6).valid 12 6 caps12 caps13 := by
  decide +kernel

private theorem cert13_7 : (cover13 7).valid 12 7 caps12 caps13 := by
  decide +kernel

private theorem cert13_8 : (cover13 8).valid 12 8 caps12 caps13 := by
  decide +kernel

private theorem cert13_9 : (cover13 9).valid 12 9 caps12 caps13 := by
  decide +kernel

private theorem cert13_10 : (cover13 10).valid 12 10 caps12 caps13 := by
  decide +kernel

private theorem cert13_11 : (cover13 11).valid 12 11 caps12 caps13 := by
  decide +kernel

private theorem cert13_12 : (cover13 12).valid 12 12 caps12 caps13 := by
  decide +kernel

private theorem cert13_13 : (cover13 13).valid 12 13 caps12 caps13 := by
  decide +kernel

theorem checked13 (j : ℕ) (hl : 2≤j) (hh : j≤13) :
    (cover13 j).valid 12 j caps12 caps13 := by
  interval_cases j
  · exact cert13_2
  · exact cert13_3
  · exact cert13_4
  · exact cert13_5
  · exact cert13_6
  · exact cert13_7
  · exact cert13_8
  · exact cert13_9
  · exact cert13_10
  · exact cert13_11
  · exact cert13_12
  · exact cert13_13

end EHP.Certificates.PeeledRoots
