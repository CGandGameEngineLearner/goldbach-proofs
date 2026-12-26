import Mathlib
import Conjectures.Erdos.P99.Part061
import Conjectures.Erdos.P99.Part065
import Conjectures.Erdos.P99.Part067
import Conjectures.Erdos.P99.Part070
import Conjectures.Erdos.P99.Part071
import Conjectures.Erdos.P99.Part074

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Slim.S04.Dat.A112p1
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A112_
set_option maxRecDepth 1000000 in
def k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A112.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
end E99Hoop.Slim.S04.Dat.A112_
end

section -- E99Hoop.Slim.S04.Dat.A112p2
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A112_
set_option maxRecDepth 1000000 in
def k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A112.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
end E99Hoop.Slim.S04.Dat.A112_
end

section -- E99Hoop.Slim.S04.Dat.A112p3
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A112_
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A112.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
end E99Hoop.Slim.S04.Dat.A112_
end

section -- E99Hoop.Slim.S04.Dat.A112p4
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A112_
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A112.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
end E99Hoop.Slim.S04.Dat.A112_
end

section -- E99Hoop.Slim.S04.Dat.A112p5
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A112_
set_option maxRecDepth 1000000 in
def k4_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A112.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
end E99Hoop.Slim.S04.Dat.A112_
end

section -- E99Hoop.Slim.S04.Dat.A113p3
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A113_
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ (((A113.getD 2 []).take 1).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k2b_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ (((A113.getD 2 []).drop 1).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2b := k2b_p.1
end E99Hoop.Slim.S04.Dat.A113_
end

section -- E99Hoop.Slim.S04.Dat.A113p6
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A113_
set_option maxRecDepth 1000000 in
def k5_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A113.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
end E99Hoop.Slim.S04.Dat.A113_
end

section -- E99Hoop.Slim.S04.Dat.A113p8
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A113_
set_option maxRecDepth 1000000 in
def k7_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A113.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
end E99Hoop.Slim.S04.Dat.A113_
end

section -- E99Hoop.Slim.S04.Dat.A117p1
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A117_
set_option maxRecDepth 1000000 in
def k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A117.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
end E99Hoop.Slim.S04.Dat.A117_
end

section -- E99Hoop.Slim.S04.Dat.A117p10
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A117_
set_option maxRecDepth 1000000 in
def k3_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 12 2 ((A117.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3_2 := k3_2_p.1
end E99Hoop.Slim.S04.Dat.A117_
end

section -- E99Hoop.Slim.S04.Dat.A117p2
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A117_
set_option maxRecDepth 1000000 in
def k1_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 12 0 ((A117.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1_0 := k1_0_p.1
end E99Hoop.Slim.S04.Dat.A117_
end

section -- E99Hoop.Slim.S04.Dat.A117p3
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A117_
set_option maxRecDepth 1000000 in
def k1_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 12 1 ((A117.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1_1 := k1_1_p.1
end E99Hoop.Slim.S04.Dat.A117_
end

section -- E99Hoop.Slim.S04.Dat.A117p4
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A117_
set_option maxRecDepth 1000000 in
def k1_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 12 2 ((A117.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1_2 := k1_2_p.1
end E99Hoop.Slim.S04.Dat.A117_
end

section -- E99Hoop.Slim.S04.Dat.A117p5
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A117_
set_option maxRecDepth 1000000 in
def k2_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 12 0 ((A117.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_0 := k2_0_p.1
end E99Hoop.Slim.S04.Dat.A117_
end

section -- E99Hoop.Slim.S04.Dat.A117p6
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A117_
set_option maxRecDepth 1000000 in
def k2_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 12 1 ((A117.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_1 := k2_1_p.1
end E99Hoop.Slim.S04.Dat.A117_
end

section -- E99Hoop.Slim.S04.Dat.A117p7
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A117_
set_option maxRecDepth 1000000 in
def k2_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 12 2 ((A117.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_2 := k2_2_p.1
end E99Hoop.Slim.S04.Dat.A117_
end

section -- E99Hoop.Slim.S04.Dat.A117p8
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A117_
set_option maxRecDepth 1000000 in
def k3_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 12 0 ((A117.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3_0 := k3_0_p.1
end E99Hoop.Slim.S04.Dat.A117_
end

section -- E99Hoop.Slim.S04.Dat.A117p9
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A117_
set_option maxRecDepth 1000000 in
def k3_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 12 1 ((A117.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3_1 := k3_1_p.1
end E99Hoop.Slim.S04.Dat.A117_
end

section -- E99Hoop.Slim.S04.Dat.A118p5
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A118_
set_option maxRecDepth 1000000 in
def k4_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A118.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
end E99Hoop.Slim.S04.Dat.A118_
end

section -- E99Hoop.Slim.S04.Dat.A120p1
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A120_
set_option maxRecDepth 1000000 in
def k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A120.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
end E99Hoop.Slim.S04.Dat.A120_
end

section -- E99Hoop.Slim.S04.Dat.A120p2
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A120_
set_option maxRecDepth 1000000 in
def k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A120.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
end E99Hoop.Slim.S04.Dat.A120_
end

section -- E99Hoop.Slim.S04.Dat.A120p3
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A120_
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A120.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
end E99Hoop.Slim.S04.Dat.A120_
end

section -- E99Hoop.Slim.S04.Dat.A120p4
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A120_
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A120.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
end E99Hoop.Slim.S04.Dat.A120_
end

section -- E99Hoop.Slim.S04.Dat.A120p5
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A120_
set_option maxRecDepth 1000000 in
def k4_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A120.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
end E99Hoop.Slim.S04.Dat.A120_
end

section -- E99Hoop.Slim.S04.Dat.A121p2
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A121_
set_option maxRecDepth 1000000 in
def k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A121.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
end E99Hoop.Slim.S04.Dat.A121_
end

section -- E99Hoop.Slim.S04.Dat.A122p1
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A122_
set_option maxRecDepth 1000000 in
def k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A122.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
end E99Hoop.Slim.S04.Dat.A122_
end

section -- E99Hoop.Slim.S04.Dat.A122p2
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A122_
set_option maxRecDepth 1000000 in
def k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A122.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
end E99Hoop.Slim.S04.Dat.A122_
end

section -- E99Hoop.Slim.S04.Dat.A122p3
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A122_
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A122.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
end E99Hoop.Slim.S04.Dat.A122_
end

section -- E99Hoop.Slim.S04.Dat.A122p4
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A122_
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A122.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
end E99Hoop.Slim.S04.Dat.A122_
end

section -- E99Hoop.Slim.S04.Dat.A122p5
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A122_
set_option maxRecDepth 1000000 in
def k4_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A122.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
end E99Hoop.Slim.S04.Dat.A122_
end

section -- E99Hoop.Slim.S04.Dat.A125p1
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A125_
set_option maxRecDepth 1000000 in
def k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A125.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
end E99Hoop.Slim.S04.Dat.A125_
end

section -- E99Hoop.Slim.S04.Dat.A125p2
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A125_
set_option maxRecDepth 1000000 in
def k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A125.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
end E99Hoop.Slim.S04.Dat.A125_
end

section -- E99Hoop.Slim.S04.Dat.A125p3
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A125_
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A125.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
end E99Hoop.Slim.S04.Dat.A125_
end

section -- E99Hoop.Slim.S04.Dat.A125p4
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A125_
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A125.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
end E99Hoop.Slim.S04.Dat.A125_
end

section -- E99Hoop.Slim.S04.Dat.A131p1
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A131_
set_option maxRecDepth 1000000 in
def k0_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 38 0 ((A131.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0_0 := k0_0_p.1
end E99Hoop.Slim.S04.Dat.A131_
end

section -- E99Hoop.Slim.S04.Dat.A131p3
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A131_
set_option maxRecDepth 1000000 in
def k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A131.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
end E99Hoop.Slim.S04.Dat.A131_
end

section -- E99Hoop.Slim.S04.Dat.A132p10
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A132_
set_option maxRecDepth 1000000 in
def k2_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 13 2 ((A132.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_2 := k2_2_p.1
end E99Hoop.Slim.S04.Dat.A132_
end

section -- E99Hoop.Slim.S04.Dat.A132p11
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A132_
set_option maxRecDepth 1000000 in
def k2_3_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 13 3 ((A132.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_3 := k2_3_p.1
end E99Hoop.Slim.S04.Dat.A132_
end

section -- E99Hoop.Slim.S04.Dat.A132p8
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A132_
set_option maxRecDepth 1000000 in
def k2_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 13 0 ((A132.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_0 := k2_0_p.1
end E99Hoop.Slim.S04.Dat.A132_
end

section -- E99Hoop.Slim.S04.Dat.A134p1
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A134_
set_option maxRecDepth 1000000 in
def k0_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 18 0 ((A134.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0_0 := k0_0_p.1
end E99Hoop.Slim.S04.Dat.A134_
end

section -- E99Hoop.Slim.S04.Dat.A136p4
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A136_
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A136.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
end E99Hoop.Slim.S04.Dat.A136_
end

section -- E99Hoop.Slim.S04.Dat.A109
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04.Dat
namespace A109_
set_option maxRecDepth 1000000 in
def k0_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 8 3 ((A109.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k0_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 0 ((A109.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0_0 := k0_0_p.1
set_option maxRecDepth 1000000 in
def k0_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 1 ((A109.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0_1 := k0_1_p.1
set_option maxRecDepth 1000000 in
def k0_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 2 ((A109.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0_2 := k0_2_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 8 3 ((A109.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k1_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 0 ((A109.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1_0 := k1_0_p.1
set_option maxRecDepth 1000000 in
def k1_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 1 ((A109.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1_1 := k1_1_p.1
set_option maxRecDepth 1000000 in
def k1_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 2 ((A109.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1_2 := k1_2_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 8 3 ((A109.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k2_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 0 ((A109.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_0 := k2_0_p.1
set_option maxRecDepth 1000000 in
def k2_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 1 ((A109.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_1 := k2_1_p.1
set_option maxRecDepth 1000000 in
def k2_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 2 ((A109.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_2 := k2_2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 8 3 ((A109.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k3_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 0 ((A109.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3_0 := k3_0_p.1
set_option maxRecDepth 1000000 in
def k3_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 1 ((A109.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3_1 := k3_1_p.1
set_option maxRecDepth 1000000 in
def k3_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 2 ((A109.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3_2 := k3_2_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 8 3 ((A109.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k4_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 0 ((A109.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4_0 := k4_0_p.1
set_option maxRecDepth 1000000 in
def k4_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 1 ((A109.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4_1 := k4_1_p.1
set_option maxRecDepth 1000000 in
def k4_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 2 ((A109.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4_2 := k4_2_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A109.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
def h0_p : PLift (HoldL s32 32 W15b198.tableA ((A109.getD 0 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k0_0) k0_1) k0_2)⟩
abbrev h0 := h0_p.1
set_option maxRecDepth 1000000 in
def h1_p : PLift (HoldL s32 32 W15b198.tableA ((A109.getD 1 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k1_0) k1_1) k1_2)⟩
abbrev h1 := h1_p.1
set_option maxRecDepth 1000000 in
def h2_p : PLift (HoldL s32 32 W15b198.tableA ((A109.getD 2 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k2_0) k2_1) k2_2)⟩
abbrev h2 := h2_p.1
set_option maxRecDepth 1000000 in
def h3_p : PLift (HoldL s32 32 W15b198.tableA ((A109.getD 3 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k3_0) k3_1) k3_2)⟩
abbrev h3 := h3_p.1
set_option maxRecDepth 1000000 in
def h4_p : PLift (HoldL s32 32 W15b198.tableA ((A109.getD 4 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k4 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k4_0) k4_1) k4_2)⟩
abbrev h4 := h4_p.1
end A109_
open A109_ in
set_option maxRecDepth 1000000 in
theorem A109_ok : ChunkG s32 32 W15b198.tableA kA15N32 A109 :=
  ⟨List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩, errs⟩
end E99Hoop.Slim.S04.Dat
end

section -- E99Hoop.Slim.S04.Dat.A110
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04.Dat
namespace A110_
set_option maxRecDepth 1000000 in
def k0_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 8 3 ((A110.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k0_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 0 ((A110.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0_0 := k0_0_p.1
set_option maxRecDepth 1000000 in
def k0_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 1 ((A110.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0_1 := k0_1_p.1
set_option maxRecDepth 1000000 in
def k0_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 2 ((A110.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0_2 := k0_2_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 8 3 ((A110.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k1_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 0 ((A110.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1_0 := k1_0_p.1
set_option maxRecDepth 1000000 in
def k1_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 1 ((A110.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1_1 := k1_1_p.1
set_option maxRecDepth 1000000 in
def k1_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 2 ((A110.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1_2 := k1_2_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 8 3 ((A110.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k2_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 0 ((A110.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_0 := k2_0_p.1
set_option maxRecDepth 1000000 in
def k2_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 1 ((A110.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_1 := k2_1_p.1
set_option maxRecDepth 1000000 in
def k2_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 2 ((A110.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_2 := k2_2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 8 3 ((A110.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k3_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 0 ((A110.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3_0 := k3_0_p.1
set_option maxRecDepth 1000000 in
def k3_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 1 ((A110.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3_1 := k3_1_p.1
set_option maxRecDepth 1000000 in
def k3_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 2 ((A110.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3_2 := k3_2_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 8 3 ((A110.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k4_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 0 ((A110.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4_0 := k4_0_p.1
set_option maxRecDepth 1000000 in
def k4_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 1 ((A110.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4_1 := k4_1_p.1
set_option maxRecDepth 1000000 in
def k4_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 8 2 ((A110.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4_2 := k4_2_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A110.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
def h0_p : PLift (HoldL s32 32 W15b198.tableA ((A110.getD 0 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k0_0) k0_1) k0_2)⟩
abbrev h0 := h0_p.1
set_option maxRecDepth 1000000 in
def h1_p : PLift (HoldL s32 32 W15b198.tableA ((A110.getD 1 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k1_0) k1_1) k1_2)⟩
abbrev h1 := h1_p.1
set_option maxRecDepth 1000000 in
def h2_p : PLift (HoldL s32 32 W15b198.tableA ((A110.getD 2 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k2_0) k2_1) k2_2)⟩
abbrev h2 := h2_p.1
set_option maxRecDepth 1000000 in
def h3_p : PLift (HoldL s32 32 W15b198.tableA ((A110.getD 3 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k3_0) k3_1) k3_2)⟩
abbrev h3 := h3_p.1
set_option maxRecDepth 1000000 in
def h4_p : PLift (HoldL s32 32 W15b198.tableA ((A110.getD 4 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k4 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k4_0) k4_1) k4_2)⟩
abbrev h4 := h4_p.1
end A110_
open A110_ in
set_option maxRecDepth 1000000 in
theorem A110_ok : ChunkG s32 32 W15b198.tableA kA15N32 A110 :=
  ⟨List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩, errs⟩
end E99Hoop.Slim.S04.Dat
end

section -- E99Hoop.Slim.S04.Dat.A112
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04.Dat
namespace A112_
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A112.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
def h0_p : PLift (HoldL s32 32 W15b198.tableA ((A112.getD 0 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0⟩
abbrev h0 := h0_p.1
set_option maxRecDepth 1000000 in
def h1_p : PLift (HoldL s32 32 W15b198.tableA ((A112.getD 1 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1⟩
abbrev h1 := h1_p.1
set_option maxRecDepth 1000000 in
def h2_p : PLift (HoldL s32 32 W15b198.tableA ((A112.getD 2 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2⟩
abbrev h2 := h2_p.1
set_option maxRecDepth 1000000 in
def h3_p : PLift (HoldL s32 32 W15b198.tableA ((A112.getD 3 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3⟩
abbrev h3 := h3_p.1
set_option maxRecDepth 1000000 in
def h4_p : PLift (HoldL s32 32 W15b198.tableA ((A112.getD 4 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k4⟩
abbrev h4 := h4_p.1
end A112_
open A112_ in
set_option maxRecDepth 1000000 in
theorem A112_ok : ChunkG s32 32 W15b198.tableA kA15N32 A112 :=
  ⟨List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩, errs⟩
end E99Hoop.Slim.S04.Dat
end

section -- E99Hoop.Slim.S04.Dat.A117
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04.Dat
namespace A117_
set_option maxRecDepth 1000000 in
def k1_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 12 3 ((A117.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 12 3 ((A117.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 12 3 ((A117.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def h0_p : PLift (HoldL s32 32 W15b198.tableA ((A117.getD 0 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0⟩
abbrev h0 := h0_p.1
set_option maxRecDepth 1000000 in
def h1_p : PLift (HoldL s32 32 W15b198.tableA ((A117.getD 1 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k1_0) k1_1) k1_2)⟩
abbrev h1 := h1_p.1
set_option maxRecDepth 1000000 in
def h2_p : PLift (HoldL s32 32 W15b198.tableA ((A117.getD 2 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k2_0) k2_1) k2_2)⟩
abbrev h2 := h2_p.1
set_option maxRecDepth 1000000 in
def h3_p : PLift (HoldL s32 32 W15b198.tableA ((A117.getD 3 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k3_0) k3_1) k3_2)⟩
abbrev h3 := h3_p.1
end A117_
open A117_ in
set_option maxRecDepth 1000000 in
theorem A117_holds : ∀ lev ∈ A117, HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩
end E99Hoop.Slim.S04.Dat
end

section -- E99Hoop.Slim.S04.Dat.A120
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04.Dat
namespace A120_
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A120.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
def h0_p : PLift (HoldL s32 32 W15b198.tableA ((A120.getD 0 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0⟩
abbrev h0 := h0_p.1
set_option maxRecDepth 1000000 in
def h1_p : PLift (HoldL s32 32 W15b198.tableA ((A120.getD 1 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1⟩
abbrev h1 := h1_p.1
set_option maxRecDepth 1000000 in
def h2_p : PLift (HoldL s32 32 W15b198.tableA ((A120.getD 2 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2⟩
abbrev h2 := h2_p.1
set_option maxRecDepth 1000000 in
def h3_p : PLift (HoldL s32 32 W15b198.tableA ((A120.getD 3 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3⟩
abbrev h3 := h3_p.1
set_option maxRecDepth 1000000 in
def h4_p : PLift (HoldL s32 32 W15b198.tableA ((A120.getD 4 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k4⟩
abbrev h4 := h4_p.1
end A120_
open A120_ in
set_option maxRecDepth 1000000 in
theorem A120_ok : ChunkG s32 32 W15b198.tableA kA15N32 A120 :=
  ⟨List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩, errs⟩
end E99Hoop.Slim.S04.Dat
end

section -- E99Hoop.Slim.S04.Dat.A122
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04.Dat
namespace A122_
set_option maxRecDepth 1000000 in
def h0_p : PLift (HoldL s32 32 W15b198.tableA ((A122.getD 0 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0⟩
abbrev h0 := h0_p.1
set_option maxRecDepth 1000000 in
def h1_p : PLift (HoldL s32 32 W15b198.tableA ((A122.getD 1 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1⟩
abbrev h1 := h1_p.1
set_option maxRecDepth 1000000 in
def h2_p : PLift (HoldL s32 32 W15b198.tableA ((A122.getD 2 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2⟩
abbrev h2 := h2_p.1
set_option maxRecDepth 1000000 in
def h3_p : PLift (HoldL s32 32 W15b198.tableA ((A122.getD 3 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3⟩
abbrev h3 := h3_p.1
set_option maxRecDepth 1000000 in
def h4_p : PLift (HoldL s32 32 W15b198.tableA ((A122.getD 4 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k4⟩
abbrev h4 := h4_p.1
end A122_
open A122_ in
set_option maxRecDepth 1000000 in
theorem A122_holds : ∀ lev ∈ A122, HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩
end E99Hoop.Slim.S04.Dat
end

section -- E99Hoop.Slim.S04.Dat.A125
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04.Dat
namespace A125_
set_option maxRecDepth 1000000 in
def h0_p : PLift (HoldL s32 32 W15b198.tableA ((A125.getD 0 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0⟩
abbrev h0 := h0_p.1
set_option maxRecDepth 1000000 in
def h1_p : PLift (HoldL s32 32 W15b198.tableA ((A125.getD 1 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1⟩
abbrev h1 := h1_p.1
set_option maxRecDepth 1000000 in
def h2_p : PLift (HoldL s32 32 W15b198.tableA ((A125.getD 2 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2⟩
abbrev h2 := h2_p.1
set_option maxRecDepth 1000000 in
def h3_p : PLift (HoldL s32 32 W15b198.tableA ((A125.getD 3 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3⟩
abbrev h3 := h3_p.1
end A125_
open A125_ in
set_option maxRecDepth 1000000 in
theorem A125_holds : ∀ lev ∈ A125, HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩
end E99Hoop.Slim.S04.Dat
end
