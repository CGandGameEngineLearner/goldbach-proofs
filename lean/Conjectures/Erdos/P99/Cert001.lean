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

section -- E99Hoop.Slim.S04.Dat.A113p4
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A113_
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A113.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
end E99Hoop.Slim.S04.Dat.A113_
end

section -- E99Hoop.Slim.S04.Dat.A113p5
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A113_
set_option maxRecDepth 1000000 in
def k4_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A113.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
end E99Hoop.Slim.S04.Dat.A113_
end

section -- E99Hoop.Slim.S04.Dat.A113p7
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A113_
set_option maxRecDepth 1000000 in
def k6_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A113.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
end E99Hoop.Slim.S04.Dat.A113_
end

section -- E99Hoop.Slim.S04.Dat.A113p9
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A113_
set_option maxRecDepth 1000000 in
def k8_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A113.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
end E99Hoop.Slim.S04.Dat.A113_
end

section -- E99Hoop.Slim.S04.Dat.A116p1
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A116_
set_option maxRecDepth 1000000 in
def k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A116.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
end E99Hoop.Slim.S04.Dat.A116_
end

section -- E99Hoop.Slim.S04.Dat.A116p2
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A116_
set_option maxRecDepth 1000000 in
def k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A116.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
end E99Hoop.Slim.S04.Dat.A116_
end

section -- E99Hoop.Slim.S04.Dat.A116p3
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A116_
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A116.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
end E99Hoop.Slim.S04.Dat.A116_
end

section -- E99Hoop.Slim.S04.Dat.A116p4
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A116_
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A116.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
end E99Hoop.Slim.S04.Dat.A116_
end

section -- E99Hoop.Slim.S04.Dat.A116p5
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A116_
set_option maxRecDepth 1000000 in
def k4_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A116.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
end E99Hoop.Slim.S04.Dat.A116_
end

section -- E99Hoop.Slim.S04.Dat.A119p1
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A119_
set_option maxRecDepth 1000000 in
def k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A119.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
end E99Hoop.Slim.S04.Dat.A119_
end

section -- E99Hoop.Slim.S04.Dat.A119p2
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A119_
set_option maxRecDepth 1000000 in
def k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A119.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
end E99Hoop.Slim.S04.Dat.A119_
end

section -- E99Hoop.Slim.S04.Dat.A119p3
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A119_
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A119.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
end E99Hoop.Slim.S04.Dat.A119_
end

section -- E99Hoop.Slim.S04.Dat.A119p4
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A119_
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A119.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
end E99Hoop.Slim.S04.Dat.A119_
end

section -- E99Hoop.Slim.S04.Dat.A119p5
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A119_
set_option maxRecDepth 1000000 in
def k4_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A119.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
end E99Hoop.Slim.S04.Dat.A119_
end

section -- E99Hoop.Slim.S04.Dat.A121p1
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A121_
set_option maxRecDepth 1000000 in
def k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A121.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
end E99Hoop.Slim.S04.Dat.A121_
end

section -- E99Hoop.Slim.S04.Dat.A121p3
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A121_
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A121.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
end E99Hoop.Slim.S04.Dat.A121_
end

section -- E99Hoop.Slim.S04.Dat.A123p1
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A123_
set_option maxRecDepth 1000000 in
def k0_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 12 0 ((A123.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0_0 := k0_0_p.1
end E99Hoop.Slim.S04.Dat.A123_
end

section -- E99Hoop.Slim.S04.Dat.A123p2
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A123_
set_option maxRecDepth 1000000 in
def k0_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 12 1 ((A123.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0_1 := k0_1_p.1
end E99Hoop.Slim.S04.Dat.A123_
end

section -- E99Hoop.Slim.S04.Dat.A123p3
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A123_
set_option maxRecDepth 1000000 in
def k0_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 12 2 ((A123.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0_2 := k0_2_p.1
end E99Hoop.Slim.S04.Dat.A123_
end

section -- E99Hoop.Slim.S04.Dat.A123p4
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A123_
set_option maxRecDepth 1000000 in
def k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A123.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
end E99Hoop.Slim.S04.Dat.A123_
end

section -- E99Hoop.Slim.S04.Dat.A123p5
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A123_
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A123.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
end E99Hoop.Slim.S04.Dat.A123_
end

section -- E99Hoop.Slim.S04.Dat.A123p6
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A123_
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A123.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
end E99Hoop.Slim.S04.Dat.A123_
end

section -- E99Hoop.Slim.S04.Dat.A124p1
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A124_
set_option maxRecDepth 1000000 in
def k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A124.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
end E99Hoop.Slim.S04.Dat.A124_
end

section -- E99Hoop.Slim.S04.Dat.A124p2
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A124_
set_option maxRecDepth 1000000 in
def k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A124.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
end E99Hoop.Slim.S04.Dat.A124_
end

section -- E99Hoop.Slim.S04.Dat.A124p3
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A124_
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A124.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
end E99Hoop.Slim.S04.Dat.A124_
end

section -- E99Hoop.Slim.S04.Dat.A124p4
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A124_
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A124.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
end E99Hoop.Slim.S04.Dat.A124_
end

section -- E99Hoop.Slim.S04.Dat.A126p1
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A126_
set_option maxRecDepth 1000000 in
def k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A126.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
end E99Hoop.Slim.S04.Dat.A126_
end

section -- E99Hoop.Slim.S04.Dat.A126p2
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A126_
set_option maxRecDepth 1000000 in
def k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A126.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
end E99Hoop.Slim.S04.Dat.A126_
end

section -- E99Hoop.Slim.S04.Dat.A126p3
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A126_
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A126.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
end E99Hoop.Slim.S04.Dat.A126_
end

section -- E99Hoop.Slim.S04.Dat.A126p4
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A126_
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A126.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
end E99Hoop.Slim.S04.Dat.A126_
end

section -- E99Hoop.Slim.S04.Dat.A131p2
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A131_
set_option maxRecDepth 1000000 in
def k0_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 38 1 ((A131.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0_1 := k0_1_p.1
end E99Hoop.Slim.S04.Dat.A131_
end

section -- E99Hoop.Slim.S04.Dat.A132p12
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A132_
set_option maxRecDepth 1000000 in
def k2_4_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 13 4 ((A132.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_4 := k2_4_p.1
end E99Hoop.Slim.S04.Dat.A132_
end

section -- E99Hoop.Slim.S04.Dat.A132p9
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A132_
set_option maxRecDepth 1000000 in
def k2_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 13 1 ((A132.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_1 := k2_1_p.1
end E99Hoop.Slim.S04.Dat.A132_
end

section -- E99Hoop.Slim.S04.Dat.A134p2
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A134_
set_option maxRecDepth 1000000 in
def k0_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 18 1 ((A134.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0_1 := k0_1_p.1
end E99Hoop.Slim.S04.Dat.A134_
end

section -- E99Hoop.Slim.S04.Dat.A135p3
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A135_
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A135.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
end E99Hoop.Slim.S04.Dat.A135_
end

section -- E99Hoop.Slim.S04.Dat.A144p4
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Dat.A144_
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.panOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ ((A144.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
end E99Hoop.Slim.S04.Dat.A144_
end

section -- E99Hoop.Slim.S04.Dat.A107
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04.Dat
namespace A107_
set_option maxRecDepth 1000000 in
def k0_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 6 5 ((A107.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k0_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 0 ((A107.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0_0 := k0_0_p.1
set_option maxRecDepth 1000000 in
def k0_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 1 ((A107.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0_1 := k0_1_p.1
set_option maxRecDepth 1000000 in
def k0_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 2 ((A107.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0_2 := k0_2_p.1
set_option maxRecDepth 1000000 in
def k0_3_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 3 ((A107.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0_3 := k0_3_p.1
set_option maxRecDepth 1000000 in
def k0_4_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 4 ((A107.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0_4 := k0_4_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 6 5 ((A107.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k1_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 0 ((A107.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1_0 := k1_0_p.1
set_option maxRecDepth 1000000 in
def k1_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 1 ((A107.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1_1 := k1_1_p.1
set_option maxRecDepth 1000000 in
def k1_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 2 ((A107.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1_2 := k1_2_p.1
set_option maxRecDepth 1000000 in
def k1_3_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 3 ((A107.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1_3 := k1_3_p.1
set_option maxRecDepth 1000000 in
def k1_4_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 4 ((A107.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1_4 := k1_4_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 6 5 ((A107.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k2_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 0 ((A107.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_0 := k2_0_p.1
set_option maxRecDepth 1000000 in
def k2_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 1 ((A107.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_1 := k2_1_p.1
set_option maxRecDepth 1000000 in
def k2_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 2 ((A107.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_2 := k2_2_p.1
set_option maxRecDepth 1000000 in
def k2_3_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 3 ((A107.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_3 := k2_3_p.1
set_option maxRecDepth 1000000 in
def k2_4_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 4 ((A107.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2_4 := k2_4_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 6 5 ((A107.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k3_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 0 ((A107.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3_0 := k3_0_p.1
set_option maxRecDepth 1000000 in
def k3_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 1 ((A107.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3_1 := k3_1_p.1
set_option maxRecDepth 1000000 in
def k3_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 2 ((A107.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3_2 := k3_2_p.1
set_option maxRecDepth 1000000 in
def k3_3_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 3 ((A107.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3_3 := k3_3_p.1
set_option maxRecDepth 1000000 in
def k3_4_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 4 ((A107.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3_4 := k3_4_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 6 5 ((A107.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k4_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 0 ((A107.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4_0 := k4_0_p.1
set_option maxRecDepth 1000000 in
def k4_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 1 ((A107.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4_1 := k4_1_p.1
set_option maxRecDepth 1000000 in
def k4_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 2 ((A107.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4_2 := k4_2_p.1
set_option maxRecDepth 1000000 in
def k4_3_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 3 ((A107.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4_3 := k4_3_p.1
set_option maxRecDepth 1000000 in
def k4_4_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 4 ((A107.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4_4 := k4_4_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A107.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
def h0_p : PLift (HoldL s32 32 W15b198.tableA ((A107.getD 0 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k0_0) k0_1) k0_2) k0_3) k0_4)⟩
abbrev h0 := h0_p.1
set_option maxRecDepth 1000000 in
def h1_p : PLift (HoldL s32 32 W15b198.tableA ((A107.getD 1 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k1_0) k1_1) k1_2) k1_3) k1_4)⟩
abbrev h1 := h1_p.1
set_option maxRecDepth 1000000 in
def h2_p : PLift (HoldL s32 32 W15b198.tableA ((A107.getD 2 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k2_0) k2_1) k2_2) k2_3) k2_4)⟩
abbrev h2 := h2_p.1
set_option maxRecDepth 1000000 in
def h3_p : PLift (HoldL s32 32 W15b198.tableA ((A107.getD 3 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k3_0) k3_1) k3_2) k3_3) k3_4)⟩
abbrev h3 := h3_p.1
set_option maxRecDepth 1000000 in
def h4_p : PLift (HoldL s32 32 W15b198.tableA ((A107.getD 4 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k4 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k4_0) k4_1) k4_2) k4_3) k4_4)⟩
abbrev h4 := h4_p.1
end A107_
open A107_ in
set_option maxRecDepth 1000000 in
theorem A107_ok : ChunkG s32 32 W15b198.tableA kA15N32 A107 :=
  ⟨List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩, errs⟩
end E99Hoop.Slim.S04.Dat
end

section -- E99Hoop.Slim.W6.Tip.A145w
open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.Tip
set_option maxRecDepth 1000000 in
def A145_k0_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 10 9 ((A145.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A145_k0 := A145_k0_p.1
set_option maxRecDepth 1000000 in
def A145_k0_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 0 ((A145.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A145_k0_0 := A145_k0_0_p.1
set_option maxRecDepth 1000000 in
def A145_k0_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 1 ((A145.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A145_k0_1 := A145_k0_1_p.1
set_option maxRecDepth 1000000 in
def A145_k0_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 2 ((A145.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A145_k0_2 := A145_k0_2_p.1
set_option maxRecDepth 1000000 in
def A145_k0_3_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 3 ((A145.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A145_k0_3 := A145_k0_3_p.1
set_option maxRecDepth 1000000 in
def A145_k0_4_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 4 ((A145.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A145_k0_4 := A145_k0_4_p.1
set_option maxRecDepth 1000000 in
def A145_k0_5_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 5 ((A145.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A145_k0_5 := A145_k0_5_p.1
set_option maxRecDepth 1000000 in
def A145_k0_6_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 6 ((A145.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A145_k0_6 := A145_k0_6_p.1
set_option maxRecDepth 1000000 in
def A145_k0_7_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 7 ((A145.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A145_k0_7 := A145_k0_7_p.1
set_option maxRecDepth 1000000 in
def A145_k0_8_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 8 ((A145.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A145_k0_8 := A145_k0_8_p.1
set_option maxRecDepth 1000000 in
def A145_k1_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 10 2 ((A145.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A145_k1 := A145_k1_p.1
set_option maxRecDepth 1000000 in
def A145_k1_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 0 ((A145.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A145_k1_0 := A145_k1_0_p.1
set_option maxRecDepth 1000000 in
def A145_k1_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 1 ((A145.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A145_k1_1 := A145_k1_1_p.1
set_option maxRecDepth 1000000 in
def A145_h0_p : PLift (HoldL s32 32 W15b198.tableA ((A145.getD 0 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) A145_k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A145_k0_0) A145_k0_1) A145_k0_2) A145_k0_3) A145_k0_4) A145_k0_5) A145_k0_6) A145_k0_7) A145_k0_8)⟩
abbrev A145_h0 := A145_h0_p.1
set_option maxRecDepth 1000000 in
def A145_h1_p : PLift (HoldL s32 32 W15b198.tableA ((A145.getD 1 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) A145_k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A145_k1_0) A145_k1_1)⟩
abbrev A145_h1 := A145_h1_p.1
end E99Hoop.Slim.W6.Tip
end

section -- E99Hoop.Slim.S04.Dat.A116
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04.Dat
namespace A116_
set_option maxRecDepth 1000000 in
def h0_p : PLift (HoldL s32 32 W15b198.tableA ((A116.getD 0 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0⟩
abbrev h0 := h0_p.1
set_option maxRecDepth 1000000 in
def h1_p : PLift (HoldL s32 32 W15b198.tableA ((A116.getD 1 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1⟩
abbrev h1 := h1_p.1
set_option maxRecDepth 1000000 in
def h2_p : PLift (HoldL s32 32 W15b198.tableA ((A116.getD 2 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2⟩
abbrev h2 := h2_p.1
set_option maxRecDepth 1000000 in
def h3_p : PLift (HoldL s32 32 W15b198.tableA ((A116.getD 3 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3⟩
abbrev h3 := h3_p.1
set_option maxRecDepth 1000000 in
def h4_p : PLift (HoldL s32 32 W15b198.tableA ((A116.getD 4 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k4⟩
abbrev h4 := h4_p.1
end A116_
open A116_ in
set_option maxRecDepth 1000000 in
theorem A116_holds : ∀ lev ∈ A116, HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩
end E99Hoop.Slim.S04.Dat
end

section -- E99Hoop.Slim.S04.Dat.A119
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04.Dat
namespace A119_
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A119.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
def h0_p : PLift (HoldL s32 32 W15b198.tableA ((A119.getD 0 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0⟩
abbrev h0 := h0_p.1
set_option maxRecDepth 1000000 in
def h1_p : PLift (HoldL s32 32 W15b198.tableA ((A119.getD 1 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1⟩
abbrev h1 := h1_p.1
set_option maxRecDepth 1000000 in
def h2_p : PLift (HoldL s32 32 W15b198.tableA ((A119.getD 2 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2⟩
abbrev h2 := h2_p.1
set_option maxRecDepth 1000000 in
def h3_p : PLift (HoldL s32 32 W15b198.tableA ((A119.getD 3 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3⟩
abbrev h3 := h3_p.1
set_option maxRecDepth 1000000 in
def h4_p : PLift (HoldL s32 32 W15b198.tableA ((A119.getD 4 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k4⟩
abbrev h4 := h4_p.1
end A119_
open A119_ in
set_option maxRecDepth 1000000 in
theorem A119_ok : ChunkG s32 32 W15b198.tableA kA15N32 A119 :=
  ⟨List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩, errs⟩
end E99Hoop.Slim.S04.Dat
end

section -- E99Hoop.Slim.S04.Dat.A123
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04.Dat
namespace A123_
set_option maxRecDepth 1000000 in
def k0_p : PLift (Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 12 3 ((A123.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def h0_p : PLift (HoldL s32 32 W15b198.tableA ((A123.getD 0 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k0_0) k0_1) k0_2)⟩
abbrev h0 := h0_p.1
set_option maxRecDepth 1000000 in
def h1_p : PLift (HoldL s32 32 W15b198.tableA ((A123.getD 1 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1⟩
abbrev h1 := h1_p.1
set_option maxRecDepth 1000000 in
def h2_p : PLift (HoldL s32 32 W15b198.tableA ((A123.getD 2 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2⟩
abbrev h2 := h2_p.1
set_option maxRecDepth 1000000 in
def h3_p : PLift (HoldL s32 32 W15b198.tableA ((A123.getD 3 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3⟩
abbrev h3 := h3_p.1
end A123_
open A123_ in
set_option maxRecDepth 1000000 in
theorem A123_holds : ∀ lev ∈ A123, HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩
end E99Hoop.Slim.S04.Dat
end

section -- E99Hoop.Slim.S04.Dat.A124
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04.Dat
namespace A124_
set_option maxRecDepth 1000000 in
def h0_p : PLift (HoldL s32 32 W15b198.tableA ((A124.getD 0 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0⟩
abbrev h0 := h0_p.1
set_option maxRecDepth 1000000 in
def h1_p : PLift (HoldL s32 32 W15b198.tableA ((A124.getD 1 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1⟩
abbrev h1 := h1_p.1
set_option maxRecDepth 1000000 in
def h2_p : PLift (HoldL s32 32 W15b198.tableA ((A124.getD 2 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2⟩
abbrev h2 := h2_p.1
set_option maxRecDepth 1000000 in
def h3_p : PLift (HoldL s32 32 W15b198.tableA ((A124.getD 3 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3⟩
abbrev h3 := h3_p.1
end A124_
open A124_ in
set_option maxRecDepth 1000000 in
theorem A124_holds : ∀ lev ∈ A124, HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩
end E99Hoop.Slim.S04.Dat
end

section -- E99Hoop.Slim.S04.Dat.A126
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04.Dat
namespace A126_
set_option maxRecDepth 1000000 in
def h0_p : PLift (HoldL s32 32 W15b198.tableA ((A126.getD 0 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0⟩
abbrev h0 := h0_p.1
set_option maxRecDepth 1000000 in
def h1_p : PLift (HoldL s32 32 W15b198.tableA ((A126.getD 1 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1⟩
abbrev h1 := h1_p.1
set_option maxRecDepth 1000000 in
def h2_p : PLift (HoldL s32 32 W15b198.tableA ((A126.getD 2 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2⟩
abbrev h2 := h2_p.1
set_option maxRecDepth 1000000 in
def h3_p : PLift (HoldL s32 32 W15b198.tableA ((A126.getD 3 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3⟩
abbrev h3 := h3_p.1
end A126_
open A126_ in
set_option maxRecDepth 1000000 in
theorem A126_holds : ∀ lev ∈ A126, HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩
end E99Hoop.Slim.S04.Dat
end
