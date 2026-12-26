import Mathlib
import Conjectures.Erdos.P99.Part063
import Conjectures.Erdos.P99.Part064
import Conjectures.Erdos.P99.Part067
import Conjectures.Erdos.P99.Part069
import Conjectures.Erdos.P99.Part074
import Conjectures.Erdos.P99.Part075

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

section -- E99Hoop.Slim.W6.Fast.A019e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A019e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A019.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A019.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A019.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A019.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A019.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A019.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A019.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A019.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A019.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A019.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A019.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A019.getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A019.getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A019, ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A019, W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A019e_
set_option maxRecDepth 1000000 in
theorem A019_e : ∀ lev ∈ A019, HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A019e_.lay (A019e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A019e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A024e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A024e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A024.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A024.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A024.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A024.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A024.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A024.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A024.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A024.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A024.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A024.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A024.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A024.getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A024.getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A024.getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A024, ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A024, W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A024e_
set_option maxRecDepth 1000000 in
theorem A024_e : ∀ lev ∈ A024, HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A024e_.lay (A024e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A024e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A030e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A030e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A030 [12, 13, 14]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A030 [12, 13, 14]).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A030 [12, 13, 14]).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A030 [12, 13, 14]), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A030 [12, 13, 14]), W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩
end A030e_
set_option maxRecDepth 1000000 in
theorem A030_e : ∀ lev ∈ (pick A030 [12, 13, 14]), HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A030e_.lay (A030e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A030e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A030f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A030f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A030 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A030 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A030 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A030 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A030 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A030 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A030 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A030 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A030 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A030 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A030 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A030 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A030 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A030 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A030 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])), W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A030f_
set_option maxRecDepth 1000000 in
theorem A030_f : ChunkOK W15b198.tableA kA15N24 (low (pick A030 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A030f_.lay rfl A030f_.all A030f_.turns A030f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A039f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A039f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A039)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A039)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A039)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A039)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A039)), W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, fun _ h => absurd h List.not_mem_nil⟩⟩
end A039f_
set_option maxRecDepth 1000000 in
theorem A039_f : ChunkOK W15b198.tableA kA15N24 (low (A039)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A039f_.lay rfl A039f_.all A039f_.turns A039f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A071f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A071f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A071)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A071)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A071)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A071)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A071)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A071)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A071)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A071)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A071)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A071)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A071)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A071)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A071)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A071)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A071)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A071)), W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A071f_
set_option maxRecDepth 1000000 in
theorem A071_f : ChunkOK W15b198.tableA kA15N24 (low (A071)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A071f_.lay rfl A071f_.all A071f_.turns A071f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A073f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A073f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A073)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A073)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A073)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A073)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A073)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A073)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A073)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A073)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A073)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A073)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A073)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A073)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A073)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A073)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A073)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A073)), W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A073f_
set_option maxRecDepth 1000000 in
theorem A073_f : ChunkOK W15b198.tableA kA15N24 (low (A073)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A073f_.lay rfl A073f_.all A073f_.turns A073f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A076e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A076e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A076.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A076.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A076.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A076.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A076.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A076.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A076.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A076.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A076.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A076.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A076.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ ((A076.getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A076, ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A076, W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A076e_
set_option maxRecDepth 1000000 in
theorem A076_e : ∀ lev ∈ A076, HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A076e_.lay (A076e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A076e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A077e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A077e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A077 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A077 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A077 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A077 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A077 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A077 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A077 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A077 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A077 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A077 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A077 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A077 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A077 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]), W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A077e_
set_option maxRecDepth 1000000 in
theorem A077_e : ∀ lev ∈ (pick A077 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]), HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A077e_.lay (A077e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A077e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A077f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A077f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A077 [0])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A077 [0])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A077 [0])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A077 [0])), W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, fun _ h => absurd h List.not_mem_nil⟩
end A077f_
set_option maxRecDepth 1000000 in
theorem A077_f : ChunkOK W15b198.tableA kA15N24 (low (pick A077 [0])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A077f_.lay rfl A077f_.all A077f_.turns A077f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A078e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A078e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A078 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A078 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A078 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A078 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A078 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A078 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A078 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A078 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A078 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A078 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A078 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A078 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A078 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A078e_
set_option maxRecDepth 1000000 in
theorem A078_e : ∀ lev ∈ (pick A078 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A078e_.lay (A078e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A078e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A078f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A078f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A078 [11])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A078 [11])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A078 [11])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A078 [11])), W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, fun _ h => absurd h List.not_mem_nil⟩
end A078f_
set_option maxRecDepth 1000000 in
theorem A078_f : ChunkOK W15b198.tableA kA15N24 (low (pick A078 [11])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A078f_.lay rfl A078f_.all A078f_.turns A078f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A080e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A080e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A080 [13, 14]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A080 [13, 14]).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A080 [13, 14]), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A080 [13, 14]), W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, fun _ h => absurd h List.not_mem_nil⟩⟩
end A080e_
set_option maxRecDepth 1000000 in
theorem A080_e : ∀ lev ∈ (pick A080 [13, 14]), HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A080e_.lay (A080e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A080e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A080f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A080f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])), W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A080f_
set_option maxRecDepth 1000000 in
theorem A080_f : ChunkOK W15b198.tableA kA15N24 (low (pick A080 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A080f_.lay rfl A080f_.all A080f_.turns A080f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A082f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A082f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A082)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A082)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A082)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A082)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A082)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A082)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A082)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A082)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A082)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A082)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A082)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A082)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A082)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A082)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A082)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A082)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A082)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A082)), W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A082f_
set_option maxRecDepth 1000000 in
theorem A082_f : ChunkOK W15b198.tableA kA15N24 (low (A082)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A082f_.lay rfl A082f_.all A082f_.turns A082f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A083f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A083f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A083)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A083)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A083)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A083)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A083)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A083)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A083)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A083)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A083)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A083)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A083)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A083)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A083)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A083)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A083)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A083)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A083)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A083)), W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A083f_
set_option maxRecDepth 1000000 in
theorem A083_f : ChunkOK W15b198.tableA kA15N24 (low (A083)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A083f_.lay rfl A083f_.all A083f_.turns A083f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A088f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A088f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A088)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A088)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A088)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A088)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A088)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A088)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A088)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A088)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A088)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A088)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A088)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A088)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A088)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A088)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A088)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A088)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A088)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A088)), W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A088f_
set_option maxRecDepth 1000000 in
theorem A088_f : ChunkOK W15b198.tableA kA15N24 (low (A088)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A088f_.lay rfl A088f_.all A088f_.turns A088f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A091f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A091f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A091)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A091)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A091)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A091)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A091)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A091)), W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩
end A091f_
set_option maxRecDepth 1000000 in
theorem A091_f : ChunkOK W15b198.tableA kA15N24 (low (A091)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A091f_.lay rfl A091f_.all A091f_.turns A091f_.errs).toOK
end E99Hoop.Slim.W6.L
end
