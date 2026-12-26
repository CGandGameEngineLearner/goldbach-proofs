import Mathlib
import Conjectures.Erdos.P99.Part063
import Conjectures.Erdos.P99.Part064
import Conjectures.Erdos.P99.Part067
import Conjectures.Erdos.P99.Part070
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

section -- E99Hoop.Slim.W6.Fast.A021f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A021f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (A021)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (A021)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (A021)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (A021)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (A021)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (A021)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (A021)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (A021)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (A021)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (A021)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (A021)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (A021)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A021)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A021)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A021)), W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A021f_
set_option maxRecDepth 1000000 in
theorem A021_f : ChunkOK W15b198.tableA kA15N24 (low (A021)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_768.tab_ok (Slim.S02.Kn.levRoom_AM (J := 6) (by decide)) A021f_.lay rfl A021f_.all A021f_.turns A021f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A040e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A040e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((pick A040 [0]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A040 [0]), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A040 [0]), W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, fun _ h => absurd h List.not_mem_nil⟩
end A040e_
set_option maxRecDepth 1000000 in
theorem A040_e : ∀ lev ∈ (pick A040 [0]), HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_768.tab_ok (Slim.S02.Kn.levRoom_AM (J := 6) (by decide)) A040e_.lay (A040e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A040e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A040f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A040f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])), W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A040f_
set_option maxRecDepth 1000000 in
theorem A040_f : ChunkOK W15b198.tableA kA15N24 (low (pick A040 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_768.tab_ok (Slim.S02.Kn.levRoom_AM (J := 6) (by decide)) A040f_.lay rfl A040f_.all A040f_.turns A040f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A041e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A041e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((pick A041 [11, 12]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((pick A041 [11, 12]).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A041 [11, 12]), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A041 [11, 12]), W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, fun _ h => absurd h List.not_mem_nil⟩⟩
end A041e_
set_option maxRecDepth 1000000 in
theorem A041_e : ∀ lev ∈ (pick A041 [11, 12]), HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_768.tab_ok (Slim.S02.Kn.levRoom_AM (J := 6) (by decide)) A041e_.lay (A041e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A041e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A041f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A041f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A041 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A041 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A041 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A041 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A041 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A041 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A041 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A041 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A041 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A041 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A041 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A041 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A041 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A041 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A041 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])), W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A041f_
set_option maxRecDepth 1000000 in
theorem A041_f : ChunkOK W15b198.tableA kA15N24 (low (pick A041 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_768.tab_ok (Slim.S02.Kn.levRoom_AM (J := 6) (by decide)) A041f_.lay rfl A041f_.all A041f_.turns A041f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A042e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A042e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((pick A042 [12]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A042 [12]), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A042 [12]), W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, fun _ h => absurd h List.not_mem_nil⟩
end A042e_
set_option maxRecDepth 1000000 in
theorem A042_e : ∀ lev ∈ (pick A042 [12]), HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_768.tab_ok (Slim.S02.Kn.levRoom_AM (J := 6) (by decide)) A042e_.lay (A042e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A042e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A042f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A042f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A042 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A042 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A042 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A042 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A042 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A042 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A042 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A042 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A042 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A042 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A042 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A042 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A042 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A042 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])), W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A042f_
set_option maxRecDepth 1000000 in
theorem A042_f : ChunkOK W15b198.tableA kA15N24 (low (pick A042 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_768.tab_ok (Slim.S02.Kn.levRoom_AM (J := 6) (by decide)) A042f_.lay rfl A042f_.all A042f_.turns A042f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A045e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A045e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((pick A045 [10]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A045 [10]), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A045 [10]), W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, fun _ h => absurd h List.not_mem_nil⟩
end A045e_
set_option maxRecDepth 1000000 in
theorem A045_e : ∀ lev ∈ (pick A045 [10]), HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_768.tab_ok (Slim.S02.Kn.levRoom_AM (J := 6) (by decide)) A045e_.lay (A045e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A045e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A045f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A045f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13])).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13])), W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A045f_
set_option maxRecDepth 1000000 in
theorem A045_f : ChunkOK W15b198.tableA kA15N24 (low (pick A045 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_768.tab_ok (Slim.S02.Kn.levRoom_AM (J := 6) (by decide)) A045f_.lay rfl A045f_.all A045f_.turns A045f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A097e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A097e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((pick A097 [6]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A097 [6]), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A097 [6]), W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, fun _ h => absurd h List.not_mem_nil⟩
end A097e_
set_option maxRecDepth 1000000 in
theorem A097_e : ∀ lev ∈ (pick A097 [6]), HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_768.tab_ok (Slim.S02.Kn.levRoom_AM (J := 6) (by decide)) A097e_.lay (A097e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A097e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A097f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A097f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A097 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A097 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A097 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A097 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A097 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A097 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A097 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A097 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A097 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A097 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A097 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A097 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A097 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A097 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A097 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])), W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A097f_
set_option maxRecDepth 1000000 in
theorem A097_f : ChunkOK W15b198.tableA kA15N24 (low (pick A097 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_768.tab_ok (Slim.S02.Kn.levRoom_AM (J := 6) (by decide)) A097f_.lay rfl A097f_.all A097f_.turns A097f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A098f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A098f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (((low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])), W5.panOKF test Slim.S02.KA_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_768.glob Slim.S02.KA_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A098f_
set_option maxRecDepth 1000000 in
theorem A098_f : ChunkOK W15b198.tableA kA15N24 (low (pick A098 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_768.tab_ok (Slim.S02.Kn.levRoom_AM (J := 6) (by decide)) A098f_.lay rfl A098f_.all A098f_.turns A098f_.errs).toOK
end E99Hoop.Slim.W6.L
end
