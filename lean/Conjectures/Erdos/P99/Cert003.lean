import Mathlib
import Conjectures.Erdos.P99.Part062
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

section -- E99Hoop.Slim.W6.Fast.A000f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A000f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A000)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A000)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A000)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A000)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A000)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A000)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A000)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A000)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A000)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A000)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A000)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A000)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A000)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A000)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A000)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A000f_
set_option maxRecDepth 1000000 in
theorem A000_f : ChunkOK W15b198.tableA kA15N24 (low (A000)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A000f_.lay rfl A000f_.all A000f_.turns A000f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A003f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A003f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A003)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A003)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A003)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A003)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A003)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A003)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A003)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A003)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A003)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A003)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A003)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A003)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A003)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A003)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A003)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A003f_
set_option maxRecDepth 1000000 in
theorem A003_f : ChunkOK W15b198.tableA kA15N24 (low (A003)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A003f_.lay rfl A003f_.all A003f_.turns A003f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A006f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A006f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A006)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A006)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A006)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A006)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A006)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A006)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A006)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A006)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A006)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A006)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A006)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A006)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A006)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A006)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A006)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A006)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A006f_
set_option maxRecDepth 1000000 in
theorem A006_f : ChunkOK W15b198.tableA kA15N24 (low (A006)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A006f_.lay rfl A006f_.all A006f_.turns A006f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A008e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A008e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((pick A008 [11, 12]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((pick A008 [11, 12]).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A008 [11, 12]), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A008 [11, 12]), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, fun _ h => absurd h List.not_mem_nil⟩⟩
end A008e_
set_option maxRecDepth 1000000 in
theorem A008_e : ∀ lev ∈ (pick A008 [11, 12]), HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A008e_.lay (A008e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A008e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A011f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A011f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A011)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A011)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A011)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A011)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A011)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A011)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A011)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A011)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A011)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A011)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A011)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A011)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A011)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A011)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A011)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A011)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A011)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A011)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A011f_
set_option maxRecDepth 1000000 in
theorem A011_f : ChunkOK W15b198.tableA kA15N24 (low (A011)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A011f_.lay rfl A011f_.all A011f_.turns A011f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A014f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A014f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A014)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A014)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A014)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A014)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A014)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A014)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A014)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A014)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A014)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A014)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A014)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A014)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A014)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A014)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A014)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A014)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A014)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A014)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A014f_
set_option maxRecDepth 1000000 in
theorem A014_f : ChunkOK W15b198.tableA kA15N24 (low (A014)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A014f_.lay rfl A014f_.all A014f_.turns A014f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A015f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A015f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A015 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A015 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A015 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A015 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A015 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A015 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A015 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A015 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A015 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A015 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A015 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A015 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A015 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A015 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A015 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A015f_
set_option maxRecDepth 1000000 in
theorem A015_f : ChunkOK W15b198.tableA kA15N24 (low (pick A015 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A015f_.lay rfl A015f_.all A015f_.turns A015f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A017e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A017e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((pick A017 [14]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A017 [14]), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A017 [14]), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, fun _ h => absurd h List.not_mem_nil⟩
end A017e_
set_option maxRecDepth 1000000 in
theorem A017_e : ∀ lev ∈ (pick A017 [14]), HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A017e_.lay (A017e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A017e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A033f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A033f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A033)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A033)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A033)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A033)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A033)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A033)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A033)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A033)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A033)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A033)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A033)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A033)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A033)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A033)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A033)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A033)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A033)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A033)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A033f_
set_option maxRecDepth 1000000 in
theorem A033_f : ChunkOK W15b198.tableA kA15N24 (low (A033)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A033f_.lay rfl A033f_.all A033f_.turns A033f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A036f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A036f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A036)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A036)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A036)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A036)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A036)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A036)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A036)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A036)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A036)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A036)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A036)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A036)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A036)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A036)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A036)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A036)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A036)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A036)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A036f_
set_option maxRecDepth 1000000 in
theorem A036_f : ChunkOK W15b198.tableA kA15N24 (low (A036)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A036f_.lay rfl A036f_.all A036f_.turns A036f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A037f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A037f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A037 [1, 2, 3, 4])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A037 [1, 2, 3, 4])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A037 [1, 2, 3, 4])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A037 [1, 2, 3, 4])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A037 [1, 2, 3, 4])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A037 [1, 2, 3, 4])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A037 [1, 2, 3, 4])), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩
end A037f_
set_option maxRecDepth 1000000 in
theorem A037_f : ChunkOK W15b198.tableA kA15N24 (low (pick A037 [1, 2, 3, 4])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A037f_.lay rfl A037f_.all A037f_.turns A037f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A054f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A054f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A054)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A054)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A054)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A054)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A054)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A054)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A054)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A054)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A054)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A054)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A054)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A054)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A054)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A054)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A054)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A054)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A054f_
set_option maxRecDepth 1000000 in
theorem A054_f : ChunkOK W15b198.tableA kA15N24 (low (A054)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A054f_.lay rfl A054f_.all A054f_.turns A054f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A063e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A063e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((pick A063 [1]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A063 [1]), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A063 [1]), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, fun _ h => absurd h List.not_mem_nil⟩
end A063e_
set_option maxRecDepth 1000000 in
theorem A063_e : ∀ lev ∈ (pick A063 [1]), HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A063e_.lay (A063e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A063e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A064f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A064f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A064)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A064)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A064)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A064)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A064)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A064)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A064)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A064)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A064)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A064)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A064)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A064)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A064)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A064)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A064)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A064f_
set_option maxRecDepth 1000000 in
theorem A064_f : ChunkOK W15b198.tableA kA15N24 (low (A064)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A064f_.lay rfl A064f_.all A064f_.turns A064f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A068f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A068f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A068f_
set_option maxRecDepth 1000000 in
theorem A068_f : ChunkOK W15b198.tableA kA15N24 (low (pick A068 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A068f_.lay rfl A068f_.all A068f_.turns A068f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A069f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A069f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A069)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A069)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A069)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A069)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A069)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A069)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A069)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A069)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A069)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A069)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A069)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A069)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A069)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A069)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A069)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A069)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A069)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A069)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A069f_
set_option maxRecDepth 1000000 in
theorem A069_f : ChunkOK W15b198.tableA kA15N24 (low (A069)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A069f_.lay rfl A069f_.all A069f_.turns A069f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A085f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A085f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A085f_
set_option maxRecDepth 1000000 in
theorem A085_f : ChunkOK W15b198.tableA kA15N24 (low (pick A085 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A085f_.lay rfl A085f_.all A085f_.turns A085f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A087f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A087f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A087)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A087)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A087)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A087)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A087)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A087)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A087)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A087)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A087)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A087)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A087)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A087)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A087)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A087)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A087)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A087)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A087)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A087)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A087f_
set_option maxRecDepth 1000000 in
theorem A087_f : ChunkOK W15b198.tableA kA15N24 (low (A087)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A087f_.lay rfl A087f_.all A087f_.turns A087f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A102f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A102f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A102)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A102)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A102)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A102)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A102)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A102)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A102)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A102)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A102)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A102)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A102)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A102)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A102)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A102)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A102)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A102)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A102)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A102f_
set_option maxRecDepth 1000000 in
theorem A102_f : ChunkOK W15b198.tableA kA15N24 (low (A102)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A102f_.lay rfl A102f_.all A102f_.turns A102f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A104f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A104f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12])), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A104f_
set_option maxRecDepth 1000000 in
theorem A104_f : ChunkOK W15b198.tableA kA15N24 (low (pick A104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A104f_.lay rfl A104f_.all A104f_.turns A104f_.errs).toOK
end E99Hoop.Slim.W6.L
end
