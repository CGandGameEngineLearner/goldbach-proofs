import Mathlib
import Conjectures.Erdos.P99.Part063
import Conjectures.Erdos.P99.Part064
import Conjectures.Erdos.P99.Part069
import Conjectures.Erdos.P99.Part074
import Conjectures.Erdos.P99.Part078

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

section -- E99Hoop.Slim.W6.Fast.A022q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A022q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A022.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A022.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A022.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A022.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A022.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A022.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A022.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A022.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A022.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A022.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A022.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A022.getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A022.getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A022, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A022.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A022, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A022q_
set_option maxRecDepth 1000000 in
theorem A022_q : ChunkG s32 32 W15b198.tableA kA15N32 A022 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A022q_.lay rfl A022q_.all A022q_.turns A022q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A023q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A023q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A023.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A023.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A023.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A023.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A023.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A023.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A023.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A023.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A023.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A023.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A023.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A023.getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A023, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A023.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A023, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A023q_
set_option maxRecDepth 1000000 in
theorem A023_q : ChunkG s32 32 W15b198.tableA kA15N32 A023 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A023q_.lay rfl A023q_.all A023q_.turns A023q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A025q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A025q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]), ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 (pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]), W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A025q_
set_option maxRecDepth 1000000 in
theorem A025_q : ChunkG s32 32 W15b198.tableA kA15N32 (pick A025 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]) :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A025q_.lay rfl A025q_.all A025q_.turns A025q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A026q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A026q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A026.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A026.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A026.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A026.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A026.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A026.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A026.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A026.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A026.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A026.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A026.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A026.getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A026.getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A026.getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A026, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A026.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A026, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A026q_
set_option maxRecDepth 1000000 in
theorem A026_q : ChunkG s32 32 W15b198.tableA kA15N32 A026 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A026q_.lay rfl A026q_.all A026q_.turns A026q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A027q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A027q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A027.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A027.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A027.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A027.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A027.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A027.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A027.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A027.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A027.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A027.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A027.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A027.getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A027.getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A027.getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A027.getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A027, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A027.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A027, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A027q_
set_option maxRecDepth 1000000 in
theorem A027_q : ChunkG s32 32 W15b198.tableA kA15N32 A027 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A027q_.lay rfl A027q_.all A027q_.turns A027q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A029q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A029q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A029.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A029.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A029.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A029.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A029.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A029.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A029.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A029.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A029.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A029.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A029.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A029.getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A029.getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A029.getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A029.getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A029, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A029.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A029, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A029q_
set_option maxRecDepth 1000000 in
theorem A029_q : ChunkG s32 32 W15b198.tableA kA15N32 A029 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A029q_.lay rfl A029q_.all A029q_.turns A029q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A038q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A038q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A038.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A038.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A038, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A038.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A038, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, fun _ h => absurd h List.not_mem_nil⟩⟩
end A038q_
set_option maxRecDepth 1000000 in
theorem A038_q : ChunkG s32 32 W15b198.tableA kA15N32 A038 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A038q_.lay rfl A038q_.all A038q_.turns A038q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A043q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A043q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A043.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A043.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A043.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A043.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A043.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A043.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A043.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A043.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A043.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A043.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A043.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A043.getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A043.getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A043.getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A043.getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A043, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A043.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A043, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A043q_
set_option maxRecDepth 1000000 in
theorem A043_q : ChunkG s32 32 W15b198.tableA kA15N32 A043 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A043q_.lay rfl A043q_.all A043q_.turns A043q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A046q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A046q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A046.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A046.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A046.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A046.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A046.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A046.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A046.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A046.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A046.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A046.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A046.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A046.getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A046.getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A046.getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A046, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A046.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A046, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A046q_
set_option maxRecDepth 1000000 in
theorem A046_q : ChunkG s32 32 W15b198.tableA kA15N32 A046 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A046q_.lay rfl A046q_.all A046q_.turns A046q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A051q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A051q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A051.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A051.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A051.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A051.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A051.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A051.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A051.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A051.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A051.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A051.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A051.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A051, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A051.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A051, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A051q_
set_option maxRecDepth 1000000 in
theorem A051_q : ChunkG s32 32 W15b198.tableA kA15N32 A051 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A051q_.lay rfl A051q_.all A051q_.turns A051q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A052q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A052q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]), ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 (pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]), W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A052q_
set_option maxRecDepth 1000000 in
theorem A052_q : ChunkG s32 32 W15b198.tableA kA15N32 (pick A052 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]) :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A052q_.lay rfl A052q_.all A052q_.turns A052q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A065q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A065q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A065.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A065.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A065.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A065.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A065.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A065.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A065.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A065.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A065.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A065.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A065.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A065.getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A065.getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A065.getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A065, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A065.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A065, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A065q_
set_option maxRecDepth 1000000 in
theorem A065_q : ChunkG s32 32 W15b198.tableA kA15N32 A065 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A065q_.lay rfl A065q_.all A065q_.turns A065q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A066q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A066q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A066.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A066.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A066.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A066.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A066.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A066.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A066.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A066.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A066.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A066.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A066.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A066.getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A066.getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A066.getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A066.getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A066, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A066.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A066, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A066q_
set_option maxRecDepth 1000000 in
theorem A066_q : ChunkG s32 32 W15b198.tableA kA15N32 A066 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A066q_.lay rfl A066q_.all A066q_.turns A066q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A067q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A067q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14]).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14]).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14]).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14]).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14]).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14]).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14]).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14]).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14]).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14]).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14]).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14]).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14]), ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 (pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14]).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14]), W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A067q_
set_option maxRecDepth 1000000 in
theorem A067_q : ChunkG s32 32 W15b198.tableA kA15N32 (pick A067 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14]) :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A067q_.lay rfl A067q_.all A067q_.turns A067q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A070q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A070q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]), ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 (pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]), W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A070q_
set_option maxRecDepth 1000000 in
theorem A070_q : ChunkG s32 32 W15b198.tableA kA15N32 (pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]) :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A070q_.lay rfl A070q_.all A070q_.turns A070q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A072q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A072q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 (pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A072q_
set_option maxRecDepth 1000000 in
theorem A072_q : ChunkG s32 32 W15b198.tableA kA15N32 (pick A072 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]) :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A072q_.lay rfl A072q_.all A072q_.turns A072q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A074q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A074q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A074.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A074.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A074.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A074.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A074.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A074.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A074.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A074.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A074.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A074.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A074.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A074.getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A074.getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A074.getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A074.getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A074, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A074.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A074, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A074q_
set_option maxRecDepth 1000000 in
theorem A074_q : ChunkG s32 32 W15b198.tableA kA15N32 A074 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A074q_.lay rfl A074q_.all A074q_.turns A074q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A075q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A075q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A075.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A075.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A075.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A075.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A075.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A075.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A075.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A075.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A075.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A075.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A075.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A075.getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A075.getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A075.getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A075.getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A075, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A075.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A075, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A075q_
set_option maxRecDepth 1000000 in
theorem A075_q : ChunkG s32 32 W15b198.tableA kA15N32 A075 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A075q_.lay rfl A075q_.all A075q_.turns A075q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A090q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A090q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A090.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A090.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A090.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A090, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A090.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A090, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩
end A090q_
set_option maxRecDepth 1000000 in
theorem A090_q : ChunkG s32 32 W15b198.tableA kA15N32 A090 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A090q_.lay rfl A090q_.all A090q_.turns A090q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A092q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A092q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A092.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A092.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A092.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A092.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A092.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A092.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A092.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A092.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A092.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A092.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A092.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A092.getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A092, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A092.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A092, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A092q_
set_option maxRecDepth 1000000 in
theorem A092_q : ChunkG s32 32 W15b198.tableA kA15N32 A092 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A092q_.lay rfl A092q_.all A092q_.turns A092q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A099q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A099q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A099.getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A099, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A099.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A099, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A099q_
set_option maxRecDepth 1000000 in
theorem A099_q : ChunkG s32 32 W15b198.tableA kA15N32 A099 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A099q_.lay rfl A099q_.all A099q_.turns A099q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A100q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A100q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A100.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A100.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A100.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A100.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A100.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A100.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A100.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A100.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A100.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A100.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A100.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A100.getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A100.getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A100.getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A100.getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A100, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A100.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A100, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A100q_
set_option maxRecDepth 1000000 in
theorem A100_q : ChunkG s32 32 W15b198.tableA kA15N32 A100 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A100q_.lay rfl A100q_.all A100q_.turns A100q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A101q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A101q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A101.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A101.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A101.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A101.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A101.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A101.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A101.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A101.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A101.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A101.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A101.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A101.getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A101.getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A101.getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A101.getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A101, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A101.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A101, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A101q_
set_option maxRecDepth 1000000 in
theorem A101_q : ChunkG s32 32 W15b198.tableA kA15N32 A101 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A101q_.lay rfl A101q_.all A101q_.turns A101q_.errs)
end E99Hoop.Slim.W6.L
end
