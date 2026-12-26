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

section -- E99Hoop.Slim.W6.Fast.A001f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A001f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A001)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A001)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A001)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A001)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A001)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A001)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A001)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A001)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A001)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A001)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A001)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A001)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A001)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A001)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A001)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A001f_
set_option maxRecDepth 1000000 in
theorem A001_f : ChunkOK W15b198.tableA kA15N24 (low (A001)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A001f_.lay rfl A001f_.all A001f_.turns A001f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A004f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A004f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A004)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A004)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A004)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A004)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A004)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A004)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A004)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A004)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A004)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A004)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A004)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A004)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A004)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A004)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A004)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A004f_
set_option maxRecDepth 1000000 in
theorem A004_f : ChunkOK W15b198.tableA kA15N24 (low (A004)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A004f_.lay rfl A004f_.all A004f_.turns A004f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A007f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A007f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A007)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A007)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A007)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A007)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A007)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A007)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A007)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A007)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A007)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A007)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A007)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A007)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A007)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A007)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A007)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A007)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A007)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A007f_
set_option maxRecDepth 1000000 in
theorem A007_f : ChunkOK W15b198.tableA kA15N24 (low (A007)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A007f_.lay rfl A007f_.all A007f_.turns A007f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A008f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A008f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A008 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A008 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A008 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A008 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A008 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A008 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A008 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A008 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A008 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A008 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A008 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A008 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A008 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A008 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A008 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A008f_
set_option maxRecDepth 1000000 in
theorem A008_f : ChunkOK W15b198.tableA kA15N24 (low (pick A008 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A008f_.lay rfl A008f_.all A008f_.turns A008f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A009f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A009f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A009f_
set_option maxRecDepth 1000000 in
theorem A009_f : ChunkOK W15b198.tableA kA15N24 (low (pick A009 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A009f_.lay rfl A009f_.all A009f_.turns A009f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A010e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A010e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((pick A010 [1, 2]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((pick A010 [1, 2]).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A010 [1, 2]), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A010 [1, 2]), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, fun _ h => absurd h List.not_mem_nil⟩⟩
end A010e_
set_option maxRecDepth 1000000 in
theorem A010_e : ∀ lev ∈ (pick A010 [1, 2]), HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A010e_.lay (A010e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A010e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A012f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A012f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A012)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A012)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A012)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A012)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A012)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A012)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A012)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A012)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A012)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A012)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A012)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A012)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A012)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A012)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A012)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A012)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A012)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A012)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A012f_
set_option maxRecDepth 1000000 in
theorem A012_f : ChunkOK W15b198.tableA kA15N24 (low (A012)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A012f_.lay rfl A012f_.all A012f_.turns A012f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A015e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A015e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((pick A015 [6]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A015 [6]), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A015 [6]), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, fun _ h => absurd h List.not_mem_nil⟩
end A015e_
set_option maxRecDepth 1000000 in
theorem A015_e : ∀ lev ∈ (pick A015 [6]), HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A015e_.lay (A015e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A015e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A016f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A016f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A016)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A016)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A016)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A016)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A016)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A016)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A016)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A016)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A016)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A016)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A016)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A016)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A016)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A016)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A016)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A016)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A016f_
set_option maxRecDepth 1000000 in
theorem A016_f : ChunkOK W15b198.tableA kA15N24 (low (A016)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A016f_.lay rfl A016f_.all A016f_.turns A016f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A020f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A020f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A020)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A020)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A020)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A020)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A020)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A020)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A020)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A020)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A020)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A020)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A020)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A020)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A020)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A020)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A020)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A020)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A020)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A020)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A020f_
set_option maxRecDepth 1000000 in
theorem A020_f : ChunkOK W15b198.tableA kA15N24 (low (A020)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A020f_.lay rfl A020f_.all A020f_.turns A020f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A034f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A034f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A034)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A034)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A034)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A034)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A034)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A034)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A034)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A034)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A034)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A034)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A034)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A034)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A034)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A034)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A034)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A034)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A034)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A034)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A034f_
set_option maxRecDepth 1000000 in
theorem A034_f : ChunkOK W15b198.tableA kA15N24 (low (A034)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A034f_.lay rfl A034f_.all A034f_.turns A034f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A048f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A048f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14])).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14])), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A048f_
set_option maxRecDepth 1000000 in
theorem A048_f : ChunkOK W15b198.tableA kA15N24 (low (pick A048 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A048f_.lay rfl A048f_.all A048f_.turns A048f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A053f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A053f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A053 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A053 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A053 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A053 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A053 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A053 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A053 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A053 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A053 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A053 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A053 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A053 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A053 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A053 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A053f_
set_option maxRecDepth 1000000 in
theorem A053_f : ChunkOK W15b198.tableA kA15N24 (low (pick A053 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A053f_.lay rfl A053f_.all A053f_.turns A053f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A059f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A059f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A059f_
set_option maxRecDepth 1000000 in
theorem A059_f : ChunkOK W15b198.tableA kA15N24 (low (pick A059 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A059f_.lay rfl A059f_.all A059f_.turns A059f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A060f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A060f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A060)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A060)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A060)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A060)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A060)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A060)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A060)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A060)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A060)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A060)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A060)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A060)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A060)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A060)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A060)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A060)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A060)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A060)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A060f_
set_option maxRecDepth 1000000 in
theorem A060_f : ChunkOK W15b198.tableA kA15N24 (low (A060)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A060f_.lay rfl A060f_.all A060f_.turns A060f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A079f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A079f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A079f_
set_option maxRecDepth 1000000 in
theorem A079_f : ChunkOK W15b198.tableA kA15N24 (low (pick A079 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A079f_.lay rfl A079f_.all A079f_.turns A079f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A084f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A084f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A084)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A084)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A084)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A084)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A084)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A084)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A084)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A084)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A084)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A084)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A084)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A084)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A084)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A084)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A084)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A084)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A084)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A084)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A084f_
set_option maxRecDepth 1000000 in
theorem A084_f : ChunkOK W15b198.tableA kA15N24 (low (A084)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A084f_.lay rfl A084f_.all A084f_.turns A084f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A093f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A093f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A093 [1, 2, 3, 4, 5])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A093 [1, 2, 3, 4, 5])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A093 [1, 2, 3, 4, 5])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A093 [1, 2, 3, 4, 5])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (pick A093 [1, 2, 3, 4, 5])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick A093 [1, 2, 3, 4, 5])), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (pick A093 [1, 2, 3, 4, 5])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick A093 [1, 2, 3, 4, 5])), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩
end A093f_
set_option maxRecDepth 1000000 in
theorem A093_f : ChunkOK W15b198.tableA kA15N24 (low (pick A093 [1, 2, 3, 4, 5])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A093f_.lay rfl A093f_.all A093f_.turns A093f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A103e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A103e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((pick A103 [4]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A103 [4]), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A103 [4]), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, fun _ h => absurd h List.not_mem_nil⟩
end A103e_
set_option maxRecDepth 1000000 in
theorem A103_e : ∀ lev ∈ (pick A103 [4]), HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A103e_.lay (A103e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A103e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A105f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A105f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A105)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A105)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A105)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A105)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A105)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A105)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A105)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A105)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A105)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A105)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A105)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A105)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (((low (A105)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (A105)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N24 (low (A105)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (A105)), W5.panOKF test Slim.S02.KA_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_384.glob Slim.S02.KA_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A105f_
set_option maxRecDepth 1000000 in
theorem A105_f : ChunkOK W15b198.tableA kA15N24 (low (A105)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_384.tab_ok (Slim.S02.Kn.levRoom_AM (J := 5) (by decide)) A105f_.lay rfl A105f_.all A105f_.turns A105f_.errs).toOK
end E99Hoop.Slim.W6.L
end
