import Mathlib
import Conjectures.Erdos.P99.Part063
import Conjectures.Erdos.P99.Part064
import Conjectures.Erdos.P99.Part065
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

section -- E99Hoop.Slim.W6.Fast.R000f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R000f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R000)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R000)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R000)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R000)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R000)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R000)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R000)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R000)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R000)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R000)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R000)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R000)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R000)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R000)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R000)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R000f_
set_option maxRecDepth 1000000 in
theorem R000_f : ChunkOK W15b198.tableR kR15N24 (low (R000)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R000f_.lay rfl R000f_.all R000f_.turns R000f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R003f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R003f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R003)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R003)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R003)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R003)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R003)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R003)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R003)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R003)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R003)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R003)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R003)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R003)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R003)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R003)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R003)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R003f_
set_option maxRecDepth 1000000 in
theorem R003_f : ChunkOK W15b198.tableR kR15N24 (low (R003)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R003f_.lay rfl R003f_.all R003f_.turns R003f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R005e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R005e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((pick R005 [10]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick R005 [10]), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick R005 [10]), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, fun _ h => absurd h List.not_mem_nil⟩
end R005e_
set_option maxRecDepth 1000000 in
theorem R005_e : ∀ lev ∈ (pick R005 [10]), HoldL s24 24 W15b198.tableR (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_R (W5.panF test_ok Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R005e_.lay (R005e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact R005e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R005f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R005f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R005 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R005 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R005 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R005 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R005 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R005 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R005 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R005 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R005 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R005 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R005 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick R005 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (pick R005 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick R005 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R005f_
set_option maxRecDepth 1000000 in
theorem R005_f : ChunkOK W15b198.tableR kR15N24 (low (pick R005 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R005f_.lay rfl R005f_.all R005f_.turns R005f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R006f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R006f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R006)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R006)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R006)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R006)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R006)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R006)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R006)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R006)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R006)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R006)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R006)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R006)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R006)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R006)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R006)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R006f_
set_option maxRecDepth 1000000 in
theorem R006_f : ChunkOK W15b198.tableR kR15N24 (low (R006)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R006f_.lay rfl R006f_.all R006f_.turns R006f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R008f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R008f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R008)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R008)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R008)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R008)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R008)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R008)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R008)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R008)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R008)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R008)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R008)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R008)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R008)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R008)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R008)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R008f_
set_option maxRecDepth 1000000 in
theorem R008_f : ChunkOK W15b198.tableR kR15N24 (low (R008)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R008f_.lay rfl R008f_.all R008f_.turns R008f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R009f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R009f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R009)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R009)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R009)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R009)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R009)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R009)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R009)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R009)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R009)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R009)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R009)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R009)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R009f_
set_option maxRecDepth 1000000 in
theorem R009_f : ChunkOK W15b198.tableR kR15N24 (low (R009)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R009f_.lay rfl R009f_.all R009f_.turns R009f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R016f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R016f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R016)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R016)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R016)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R016)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R016)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R016)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R016)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R016)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R016)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R016)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R016)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R016)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R016)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R016)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R016)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R016)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R016)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R016)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R016f_
set_option maxRecDepth 1000000 in
theorem R016_f : ChunkOK W15b198.tableR kR15N24 (low (R016)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R016f_.lay rfl R016f_.all R016f_.turns R016f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R017f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R017f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R017)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R017)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R017)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R017)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R017)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R017)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R017)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R017)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R017)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R017)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R017)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R017)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R017)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R017)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R017)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R017)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R017f_
set_option maxRecDepth 1000000 in
theorem R017_f : ChunkOK W15b198.tableR kR15N24 (low (R017)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R017f_.lay rfl R017f_.all R017f_.turns R017f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R019f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R019f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R019)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R019)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R019)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R019)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R019)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R019)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R019)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R019)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R019)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R019)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R019)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R019)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R019)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R019)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R019)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R019)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R019)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R019f_
set_option maxRecDepth 1000000 in
theorem R019_f : ChunkOK W15b198.tableR kR15N24 (low (R019)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R019f_.lay rfl R019f_.all R019f_.turns R019f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R020e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R020e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((pick R020 [6]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick R020 [6]), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick R020 [6]), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, fun _ h => absurd h List.not_mem_nil⟩
end R020e_
set_option maxRecDepth 1000000 in
theorem R020_e : ∀ lev ∈ (pick R020 [6]), HoldL s24 24 W15b198.tableR (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_R (W5.panF test_ok Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R020e_.lay (R020e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact R020e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R023f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R023f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R023)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R023)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R023)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R023)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R023)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R023)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R023)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R023)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R023)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R023)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R023)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R023)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R023)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R023)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R023)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R023)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R023)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R023)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R023f_
set_option maxRecDepth 1000000 in
theorem R023_f : ChunkOK W15b198.tableR kR15N24 (low (R023)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R023f_.lay rfl R023f_.all R023f_.turns R023f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R025f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R025f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R025)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R025)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R025)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R025)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R025)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R025)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R025)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R025)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R025)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R025)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R025)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R025)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R025)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R025)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R025)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R025)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R025f_
set_option maxRecDepth 1000000 in
theorem R025_f : ChunkOK W15b198.tableR kR15N24 (low (R025)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R025f_.lay rfl R025f_.all R025f_.turns R025f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R027f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R027f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R027)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R027)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R027)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R027)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R027)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R027)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R027)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R027)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R027)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R027)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R027)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R027)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R027)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R027)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R027)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R027f_
set_option maxRecDepth 1000000 in
theorem R027_f : ChunkOK W15b198.tableR kR15N24 (low (R027)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R027f_.lay rfl R027f_.all R027f_.turns R027f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R031f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R031f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R031)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R031)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R031)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R031)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R031)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R031)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R031)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R031)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R031)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R031)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R031)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R031)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R031)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R031)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R031)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R031)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R031)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R031)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R031f_
set_option maxRecDepth 1000000 in
theorem R031_f : ChunkOK W15b198.tableR kR15N24 (low (R031)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R031f_.lay rfl R031f_.all R031f_.turns R031f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R033e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R033e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((pick R033 [11]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick R033 [11]), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick R033 [11]), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, fun _ h => absurd h List.not_mem_nil⟩
end R033e_
set_option maxRecDepth 1000000 in
theorem R033_e : ∀ lev ∈ (pick R033 [11]), HoldL s24 24 W15b198.tableR (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_R (W5.panF test_ok Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R033e_.lay (R033e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact R033e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R033f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R033f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13])).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13])), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13])), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R033f_
set_option maxRecDepth 1000000 in
theorem R033_f : ChunkOK W15b198.tableR kR15N24 (low (pick R033 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R033f_.lay rfl R033f_.all R033f_.turns R033f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R036f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R036f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R036)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R036)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R036)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R036)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R036)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R036)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R036)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩
end R036f_
set_option maxRecDepth 1000000 in
theorem R036_f : ChunkOK W15b198.tableR kR15N24 (low (R036)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R036f_.lay rfl R036f_.all R036f_.turns R036f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R049f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R049f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R049)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R049)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R049)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R049)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R049)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R049)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R049)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R049)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R049)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R049)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R049)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R049)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R049)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R049)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R049)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R049)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R049)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R049f_
set_option maxRecDepth 1000000 in
theorem R049_f : ChunkOK W15b198.tableR kR15N24 (low (R049)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R049f_.lay rfl R049f_.all R049f_.turns R049f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R050f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R050f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R050 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R050 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R050 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R050 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R050 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R050 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R050 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R050 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R050 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R050 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R050 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R050 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick R050 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13])), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (pick R050 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick R050 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13])), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R050f_
set_option maxRecDepth 1000000 in
theorem R050_f : ChunkOK W15b198.tableR kR15N24 (low (pick R050 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R050f_.lay rfl R050f_.all R050f_.turns R050f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R053f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R053f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R053)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R053)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R053)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R053)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R053)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R053)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R053)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R053)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R053)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R053)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R053)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R053)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R053)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R053)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R053)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R053f_
set_option maxRecDepth 1000000 in
theorem R053_f : ChunkOK W15b198.tableR kR15N24 (low (R053)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R053f_.lay rfl R053f_.all R053f_.turns R053f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R059f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R059f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R059f_
set_option maxRecDepth 1000000 in
theorem R059_f : ChunkOK W15b198.tableR kR15N24 (low (pick R059 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R059f_.lay rfl R059f_.all R059f_.turns R059f_.errs).toOK
end E99Hoop.Slim.W6.L
end
