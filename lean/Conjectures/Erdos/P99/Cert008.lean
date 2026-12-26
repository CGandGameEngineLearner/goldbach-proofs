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

section -- E99Hoop.Slim.W6.Fast.R001f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R001f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R001)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R001)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R001)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R001)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R001)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R001)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R001)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R001)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R001)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R001)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R001)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R001)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R001)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R001)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R001)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R001f_
set_option maxRecDepth 1000000 in
theorem R001_f : ChunkOK W15b198.tableR kR15N24 (low (R001)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R001f_.lay rfl R001f_.all R001f_.turns R001f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R002e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R002e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((pick R002 [4]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick R002 [4]), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick R002 [4]), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, fun _ h => absurd h List.not_mem_nil⟩
end R002e_
set_option maxRecDepth 1000000 in
theorem R002_e : ∀ lev ∈ (pick R002 [4]), HoldL s24 24 W15b198.tableR (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_R (W5.panF test_ok Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R002e_.lay (R002e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact R002e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R002f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R002f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R002 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R002 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R002 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R002 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R002 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R002 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R002 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R002 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R002 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R002 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R002 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick R002 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11])), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (pick R002 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick R002 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11])), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R002f_
set_option maxRecDepth 1000000 in
theorem R002_f : ChunkOK W15b198.tableR kR15N24 (low (pick R002 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R002f_.lay rfl R002f_.all R002f_.turns R002f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R004f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R004f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R004)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R004)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R004)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R004)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R004)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R004)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R004)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R004)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R004)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R004)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R004)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R004)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R004)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R004)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R004)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R004f_
set_option maxRecDepth 1000000 in
theorem R004_f : ChunkOK W15b198.tableR kR15N24 (low (R004)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R004f_.lay rfl R004f_.all R004f_.turns R004f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R007f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R007f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R007)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R007)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R007)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R007)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R007)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R007)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R007)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R007)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R007)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R007)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R007)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R007)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R007)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R007)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R007)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R007f_
set_option maxRecDepth 1000000 in
theorem R007_f : ChunkOK W15b198.tableR kR15N24 (low (R007)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R007f_.lay rfl R007f_.all R007f_.turns R007f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R014f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R014f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R014)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R014)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R014)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R014)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R014)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R014)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R014)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R014)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R014)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R014)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R014)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R014)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R014)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R014)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R014)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R014)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R014f_
set_option maxRecDepth 1000000 in
theorem R014_f : ChunkOK W15b198.tableR kR15N24 (low (R014)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R014f_.lay rfl R014f_.all R014f_.turns R014f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R015f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R015f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R015)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R015)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R015)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R015)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R015)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R015)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R015)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R015)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R015)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R015)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R015)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R015)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R015)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R015)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R015)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R015f_
set_option maxRecDepth 1000000 in
theorem R015_f : ChunkOK W15b198.tableR kR15N24 (low (R015)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R015f_.lay rfl R015f_.all R015f_.turns R015f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R018f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R018f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R018)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R018)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R018)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R018)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R018)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R018)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R018)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R018)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R018)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R018)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R018)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R018)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R018)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R018)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R018)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R018)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R018)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R018f_
set_option maxRecDepth 1000000 in
theorem R018_f : ChunkOK W15b198.tableR kR15N24 (low (R018)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R018f_.lay rfl R018f_.all R018f_.turns R018f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R020f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R020f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R020f_
set_option maxRecDepth 1000000 in
theorem R020_f : ChunkOK W15b198.tableR kR15N24 (low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R020f_.lay rfl R020f_.all R020f_.turns R020f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R021f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R021f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R021)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R021)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R021)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R021)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R021)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R021)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R021)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R021)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R021)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R021)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R021)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R021)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R021)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R021)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R021)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R021)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R021)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R021)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R021f_
set_option maxRecDepth 1000000 in
theorem R021_f : ChunkOK W15b198.tableR kR15N24 (low (R021)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R021f_.lay rfl R021f_.all R021f_.turns R021f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R022f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R022f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R022)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R022)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R022)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R022)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R022)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R022)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R022)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R022)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R022)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R022)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R022)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R022)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R022)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R022)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R022)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R022)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R022)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R022f_
set_option maxRecDepth 1000000 in
theorem R022_f : ChunkOK W15b198.tableR kR15N24 (low (R022)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R022f_.lay rfl R022f_.all R022f_.turns R022f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R024f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R024f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R024)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R024)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R024)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R024)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R024)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R024)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R024)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R024)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R024)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R024)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R024)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R024)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R024)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R024)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R024)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R024)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R024f_
set_option maxRecDepth 1000000 in
theorem R024_f : ChunkOK W15b198.tableR kR15N24 (low (R024)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R024f_.lay rfl R024f_.all R024f_.turns R024f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R026f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R026f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R026)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R026)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R026)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R026)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R026)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R026)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R026)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R026)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R026)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R026)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R026)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R026)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R026)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R026)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R026)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R026)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R026f_
set_option maxRecDepth 1000000 in
theorem R026_f : ChunkOK W15b198.tableR kR15N24 (low (R026)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R026f_.lay rfl R026f_.all R026f_.turns R026f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R028f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R028f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R028)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R028)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R028)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R028)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R028)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R028)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R028)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R028)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R028)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R028)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R028)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R028)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R028)).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R028)).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def k14_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R028)).getD 14 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k14 := k14_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R028)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R028)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R028)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, List.forall_mem_cons.2 ⟨k14, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R028f_
set_option maxRecDepth 1000000 in
theorem R028_f : ChunkOK W15b198.tableR kR15N24 (low (R028)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R028f_.lay rfl R028f_.all R028f_.turns R028f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R048f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R048f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R048)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R048)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R048)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R048)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R048)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R048)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R048)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R048)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R048)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R048)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R048)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R048)).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R048)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R048)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R048)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R048f_
set_option maxRecDepth 1000000 in
theorem R048_f : ChunkOK W15b198.tableR kR15N24 (low (R048)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R048f_.lay rfl R048f_.all R048f_.turns R048f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R050e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R050e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((pick R050 [6, 7]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((pick R050 [6, 7]).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick R050 [6, 7]), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick R050 [6, 7]), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, fun _ h => absurd h List.not_mem_nil⟩⟩
end R050e_
set_option maxRecDepth 1000000 in
theorem R050_e : ∀ lev ∈ (pick R050 [6, 7]), HoldL s24 24 W15b198.tableR (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_R (W5.panF test_ok Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R050e_.lay (R050e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact R050e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R052e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R052e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((pick R052 [5]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick R052 [5]), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick R052 [5]), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, fun _ h => absurd h List.not_mem_nil⟩
end R052e_
set_option maxRecDepth 1000000 in
theorem R052_e : ∀ lev ∈ (pick R052 [5]), HoldL s24 24 W15b198.tableR (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_R (W5.panF test_ok Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R052e_.lay (R052e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact R052e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R052f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R052f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13])).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13])), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13])), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R052f_
set_option maxRecDepth 1000000 in
theorem R052_f : ChunkOK W15b198.tableR kR15N24 (low (pick R052 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R052f_.lay rfl R052f_.all R052f_.turns R052f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R056f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R056f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R056)).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R056)).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R056)).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R056)).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R056)).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R056)).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R056)).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R056)).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R056)).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R056)).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R056)).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (R056)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (R056)).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (R056)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R056f_
set_option maxRecDepth 1000000 in
theorem R056_f : ChunkOK W15b198.tableR kR15N24 (low (R056)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R056f_.lay rfl R056f_.all R056f_.turns R056f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R058f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R058f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def k11_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])).getD 11 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k11 := k11_p.1
set_option maxRecDepth 1000000 in
def k12_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])).getD 12 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k12 := k12_p.1
set_option maxRecDepth 1000000 in
def k13_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])).getD 13 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k13 := k13_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R058f_
set_option maxRecDepth 1000000 in
theorem R058_f : ChunkOK W15b198.tableR kR15N24 (low (pick R058 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R058f_.lay rfl R058f_.all R058f_.turns R058f_.errs).toOK
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R061e
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R061e_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((pick R061 [1, 9, 10]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((pick R061 [1, 9, 10]).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((pick R061 [1, 9, 10]).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick R061 [1, 9, 10]), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick R061 [1, 9, 10]), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩
end R061e_
set_option maxRecDepth 1000000 in
theorem R061_e : ∀ lev ∈ (pick R061 [1, 9, 10]), HoldL s24 24 W15b198.tableR (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_R (W5.panF test_ok Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R061e_.lay (R061e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact R061e_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.R061f
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace R061f_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R061 [0, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14])).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R061 [0, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14])).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R061 [0, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14])).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R061 [0, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14])).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R061 [0, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14])).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R061 [0, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14])).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R061 [0, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14])).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R061 [0, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14])).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R061 [0, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14])).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R061 [0, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14])).getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R061 [0, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14])).getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (low (pick R061 [0, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14])), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 (low (pick R061 [0, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14])).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (low (pick R061 [0, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14])), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R061f_
set_option maxRecDepth 1000000 in
theorem R061_f : ChunkOK W15b198.tableR kR15N24 (low (pick R061 [0, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R061f_.lay rfl R061f_.all R061f_.turns R061f_.errs).toOK
end E99Hoop.Slim.W6.L
end
