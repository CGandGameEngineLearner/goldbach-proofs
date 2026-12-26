import Mathlib
import Conjectures.Erdos.P99.Part064
import Conjectures.Erdos.P99.Part065
import Conjectures.Erdos.P99.Part067
import Conjectures.Erdos.P99.Part070
import Conjectures.Erdos.P99.Part072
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

section -- E99Hoop.Slim.S04.Dat.R065
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04.Dat
namespace R065_
set_option maxRecDepth 1000000 in
def k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R065.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R065.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R065.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R065.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R065.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R065.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R065.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R065.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R065.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ R065, ∀ e ∈ lev, e.p.n = Slim.S02.KR_g9_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kR15N24 R065.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ R065, Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩
end R065_
set_option maxRecDepth 1000000 in
theorem R065_ok : ChunkOK W15b198.tableR kR15N24 R065 := (ChunkG.of Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl R065_.all R065_.turns R065_.errs).toOK
end E99Hoop.Slim.S04.Dat
end

section -- E99Hoop.Slim.W6.Tip.R068w
open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.Tip
set_option maxRecDepth 1000000 in
def R068_k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R068.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R068_k0 := R068_k0_p.1
set_option maxRecDepth 1000000 in
def R068_k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R068.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R068_k1 := R068_k1_p.1
set_option maxRecDepth 1000000 in
def R068_k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R068.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R068_k2 := R068_k2_p.1
set_option maxRecDepth 1000000 in
def R068_k3_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R068.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R068_k3 := R068_k3_p.1
set_option maxRecDepth 1000000 in
def R068_k4_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R068.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R068_k4 := R068_k4_p.1
set_option maxRecDepth 1000000 in
def R068_h0_p : PLift (HoldL s24 24 W15b198.tableR ((R068.getD 0 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R068_k0⟩
abbrev R068_h0 := R068_h0_p.1
set_option maxRecDepth 1000000 in
def R068_h1_p : PLift (HoldL s24 24 W15b198.tableR ((R068.getD 1 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R068_k1⟩
abbrev R068_h1 := R068_h1_p.1
set_option maxRecDepth 1000000 in
def R068_h2_p : PLift (HoldL s24 24 W15b198.tableR ((R068.getD 2 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R068_k2⟩
abbrev R068_h2 := R068_h2_p.1
set_option maxRecDepth 1000000 in
def R068_h3_p : PLift (HoldL s24 24 W15b198.tableR ((R068.getD 3 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R068_k3⟩
abbrev R068_h3 := R068_h3_p.1
set_option maxRecDepth 1000000 in
def R068_h4_p : PLift (HoldL s24 24 W15b198.tableR ((R068.getD 4 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R068_k4⟩
abbrev R068_h4 := R068_h4_p.1
end E99Hoop.Slim.W6.Tip
end

section -- E99Hoop.Slim.W6.Tip.R069w
open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.Tip
set_option maxRecDepth 1000000 in
def R069_k5_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R069.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R069_k5 := R069_k5_p.1
set_option maxRecDepth 1000000 in
def R069_k6_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R069.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R069_k6 := R069_k6_p.1
set_option maxRecDepth 1000000 in
def R069_k7_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R069.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R069_k7 := R069_k7_p.1
set_option maxRecDepth 1000000 in
def R069_h5_p : PLift (HoldL s24 24 W15b198.tableR ((R069.getD 5 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R069_k5⟩
abbrev R069_h5 := R069_h5_p.1
set_option maxRecDepth 1000000 in
def R069_h6_p : PLift (HoldL s24 24 W15b198.tableR ((R069.getD 6 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R069_k6⟩
abbrev R069_h6 := R069_h6_p.1
set_option maxRecDepth 1000000 in
def R069_h7_p : PLift (HoldL s24 24 W15b198.tableR ((R069.getD 7 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R069_k7⟩
abbrev R069_h7 := R069_h7_p.1
end E99Hoop.Slim.W6.Tip
end

section -- E99Hoop.Slim.W6.Tip.R071w
open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.Tip
set_option maxRecDepth 1000000 in
def R071_k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R071.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R071_k0 := R071_k0_p.1
set_option maxRecDepth 1000000 in
def R071_k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R071.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R071_k1 := R071_k1_p.1
set_option maxRecDepth 1000000 in
def R071_k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R071.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R071_k2 := R071_k2_p.1
set_option maxRecDepth 1000000 in
def R071_k7_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ (((R071.getD 7 []).take 1).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R071_k7 := R071_k7_p.1
set_option maxRecDepth 1000000 in
def R071_k7b_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ (((R071.getD 7 []).drop 1).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R071_k7b := R071_k7b_p.1
set_option maxRecDepth 1000000 in
def R071_k8_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R071.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R071_k8 := R071_k8_p.1
set_option maxRecDepth 1000000 in
def R071_h0_p : PLift (HoldL s24 24 W15b198.tableR ((R071.getD 0 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R071_k0⟩
abbrev R071_h0 := R071_h0_p.1
set_option maxRecDepth 1000000 in
def R071_h1_p : PLift (HoldL s24 24 W15b198.tableR ((R071.getD 1 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R071_k1⟩
abbrev R071_h1 := R071_h1_p.1
set_option maxRecDepth 1000000 in
def R071_h2_p : PLift (HoldL s24 24 W15b198.tableR ((R071.getD 2 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R071_k2⟩
abbrev R071_h2 := R071_h2_p.1
set_option maxRecDepth 1000000 in
def R071_h7_p : PLift (HoldL s24 24 W15b198.tableR ((R071.getD 7 []).map PanE.p)) := ⟨HoldL.split 1 (holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R071_k7) (holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R071_k7b)⟩
abbrev R071_h7 := R071_h7_p.1
set_option maxRecDepth 1000000 in
def R071_h8_p : PLift (HoldL s24 24 W15b198.tableR ((R071.getD 8 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R071_k8⟩
abbrev R071_h8 := R071_h8_p.1
end E99Hoop.Slim.W6.Tip
end

section -- E99Hoop.Slim.W6.Tip.R072w
open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.Tip
set_option maxRecDepth 1000000 in
def R072_k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R072.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R072_k0 := R072_k0_p.1
set_option maxRecDepth 1000000 in
def R072_k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R072.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R072_k1 := R072_k1_p.1
set_option maxRecDepth 1000000 in
def R072_k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R072.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R072_k2 := R072_k2_p.1
set_option maxRecDepth 1000000 in
def R072_k3_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R072.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R072_k3 := R072_k3_p.1
set_option maxRecDepth 1000000 in
def R072_k4_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R072.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R072_k4 := R072_k4_p.1
set_option maxRecDepth 1000000 in
def R072_k5_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R072.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R072_k5 := R072_k5_p.1
set_option maxRecDepth 1000000 in
def R072_k6_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R072.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R072_k6 := R072_k6_p.1
set_option maxRecDepth 1000000 in
def R072_h0_p : PLift (HoldL s24 24 W15b198.tableR ((R072.getD 0 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R072_k0⟩
abbrev R072_h0 := R072_h0_p.1
set_option maxRecDepth 1000000 in
def R072_h1_p : PLift (HoldL s24 24 W15b198.tableR ((R072.getD 1 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R072_k1⟩
abbrev R072_h1 := R072_h1_p.1
set_option maxRecDepth 1000000 in
def R072_h2_p : PLift (HoldL s24 24 W15b198.tableR ((R072.getD 2 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R072_k2⟩
abbrev R072_h2 := R072_h2_p.1
set_option maxRecDepth 1000000 in
def R072_h3_p : PLift (HoldL s24 24 W15b198.tableR ((R072.getD 3 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R072_k3⟩
abbrev R072_h3 := R072_h3_p.1
set_option maxRecDepth 1000000 in
def R072_h4_p : PLift (HoldL s24 24 W15b198.tableR ((R072.getD 4 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R072_k4⟩
abbrev R072_h4 := R072_h4_p.1
set_option maxRecDepth 1000000 in
def R072_h5_p : PLift (HoldL s24 24 W15b198.tableR ((R072.getD 5 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R072_k5⟩
abbrev R072_h5 := R072_h5_p.1
set_option maxRecDepth 1000000 in
def R072_h6_p : PLift (HoldL s24 24 W15b198.tableR ((R072.getD 6 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R072_k6⟩
abbrev R072_h6 := R072_h6_p.1
end E99Hoop.Slim.W6.Tip
end

section -- E99Hoop.Slim.W6.Tip.R073w
open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.Tip
set_option maxRecDepth 1000000 in
def R073_k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R073.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R073_k0 := R073_k0_p.1
set_option maxRecDepth 1000000 in
def R073_k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R073.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R073_k1 := R073_k1_p.1
set_option maxRecDepth 1000000 in
def R073_k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R073.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R073_k2 := R073_k2_p.1
set_option maxRecDepth 1000000 in
def R073_k3_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R073.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R073_k3 := R073_k3_p.1
set_option maxRecDepth 1000000 in
def R073_k4_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R073.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R073_k4 := R073_k4_p.1
set_option maxRecDepth 1000000 in
def R073_k5_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R073.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R073_k5 := R073_k5_p.1
set_option maxRecDepth 1000000 in
def R073_k6_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R073.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R073_k6 := R073_k6_p.1
set_option maxRecDepth 1000000 in
def R073_h0_p : PLift (HoldL s24 24 W15b198.tableR ((R073.getD 0 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R073_k0⟩
abbrev R073_h0 := R073_h0_p.1
set_option maxRecDepth 1000000 in
def R073_h1_p : PLift (HoldL s24 24 W15b198.tableR ((R073.getD 1 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R073_k1⟩
abbrev R073_h1 := R073_h1_p.1
set_option maxRecDepth 1000000 in
def R073_h2_p : PLift (HoldL s24 24 W15b198.tableR ((R073.getD 2 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R073_k2⟩
abbrev R073_h2 := R073_h2_p.1
set_option maxRecDepth 1000000 in
def R073_h3_p : PLift (HoldL s24 24 W15b198.tableR ((R073.getD 3 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R073_k3⟩
abbrev R073_h3 := R073_h3_p.1
set_option maxRecDepth 1000000 in
def R073_h4_p : PLift (HoldL s24 24 W15b198.tableR ((R073.getD 4 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R073_k4⟩
abbrev R073_h4 := R073_h4_p.1
set_option maxRecDepth 1000000 in
def R073_h5_p : PLift (HoldL s24 24 W15b198.tableR ((R073.getD 5 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R073_k5⟩
abbrev R073_h5 := R073_h5_p.1
set_option maxRecDepth 1000000 in
def R073_h6_p : PLift (HoldL s24 24 W15b198.tableR ((R073.getD 6 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R073_k6⟩
abbrev R073_h6 := R073_h6_p.1
end E99Hoop.Slim.W6.Tip
end

section -- E99Hoop.Slim.W6.Tip.R076w
open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.Tip
set_option maxRecDepth 1000000 in
def R076_k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R076.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R076_k0 := R076_k0_p.1
set_option maxRecDepth 1000000 in
def R076_k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R076.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R076_k1 := R076_k1_p.1
set_option maxRecDepth 1000000 in
def R076_h0_p : PLift (HoldL s24 24 W15b198.tableR ((R076.getD 0 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R076_k0⟩
abbrev R076_h0 := R076_h0_p.1
set_option maxRecDepth 1000000 in
def R076_h1_p : PLift (HoldL s24 24 W15b198.tableR ((R076.getD 1 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R076_k1⟩
abbrev R076_h1 := R076_h1_p.1
end E99Hoop.Slim.W6.Tip
end

section -- E99Hoop.Slim.W6.Tip.R078w
open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.Tip
set_option maxRecDepth 1000000 in
def R078_k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R078.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R078_k0 := R078_k0_p.1
set_option maxRecDepth 1000000 in
def R078_h0_p : PLift (HoldL s24 24 W15b198.tableR ((R078.getD 0 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R078_k0⟩
abbrev R078_h0 := R078_h0_p.1
end E99Hoop.Slim.W6.Tip
end

section -- E99Hoop.Slim.W6.Tip.R079w
open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.Tip
set_option maxRecDepth 1000000 in
def R079_k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R079.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R079_k0 := R079_k0_p.1
set_option maxRecDepth 1000000 in
def R079_h0_p : PLift (HoldL s24 24 W15b198.tableR ((R079.getD 0 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R079_k0⟩
abbrev R079_h0 := R079_h0_p.1
end E99Hoop.Slim.W6.Tip
end

section -- E99Hoop.Slim.W6.Tip.R080w
open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.Tip
set_option maxRecDepth 1000000 in
def R080_k7_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R080.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R080_k7 := R080_k7_p.1
set_option maxRecDepth 1000000 in
def R080_h7_p : PLift (HoldL s24 24 W15b198.tableR ((R080.getD 7 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R080_k7⟩
abbrev R080_h7 := R080_h7_p.1
end E99Hoop.Slim.W6.Tip
end

section -- E99Hoop.Slim.S04.Dat.R066
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04.Dat
namespace R066_
set_option maxRecDepth 1000000 in
def k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R066.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R066.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R066.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R066.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R066.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R066.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R066.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R066.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def h0_p : PLift (HoldL s24 24 W15b198.tableR ((R066.getD 0 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k0⟩
abbrev h0 := h0_p.1
set_option maxRecDepth 1000000 in
def h1_p : PLift (HoldL s24 24 W15b198.tableR ((R066.getD 1 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k1⟩
abbrev h1 := h1_p.1
set_option maxRecDepth 1000000 in
def h2_p : PLift (HoldL s24 24 W15b198.tableR ((R066.getD 2 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k2⟩
abbrev h2 := h2_p.1
set_option maxRecDepth 1000000 in
def h3_p : PLift (HoldL s24 24 W15b198.tableR ((R066.getD 3 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k3⟩
abbrev h3 := h3_p.1
set_option maxRecDepth 1000000 in
def h4_p : PLift (HoldL s24 24 W15b198.tableR ((R066.getD 4 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k4⟩
abbrev h4 := h4_p.1
set_option maxRecDepth 1000000 in
def h5_p : PLift (HoldL s24 24 W15b198.tableR ((R066.getD 5 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k5⟩
abbrev h5 := h5_p.1
set_option maxRecDepth 1000000 in
def h6_p : PLift (HoldL s24 24 W15b198.tableR ((R066.getD 6 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k6⟩
abbrev h6 := h6_p.1
set_option maxRecDepth 1000000 in
def h7_p : PLift (HoldL s24 24 W15b198.tableR ((R066.getD 7 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k7⟩
abbrev h7 := h7_p.1
end R066_
open R066_ in
set_option maxRecDepth 1000000 in
theorem R066_holds : ∀ lev ∈ R066, HoldL s24 24 W15b198.tableR (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, List.forall_mem_cons.2 ⟨h6, List.forall_mem_cons.2 ⟨h7, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩
end E99Hoop.Slim.S04.Dat
end

section -- E99Hoop.Slim.S04.Dat.R067
open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04.Dat
namespace R067_
set_option maxRecDepth 1000000 in
def k0_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R067.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R067.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R067.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R067.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R067.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R067.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R067.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R067.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def h0_p : PLift (HoldL s24 24 W15b198.tableR ((R067.getD 0 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k0⟩
abbrev h0 := h0_p.1
set_option maxRecDepth 1000000 in
def h1_p : PLift (HoldL s24 24 W15b198.tableR ((R067.getD 1 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k1⟩
abbrev h1 := h1_p.1
set_option maxRecDepth 1000000 in
def h2_p : PLift (HoldL s24 24 W15b198.tableR ((R067.getD 2 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k2⟩
abbrev h2 := h2_p.1
set_option maxRecDepth 1000000 in
def h3_p : PLift (HoldL s24 24 W15b198.tableR ((R067.getD 3 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k3⟩
abbrev h3 := h3_p.1
set_option maxRecDepth 1000000 in
def h4_p : PLift (HoldL s24 24 W15b198.tableR ((R067.getD 4 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k4⟩
abbrev h4 := h4_p.1
set_option maxRecDepth 1000000 in
def h5_p : PLift (HoldL s24 24 W15b198.tableR ((R067.getD 5 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k5⟩
abbrev h5 := h5_p.1
set_option maxRecDepth 1000000 in
def h6_p : PLift (HoldL s24 24 W15b198.tableR ((R067.getD 6 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k6⟩
abbrev h6 := h6_p.1
set_option maxRecDepth 1000000 in
def h7_p : PLift (HoldL s24 24 W15b198.tableR ((R067.getD 7 []).map PanE.p)) := ⟨holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k7⟩
abbrev h7 := h7_p.1
end R067_
open R067_ in
set_option maxRecDepth 1000000 in
theorem R067_holds : ∀ lev ∈ R067, HoldL s24 24 W15b198.tableR (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, List.forall_mem_cons.2 ⟨h6, List.forall_mem_cons.2 ⟨h7, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩
end E99Hoop.Slim.S04.Dat
end

section -- E99Hoop.Slim.W6.Tip.R082w
open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.Tip
set_option maxRecDepth 1000000 in
def R082_k5_p : PLift (Slim.S02.Lev.headOK Slim.S02.KR_g9_768.l.P.con.st 19 3 ((R082.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R082_k5 := R082_k5_p.1
set_option maxRecDepth 1000000 in
def R082_k5_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ 19 0 ((R082.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R082_k5_0 := R082_k5_0_p.1
set_option maxRecDepth 1000000 in
def R082_k5_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ 19 1 ((R082.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R082_k5_1 := R082_k5_1_p.1
set_option maxRecDepth 1000000 in
def R082_k5_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ 19 2 ((R082.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev R082_k5_2 := R082_k5_2_p.1
set_option maxRecDepth 1000000 in
def R082_h5_p : PLift (HoldL s24 24 W15b198.tableR ((R082.getD 5 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R082_k5 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil R082_k5_0) R082_k5_1) R082_k5_2)⟩
abbrev R082_h5 := R082_h5_p.1
end E99Hoop.Slim.W6.Tip
end
