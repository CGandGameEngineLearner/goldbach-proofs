import Mathlib
import Conjectures.Erdos.P99.Cert001
import Conjectures.Erdos.P99.Cert002
import Conjectures.Erdos.P99.Cert003
import Conjectures.Erdos.P99.Cert004
import Conjectures.Erdos.P99.Cert005
import Conjectures.Erdos.P99.Cert006
import Conjectures.Erdos.P99.Cert007
import Conjectures.Erdos.P99.Cert008
import Conjectures.Erdos.P99.Cert009
import Conjectures.Erdos.P99.Cert010
import Conjectures.Erdos.P99.Cert011
import Conjectures.Erdos.P99.Cert012
import Conjectures.Erdos.P99.Cert013
import Conjectures.Erdos.P99.Cert014
import Conjectures.Erdos.P99.Cert015
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part065
import Conjectures.Erdos.P99.Part067
import Conjectures.Erdos.P99.Part070
import Conjectures.Erdos.P99.Part071
import Conjectures.Erdos.P99.Part074
import Conjectures.Erdos.P99.Part111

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

section -- E99Hoop.Slim.W6.JoinLA
open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
open E99Hoop.Slim.S04.Dat.A113_ in
set_option maxRecDepth 1000000 in
theorem A113_h2 : HoldL s32 32 W15b198.tableA ((A113.getD 2 []).map PanE.p) := HoldL.split 1 (holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2) (holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2b)
open E99Hoop.Slim.S04.Dat.A113_ in
set_option maxRecDepth 1000000 in
theorem A113_h3 : HoldL s32 32 W15b198.tableA ((A113.getD 3 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3
open E99Hoop.Slim.S04.Dat.A113_ in
set_option maxRecDepth 1000000 in
theorem A113_h4 : HoldL s32 32 W15b198.tableA ((A113.getD 4 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k4
open E99Hoop.Slim.S04.Dat.A113_ in
set_option maxRecDepth 1000000 in
theorem A113_h5 : HoldL s32 32 W15b198.tableA ((A113.getD 5 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k5
open E99Hoop.Slim.S04.Dat.A113_ in
set_option maxRecDepth 1000000 in
theorem A113_h6 : HoldL s32 32 W15b198.tableA ((A113.getD 6 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k6
open E99Hoop.Slim.S04.Dat.A113_ in
set_option maxRecDepth 1000000 in
theorem A113_h7 : HoldL s32 32 W15b198.tableA ((A113.getD 7 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k7
open E99Hoop.Slim.S04.Dat.A113_ in
set_option maxRecDepth 1000000 in
theorem A113_h8 : HoldL s32 32 W15b198.tableA ((A113.getD 8 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k8
set_option maxRecDepth 1000000 in
theorem A113_z : ∀ lev ∈ pick A113 [2, 3, 4, 5, 6, 7, 8], HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A113_h2, List.forall_mem_cons.2 ⟨A113_h3, List.forall_mem_cons.2 ⟨A113_h4, List.forall_mem_cons.2 ⟨A113_h5, List.forall_mem_cons.2 ⟨A113_h6, List.forall_mem_cons.2 ⟨A113_h7, List.forall_mem_cons.2 ⟨A113_h8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩
open E99Hoop.Slim.S04.Dat.A118_ in
set_option maxRecDepth 1000000 in
theorem A118_h4 : HoldL s32 32 W15b198.tableA ((A118.getD 4 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k4
set_option maxRecDepth 1000000 in
theorem A118_z : ∀ lev ∈ pick A118 [4], HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A118_h4, fun _ h => absurd h List.not_mem_nil⟩
open E99Hoop.Slim.S04.Dat.A121_ in
set_option maxRecDepth 1000000 in
theorem A121_h0 : HoldL s32 32 W15b198.tableA ((A121.getD 0 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0
open E99Hoop.Slim.S04.Dat.A121_ in
set_option maxRecDepth 1000000 in
theorem A121_h1 : HoldL s32 32 W15b198.tableA ((A121.getD 1 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1
open E99Hoop.Slim.S04.Dat.A121_ in
set_option maxRecDepth 1000000 in
theorem A121_h2 : HoldL s32 32 W15b198.tableA ((A121.getD 2 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2
set_option maxRecDepth 1000000 in
theorem A121_z : ∀ lev ∈ pick A121 [0, 1, 2], HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A121_h0, List.forall_mem_cons.2 ⟨A121_h1, List.forall_mem_cons.2 ⟨A121_h2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩
set_option maxRecDepth 1000000 in
theorem A131_k0 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 38 2 ((A131.getD 0 []).map PanE.p) = true := by decide +kernel
open E99Hoop.Slim.S04.Dat.A131_ in
set_option maxRecDepth 1000000 in
theorem A131_h0 : HoldL s32 32 W15b198.tableA ((A131.getD 0 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) A131_k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k0_0) k0_1)
open E99Hoop.Slim.S04.Dat.A131_ in
set_option maxRecDepth 1000000 in
theorem A131_h1 : HoldL s32 32 W15b198.tableA ((A131.getD 1 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1
set_option maxRecDepth 1000000 in
theorem A131_z : ∀ lev ∈ pick A131 [0, 1], HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A131_h0, List.forall_mem_cons.2 ⟨A131_h1, fun _ h => absurd h List.not_mem_nil⟩⟩
set_option maxRecDepth 1000000 in
theorem A132_k2 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 13 5 ((A132.getD 2 []).map PanE.p) = true := by decide +kernel
open E99Hoop.Slim.S04.Dat.A132_ in
set_option maxRecDepth 1000000 in
theorem A132_h2 : HoldL s32 32 W15b198.tableA ((A132.getD 2 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) A132_k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k2_0) k2_1) k2_2) k2_3) k2_4)
set_option maxRecDepth 1000000 in
theorem A132_z : ∀ lev ∈ pick A132 [2], HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A132_h2, fun _ h => absurd h List.not_mem_nil⟩
set_option maxRecDepth 1000000 in
theorem A134_k0 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 18 2 ((A134.getD 0 []).map PanE.p) = true := by decide +kernel
open E99Hoop.Slim.S04.Dat.A134_ in
set_option maxRecDepth 1000000 in
theorem A134_h0 : HoldL s32 32 W15b198.tableA ((A134.getD 0 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) A134_k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k0_0) k0_1)
set_option maxRecDepth 1000000 in
theorem A134_z : ∀ lev ∈ pick A134 [0], HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A134_h0, fun _ h => absurd h List.not_mem_nil⟩
open E99Hoop.Slim.S04.Dat.A135_ in
set_option maxRecDepth 1000000 in
theorem A135_h2 : HoldL s32 32 W15b198.tableA ((A135.getD 2 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2
set_option maxRecDepth 1000000 in
theorem A135_z : ∀ lev ∈ pick A135 [2], HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A135_h2, fun _ h => absurd h List.not_mem_nil⟩
open E99Hoop.Slim.S04.Dat.A136_ in
set_option maxRecDepth 1000000 in
theorem A136_h3 : HoldL s32 32 W15b198.tableA ((A136.getD 3 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3
set_option maxRecDepth 1000000 in
theorem A136_z : ∀ lev ∈ pick A136 [3], HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A136_h3, fun _ h => absurd h List.not_mem_nil⟩
open E99Hoop.Slim.S04.Dat.A144_ in
set_option maxRecDepth 1000000 in
theorem A144_h3 : HoldL s32 32 W15b198.tableA ((A144.getD 3 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3
set_option maxRecDepth 1000000 in
theorem A144_z : ∀ lev ∈ pick A144 [3], HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A144_h3, fun _ h => absurd h List.not_mem_nil⟩
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.CertLR
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat E99Hoop.Slim.W6.Tip
namespace E99Hoop.Slim.W6.L
set_option maxRecDepth 1000000 in
theorem R068_w : ∀ lev ∈ pick R068 [0, 1, 2, 3, 4], HoldL s24 24 W15b198.tableR (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨R068_h0, List.forall_mem_cons.2 ⟨R068_h1, List.forall_mem_cons.2 ⟨R068_h2, List.forall_mem_cons.2 ⟨R068_h3, List.forall_mem_cons.2 ⟨R068_h4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩
set_option maxRecDepth 1000000 in
theorem R069_w : ∀ lev ∈ pick R069 [5, 6, 7], HoldL s24 24 W15b198.tableR (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨R069_h5, List.forall_mem_cons.2 ⟨R069_h6, List.forall_mem_cons.2 ⟨R069_h7, fun _ h => absurd h List.not_mem_nil⟩⟩⟩
set_option maxRecDepth 1000000 in
theorem R071_w : ∀ lev ∈ pick R071 [0, 1, 2, 7, 8], HoldL s24 24 W15b198.tableR (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨R071_h0, List.forall_mem_cons.2 ⟨R071_h1, List.forall_mem_cons.2 ⟨R071_h2, List.forall_mem_cons.2 ⟨R071_h7, List.forall_mem_cons.2 ⟨R071_h8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩
set_option maxRecDepth 1000000 in
theorem R072_w : ∀ lev ∈ R072, HoldL s24 24 W15b198.tableR (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨R072_h0, List.forall_mem_cons.2 ⟨R072_h1, List.forall_mem_cons.2 ⟨R072_h2, List.forall_mem_cons.2 ⟨R072_h3, List.forall_mem_cons.2 ⟨R072_h4, List.forall_mem_cons.2 ⟨R072_h5, List.forall_mem_cons.2 ⟨R072_h6, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 1000000 in
theorem R073_w : ∀ lev ∈ R073, HoldL s24 24 W15b198.tableR (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨R073_h0, List.forall_mem_cons.2 ⟨R073_h1, List.forall_mem_cons.2 ⟨R073_h2, List.forall_mem_cons.2 ⟨R073_h3, List.forall_mem_cons.2 ⟨R073_h4, List.forall_mem_cons.2 ⟨R073_h5, List.forall_mem_cons.2 ⟨R073_h6, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 1000000 in
theorem R076_w : ∀ lev ∈ pick R076 [0, 1], HoldL s24 24 W15b198.tableR (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨R076_h0, List.forall_mem_cons.2 ⟨R076_h1, fun _ h => absurd h List.not_mem_nil⟩⟩
set_option maxRecDepth 1000000 in
theorem R078_w : ∀ lev ∈ pick R078 [0], HoldL s24 24 W15b198.tableR (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨R078_h0, fun _ h => absurd h List.not_mem_nil⟩
set_option maxRecDepth 1000000 in
theorem R079_w : ∀ lev ∈ pick R079 [0], HoldL s24 24 W15b198.tableR (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨R079_h0, fun _ h => absurd h List.not_mem_nil⟩
set_option maxRecDepth 1000000 in
theorem R080_w : ∀ lev ∈ pick R080 [7], HoldL s24 24 W15b198.tableR (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨R080_h7, fun _ h => absurd h List.not_mem_nil⟩
set_option maxRecDepth 1000000 in
theorem R081_w : ∀ lev ∈ pick R081 [2], HoldL s24 24 W15b198.tableR (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨R081_h2, fun _ h => absurd h List.not_mem_nil⟩
set_option maxRecDepth 1000000 in
theorem R082_w : ∀ lev ∈ pick R082 [5], HoldL s24 24 W15b198.tableR (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨R082_h5, fun _ h => absurd h List.not_mem_nil⟩
set_option maxRecDepth 1000000 in
theorem R085_w : ∀ lev ∈ R085, HoldL s24 24 W15b198.tableR (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨R085_h0, List.forall_mem_cons.2 ⟨R085_h1, List.forall_mem_cons.2 ⟨R085_h2, List.forall_mem_cons.2 ⟨R085_h3, List.forall_mem_cons.2 ⟨R085_h4, List.forall_mem_cons.2 ⟨R085_h5, List.forall_mem_cons.2 ⟨R085_h6, List.forall_mem_cons.2 ⟨R085_h7, List.forall_mem_cons.2 ⟨R085_h8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 1000000 in
theorem holds_pick {s : List ℤ} {N : ℕ} {T : List IntWave} {c : List (List PanE)} (h : ∀ lev ∈ c, HoldL s N T (lev.map PanE.p)) (ids : List ℕ) :
    ∀ lev ∈ pick c ids, HoldL s N T (lev.map PanE.p) := by
  intro lev hl
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
  rcases Nat.lt_or_ge i c.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]
    intro p hp
    exact absurd hp List.not_mem_nil
set_option maxRecDepth 1000000 in
theorem of24 {T : List IntWave} {c : List (List PanE)} (h : ∀ lev ∈ c, HoldL s24 24 T (lev.map PanE.p)) : LevU T false c := by
  simpa [LevU] using h
set_option maxRecDepth 1000000 in
theorem of32 {T : List IntWave} {c : List (List PanE)} (h : ∀ lev ∈ c, HoldL s32 32 T (lev.map PanE.p)) : LevU T true c := by
  simpa [LevU] using h
set_option maxRecDepth 1000000 in
theorem levR : ∀ c ∈ LR, LevU W15b198.tableR false c :=
  List.forall_mem_cons.2 ⟨of24 R000_f.holds, List.forall_mem_cons.2 ⟨of24 R001_f.holds, List.forall_mem_cons.2 ⟨of24 R002_f.holds, List.forall_mem_cons.2 ⟨of24 R002_e, List.forall_mem_cons.2 ⟨of24 R003_f.holds, List.forall_mem_cons.2 ⟨of24 R004_f.holds, List.forall_mem_cons.2 ⟨of24 R005_f.holds, List.forall_mem_cons.2 ⟨of24 R005_e, List.forall_mem_cons.2 ⟨of24 R006_f.holds, List.forall_mem_cons.2 ⟨of24 R007_f.holds, List.forall_mem_cons.2 ⟨of24 R008_f.holds, List.forall_mem_cons.2 ⟨of24 R009_f.holds, List.forall_mem_cons.2 ⟨of24 R010_f.holds, List.forall_mem_cons.2 ⟨of24 R011_f.holds, List.forall_mem_cons.2 ⟨of24 R011_e, List.forall_mem_cons.2 ⟨of24 R012_f.holds, List.forall_mem_cons.2 ⟨of24 R013_f.holds, List.forall_mem_cons.2 ⟨of24 R014_f.holds, List.forall_mem_cons.2 ⟨of24 R015_f.holds, List.forall_mem_cons.2 ⟨of24 R016_f.holds, List.forall_mem_cons.2 ⟨of24 R017_f.holds, List.forall_mem_cons.2 ⟨of24 R018_f.holds, List.forall_mem_cons.2 ⟨of24 R019_f.holds, List.forall_mem_cons.2 ⟨of24 R020_f.holds, List.forall_mem_cons.2 ⟨of24 R020_e, List.forall_mem_cons.2 ⟨of24 R021_f.holds, List.forall_mem_cons.2 ⟨of24 R022_f.holds, List.forall_mem_cons.2 ⟨of24 R023_f.holds, List.forall_mem_cons.2 ⟨of24 R024_f.holds, List.forall_mem_cons.2 ⟨of24 R025_f.holds, List.forall_mem_cons.2 ⟨of24 R026_f.holds, List.forall_mem_cons.2 ⟨of24 R027_f.holds, List.forall_mem_cons.2 ⟨of24 R028_f.holds, List.forall_mem_cons.2 ⟨of24 R029_f.holds, List.forall_mem_cons.2 ⟨of24 R029_e, List.forall_mem_cons.2 ⟨of24 R030_e, List.forall_mem_cons.2 ⟨of24 R031_f.holds, List.forall_mem_cons.2 ⟨of24 R032_f.holds, List.forall_mem_cons.2 ⟨of24 R032_e, List.forall_mem_cons.2 ⟨of24 R033_f.holds, List.forall_mem_cons.2 ⟨of24 R033_e, List.forall_mem_cons.2 ⟨of24 R034_f.holds, List.forall_mem_cons.2 ⟨of24 R035_f.holds, List.forall_mem_cons.2 ⟨of24 R036_f.holds, List.forall_mem_cons.2 ⟨of24 R037_f.holds, List.forall_mem_cons.2 ⟨of24 R038_f.holds, List.forall_mem_cons.2 ⟨of24 R038_e, List.forall_mem_cons.2 ⟨of24 R039_f.holds, List.forall_mem_cons.2 ⟨of24 R040_f.holds, List.forall_mem_cons.2 ⟨of24 R040_e, List.forall_mem_cons.2 ⟨of24 R041_f.holds, List.forall_mem_cons.2 ⟨of24 R041_e, List.forall_mem_cons.2 ⟨of24 R042_f.holds, List.forall_mem_cons.2 ⟨of24 R043_f.holds, List.forall_mem_cons.2 ⟨of24 R044_f.holds, List.forall_mem_cons.2 ⟨of24 R045_f.holds, List.forall_mem_cons.2 ⟨of24 R047_f.holds, List.forall_mem_cons.2 ⟨of24 R048_f.holds, List.forall_mem_cons.2 ⟨of24 R049_f.holds, List.forall_mem_cons.2 ⟨of24 R050_f.holds, List.forall_mem_cons.2 ⟨of24 R050_e, List.forall_mem_cons.2 ⟨of24 R051_f.holds, List.forall_mem_cons.2 ⟨of24 R052_f.holds, List.forall_mem_cons.2 ⟨of24 R052_e, List.forall_mem_cons.2 ⟨of24 R053_f.holds, List.forall_mem_cons.2 ⟨of24 R054_f.holds, List.forall_mem_cons.2 ⟨of24 R055_f.holds, List.forall_mem_cons.2 ⟨of24 R056_f.holds, List.forall_mem_cons.2 ⟨of24 R057_f.holds, List.forall_mem_cons.2 ⟨of24 R058_f.holds, List.forall_mem_cons.2 ⟨of24 R059_f.holds, List.forall_mem_cons.2 ⟨of24 R060_f.holds, List.forall_mem_cons.2 ⟨of24 R061_f.holds, List.forall_mem_cons.2 ⟨of24 R061_e, List.forall_mem_cons.2 ⟨of24 R062_f.holds, List.forall_mem_cons.2 ⟨of24 R065_ok.holds, List.forall_mem_cons.2 ⟨of24 R066_holds, List.forall_mem_cons.2 ⟨of24 R067_holds, List.forall_mem_cons.2 ⟨of24 R068_w, List.forall_mem_cons.2 ⟨of24 R069_w, List.forall_mem_cons.2 ⟨of24 R071_w, List.forall_mem_cons.2 ⟨of24 R072_w, List.forall_mem_cons.2 ⟨of24 R073_w, List.forall_mem_cons.2 ⟨of24 R076_w, List.forall_mem_cons.2 ⟨of24 R077_e, List.forall_mem_cons.2 ⟨of24 R078_w, List.forall_mem_cons.2 ⟨of24 R079_w, List.forall_mem_cons.2 ⟨of24 R080_w, List.forall_mem_cons.2 ⟨of24 R081_w, List.forall_mem_cons.2 ⟨of24 R082_w, List.forall_mem_cons.2 ⟨of24 R083_e, List.forall_mem_cons.2 ⟨of24 R084_f.holds, List.forall_mem_cons.2 ⟨of24 R085_w, List.forall_mem_cons.2 ⟨of24 R086_f, List.forall_mem_cons.2 ⟨of24 R087_f.holds, List.forall_mem_cons.2 ⟨of24 R087_e, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 1000000 in
theorem certR : SortedCert W15b198.phiR := sortedR levR
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.CertL
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat E99Hoop.Slim.W6.Tip
namespace E99Hoop.Slim.W6.L
set_option maxRecDepth 1000000 in
theorem A127_w : ∀ lev ∈ A127, HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A127_h0, List.forall_mem_cons.2 ⟨A127_h1, List.forall_mem_cons.2 ⟨A127_h2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩
set_option maxRecDepth 1000000 in
theorem A129_w : ∀ lev ∈ A129, HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A129_h0, List.forall_mem_cons.2 ⟨A129_h1, List.forall_mem_cons.2 ⟨A129_h2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩
set_option maxRecDepth 1000000 in
theorem A133_w : ∀ lev ∈ A133, HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A133_h0, List.forall_mem_cons.2 ⟨A133_h1, List.forall_mem_cons.2 ⟨A133_h2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩
set_option maxRecDepth 1000000 in
theorem A141_w : ∀ lev ∈ A141, HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A141_h0, List.forall_mem_cons.2 ⟨A141_h1, List.forall_mem_cons.2 ⟨A141_h2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩
set_option maxRecDepth 1000000 in
theorem A145_w : ∀ lev ∈ A145, HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A145_h0, List.forall_mem_cons.2 ⟨A145_h1, fun _ h => absurd h List.not_mem_nil⟩⟩
set_option maxRecDepth 1000000 in
theorem levA : ∀ x ∈ LA, LevU W15b198.tableA x.2 x.1 :=
  List.forall_mem_cons.2 ⟨of24 A000_f.holds, List.forall_mem_cons.2 ⟨of24 A001_f.holds, List.forall_mem_cons.2 ⟨of24 A002_f.holds, List.forall_mem_cons.2 ⟨of24 A003_f.holds, List.forall_mem_cons.2 ⟨of24 A004_f.holds, List.forall_mem_cons.2 ⟨of24 A005_f.holds, List.forall_mem_cons.2 ⟨of24 A006_f.holds, List.forall_mem_cons.2 ⟨of24 A007_f.holds, List.forall_mem_cons.2 ⟨of24 A008_f.holds, List.forall_mem_cons.2 ⟨of24 A008_e, List.forall_mem_cons.2 ⟨of24 A009_f.holds, List.forall_mem_cons.2 ⟨of24 A010_f.holds, List.forall_mem_cons.2 ⟨of24 A010_e, List.forall_mem_cons.2 ⟨of24 A011_f.holds, List.forall_mem_cons.2 ⟨of24 A012_f.holds, List.forall_mem_cons.2 ⟨of24 A013_f.holds, List.forall_mem_cons.2 ⟨of24 A014_f.holds, List.forall_mem_cons.2 ⟨of24 A015_f.holds, List.forall_mem_cons.2 ⟨of24 A015_e, List.forall_mem_cons.2 ⟨of24 A016_f.holds, List.forall_mem_cons.2 ⟨of24 A017_f.holds, List.forall_mem_cons.2 ⟨of24 A017_e, List.forall_mem_cons.2 ⟨of24 A018_f.holds, List.forall_mem_cons.2 ⟨of24 A019_e, List.forall_mem_cons.2 ⟨of24 A020_f.holds, List.forall_mem_cons.2 ⟨of24 A021_f.holds, List.forall_mem_cons.2 ⟨of32 A022_q.holds, List.forall_mem_cons.2 ⟨of32 A023_q.holds, List.forall_mem_cons.2 ⟨of24 A024_e, List.forall_mem_cons.2 ⟨of32 A025_q.holds, List.forall_mem_cons.2 ⟨of32 A026_q.holds, List.forall_mem_cons.2 ⟨of32 A027_q.holds, List.forall_mem_cons.2 ⟨of32 A028_q.holds, List.forall_mem_cons.2 ⟨of32 A029_q.holds, List.forall_mem_cons.2 ⟨of24 A030_f.holds, List.forall_mem_cons.2 ⟨of24 A030_e, List.forall_mem_cons.2 ⟨of24 A031_f.holds, List.forall_mem_cons.2 ⟨of24 A032_f.holds, List.forall_mem_cons.2 ⟨of24 A033_f.holds, List.forall_mem_cons.2 ⟨of24 A034_f.holds, List.forall_mem_cons.2 ⟨of24 A035_f.holds, List.forall_mem_cons.2 ⟨of24 A036_f.holds, List.forall_mem_cons.2 ⟨of24 A037_f.holds, List.forall_mem_cons.2 ⟨of32 A038_q.holds, List.forall_mem_cons.2 ⟨of24 A039_f.holds, List.forall_mem_cons.2 ⟨of24 A040_f.holds, List.forall_mem_cons.2 ⟨of24 A040_e, List.forall_mem_cons.2 ⟨of24 A041_f.holds, List.forall_mem_cons.2 ⟨of24 A041_e, List.forall_mem_cons.2 ⟨of24 A042_f.holds, List.forall_mem_cons.2 ⟨of24 A042_e, List.forall_mem_cons.2 ⟨of32 A043_q.holds, List.forall_mem_cons.2 ⟨of32 A044_q.holds, List.forall_mem_cons.2 ⟨of24 A045_f.holds, List.forall_mem_cons.2 ⟨of24 A045_e, List.forall_mem_cons.2 ⟨of32 A046_q.holds, List.forall_mem_cons.2 ⟨of32 A047_q.holds, List.forall_mem_cons.2 ⟨of24 A048_f.holds, List.forall_mem_cons.2 ⟨of24 A048_e, List.forall_mem_cons.2 ⟨of32 A049_q.holds, List.forall_mem_cons.2 ⟨of24 A050_f.holds, List.forall_mem_cons.2 ⟨of32 A051_q.holds, List.forall_mem_cons.2 ⟨of32 A052_q.holds, List.forall_mem_cons.2 ⟨of24 A053_f.holds, List.forall_mem_cons.2 ⟨of24 A054_f.holds, List.forall_mem_cons.2 ⟨of32 A055_q.holds, List.forall_mem_cons.2 ⟨of32 A056_q.holds, List.forall_mem_cons.2 ⟨of32 A057_q.holds, List.forall_mem_cons.2 ⟨of32 A058_q.holds, List.forall_mem_cons.2 ⟨of24 A059_f.holds, List.forall_mem_cons.2 ⟨of24 A059_e, List.forall_mem_cons.2 ⟨of24 A060_f.holds, List.forall_mem_cons.2 ⟨of24 A061_f.holds, List.forall_mem_cons.2 ⟨of32 A062_q.holds, List.forall_mem_cons.2 ⟨of24 A063_f.holds, List.forall_mem_cons.2 ⟨of24 A063_e, List.forall_mem_cons.2 ⟨of24 A064_f.holds, List.forall_mem_cons.2 ⟨of32 A065_q.holds, List.forall_mem_cons.2 ⟨of32 A066_q.holds, List.forall_mem_cons.2 ⟨of32 A067_q.holds, List.forall_mem_cons.2 ⟨of24 A068_f.holds, List.forall_mem_cons.2 ⟨of24 A069_f.holds, List.forall_mem_cons.2 ⟨of32 A070_q.holds, List.forall_mem_cons.2 ⟨of24 A071_f.holds, List.forall_mem_cons.2 ⟨of32 A072_q.holds, List.forall_mem_cons.2 ⟨of24 A073_f.holds, List.forall_mem_cons.2 ⟨of32 A074_q.holds, List.forall_mem_cons.2 ⟨of32 A075_q.holds, List.forall_mem_cons.2 ⟨of24 A076_e, List.forall_mem_cons.2 ⟨of24 A077_f.holds, List.forall_mem_cons.2 ⟨of24 A077_e, List.forall_mem_cons.2 ⟨of24 A078_f.holds, List.forall_mem_cons.2 ⟨of24 A078_e, List.forall_mem_cons.2 ⟨of24 A079_f.holds, List.forall_mem_cons.2 ⟨of24 A080_f.holds, List.forall_mem_cons.2 ⟨of24 A080_e, List.forall_mem_cons.2 ⟨of24 A081_f.holds, List.forall_mem_cons.2 ⟨of24 A082_f.holds, List.forall_mem_cons.2 ⟨of24 A083_f.holds, List.forall_mem_cons.2 ⟨of24 A084_f.holds, List.forall_mem_cons.2 ⟨of24 A085_f.holds, List.forall_mem_cons.2 ⟨of24 A086_f.holds, List.forall_mem_cons.2 ⟨of24 A087_f.holds, List.forall_mem_cons.2 ⟨of24 A088_f.holds, List.forall_mem_cons.2 ⟨of24 A089_f.holds, List.forall_mem_cons.2 ⟨of32 A090_q.holds, List.forall_mem_cons.2 ⟨of24 A091_f.holds, List.forall_mem_cons.2 ⟨of32 A092_q.holds, List.forall_mem_cons.2 ⟨of24 A093_f.holds, List.forall_mem_cons.2 ⟨of32 A094_q.holds, List.forall_mem_cons.2 ⟨of32 A095_q.holds, List.forall_mem_cons.2 ⟨of32 A096_q.holds, List.forall_mem_cons.2 ⟨of24 A097_f.holds, List.forall_mem_cons.2 ⟨of24 A097_e, List.forall_mem_cons.2 ⟨of24 A098_f.holds, List.forall_mem_cons.2 ⟨of32 A099_q.holds, List.forall_mem_cons.2 ⟨of32 A100_q.holds, List.forall_mem_cons.2 ⟨of32 A101_q.holds, List.forall_mem_cons.2 ⟨of24 A102_f.holds, List.forall_mem_cons.2 ⟨of24 A103_f.holds, List.forall_mem_cons.2 ⟨of24 A103_e, List.forall_mem_cons.2 ⟨of24 A104_f.holds, List.forall_mem_cons.2 ⟨of24 A105_f.holds, List.forall_mem_cons.2 ⟨of24 A106_f.holds, List.forall_mem_cons.2 ⟨of32 A107_ok.holds, List.forall_mem_cons.2 ⟨of32 A108_q.holds, List.forall_mem_cons.2 ⟨of32 A109_ok.holds, List.forall_mem_cons.2 ⟨of32 A110_ok.holds, List.forall_mem_cons.2 ⟨of32 A112_ok.holds, List.forall_mem_cons.2 ⟨of32 A113_z, List.forall_mem_cons.2 ⟨of32 A116_holds, List.forall_mem_cons.2 ⟨of32 A117_holds, List.forall_mem_cons.2 ⟨of32 A118_z, List.forall_mem_cons.2 ⟨of32 A119_ok.holds, List.forall_mem_cons.2 ⟨of32 A120_ok.holds, List.forall_mem_cons.2 ⟨of32 A121_z, List.forall_mem_cons.2 ⟨of32 A122_holds, List.forall_mem_cons.2 ⟨of32 A123_holds, List.forall_mem_cons.2 ⟨of32 A124_holds, List.forall_mem_cons.2 ⟨of32 A125_holds, List.forall_mem_cons.2 ⟨of32 A126_holds, List.forall_mem_cons.2 ⟨of32 A127_w, List.forall_mem_cons.2 ⟨of32 A129_w, List.forall_mem_cons.2 ⟨of32 A130_q, List.forall_mem_cons.2 ⟨of32 A131_z, List.forall_mem_cons.2 ⟨of32 A132_z, List.forall_mem_cons.2 ⟨of32 A133_w, List.forall_mem_cons.2 ⟨of32 A134_z, List.forall_mem_cons.2 ⟨of32 A135_z, List.forall_mem_cons.2 ⟨of32 A136_z, List.forall_mem_cons.2 ⟨of32 A138_q, List.forall_mem_cons.2 ⟨of32 A139_q, List.forall_mem_cons.2 ⟨of32 A141_w, List.forall_mem_cons.2 ⟨of32 A142_q, List.forall_mem_cons.2 ⟨of32 A144_z, List.forall_mem_cons.2 ⟨of32 A145_w, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 1000000 in
theorem erdos_99_L : Erdos99.erdos_99_prop := erdos_99_of_levelsL levR levA
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Final
namespace E99Hoop
theorem erdos_99_final : Erdos99.erdos_99_prop := Slim.W6.L.erdos_99_L
end E99Hoop
end
