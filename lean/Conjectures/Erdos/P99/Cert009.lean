import Mathlib
import Conjectures.Erdos.P99.Part063
import Conjectures.Erdos.P99.Part064
import Conjectures.Erdos.P99.Part065
import Conjectures.Erdos.P99.Part069
import Conjectures.Erdos.P99.Part070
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

section -- E99Hoop.Slim.W6.Tip.A127w
open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.Tip
set_option maxRecDepth 1000000 in
def A127_k0_p : PLift (Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 45 5 ((A127.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A127_k0 := A127_k0_p.1
set_option maxRecDepth 1000000 in
def A127_k0_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 0 ((A127.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A127_k0_0 := A127_k0_0_p.1
set_option maxRecDepth 1000000 in
def A127_k0_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 1 ((A127.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A127_k0_1 := A127_k0_1_p.1
set_option maxRecDepth 1000000 in
def A127_k0_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 2 ((A127.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A127_k0_2 := A127_k0_2_p.1
set_option maxRecDepth 1000000 in
def A127_k0_3_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 3 ((A127.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A127_k0_3 := A127_k0_3_p.1
set_option maxRecDepth 1000000 in
def A127_k0_4_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 4 ((A127.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A127_k0_4 := A127_k0_4_p.1
set_option maxRecDepth 1000000 in
def A127_k1_p : PLift (Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 45 3 ((A127.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A127_k1 := A127_k1_p.1
set_option maxRecDepth 1000000 in
def A127_k1_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 0 ((A127.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A127_k1_0 := A127_k1_0_p.1
set_option maxRecDepth 1000000 in
def A127_k1_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 1 ((A127.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A127_k1_1 := A127_k1_1_p.1
set_option maxRecDepth 1000000 in
def A127_k1_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 2 ((A127.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A127_k1_2 := A127_k1_2_p.1
set_option maxRecDepth 1000000 in
def A127_k2_p : PLift (Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 45 5 ((A127.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A127_k2 := A127_k2_p.1
set_option maxRecDepth 1000000 in
def A127_k2_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 0 ((A127.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A127_k2_0 := A127_k2_0_p.1
set_option maxRecDepth 1000000 in
def A127_k2_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 1 ((A127.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A127_k2_1 := A127_k2_1_p.1
set_option maxRecDepth 1000000 in
def A127_k2_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 2 ((A127.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A127_k2_2 := A127_k2_2_p.1
set_option maxRecDepth 1000000 in
def A127_k2_3_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 3 ((A127.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A127_k2_3 := A127_k2_3_p.1
set_option maxRecDepth 1000000 in
def A127_k2_4_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 4 ((A127.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A127_k2_4 := A127_k2_4_p.1
set_option maxRecDepth 1000000 in
def A127_h0_p : PLift (HoldL s32 32 W15b198.tableA ((A127.getD 0 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) A127_k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A127_k0_0) A127_k0_1) A127_k0_2) A127_k0_3) A127_k0_4)⟩
abbrev A127_h0 := A127_h0_p.1
set_option maxRecDepth 1000000 in
def A127_h1_p : PLift (HoldL s32 32 W15b198.tableA ((A127.getD 1 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) A127_k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A127_k1_0) A127_k1_1) A127_k1_2)⟩
abbrev A127_h1 := A127_h1_p.1
set_option maxRecDepth 1000000 in
def A127_h2_p : PLift (HoldL s32 32 W15b198.tableA ((A127.getD 2 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) A127_k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A127_k2_0) A127_k2_1) A127_k2_2) A127_k2_3) A127_k2_4)⟩
abbrev A127_h2 := A127_h2_p.1
end E99Hoop.Slim.W6.Tip
end

section -- E99Hoop.Slim.W6.Tip.A129w
open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.Tip
set_option maxRecDepth 1000000 in
def A129_k0_p : PLift (Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 49 4 ((A129.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A129_k0 := A129_k0_p.1
set_option maxRecDepth 1000000 in
def A129_k0_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 49 0 ((A129.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A129_k0_0 := A129_k0_0_p.1
set_option maxRecDepth 1000000 in
def A129_k0_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 49 1 ((A129.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A129_k0_1 := A129_k0_1_p.1
set_option maxRecDepth 1000000 in
def A129_k0_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 49 2 ((A129.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A129_k0_2 := A129_k0_2_p.1
set_option maxRecDepth 1000000 in
def A129_k0_3_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 49 3 ((A129.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A129_k0_3 := A129_k0_3_p.1
set_option maxRecDepth 1000000 in
def A129_k1_p : PLift (Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 52 2 ((A129.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A129_k1 := A129_k1_p.1
set_option maxRecDepth 1000000 in
def A129_k1_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 52 0 ((A129.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A129_k1_0 := A129_k1_0_p.1
set_option maxRecDepth 1000000 in
def A129_k1_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 52 1 ((A129.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A129_k1_1 := A129_k1_1_p.1
set_option maxRecDepth 1000000 in
def A129_k2_p : PLift (Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 43 4 ((A129.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A129_k2 := A129_k2_p.1
set_option maxRecDepth 1000000 in
def A129_k2_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 43 0 ((A129.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A129_k2_0 := A129_k2_0_p.1
set_option maxRecDepth 1000000 in
def A129_k2_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 43 1 ((A129.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A129_k2_1 := A129_k2_1_p.1
set_option maxRecDepth 1000000 in
def A129_k2_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 43 2 ((A129.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A129_k2_2 := A129_k2_2_p.1
set_option maxRecDepth 1000000 in
def A129_k2_3_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 43 3 ((A129.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A129_k2_3 := A129_k2_3_p.1
set_option maxRecDepth 1000000 in
def A129_h0_p : PLift (HoldL s32 32 W15b198.tableA ((A129.getD 0 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) A129_k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A129_k0_0) A129_k0_1) A129_k0_2) A129_k0_3)⟩
abbrev A129_h0 := A129_h0_p.1
set_option maxRecDepth 1000000 in
def A129_h1_p : PLift (HoldL s32 32 W15b198.tableA ((A129.getD 1 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) A129_k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A129_k1_0) A129_k1_1)⟩
abbrev A129_h1 := A129_h1_p.1
set_option maxRecDepth 1000000 in
def A129_h2_p : PLift (HoldL s32 32 W15b198.tableA ((A129.getD 2 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) A129_k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A129_k2_0) A129_k2_1) A129_k2_2) A129_k2_3)⟩
abbrev A129_h2 := A129_h2_p.1
end E99Hoop.Slim.W6.Tip
end

section -- E99Hoop.Slim.W6.Tip.A133w
open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.Tip
set_option maxRecDepth 1000000 in
def A133_k0_p : PLift (Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 45 3 ((A133.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A133_k0 := A133_k0_p.1
set_option maxRecDepth 1000000 in
def A133_k0_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 0 ((A133.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A133_k0_0 := A133_k0_0_p.1
set_option maxRecDepth 1000000 in
def A133_k0_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 1 ((A133.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A133_k0_1 := A133_k0_1_p.1
set_option maxRecDepth 1000000 in
def A133_k0_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 2 ((A133.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A133_k0_2 := A133_k0_2_p.1
set_option maxRecDepth 1000000 in
def A133_k1_p : PLift (Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 45 5 ((A133.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A133_k1 := A133_k1_p.1
set_option maxRecDepth 1000000 in
def A133_k1_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 0 ((A133.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A133_k1_0 := A133_k1_0_p.1
set_option maxRecDepth 1000000 in
def A133_k1_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 1 ((A133.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A133_k1_1 := A133_k1_1_p.1
set_option maxRecDepth 1000000 in
def A133_k1_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 2 ((A133.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A133_k1_2 := A133_k1_2_p.1
set_option maxRecDepth 1000000 in
def A133_k1_3_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 3 ((A133.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A133_k1_3 := A133_k1_3_p.1
set_option maxRecDepth 1000000 in
def A133_k1_4_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 45 4 ((A133.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A133_k1_4 := A133_k1_4_p.1
set_option maxRecDepth 1000000 in
def A133_k2_p : PLift (Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 42 3 ((A133.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A133_k2 := A133_k2_p.1
set_option maxRecDepth 1000000 in
def A133_k2_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 42 0 ((A133.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A133_k2_0 := A133_k2_0_p.1
set_option maxRecDepth 1000000 in
def A133_k2_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 42 1 ((A133.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A133_k2_1 := A133_k2_1_p.1
set_option maxRecDepth 1000000 in
def A133_k2_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 42 2 ((A133.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A133_k2_2 := A133_k2_2_p.1
set_option maxRecDepth 1000000 in
def A133_h0_p : PLift (HoldL s32 32 W15b198.tableA ((A133.getD 0 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) A133_k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A133_k0_0) A133_k0_1) A133_k0_2)⟩
abbrev A133_h0 := A133_h0_p.1
set_option maxRecDepth 1000000 in
def A133_h1_p : PLift (HoldL s32 32 W15b198.tableA ((A133.getD 1 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) A133_k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A133_k1_0) A133_k1_1) A133_k1_2) A133_k1_3) A133_k1_4)⟩
abbrev A133_h1 := A133_h1_p.1
set_option maxRecDepth 1000000 in
def A133_h2_p : PLift (HoldL s32 32 W15b198.tableA ((A133.getD 2 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) A133_k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A133_k2_0) A133_k2_1) A133_k2_2)⟩
abbrev A133_h2 := A133_h2_p.1
end E99Hoop.Slim.W6.Tip
end

section -- E99Hoop.Slim.W6.Tip.A141w
open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.Tip
set_option maxRecDepth 1000000 in
def A141_k0_p : PLift (Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 52 2 ((A141.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A141_k0 := A141_k0_p.1
set_option maxRecDepth 1000000 in
def A141_k0_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 52 0 ((A141.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A141_k0_0 := A141_k0_0_p.1
set_option maxRecDepth 1000000 in
def A141_k0_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 52 1 ((A141.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A141_k0_1 := A141_k0_1_p.1
set_option maxRecDepth 1000000 in
def A141_k1_p : PLift (Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 43 4 ((A141.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A141_k1 := A141_k1_p.1
set_option maxRecDepth 1000000 in
def A141_k1_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 43 0 ((A141.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A141_k1_0 := A141_k1_0_p.1
set_option maxRecDepth 1000000 in
def A141_k1_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 43 1 ((A141.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A141_k1_1 := A141_k1_1_p.1
set_option maxRecDepth 1000000 in
def A141_k1_2_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 43 2 ((A141.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A141_k1_2 := A141_k1_2_p.1
set_option maxRecDepth 1000000 in
def A141_k1_3_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 43 3 ((A141.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A141_k1_3 := A141_k1_3_p.1
set_option maxRecDepth 1000000 in
def A141_k2_p : PLift (Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 39 2 ((A141.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A141_k2 := A141_k2_p.1
set_option maxRecDepth 1000000 in
def A141_k2_0_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 39 0 ((A141.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A141_k2_0 := A141_k2_0_p.1
set_option maxRecDepth 1000000 in
def A141_k2_1_p : PLift (Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 39 1 ((A141.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev A141_k2_1 := A141_k2_1_p.1
set_option maxRecDepth 1000000 in
def A141_h0_p : PLift (HoldL s32 32 W15b198.tableA ((A141.getD 0 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) A141_k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A141_k0_0) A141_k0_1)⟩
abbrev A141_h0 := A141_h0_p.1
set_option maxRecDepth 1000000 in
def A141_h1_p : PLift (HoldL s32 32 W15b198.tableA ((A141.getD 1 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) A141_k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A141_k1_0) A141_k1_1) A141_k1_2) A141_k1_3)⟩
abbrev A141_h1 := A141_h1_p.1
set_option maxRecDepth 1000000 in
def A141_h2_p : PLift (HoldL s32 32 W15b198.tableA ((A141.getD 2 []).map PanE.p)) := ⟨holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) A141_k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A141_k2_0) A141_k2_1)⟩
abbrev A141_h2 := A141_h2_p.1
end E99Hoop.Slim.W6.Tip
end

section -- E99Hoop.Slim.W6.Fast.A028q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A028q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A028.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A028.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A028.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A028.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A028.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A028.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A028.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A028.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A028, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A028.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A028, W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩
end A028q_
set_option maxRecDepth 1000000 in
theorem A028_q : ChunkG s32 32 W15b198.tableA kA15N32 A028 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) A028q_.lay rfl A028q_.all A028q_.turns A028q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A044q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A044q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A044.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A044.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A044.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A044.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A044.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A044.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A044.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A044.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A044.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A044.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A044, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A044.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A044, W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A044q_
set_option maxRecDepth 1000000 in
theorem A044_q : ChunkG s32 32 W15b198.tableA kA15N32 A044 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) A044q_.lay rfl A044q_.all A044q_.turns A044q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A047q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A047q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A047.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A047.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A047.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A047.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A047.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A047.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A047.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A047.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A047.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A047.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A047, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A047.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A047, W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A047q_
set_option maxRecDepth 1000000 in
theorem A047_q : ChunkG s32 32 W15b198.tableA kA15N32 A047 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) A047q_.lay rfl A047q_.all A047q_.turns A047q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A049q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A049q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A049.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A049.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A049.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A049.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A049.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A049.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A049.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A049.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A049.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A049.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A049, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A049.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A049, W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A049q_
set_option maxRecDepth 1000000 in
theorem A049_q : ChunkG s32 32 W15b198.tableA kA15N32 A049 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) A049q_.lay rfl A049q_.all A049q_.turns A049q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A055q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A055q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A055.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A055.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A055.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A055.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A055.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A055.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A055.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A055.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A055.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A055.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A055, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A055.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A055, W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A055q_
set_option maxRecDepth 1000000 in
theorem A055_q : ChunkG s32 32 W15b198.tableA kA15N32 A055 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) A055q_.lay rfl A055q_.all A055q_.turns A055q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A056q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A056q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A056.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A056.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A056.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A056.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A056.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A056.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A056.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A056.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A056.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A056.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A056, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A056.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A056, W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A056q_
set_option maxRecDepth 1000000 in
theorem A056_q : ChunkG s32 32 W15b198.tableA kA15N32 A056 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) A056q_.lay rfl A056q_.all A056q_.turns A056q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A057q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A057q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A057.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A057.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A057.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A057.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A057.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A057.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A057.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A057.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A057.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A057.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A057, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A057.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A057, W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A057q_
set_option maxRecDepth 1000000 in
theorem A057_q : ChunkG s32 32 W15b198.tableA kA15N32 A057 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) A057q_.lay rfl A057q_.all A057q_.turns A057q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A058q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A058q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A058.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A058.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A058.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A058.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A058.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A058.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A058.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A058.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A058.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A058.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A058, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A058.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A058, W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A058q_
set_option maxRecDepth 1000000 in
theorem A058_q : ChunkG s32 32 W15b198.tableA kA15N32 A058 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) A058q_.lay rfl A058q_.all A058q_.turns A058q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A062q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A062q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A062.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A062.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A062.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A062.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A062.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A062.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A062.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A062.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A062.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A062, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A062.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A062, W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A062q_
set_option maxRecDepth 1000000 in
theorem A062_q : ChunkG s32 32 W15b198.tableA kA15N32 A062 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) A062q_.lay rfl A062q_.all A062q_.turns A062q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A094q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A094q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A094.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A094.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A094.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A094.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A094.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A094.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A094.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A094.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A094.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def k9_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A094.getD 9 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k9 := k9_p.1
set_option maxRecDepth 1000000 in
def k10_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A094.getD 10 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k10 := k10_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A094, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A094.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A094, W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A094q_
set_option maxRecDepth 1000000 in
theorem A094_q : ChunkG s32 32 W15b198.tableA kA15N32 A094 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) A094q_.lay rfl A094q_.all A094q_.turns A094q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A095q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A095q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A095.getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A095.getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A095.getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A095.getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A095.getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A095.getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A095.getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A095.getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ ((A095.getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ A095, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 A095.flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ A095, W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A095q_
set_option maxRecDepth 1000000 in
theorem A095_q : ChunkG s32 32 W15b198.tableA kA15N32 A095 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) A095q_.lay rfl A095q_.all A095q_.turns A095q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A096q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A096q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A096 [0, 1, 2, 3, 4, 5, 6, 7, 8]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A096 [0, 1, 2, 3, 4, 5, 6, 7, 8]).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A096 [0, 1, 2, 3, 4, 5, 6, 7, 8]).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A096 [0, 1, 2, 3, 4, 5, 6, 7, 8]).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A096 [0, 1, 2, 3, 4, 5, 6, 7, 8]).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A096 [0, 1, 2, 3, 4, 5, 6, 7, 8]).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A096 [0, 1, 2, 3, 4, 5, 6, 7, 8]).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A096 [0, 1, 2, 3, 4, 5, 6, 7, 8]).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A096 [0, 1, 2, 3, 4, 5, 6, 7, 8]).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A096 [0, 1, 2, 3, 4, 5, 6, 7, 8]), ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 (pick A096 [0, 1, 2, 3, 4, 5, 6, 7, 8]).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A096 [0, 1, 2, 3, 4, 5, 6, 7, 8]), W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A096q_
set_option maxRecDepth 1000000 in
theorem A096_q : ChunkG s32 32 W15b198.tableA kA15N32 (pick A096 [0, 1, 2, 3, 4, 5, 6, 7, 8]) :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) A096q_.lay rfl A096q_.all A096q_.turns A096q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A108q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A108q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A108 [0, 2, 3, 4, 5, 6, 7, 8, 9]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A108 [0, 2, 3, 4, 5, 6, 7, 8, 9]).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def k2_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A108 [0, 2, 3, 4, 5, 6, 7, 8, 9]).getD 2 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k2 := k2_p.1
set_option maxRecDepth 1000000 in
def k3_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A108 [0, 2, 3, 4, 5, 6, 7, 8, 9]).getD 3 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k3 := k3_p.1
set_option maxRecDepth 1000000 in
def k4_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A108 [0, 2, 3, 4, 5, 6, 7, 8, 9]).getD 4 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k4 := k4_p.1
set_option maxRecDepth 1000000 in
def k5_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A108 [0, 2, 3, 4, 5, 6, 7, 8, 9]).getD 5 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k5 := k5_p.1
set_option maxRecDepth 1000000 in
def k6_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A108 [0, 2, 3, 4, 5, 6, 7, 8, 9]).getD 6 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k6 := k6_p.1
set_option maxRecDepth 1000000 in
def k7_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A108 [0, 2, 3, 4, 5, 6, 7, 8, 9]).getD 7 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k7 := k7_p.1
set_option maxRecDepth 1000000 in
def k8_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A108 [0, 2, 3, 4, 5, 6, 7, 8, 9]).getD 8 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k8 := k8_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A108 [0, 2, 3, 4, 5, 6, 7, 8, 9]), ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
def errs_p : PLift (errsB kA15N32 (pick A108 [0, 2, 3, 4, 5, 6, 7, 8, 9]).flatten = true) := ⟨by decide +kernel⟩
abbrev errs := errs_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A108 [0, 2, 3, 4, 5, 6, 7, 8, 9]), W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩
end A108q_
set_option maxRecDepth 1000000 in
theorem A108_q : ChunkG s32 32 W15b198.tableA kA15N32 (pick A108 [0, 2, 3, 4, 5, 6, 7, 8, 9]) :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) A108q_.lay rfl A108q_.all A108q_.turns A108q_.errs)
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A130q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A130q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A130 [0, 3]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A130 [0, 3]).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A130 [0, 3]), ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A130 [0, 3]), W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, fun _ h => absurd h List.not_mem_nil⟩⟩
end A130q_
set_option maxRecDepth 1000000 in
theorem A130_q : ∀ lev ∈ (pick A130 [0, 3]), HoldL s32 32 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W4.Q.panQ Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) A130q_.lay (A130q_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A130q_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A138q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A138q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A138 [2]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A138 [2]), ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A138 [2]), W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, fun _ h => absurd h List.not_mem_nil⟩
end A138q_
set_option maxRecDepth 1000000 in
theorem A138_q : ∀ lev ∈ (pick A138 [2]), HoldL s32 32 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W4.Q.panQ Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) A138q_.lay (A138q_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A138q_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A139q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A139q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A139 [0]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A139 [0]), ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A139 [0]), W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, fun _ h => absurd h List.not_mem_nil⟩
end A139q_
set_option maxRecDepth 1000000 in
theorem A139_q : ∀ lev ∈ (pick A139 [0]), HoldL s32 32 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W4.Q.panQ Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) A139q_.lay (A139q_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A139q_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W6.Fast.A142q
open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat
namespace E99Hoop.Slim.W6.L
namespace A142q_
set_option maxRecDepth 1000000 in
def k0_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A142 [0, 2]).getD 0 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k0 := k0_p.1
set_option maxRecDepth 1000000 in
def k1_p : PLift (W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A142 [0, 2]).getD 1 []).map PanE.p) = true) := ⟨by decide +kernel⟩
abbrev k1 := k1_p.1
set_option maxRecDepth 1000000 in
def lay_p : PLift (W4.Q.layQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob = true) := ⟨by decide +kernel⟩
abbrev lay := lay_p.1
set_option maxRecDepth 1000000 in
def turns_p : PLift (∀ lev ∈ (pick A142 [0, 2]), ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_768.l.P.n) := ⟨by decide +kernel⟩
abbrev turns := turns_p.1
set_option maxRecDepth 1000000 in
theorem all : ∀ lev ∈ (pick A142 [0, 2]), W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, fun _ h => absurd h List.not_mem_nil⟩⟩
end A142q_
set_option maxRecDepth 1000000 in
theorem A142_q : ∀ lev ∈ (pick A142 [0, 2]), HoldL s32 32 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W4.Q.panQ Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) A142q_.lay (A142q_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A142q_.turns lev hm e h1
end E99Hoop.Slim.W6.L
end
