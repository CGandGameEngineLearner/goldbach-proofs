import Mathlib
import Conjectures.Erdos.P99.Post001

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

theorem Conjectures.Erdos.P99 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Set Metric EuclideanGeometry in
let HasMinDist1 (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q ≥ 1) ∧
  (∃ p ∈ A, ∃ q ∈ A, dist p q = 1);
let FormsEquilateralTriangle (p q r : (EuclideanSpace ℝ (Fin 2))) : Prop :=
  dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1;
∀ᶠ n in Filter.atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = n → HasMinDist1 A →
      (IsMinOn (fun B: Finset (EuclideanSpace ℝ (Fin 2)) => diam (B : Set (EuclideanSpace ℝ (Fin 2)))) {B : Finset (EuclideanSpace ℝ (Fin 2)) | B.card = n ∧ HasMinDist1 B} A) →
      ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, FormsEquilateralTriangle p q r
)) := by
  exact E99Hoop.erdos_99_final
