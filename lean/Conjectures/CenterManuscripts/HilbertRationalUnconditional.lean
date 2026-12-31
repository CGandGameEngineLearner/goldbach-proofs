import Mathlib
import Conjectures.CenterManuscripts.PlaneDecisionFromTables
import Conjectures.CenterManuscripts.PlaneCandidateTables
import Conjectures.CenterManuscripts.PlaneInfinityDetector
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V111

theorem Conjectures.CenterManuscripts.HilbertRationalUnconditional : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; ((∃ a : List (ℤ × ℕ × ℕ) → Option (List (ℚ × ℚ)), Computable a ∧ ∀ l, (a l = none ↔ (Z l).Infinite) ∧ (∀ v, a l = some v → v.Nodup ∧ (∀ u, u ∈ v ↔ u ∈ Z l))) ∧ (∃ b : List (ℤ × ℕ × ℕ) → Bool, Computable b ∧ ∀ l, (b l = true ↔ (Z l).Nonempty)))) := by
  have hM := Conjectures.CenterManuscripts.HilbertRationalHighList
  have hR := Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm
  have hInf := Conjectures.CenterManuscripts.PlaneInfinityDetector hR hM
  have hFin := Conjectures.CenterManuscripts.PlaneCandidateTables hM
  exact Conjectures.CenterManuscripts.PlaneDecisionFromTables hInf hFin
