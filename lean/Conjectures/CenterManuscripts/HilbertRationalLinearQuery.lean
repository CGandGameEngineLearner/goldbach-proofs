import Mathlib
import Conjectures.CenterManuscripts.PlaneLinearFromModel
import Conjectures.CenterManuscripts.PlaneGenusOneTest
import Conjectures.CenterManuscripts.PlaneRationalityDecision
import Conjectures.CenterManuscripts.PlaneHighFiniteness
import Conjectures.CenterManuscripts.PlaneGenusOneModel

theorem Conjectures.CenterManuscripts.HilbertRationalLinearQuery : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; ∃ L : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), Computable L ∧ ∀ l, (let D := (poly l).totalDegree; ((Z l).Infinite ↔ (Z (L l)).Nonempty) ∧ ((Z (L l)).Nonempty ↔ (Z (L l)).Infinite) ∧ (0 < D → 3 * (poly (L l)).totalDegree ≤ 16 * D))) := by
  have htest := Conjectures.CenterManuscripts.PlaneGenusOneTest
    Conjectures.CenterManuscripts.PlaneRationalityDecision
  exact Conjectures.CenterManuscripts.PlaneLinearFromModel
    htest Conjectures.CenterManuscripts.PlaneHighFiniteness
    Conjectures.CenterManuscripts.PlaneGenusOneModel
