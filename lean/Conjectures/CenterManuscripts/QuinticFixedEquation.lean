import Mathlib
import Conjectures.CenterManuscripts.QuinticFixedEquation.Count

theorem Conjectures.CenterManuscripts.QuinticFixedEquation : (by
  classical
  exact let q := fun (e : ℕ) (x y : RatFunc ℚ) => let U : Polynomial (RatFunc ℚ) := Polynomial.X; Polynomial.resultant ((U-1)^3*(U-2)^2-Polynomial.C (14+17*y)*U) ((U-1)^2*(U-2)*(1+Polynomial.C (17*(e : RatFunc ℚ))*(U-1))-Polynomial.C (7+17*x)*U) = 0; ∀ (m : ℕ) (H : Finset (MvPolynomial (Fin m) ℤ)), ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧ (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧ Nonempty ({n : Fin m → ℤ // ∀ g ∈ H, MvPolynomial.eval n g = 0} ≃ {p : RatFunc ℚ × RatFunc ℚ // p.1 ∈ A ∧ p.2 ∈ A ∧ q 0 p.1 p.2})) := by
  intro q m H
  exact QFE.main m H
