import Mathlib
import Conjectures.CenterManuscripts.QuinticCompleteFamily.Main

theorem Conjectures.CenterManuscripts.QuinticCompleteFamily : (by
  classical
  exact let q := fun (e : ℕ) (x y : RatFunc ℚ) => let U : Polynomial (RatFunc ℚ) := Polynomial.X; Polynomial.resultant ((U-1)^3*(U-2)^2-Polynomial.C (14+17*y)*U) ((U-1)^2*(U-2)*(1+Polynomial.C (17*(e : RatFunc ℚ))*(U-1))-Polynomial.C (7+17*x)*U) = 0; ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧ (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧ (let W := fun e => ∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧ q e x y; REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W))) := by
  intro q
  exact QCF.main
