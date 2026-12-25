import Mathlib
import Conjectures.CenterManuscripts.QuarticIntegerPredicates.QuarticSystemFibres.Main
import Conjectures.CenterManuscripts.QuarticIntegerPredicates.Main

theorem Conjectures.CenterManuscripts.QuarticIntegerPredicates : (by
  classical
  exact ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧ (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧ let D := fun z : RatFunc ℚ => ∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧ (let U : Polynomial (RatFunc ℚ) := Polynomial.X; Polynomial.resultant ((U-2)^4-Polynomial.C (60+73*y)*U) ((U-2)^2*(1+Polynomial.C (73*z)*(U-2))-Polynomial.C (31+73*x)*U) = 0); ∃ f : A →+* ℚ, (∀ a : ℚ, a ∈ Set.range f ↔ ∃ z : ℤ, ∃ k : ℕ, a = (z : ℚ)/146^k) ∧ ∀ w : A, (D (5*w.val) ↔ f w = 0) ∧ (D (5*w.val+1) ↔ ∃ n : ℕ, f w = n) ∧ (D (5*w.val+2) ↔ ∃ n : ℤ, f w = n)) := by
  exact QIP.target_of_qsf QSF.main
