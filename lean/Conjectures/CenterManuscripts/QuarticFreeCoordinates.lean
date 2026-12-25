import Mathlib
import Conjectures.CenterManuscripts.QuarticFreeCoordinates.QuarticSystemFibres.Main
import Conjectures.CenterManuscripts.QuarticFreeCoordinates.Main

theorem Conjectures.CenterManuscripts.QuarticFreeCoordinates : (by
  classical
  exact ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧ (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧ let D := fun z : RatFunc ℚ => ∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧ (let U : Polynomial (RatFunc ℚ) := Polynomial.X; Polynomial.resultant ((U-2)^4-Polynomial.C (60+73*y)*U) ((U-2)^2*(1+Polynomial.C (73*z)*(U-2))-Polynomial.C (31+73*x)*U) = 0); let B := fun u v : RatFunc ℚ => (u+v)^2+u; ∀ W : ℕ → Prop, REPred W → ∃ i : ℕ, ∀ e : ℕ, ∀ r : ℕ, r = 1 ∨ r = 2 → (W e ↔ ∃ z : (Fin r → RatFunc ℚ), (∀ j, z j ∈ A) ∧ D (5*B i (B e (∑ j, (z j)^2))+3))) := by
  exact QFC.target_of_qsf QSF.main
