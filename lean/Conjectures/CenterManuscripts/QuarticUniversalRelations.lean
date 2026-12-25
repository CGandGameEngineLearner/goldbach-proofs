import Mathlib
import Conjectures.CenterManuscripts.QuarticUniversalRelations.QuarticSystemFibres.Main
import Conjectures.CenterManuscripts.QuarticUniversalRelations.Main

theorem Conjectures.CenterManuscripts.QuarticUniversalRelations : (by
  classical
  exact ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧ (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧ let D := fun z : RatFunc ℚ => ∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧ (let U : Polynomial (RatFunc ℚ) := Polynomial.X; Polynomial.resultant ((U-2)^4-Polynomial.C (60+73*y)*U) ((U-2)^2*(1+Polynomial.C (73*z)*(U-2))-Polynomial.C (31+73*x)*U) = 0); ∃ f : A →+* ℚ, (∀ a : ℚ, a ∈ Set.range f ↔ ∃ z : ℤ, ∃ k : ℕ, a = (z : ℚ)/146^k) ∧ ∀ k : ℕ, ∀ V : (Fin k → ℕ) → Prop, REPred V → ∃ g : MvPolynomial (Fin k) ℤ, ∀ (w : Fin k → A) (n : Fin k → ℕ), (∀ i, f (w i) = n i) → (V n ↔ D (MvPolynomial.aeval (fun i => (w i).val) g))) := by
  exact QUR.main QSF.main
