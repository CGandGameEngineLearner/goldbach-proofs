import Mathlib
import Conjectures.CenterManuscripts.QuarticFreeCoordinates.DprmCore.BrFinal

/-!
Statements for quartic-free-coordinates. `QsfHyp` is the statement of the task
quartic-system-fibres, copied verbatim; `Target` is the statement of this task.
-/

namespace QFC

/-- The statement of quartic-system-fibres (verbatim). -/
def QsfHyp : Prop := by
  classical
  exact ∀ m : ℕ, ∀ H : Finset (MvPolynomial (Fin (m+1)) ℤ), (∀ g ∈ H, g.totalDegree ≤ 2) → ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧ (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧ let D := fun z : RatFunc ℚ => ∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧ (let U : Polynomial (RatFunc ℚ) := Polynomial.X; Polynomial.resultant ((U-2)^4-Polynomial.C (60+73*y)*U) ((U-2)^2*(1+Polynomial.C (73*z)*(U-2))-Polynomial.C (31+73*x)*U) = 0); ∃ f : A →+* ℚ, (∀ a : ℚ, a ∈ Set.range f ↔ ∃ z : ℤ, ∃ k : ℕ, a = (z : ℚ)/146^k) ∧ ∀ z : A, (D z ↔ ∃ n : (Fin (m+1) → ℤ), (n 0 : ℚ) = f z ∧ ∀ g ∈ H, MvPolynomial.eval n g = 0)

/-- The statement of quartic-free-coordinates (verbatim). -/
def Target : Prop := by
  classical
  exact ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧ (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧ let D := fun z : RatFunc ℚ => ∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧ (let U : Polynomial (RatFunc ℚ) := Polynomial.X; Polynomial.resultant ((U-2)^4-Polynomial.C (60+73*y)*U) ((U-2)^2*(1+Polynomial.C (73*z)*(U-2))-Polynomial.C (31+73*x)*U) = 0); let B := fun u v : RatFunc ℚ => (u+v)^2+u; ∀ W : ℕ → Prop, REPred W → ∃ i : ℕ, ∀ e : ℕ, ∀ r : ℕ, r = 1 ∨ r = 2 → (W e ↔ ∃ z : (Fin r → RatFunc ℚ), (∀ j, z j ∈ A) ∧ D (5*B i (B e (∑ j, (z j)^2))+3))

end QFC
