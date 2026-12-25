import Mathlib

/-!
Statements for quartic-integer-predicates. `QsfHyp` is the statement of the task
quartic-system-fibres, copied verbatim; `Target` is the statement of this task.
-/

namespace QIP

/-- The statement of quartic-system-fibres (verbatim). -/
def QsfHyp : Prop := by
  classical
  exact ∀ m : ℕ, ∀ H : Finset (MvPolynomial (Fin (m+1)) ℤ), (∀ g ∈ H, g.totalDegree ≤ 2) → ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧ (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧ let D := fun z : RatFunc ℚ => ∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧ (let U : Polynomial (RatFunc ℚ) := Polynomial.X; Polynomial.resultant ((U-2)^4-Polynomial.C (60+73*y)*U) ((U-2)^2*(1+Polynomial.C (73*z)*(U-2))-Polynomial.C (31+73*x)*U) = 0); ∃ f : A →+* ℚ, (∀ a : ℚ, a ∈ Set.range f ↔ ∃ z : ℤ, ∃ k : ℕ, a = (z : ℚ)/146^k) ∧ ∀ z : A, (D z ↔ ∃ n : (Fin (m+1) → ℤ), (n 0 : ℚ) = f z ∧ ∀ g ∈ H, MvPolynomial.eval n g = 0)

/-- The statement of quartic-integer-predicates (verbatim). -/
def Target : Prop := by
  classical
  exact ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧ (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧ let D := fun z : RatFunc ℚ => ∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧ (let U : Polynomial (RatFunc ℚ) := Polynomial.X; Polynomial.resultant ((U-2)^4-Polynomial.C (60+73*y)*U) ((U-2)^2*(1+Polynomial.C (73*z)*(U-2))-Polynomial.C (31+73*x)*U) = 0); ∃ f : A →+* ℚ, (∀ a : ℚ, a ∈ Set.range f ↔ ∃ z : ℤ, ∃ k : ℕ, a = (z : ℚ)/146^k) ∧ ∀ w : A, (D (5*w.val) ↔ f w = 0) ∧ (D (5*w.val+1) ↔ ∃ n : ℕ, f w = n) ∧ (D (5*w.val+2) ↔ ∃ n : ℤ, f w = n)

end QIP
