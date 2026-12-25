import Mathlib

/-!
The two statements involved: `QsfHyp` is the statement of the task
L-center-manuscripts-quartic-system-fibres, copied verbatim, and `Target` is the
statement of L-center-manuscripts-quartic-universal-relations, copied verbatim.
-/

namespace QUR

/-- Statement of quartic-system-fibres (manuscript Thm 2.1, K = Q). -/
def QsfHyp : Prop := by
  classical
  exact ∀ m : ℕ, ∀ H : Finset (MvPolynomial (Fin (m+1)) ℤ), (∀ g ∈ H, g.totalDegree ≤ 2) → ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧ (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧ let D := fun z : RatFunc ℚ => ∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧ (let U : Polynomial (RatFunc ℚ) := Polynomial.X; Polynomial.resultant ((U-2)^4-Polynomial.C (60+73*y)*U) ((U-2)^2*(1+Polynomial.C (73*z)*(U-2))-Polynomial.C (31+73*x)*U) = 0); ∃ f : A →+* ℚ, (∀ a : ℚ, a ∈ Set.range f ↔ ∃ z : ℤ, ∃ k : ℕ, a = (z : ℚ)/146^k) ∧ ∀ z : A, (D z ↔ ∃ n : (Fin (m+1) → ℤ), (n 0 : ℚ) = f z ∧ ∀ g ∈ H, MvPolynomial.eval n g = 0)

/-- Statement of quartic-universal-relations (manuscript Thm 3.2). -/
def Target : Prop := by
  classical
  exact ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧ (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧ let D := fun z : RatFunc ℚ => ∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧ (let U : Polynomial (RatFunc ℚ) := Polynomial.X; Polynomial.resultant ((U-2)^4-Polynomial.C (60+73*y)*U) ((U-2)^2*(1+Polynomial.C (73*z)*(U-2))-Polynomial.C (31+73*x)*U) = 0); ∃ f : A →+* ℚ, (∀ a : ℚ, a ∈ Set.range f ↔ ∃ z : ℤ, ∃ k : ℕ, a = (z : ℚ)/146^k) ∧ ∀ k : ℕ, ∀ V : (Fin k → ℕ) → Prop, REPred V → ∃ g : MvPolynomial (Fin k) ℤ, ∀ (w : Fin k → A) (n : Fin k → ℕ), (∀ i, f (w i) = n i) → (V n ↔ D (MvPolynomial.aeval (fun i => (w i).val) g))

end QUR
