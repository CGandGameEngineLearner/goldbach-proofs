import Mathlib
import Conjectures.CenterManuscripts.SexticCompleteFamily.Main

/-! Proof of Conjectures.CenterManuscripts.SexticCompleteFamily.
    Self-contained two-branch sextic construction over RatFunc Q;
    reuses DprmCore and normal-parameter skeleton from
    CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/

theorem Conjectures.CenterManuscripts.SexticCompleteFamily : (by
  classical
  exact ∀ N : ℕ, Nat.Prime N → 5 ≤ N → N ≠ 11 → N ≠ 53 → let d : ℤ := 17*(2^N-1); ∀ a b : ℤ, d ∣ 7*a-45000 → d ∣ 7*b-27000 → ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧ (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧ let W := fun e : ℕ => ∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧ (let U : Polynomial (RatFunc ℚ) := Polynomial.X; let V := (U-1)*(U-2); Polynomial.resultant (V^2*(U^2+Polynomial.C ((d:RatFunc ℚ)*e)*U+1)-Polynomial.C (a+d*x)*U) (V^3-Polynomial.C (b+d*y)*U) = 0); REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) := by
  exact SCF.main
