import Mathlib
import Conjectures.Goldbach.GmUnsmoothPsiAp

/-!
The one-sided bound of this task is an immediate corollary of the verified two-sided bound
`Conjectures.Goldbach.GmUnsmoothPsiAp`: the absolute value dominates the difference.
-/

theorem Conjectures.Cuts.Taskaaf7cf260c470a4779abb3b5 : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x8 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x8 - x2 / ↑x3.totient ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hGRH x d a hx hd hcop
  have h := Conjectures.Goldbach.GmUnsmoothPsiAp hGRH x d a hx hd hcop
  exact (le_abs_self _).trans h
