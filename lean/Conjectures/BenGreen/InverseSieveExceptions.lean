import Conjectures.BenGreen.InverseSieveExceptions.SievePart016
-- SPDX-License-Identifier: Apache-2.0

/-
The inverse large sieve, after Severin Everglaise, On the inverse large sieve
(18 December 2026), https://hexagonmath.org/abs/2612.04483v1.
Formalization for the Ben Green desk. We use the registered Ostmann
quadratic sieve, character sum and abc libraries.
-/

theorem Conjectures.BenGreen.InverseSieveExceptions : (by
  classical
  exact
    ∀ A : Set ℕ, (∀ᶠ p : ℕ in Filter.atTop, p.Prime → (Set.image (fun a : ℕ => (a : ZMod p)) A).ncard ≤ (p+1)/2) → Asymptotics.IsBigO Filter.atTop (fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) (fun X : ℕ => Real.sqrt X / (Real.log X)^100) ∨ ∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ¬ ∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite) := by
  exact Inverse47.inverse_sieve
