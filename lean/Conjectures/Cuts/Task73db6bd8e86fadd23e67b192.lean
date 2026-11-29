import Mathlib

open scoped BigOperators

/-- Low range of the twelve-power Linnik route.

Strategy: the twelve-power remainder has minimum `12 * 2 = 24` (every exponent
choice `x9 i = 0` gives `2^(0+1) = 2`).  So for an even `N` with `28 ≤ N` we
apply the binary Goldbach hypothesis to the even number `N - 24 ≥ 4`, which
lies in the same range `[4, 4 * 10^18]`, and absorb the difference `24` into
the twelve-power sum with the constant exponent vector.  The GRH hypothesis is
not needed for this range. -/
theorem Conjectures.Cuts.Task73db6bd8e86fadd23e67b192 :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → (∀ (x2 : ℕ), (4 : ℕ) ≤ x2 → x2 ≤ (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) → Even x2 → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ x2 = x6 + x7) → ∀ (x3 : ℕ), (28 : ℕ) ≤ x3 → x3 ≤ (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) → Even x3 → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (12 : ℕ) → ℕ), x3 = x7 + x8 + ∑ x10 : Fin (12 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ))
    := by
  intro _hGRH hGold x3 hlo hhi hEven
  have hsum : (∑ _x10 : Fin (12 : ℕ), (2 : ℕ) ^ ((0 : ℕ) + (1 : ℕ))) = 24 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨k, hk⟩ := hEven
  have hEven' : Even (x3 - 24) := ⟨k - 12, by omega⟩
  have hlo' : (4 : ℕ) ≤ x3 - 24 := by omega
  have hhi' : x3 - 24 ≤ (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) := by omega
  obtain ⟨p, q, hp, hq, hpq⟩ := hGold (x3 - 24) hlo' hhi' hEven'
  refine ⟨p, q, hp, hq, fun _ => 0, ?_⟩
  rw [hsum]
  omega
