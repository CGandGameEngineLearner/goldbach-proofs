import Mathlib
import Conjectures.Goldbach.ExceptionFourSeventhsCountingBridge

/-!
# Large-exponent range of the four-sevenths exceptional-set cut

On the range `x1 > 1` the right-hand exponent `4 / 7 + x1` already exceeds `1`, so it
dominates the trivial bound `ncard ≤ x6` coming from the fact that the counted set is
contained in `Finset.Icc 4 x6`.  Hence one may take `x4 = 1` and `x5 = 4`; no analytic
input is needed.
-/

namespace Conjectures.Cuts

theorem Taska9a6bd3d569516b018b380bc :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → (1 : ℝ) < x1 → ∃ (x4 : ℝ) (x5 : ℕ), (0 : ℝ) < x4 ∧ ∀ (x6 : ℕ), x5 ≤ x6 → ↑{x8 : ℕ | x8 ∈ Finset.Icc (4 : ℕ) x6 ∧ ((4 : ℕ) ≤ x8 ∧ Even x8 ∧ ¬∃ (x9 : ℕ) (x10 : ℕ), Nat.Prime x9 ∧ Nat.Prime x10 ∧ x9 + x10 = x8) ∧ ∃ (x9 : ℕ), x8 = (4 : ℕ) * x9 + (2 : ℕ)}.ncard ≤ x4 * ↑x6 ^ ((4 / 7 : ℝ) + x1) := by
  intro x1 _ hx1
  refine ⟨1, 4, by norm_num, ?_⟩
  intro x6 hx6
  set S : Set ℕ := {x8 : ℕ | x8 ∈ Finset.Icc (4 : ℕ) x6 ∧ ((4 : ℕ) ≤ x8 ∧ Even x8 ∧ ¬∃ (x9 : ℕ) (x10 : ℕ), Nat.Prime x9 ∧ Nat.Prime x10 ∧ x9 + x10 = x8) ∧ ∃ (x9 : ℕ), x8 = (4 : ℕ) * x9 + (2 : ℕ)}
  have hsub : S ⊆ ↑(Finset.Icc (4 : ℕ) x6) := fun _ hx => hx.1
  have hcard : S.ncard ≤ (Finset.Icc (4 : ℕ) x6).card := by
    have h := Set.ncard_le_ncard hsub
    rwa [Set.ncard_coe_finset] at h
  have hx6r : (4 : ℝ) ≤ (x6 : ℝ) := by exact_mod_cast hx6
  have hcard' : ((Finset.Icc (4 : ℕ) x6).card : ℝ) ≤ (x6 : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : x6 + 1 - 4 ≤ x6)
  have hexp : (1 : ℝ) ≤ 4 / 7 + x1 := by linarith
  have hrpow : (x6 : ℝ) ≤ (x6 : ℝ) ^ (4 / 7 + x1) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (x6 : ℝ)) hexp
    rwa [Real.rpow_one] at h
  calc (S.ncard : ℝ) ≤ ((Finset.Icc (4 : ℕ) x6).card : ℝ) := by exact_mod_cast hcard
    _ ≤ (x6 : ℝ) := hcard'
    _ ≤ 1 * (x6 : ℝ) ^ (4 / 7 + x1) := by rw [one_mul]; exact hrpow

end Conjectures.Cuts
