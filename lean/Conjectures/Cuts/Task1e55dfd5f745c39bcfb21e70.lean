import Mathlib

/-!
# `Conjectures.Cuts.Task1e55dfd5f745c39bcfb21e70`

Zeroth-power branch of the exceptions route.  The denominator of the statement is
`(1 + log x5) ^ (0 : ℕ) = 1`, so the bound to prove is
`card E ≤ x3 * x6` for the exceptional set `E`.  The exceptional set is a subset of the
window `Icc (x5 - x6) x5`, whose cardinality is `x6 + 1`; the hypotheses force
`x5 ≥ 1` (hence `x6 ≥ x5 ^ (1/18 + x1) ≥ 1`), so the count is at most `x6 + 1 ≤ 2 * x6`.
No analytic input is needed.
-/

namespace Conjectures.Cuts.Task1e55dfd5f745c39bcfb21e70_aux

/-- The exceptional set of the statement is contained in the window. -/
lemma exception_subset (x5 x6 : ℕ) :
    {x11 ∈ Finset.Icc (x5 - x6) x5 |
        Even x11 ∧ ¬(0 : ℕ) < {x12 ∈ Finset.range (x11 + (1 : ℕ)) |
          Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card} ⊆ Finset.Icc (x5 - x6) x5 :=
  Finset.filter_subset _ _

/-- Hence its cardinality is at most `x6 + 1`. -/
lemma exception_card_le (x5 x6 : ℕ) (h : x6 ≤ x5) :
    {x11 ∈ Finset.Icc (x5 - x6) x5 |
        Even x11 ∧ ¬(0 : ℕ) < {x12 ∈ Finset.range (x11 + (1 : ℕ)) |
          Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card}.card ≤ x6 + 1 := by
  have hsub := exception_subset x5 x6
  have hcard : (Finset.Icc (x5 - x6) x5).card = x6 + 1 := by
    rw [Nat.card_Icc]
    omega
  calc {x11 ∈ Finset.Icc (x5 - x6) x5 |
          Even x11 ∧ ¬(0 : ℕ) < {x12 ∈ Finset.range (x11 + (1 : ℕ)) |
            Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card}.card
      ≤ (Finset.Icc (x5 - x6) x5).card := Finset.card_le_card hsub
    _ = x6 + 1 := hcard

end Conjectures.Cuts.Task1e55dfd5f745c39bcfb21e70_aux

open Conjectures.Cuts.Task1e55dfd5f745c39bcfb21e70_aux

theorem Conjectures.Cuts.Task1e55dfd5f745c39bcfb21e70 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 x6 : ℕ), x4 ≤ x5 → x6 ≤ x5 → (↑x5 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x6 : ℝ) → (↑x6 : ℝ) < (↑x5 : ℝ) ^ ((7 / 120 : ℝ) + x1) → (↑{x11 ∈ Finset.Icc (x5 - x6) x5 | Even x11 ∧ ¬(0 : ℕ) < {x12 ∈ Finset.range (x11 + (1 : ℕ)) | Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card}.card : ℝ) ≤ x3 * (↑x6 : ℝ) / ((1 : ℝ) + Real.log (↑x5 : ℝ)) ^ (0 : ℕ) := by
  intro x1 hx1
  refine ⟨2, by norm_num, 1, ?_⟩
  intro x5 x6 hx5 hx6 hpow _
  have hx5r : (1 : ℝ) ≤ (x5 : ℝ) := by exact_mod_cast hx5
  have hexp : (0 : ℝ) ≤ (1 / 18 : ℝ) + x1 := by linarith
  have hx6r : (1 : ℝ) ≤ (x6 : ℝ) :=
    le_trans (Real.one_le_rpow hx5r hexp) hpow
  have hcard : ({x11 ∈ Finset.Icc (x5 - x6) x5 |
      Even x11 ∧ ¬(0 : ℕ) < {x12 ∈ Finset.range (x11 + (1 : ℕ)) |
        Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card}.card : ℝ) ≤ (x6 : ℝ) + 1 := by
    exact_mod_cast exception_card_le x5 x6 hx6
  have hpow0 : ((1 : ℝ) + Real.log (↑x5 : ℝ)) ^ (0 : ℕ) = 1 := pow_zero _
  rw [hpow0, div_one]
  linarith
