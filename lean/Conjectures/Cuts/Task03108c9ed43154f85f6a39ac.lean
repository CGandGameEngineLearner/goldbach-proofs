import Mathlib

/-!
Cut L-goldbach-cut-03108c9ed43154f85f6a39ac (elementary transfer).

For `x > exp 100` we have `L = log x > 100 > 0`.  Since `⌈x⌉₊ ≤ ⌊x⌋₊ + 1` and every
summand `1 / p` is nonnegative, the sum over `p < ⌈x⌉` is at most the sum over
`p ≤ ⌊x⌋`.  For the error term we divide out one factor `1 / L`:
`1 / (20 L ^ 3) + 3 / (16 L ^ 4) = (1 / L) * (1 / (20 L ^ 2) + 3 / (16 L ^ 3))`,
and `L > 100` gives `1 / (20 L ^ 2) ≤ 5e-6`, `3 / (16 L ^ 3) ≤ 1.875e-7`, whose sum
`5.1875e-6 ≤ 6836e-9 = 6.836e-6`.
-/

namespace Conjectures.Cuts.Task03108c9ed43154f85f6a39ac_aux

/-- The Axler error is bounded by the constant `6836e-9 / log x` once `log x > 100`. -/
lemma axler_le {L : ℝ} (hL : (100 : ℝ) < L) :
    (1 : ℝ) / ((20 : ℝ) * L ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * L ^ (4 : ℕ)) ≤
      6836e-9 / L := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hL2 : (100 : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith
  have hL3 : (100 : ℝ) ^ 3 ≤ L ^ 3 := by nlinarith
  have hA : (1 : ℝ) / ((20 : ℝ) * L ^ 2) ≤ (1 : ℝ) / ((20 : ℝ) * (100 : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_left (by norm_num)
    · positivity
    · nlinarith
  have hB : (3 : ℝ) / ((16 : ℝ) * L ^ 3) ≤ (3 : ℝ) / ((16 : ℝ) * (100 : ℝ) ^ 3) := by
    apply div_le_div_of_nonneg_left (by norm_num)
    · positivity
    · nlinarith
  have hfac : (1 : ℝ) / ((20 : ℝ) * L ^ 2) + (3 : ℝ) / ((16 : ℝ) * L ^ 3) ≤ 6836e-9 := by
    have hnum : (1 : ℝ) / ((20 : ℝ) * (100 : ℝ) ^ 2) +
        (3 : ℝ) / ((16 : ℝ) * (100 : ℝ) ^ 3) ≤ 6836e-9 := by norm_num
    linarith
  have hident : (1 : ℝ) / ((20 : ℝ) * L ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * L ^ (4 : ℕ)) =
      (1 / L) * ((1 : ℝ) / ((20 : ℝ) * L ^ 2) + (3 : ℝ) / ((16 : ℝ) * L ^ 3)) := by
    field_simp
  have hstep : (1 / L) * ((1 : ℝ) / ((20 : ℝ) * L ^ 2) + (3 : ℝ) / ((16 : ℝ) * L ^ 3)) ≤
      (1 / L) * (6836e-9 : ℝ) :=
    mul_le_mul_of_nonneg_left hfac (by positivity)
  have hrhs : (1 / L) * (6836e-9 : ℝ) = 6836e-9 / L := by ring
  linarith

/-- Passing from `p < ⌈x⌉` to `p ≤ ⌊x⌋` can only add nonnegative terms. -/
lemma sum_le {x : ℝ} :
    ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ Finset.range (⌊x⌋₊ + (1 : ℕ)) with Nat.Prime p, (1 : ℝ) / (p : ℝ) := by
  have hsub : (Finset.range ⌈x⌉₊).filter Nat.Prime ⊆
      (Finset.range (⌊x⌋₊ + (1 : ℕ))).filter Nat.Prime := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact ⟨lt_of_lt_of_le hn.1 (Nat.ceil_le_floor_add_one x), hn.2⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => div_nonneg zero_le_one (Nat.cast_nonneg n))

end Conjectures.Cuts.Task03108c9ed43154f85f6a39ac_aux

theorem Conjectures.Cuts.Task03108c9ed43154f85f6a39ac :
    ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 →
      ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / ↑x3 +
          ((1 : ℝ) / ((20 : ℝ) * Real.log x1 ^ (3 : ℕ)) +
            (3 : ℝ) / ((16 : ℝ) * Real.log x1 ^ (4 : ℕ))) ≤
        ∑ x3 ∈ Finset.range (⌊x1⌋₊ + (1 : ℕ)) with Nat.Prime x3, (1 : ℝ) / ↑x3 +
          6836e-9 / Real.log x1 := by
  intro x1 hx
  have hL : (100 : ℝ) < Real.log x1 := by
    have h := Real.log_lt_log (Real.exp_pos (100 : ℝ)) hx
    rwa [Real.log_exp] at h
  have herr := Conjectures.Cuts.Task03108c9ed43154f85f6a39ac_aux.axler_le hL
  have hsum := Conjectures.Cuts.Task03108c9ed43154f85f6a39ac_aux.sum_le (x := x1)
  linarith
