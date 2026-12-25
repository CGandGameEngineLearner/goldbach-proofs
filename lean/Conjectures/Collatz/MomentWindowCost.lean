import Mathlib

open Finset

theorem Conjectures.Collatz.MomentWindowCost : (by
  classical
  exact ∀ (C v : ℕ → ℝ) (a : ℝ), C 0 = 1 → Monotone C → (∀ s j, C (s + j) ≤ C s * C j) →
      0 ≤ a → a < 1 → (∀ s, 0 ≤ v s ∧ v s ≤ 1) →
      (∀ s, v (s + 1) ≤ a * v s + Real.sqrt (Real.sqrt ((C (s + 1) - C s) / C (s + 1)))) →
      ∀ u N : ℕ, (1 - a) * (∑ j ∈ Finset.range N, v (u + j + 1)) ≤
        a + Real.sqrt (Real.sqrt ((N : ℝ) ^ 3 * Real.log (C N)))) := by
  intro C v a h0 mono sub ha _ hv recu u N
  let f := fun i => (C (u+i+1)-C (u+i)) / C (u+i+1)
  have pos (s) : 0 < C s := lt_of_lt_of_le (by rw [h0]; norm_num) (mono (Nat.zero_le s))
  have nn (i) : 0 ≤ f i := div_nonneg (sub_nonneg.mpr (mono (Nat.le_succ _))) (pos _).le
  have budget : ∑ i ∈ range N, f i ≤ Real.log (C N) := by
    refine le_trans (b := ∑ i ∈ range N, (Real.log (C (u+(i+1))) - Real.log (C (u+i)))) ?_ ?_
    · apply sum_le_sum
      intro i _
      have b := Real.log_le_sub_one_of_pos (div_pos (pos (u+i)) (pos (u+i+1)))
      rw [Real.log_div (pos _).ne' (pos _).ne'] at b
      dsimp [f]
      rw [← Nat.add_assoc,sub_div,div_self (pos _).ne']
      linarith
    · rw [sum_range_sub (fun i => Real.log (C (u+i))),Nat.add_zero]
      have h := Real.log_le_log (pos _) (sub u N)
      rw [Real.log_mul (pos _).ne' (pos _).ne'] at h
      linarith
  have cs (g : ℕ → ℝ) (h : ∀ i, 0 ≤ g i) :
      (∑ i ∈ range N, Real.sqrt (g i))^2 ≤ N * (∑ i ∈ range N, g i) := by
    simpa [Real.sq_sqrt (h _)] using
      sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1 : ℝ)) (fun i => Real.sqrt (g i))
  have cost : (∑ i ∈ range N, Real.sqrt (Real.sqrt (f i))) ≤
      Real.sqrt (Real.sqrt ((N : ℝ)^3 * Real.log (C N))) := by
    apply Real.le_sqrt_of_sq_le
    refine le_trans (cs (fun i => Real.sqrt (f i)) (fun _ => Real.sqrt_nonneg _)) ?_
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, pow_succ (N : ℝ) 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((cs f nn).trans
      (mul_le_mul_of_nonneg_left budget (by positivity))) (sq_nonneg _)
  have b := sum_le_sum (s := range N) (fun i _ => recu (u+i))
  rw [sum_add_distrib,←mul_sum] at b
  have tel := sum_range_sub (fun i => v (u+i)) N
  simp only [← Nat.add_assoc, add_zero, sum_sub_distrib] at tel
  dsimp [f] at cost
  have h := mul_le_mul_of_nonneg_left (show (∑ i ∈ range N, v (u+i)) ≤
    (∑ i ∈ range N, v (u+i+1))+1 by linarith [(hv u).2,(hv (u+N)).1]) ha
  linarith
