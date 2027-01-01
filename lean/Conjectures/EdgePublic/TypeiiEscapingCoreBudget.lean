import Mathlib

theorem Conjectures.EdgePublic.TypeiiEscapingCoreBudget : (by
  classical
  exact (∀ (n : ℕ → ℕ) (r b a m e : ℕ → ℝ) (c : ℝ), 0 < c →
  Filter.Tendsto n Filter.atTop Filter.atTop →
  (∀ j, (n j : ℝ)-1/2-r j-b j ≤ a j) →
  (∀ j, c * a j ≤ m j + e j) →
  Filter.Tendsto (fun j => r j / n j) Filter.atTop (nhds 0) →
  Filter.Tendsto (fun j => b j / n j) Filter.atTop (nhds 0) →
  Filter.Tendsto (fun j => m j / n j) Filter.atTop (nhds 0) →
  Filter.Tendsto (fun j => e j / n j) Filter.atTop (nhds 0) → False)) := by
  classical
  intro n r b a m e c hc hn hlo hhi hr hb hm he
  have h : ∀ᶠ j : ℕ in Filter.atTop, False := by
    filter_upwards [hn.eventually (Filter.eventually_ge_atTop 2),
      hr.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)),
      hb.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)),
      hm.eventually (gt_mem_nhds (show (0:ℝ) < c/8 by positivity)),
      he.eventually (gt_mem_nhds (show (0:ℝ) < c/8 by positivity))] with j hj hjr hjb hjm hje
    have h2 : (2:ℝ) ≤ n j := by exact_mod_cast hj
    have hp : (0:ℝ) < n j := by linarith
    have hv : (n j:ℝ) / 2 ≤ a j := by
      linarith only [h2, (div_lt_iff₀ hp).mp hjr, (div_lt_iff₀ hp).mp hjb, hlo j]
    linarith only [mul_le_mul_of_nonneg_left hv hc.le, hhi j, (div_lt_iff₀ hp).mp hjm,
      (div_lt_iff₀ hp).mp hje, mul_pos hc hp]
  exact h.exists.choose_spec