import ResearchSupport.DeltaGln.FEnergy
/-! Connect the exact variance problem to the same input as the other three tasks. -/
set_option autoImplicit false
open Finset Filter
noncomputable section
namespace GoldbachGL

theorem qlog {n : ℕ} (hn : 2 ≤ n) :
    (Q n:ℝ) * (Real.log n)^6 ≤ 64*n := by
  have hl : (1:ℝ) ≤ (L n:ℝ) := by exact_mod_cast Nat.log_pos (by decide : 1 < 2) hn
  have hc : (Q n:ℝ) * (L n:ℝ)^8 ≤ n := by exact_mod_cast Nat.div_mul_le_self n (L n ^ 8)
  calc
    _ ≤ (Q n:ℝ) * (2*(L n:ℝ))^6 := by
      have := Real.log_natCast_nonneg n
      gcongr
      exact log_upper hn
    _ = 64 * ((Q n:ℝ) * (L n:ℝ)^6) := by ring
    _ ≤ 64 * ((Q n:ℝ) * (L n:ℝ)^8) := by gcongr; norm_num
    _ ≤ _ := by gcongr

theorem diag_sum {n : ℕ} (hg : Good n) :
    (∑ q ∈ Ioc (Q n) (2*Q n), diagonal n q w) ≤
      512 * (n:ℝ) * (Q n:ℝ) / (Real.log n)^4 := by
  have h2 : 2 ≤ n := le_trans (by decide : 2 ≤ 4) hg.four
  have hl := hg.log
  have hc : (Ioc (Q n) (2*Q n)).card = Q n := by rw [Nat.card_Ioc]; omega
  calc
    _ ≤ ∑ _q ∈ Ioc (Q n) (2*Q n), 4 * (2*(Q n:ℝ)) * (Real.log n)^2 := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hpa,hpb⟩ := mem_Ioc.mp hq
      refine (diagonal_bound (show 1 ≤ n by omega) (Nat.zero_lt_of_lt hpa)).trans ?_
      have he : (q:ℝ) ≤ 2*(Q n:ℝ) := by exact_mod_cast hpb
      gcongr
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, hc, le_div_iff₀ (by positivity)]
      calc
        _ = 8 * (Q n:ℝ) * ((Q n:ℝ) * (Real.log n)^6) := by ring
        _ ≤ 8 * (Q n:ℝ) * (64*n) := by
          have := qlog h2
          gcongr
        _ = _ := by ring

theorem variance_pointwise {n : ℕ} (hg : Good n) :
    (∑ q ∈ Ioc (Q n) (2*Q n), energy n q w) ≤
      544 * (n:ℝ) * (Q n:ℝ) / (Real.log n)^4 := by
  have h2 : 2 ≤ n := le_trans (by decide : 2 ≤ 4) hg.four
  have hl := hg.log
  have he : ∀ q ∈ Ioc (Q n) (2*Q n), energy n q w =
      diagonal n q w + 2 * (∑ h ∈ J n, disp w n q h) := by
    intro q hq
    have hp := (mem_Ioc.mp hq).1
    rw [energy_identity w (Nat.zero_lt_of_lt hp), all_reindex h2 hp]
  rw [sum_congr rfl he, sum_add_distrib, ← mul_sum]
  have hb := (le_abs_self _).trans (band hg (Subset.refl (J n)))
  have hlb : 16 * (n:ℝ) * (Q n:ℝ) / (Real.log n)^5 ≤
      16 * (n:ℝ) * (Q n:ℝ) / (Real.log n)^4 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hl (by decide : 4 ≤ 5))
  calc
    _ ≤ 512 * (n:ℝ) * (Q n:ℝ) / (Real.log n)^4 +
           2 * (16 * (n:ℝ) * (Q n:ℝ) / (Real.log n)^4) :=
      add_le_add (diag_sum hg) (mul_le_mul_of_nonneg_left (hb.trans hlb) (by norm_num))
    _ = _ := by ring

theorem variance_of_input (hyp : AnalyticInput) : Parent := by
  obtain ⟨n₀, hh⟩ := eventually_atTop.1 (good_eventually hyp)
  refine ⟨544, by norm_num, n₀, (hh n₀ le_rfl).four, ?_⟩
  intro n hn _
  exact variance_pointwise (hh n hn)

theorem four_tasks : AnalyticInput → TH8009 ∧ TH8007 ∧ TH8008 ∧ Parent :=
  fun H => ⟨prefixes_of_input H, short_of_input H, long_of_input H, variance_of_input H⟩

end GoldbachGL
