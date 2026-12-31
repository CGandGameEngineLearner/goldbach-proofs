import ResearchSupport.DeltaGln.DeltaVariance

/-! Consequences of the existing input, with no strengthening of its range. -/
set_option autoImplicit false
open Finset Filter Asymptotics
open scoped Topology
noncomputable section
namespace GoldbachGL.Variance

theorem asymptotic_of_ratio {A : ℕ → ℕ}
    (h : Tendsto (fun n => V n (A n) / ((A n:ℝ)^2 * Real.log n)) atTop (𝓝 (3/2))) :
    (fun n => V n (A n)) ~[atTop] (fun n => (3/2:ℝ) * (A n:ℝ)^2 * Real.log n) := by
  apply isEquivalent_of_tendsto_one
  have hlim := h.div_const (3/2)
  rw [div_self (by norm_num : (3/2:ℝ) ≠ 0)] at hlim
  refine hlim.congr fun n => ?_
  simp only [Pi.div_apply, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The same prefix input works for every larger block A with A = o(n). -/
theorem variance_larger_blocks (hin : AnalyticInput) {A : ℕ → ℕ}
    (ha : ∀ᶠ n in atTop, Q n ≤ A n)
    (hs : (fun n => (A n:ℝ)) =o[atTop] (fun n => (n:ℝ))) :
    (fun n => V n (A n)) ~[atTop] (fun n => (3/2:ℝ) * (A n:ℝ)^2 * Real.log n) := by
  have hlarge : Tendsto (fun n => (A n:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (cutoff_large hin)
    filter_upwards [ha] with n hn
    exact_mod_cast hn
  apply asymptotic_of_ratio
  refine ratio_of_prefix (H := fun n => L n ^ 8) (B := fun n _ => cap n)
    hlarge hs.tendsto_div_nhds_zero ?_ ?_
  · refine squeeze_zero' ?_ ?_ (budget_over_cutoff hin)
    · filter_upwards [good_eventually hin] with n hg
      have hl := hg.log
      exact div_nonneg (sum_nonneg fun _ _ => by unfold cap; positivity) (by positivity)
    · filter_upwards [good_eventually hin, ha] with n hg hn
      have hc : (Icc 1 (L n ^ 8)).card = L n ^ 8 := by rw [Nat.card_Icc]; omega
      rw [sum_const, hc, nsmul_eq_mul, Nat.cast_pow]
      have hq := hg.cut
      apply div_le_div_of_nonneg_left (by unfold cap; positivity) (by positivity)
      exact (show (Q n:ℝ) ≤ A n by exact_mod_cast hn).trans
        (le_mul_of_one_le_right (by positivity) hg.log)
  · filter_upwards [good_eventually hin, ha] with n hg hn
    have hn' := hg.four
    exact ⟨moduli (by omega) (by omega : Q n < A n + 1),
      fun _ _ => by unfold cap; positivity, hg.pref⟩

/-- The logarithmic saving from the asymptotic, on the precise original block. -/
theorem variance_log_seven (hin : AnalyticInput) :
    ∀ᶠ n in atTop, V n (Q n) ≤ 512 * (n:ℝ) * (Q n:ℝ) / Real.log n ^ 7 := by
  filter_upwards [good_eventually hin, (variance_ratio hin).eventually
    (gt_mem_nhds (by norm_num : (3/2:ℝ) < 2))] with n hg hh
  have hn := hg.four
  have hl := hg.log
  have hq := hg.cut
  have hcut : (Q n : ℝ) * (L n : ℝ)^8 ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n (L n ^ 8)
  have hb : (Q n:ℝ) * Real.log n ^ 8 ≤ 256 * n := by
    calc
      _ ≤ (Q n:ℝ) * (2 * (L n:ℝ))^8 := by
        gcongr
        exact log_upper (by omega)
      _ = 256 * ((Q n:ℝ) * (L n:ℝ)^8) := by ring
      _ ≤ _ := by gcongr
  have hu := (div_le_iff₀ (by positivity : 0 < (Q n:ℝ)^2 * Real.log n)).mp hh.le
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2 * ((Q n:ℝ)^2 * Real.log n) * Real.log n ^ 7 :=
      mul_le_mul_of_nonneg_right hu (by positivity)
    _ = 2 * Q n * ((Q n:ℝ) * Real.log n ^ 8) := by ring
    _ ≤ 2 * (Q n:ℝ) * (256 * n) := by gcongr
    _ = _ := by ring

/-- The asymptotic with the same indexing, endpoints and denominator as Parent. -/
theorem variance_expanded (hin : AnalyticInput) :
    (fun n : ℕ =>
      let a := n / (Nat.log 2 n)^8
      let F := fun q r : ℕ => (range (n+1)).filter (fun k => k % q = r)
      ∑ q ∈ Ioc a (2*a), ∑ r ∈ range q, (∑ k ∈ F q r, w k)^2 / ((F q r).card : ℝ))
      ~[atTop] (fun n : ℕ => (3/2:ℝ) * ((n / (Nat.log 2 n)^8 : ℕ) : ℝ)^2 * Real.log n) :=
  variance_asymptotic hin

end GoldbachGL.Variance
