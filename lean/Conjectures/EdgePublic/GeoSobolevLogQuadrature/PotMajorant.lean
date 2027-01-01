import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ChartPot
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Spikes
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Count

noncomputable section
namespace GSQ
open MeasureTheory GeoLogCrit Finset Metric

variable {n : ℕ}

def near (x : Fin n → ℂ) (c : ℂ) (s : ℝ) : Finset (Fin n) :=
  univ.filter fun i => dist (x i) c ≤ 2*s

lemma near_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ (a : S 2) (x : Fin n → ℂ),
      CapScale.Opt 0 (chart a (Real.sqrt n) ∘ x) → ∀ (c : ℂ) (s : ℝ), 1 ≤ s →
      ((near x c s).card:ℝ) ≤ D * s^2 := by
  obtain ⟨C, hC, H⟩ := cap_count
  refine ⟨4*C, by positivity, ?_⟩
  intro n hn a x ho c s hs
  have hR : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  rw [show 4*C*s^2 = C*(2*s)^2 by ring]
  refine H hn _ ho (chart a (Real.sqrt n) c) _ (by linarith) _ ?_
  intro i hi
  rw [Function.comp_apply, chart_dist a hR]
  exact (div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
    (b_ge_one _ _) (b_ge_one _ _))).trans (by
      simpa only [dist_eq_norm] using (mem_filter.mp hi).2)

lemma spike_near (x : Fin n → ℂ) {p c : ℂ} {s : ℝ}
    (hp : p ∈ ball c s) (hs : 1 ≤ s) (j : Fin n) :
    spike (p - x j) ≤ ∑ i ∈ near x c s, spike (p - x i) := by
  by_cases h : j ∈ near x c s
  · exact single_le_sum (f := fun i => spike (p - x i)) (fun i _ => spike_nn _) h
  have hlarge : 1 ≤ ‖p - x j‖ := by
    rw [← dist_eq_norm, dist_comm]
    have hh : ¬ dist (x j) c ≤ 2*s := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
    linarith [dist_triangle (x j) p c, mem_ball.mp hp]
  rw [spike_large hlarge]
  exact sum_nonneg fun _ _ => spike_nn _

theorem pot_majorant :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ (a : S 2) (x : Fin n → ℂ),
    CapScale.Opt 0 (chart a (Real.sqrt n) ∘ x) → ∀ K : ℝ, 1 ≤ K →
    ∀ (c : ℂ) (s : ℝ), 1 ≤ s → ∀ p ∈ ball c s, ‖p‖ ≤ (K-1)*Real.sqrt n →
    (∀ i, p ≠ x i) →
    (pot x (Real.sqrt n) (offset x (Real.sqrt n)) p)^2 ≤
      2*(B + Real.log (K*(K+1)))^2 + 8 * ∑ i ∈ near x c s, spike (p - x i) := by
  obtain ⟨B, hB, H⟩ := product_log_bound
  refine ⟨B, hB, ?_⟩
  intro n hn a x ho K hK c s hs p hp hnorm hne
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let R := Real.sqrt n
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hK1 : 1 ≤ K*(K+1) := one_le_mul_of_one_le_of_one_le hK (by linarith)
  have hK0 : 0 < K*(K+1) := zero_lt_one.trans_le hK1
  obtain ⟨j, _, hj⟩ := exists_min_image univ (fun i => ‖p - x i‖) univ_nonempty
  have hj0 := norm_pos_iff.mpr (sub_ne_zero.mpr (hne j))
  have hmin := lt_min zero_lt_one hj0
  have he := H hn _ ho (chart a R p) _ (div_pos hmin hK0)
    ((div_le_self hmin.le hK1).trans (min_le_left _ _)) (fun i =>
      (div_le_div_of_nonneg_right (min_le_min_left 1 (hj i (mem_univ _))) hK0.le).trans
        (chart_lower a hR hK hnorm (x i)))
  rw [Real.log_div hmin.ne' hK0.ne'] at he
  rw [chart_pot x a (zero_lt_one.trans_le hR) hne]
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hh
  apply hh.trans
  nlinarith only [sq_nonneg (B + Real.log (K*(K+1)) + Real.log (min 1 ‖p-x j‖)),
    log_sq_le_spike hj0, spike_near x hp hs j]

end GSQ
