import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2Boundary
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.VortexTheo
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MQ2Theo
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MQ4Lower

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy

/-- Full `MQ1` moving-disc oscillation theorem for `okS` (`C^∞`) minimizers on any `SmoothDom Ω`. -/
lemma mq1_moving_disc_oscillation {Ω : Set ℂ} (hΩ : SmoothDom Ω) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
      ∀ K h : ℕ → ℝ, (∀ n, 1 < K n ∧ 0 < h n) →
        Tendsto K atTop atTop →
        Tendsto (fun n => Real.log (K n) / h n) atTop (nhds 0) →
        Tendsto (fun n => h n / (K n) ^ 2) atTop (nhds 0) →
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ U, hMin Ω (K n) (h n) U →
          let r := 1 / Real.sqrt (h n)
          let L := Real.log (K n * r)
          ∀ z : ℂ, let t := A * r * Real.sqrt L
            Metric.closedBall z t ⊆ Ω →
            let vals := (B U) '' Metric.ball z t
            L - 2 * Real.log L - C ≤ sSup vals - sInf vals ∧
            sSup vals - sInf vals ≤ L + Real.log L / 2 + C := by
  obtain ⟨R_dom, hR_dom⟩ := hΩ.2.2.1.isBounded.subset_closedBall (0 : ℂ)
  let D : ℝ := max 1 (2 * max 0 R_dom)
  have hD_ge1 : 1 ≤ D := le_max_left _ _
  have hΩD : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D := fun x hx y hy => by
    have hx' : ‖x‖ ≤ max 0 R_dom := le_trans (by simpa [Metric.mem_closedBall] using hR_dom hx) (le_max_right _ _)
    have hy' : ‖y‖ ≤ max 0 R_dom := le_trans (by simpa [Metric.mem_closedBall] using hR_dom hy) (le_max_right _ _)
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 2 * max 0 R_dom := by linarith only [hx', hy']
      _ ≤ D := le_max_right _ _
  obtain ⟨K₀_g, C_g, hK0_g, hCg_pos, hmp2⟩ := mp2_grad_bound hΩ one_pos
  obtain ⟨C_r, hCr_pos, hCr⟩ := exists_ramp_deriv_bound
  obtain ⟨A₀, C_lo, hA₀_pos, hClo_pos, hmq4⟩ := mq4_lower hΩ hCg_pos
  let A : ℝ := A₀
  let C_mp1 : ℝ := Real.log (2 * D) / 2 + 8 * C_r ^ 2 + 4 * C_r * C_g + C_g + 1
  have hCmp1_pos : 0 < C_mp1 := by
    have : 0 ≤ Real.log (2 * D) := Real.log_nonneg (by linarith only [hD_ge1])
    dsimp [C_mp1]; positivity
  let C_mq2 : ℝ := 16 * C_r ^ 2 + 14 * C_r * C_g + 4 * C_g + 22
  let C_up : ℝ := Real.log (2 + 2 * A) + C_mq2
  have hCup_pos : 0 < C_up := by
    have : 0 ≤ Real.log (2 + 2 * A) := Real.log_nonneg (by linarith only [hA₀_pos])
    dsimp [C_up, C_mq2]; positivity
  let C : ℝ := max C_lo C_up
  refine ⟨A, C, hA₀_pos, lt_of_lt_of_le hClo_pos (le_max_left _ _), ?_⟩
  intro K h hKh hK_inf hlog_h hh_K2
  let L₀ : ℝ := max 1 (64 / A ^ 2)
  let Q₀ : ℝ := max 4 (Real.exp L₀)
  have hQ₀_pos : 0 < Q₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hev1 : ∀ᶠ n in atTop, max (Real.exp 1) K₀_g ≤ K n := hK_inf.eventually_ge_atTop (max (Real.exp 1) K₀_g)
  have hev2 : ∀ᶠ n in atTop, Real.log (K n) / h n < min (1 / 2) (1 / (4 * C_mp1)) :=
    (tendsto_order.mp hlog_h).2 _ (lt_min (by norm_num) (by positivity))
  have hev3 : ∀ᶠ n in atTop, h n / (K n) ^ 2 < min 1 (1 / Q₀ ^ 2) :=
    (tendsto_order.mp hh_K2).2 _ (lt_min one_pos (by positivity))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hev1.and (hev2.and hev3))
  refine ⟨n₀, fun n hn U hm => ?_⟩
  obtain ⟨hK_max, hlh_lt, hhK_lt⟩ := hn₀ n hn
  have hK_exp : Real.exp 1 ≤ K n := (le_max_left _ _).trans hK_max
  have hK_K0 : K₀_g ≤ K n := (le_max_right _ _).trans hK_max
  obtain ⟨hK1, hh_pos⟩ := hKh n
  have hK_ge1 : 1 ≤ K n := hK1.le
  have hK_pos : 0 < K n := by linarith only [hK1]
  have hlogK_ge1 : 1 ≤ Real.log (K n) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hK_exp
  have hh_ge2 : 2 ≤ h n := by
    have h1 : Real.log (K n) / h n < 1 / 2 := lt_of_lt_of_le hlh_lt (min_le_left _ _)
    have h2 : 2 * Real.log (K n) < h n := by
      have := (div_lt_iff₀ hh_pos).mp h1; linarith only [this]
    linarith only [h2, hlogK_ge1]
  have hCmp1_le : Real.log (K n) / 2 + C_mp1 ≤ h n / 2 := by
    have h1 : Real.log (K n) / h n < 1 / 2 := lt_of_lt_of_le hlh_lt (min_le_left _ _)
    have h2 : Real.log (K n) / h n < 1 / (4 * C_mp1) := lt_of_lt_of_le hlh_lt (min_le_right _ _)
    have h3 : Real.log (K n) < h n / 2 := by
      have := (div_lt_iff₀ hh_pos).mp h1; linarith only [this]
    have h4 : 4 * C_mp1 * Real.log (K n) < h n := by
      have ht := mul_lt_mul_of_pos_left ((div_lt_iff₀ hh_pos).mp h2) (by positivity : 0 < 4 * C_mp1)
      field_simp [hCmp1_pos.ne'] at ht; linarith only [ht]
    have h5 : C_mp1 < h n / 4 := by nlinarith only [h4, hlogK_ge1, hCmp1_pos]
    linarith only [h3, h5]
  have hh_le_K2 : h n ≤ 1 * (K n) ^ 2 := by
    have h1 : h n / (K n) ^ 2 < 1 := lt_of_lt_of_le hhK_lt (min_le_left _ _)
    exact ((div_lt_iff₀ (pow_pos hK_pos 2)).mp h1).le
  have hgrad := hmp2 hK_K0 hh_pos hh_le_K2 hm
  have hmp1 := mp1_pointwise hΩ hD_ge1 hΩD hCg_pos hCr_pos hCr hK_ge1 hm hgrad
  have hBbd : ∀ w ∈ closure Ω, h n / 2 ≤ B U w ∧ B U w ≤ 2 * h n := fun w hw => by
    have hb := abs_le.mp (hmp1 w hw)
    have hc : Real.log (K n) / 2 + (Real.log (2 * D) / 2 + 8 * C_r ^ 2 + 4 * C_r * C_g + C_g + 1) ≤ h n / 2 := hCmp1_le
    exact ⟨by linarith only [hb.1, hc], by linarith only [hb.2, hc, hh_pos]⟩
  intro r L z t hball vals
  have hr_pos : 0 < r := div_pos one_pos (Real.sqrt_pos.mpr hh_pos)
  have hr_le1 : r ≤ 1 := by
    dsimp [r]; rw [div_le_one (Real.sqrt_pos.mpr hh_pos)]
    exact (Real.sqrt_le_sqrt (by linarith only [hh_ge2] : (1 : ℝ) ≤ h n)).trans_eq' (by simp)
  have hh_eq_r : h n = 1 / r ^ 2 := by
    dsimp [r]; rw [div_pow, one_pow, Real.sq_sqrt hh_pos.le, one_div_one_div]
  have hQ_ge : Q₀ ≤ K n * r := by
    have h1 : h n / (K n) ^ 2 < 1 / Q₀ ^ 2 := lt_of_lt_of_le hhK_lt (min_le_right _ _)
    have h2 : Q₀ ^ 2 * h n ≤ (K n) ^ 2 := by
      have := (div_lt_iff₀ (pow_pos hK_pos 2)).mp h1
      have := mul_le_mul_of_nonneg_left this.le (sq_nonneg Q₀)
      field_simp [hQ₀_pos.ne'] at this; linarith only [this]
    have h3 : Q₀ ^ 2 ≤ (K n * r) ^ 2 := by
      dsimp [r]; rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hh_pos.le, one_div, le_mul_inv_iff₀ hh_pos]
      exact h2
    nlinarith only [h3, hQ₀_pos, mul_pos hK_pos hr_pos]
  have hQ_ge4 : 4 ≤ K n * r := (le_max_left _ _).trans hQ_ge
  have hL_ge : L₀ ≤ L := by
    rw [show L = Real.log (K n * r) from rfl, ← Real.log_exp L₀]
    exact Real.log_le_log (Real.exp_pos L₀) ((le_max_right _ _).trans hQ_ge)
  have hL_ge1 : 1 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < L := by linarith only [hL_ge1]
  have h8r : 8 * r ≤ t := by
    have hsq : 64 ≤ A ^ 2 * L := by
      have h1 : 64 / A ^ 2 ≤ L := (le_max_right _ _).trans hL_ge
      have := (div_le_iff₀ (pow_pos hA₀_pos 2)).mp h1; linarith only [this]
    have h8 : 8 ≤ A * Real.sqrt L := by
      have : 8 ^ 2 ≤ (A * Real.sqrt L) ^ 2 := by rw [mul_pow, Real.sq_sqrt hL_pos.le]; linarith only [hsq]
      nlinarith only [this, mul_nonneg hA₀_pos.le (Real.sqrt_nonneg L)]
    dsimp [t]; nlinarith only [h8, hr_pos]
  have ht_pos : 0 < t := by linarith only [hr_pos, h8r]
  constructor
  · have hlo := hmq4 (A := A) le_rfl hK_ge1 hh_pos hr_pos hr_le1 rfl hQ_ge4 hL_ge1 h8r hm hball hgrad hBbd hh_eq_r
    exact (by linarith only [le_max_left C_lo C_up] : L - 2 * Real.log L - C ≤ L - 2 * Real.log L - C_lo).trans hlo
  · have hmq2 := mq2_pair_diff hΩ hCg_pos hCr_pos hCr hK_ge1 hm hgrad
    have hvals_ne : vals.Nonempty := ⟨B U z, z, Metric.mem_ball_self ht_pos, rfl⟩
    have hpair : ∀ x ∈ Metric.ball z t, ∀ y ∈ Metric.ball z t,
        B U x - B U y ≤ L + Real.log L / 2 + C_up := fun x hx y hy => by
      have hxy : ‖x - y‖ ≤ 2 * t := by
        have hx' : ‖x - z‖ < t := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have hy' : ‖y - z‖ < t := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        calc ‖x - y‖ = ‖(x - z) - (y - z)‖ := by congr 1; ring
          _ ≤ ‖x - z‖ + ‖y - z‖ := norm_sub_le _ _
          _ ≤ 2 * t := by linarith only [hx', hy']
      have harg : 2 + K n * ‖x - y‖ ≤ (2 + 2 * A) * (K n * r) * Real.sqrt L := by
        have h1 : K n * ‖x - y‖ ≤ 2 * A * (K n * r) * Real.sqrt L := by
          have := mul_le_mul_of_nonneg_left hxy hK_pos.le
          exact this.trans_eq (by dsimp [t]; ring)
        have h2 : 1 ≤ (K n * r) * Real.sqrt L := by
          have : 1 ≤ Real.sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL_ge1
          nlinarith only [hQ_ge4, this]
        nlinarith only [h1, h2]
      have hlog : Real.log (2 + K n * ‖x - y‖) ≤ L + Real.log L / 2 + Real.log (2 + 2 * A) := by
        have h1 := Real.log_le_log (by positivity) harg
        rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr hL_pos).ne',
            Real.log_mul (by positivity) (by linarith only [hQ_ge4] : K n * r ≠ 0),
            Real.log_sqrt hL_pos.le] at h1
        exact h1.trans_eq (by ring)
      have hb := (abs_le.mp (hmq2 x (subset_closure (hball (Metric.ball_subset_closedBall hx)))
        y (subset_closure (hball (Metric.ball_subset_closedBall hy))))).2
      dsimp [C_up]; linarith only [hb, hlog]
    have hsup_le : ∀ y ∈ Metric.ball z t, sSup vals ≤ B U y + (L + Real.log L / 2 + C_up) := fun y hy =>
      csSup_le hvals_ne fun _ ⟨x, hx, hxw⟩ => by rw [← hxw]; linarith only [hpair x hx y hy]
    have hinf_ge : sSup vals - (L + Real.log L / 2 + C_up) ≤ sInf vals :=
      le_csInf hvals_ne fun _ ⟨y, hy, hyw⟩ => by rw [← hyw]; linarith only [hsup_le y hy]
    have hC_ge : C_up ≤ C := le_max_right _ _
    linarith only [hinf_ge, hC_ge]

end GeoMovingDisc
