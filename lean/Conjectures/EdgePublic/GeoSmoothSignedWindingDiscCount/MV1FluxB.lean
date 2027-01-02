import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1FluxA

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators

namespace GeoMV1

open GeoFreeBdy

private lemma mv1_tan_sub {ρ : ℝ} (hρ : 0 < ρ) (F : ℝ → ℝ) (θq : ℝ) (hFc : ContinuousOn F (Set.Icc (-ρ) ρ)) :
    ∫ θ in (θq - Real.pi / 4)..(θq + Real.pi / 4),
      (ρ / Real.cos (θ - θq) ^ 2) * F (ρ * Real.tan (θ - θq)) =
    ∫ u in (-ρ)..ρ, F u := by
  have hder : ∀ θ ∈ Set.uIcc (θq - Real.pi / 4) (θq + Real.pi / 4),
      HasDerivAt (fun s => ρ * Real.tan (s - θq)) (ρ / Real.cos (θ - θq) ^ 2) θ := fun θ hθ => by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcn : Real.cos (θ - θq) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne'
    have ht := (Real.hasDerivAt_tan hcn).comp θ ((hasDerivAt_id θ).sub_const θq)
    exact (ht.const_mul ρ).congr_deriv (by ring)
  let F_ext : ℝ → ℝ := fun u => F (max (-ρ) (min ρ u))
  have hFext_c : Continuous F_ext :=
    hFc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun u =>
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hres := intervalIntegral.integral_comp_mul_deriv hder
    (fun θ hθ => by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcn : Real.cos (θ - θq) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne'
      exact (continuousAt_const.div ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow 2).continuousAt
        (pow_ne_zero 2 hcn)).continuousWithinAt)
    hFext_c
  rw [show ρ * Real.tan (θq - Real.pi / 4 - θq) = -ρ by
        rw [show θq - Real.pi / 4 - θq = -Real.pi / 4 by ring, neg_div, Real.tan_neg, Real.tan_pi_div_four]; ring,
      show ρ * Real.tan (θq + Real.pi / 4 - θq) = ρ by
        rw [show θq + Real.pi / 4 - θq = Real.pi / 4 by ring, Real.tan_pi_div_four]; ring] at hres
  have hlhs : ∫ θ in (θq - Real.pi / 4)..(θq + Real.pi / 4),
        (ρ / Real.cos (θ - θq) ^ 2) * F (ρ * Real.tan (θ - θq)) =
      ∫ θ in (θq - Real.pi / 4)..(θq + Real.pi / 4),
        F_ext (ρ * Real.tan (θ - θq)) * (ρ / Real.cos (θ - θq) ^ 2) :=
    intervalIntegral.integral_congr fun θ hθ => by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have htan_le : |Real.tan (θ - θq)| ≤ 1 := by
        rw [abs_le]; constructor
        · rw [← Real.tan_pi_div_four, ← Real.tan_neg]
          exact Real.strictMonoOn_tan.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
            (by linarith [hθ.1])
        · rw [← Real.tan_pi_div_four]
          exact Real.strictMonoOn_tan.monotoneOn
            ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            (by linarith [hθ.2])
      have hm : ρ * Real.tan (θ - θq) ∈ Set.Icc (-ρ) ρ := by
        have := abs_le.mp htan_le; exact ⟨by nlinarith, by nlinarith⟩
      rw [show F_ext (ρ * Real.tan (θ - θq)) = F (ρ * Real.tan (θ - θq)) by
        dsimp [F_ext]; rw [min_eq_right hm.2, max_eq_right hm.1], mul_comm]
  have hrhs : ∫ u in (-ρ)..ρ, F_ext u = ∫ u in (-ρ)..ρ, F u :=
    intervalIntegral.integral_congr fun u hu => by
      rw [Set.uIcc_of_le (by linarith : -ρ ≤ ρ)] at hu
      dsimp [F_ext]; rw [min_eq_right hu.2, max_eq_right hu.1]
  exact hlhs.trans (hres.trans hrhs)

private lemma mv1_quad_green {W : Field} (hW : okS W) (z₀ : ℂ) {t ρ : ℝ}
    (ht : 0 < t) (htρ : t < ρ)
    (hnz : ∀ w : ℂ, |w.re - z₀.re| ≤ ρ → |w.im - z₀.im| ≤ ρ → w ≠ z₀ → W.1 w ≠ 0)
    (q : Fin 4) :
    let Φ : ℝ → ℝ → ℂ := fun r θ => z₀ + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    let ωr : ℝ → ℝ → ℝ := fun r θ => Real.cos θ * formX W (Φ r θ) + Real.sin θ * formY W (Φ r θ)
    let ωt : ℝ → ℝ → ℝ := fun r θ => -r * Real.sin θ * formX W (Φ r θ) + r * Real.cos θ * formY W (Φ r θ)
    let α := (q.val : ℝ) * (Real.pi / 2) - Real.pi / 4
    let β := (q.val : ℝ) * (Real.pi / 2) + Real.pi / 4
    let g : ℝ → ℝ := fun θ => ρ / Real.cos (θ - (q.val : ℝ) * (Real.pi / 2))
    (∫ θ in α..β, (ωt (g θ) θ + deriv g θ * ωr (g θ) θ)) -
    (∫ θ in α..β, ωt t θ) -
    (∫ r in t..g β, ωr r β) +
    (∫ r in t..g α, ωr r α) =
    -∫ θ in α..β, ∫ r in t..g θ, r * B W (Φ r θ) := by
  intro Φ ωr ωt α β g
  have hΦ_eq : ∀ r θ, Φ r θ = z₀ + (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := fun r θ => by
    dsimp [Φ]; rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hΦ_re : ∀ r θ, (Φ r θ).re = z₀.re + r * Real.cos θ := fun r θ => by
    rw [hΦ_eq]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
  have hΦ_im : ∀ r θ, (Φ r θ).im = z₀.im + r * Real.sin θ := fun r θ => by
    rw [hΦ_eq]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]
  set V : Set ℂ := {w : ℂ | W.1 w ≠ 0}
  have hVo : IsOpen V := hW.1.continuous.isOpen_preimage {0}ᶜ isOpen_compl_singleton
  have hωx_V : ∀ z ∈ V, ContDiffAt ℝ sm (formX W) z := fun z hz => (form_contDiffAt hW hz).1
  have hωy_V : ∀ z ∈ V, ContDiffAt ℝ sm (formY W) z := fun z hz => (form_contDiffAt hW hz).2
  have hcos_pos : ∀ θ ∈ Set.Icc α β, Real.sqrt 2 / 2 ≤ Real.cos (θ - (q.val : ℝ) * (Real.pi / 2)) := by
    intro θ hθ
    dsimp only [α, β] at hθ
    have h1 : |θ - (q.val : ℝ) * (Real.pi / 2)| ≤ Real.pi / 4 :=
      abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [← Real.cos_abs, ← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h1
  let θq : ℝ := (q.val : ℝ) * (Real.pi / 2)
  let χ : ContDiffBump (0 : ℝ) := ⟨Real.pi / 4, Real.pi / 3, by positivity, by linarith [Real.pi_pos]⟩
  let g_ext : ℝ → ℝ := fun θ => t + χ (θ - θq) * (ρ / Real.cos (θ - θq) - t)
  have hge_eq : ∀ θ ∈ Set.Icc α β, g_ext θ = g θ := fun θ hθ => by
    have hm : θ - θq ∈ Metric.closedBall (0 : ℝ) χ.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    simp [g_ext, χ.one_of_mem_closedBall hm, g, θq]
  have hge_cd : ContDiff ℝ 1 g_ext := by
    rw [contDiff_iff_contDiffAt]; intro θ
    by_cases hlt : |θ - θq| < Real.pi / 2
    · have hcn : Real.cos (θ - θq) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩).ne'
      have h1 : ContDiffAt ℝ 1 (fun s : ℝ => χ (s - θq)) θ :=
        ((χ.contDiff (n := 1)).comp (contDiff_id.sub contDiff_const)).contDiffAt
      have h2 : ContDiffAt ℝ 1 (fun s : ℝ => ρ / Real.cos (s - θq) - t) θ :=
        (contDiffAt_const.div (Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).contDiffAt hcn).sub
          contDiffAt_const
      exact contDiffAt_const.add (h1.mul h2)
    · push Not at hlt
      have hfar : ∀ᶠ s in 𝓝 θ, s ∉ tsupport (fun y => χ (y - θq)) := by
        have ho : IsOpen {s : ℝ | Real.pi / 3 < |s - θq|} :=
          isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
        have hmem : θ ∈ {s : ℝ | Real.pi / 3 < |s - θq|} := by
          show Real.pi / 3 < |θ - θq|; linarith [Real.pi_pos]
        refine Filter.mem_of_superset (ho.mem_nhds hmem) fun s hs hts => ?_
        have hdist : χ.rOut < dist (s - θq) 0 := by
          rw [Real.dist_eq, sub_zero]; exact hs
        have hts' : s - θq ∈ tsupport χ :=
          tsupport_comp_subset_preimage χ (continuous_id.sub continuous_const) hts
        rw [χ.tsupport_eq] at hts'
        linarith [Metric.mem_closedBall.mp hts']
      exact (contDiffAt_const (c := t)).congr_of_eventuallyEq <| hfar.mono fun s hs => by
        have : χ (s - θq) = 0 := image_eq_zero_of_notMem_tsupport (f := fun y : ℝ => χ (y - θq)) hs
        simp [g_ext, this]
  have hge_lo : ∀ θ ∈ Set.Icc α β, t ≤ g_ext θ := fun θ hθ => by
    rw [hge_eq θ hθ]
    dsimp [g]; rw [le_div_iff₀ (lt_of_lt_of_le (by positivity) (hcos_pos θ hθ))]
    nlinarith [Real.cos_le_one (θ - θq)]
  have hVsub : ∀ θ ∈ Set.Icc α β, ∀ r ∈ Set.Icc t (g_ext θ), Φ r θ ∈ V := fun θ hθ r hr => by
    rw [hge_eq θ hθ] at hr
    refine hnz (Φ r θ) ?_ ?_ (fun heq => by
      have hn : ‖Φ r θ - z₀‖ = r := by
        rw [show Φ r θ - z₀ = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by dsimp [Φ]; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hr.1]),
            Complex.norm_exp_I_mul_ofReal, mul_one]
      rw [heq, sub_self, norm_zero] at hn; linarith [hr.1])
    · rw [hΦ_re, add_sub_cancel_left, abs_mul, abs_of_pos (by linarith [hr.1])]
      have hs_le_c : ∀ s : ℝ, |s| ≤ Real.pi / 4 → |Real.sin s| ≤ Real.cos s := fun s hs => by
        rw [abs_le] at hs
        have hc : Real.sqrt 2 / 2 ≤ Real.cos s := by
          rw [← Real.cos_abs, ← Real.cos_pi_div_four]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (abs_le.mpr hs)
        rw [abs_le]; constructor
        · have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
            (show -(Real.pi / 4) ≤ s from hs.1)
          have hval : Real.sin (-(Real.pi / 4)) = -Real.sqrt 2 / 2 := by rw [Real.sin_neg, Real.sin_pi_div_four]; ring
          linarith
        · have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
            (show s ≤ Real.pi / 4 from hs.2)
          rw [Real.sin_pi_div_four] at h1; linarith
      have ha : -(Real.pi / 4) ≤ θ - θq ∧ θ - θq ≤ Real.pi / 4 := by
        dsimp only [α, β] at hθ; dsimp only [θq]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hcos_le : |Real.cos θ| ≤ Real.cos (θ - θq) := by
        have hq_cases : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 ∨ q.val = 3 := by omega
        rcases hq_cases with hq | hq | hq | hq
        · have hθq0 : θq = 0 := by simp [θq, hq]
          rw [hθq0, sub_zero] at ha ⊢; rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
        · have hθq1 : θq = Real.pi / 2 := by simp [θq, hq]
          conv_lhs => rw [show θ = (θ - θq) + Real.pi / 2 by linarith]
          rw [Real.cos_add_pi_div_two, abs_neg]
          exact hs_le_c (θ - θq) (abs_le.mpr ha)
        · have hθq2 : θq = Real.pi := by simp [θq, hq]; ring
          conv_lhs => rw [show θ = (θ - θq) + Real.pi by linarith]
          rw [Real.cos_add_pi, abs_neg]
          rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
        · have hθq3 : θq = Real.pi / 2 + Real.pi := by simp [θq, hq]; ring
          conv_lhs => rw [show θ = (θ - θq) + Real.pi / 2 + Real.pi by linarith]
          rw [Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]
          exact hs_le_c (θ - θq) (abs_le.mpr ha)
      have hgr := hr.2; dsimp [g] at hgr
      rw [le_div_iff₀ (lt_of_lt_of_le (by positivity) (hcos_pos θ hθ))] at hgr
      exact (mul_le_mul_of_nonneg_left hcos_le (by linarith [hr.1])).trans hgr
    · rw [hΦ_im, add_sub_cancel_left, abs_mul, abs_of_pos (by linarith [hr.1])]
      have hgr := hr.2; dsimp [g] at hgr
      rw [le_div_iff₀ (lt_of_lt_of_le (by positivity) (hcos_pos θ hθ))] at hgr
      have ha : -(Real.pi / 4) ≤ θ - θq ∧ θ - θq ≤ Real.pi / 4 := by
        dsimp only [α, β] at hθ; dsimp only [θq]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hsin_le : |Real.sin θ| ≤ Real.cos (θ - θq) := by
        have hs_le_c : ∀ s : ℝ, |s| ≤ Real.pi / 4 → |Real.sin s| ≤ Real.cos s := fun s hs => by
          rw [abs_le] at hs
          rw [abs_le]; constructor
          · have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
              (show -(Real.pi / 4) ≤ s from hs.1)
            have hval : Real.sin (-(Real.pi / 4)) = -Real.sqrt 2 / 2 := by rw [Real.sin_neg, Real.sin_pi_div_four]; ring
            rw [hval] at this
            have hc : Real.sqrt 2 / 2 ≤ Real.cos s := by
              rw [← Real.cos_abs, ← Real.cos_pi_div_four]
              exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (abs_le.mpr hs)
            linarith
          · have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
              (show s ≤ Real.pi / 4 from hs.2)
            rw [Real.sin_pi_div_four] at this
            have hc : Real.sqrt 2 / 2 ≤ Real.cos s := by
              rw [← Real.cos_abs, ← Real.cos_pi_div_four]
              exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (abs_le.mpr hs)
            linarith
        have hq_cases : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 ∨ q.val = 3 := by omega
        rcases hq_cases with hq | hq | hq | hq
        · have hθq0 : θq = 0 := by simp [θq, hq]
          rw [hθq0, sub_zero] at ha ⊢; exact hs_le_c θ (abs_le.mpr ha)
        · have hθq1 : θq = Real.pi / 2 := by simp [θq, hq]
          conv_lhs => rw [show θ = (θ - θq) + Real.pi / 2 by linarith]
          rw [Real.sin_add_pi_div_two, abs_of_pos (lt_of_lt_of_le (by positivity) (hcos_pos θ hθ))]
        · have hθq2 : θq = Real.pi := by simp [θq, hq]; ring
          conv_lhs => rw [show θ = (θ - θq) + Real.pi by linarith]
          rw [Real.sin_add_pi, abs_neg]
          exact hs_le_c (θ - θq) (abs_le.mpr ha)
        · have hθq3 : θq = Real.pi / 2 + Real.pi := by simp [θq, hq]; ring
          conv_lhs => rw [show θ = (θ - θq) + Real.pi / 2 + Real.pi by linarith]
          rw [Real.sin_add_pi, Real.sin_add_pi_div_two, abs_neg,
            abs_of_pos (lt_of_lt_of_le (by positivity) (hcos_pos θ hθ))]
      exact (mul_le_mul_of_nonneg_left hsin_le (by linarith [hr.1])).trans hgr
  have hpg := polar_strip_green (z₀ := z₀) (r₀ := t) (α := α) (β := β) ht.le (by dsimp [α, β]; linarith [Real.pi_pos])
    hge_cd hge_lo hVo hVsub hωx_V hωy_V
  dsimp only at hpg
  have hα_m : α ∈ Set.Icc α β := ⟨le_rfl, by dsimp [α, β]; linarith [Real.pi_pos]⟩
  have hβ_m : β ∈ Set.Icc α β := ⟨by dsimp [α, β]; linarith [Real.pi_pos], le_rfl⟩
  rw [hge_eq α hα_m, hge_eq β hβ_m] at hpg
  have hlhs_congr : ∫ θ in α..β, (ωt (g_ext θ) θ + deriv g_ext θ * ωr (g_ext θ) θ) =
      ∫ θ in α..β, (ωt (g θ) θ + deriv g θ * ωr (g θ) θ) := by
    have hαβ_lt : α < β := by dsimp [α, β]; linarith [Real.pi_pos]
    rw [intervalIntegral.integral_of_le hαβ_lt.le, intervalIntegral.integral_of_le hαβ_lt.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have hev : g_ext =ᶠ[𝓝 θ] g :=
      Filter.mem_of_superset (Ioo_mem_nhds hθ.1 hθ.2) fun s hs => hge_eq s ⟨hs.1.le, hs.2.le⟩
    rw [hev.eq_of_nhds, hev.deriv_eq]
  have hrhs_congr : ∫ θ in α..β, ∫ r in t..g_ext θ, r * (dx (formY W) (Φ r θ) - dy (formX W) (Φ r θ)) =
      -∫ θ in α..β, ∫ r in t..g θ, r * B W (Φ r θ) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by dsimp [α, β]; linarith [Real.pi_pos])] at hθ
    rw [hge_eq θ hθ, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hlo_g : t ≤ g θ := by have := hge_lo θ hθ; rwa [hge_eq θ hθ] at this
    rw [Set.uIcc_of_le hlo_g] at hr
    rw [curl_form_eq_neg_B hW (by rw [← hge_eq θ hθ] at hr; exact hVsub θ hθ r hr)]; ring
  rw [hlhs_congr, hrhs_congr] at hpg
  exact hpg

private lemma mv1_inner_sum_val {W : Field} (hW : okS W) (z₀ : ℂ) {t ρ : ℝ}
    (ht : 0 < t) (htρ : t < ρ)
    (hnz : ∀ w : ℂ, |w.re - z₀.re| ≤ ρ → |w.im - z₀.im| ≤ ρ → w ≠ z₀ → W.1 w ≠ 0)
    (hdisc_A :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (-t * Real.sin θ * W.2.1 (z₀ + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
         t * Real.cos θ * W.2.2 (z₀ + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..t,
        r * B W (z₀ + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :
    let Φ : ℝ → ℝ → ℂ := fun r θ => z₀ + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    let ωt : ℝ → ℝ → ℝ := fun r θ => -r * Real.sin θ * formX W (Φ r θ) + r * Real.cos θ * formY W (Φ r θ)
    (∫ θ in (0 * (Real.pi / 2) - Real.pi / 4)..(0 * (Real.pi / 2) + Real.pi / 4), ωt t θ) +
    (∫ θ in (1 * (Real.pi / 2) - Real.pi / 4)..(1 * (Real.pi / 2) + Real.pi / 4), ωt t θ) +
    (∫ θ in (2 * (Real.pi / 2) - Real.pi / 4)..(2 * (Real.pi / 2) + Real.pi / 4), ωt t θ) +
    (∫ θ in (3 * (Real.pi / 2) - Real.pi / 4)..(3 * (Real.pi / 2) + Real.pi / 4), ωt t θ) =
      2 * Real.pi * windingNum W.1 z₀ t -
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..t, r * B W (Φ r θ) := by
  intro Φ ωt
  have hΦ_eq : ∀ r θ, Φ r θ = z₀ + (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := fun r θ => by
    dsimp [Φ]; rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hΦ_re : ∀ r θ, (Φ r θ).re = z₀.re + r * Real.cos θ := fun r θ => by
    rw [hΦ_eq]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero]
  have hΦ_im : ∀ r θ, (Φ r θ).im = z₀.im + r * Real.sin θ := fun r θ => by
    rw [hΦ_eq]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add]
  -- Combine inner `ωt t θ` integral over `[-π/4, 7π/4]` and shift to `[0, 2π]`
  have hωt_per : Function.Periodic (fun θ => ωt t θ) (2 * Real.pi) := fun θ => by
    dsimp [ωt, Φ]
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi,
        show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hωt_c : Continuous (fun θ => ωt t θ) := by
    have hΦ_c : Continuous (fun s : ℝ => Φ t s) :=
      continuous_const.add (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
    have hnz_t : ∀ θ : ℝ, W.1 (Φ t θ) ≠ 0 := fun θ => hnz (Φ t θ)
      (by rw [hΦ_re, add_sub_cancel_left, abs_mul, abs_of_pos ht]; nlinarith [Real.abs_cos_le_one θ])
      (by rw [hΦ_im, add_sub_cancel_left, abs_mul, abs_of_pos ht]; nlinarith [Real.abs_sin_le_one θ])
      (fun heq => by
        have : ‖Φ t θ - z₀‖ = t := by
          rw [show Φ t θ - z₀ = (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by dsimp [Φ]; ring,
              norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
              Complex.norm_exp_I_mul_ofReal, mul_one]
        rw [heq, sub_self, norm_zero] at this; linarith)
    exact ((continuous_const.mul Real.continuous_sin).mul
        (continuous_iff_continuousAt.mpr fun θ => (form_contDiffAt hW (hnz_t θ)).1.continuousAt.comp hΦ_c.continuousAt)).add
      ((continuous_const.mul Real.continuous_cos).mul
        (continuous_iff_continuousAt.mpr fun θ => (form_contDiffAt hW (hnz_t θ)).2.continuousAt.comp hΦ_c.continuousAt))
  have hinner_sum :
      (∫ θ in (0 * (Real.pi / 2) - Real.pi / 4)..(0 * (Real.pi / 2) + Real.pi / 4), ωt t θ) +
      (∫ θ in (1 * (Real.pi / 2) - Real.pi / 4)..(1 * (Real.pi / 2) + Real.pi / 4), ωt t θ) +
      (∫ θ in (2 * (Real.pi / 2) - Real.pi / 4)..(2 * (Real.pi / 2) + Real.pi / 4), ωt t θ) +
      (∫ θ in (3 * (Real.pi / 2) - Real.pi / 4)..(3 * (Real.pi / 2) + Real.pi / 4), ωt t θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ωt t θ := by
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun θ => ωt t θ) volume a b := fun a b => hωt_c.intervalIntegrable a b
    have hstep1 : ∫ θ in (0 * (Real.pi / 2) - Real.pi / 4)..(1 * (Real.pi / 2) + Real.pi / 4), ωt t θ =
        (∫ θ in (0 * (Real.pi / 2) - Real.pi / 4)..(0 * (Real.pi / 2) + Real.pi / 4), ωt t θ) +
        (∫ θ in (1 * (Real.pi / 2) - Real.pi / 4)..(1 * (Real.pi / 2) + Real.pi / 4), ωt t θ) := by
      rw [show 1 * (Real.pi / 2) - Real.pi / 4 = 0 * (Real.pi / 2) + Real.pi / 4 by ring]
      exact (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm
    have hstep2 : ∫ θ in (0 * (Real.pi / 2) - Real.pi / 4)..(2 * (Real.pi / 2) + Real.pi / 4), ωt t θ =
        (∫ θ in (0 * (Real.pi / 2) - Real.pi / 4)..(1 * (Real.pi / 2) + Real.pi / 4), ωt t θ) +
        (∫ θ in (2 * (Real.pi / 2) - Real.pi / 4)..(2 * (Real.pi / 2) + Real.pi / 4), ωt t θ) := by
      rw [show 2 * (Real.pi / 2) - Real.pi / 4 = 1 * (Real.pi / 2) + Real.pi / 4 by ring]
      exact (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm
    have hstep3 : ∫ θ in (0 * (Real.pi / 2) - Real.pi / 4)..(3 * (Real.pi / 2) + Real.pi / 4), ωt t θ =
        (∫ θ in (0 * (Real.pi / 2) - Real.pi / 4)..(2 * (Real.pi / 2) + Real.pi / 4), ωt t θ) +
        (∫ θ in (3 * (Real.pi / 2) - Real.pi / 4)..(3 * (Real.pi / 2) + Real.pi / 4), ωt t θ) := by
      rw [show 3 * (Real.pi / 2) - Real.pi / 4 = 2 * (Real.pi / 2) + Real.pi / 4 by ring]
      exact (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm
    have hshift := hωt_per.intervalIntegral_add_eq (-Real.pi / 4) 0
    rw [show -Real.pi / 4 + 2 * Real.pi = 3 * (Real.pi / 2) + Real.pi / 4 by ring, zero_add] at hshift
    rw [← hstep1, ← hstep2, ← hstep3, show 0 * (Real.pi / 2) - Real.pi / 4 = -Real.pi / 4 by ring, hshift]
  have hinner_val : ∫ θ in (0 : ℝ)..(2 * Real.pi), ωt t θ =
      2 * Real.pi * windingNum W.1 z₀ t -
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..t, r * B W (Φ r θ) := by
    have hpt : ∀ θ : ℝ, ωt t θ =
        (deriv (fun s => W.1 (Φ t s)) θ / W.1 (Φ t θ)).im -
        (-t * Real.sin θ * W.2.1 (Φ t θ) + t * Real.cos θ * W.2.2 (Φ t θ)) := fun θ => by
      have hd_γ : HasDerivAt (fun s : ℝ => Φ t s)
          ((t : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * Complex.I)) θ := by
        have he : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
            (Complex.exp (Complex.I * (θ : ℂ)) * Complex.I) θ := by
          have heq : (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ))) =
              fun s : ℝ => (Real.cos s : ℂ) + (Real.sin s : ℂ) * Complex.I :=
            funext fun s => by rw [mul_comm Complex.I, Complex.exp_mul_I]; push_cast; ring
          rw [heq]
          exact (((Real.hasDerivAt_cos θ).ofReal_comp).add
            (((Real.hasDerivAt_sin θ).ofReal_comp).mul_const Complex.I)).congr_deriv (by
              rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
              simp only [Complex.ofReal_neg, add_mul, add_comm]
              rw [mul_assoc, Complex.I_mul_I]; ring)
        exact (he.const_mul (t : ℂ)).const_add z₀
      have hfd : HasDerivAt (fun s : ℝ => W.1 (Φ t s))
          ((fderiv ℝ W.1 (Φ t θ)) ((t : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * Complex.I))) θ :=
        HasFDerivAt.comp_hasDerivAt θ (diff_of_sm hW.1 _).hasFDerivAt hd_γ
      have he : (t : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * Complex.I) =
          (-t * Real.sin θ) • (1 : ℂ) + (t * Real.cos θ) • Complex.I := by
        rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]; apply Complex.ext <;> simp [mul_comm]
      rw [hfd.deriv, he, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
          ← deriv_x_eq_fderiv (diff_of_sm hW.1 _), ← deriv_y_eq_fderiv (diff_of_sm hW.1 _), add_div, mul_div_assoc, mul_div_assoc]
      rw [Complex.add_im, Complex.mul_im, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      dsimp [ωt, formX, formY, dxc, dyc]; ring
    rw [intervalIntegral.integral_congr fun θ _ => hpt θ]
    have hi1 : IntervalIntegrable (fun θ => (deriv (fun s => W.1 (Φ t s)) θ / W.1 (Φ t θ)).im) volume 0 (2 * Real.pi) := by
      have hcd : ContDiff ℝ sm (fun s : ℝ => W.1 (Φ t s)) :=
        hW.1.comp (contDiff_const.add (contDiff_const.mul
          (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))))
      refine (Complex.continuous_im.comp ((hcd.continuous_deriv one_le_smTop).div hcd.continuous fun θ =>
        hnz (Φ t θ)
          (by rw [hΦ_re, add_sub_cancel_left, abs_mul, abs_of_pos ht]; nlinarith [Real.abs_cos_le_one θ])
          (by rw [hΦ_im, add_sub_cancel_left, abs_mul, abs_of_pos ht]; nlinarith [Real.abs_sin_le_one θ])
          (fun heq => by
            have : ‖Φ t θ - z₀‖ = t := by
              rw [show Φ t θ - z₀ = (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by dsimp [Φ]; ring,
                  norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
                  Complex.norm_exp_I_mul_ofReal, mul_one]
            rw [heq, sub_self, norm_zero] at this; linarith))).intervalIntegrable 0 (2 * Real.pi)
    have hi2 : IntervalIntegrable (fun θ =>
        -t * Real.sin θ * W.2.1 (Φ t θ) + t * Real.cos θ * W.2.2 (Φ t θ)) volume 0 (2 * Real.pi) := by
      have hΦ_c : Continuous (fun s : ℝ => Φ t s) :=
        continuous_const.add (continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      exact (((continuous_const.mul Real.continuous_sin).mul (hW.2.1.continuous.comp hΦ_c)).add
        ((continuous_const.mul Real.continuous_cos).mul (hW.2.2.continuous.comp hΦ_c))).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_sub hi1 hi2, hdisc_A]
    unfold windingNum; field_simp [Real.pi_pos.ne']
    rfl
  rw [hinner_sum, hinner_val]

private lemma mv1_cont_int_upper {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) :
    Continuous (fun θ : ℝ => ∫ r in a..g θ, f r θ) := by
  rw [continuous_iff_continuousAt]
  intro θ
  have hswap : Continuous (Function.uncurry fun s r : ℝ => f r s) := hf.comp continuous_swap
  have hc1 : ContinuousOn (fun s => ∫ r in a..g θ, f r s) (Set.Icc (θ - 1) (θ + 1)) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun s r : ℝ => f r s) hswap a (g θ)).continuousOn
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (θ - 1) (θ + 1)) hg.continuousOn
  set L := min a (-R)
  set U := max a R
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc L U ×ˢ Set.Icc (θ - 1) (θ + 1)) hf.continuousOn
  have hMnn : 0 ≤ M :=
    (norm_nonneg _).trans (hM (a, θ) ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨by linarith, by linarith⟩⟩)
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨η₁, hη₁, hη₁_b⟩ := Metric.continuousWithinAt_iff.mp
    (hc1 θ ⟨by linarith, by linarith⟩) (ε / 2) (by positivity)
  obtain ⟨η₂, hη₂, hη₂_b⟩ := Metric.continuousAt_iff.mp hg.continuousAt
    (ε / (2 * (M + 1))) (div_pos hε (by positivity))
  refine ⟨min 1 (min η₁ η₂), lt_min one_pos (lt_min hη₁ hη₂), fun s hs => ?_⟩
  have hs_m : s ∈ Set.Icc (θ - 1) (θ + 1) := by
    rw [Real.dist_eq] at hs; have := abs_le.mp (hs.le.trans (min_le_left _ _)); exact ⟨by linarith, by linarith⟩
  have hg_bd : ∀ u ∈ Set.Icc (θ - 1) (θ + 1), L ≤ g u ∧ g u ≤ U := fun u hu => by
    have h := abs_le.mp (by simpa [Real.norm_eq_abs] using hR u hu)
    exact ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩
  have h1 : IntervalIntegrable (fun r => f r s) volume a (g θ) :=
    (hf.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun r => f r s) volume (g θ) (g s) :=
    (hf.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hsp : (∫ r in a..g s, f r s) - (∫ r in a..g θ, f r θ) =
      ((∫ r in a..g θ, f r s) - (∫ r in a..g θ, f r θ)) +
      ∫ r in g θ..g s, f r s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]; ring
  rw [Real.dist_eq, hsp]
  have hE1 : |(∫ r in a..g θ, f r s) - (∫ r in a..g θ, f r θ)| < ε / 2 := by
    simpa [Real.dist_eq] using hη₁_b hs_m (lt_of_lt_of_le hs (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hE2 : |∫ r in g θ..g s, f r s| < ε / 2 := by
    have hθb := hg_bd θ ⟨by linarith, by linarith⟩
    have hsb := hg_bd s hs_m
    have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (a := g θ) (b := g s) (C := M)
      fun r hr => by
        have hrm := Set.uIoc_subset_uIcc hr
        rcases le_total (g θ) (g s) with h | h
        · rw [Set.uIcc_of_le h] at hrm; exact hM (r, s) ⟨⟨by linarith [hθb.1, hrm.1], by linarith [hsb.2, hrm.2]⟩, hs_m⟩
        · rw [Set.uIcc_of_ge h] at hrm; exact hM (r, s) ⟨⟨by linarith [hsb.1, hrm.1], by linarith [hθb.2, hrm.2]⟩, hs_m⟩
    rw [Real.norm_eq_abs] at hnb
    have hgs := hη₂_b (lt_of_lt_of_le hs (le_trans (min_le_right _ _) (min_le_right _ _)))
    rw [Real.dist_eq] at hgs
    calc _ ≤ M * |g s - g θ| := hnb
      _ ≤ (M + 1) * |g s - g θ| := by nlinarith [abs_nonneg (g s - g θ)]
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hgs (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : (M + 1 : ℝ) ≠ 0)]
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma mv1_polar_integral_eq_rectB {W : Field} (hW : okS W) (z₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    let Φ : ℝ → ℝ → ℂ := fun r θ => z₀ + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    let gmax : ℝ → ℝ := fun θ => ρ / max |Real.cos θ| |Real.sin θ|
    ∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..gmax θ, r * B W (Φ r θ) =
      rectB W (z₀.re - ρ) (z₀.im - ρ) (z₀.re + ρ) (z₀.im + ρ) := by
  intro Φ gmax
  have hmax_pos : ∀ θ : ℝ, 0 < max |Real.cos θ| |Real.sin θ| := fun θ => by
    by_contra h; push Not at h
    have h1 : Real.cos θ = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans h) (abs_nonneg _))
    have h2 : Real.sin θ = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans h) (abs_nonneg _))
    nlinarith [Real.sin_sq_add_cos_sq θ]
  -- Convert `∫_{-π}^π ∫_0^{gmax θ} r B(z₀ + r e^{iθ}) dr dθ` to `rectB` via `Complex.integral_comp_polarCoord_symm`
  let S : Set ℂ := {w : ℂ | |w.re| ≤ ρ ∧ |w.im| ≤ ρ}
  let F : ℂ → ℝ := S.indicator (fun w => B W (z₀ + w))
  have hS_meas : MeasurableSet S :=
    (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).measurableSet.inter
    (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const).measurableSet
  have hK : IsCompact S := (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-ρ) ρ ×ˢ Set.Icc (-ρ) ρ)).image
    (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
    |>.of_isClosed_subset
      ((isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
       (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
      (fun w hw => ⟨(w.re, w.im), ⟨abs_le.mp hw.1, abs_le.mp hw.2⟩, Complex.re_add_im w⟩)
  have hF_int : Integrable F volume :=
    (integrable_indicator_iff hS_meas).mpr
      (((cont_of_sm (contDiff_B hW)).comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact hK)
  have hpol := Complex.integral_comp_polarCoord_symm F
  have hpol_rhs : ∫ w : ℂ, F w = rectB W (z₀.re - ρ) (z₀.im - ρ) (z₀.re + ρ) (z₀.im + ρ) := by
    have hrew : ∫ w : ℂ, F w = ∫ p : ℝ × ℝ, F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
      have h := Complex.volume_preserving_equiv_real_prod.symm.integral_comp' (g := F)
      rw [← h]
      congr 1; funext p; congr 1
      change (Complex.equivRealProdCLM.symm p) = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
      apply Complex.ext <;> simp
    rw [hrew]
    have hinner_eq : ∀ x : ℝ, ∫ y : ℝ, F ((x : ℂ) + (y : ℂ) * Complex.I) =
        (Set.Icc (-ρ) ρ).indicator (fun x => ∫ y in (-ρ)..ρ, B W (z₀ + ((x : ℂ) + (y : ℂ) * Complex.I))) x := fun x => by
      by_cases hx : x ∈ Set.Icc (-ρ) ρ
      · rw [Set.indicator_of_mem hx]
        have hfy : (fun y : ℝ => F ((x : ℂ) + (y : ℂ) * Complex.I)) =
            (Set.Icc (-ρ) ρ).indicator (fun y => B W (z₀ + ((x : ℂ) + (y : ℂ) * Complex.I))) :=
          funext fun y => by
            dsimp only [F]
            rw [Set.indicator_apply, Set.indicator_apply]
            by_cases hy : y ∈ Set.Icc (-ρ) ρ
            · have hS : (x : ℂ) + (y : ℂ) * Complex.I ∈ S :=
                ⟨by simpa [abs_le] using hx, by simpa [abs_le] using hy⟩
              rw [ite_eq_left hS, ite_eq_left hy]
            · have hS : (x : ℂ) + (y : ℂ) * Complex.I ∉ S :=
                fun h => hy (by have := h.2; simpa [abs_le] using this)
              rw [ite_eq_right hS, ite_eq_right hy]
        rw [hfy, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioo,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -ρ ≤ ρ)]
      · rw [Set.indicator_of_notMem hx]
        have hfy : (fun y : ℝ => F ((x : ℂ) + (y : ℂ) * Complex.I)) = fun _ => 0 :=
          funext fun y => by
            dsimp only [F]
            rw [Set.indicator_of_notMem (fun h => hx (by have := h.1; simpa [abs_le] using this))]
        rw [hfy, integral_zero]
    have hi_p : Integrable (fun p : ℝ × ℝ => F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (volume.prod volume) := by
      have h0 := (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
        Complex.equivRealProdCLM.symm.toHomeomorph.measurableEmbedding).mpr hF_int
      exact h0.congr (Eventually.of_forall fun p => by
        dsimp only [Function.comp_apply]
        congr 1
        change (Complex.equivRealProdCLM.symm p) = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
        apply Complex.ext <;> simp)
    change ∫ p : ℝ × ℝ, F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∂(volume.prod volume) = _
    rw [integral_prod _ hi_p]
    simp_rw [hinner_eq]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : -ρ ≤ ρ)]
    rw [show (∫ x in (-ρ)..ρ, ∫ y in (-ρ)..ρ, B W (z₀ + ((x : ℂ) + (y : ℂ) * Complex.I))) =
        ∫ x in (z₀.re - ρ)..(z₀.re + ρ), ∫ y in (z₀.im - ρ)..(z₀.im + ρ),
          B W ((x : ℂ) + (y : ℂ) * Complex.I) by
      have h1 : ∀ x : ℝ, ∫ y in (-ρ)..ρ, B W (z₀ + ((x : ℂ) + (y : ℂ) * Complex.I)) =
          ∫ y in (z₀.im - ρ)..(z₀.im + ρ), B W (((z₀.re + x : ℝ) : ℂ) + (y : ℂ) * Complex.I) := fun x => by
        have := intervalIntegral.integral_comp_add_left
          (fun y : ℝ => B W (((z₀.re + x : ℝ) : ℂ) + (y : ℂ) * Complex.I)) z₀.im (a := -ρ) (b := ρ)
        refine (intervalIntegral.integral_congr fun y _ => ?_).trans (by simpa [sub_eq_add_neg, add_comm] using this)
        congr 1; apply Complex.ext <;> simp [add_comm]
      simp_rw [h1]
      simpa [sub_eq_add_neg, add_comm] using
        intervalIntegral.integral_comp_add_left
          (fun x : ℝ => ∫ y in (z₀.im - ρ)..(z₀.im + ρ), B W ((x : ℂ) + (y : ℂ) * Complex.I)) z₀.re
          (a := -ρ) (b := ρ)]
    rfl
  have hpol_lhs : ∫ p in Complex.polarCoord.target, p.1 • F (Complex.polarCoord.symm p) =
      ∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..gmax θ, r * B W (Φ r θ) := by
    have hi_pol : IntegrableOn (fun p : ℝ × ℝ => p.1 • F (Complex.polarCoord.symm p))
        (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
        (f := fun w : ℂ => B W (z₀ + w))
        ((cont_of_sm (contDiff_B hW)).comp (continuous_const.add continuous_id)).continuousOn
      have hMnn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by simp [hρ.le], by simp [hρ.le]⟩)
      let box : Set (ℝ × ℝ) := Set.Ioc 0 (2 * ρ) ×ˢ Set.Ioo (-Real.pi) Real.pi
      have hbox_fin : (volume.prod volume) box < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      have hbox_sub : box ⊆ Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi :=
        Set.prod_mono Set.Ioc_subset_Ioi_self subset_rfl
      have hcont_symm : Continuous (fun p : ℝ × ℝ => (Complex.polarCoord.symm p : ℂ)) := by
        have : (fun p : ℝ × ℝ => (Complex.polarCoord.symm p : ℂ)) =
            fun p : ℝ × ℝ => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) :=
          funext fun p => by rw [Complex.polarCoord_symm_apply]
        rw [this]
        exact (Complex.continuous_ofReal.comp continuous_fst).mul
          ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).add
            ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).mul continuous_const))
      have hFm : Measurable F :=
        ((cont_of_sm (contDiff_B hW)).comp (continuous_const.add continuous_id)).measurable.indicator hS_meas
      have hmeas_g : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 • F (Complex.polarCoord.symm p))
          (volume.prod volume) :=
        (continuous_fst.measurable.smul (hFm.comp hcont_symm.measurable)).aestronglyMeasurable
      have hzero_out : ∀ p ∈ (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) \ box,
          p.1 • F (Complex.polarCoord.symm p) = 0 := fun p ⟨⟨hp1, hp2⟩, hnb⟩ => by
        have hgt : 2 * ρ < p.1 := by
          by_contra hle; push Not at hle; exact hnb ⟨⟨hp1, hle⟩, hp2⟩
        have hnotS : (Complex.polarCoord.symm p : ℂ) ∉ S := fun hS => by
          rw [Complex.polarCoord_symm_apply] at hS
          have hp1_pos : 0 < p.1 := Set.mem_Ioi.mp hp1
          simp only [S, Set.mem_ofPred_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
            mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one,
            abs_mul, abs_of_pos hp1_pos] at hS
          have h1 : |Real.cos p.2| < 1 / 2 := by nlinarith [hS.1]
          have h2 : |Real.sin p.2| < 1 / 2 := by nlinarith [hS.2]
          nlinarith [sq_abs (Real.cos p.2), sq_abs (Real.sin p.2), Real.sin_sq_add_cos_sq p.2,
            abs_nonneg (Real.cos p.2), abs_nonneg (Real.sin p.2)]
        dsimp only [F]; rw [Set.indicator_of_notMem hnotS, smul_zero]
      have hbd : IntegrableOn (fun p : ℝ × ℝ => p.1 • F (Complex.polarCoord.symm p)) box (volume.prod volume) :=
        Measure.integrableOn_of_bounded hbox_fin.ne hmeas_g (M := (2 * ρ) * M)
          (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioo) fun p hp => by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp.1.1]
            by_cases hmem : (Complex.polarCoord.symm p : ℂ) ∈ S
            · dsimp only [F]; rw [Set.indicator_of_mem hmem]
              exact mul_le_mul hp.1.2 (hM _ hmem) (norm_nonneg (B W (z₀ + Complex.polarCoord.symm p))) (by linarith)
            · dsimp only [F]; rw [Set.indicator_of_notMem hmem, Real.norm_eq_abs, abs_zero, mul_zero]; positivity)
      rw [← Set.union_sdiff_cancel hbox_sub]
      refine hbd.union ?_
      exact (integrableOn_zero (s := (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) \ box) (μ := volume.prod volume)).congr_fun
        (fun p hp => (hzero_out p hp).symm)
        ((measurableSet_Ioi.prod measurableSet_Ioo).diff (measurableSet_Ioc.prod measurableSet_Ioo))
    have hi_pol' : Integrable (fun p : ℝ × ℝ => p.1 • F (Complex.polarCoord.symm p))
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      rwa [Measure.prod_restrict]
    change ∫ p in Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • F (Complex.polarCoord.symm p) ∂(volume.prod volume) = _
    rw [← Measure.prod_restrict]
    rw [integral_prod_symm _ hi_pol']
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
        integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    have hmem_iff : ∀ r : ℝ, 0 < r → (Complex.polarCoord.symm (r, θ) ∈ S ↔ r ≤ gmax θ) := fun r hr => by
      dsimp [S, gmax]
      rw [Complex.polarCoord_symm_apply]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one,
        abs_mul, abs_of_pos hr]
      rw [le_div_iff₀ (hmax_pos θ), mul_max_of_nonneg _ _ hr.le, max_le_iff]
    have hpt : Set.EqOn (fun r : ℝ => r • F (Complex.polarCoord.symm (r, θ)))
        ((Set.Ioc 0 (gmax θ)).indicator fun r => r * B W (Φ r θ)) (Set.Ioi 0) := fun r hr => by
      dsimp [F]
      by_cases hle : r ≤ gmax θ
      · have hS : (Complex.polarCoord.symm (r, θ) : ℂ) ∈ S := (hmem_iff r (Set.mem_Ioi.mp hr)).mpr hle
        have hI : r ∈ Set.Ioc 0 (gmax θ) := ⟨Set.mem_Ioi.mp hr, hle⟩
        rw [Set.indicator_of_mem hS, Set.indicator_of_mem hI]
        congr 2; dsimp only [Φ]
        rw [Complex.polarCoord_symm_apply, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      · have hS : (Complex.polarCoord.symm (r, θ) : ℂ) ∉ S :=
          fun h => hle ((hmem_iff r (Set.mem_Ioi.mp hr)).mp h)
        have hI : r ∉ Set.Ioc 0 (gmax θ) := fun h => hle h.2
        rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hI, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
        intervalIntegral.integral_of_le (div_nonneg (by linarith) (hmax_pos θ).le)]
  exact hpol_lhs.symm.trans (hpol.trans hpol_rhs)

private lemma mv1_gmax_q {ρ : ℝ} (q : Fin 4) (θ : ℝ)
    (hθ : θ ∈ Set.Icc ((q.val : ℝ) * (Real.pi / 2) - Real.pi / 4) ((q.val : ℝ) * (Real.pi / 2) + Real.pi / 4)) :
    ρ / max |Real.cos θ| |Real.sin θ| = ρ / Real.cos (θ - (q.val : ℝ) * (Real.pi / 2)) := by
  congr 1
  have hs_le_c : ∀ s : ℝ, |s| ≤ Real.pi / 4 → |Real.sin s| ≤ Real.cos s := fun s hs => by
    rw [abs_le] at hs
    have hc : Real.sqrt 2 / 2 ≤ Real.cos s := by
      rw [← Real.cos_abs, ← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (abs_le.mpr hs)
    rw [abs_le]; constructor
    · have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (show -Real.pi / 4 ≤ s by linarith [hs.1])
      have hval : Real.sin (-Real.pi / 4) = -Real.sqrt 2 / 2 := by rw [neg_div, Real.sin_neg, Real.sin_pi_div_four]; ring
      linarith
    · have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (show s ≤ Real.pi / 4 from hs.2)
      rw [Real.sin_pi_div_four] at h1; linarith
  have ha : |θ - (q.val : ℝ) * (Real.pi / 2)| ≤ Real.pi / 4 :=
    abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hc_pos : 0 < Real.cos (θ - (q.val : ℝ) * (Real.pi / 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ha).1, Real.pi_pos],
      by linarith [(abs_le.mp ha).2, Real.pi_pos]⟩
  rcases q with ⟨q, hq⟩; interval_cases q
  · simp only [Nat.cast_zero, zero_mul, sub_zero] at ha hc_pos ⊢
    rw [abs_of_pos hc_pos, max_eq_left (hs_le_c θ ha)]
  · simp only [Nat.cast_one, one_mul] at ha hc_pos ⊢
    have hcos_eq : Real.cos θ = -Real.sin (θ - Real.pi / 2) := by
      have := Real.cos_add_pi_div_two (θ - Real.pi / 2)
      rwa [show θ - Real.pi / 2 + Real.pi / 2 = θ by ring] at this
    have hsin_eq : Real.sin θ = Real.cos (θ - Real.pi / 2) := by
      have := Real.sin_add_pi_div_two (θ - Real.pi / 2)
      rwa [show θ - Real.pi / 2 + Real.pi / 2 = θ by ring] at this
    rw [hcos_eq, hsin_eq, abs_neg, abs_of_pos hc_pos, max_eq_right (hs_le_c _ ha)]
  · simp only [Nat.cast_ofNat] at ha hc_pos ⊢
    rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring] at ha hc_pos ⊢
    have hcos_eq : Real.cos θ = -Real.cos (θ - Real.pi) := by
      have := Real.cos_add_pi (θ - Real.pi)
      rwa [show θ - Real.pi + Real.pi = θ by ring] at this
    have hsin_eq : Real.sin θ = -Real.sin (θ - Real.pi) := by
      have := Real.sin_add_pi (θ - Real.pi)
      rwa [show θ - Real.pi + Real.pi = θ by ring] at this
    rw [hcos_eq, hsin_eq, abs_neg, abs_neg, abs_of_pos hc_pos, max_eq_left (hs_le_c _ ha)]
  · change max |Real.cos θ| |Real.sin θ| = Real.cos (θ - 3 * (Real.pi / 2))
    have ha' : |θ - 3 * (Real.pi / 2)| ≤ Real.pi / 4 := by simpa using ha
    have hc' : 0 < Real.cos (θ - 3 * (Real.pi / 2)) := by simpa using hc_pos
    have hcos_eq : Real.cos θ = Real.sin (θ - 3 * (Real.pi / 2)) := by
      have := Real.cos_add_pi (θ - 3 * (Real.pi / 2) + Real.pi / 2)
      rwa [Real.cos_add_pi_div_two, neg_neg, show θ - 3 * (Real.pi / 2) + Real.pi / 2 + Real.pi = θ by ring] at this
    have hsin_eq : Real.sin θ = -Real.cos (θ - 3 * (Real.pi / 2)) := by
      have := Real.sin_add_pi (θ - 3 * (Real.pi / 2) + Real.pi / 2)
      rwa [Real.sin_add_pi_div_two, show θ - 3 * (Real.pi / 2) + Real.pi / 2 + Real.pi = θ by ring] at this
    rw [hcos_eq, hsin_eq, abs_neg, abs_of_pos hc', max_eq_right (hs_le_c _ ha')]

private lemma mv1_polar_to_rectB {W : Field} (hW : okS W) (z₀ : ℂ) {t ρ : ℝ}
    (ht : 0 < t) (htρ : t < ρ) :
    let Φ : ℝ → ℝ → ℂ := fun r θ => z₀ + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..t, r * B W (Φ r θ)) +
    (∫ θ in (0 * (Real.pi / 2) - Real.pi / 4)..(0 * (Real.pi / 2) + Real.pi / 4),
      ∫ r in t..(ρ / Real.cos (θ - 0 * (Real.pi / 2))), r * B W (Φ r θ)) +
    (∫ θ in (1 * (Real.pi / 2) - Real.pi / 4)..(1 * (Real.pi / 2) + Real.pi / 4),
      ∫ r in t..(ρ / Real.cos (θ - 1 * (Real.pi / 2))), r * B W (Φ r θ)) +
    (∫ θ in (2 * (Real.pi / 2) - Real.pi / 4)..(2 * (Real.pi / 2) + Real.pi / 4),
      ∫ r in t..(ρ / Real.cos (θ - 2 * (Real.pi / 2))), r * B W (Φ r θ)) +
    (∫ θ in (3 * (Real.pi / 2) - Real.pi / 4)..(3 * (Real.pi / 2) + Real.pi / 4),
      ∫ r in t..(ρ / Real.cos (θ - 3 * (Real.pi / 2))), r * B W (Φ r θ)) =
    rectB W (z₀.re - ρ) (z₀.im - ρ) (z₀.re + ρ) (z₀.im + ρ) := by
  intro Φ
  let gmax : ℝ → ℝ := fun θ => ρ / max |Real.cos θ| |Real.sin θ|
  have hmax_pos : ∀ θ : ℝ, 0 < max |Real.cos θ| |Real.sin θ| := fun θ => by
    by_contra h; push Not at h
    have h1 : Real.cos θ = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans h) (abs_nonneg _))
    have h2 : Real.sin θ = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans h) (abs_nonneg _))
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hgmax_q := @mv1_gmax_q ρ
  have hΦ_c : Continuous (fun p : ℝ × ℝ => Φ p.1 p.2) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))))
  have hB_c : Continuous (Function.uncurry fun r θ : ℝ => r * B W (Φ r θ)) :=
    continuous_fst.mul ((cont_of_sm (contDiff_B hW)).comp hΦ_c)
  have hB_swap : Continuous (Function.uncurry fun θ r : ℝ => r * B W (Φ r θ)) :=
    continuous_snd.mul ((cont_of_sm (contDiff_B hW)).comp
      (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))))))
  have hsplit_t : ∀ a b : ℝ, a ≤ b →
      (∫ θ in a..b, ∫ r in (0 : ℝ)..t, r * B W (Φ r θ)) +
      (∫ θ in a..b, ∫ r in t..gmax θ, r * B W (Φ r θ)) =
      ∫ θ in a..b, ∫ r in (0 : ℝ)..gmax θ, r * B W (Φ r θ) := fun a b hab => by
    have hi_g : Continuous gmax := continuous_const.div
      ((continuous_abs.comp Real.continuous_cos).max (continuous_abs.comp Real.continuous_sin))
      fun θ => (hmax_pos θ).ne'
    have hc_l : Continuous (fun θ => ∫ r in (0 : ℝ)..t, r * B W (Φ r θ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun θ r : ℝ => r * B W (Φ r θ)) hB_swap 0 t
    have hc_r : Continuous (fun θ => ∫ r in t..gmax θ, r * B W (Φ r θ)) :=
      mv1_cont_int_upper (f := fun r θ : ℝ => r * B W (Φ r θ)) hB_c hi_g t
    rw [← intervalIntegral.integral_add (hc_l.intervalIntegrable (μ := volume) a b)
        (hc_r.intervalIntegrable (μ := volume) a b)]
    exact intervalIntegral.integral_congr fun θ _ =>
      intervalIntegral.integral_add_adjacent_intervals
        ((hB_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (μ := volume) 0 t)
        ((hB_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (μ := volume) t (gmax θ))
  have hq_rew : ∀ (q : Fin 4),
      ∫ θ in ((q.val : ℝ) * (Real.pi / 2) - Real.pi / 4)..((q.val : ℝ) * (Real.pi / 2) + Real.pi / 4),
        ∫ r in t..(ρ / Real.cos (θ - (q.val : ℝ) * (Real.pi / 2))), r * B W (Φ r θ) =
      ∫ θ in ((q.val : ℝ) * (Real.pi / 2) - Real.pi / 4)..((q.val : ℝ) * (Real.pi / 2) + Real.pi / 4),
        ∫ r in t..gmax θ, r * B W (Φ r θ) := fun q =>
    intervalIntegral.integral_congr fun θ hθ => by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      dsimp only [gmax]
      rw [hgmax_q q θ hθ]
  have hΦ_per : ∀ r θ, Φ r (θ + 2 * Real.pi) = Φ r θ := fun r θ => by
    dsimp only [Φ]
    rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have ht_per : Function.Periodic (fun θ => ∫ r in (0 : ℝ)..t, r * B W (Φ r θ)) (2 * Real.pi) := fun θ =>
    intervalIntegral.integral_congr fun r _ => by rw [hΦ_per]
  have hf_per : Function.Periodic (fun θ => ∫ r in (0 : ℝ)..gmax θ, r * B W (Φ r θ)) (2 * Real.pi) := fun θ => by
    have hg_per : gmax (θ + 2 * Real.pi) = gmax θ := by
      dsimp only [gmax]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
    change ∫ r in (0 : ℝ)..gmax (θ + 2 * Real.pi), r * B W (Φ r (θ + 2 * Real.pi)) =
      ∫ r in (0 : ℝ)..gmax θ, r * B W (Φ r θ)
    rw [hg_per]
    exact intervalIntegral.integral_congr fun r _ => by rw [hΦ_per]
  have hsplit_all :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..t, r * B W (Φ r θ)) +
      (∫ θ in (0 * (Real.pi / 2) - Real.pi / 4)..(0 * (Real.pi / 2) + Real.pi / 4),
        ∫ r in t..gmax θ, r * B W (Φ r θ)) +
      (∫ θ in (1 * (Real.pi / 2) - Real.pi / 4)..(1 * (Real.pi / 2) + Real.pi / 4),
        ∫ r in t..gmax θ, r * B W (Φ r θ)) +
      (∫ θ in (2 * (Real.pi / 2) - Real.pi / 4)..(2 * (Real.pi / 2) + Real.pi / 4),
        ∫ r in t..gmax θ, r * B W (Φ r θ)) +
      (∫ θ in (3 * (Real.pi / 2) - Real.pi / 4)..(3 * (Real.pi / 2) + Real.pi / 4),
        ∫ r in t..gmax θ, r * B W (Φ r θ)) =
      ∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..gmax θ, r * B W (Φ r θ) := by
    have ht_shift := ht_per.intervalIntegral_add_eq (-Real.pi / 4) 0
    rw [show -Real.pi / 4 + 2 * Real.pi = 3 * (Real.pi / 2) + Real.pi / 4 by ring, zero_add] at ht_shift
    have ht_add :
        (∫ θ in (0 * (Real.pi / 2) - Real.pi / 4)..(0 * (Real.pi / 2) + Real.pi / 4),
          ∫ r in (0 : ℝ)..t, r * B W (Φ r θ)) +
        (∫ θ in (1 * (Real.pi / 2) - Real.pi / 4)..(1 * (Real.pi / 2) + Real.pi / 4),
          ∫ r in (0 : ℝ)..t, r * B W (Φ r θ)) +
        (∫ θ in (2 * (Real.pi / 2) - Real.pi / 4)..(2 * (Real.pi / 2) + Real.pi / 4),
          ∫ r in (0 : ℝ)..t, r * B W (Φ r θ)) +
        (∫ θ in (3 * (Real.pi / 2) - Real.pi / 4)..(3 * (Real.pi / 2) + Real.pi / 4),
          ∫ r in (0 : ℝ)..t, r * B W (Φ r θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..t, r * B W (Φ r θ) := by
      have hct : Continuous (fun θ => ∫ r in (0 : ℝ)..t, r * B W (Φ r θ)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := volume) (f := fun θ r : ℝ => r * B W (Φ r θ)) hB_swap 0 t
      have hi : ∀ a b, IntervalIntegrable (fun θ => ∫ r in (0 : ℝ)..t, r * B W (Φ r θ)) volume a b :=
        fun a b => hct.intervalIntegrable a b
      rw [show 1 * (Real.pi / 2) - Real.pi / 4 = 0 * (Real.pi / 2) + Real.pi / 4 by ring,
          show 2 * (Real.pi / 2) - Real.pi / 4 = 1 * (Real.pi / 2) + Real.pi / 4 by ring,
          show 3 * (Real.pi / 2) - Real.pi / 4 = 2 * (Real.pi / 2) + Real.pi / 4 by ring]
      have s1 := intervalIntegral.integral_add_adjacent_intervals
        (hi (0 * (Real.pi / 2) - Real.pi / 4) (0 * (Real.pi / 2) + Real.pi / 4))
        (hi (0 * (Real.pi / 2) + Real.pi / 4) (1 * (Real.pi / 2) + Real.pi / 4))
      have s2 := intervalIntegral.integral_add_adjacent_intervals
        (hi (0 * (Real.pi / 2) - Real.pi / 4) (1 * (Real.pi / 2) + Real.pi / 4))
        (hi (1 * (Real.pi / 2) + Real.pi / 4) (2 * (Real.pi / 2) + Real.pi / 4))
      have s3 := intervalIntegral.integral_add_adjacent_intervals
        (hi (0 * (Real.pi / 2) - Real.pi / 4) (2 * (Real.pi / 2) + Real.pi / 4))
        (hi (2 * (Real.pi / 2) + Real.pi / 4) (3 * (Real.pi / 2) + Real.pi / 4))
      rw [s1, s2, s3, show 0 * (Real.pi / 2) - Real.pi / 4 = -Real.pi / 4 by ring, ht_shift]
    have htot_c : Continuous (fun θ => ∫ r in (0 : ℝ)..gmax θ, r * B W (Φ r θ)) :=
      mv1_cont_int_upper hB_c (continuous_const.div
        ((continuous_abs.comp Real.continuous_cos).max (continuous_abs.comp Real.continuous_sin))
        fun s => (hmax_pos s).ne') 0
    have hhi : ∀ a b, IntervalIntegrable (fun θ => ∫ r in (0 : ℝ)..gmax θ, r * B W (Φ r θ)) volume a b :=
      fun a b => htot_c.intervalIntegrable a b
    have hq0 := hsplit_t (0 * (Real.pi / 2) - Real.pi / 4) (0 * (Real.pi / 2) + Real.pi / 4) (by linarith [Real.pi_pos])
    have hq1 := hsplit_t (1 * (Real.pi / 2) - Real.pi / 4) (1 * (Real.pi / 2) + Real.pi / 4) (by linarith [Real.pi_pos])
    have hq2 := hsplit_t (2 * (Real.pi / 2) - Real.pi / 4) (2 * (Real.pi / 2) + Real.pi / 4) (by linarith [Real.pi_pos])
    have hq3 := hsplit_t (3 * (Real.pi / 2) - Real.pi / 4) (3 * (Real.pi / 2) + Real.pi / 4) (by linarith [Real.pi_pos])
    have hsum_q :
        (∫ θ in (0 * (Real.pi / 2) - Real.pi / 4)..(0 * (Real.pi / 2) + Real.pi / 4),
          ∫ r in (0 : ℝ)..gmax θ, r * B W (Φ r θ)) +
        (∫ θ in (1 * (Real.pi / 2) - Real.pi / 4)..(1 * (Real.pi / 2) + Real.pi / 4),
          ∫ r in (0 : ℝ)..gmax θ, r * B W (Φ r θ)) +
        (∫ θ in (2 * (Real.pi / 2) - Real.pi / 4)..(2 * (Real.pi / 2) + Real.pi / 4),
          ∫ r in (0 : ℝ)..gmax θ, r * B W (Φ r θ)) +
        (∫ θ in (3 * (Real.pi / 2) - Real.pi / 4)..(3 * (Real.pi / 2) + Real.pi / 4),
          ∫ r in (0 : ℝ)..gmax θ, r * B W (Φ r θ)) =
        ∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..gmax θ, r * B W (Φ r θ) := by
      rw [show 1 * (Real.pi / 2) - Real.pi / 4 = 0 * (Real.pi / 2) + Real.pi / 4 by ring,
          show 2 * (Real.pi / 2) - Real.pi / 4 = 1 * (Real.pi / 2) + Real.pi / 4 by ring,
          show 3 * (Real.pi / 2) - Real.pi / 4 = 2 * (Real.pi / 2) + Real.pi / 4 by ring]
      have s1 := intervalIntegral.integral_add_adjacent_intervals
        (hhi (0 * (Real.pi / 2) - Real.pi / 4) (0 * (Real.pi / 2) + Real.pi / 4))
        (hhi (0 * (Real.pi / 2) + Real.pi / 4) (1 * (Real.pi / 2) + Real.pi / 4))
      have s2 := intervalIntegral.integral_add_adjacent_intervals
        (hhi (0 * (Real.pi / 2) - Real.pi / 4) (1 * (Real.pi / 2) + Real.pi / 4))
        (hhi (1 * (Real.pi / 2) + Real.pi / 4) (2 * (Real.pi / 2) + Real.pi / 4))
      have s3 := intervalIntegral.integral_add_adjacent_intervals
        (hhi (0 * (Real.pi / 2) - Real.pi / 4) (2 * (Real.pi / 2) + Real.pi / 4))
        (hhi (2 * (Real.pi / 2) + Real.pi / 4) (3 * (Real.pi / 2) + Real.pi / 4))
      have hsh1 := hf_per.intervalIntegral_add_eq (-Real.pi / 4) (-Real.pi)
      rw [show -Real.pi / 4 + 2 * Real.pi = 3 * (Real.pi / 2) + Real.pi / 4 by ring,
          show -Real.pi + 2 * Real.pi = Real.pi by ring] at hsh1
      rw [s1, s2, s3, show 0 * (Real.pi / 2) - Real.pi / 4 = -Real.pi / 4 by ring, hsh1]
    linarith
  have hq0 := hq_rew 0; have hq1 := hq_rew 1; have hq2 := hq_rew 2; have hq3 := hq_rew 3
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hq0 hq1 hq2 hq3
  rw [show ((3 : Fin 4).val : ℝ) = 3 by norm_num] at hq3
  push_cast at hq0 hq1 hq2 hq3
  rw [hq0, hq1, hq2, hq3, hsplit_all]
  exact mv1_polar_integral_eq_rectB hW z₀ (lt_trans ht htρ)

theorem winding_square_eq {W : Field} (hW : okS W) (z₀ : ℂ) {t ρ : ℝ}
    (ht : 0 < t) (htρ : t < ρ)
    (hnz : ∀ w : ℂ, |w.re - z₀.re| ≤ ρ → |w.im - z₀.im| ≤ ρ → w ≠ z₀ → W.1 w ≠ 0) :
    2 * Real.pi * windingNum W.1 z₀ t =
      sqBd W (z₀.re - ρ) (z₀.im - ρ) (z₀.re + ρ) (z₀.im + ρ) +
      rectB W (z₀.re - ρ) (z₀.im - ρ) (z₀.re + ρ) (z₀.im + ρ) := by
  let Φ : ℝ → ℝ → ℂ := fun r θ => z₀ + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hΦ_eq : ∀ r θ, Φ r θ = z₀ + (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := fun r θ => by
    dsimp [Φ]; rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hΦ_re : ∀ r θ, (Φ r θ).re = z₀.re + r * Real.cos θ := fun r θ => by
    rw [hΦ_eq]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
  have hΦ_im : ∀ r θ, (Φ r θ).im = z₀.im + r * Real.sin θ := fun r θ => by
    rw [hΦ_eq]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]
  -- 1. Disc Green's theorem for `(W.2.1, W.2.2)`: `∮_{∂B(z₀,t)} A = ∫_{B(z₀,t)} B`
  have hdisc_A :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (-t * Real.sin θ * W.2.1 (Φ t θ) + t * Real.cos θ * W.2.2 (Φ t θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..t, r * B W (Φ r θ) := by
    have h := polar_strip_green (z₀ := z₀) (r₀ := 0) (α := 0) (β := 2 * Real.pi)
      le_rfl (by positivity) (g := fun _ => t) contDiff_const (fun _ _ => ht.le)
      (ωx := W.2.1) (ωy := W.2.2) (V := Set.univ) isOpen_univ (fun _ _ _ _ => trivial)
      (fun _ _ => hW.2.1.contDiffAt) (fun _ _ => hW.2.2.contDiffAt)
    dsimp only at h
    have hper_r : ∫ r in (0 : ℝ)..t,
        (Real.cos (2 * Real.pi) * W.2.1 (Φ r (2 * Real.pi)) +
         Real.sin (2 * Real.pi) * W.2.2 (Φ r (2 * Real.pi))) =
        ∫ r in (0 : ℝ)..t,
        (Real.cos 0 * W.2.1 (Φ r 0) + Real.sin 0 * W.2.2 (Φ r 0)) :=
      intervalIntegral.integral_congr fun r _ => by
        have he : Φ r (2 * Real.pi) = Φ r 0 := by
          dsimp [Φ]; rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
            Complex.exp_two_pi_mul_I]; simp
        rw [he, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    simp only [deriv_const', zero_mul, add_zero, neg_zero,
      intervalIntegral.integral_zero, sub_zero] at h
    dsimp only [Φ, B]
    rw [hper_r, sub_add_cancel] at h
    exact h
  let ωr : ℝ → ℝ → ℝ := fun r θ => Real.cos θ * formX W (Φ r θ) + Real.sin θ * formY W (Φ r θ)
  let ωt : ℝ → ℝ → ℝ := fun r θ => -r * Real.sin θ * formX W (Φ r θ) + r * Real.cos θ * formY W (Φ r θ)
  have hquad : ∀ q : Fin 4,
      let α := (q.val : ℝ) * (Real.pi / 2) - Real.pi / 4
      let β := (q.val : ℝ) * (Real.pi / 2) + Real.pi / 4
      let g : ℝ → ℝ := fun θ => ρ / Real.cos (θ - (q.val : ℝ) * (Real.pi / 2))
      (∫ θ in α..β, (ωt (g θ) θ + deriv g θ * ωr (g θ) θ)) -
      (∫ θ in α..β, ωt t θ) -
      (∫ r in t..g β, ωr r β) +
      (∫ r in t..g α, ωr r α) =
      -∫ θ in α..β, ∫ r in t..g θ, r * B W (Φ r θ) :=
    mv1_quad_green hW z₀ ht htρ hnz
  -- 3. Evaluate the 4 outer boundary integrals via `u = ρ tan(θ - θ_q)`
  have houter_eval : ∀ (q : Fin 4),
      let θq := (q.val : ℝ) * (Real.pi / 2)
      let g : ℝ → ℝ := fun θ => ρ / Real.cos (θ - θq)
      ∀ θ ∈ Set.Icc (θq - Real.pi / 4) (θq + Real.pi / 4),
        ωt (g θ) θ + deriv g θ * ωr (g θ) θ =
        (ρ / Real.cos (θ - θq) ^ 2) * (-Real.sin θq * formX W (Φ (g θ) θ) + Real.cos θq * formY W (Φ (g θ) θ)) := by
    intro q θq g θ hθ
    have hcn : Real.cos (θ - θq) ≠ 0 := by
      have ha : |θ - θq| ≤ Real.pi / 4 := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ha).1, Real.pi_pos],
        by linarith [(abs_le.mp ha).2, Real.pi_pos]⟩).ne'
    have hdg : deriv g θ = ρ * Real.sin (θ - θq) / Real.cos (θ - θq) ^ 2 := by
      have hc : HasDerivAt (fun s => Real.cos (s - θq)) (-Real.sin (θ - θq)) θ := by
        convert (Real.hasDerivAt_cos (θ - θq)).comp θ ((hasDerivAt_id θ).sub_const θq) using 1
        · rfl
        · ring
      have hd := (hasDerivAt_const θ ρ).div hc hcn
      exact hd.deriv.trans (by ring)
    dsimp [ωt, ωr, g]; rw [hdg]
    have htrig1 : -Real.sin θ * Real.cos (θ - θq) + Real.sin (θ - θq) * Real.cos θ = -Real.sin θq := by
      have := Real.sin_sub (θ - θq) θ; rw [show θ - θq - θ = -θq by ring, Real.sin_neg] at this; linarith
    have htrig2 : Real.cos θ * Real.cos (θ - θq) + Real.sin (θ - θq) * Real.sin θ = Real.cos θq := by
      have := Real.cos_sub (θ - θq) θ; rw [show θ - θq - θ = -θq by ring, Real.cos_neg] at this; linarith
    field_simp [hcn]
    linear_combination ρ * formX W (Φ (ρ / Real.cos (θ - θq)) θ) * htrig1 +
      ρ * formY W (Φ (ρ / Real.cos (θ - θq)) θ) * htrig2
  have htan_sub : ∀ (F : ℝ → ℝ) (θq : ℝ), ContinuousOn F (Set.Icc (-ρ) ρ) →
      ∫ θ in (θq - Real.pi / 4)..(θq + Real.pi / 4),
        (ρ / Real.cos (θ - θq) ^ 2) * F (ρ * Real.tan (θ - θq)) =
      ∫ u in (-ρ)..ρ, F u :=
    mv1_tan_sub (lt_trans ht htρ)
  -- Note `ContinuousOn` of `formX, formY` along all 4 square edges
  have hbd_cont_x : ∀ y : ℝ, |y - z₀.im| = ρ →
      ContinuousOn (fun x : ℝ => formX W ((x : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc (z₀.re - ρ) (z₀.re + ρ)) :=
    fun y hy (x : ℝ) hx =>
      ((form_contDiffAt hW (hnz _ (by simpa using abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (by simpa using hy.le) (fun heq => by have := congrArg Complex.im heq; simp at this; rw [this, sub_self, abs_zero] at hy; linarith))).1.continuousAt.comp
        (by fun_prop : Continuous fun s : ℝ => (s : ℂ) + (y : ℂ) * Complex.I).continuousAt).continuousWithinAt
  have hbd_cont_y : ∀ x : ℝ, |x - z₀.re| = ρ →
      ContinuousOn (fun y : ℝ => formY W ((x : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc (z₀.im - ρ) (z₀.im + ρ)) :=
    fun x hx y hy =>
      ((form_contDiffAt hW (hnz _ (by simpa using hx.le)
        (by simpa using abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        (fun heq => by have := congrArg Complex.re heq; simp at this; rw [this, sub_self, abs_zero] at hx; linarith))).2.continuousAt.comp
        (by fun_prop : Continuous fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I).continuousAt).continuousWithinAt
  have hq0_out :
      ∫ θ in (0 * (Real.pi / 2) - Real.pi / 4)..(0 * (Real.pi / 2) + Real.pi / 4),
        (ωt (ρ / Real.cos (θ - 0 * (Real.pi / 2))) θ +
          deriv (fun s => ρ / Real.cos (s - 0 * (Real.pi / 2))) θ *
          ωr (ρ / Real.cos (θ - 0 * (Real.pi / 2))) θ) =
      ∫ y in (z₀.im - ρ)..(z₀.im + ρ), formY W (((z₀.re + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_congr fun θ hθ => by
      have ho := houter_eval 0 θ (by rwa [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ)
      simpa only [Fin.val_zero, Nat.cast_zero] using ho]
    have hrew : ∀ θ ∈ Set.uIcc (0 * (Real.pi / 2) - Real.pi / 4) (0 * (Real.pi / 2) + Real.pi / 4),
        (ρ / Real.cos (θ - 0 * (Real.pi / 2)) ^ 2) *
          (-Real.sin (0 * (Real.pi / 2)) * formX W (Φ (ρ / Real.cos (θ - 0 * (Real.pi / 2))) θ) +
           Real.cos (0 * (Real.pi / 2)) * formY W (Φ (ρ / Real.cos (θ - 0 * (Real.pi / 2))) θ)) =
        (ρ / Real.cos (θ - 0 * (Real.pi / 2)) ^ 2) *
          formY W (((z₀.re + ρ : ℝ) : ℂ) + ((z₀.im + ρ * Real.tan (θ - 0 * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I) := by
      intro θ hθ; rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcn : Real.cos θ ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne'
      simp only [zero_mul, Real.sin_zero, Real.cos_zero, neg_zero, zero_add, one_mul, sub_zero]
      congr 2; apply Complex.ext
      · rw [hΦ_re]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
        rw [div_mul_cancel₀ _ hcn]
      · rw [hΦ_im]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
        rw [Real.tan_eq_sin_div_cos]; ring
    rw [intervalIntegral.integral_congr hrew]
    have hts := htan_sub (fun u => formY W (((z₀.re + ρ : ℝ) : ℂ) + ((z₀.im + u : ℝ) : ℂ) * Complex.I)) (0 * (Real.pi / 2))
      ((hbd_cont_y (z₀.re + ρ) (by simp; linarith)).comp (continuous_const.add continuous_id).continuousOn
        fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    rw [hts]
    simpa [sub_eq_add_neg, add_comm, add_left_comm] using
      intervalIntegral.integral_comp_add_left
        (fun y : ℝ => formY W (((z₀.re + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) z₀.im (a := -ρ) (b := ρ)
  have hq1_out :
      ∫ θ in (1 * (Real.pi / 2) - Real.pi / 4)..(1 * (Real.pi / 2) + Real.pi / 4),
        (ωt (ρ / Real.cos (θ - 1 * (Real.pi / 2))) θ +
          deriv (fun s => ρ / Real.cos (s - 1 * (Real.pi / 2))) θ *
          ωr (ρ / Real.cos (θ - 1 * (Real.pi / 2))) θ) =
      -∫ x in (z₀.re - ρ)..(z₀.re + ρ), formX W ((x : ℂ) + ((z₀.im + ρ : ℝ) : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_congr fun θ hθ => by
      have ho := houter_eval 1 θ (by rwa [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ)
      simpa only [Fin.val_one, Nat.cast_one] using ho]
    have hrew : ∀ θ ∈ Set.uIcc (1 * (Real.pi / 2) - Real.pi / 4) (1 * (Real.pi / 2) + Real.pi / 4),
        (ρ / Real.cos (θ - 1 * (Real.pi / 2)) ^ 2) *
          (-Real.sin (1 * (Real.pi / 2)) * formX W (Φ (ρ / Real.cos (θ - 1 * (Real.pi / 2))) θ) +
           Real.cos (1 * (Real.pi / 2)) * formY W (Φ (ρ / Real.cos (θ - 1 * (Real.pi / 2))) θ)) =
        (ρ / Real.cos (θ - 1 * (Real.pi / 2)) ^ 2) *
          (-formX W (((z₀.re - ρ * Real.tan (θ - 1 * (Real.pi / 2)) : ℝ) : ℂ) + ((z₀.im + ρ : ℝ) : ℂ) * Complex.I)) := by
      intro θ hθ; rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcn : Real.cos (θ - Real.pi / 2) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne'
      simp only [one_mul, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_mul, add_zero, neg_one_mul]
      congr 3; apply Complex.ext
      · rw [hΦ_re, show Real.cos θ = -Real.sin (θ - Real.pi / 2) by
          have := Real.cos_add_pi_div_two (θ - Real.pi / 2); rwa [show θ - Real.pi / 2 + Real.pi / 2 = θ by ring] at this]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
        rw [Real.tan_eq_sin_div_cos]; ring
      · rw [hΦ_im, show Real.sin θ = Real.cos (θ - Real.pi / 2) by
          have := Real.sin_add_pi_div_two (θ - Real.pi / 2); rwa [show θ - Real.pi / 2 + Real.pi / 2 = θ by ring] at this]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
        rw [div_mul_cancel₀ _ hcn]
    rw [intervalIntegral.integral_congr hrew]
    have hts := htan_sub (fun u => -formX W (((z₀.re - u : ℝ) : ℂ) + ((z₀.im + ρ : ℝ) : ℂ) * Complex.I)) (1 * (Real.pi / 2))
      (((hbd_cont_x (z₀.im + ρ) (by simp [abs_of_pos (lt_trans ht htρ)])).comp (continuous_const.sub continuous_id).continuousOn
        fun u hu => by dsimp only [Pi.sub_apply, id]; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩).neg)
    rw [hts]
    rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => formX W ((x : ℂ) + ((z₀.im + ρ : ℝ) : ℂ) * Complex.I)) z₀.re]
    simp [sub_eq_add_neg, add_comm]
  have hq2_out :
      ∫ θ in (2 * (Real.pi / 2) - Real.pi / 4)..(2 * (Real.pi / 2) + Real.pi / 4),
        (ωt (ρ / Real.cos (θ - 2 * (Real.pi / 2))) θ +
          deriv (fun s => ρ / Real.cos (s - 2 * (Real.pi / 2))) θ *
          ωr (ρ / Real.cos (θ - 2 * (Real.pi / 2))) θ) =
      -∫ y in (z₀.im - ρ)..(z₀.im + ρ), formY W (((z₀.re - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_congr fun θ hθ => by
      have ho := houter_eval 2 θ (by rwa [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ)
      simpa only [Fin.val_two, Nat.cast_ofNat] using ho]
    have hrew : ∀ θ ∈ Set.uIcc (2 * (Real.pi / 2) - Real.pi / 4) (2 * (Real.pi / 2) + Real.pi / 4),
        (ρ / Real.cos (θ - 2 * (Real.pi / 2)) ^ 2) *
          (-Real.sin (2 * (Real.pi / 2)) * formX W (Φ (ρ / Real.cos (θ - 2 * (Real.pi / 2))) θ) +
           Real.cos (2 * (Real.pi / 2)) * formY W (Φ (ρ / Real.cos (θ - 2 * (Real.pi / 2))) θ)) =
        (ρ / Real.cos (θ - 2 * (Real.pi / 2)) ^ 2) *
          (-formY W (((z₀.re - ρ : ℝ) : ℂ) + ((z₀.im - ρ * Real.tan (θ - 2 * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I)) := by
      intro θ hθ; rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcn : Real.cos (θ - Real.pi) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne'
      rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, Real.cos_pi, neg_zero, zero_mul, zero_add, neg_one_mul]
      congr 3; apply Complex.ext
      · rw [hΦ_re, show Real.cos θ = -Real.cos (θ - Real.pi) by
          have := Real.cos_add_pi (θ - Real.pi); rwa [show θ - Real.pi + Real.pi = θ by ring] at this]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
        rw [mul_neg, div_mul_cancel₀ _ hcn]; ring
      · rw [hΦ_im, show Real.sin θ = -Real.sin (θ - Real.pi) by
          have := Real.sin_add_pi (θ - Real.pi); rwa [show θ - Real.pi + Real.pi = θ by ring] at this]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
        rw [Real.tan_eq_sin_div_cos]; ring
    rw [intervalIntegral.integral_congr hrew]
    have hts := htan_sub (fun u => -formY W (((z₀.re - ρ : ℝ) : ℂ) + ((z₀.im - u : ℝ) : ℂ) * Complex.I)) (2 * (Real.pi / 2))
      (((hbd_cont_y (z₀.re - ρ) (by simp [abs_of_pos (lt_trans ht htρ)])).comp (continuous_const.sub continuous_id).continuousOn
        fun u hu => by dsimp only [Pi.sub_apply, id]; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩).neg)
    rw [hts]
    rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_sub_left (fun y : ℝ => formY W (((z₀.re - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) z₀.im]
    simp [sub_eq_add_neg, add_comm]
  have hq3_out :
      ∫ θ in (3 * (Real.pi / 2) - Real.pi / 4)..(3 * (Real.pi / 2) + Real.pi / 4),
        (ωt (ρ / Real.cos (θ - 3 * (Real.pi / 2))) θ +
          deriv (fun s => ρ / Real.cos (s - 3 * (Real.pi / 2))) θ *
          ωr (ρ / Real.cos (θ - 3 * (Real.pi / 2))) θ) =
      ∫ x in (z₀.re - ρ)..(z₀.re + ρ), formX W ((x : ℂ) + ((z₀.im - ρ : ℝ) : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_congr fun θ hθ => by
      have hv3 : ((3 : Fin 4).val : ℝ) = 3 := by norm_num
      have ho := houter_eval 3 θ (by rw [hv3]; rwa [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ)
      simpa only [hv3] using ho]
    have hrew : ∀ θ ∈ Set.uIcc (3 * (Real.pi / 2) - Real.pi / 4) (3 * (Real.pi / 2) + Real.pi / 4),
        (ρ / Real.cos (θ - 3 * (Real.pi / 2)) ^ 2) *
          (-Real.sin (3 * (Real.pi / 2)) * formX W (Φ (ρ / Real.cos (θ - 3 * (Real.pi / 2))) θ) +
           Real.cos (3 * (Real.pi / 2)) * formY W (Φ (ρ / Real.cos (θ - 3 * (Real.pi / 2))) θ)) =
        (ρ / Real.cos (θ - 3 * (Real.pi / 2)) ^ 2) *
          formX W (((z₀.re + ρ * Real.tan (θ - 3 * (Real.pi / 2)) : ℝ) : ℂ) + ((z₀.im - ρ : ℝ) : ℂ) * Complex.I) := by
      intro θ hθ; rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcn : Real.cos (θ - 3 * (Real.pi / 2)) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne'
      rw [show (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.cos_add_pi,
          Real.sin_pi_div_two, Real.cos_pi_div_two, neg_neg, neg_zero, zero_mul, add_zero, one_mul]
      congr 2; apply Complex.ext
      · rw [hΦ_re, show Real.cos θ = Real.sin (θ - (Real.pi / 2 + Real.pi)) by
          have := Real.cos_add_pi (θ - (Real.pi / 2 + Real.pi) + Real.pi / 2)
          rw [Real.cos_add_pi_div_two, neg_neg, show θ - (Real.pi / 2 + Real.pi) + Real.pi / 2 + Real.pi = θ by ring] at this
          exact this]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
        rw [Real.tan_eq_sin_div_cos]; ring
      · rw [hΦ_im, show Real.sin θ = -Real.cos (θ - (Real.pi / 2 + Real.pi)) by
          have := Real.sin_add_pi (θ - (Real.pi / 2 + Real.pi) + Real.pi / 2)
          rw [Real.sin_add_pi_div_two, show θ - (Real.pi / 2 + Real.pi) + Real.pi / 2 + Real.pi = θ by ring] at this
          exact this]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
        have hcn' : Real.cos (θ - (Real.pi / 2 + Real.pi)) ≠ 0 := by
          rwa [show Real.pi / 2 + Real.pi = 3 * (Real.pi / 2) by ring]
        rw [mul_neg, div_mul_cancel₀ _ hcn']; ring
    rw [intervalIntegral.integral_congr hrew]
    rw [htan_sub (fun u => formX W (((z₀.re + u : ℝ) : ℂ) + ((z₀.im - ρ : ℝ) : ℂ) * Complex.I)) (3 * (Real.pi / 2))
      ((hbd_cont_x (z₀.im - ρ) (by simp [abs_of_pos (lt_trans ht htρ)])).comp (continuous_const.add continuous_id).continuousOn
        fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)]
    simpa [sub_eq_add_neg, add_comm, add_left_comm] using
      intervalIntegral.integral_comp_add_left
        (fun x : ℝ => formX W ((x : ℂ) + ((z₀.im - ρ : ℝ) : ℂ) * Complex.I)) z₀.re (a := -ρ) (b := ρ)
  -- 4. Sum the 4 quadrants: radial terms telescope to 0!
  have h0 := hquad 0; have h1 := hquad 1; have h2 := hquad 2; have h3 := hquad 3
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 h3
  have hval3 : ((3 : Fin 4).val : ℝ) = 3 := by norm_num
  rw [hval3] at h3
  have hcos_eq1 : Real.cos (Real.pi / 4) = Real.cos (-Real.pi / 4) := by rw [neg_div, Real.cos_neg]
  have hrad_01 :
      ∫ r in t..(ρ / Real.cos (0 * (Real.pi / 2) + Real.pi / 4 - 0 * (Real.pi / 2))), ωr r (0 * (Real.pi / 2) + Real.pi / 4) =
      ∫ r in t..(ρ / Real.cos (1 * (Real.pi / 2) - Real.pi / 4 - 1 * (Real.pi / 2))), ωr r (1 * (Real.pi / 2) - Real.pi / 4) := by
    rw [show 0 * (Real.pi / 2) + Real.pi / 4 - 0 * (Real.pi / 2) = Real.pi / 4 by ring,
        show 1 * (Real.pi / 2) - Real.pi / 4 - 1 * (Real.pi / 2) = -Real.pi / 4 by ring, hcos_eq1,
        show 0 * (Real.pi / 2) + Real.pi / 4 = 1 * (Real.pi / 2) - Real.pi / 4 by ring]
  have hrad_12 :
      ∫ r in t..(ρ / Real.cos (1 * (Real.pi / 2) + Real.pi / 4 - 1 * (Real.pi / 2))), ωr r (1 * (Real.pi / 2) + Real.pi / 4) =
      ∫ r in t..(ρ / Real.cos (2 * (Real.pi / 2) - Real.pi / 4 - 2 * (Real.pi / 2))), ωr r (2 * (Real.pi / 2) - Real.pi / 4) := by
    rw [show 1 * (Real.pi / 2) + Real.pi / 4 - 1 * (Real.pi / 2) = Real.pi / 4 by ring,
        show 2 * (Real.pi / 2) - Real.pi / 4 - 2 * (Real.pi / 2) = -Real.pi / 4 by ring, hcos_eq1,
        show 1 * (Real.pi / 2) + Real.pi / 4 = 2 * (Real.pi / 2) - Real.pi / 4 by ring]
  have hrad_23 :
      ∫ r in t..(ρ / Real.cos (2 * (Real.pi / 2) + Real.pi / 4 - 2 * (Real.pi / 2))), ωr r (2 * (Real.pi / 2) + Real.pi / 4) =
      ∫ r in t..(ρ / Real.cos (3 * (Real.pi / 2) - Real.pi / 4 - 3 * (Real.pi / 2))), ωr r (3 * (Real.pi / 2) - Real.pi / 4) := by
    rw [show 2 * (Real.pi / 2) + Real.pi / 4 - 2 * (Real.pi / 2) = Real.pi / 4 by ring,
        show 3 * (Real.pi / 2) - Real.pi / 4 - 3 * (Real.pi / 2) = -Real.pi / 4 by ring, hcos_eq1,
        show 2 * (Real.pi / 2) + Real.pi / 4 = 3 * (Real.pi / 2) - Real.pi / 4 by ring]
  have hrad_30 :
      ∫ r in t..(ρ / Real.cos (3 * (Real.pi / 2) + Real.pi / 4 - 3 * (Real.pi / 2))), ωr r (3 * (Real.pi / 2) + Real.pi / 4) =
      ∫ r in t..(ρ / Real.cos (0 * (Real.pi / 2) - Real.pi / 4 - 0 * (Real.pi / 2))), ωr r (0 * (Real.pi / 2) - Real.pi / 4) := by
    have hper : ∀ r, ωr r (3 * (Real.pi / 2) + Real.pi / 4) = ωr r (0 * (Real.pi / 2) - Real.pi / 4) := fun r => by
      have ha : 3 * (Real.pi / 2) + Real.pi / 4 = (0 * (Real.pi / 2) - Real.pi / 4) + 2 * Real.pi := by ring
      rw [ha]; dsimp [ωr, Φ]
      rw [Real.cos_add_two_pi, Real.sin_add_two_pi,
          show Complex.I * (((0 * (Real.pi / 2) - Real.pi / 4) + 2 * Real.pi : ℝ) : ℂ) =
            Complex.I * ((0 * (Real.pi / 2) - Real.pi / 4 : ℝ) : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hlim : ρ / Real.cos (3 * (Real.pi / 2) + Real.pi / 4 - 3 * (Real.pi / 2)) =
        ρ / Real.cos (0 * (Real.pi / 2) - Real.pi / 4 - 0 * (Real.pi / 2)) := by
      rw [show 3 * (Real.pi / 2) + Real.pi / 4 - 3 * (Real.pi / 2) = Real.pi / 4 by ring,
          show 0 * (Real.pi / 2) - Real.pi / 4 - 0 * (Real.pi / 2) = -Real.pi / 4 by ring, hcos_eq1]
    rw [hlim]; exact intervalIntegral.integral_congr fun r _ => hper r
  have hinner_all := mv1_inner_sum_val hW z₀ ht htρ hnz hdisc_A
  dsimp only at hinner_all
  have hB_total := mv1_polar_to_rectB hW z₀ ht htρ
  dsimp only at hB_total
  push_cast at h0 h1 h2 h3
  dsimp only [ωt, Φ] at h0 h1 h2 h3
  unfold sqBd
  linarith [h0, h1, h2, h3, hq0_out, hq1_out, hq2_out, hq3_out, hrad_01, hrad_12, hrad_23, hrad_30,
    hinner_all, hB_total]

/-- Multi-zero rectangle flux formula: for any rectangle `[x₀, x₁] × [y₀, y₁]` whose boundary
avoids all zeros of `W.1` and whose interior contains a finite zero set `S`,
`2 π ∑ w ∈ S, d w = sqBd W x₀ y₀ x₁ y₁ + rectB W x₀ y₀ x₁ y₁`. -/
theorem rect_winding_sum {W : Field} (hW : okS W) {x₀ y₀ x₁ y₁ : ℝ}
    (hx : x₀ < x₁) (hy : y₀ < y₁) {S : Finset ℂ} {d : ℂ → ℝ}
    (hS_in : ∀ w ∈ S, x₀ < w.re ∧ w.re < x₁ ∧ y₀ < w.im ∧ w.im < y₁)
    (hzero_iff : ∀ x ∈ Set.Icc x₀ x₁, ∀ y ∈ Set.Icc y₀ y₁,
      W.1 ((x : ℂ) + (y : ℂ) * Complex.I) = 0 → ((x : ℂ) + (y : ℂ) * Complex.I) ∈ S)
    (hd_eq : ∀ w ∈ S, ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Set.Ioo 0 r, windingNum W.1 w t = d w) :
    2 * Real.pi * ∑ w ∈ S, d w = sqBd W x₀ y₀ x₁ y₁ + rectB W x₀ y₀ x₁ y₁ := by
  -- Build a strict finite partition `xs : 0..m` of `[x₀, x₁]` and `ys : 0..n` of `[y₀, y₁]`
  -- separating all distinct x- and y-coordinates of `S` (and avoiding all of them on cut lines).
  have hsingle : ∀ {a b c d₀ : ℝ} {w : ℂ}, a < w.re → w.re < b → c < w.im → w.im < d₀ →
      (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d₀,
        W.1 ((x : ℂ) + (y : ℂ) * Complex.I) = 0 → ((x : ℂ) + (y : ℂ) * Complex.I) = w) →
      ∀ dv : ℝ, (∃ r : ℝ, 0 < r ∧ ∀ t ∈ Set.Ioo 0 r, windingNum W.1 w t = dv) →
      2 * Real.pi * dv = sqBd W a c b d₀ + rectB W a c b d₀ := by
    intro a b c d₀ w haw hwb hcw hwd huniq dv ⟨r, hr, hdw⟩
    set ρ := min (min (w.re - a) (b - w.re)) (min (w.im - c) (d₀ - w.im)) / 2
    have hρ : 0 < ρ := by positivity
    set t := min (r / 2) (ρ / 2)
    have ht : 0 < t := lt_min (by positivity) (by positivity)
    have htρ : t < ρ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hsq := winding_square_eq hW w ht htρ (fun z hzr hzi hne hz0 => by
      have hx_m : z.re ∈ Set.Icc a b := by
        have ha := abs_le.mp hzr; dsimp only [ρ] at ha
        have h1 := min_le_left (min (w.re - a) (b - w.re)) (min (w.im - c) (d₀ - w.im))
        have h2 := min_le_left (w.re - a) (b - w.re); have h3 := min_le_right (w.re - a) (b - w.re)
        exact ⟨by linarith, by linarith⟩
      have hy_m : z.im ∈ Set.Icc c d₀ := by
        have ha := abs_le.mp hzi; dsimp only [ρ] at ha
        have h1 := min_le_right (min (w.re - a) (b - w.re)) (min (w.im - c) (d₀ - w.im))
        have h2 := min_le_left (w.im - c) (d₀ - w.im); have h3 := min_le_right (w.im - c) (d₀ - w.im)
        exact ⟨by linarith, by linarith⟩
      exact hne (by rw [← Complex.re_add_im z]; exact huniq z.re hx_m z.im hy_m (by rwa [Complex.re_add_im])))
    rw [hdw t ⟨ht, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩] at hsq
    -- Decompose `[a, b] × [c, d₀] \ (w.re - ρ, w.re + ρ) × (w.im - ρ, w.im + ρ)` into 4 zero-free rectangles!
    set xl := w.re - ρ; set xr := w.re + ρ; set yb := w.im - ρ; set yt := w.im + ρ
    have hxl_gt : a < xl := by dsimp only [xl, ρ]; have := min_le_left (min (w.re - a) (b - w.re)) (min (w.im - c) (d₀ - w.im)); have := min_le_left (w.re - a) (b - w.re); linarith
    have hxr_lt : xr < b := by dsimp only [xr, ρ]; have := min_le_left (min (w.re - a) (b - w.re)) (min (w.im - c) (d₀ - w.im)); have := min_le_right (w.re - a) (b - w.re); linarith
    have hyb_gt : c < yb := by dsimp only [yb, ρ]; have := min_le_right (min (w.re - a) (b - w.re)) (min (w.im - c) (d₀ - w.im)); have := min_le_left (w.im - c) (d₀ - w.im); linarith
    have hyt_lt : yt < d₀ := by dsimp only [yt, ρ]; have := min_le_right (min (w.re - a) (b - w.re)) (min (w.im - c) (d₀ - w.im)); have := min_le_right (w.im - c) (d₀ - w.im); linarith
    have hL := sqBd_add_rectB_eq_zero hW hxl_gt.le (by linarith : c ≤ d₀) fun x hx_m y hy_m hz => by
      have := congrArg Complex.re (huniq x ⟨hx_m.1, by linarith [hx_m.2]⟩ y hy_m hz); simp at this; dsimp only [xl] at hx_m; linarith [hx_m.2]
    have hR := sqBd_add_rectB_eq_zero hW hxr_lt.le (by linarith : c ≤ d₀) fun x hx_m y hy_m hz => by
      have := congrArg Complex.re (huniq x ⟨by linarith [hx_m.1], hx_m.2⟩ y hy_m hz); simp at this; dsimp only [xr] at hx_m; linarith [hx_m.1]
    have hB := sqBd_add_rectB_eq_zero hW (by linarith : xl ≤ xr) hyb_gt.le fun x hx_m y hy_m hz => by
      have := congrArg Complex.im (huniq x ⟨by linarith [hx_m.1], by linarith [hx_m.2]⟩ y ⟨hy_m.1, by linarith [hy_m.2]⟩ hz); simp at this; dsimp only [yb] at hy_m; linarith [hy_m.2]
    have hT := sqBd_add_rectB_eq_zero hW (by linarith : xl ≤ xr) hyt_lt.le fun x hx_m y hy_m hz => by
      have := congrArg Complex.im (huniq x ⟨by linarith [hx_m.1], by linarith [hx_m.2]⟩ y ⟨by linarith [hy_m.1], hy_m.2⟩ hz); simp at this; dsimp only [yt] at hy_m; linarith [hy_m.1]
    have hadd_sq : sqBd W a c b d₀ =
        sqBd W a c xl d₀ + sqBd W xr c b d₀ + sqBd W xl c xr yb + sqBd W xl yt xr d₀ + sqBd W xl yb xr yt := by
      have hcx : ∀ y : ℝ, |y - w.im| = ρ ∨ y = c ∨ y = d₀ →
          IntervalIntegrable (fun x => formX W ((x : ℂ) + (y : ℂ) * Complex.I)) volume a xl ∧
          IntervalIntegrable (fun x => formX W ((x : ℂ) + (y : ℂ) * Complex.I)) volume xl xr ∧
          IntervalIntegrable (fun x => formX W ((x : ℂ) + (y : ℂ) * Complex.I)) volume xr b := by
        intro y hy_c
        have hnz_y : ∀ x ∈ Set.Icc a b, W.1 ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := fun x hx_m hz => by
          have hy_in : y ∈ Set.Icc c d₀ := by
            rcases hy_c with h | rfl | rfl
            · have ha := abs_le.mp h.le
              have hm := min_le_right (min (w.re - a) (b - w.re)) (min (w.im - c) (d₀ - w.im))
              have h1 := min_le_left (w.im - c) (d₀ - w.im); have h2 := min_le_right (w.im - c) (d₀ - w.im)
              dsimp only [ρ] at ha; exact ⟨by linarith, by linarith⟩
            · exact ⟨le_rfl, by linarith⟩
            · exact ⟨by linarith, le_rfl⟩
          have := congrArg Complex.im (huniq x hx_m y hy_in hz)
          simp at this; rcases hy_c with h | rfl | rfl
          · rw [this, sub_self, abs_zero] at h; linarith
          · linarith
          · linarith
        have hc : ContinuousOn (fun x : ℝ => formX W ((x : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc a b) := fun (x : ℝ) hx_m =>
          ((form_contDiffAt hW (hnz_y x hx_m)).1.continuousAt.comp
            (f := fun s : ℝ => (s : ℂ) + (y : ℂ) * Complex.I)
            (by fun_prop : Continuous fun s : ℝ => (s : ℂ) + (y : ℂ) * Complex.I).continuousAt).continuousWithinAt
        exact ⟨(hc.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hxl_gt.le,
               (hc.mono (Set.Icc_subset_Icc hxl_gt.le (by linarith))).intervalIntegrable_of_Icc (by linarith),
               (hc.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hxr_lt.le⟩
      have hcy : ∀ x : ℝ, |x - w.re| = ρ →
          IntervalIntegrable (fun y => formY W ((x : ℂ) + (y : ℂ) * Complex.I)) volume c yb ∧
          IntervalIntegrable (fun y => formY W ((x : ℂ) + (y : ℂ) * Complex.I)) volume yb yt ∧
          IntervalIntegrable (fun y => formY W ((x : ℂ) + (y : ℂ) * Complex.I)) volume yt d₀ := by
        intro x hx_c
        have hx_in : x ∈ Set.Icc a b := by
          have ha := abs_le.mp hx_c.le
          have hm := min_le_left (min (w.re - a) (b - w.re)) (min (w.im - c) (d₀ - w.im))
          have h1 := min_le_left (w.re - a) (b - w.re); have h2 := min_le_right (w.re - a) (b - w.re)
          dsimp only [ρ] at ha; exact ⟨by linarith, by linarith⟩
        have hnz_x : ∀ y ∈ Set.Icc c d₀, W.1 ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := fun y hy_m hz => by
          have := congrArg Complex.re (huniq x hx_in y hy_m hz)
          simp at this; rw [this, sub_self, abs_zero] at hx_c; linarith
        have hc : ContinuousOn (fun y : ℝ => formY W ((x : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc c d₀) := fun (y : ℝ) hy_m =>
          ((form_contDiffAt hW (hnz_x y hy_m)).2.continuousAt.comp
            (f := fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I)
            (by fun_prop : Continuous fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I).continuousAt).continuousWithinAt
        exact ⟨(hc.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hyb_gt.le,
               (hc.mono (Set.Icc_subset_Icc hyb_gt.le (by linarith))).intervalIntegrable_of_Icc (by linarith),
               (hc.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hyt_lt.le⟩
      have hx_c := hcx c (Or.inr (Or.inl rfl))
      have hx_d := hcx d₀ (Or.inr (Or.inr rfl))
      have hy_l := hcy xl (by simp [xl, abs_of_neg (neg_lt_zero.mpr hρ)])
      have hy_r := hcy xr (by simp [xr, abs_of_pos hρ])
      unfold sqBd
      have s1 := intervalIntegral.integral_add_adjacent_intervals hx_c.1 hx_c.2.1
      have s2 := intervalIntegral.integral_add_adjacent_intervals (hx_c.1.trans hx_c.2.1) hx_c.2.2
      have s3 := intervalIntegral.integral_add_adjacent_intervals hx_d.1 hx_d.2.1
      have s4 := intervalIntegral.integral_add_adjacent_intervals (hx_d.1.trans hx_d.2.1) hx_d.2.2
      have s5 := intervalIntegral.integral_add_adjacent_intervals hy_l.1 hy_l.2.1
      have s6 := intervalIntegral.integral_add_adjacent_intervals (hy_l.1.trans hy_l.2.1) hy_l.2.2
      have s7 := intervalIntegral.integral_add_adjacent_intervals hy_r.1 hy_r.2.1
      have s8 := intervalIntegral.integral_add_adjacent_intervals (hy_r.1.trans hy_r.2.1) hy_r.2.2
      linarith
    have hadd_B : rectB W a c b d₀ =
        rectB W a c xl d₀ + rectB W xr c b d₀ + rectB W xl c xr yb + rectB W xl yt xr d₀ + rectB W xl yb xr yt := by
      have hBc : Continuous (fun p : ℝ × ℝ => B W ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) :=
        (contDiff_B hW).continuous.comp ((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
      have hix : ∀ u v : ℝ, Continuous (fun x : ℝ => ∫ y in u..v, B W ((x : ℂ) + (y : ℂ) * Complex.I)) :=
        fun u v => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := volume) (f := fun x y : ℝ => B W ((x : ℂ) + (y : ℂ) * Complex.I)) hBc u v
      unfold rectB
      have ha1 := (intervalIntegral.integral_add_adjacent_intervals
        ((hix c d₀).intervalIntegrable (μ := volume) a xl)
        ((hix c d₀).intervalIntegrable (μ := volume) xl b)).symm
      have ha2 := (intervalIntegral.integral_add_adjacent_intervals
        ((hix c d₀).intervalIntegrable (μ := volume) xl xr)
        ((hix c d₀).intervalIntegrable (μ := volume) xr b)).symm
      have hmid : ∫ x in xl..xr, ∫ y in c..d₀, B W ((x : ℂ) + (y : ℂ) * Complex.I) =
          (∫ x in xl..xr, ∫ y in c..yb, B W ((x : ℂ) + (y : ℂ) * Complex.I)) +
          (∫ x in xl..xr, ∫ y in yb..yt, B W ((x : ℂ) + (y : ℂ) * Complex.I)) +
          (∫ x in xl..xr, ∫ y in yt..d₀, B W ((x : ℂ) + (y : ℂ) * Complex.I)) := by
        have hp1 := (intervalIntegral.integral_add
          ((hix c yb).intervalIntegrable (μ := volume) xl xr)
          ((hix yb yt).intervalIntegrable (μ := volume) xl xr)).symm
        have hp2 := (intervalIntegral.integral_add
          (((hix c yb).intervalIntegrable (μ := volume) xl xr).add ((hix yb yt).intervalIntegrable (μ := volume) xl xr))
          ((hix yt d₀).intervalIntegrable (μ := volume) xl xr)).symm
        refine (intervalIntegral.integral_congr fun x _ => ?_).trans (hp2.symm.trans (by rw [hp1.symm]))
        have hcy : Continuous (fun y : ℝ => B W ((x : ℂ) + (y : ℂ) * Complex.I)) :=
          (contDiff_B hW).continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        have s1 := (intervalIntegral.integral_add_adjacent_intervals
          (hcy.intervalIntegrable (μ := volume) c yb)
          (hcy.intervalIntegrable (μ := volume) yb yt)).symm
        have s2 := (intervalIntegral.integral_add_adjacent_intervals
          (hcy.intervalIntegrable (μ := volume) c yt)
          (hcy.intervalIntegrable (μ := volume) yt d₀)).symm
        linarith
      linarith
    linarith
  -- Induction on `S.card`: cut horizontally or vertically to split `S` into two strictly smaller sets!
  have hgen : ∀ (n : ℕ) (a b c d₀ : ℝ) (T : Finset ℂ), T.card ≤ n → a < b → c < d₀ →
      (∀ w ∈ T, a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d₀) →
      (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d₀,
        W.1 ((x : ℂ) + (y : ℂ) * Complex.I) = 0 → ((x : ℂ) + (y : ℂ) * Complex.I) ∈ T) →
      (∀ w ∈ T, ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Set.Ioo 0 r, windingNum W.1 w t = d w) →
      2 * Real.pi * ∑ w ∈ T, d w = sqBd W a c b d₀ + rectB W a c b d₀ := by
    intro n; induction n with
    | zero =>
      intro a b c d₀ T hcard hab hcd _ huniq _
      have he : T = ∅ := Finset.card_eq_zero.mp (by omega)
      subst he; simp only [Finset.sum_empty, mul_zero]
      exact (sqBd_add_rectB_eq_zero hW hab.le hcd.le fun x hx_m y hy_m hz => by
        simpa using huniq x hx_m y hy_m hz).symm
    | succ n ih =>
      intro a b c d₀ T hcard hab hcd hTin huniq hdw
      by_cases h1 : T.card ≤ 1
      · by_cases h0 : T.card = 0
        · have he : T = ∅ := Finset.card_eq_zero.mp h0
          subst he; simp only [Finset.sum_empty, mul_zero]
          exact (sqBd_add_rectB_eq_zero hW hab.le hcd.le fun x hx_m y hy_m hz => by
            simpa using huniq x hx_m y hy_m hz).symm
        · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by omega : T.card = 1)
          simp only [Finset.sum_singleton]
          have hw := hTin w (Finset.mem_singleton_self w)
          exact hsingle hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
            (fun x hx_m y hy_m hz => Finset.mem_singleton.mp (huniq x hx_m y hy_m hz))
            (d w) (hdw w (Finset.mem_singleton_self w))
      · have h2 : 2 ≤ T.card := by omega
        obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
        have hcut_x : ∀ (m : ℝ), a < m → m < b → (∀ w ∈ T, w.re ≠ m) →
            (T.filter fun w => w.re < m).Nonempty → (T.filter fun w => m < w.re).Nonempty →
            2 * Real.pi * ∑ w ∈ T, d w = sqBd W a c b d₀ + rectB W a c b d₀ := by
          intro m ham hmb hno hne1 hne2
          set T1 := T.filter fun w => w.re < m
          set T2 := T.filter fun w => m < w.re
          have hdisj : Disjoint T1 T2 := Finset.disjoint_left.mpr fun w h1 h2 => by
            linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
          have hunion : T1 ∪ T2 = T := by
            ext w; simp only [Finset.mem_union, Finset.mem_filter, T1, T2]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h; rcases lt_or_gt_of_ne (hno w h) with hl | hg; exact Or.inl ⟨h, hl⟩; exact Or.inr ⟨h, hg⟩
          have hc1 : T1.card ≤ n := by
            have := Finset.card_union_of_disjoint hdisj; rw [hunion] at this
            have := Finset.card_pos.mpr hne2; omega
          have hc2 : T2.card ≤ n := by
            have := Finset.card_union_of_disjoint hdisj; rw [hunion] at this
            have := Finset.card_pos.mpr hne1; omega
          have ih1 := ih a m c d₀ T1 hc1 ham hcd
            (fun w hw => ⟨(hTin w (Finset.mem_filter.mp hw).1).1, (Finset.mem_filter.mp hw).2,
              (hTin w (Finset.mem_filter.mp hw).1).2.2.1, (hTin w (Finset.mem_filter.mp hw).1).2.2.2⟩)
            (fun x hx_m y hy_m hz => by
              have hm := huniq x ⟨hx_m.1, by linarith [hx_m.2]⟩ y hy_m hz
              refine Finset.mem_filter.mpr ⟨hm, ?_⟩
              exact lt_of_le_of_ne (by simpa using hx_m.2) (hno _ hm))
            (fun w hw => hdw w (Finset.mem_filter.mp hw).1)
          have ih2 := ih m b c d₀ T2 hc2 hmb hcd
            (fun w hw => ⟨(Finset.mem_filter.mp hw).2, (hTin w (Finset.mem_filter.mp hw).1).2.1,
              (hTin w (Finset.mem_filter.mp hw).1).2.2.1, (hTin w (Finset.mem_filter.mp hw).1).2.2.2⟩)
            (fun x hx_m y hy_m hz => by
              have hm := huniq x ⟨by linarith [hx_m.1], hx_m.2⟩ y hy_m hz
              refine Finset.mem_filter.mpr ⟨hm, ?_⟩
              exact lt_of_le_of_ne (by simpa using hx_m.1) (hno _ hm).symm)
            (fun w hw => hdw w (Finset.mem_filter.mp hw).1)
          have hsum_T : ∑ w ∈ T, d w = ∑ w ∈ T1, d w + ∑ w ∈ T2, d w := by
            rw [← hunion, Finset.sum_union hdisj]
          have hadd_sq : sqBd W a c b d₀ = sqBd W a c m d₀ + sqBd W m c b d₀ := by
            have hcx : ∀ y : ℝ, y = c ∨ y = d₀ →
                IntervalIntegrable (fun x => formX W ((x : ℂ) + (y : ℂ) * Complex.I)) volume a m ∧
                IntervalIntegrable (fun x => formX W ((x : ℂ) + (y : ℂ) * Complex.I)) volume m b := by
              intro y hy_c
              have hc : ContinuousOn (fun x : ℝ => formX W ((x : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc a b) := fun (x : ℝ) hx_m =>
                ((form_contDiffAt hW fun hz => by
                  have hm := hTin _ (huniq x hx_m y (by rcases hy_c with rfl | rfl; exact ⟨le_rfl, hcd.le⟩; exact ⟨hcd.le, le_rfl⟩) hz)
                  simp at hm; rcases hy_c with rfl | rfl <;> linarith [hm.2.2.1, hm.2.2.2]).1.continuousAt.comp
                  (by fun_prop : Continuous fun s : ℝ => (s : ℂ) + (y : ℂ) * Complex.I).continuousAt).continuousWithinAt
              exact ⟨(hc.mono (Set.Icc_subset_Icc le_rfl hmb.le)).intervalIntegrable_of_Icc ham.le,
                     (hc.mono (Set.Icc_subset_Icc ham.le le_rfl)).intervalIntegrable_of_Icc hmb.le⟩
            unfold sqBd
            have s1 := intervalIntegral.integral_add_adjacent_intervals (hcx c (Or.inl rfl)).1 (hcx c (Or.inl rfl)).2
            have s2 := intervalIntegral.integral_add_adjacent_intervals (hcx d₀ (Or.inr rfl)).1 (hcx d₀ (Or.inr rfl)).2
            linarith
          have hadd_B : rectB W a c b d₀ = rectB W a c m d₀ + rectB W m c b d₀ := by
            have hBc : Continuous (fun p : ℝ × ℝ => B W ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) :=
              (cont_of_sm (contDiff_B hW)).comp (by fun_prop)
            have hix : Continuous (fun x : ℝ => ∫ y in c..d₀, B W ((x : ℂ) + (y : ℂ) * Complex.I)) :=
              intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
                (f := fun x y : ℝ => B W ((x : ℂ) + (y : ℂ) * Complex.I)) hBc c d₀
            unfold rectB
            exact (intervalIntegral.integral_add_adjacent_intervals (hix.intervalIntegrable a m) (hix.intervalIntegrable m b)).symm
          rw [hsum_T, hadd_sq, hadd_B]; linarith
        by_cases hrx : w₁.re ≠ w₂.re
        · -- Split strictly between two consecutive distinct x-coordinates!
          let xs := T.image Complex.re
          have hxs_card : 2 ≤ xs.card :=
            Finset.one_lt_card.mpr ⟨w₁.re, Finset.mem_image_of_mem _ hw₁, w₂.re, Finset.mem_image_of_mem _ hw₂, hrx⟩
          let L := xs.sort (· ≤ ·)
          have hL_len : L.length = xs.card := Finset.length_sort _
          have hL_sorted : L.Pairwise (· < ·) :=
            ((xs.pairwise_sort (· ≤ ·)).and (xs.sort_nodup (· ≤ ·))).imp
              fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
          have hlt01 : L[0]'(by omega) < L[1]'(by omega) :=
            List.pairwise_iff_getElem.mp hL_sorted 0 1 (by omega) (by omega) (by omega)
          set m := (L[0]'(by omega) + L[1]'(by omega)) / 2
          have h0m : L[0]'(by omega) ∈ xs := (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem (l := L) (n := 0) (by omega))
          have h1m : L[1]'(by omega) ∈ xs := (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem (l := L) (n := 1) (by omega))
          obtain ⟨u₀, hu₀, hu₀_re⟩ := Finset.mem_image.mp h0m
          obtain ⟨u₁, hu₁, hu₁_re⟩ := Finset.mem_image.mp h1m
          refine hcut_x m (by dsimp only [m]; linarith [(hTin u₀ hu₀).1]) (by dsimp only [m]; linarith [(hTin u₁ hu₁).2.1])
            (fun w hw heq => by
              have hmem : w.re ∈ L := (Finset.mem_sort (r := (· ≤ ·))).mpr (Finset.mem_image_of_mem Complex.re hw)
              obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
              rcases k with _ | _ | k
              · dsimp only [m] at heq; linarith
              · dsimp only [m] at heq; linarith
              · have := List.pairwise_iff_getElem.mp hL_sorted 1 (k + 2) (by omega) hk (by omega)
                dsimp only [m] at heq; linarith)
            ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, by dsimp only [m]; linarith⟩⟩
            ⟨u₁, Finset.mem_filter.mpr ⟨hu₁, by dsimp only [m]; linarith⟩⟩
        · push Not at hrx
          have hry : w₁.im ≠ w₂.im := fun h => hne (Complex.ext hrx h)
          let ys := T.image Complex.im
          have hys_card : 2 ≤ ys.card :=
            Finset.one_lt_card.mpr ⟨w₁.im, Finset.mem_image_of_mem _ hw₁, w₂.im, Finset.mem_image_of_mem _ hw₂, hry⟩
          let L := ys.sort (· ≤ ·)
          have hL_len : L.length = ys.card := Finset.length_sort _
          have hL_sorted : L.Pairwise (· < ·) :=
            ((ys.pairwise_sort (· ≤ ·)).and (ys.sort_nodup (· ≤ ·))).imp
              fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
          have hlt01 : L[0]'(by omega) < L[1]'(by omega) :=
            List.pairwise_iff_getElem.mp hL_sorted 0 1 (by omega) (by omega) (by omega)
          set m := (L[0]'(by omega) + L[1]'(by omega)) / 2
          obtain ⟨u₀, hu₀, hu₀_im⟩ := Finset.mem_image.mp ((Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem (l := L) (n := 0) (by omega)))
          obtain ⟨u₁, hu₁, hu₁_im⟩ := Finset.mem_image.mp ((Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem (l := L) (n := 1) (by omega)))
          have hno : ∀ w ∈ T, w.im ≠ m := fun w hw heq => by
            obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (r := (· ≤ ·))).mpr (Finset.mem_image_of_mem Complex.im hw))
            rcases k with _ | _ | k
            · dsimp only [m] at heq; linarith
            · dsimp only [m] at heq; linarith
            · have := List.pairwise_iff_getElem.mp hL_sorted 1 (k + 2) (by omega) hk (by omega)
              dsimp only [m] at heq; linarith
          have hcm : c < m := by dsimp only [m]; linarith [(hTin u₀ hu₀).2.2.1]
          have hmd : m < d₀ := by dsimp only [m]; linarith [(hTin u₁ hu₁).2.2.2]
          set T1 := T.filter fun w => w.im < m
          set T2 := T.filter fun w => m < w.im
          have hdisj : Disjoint T1 T2 := Finset.disjoint_left.mpr fun w h1 h2 => by
            linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
          have hunion : T1 ∪ T2 = T := by
            ext w; simp only [Finset.mem_union, Finset.mem_filter, T1, T2]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h; rcases lt_or_gt_of_ne (hno w h) with hl | hg; exact Or.inl ⟨h, hl⟩; exact Or.inr ⟨h, hg⟩
          have hc1 : T1.card ≤ n := by
            have := Finset.card_union_of_disjoint hdisj; rw [hunion] at this
            have hm_lt : m < u₁.im := by dsimp only [m]; linarith
            have hu1_T2 : u₁ ∈ T2 := Finset.mem_filter.mpr ⟨hu₁, hm_lt⟩
            have := Finset.card_pos.mpr ⟨u₁, hu1_T2⟩; omega
          have hc2 : T2.card ≤ n := by
            have := Finset.card_union_of_disjoint hdisj; rw [hunion] at this
            have hm_gt : u₀.im < m := by dsimp only [m]; linarith
            have hu0_T1 : u₀ ∈ T1 := Finset.mem_filter.mpr ⟨hu₀, hm_gt⟩
            have := Finset.card_pos.mpr ⟨u₀, hu0_T1⟩; omega
          have ih1 := ih a b c m T1 hc1 hab hcm
            (fun w hw => ⟨(hTin w (Finset.mem_filter.mp hw).1).1, (hTin w (Finset.mem_filter.mp hw).1).2.1,
              (hTin w (Finset.mem_filter.mp hw).1).2.2.1, (Finset.mem_filter.mp hw).2⟩)
            (fun x hx_m y hy_m hz => by
              have hm := huniq x hx_m y ⟨hy_m.1, by linarith [hy_m.2]⟩ hz
              exact Finset.mem_filter.mpr ⟨hm, lt_of_le_of_ne (by simpa using hy_m.2) (hno _ hm)⟩)
            (fun w hw => hdw w (Finset.mem_filter.mp hw).1)
          have ih2 := ih a b m d₀ T2 hc2 hab hmd
            (fun w hw => ⟨(hTin w (Finset.mem_filter.mp hw).1).1, (hTin w (Finset.mem_filter.mp hw).1).2.1,
              (Finset.mem_filter.mp hw).2, (hTin w (Finset.mem_filter.mp hw).1).2.2.2⟩)
            (fun x hx_m y hy_m hz => by
              have hm := huniq x hx_m y ⟨by linarith [hy_m.1], hy_m.2⟩ hz
              exact Finset.mem_filter.mpr ⟨hm, lt_of_le_of_ne (by simpa using hy_m.1) (hno _ hm).symm⟩)
            (fun w hw => hdw w (Finset.mem_filter.mp hw).1)
          have hsum_T : ∑ w ∈ T, d w = ∑ w ∈ T1, d w + ∑ w ∈ T2, d w := by
            rw [← hunion, Finset.sum_union hdisj]
          have hadd_sq : sqBd W a c b d₀ = sqBd W a c b m + sqBd W a m b d₀ := by
            have hcy : ∀ x : ℝ, x = a ∨ x = b →
                IntervalIntegrable (fun y => formY W ((x : ℂ) + (y : ℂ) * Complex.I)) volume c m ∧
                IntervalIntegrable (fun y => formY W ((x : ℂ) + (y : ℂ) * Complex.I)) volume m d₀ := by
              intro x hx_c
              have hc : ContinuousOn (fun y : ℝ => formY W ((x : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc c d₀) := fun (y : ℝ) hy_m =>
                ((form_contDiffAt hW fun hz => by
                  have hm := hTin _ (huniq x (by rcases hx_c with rfl | rfl; exact ⟨le_rfl, hab.le⟩; exact ⟨hab.le, le_rfl⟩) y hy_m hz)
                  simp at hm; rcases hx_c with rfl | rfl <;> linarith [hm.1, hm.2.1]).2.continuousAt.comp
                  (by fun_prop : Continuous fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I).continuousAt).continuousWithinAt
              exact ⟨(hc.mono (Set.Icc_subset_Icc le_rfl hmd.le)).intervalIntegrable_of_Icc hcm.le,
                     (hc.mono (Set.Icc_subset_Icc hcm.le le_rfl)).intervalIntegrable_of_Icc hmd.le⟩
            unfold sqBd
            have s1 := intervalIntegral.integral_add_adjacent_intervals (hcy a (Or.inl rfl)).1 (hcy a (Or.inl rfl)).2
            have s2 := intervalIntegral.integral_add_adjacent_intervals (hcy b (Or.inr rfl)).1 (hcy b (Or.inr rfl)).2
            linarith
          have hadd_B : rectB W a c b d₀ = rectB W a c b m + rectB W a m b d₀ := by
            have hBc : Continuous (fun p : ℝ × ℝ => B W ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) :=
              (contDiff_B hW).continuous.comp ((Complex.continuous_ofReal.comp continuous_fst).add
                ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
            have hix : ∀ u v : ℝ, u ≤ v → Continuous (fun x : ℝ => ∫ y in u..v, B W ((x : ℂ) + (y : ℂ) * Complex.I)) :=
              fun u v _ => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
                (f := fun x y : ℝ => B W ((x : ℂ) + (y : ℂ) * Complex.I)) hBc u v
            unfold rectB
            rw [← intervalIntegral.integral_add ((hix c m hcm.le).intervalIntegrable a b) ((hix m d₀ hmd.le).intervalIntegrable a b)]
            refine intervalIntegral.integral_congr fun x _ => ?_
            have hcy : Continuous (fun y : ℝ => B W ((x : ℂ) + (y : ℂ) * Complex.I)) :=
              (contDiff_B hW).continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
            exact (intervalIntegral.integral_add_adjacent_intervals (hcy.intervalIntegrable c m) (hcy.intervalIntegrable m d₀)).symm
          rw [hsum_T, hadd_sq, hadd_B]; linarith
  exact hgen S.card x₀ x₁ y₀ y₁ S le_rfl hx hy hS_in hzero_iff hd_eq

end GeoMV1
