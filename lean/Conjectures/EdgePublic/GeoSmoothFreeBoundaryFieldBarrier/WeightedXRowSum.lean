import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.MollifyExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedX
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXBasis
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXTrunc
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXRow

open MeasureTheory Filter Topology BigOperators

namespace GeoFreeBdy.WeightedX

/-! ### Row-sum positivity of `Lmat`: `∑ j, Lmat i j ≥ (2π)⁻¹ ∫_Ω χ V_i > 0` -/

private lemma dx_comp_real {τ : ℝ → ℝ} {V : ℂ → ℝ} (hτ : Differentiable ℝ τ)
    (hV : Differentiable ℝ V) (z : ℂ) : dx (fun q => τ (V q)) z = deriv τ (V z) * dx V z := by
  have hc : HasFDerivAt (fun q => τ (V q)) (deriv τ (V z) • fderiv ℝ V z) z :=
    (hτ (V z)).hasDerivAt.comp_hasFDerivAt z (hV z).hasFDerivAt
  rw [dx_eq_fderiv hc.differentiableAt, hc.fderiv, smul_apply, smul_eq_mul,
    ← dx_eq_fderiv (hV z)]

private lemma dy_comp_real {τ : ℝ → ℝ} {V : ℂ → ℝ} (hτ : Differentiable ℝ τ)
    (hV : Differentiable ℝ V) (z : ℂ) : dy (fun q => τ (V q)) z = deriv τ (V z) * dy V z := by
  have hc : HasFDerivAt (fun q => τ (V q)) (deriv τ (V z) • fderiv ℝ V z) z :=
    (hτ (V z)).hasDerivAt.comp_hasFDerivAt z (hV z).hasFDerivAt
  rw [dy_eq_fderiv hc.differentiableAt, hc.fderiv, smul_apply, smul_eq_mul,
    ← dy_eq_fderiv (hV z)]

private lemma vol_ac_much {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) :
    volume.restrict Ω ≪ μχ D := by
  obtain ⟨χ_lo, hχ_lo, hχ_bd⟩ := exists_chi_min hΩ D
  refine Measure.AbsolutelyContinuous.mk fun A hAm hA0 => ?_
  unfold μχ at hA0
  rw [withDensity_apply _ hAm, Measure.restrict_restrict hAm] at hA0
  have hle : ENNReal.ofReal ((2 * Real.pi)⁻¹ * χ_lo) * volume (A ∩ Ω) ≤
      ∫⁻ z in A ∩ Ω, ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' (hAm.inter hΩ.1.measurableSet) fun z hz =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hχ_bd z (subset_closure hz.2)) (by positivity))
  have hv0 := (mul_eq_zero.mp (le_antisymm (hle.trans_eq hA0) bot_le)).resolve_left
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rwa [Measure.restrict_apply hAm]

private lemma chi_mul_comp0_int {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    (f : HSpace D) : Integrable (fun z => D.χ z * comp0 f z) (volume.restrict Ω) := by
  obtain ⟨χ_lo, hχ_lo, hχ_bd⟩ := exists_chi_min hΩ D
  obtain ⟨Mχ, hMχ⟩ := hΩ.2.2.1.exists_bound_of_continuousOn D.hχ_cd.continuous.continuousOn
  have habs := (setIntegral_abs_comp0_le hΩ D hχ_lo hχ_bd hΩ.1.measurableSet Set.Subset.rfl f).1
  have hf_m : AEStronglyMeasurable (comp0 f) (volume.restrict Ω) :=
    ((Lp.aestronglyMeasurable f).mono_measure (Measure.le_add_right (Measure.le_add_right le_rfl))
      |>.comp_quasiMeasurePreserving ⟨measurable_prodMk_left.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩).mono_ac (vol_ac_much hΩ D)
  refine (habs.abs.const_mul (max Mχ 0)).mono' (D.hχ_cd.continuous.aestronglyMeasurable.mul hf_m) ?_
  filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (D.hχ_pos z (subset_closure hz))]
  exact mul_le_mul_of_nonneg_right
    (((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hMχ z (subset_closure hz)))).trans (le_max_left _ _))
    (abs_nonneg _)

private lemma smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hcd : ContDiff ℝ smTop Real.smoothTransition := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hcd1 : ContDiff ℝ smTop (deriv Real.smoothTransition) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (smTop + 1) Real.smoothTransition from hcd)).2.2
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcd1.continuous.continuousOn
  refine ⟨max M0 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hM0 t ht).trans (le_max_left _ _)
  · have hlr : t < 0 ∨ 1 < t := by by_contra h; push Not at h; exact ht ⟨h.1, h.2⟩
    have h0 : deriv Real.smoothTransition t = 0 := by
      rcases hlr with hlt | hgt
      · have hev : Real.smoothTransition =ᶠ[nhds t] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx =>
            Real.smoothTransition.zero_of_nonpos (show x < 0 from hx).le
        exact hev.deriv_eq.trans (deriv_const t 0)
      · have hev : Real.smoothTransition =ᶠ[nhds t] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x hx =>
            Real.smoothTransition.one_of_one_le (show 1 < x from hx).le
        exact hev.deriv_eq.trans (deriv_const t 1)
    rw [h0, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)

private lemma smoothTransition_deriv_zero_of_ge_one {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  have hcd : ContDiff ℝ smTop Real.smoothTransition := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hcd1 : ContDiff ℝ smTop (deriv Real.smoothTransition) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (smTop + 1) Real.smoothTransition from hcd)).2.2
  have hsub : Set.Ioi (1 : ℝ) ⊆ {s : ℝ | deriv Real.smoothTransition s = 0} := fun s hs => by
    have hev : Real.smoothTransition =ᶠ[nhds s] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds (show 1 < s from hs)) fun x hx =>
        Real.smoothTransition.one_of_one_le (show 1 < x from hx).le
    exact hev.deriv_eq.trans (deriv_const s 1)
  exact closure_minimal hsub (isClosed_eq hcd1.continuous continuous_const) (by rw [closure_Ioi]; exact ht)

private lemma smoothTransition_deriv_zero_of_le_zero {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  have hcd : ContDiff ℝ smTop Real.smoothTransition := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hcd1 : ContDiff ℝ smTop (deriv Real.smoothTransition) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (smTop + 1) Real.smoothTransition from hcd)).2.2
  have hsub : Set.Iio (0 : ℝ) ⊆ {s : ℝ | deriv Real.smoothTransition s = 0} := fun s hs => by
    have hev : Real.smoothTransition =ᶠ[nhds s] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds (show s < 0 from hs)) fun x hx =>
        Real.smoothTransition.zero_of_nonpos (show x < 0 from hx).le
    exact hev.deriv_eq.trans (deriv_const s 0)
  exact closure_minimal hsub (isClosed_eq hcd1.continuous continuous_const) (by rw [closure_Iio]; exact ht)

private lemma concaveStep_deriv_le_two (u : ℝ) : deriv concaveStep u ≤ 2 := by
  have hanti : Antitone (deriv concaveStep) :=
    antitone_of_deriv_nonpos
      ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (smTop + 1) concaveStep from concaveStep_contDiff)).2.2.differentiable smTop_ne_zero)
      concaveStep_deriv2_nonpos
  have hd_half : deriv concaveStep (1 / 2) = deriv concaveStep 0 := by
    rw [concaveStep_deriv_eq (1 / 2), concaveStep_deriv_eq 0]; congr 1
    have h1 : Real.smoothTransition (2 * (1 / 2 : ℝ) - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have h2 : Real.smoothTransition (2 * (0 : ℝ) - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    show 1 - Real.smoothTransition (2 * (1 / 2 : ℝ) - 1) = 1 - Real.smoothTransition (2 * (0 : ℝ) - 1)
    rw [h1, h2]
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), deriv concaveStep t = deriv concaveStep 0 := fun t ht =>
    le_antisymm (hanti ht.1) (hd_half ▸ hanti ht.2)
  have h0_le : deriv concaveStep 0 ≤ 2 := by
    have hge := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun t => concaveStep t - deriv concaveStep 0 * t) (s := Set.Icc (0 : ℝ) (1 / 2)) (C := 0)
      (fun x _ => ((concaveStep_hasDerivAt x).differentiableAt.sub (differentiableAt_id.const_mul _)))
      (fun x hx => by
        have hd : HasDerivAt (fun t => concaveStep t - deriv concaveStep 0 * t)
            (deriv concaveStep x - deriv concaveStep 0 * 1) x :=
          (concaveStep_hasDerivAt x).congr_deriv (concaveStep_deriv_eq x).symm |>.sub ((hasDerivAt_id' x).const_mul _)
        rw [hd.deriv, mul_one, h1 x hx, sub_self, norm_zero])
      (convex_Icc 0 (1 / 2)) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    simp only [mul_zero, zero_mul, sub_zero, concaveStep_zero, Real.norm_eq_abs, abs_nonpos_iff] at hge
    have heq : concaveStep (1 / 2) = deriv concaveStep 0 * (1 / 2) := sub_eq_zero.mp hge
    linarith [(concaveStep_bounds_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).2]
  by_cases hu : 0 ≤ u
  · exact (hanti hu).trans h0_le
  · have hneg : deriv concaveStep u = deriv concaveStep 0 := by
      rw [concaveStep_deriv_eq u, concaveStep_deriv_eq 0]; congr 1
      show 1 - Real.smoothTransition (2 * u - 1) = 1 - Real.smoothTransition (2 * (0 : ℝ) - 1)
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), Real.smoothTransition.zero_of_nonpos (by norm_num)]
    exact hneg.le.trans h0_le

private lemma concaveStep_nonneg_le_two_mul {t : ℝ} (ht : 0 ≤ t) : concaveStep t ≤ 2 * t := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := concaveStep) (s := Set.univ) (C := 2)
    (fun x _ => (concaveStep_hasDerivAt x).differentiableAt)
    (fun x _ => by rw [Real.norm_eq_abs, abs_of_nonneg (concaveStep_deriv_bounds x).1]; exact concaveStep_deriv_le_two x)
    convex_univ (Set.mem_univ 0) (Set.mem_univ t)
  rw [concaveStep_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht, abs_of_nonneg (concaveStep_bounds_nonneg ht).1] at h
  exact h

private lemma dirichlet_grad_bd {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {ρ α : ℂ → ℝ} {δ₁ m₀ δ ε Mst Mρ Ms : ℝ}
    (hρ_cd : ContDiff ℝ smTop ρ) (hα_cd : ContDiff ℝ smTop α)
    (hα_one : ∀ z ∈ closure Ω, Metric.infDist z (frontier Ω) ≤ δ₁ / 2 → α z = 1)
    (hα_zero : ∀ z, δ₁ ≤ Metric.infDist z (frontier Ω) → α z = 0)
    (hδ₁ : 0 < δ₁)
    (hfr_pos : ∀ z ∈ Ω, Metric.infDist z (frontier Ω) < δ₁ → 0 < ρ z)
    (hm₀ : ∀ z ∈ closure Ω, δ₁ / 2 ≤ Metric.infDist z (frontier Ω) →
      Metric.infDist z (frontier Ω) ≤ δ₁ → m₀ ≤ ρ z)
    (hδ_pos : 0 < δ) (hδ_m₀ : δ < m₀ / 2) (hε_pos : 0 < ε) (hε_lt : 2 * ε < δ)
    (hMst_pos : 0 < Mst) (hMst : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ Mst)
    (hMρ : ∀ z ∈ closure Ω, |dx ρ z| ≤ max Mρ 0 ∧ |dy ρ z| ≤ max Mρ 0)
    (hMs : ∀ z ∈ closure Ω,
      let s := fun q => 1 - α q * (1 - concaveStep (ρ q / δ))
      |dx s z| ≤ max Ms 0 ∧ |dy s z| ≤ max Ms 0) :
    let s : ℂ → ℝ := fun q => 1 - α q * (1 - concaveStep (ρ q / δ))
    let σ : ℝ → ℝ := fun t => Real.smoothTransition (t / ε - 1)
    let g : ℂ → ℝ := fun q => (1 - α q * (1 - σ (ρ q))) * s q
    let G_bd : ℝ := max Ms 0 + (4 * Mst / δ) * max Mρ 0 + 1
    ∀ z ∈ Ω, |dx g z| ≤ G_bd ∧ |dy g z| ≤ G_bd := by
  intro s σ g G_bd z hz
  have hG_nn : 0 ≤ G_bd := by dsimp [G_bd]; positivity
  have hs_cd : ContDiff ℝ smTop s :=
    contDiff_const.sub (hα_cd.mul (contDiff_const.sub (concaveStep_contDiff.comp (hρ_cd.div_const δ))))
  have hσ_cd : ContDiff ℝ smTop σ :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp ((contDiff_id.div_const ε).sub contDiff_const)
  have hg_cd : ContDiff ℝ smTop g :=
    (contDiff_const.sub (hα_cd.mul (contDiff_const.sub (hσ_cd.comp hρ_cd)))).mul hs_cd
  have hzero_of_ev1 : (g =ᶠ[nhds z] fun _ => (1 : ℝ)) → |dx g z| ≤ G_bd ∧ |dy g z| ≤ G_bd := fun hev => by
    have hfd : fderiv ℝ g z = 0 := hev.fderiv_eq.trans (fderiv_const_apply (1 : ℝ))
    have hx : dx g z = 0 := by rw [dx_eq_fderiv (hg_cd.differentiable smTop_ne_zero z), hfd]; simp
    have hy : dy g z = 0 := by rw [dy_eq_fderiv (hg_cd.differentiable smTop_ne_zero z), hfd]; simp
    rw [hx, hy, abs_zero]; exact ⟨hG_nn, hG_nn⟩
  by_cases hgt : δ₁ / 2 < Metric.infDist z (frontier Ω)
  · refine hzero_of_ev1 (Filter.eventually_of_mem
      ((hΩ.1.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt _))).mem_nhds ⟨hz, hgt⟩) fun q hq => ?_)
    dsimp [g, s, σ]
    rcases lt_or_ge (Metric.infDist q (frontier Ω)) δ₁ with h1 | h2
    · have hρg : δ ≤ ρ q := by linarith [hm₀ q (subset_closure hq.1) hq.2.le h1.le]
      have hσ1 : Real.smoothTransition (ρ q / ε - 1) = 1 :=
        Real.smoothTransition.one_of_one_le (by have : 2 ≤ ρ q / ε := (le_div_iff₀ hε_pos).mpr (by linarith); linarith)
      rw [hσ1, concaveStep_one_of_ge ((one_le_div hδ_pos).mpr hρg)]; ring
    · rw [hα_zero q h2]; ring
  · rcases lt_or_eq_of_le (le_of_not_gt hgt) with hl | heq
    · have hα_val : α z = 1 := hα_one z (subset_closure hz) hl.le
      have hev_α : α =ᶠ[nhds z] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem ((hΩ.1.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)).mem_nhds ⟨hz, hl⟩)
          fun q hq => hα_one q (subset_closure hq.1) hq.2.le
      have hα_fd : fderiv ℝ α z = 0 := hev_α.fderiv_eq.trans (fderiv_const_apply (1 : ℝ))
      have hσ_d : deriv σ (ρ z) = deriv Real.smoothTransition (ρ z / ε - 1) / ε := by
        have h1 : HasDerivAt (fun t : ℝ => t / ε - 1) (1 / ε) (ρ z) :=
          ((hasDerivAt_id' (ρ z)).div_const ε).sub_const 1
        have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (ρ z / ε - 1)) (ρ z / ε - 1) :=
          ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable smTop_ne_zero _).hasDerivAt
        have h3 : HasDerivAt (Real.smoothTransition ∘ fun t : ℝ => t / ε - 1)
            (deriv Real.smoothTransition (ρ z / ε - 1) * (1 / ε)) (ρ z) :=
          HasDerivAt.comp (ρ z) h2 h1
        change deriv (Real.smoothTransition ∘ fun t : ℝ => t / ε - 1) (ρ z) = _
        rw [h3.deriv, mul_one_div]
      have hs_val : s z = concaveStep (ρ z / δ) := by dsimp [s]; rw [hα_val]; ring
      have hρ_pos : 0 < ρ z := hfr_pos z hz (by linarith)
      have hs_bd := concaveStep_bounds_nonneg (div_nonneg hρ_pos.le hδ_pos.le)
      have hterm_bd : ∀ dρ ds : ℝ, |dρ| ≤ max Mρ 0 → |ds| ≤ max Ms 0 →
          |deriv σ (ρ z) * dρ * s z + σ (ρ z) * ds| ≤ G_bd := fun dρ ds hdρ hds => by
        have h1 : |σ (ρ z) * ds| ≤ max Ms 0 := by
          rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans hds
        have h2 : |deriv σ (ρ z) * dρ * s z| ≤ (4 * Mst / δ) * max Mρ 0 := by
          by_cases hρ_hi : 2 * ε ≤ ρ z
          · have h0 : deriv σ (ρ z) = 0 := by
              rw [hσ_d, smoothTransition_deriv_zero_of_ge_one (by have : 2 ≤ ρ z / ε := (le_div_iff₀ hε_pos).mpr hρ_hi; linarith), zero_div]
            rw [h0, zero_mul, zero_mul, abs_zero]; positivity
          · push Not at hρ_hi
            have hs_le : s z ≤ 4 * ε / δ := by
              rw [hs_val]
              have hcs := concaveStep_nonneg_le_two_mul (div_nonneg hρ_pos.le hδ_pos.le)
              have h2e : 2 * (ρ z / δ) ≤ 4 * ε / δ := by
                rw [show 4 * ε / δ = 2 * (2 * ε / δ) by ring]
                exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hρ_hi.le hδ_pos.le) (by norm_num)
              exact hcs.trans h2e
            have hd_le : |deriv σ (ρ z)| ≤ Mst / ε := by
              rw [hσ_d, abs_div, abs_of_pos hε_pos]
              exact div_le_div_of_nonneg_right (hMst _) hε_pos.le
            rw [abs_mul, abs_mul, hs_val, abs_of_nonneg hs_bd.1, ← hs_val]
            exact (mul_le_mul (mul_le_mul hd_le hdρ (abs_nonneg _) (by positivity)) hs_le (hs_val ▸ hs_bd.1) (by positivity)).trans_eq
              (by have := hε_pos.ne'; field_simp)
        have := abs_add_le (deriv σ (ρ z) * dρ * s z) (σ (ρ z) * ds)
        dsimp [G_bd]; linarith
      have hcomp_d : ∀ v : ℂ, fderiv ℝ (fun q => 1 - α q * (1 - σ (ρ q))) z v =
          deriv σ (ρ z) * fderiv ℝ ρ z v := fun v => by
        have h1 := ((hasFDerivAt_const (1 : ℝ) z).sub
          ((hα_cd.differentiable smTop_ne_zero z).hasFDerivAt.mul
            ((hasFDerivAt_const (1 : ℝ) z).sub
              ((hσ_cd.differentiable smTop_ne_zero (ρ z)).hasDerivAt.comp_hasFDerivAt z
                (hρ_cd.differentiable smTop_ne_zero z).hasFDerivAt)))).fderiv
        rw [show (fun q => 1 - α q * (1 - σ (ρ q))) = ((fun _ => (1 : ℝ)) - α * ((fun _ => (1 : ℝ)) - σ ∘ ρ)) from rfl, h1]
        simp [hα_val, hα_fd]
      have hfa_cd : ContDiff ℝ smTop (fun q => 1 - α q * (1 - σ (ρ q))) :=
        contDiff_const.sub (hα_cd.mul (contDiff_const.sub (hσ_cd.comp hρ_cd)))
      have hdx_g : dx g z = deriv σ (ρ z) * dx ρ z * s z + σ (ρ z) * dx s z := by
        rw [show g = fun q => (1 - α q * (1 - σ (ρ q))) * s q from rfl, EL.dx_mul hfa_cd hs_cd z,
          dx_eq_fderiv (hfa_cd.differentiable smTop_ne_zero z), hcomp_d 1,
          ← dx_eq_fderiv (hρ_cd.differentiable smTop_ne_zero z)]; simp [hα_val]
      have hdy_g : dy g z = deriv σ (ρ z) * dy ρ z * s z + σ (ρ z) * dy s z := by
        rw [show g = fun q => (1 - α q * (1 - σ (ρ q))) * s q from rfl, EL.dy_mul hfa_cd hs_cd z,
          dy_eq_fderiv (hfa_cd.differentiable smTop_ne_zero z), hcomp_d Complex.I,
          ← dy_eq_fderiv (hρ_cd.differentiable smTop_ne_zero z)]; simp [hα_val]
      rw [hdx_g, hdy_g]
      exact ⟨hterm_bd _ _ (hMρ z (subset_closure hz)).1 (hMs z (subset_closure hz)).1,
        hterm_bd _ _ (hMρ z (subset_closure hz)).2 (hMs z (subset_closure hz)).2⟩
    · have hρ_gt : δ < ρ z := by linarith [hδ_m₀, hm₀ z (subset_closure hz) heq.symm.le (by linarith [heq, hδ₁])]
      refine hzero_of_ev1 (Filter.eventually_of_mem
        ((hΩ.1.inter (isOpen_lt continuous_const hρ_cd.continuous)).mem_nhds ⟨hz, hρ_gt⟩) fun q hq => ?_)
      dsimp [g, s, σ]
      have hq_gt : δ < ρ q := hq.2
      have hσ1 : Real.smoothTransition (ρ q / ε - 1) = 1 :=
        Real.smoothTransition.one_of_one_le (by have : 2 ≤ ρ q / ε := (le_div_iff₀ hε_pos).mpr (by linarith [hq_gt, hε_lt]); linarith)
      rw [hσ1, concaveStep_one_of_ge ((one_le_div hδ_pos).mpr hq_gt.le)]; ring

private lemma exists_smooth_dirichlet_approx {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {ρ α : ℂ → ℝ} {δ₁ m₀ δ : ℝ}
    (hρ_cd : ContDiff ℝ smTop ρ) (hρ_fr : ∀ z ∈ frontier Ω, ρ z = 0)
    (hα_cd : ContDiff ℝ smTop α) (hα_bd : ∀ z, 0 ≤ α z ∧ α z ≤ 1)
    (hα_one : ∀ z ∈ closure Ω, Metric.infDist z (frontier Ω) ≤ δ₁ / 2 → α z = 1)
    (hα_zero : ∀ z, δ₁ ≤ Metric.infDist z (frontier Ω) → α z = 0)
    (hδ₁ : 0 < δ₁)
    (hfr_pos : ∀ z ∈ Ω, Metric.infDist z (frontier Ω) < δ₁ → 0 < ρ z)
    (hm₀_pos : 0 < m₀)
    (hm₀ : ∀ z ∈ closure Ω, δ₁ / 2 ≤ Metric.infDist z (frontier Ω) →
      Metric.infDist z (frontier Ω) ≤ δ₁ → m₀ ≤ ρ z)
    (hδ_pos : 0 < δ) (hδ_m₀ : δ < m₀ / 2)
    (hdist_z : ∀ z : ℂ, Metric.infDist z (frontier Ω) ≤ δ₁ → ∀ i : Fin D.N, D.r / 2 ≤ dist z (D.zs i)) :
    let s : ℂ → ℝ := fun z => 1 - α z * (1 - concaveStep (ρ z / δ))
    ∃ (η : XSub hΩ D),
      ContDiff ℝ smTop s ∧
      (∀ z ∈ Ω, 0 ≤ s z ∧ s z ≤ 1) ∧
      (∀ z ∈ Ω, δ₁ / 2 ≤ Metric.infDist z (frontier Ω) → s z = 1) ∧
      (∀ i : Fin D.N, evalCLM hΩ D i η = 1) ∧
      (comp0 η.1 =ᵐ[μχ D] s) ∧
      (comp1 η.1 =ᵐ[μw D] dx s) ∧
      (comp2 η.1 =ᵐ[μw D] dy s) := by
  intro s
  have hs_cd : ContDiff ℝ smTop s :=
    contDiff_const.sub (hα_cd.mul (contDiff_const.sub (concaveStep_contDiff.comp (hρ_cd.div_const δ))))
  have hs_one_ge : ∀ z ∈ closure Ω, δ₁ / 2 ≤ Metric.infDist z (frontier Ω) → s z = 1 := fun z hz hge => by
    by_cases hlt : Metric.infDist z (frontier Ω) < δ₁
    · dsimp [s]; rw [concaveStep_one_of_ge ((one_le_div hδ_pos).mpr (by linarith [hm₀ z hz hge hlt.le]))]; ring
    · dsimp [s]; rw [hα_zero z (le_of_not_gt hlt)]; ring
  have hs_bd : ∀ z ∈ Ω, 0 ≤ s z ∧ s z ≤ 1 := fun z hz => by
    by_cases hge : δ₁ / 2 ≤ Metric.infDist z (frontier Ω)
    · rw [hs_one_ge z (subset_closure hz) hge]; exact ⟨zero_le_one, le_rfl⟩
    · dsimp [s]; rw [hα_one z (subset_closure hz) (le_of_not_ge hge)]
      simpa using concaveStep_bounds_nonneg (div_nonneg (hfr_pos z hz (by linarith)).le hδ_pos.le)
  let ε : ℕ → ℝ := fun n => δ / (4 * ((n : ℝ) + 2))
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hε_lt : ∀ n, 2 * ε n < δ := fun n => by
    dsimp [ε]
    rw [show 2 * (δ / (4 * ((n : ℝ) + 2))) = δ / (2 * ((n : ℝ) + 2)) by
      have h1 : (4 * ((n : ℝ) + 2)) ≠ 0 := by positivity
      have h2 : (2 * ((n : ℝ) + 2)) ≠ 0 := by positivity
      field_simp; ring]
    exact div_lt_self hδ_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have ht := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul (δ / 4)
    rw [mul_zero] at ht
    exact ht.congr fun n => by
      dsimp [ε, Function.comp_def]; push_cast
      have h1 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
      field_simp; ring
  let σ : ℕ → ℝ → ℝ := fun n t => Real.smoothTransition (t / ε n - 1)
  have hσ_cd : ∀ n, ContDiff ℝ smTop (σ n) := fun n =>
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp ((contDiff_id.div_const (ε n)).sub contDiff_const)
  let g : ℕ → ℂ → ℝ := fun n z => (1 - α z * (1 - σ n (ρ z))) * s z
  have hg_cd : ∀ n, ContDiff ℝ smTop (g n) := fun n =>
    (contDiff_const.sub (hα_cd.mul (contDiff_const.sub ((hσ_cd n).comp hρ_cd)))).mul hs_cd
  have hχ_exists : ∀ n, ∃ χ : ℂ → ℝ, ContDiff ℝ smTop χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ z ∈ Ω, δ₁ / 2 < Metric.infDist z (frontier Ω) ∨ ε n / 2 < ρ z → χ z = 1) := fun n => by
    let K : Set ℂ := {z ∈ closure Ω | δ₁ / 2 ≤ Metric.infDist z (frontier Ω) ∨ ε n / 2 ≤ ρ z}
    let U : Set ℂ := {z ∈ Ω | δ₁ / 4 < Metric.infDist z (frontier Ω) ∨ ε n / 4 < ρ z}
    have hK_cpct : IsCompact K := hΩ.2.2.1.of_isClosed_subset
      (isClosed_closure.inter ((isClosed_le continuous_const (Metric.continuous_infDist_pt _)).union
        (isClosed_le continuous_const hρ_cd.continuous))) (fun _ hz => hz.1)
    have hU_open : IsOpen U := hΩ.1.inter
      ((isOpen_lt continuous_const (Metric.continuous_infDist_pt _)).union
        (isOpen_lt continuous_const hρ_cd.continuous))
    have hKU : K ⊆ U := fun z hz => by
      have hnfr : z ∉ frontier Ω := fun hfr => hz.2.elim
        (fun h1 => by rw [Metric.infDist_zero_of_mem hfr] at h1; linarith)
        (fun h2 => by rw [hρ_fr z hfr] at h2; linarith [hε_pos n])
      have hzΩ : z ∈ Ω := hΩ.1.interior_eq ▸ (closure_eq_interior_union_frontier (s := Ω) ▸ hz.1).resolve_right hnfr
      exact ⟨hzΩ, hz.2.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith [hε_pos n]))⟩
    obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cs, hχ_out⟩ := Mollify.exists_smooth_cutoff hK_cpct hU_open hKU
    have hcl_sub : closure U ⊆ Ω := by
      let C2 : Set ℂ := {z ∈ closure Ω | δ₁ / 4 ≤ Metric.infDist z (frontier Ω) ∨ ε n / 4 ≤ ρ z}
      have hcl2 : IsClosed C2 := isClosed_closure.inter
        ((isClosed_le continuous_const (Metric.continuous_infDist_pt _)).union
          (isClosed_le continuous_const hρ_cd.continuous))
      have hsub2 : closure U ⊆ C2 := closure_minimal
        (fun z hz => ⟨subset_closure hz.1, hz.2.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le)⟩) hcl2
      refine hsub2.trans fun z hz => ?_
      have hnfr : z ∉ frontier Ω := fun hfr => hz.2.elim
        (fun h1 => by rw [Metric.infDist_zero_of_mem hfr] at h1; linarith)
        (fun h2 => by rw [hρ_fr z hfr] at h2; linarith [hε_pos n])
      exact hΩ.1.interior_eq ▸ (closure_eq_interior_union_frontier (s := Ω) ▸ hz.1).resolve_right hnfr
    exact ⟨χ, hχ_cd, hχ_cs, (closure_mono (Function.support_subset_iff'.mpr hχ_out)).trans hcl_sub,
      fun z hz hor => hχ_one z ⟨subset_closure hz, hor.elim (Or.inl ∘ le_of_lt) (Or.inr ∘ le_of_lt)⟩⟩
  choose χ hχ_cd hχ_cs hχ_tsupp hχ_one using hχ_exists
  let f : ℕ → ℂ → ℝ := fun n z => χ n z * g n z
  have hfg_eq : ∀ n, ∀ z ∈ Ω, f n z = g n z ∧ dx (f n) z = dx (g n) z ∧ dy (f n) z = dy (g n) z := fun n z hz => by
    have hfd_eq : f n =ᶠ[nhds z] g n → f n z = g n z ∧ dx (f n) z = dx (g n) z ∧ dy (f n) z = dy (g n) z := fun hev =>
      ⟨hev.self_of_nhds,
        by rw [dx_eq_fderiv (((hχ_cd n).mul (hg_cd n)).differentiable smTop_ne_zero z),
            dx_eq_fderiv ((hg_cd n).differentiable smTop_ne_zero z), hev.fderiv_eq],
        by rw [dy_eq_fderiv (((hχ_cd n).mul (hg_cd n)).differentiable smTop_ne_zero z),
            dy_eq_fderiv ((hg_cd n).differentiable smTop_ne_zero z), hev.fderiv_eq]⟩
    by_cases hor : δ₁ / 2 < Metric.infDist z (frontier Ω) ∨ ε n / 2 < ρ z
    · exact hfd_eq (Filter.eventually_of_mem ((hΩ.1.inter
        ((isOpen_lt continuous_const (Metric.continuous_infDist_pt _)).union
          (isOpen_lt continuous_const hρ_cd.continuous))).mem_nhds ⟨hz, hor⟩)
        fun q hq => by dsimp [f]; rw [hχ_one n q hq.1 hq.2, one_mul])
    · push Not at hor
      have hlt_d : Metric.infDist z (frontier Ω) < δ₁ / 2 := lt_of_le_of_ne hor.1 fun heq => by
        linarith [hm₀ z (subset_closure hz) heq.symm.le (by linarith [heq, hδ₁]), hor.2, hε_lt n, hδ_m₀, hm₀_pos]
      have hρ_lt_ε : ρ z < ε n := by linarith [hor.2, hε_pos n]
      have hopen_g : IsOpen (Ω ∩ ({q | Metric.infDist q (frontier Ω) < δ₁ / 2} ∩ {q | ρ q < ε n})) :=
        hΩ.1.inter ((isOpen_lt (Metric.continuous_infDist_pt (frontier Ω)) (continuous_const (y := δ₁ / 2))).inter
          (isOpen_lt hρ_cd.continuous (continuous_const (y := ε n))))
      have hev_g : g n =ᶠ[nhds z] fun _ => (0 : ℝ) := Filter.eventually_of_mem
        (hopen_g.mem_nhds ⟨hz, hlt_d, hρ_lt_ε⟩)
        fun q hq => by
          dsimp [g, σ]; rw [hα_one q (subset_closure hq.1) hq.2.1.le,
            Real.smoothTransition.zero_of_nonpos (by have := (div_le_one (hε_pos n)).mpr hq.2.2.le; linarith)]; ring
      exact hfd_eq (hev_g.mono fun q hq => by dsimp [f]; rw [hq, mul_zero])
  have hf_one_near : ∀ n, ∀ z ∈ Ω, δ₁ / 2 < Metric.infDist z (frontier Ω) → f n z = 1 := fun n z hz hgt => by
    rw [(hfg_eq n z hz).1]; dsimp [g, σ]
    rcases lt_or_ge (Metric.infDist z (frontier Ω)) δ₁ with h1 | h2
    · have hρg : δ ≤ ρ z := by linarith [hm₀ z (subset_closure hz) hgt.le h1.le]
      rw [Real.smoothTransition.one_of_one_le (by have : 2 ≤ ρ z / ε n := (le_div_iff₀ (hε_pos n)).mpr (by linarith [hε_lt n]); linarith),
        hs_one_ge z (subset_closure hz) hgt.le]; ring
    · rw [hα_zero z h2, hs_one_ge z (subset_closure hz) hgt.le]; ring
  have hf_test : ∀ n, IsTestFun D (f n) := fun n => by
    refine ⟨(hχ_cd n).mul (hg_cd n), (hχ_cs n).mul_right,
      fun z hz => hχ_tsupp n (tsupport_mul_subset_left (f := χ n) (g := g n) hz), fun i => ?_⟩
    refine ⟨D.r / 4, by linarith [D.hr_pos], fun z hz => ?_⟩
    have hzΩ := D.hball_sub i (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [D.hr_pos]) hz))
    have hdz : δ₁ / 2 < Metric.infDist z (frontier Ω) := by
      by_contra hle; push Not at hle
      have h1 : D.r / 2 ≤ dist z (D.zs i) := hdist_z z (by linarith [hδ₁, hle]) i
      have h2 : dist z (D.zs i) < D.r / 4 := Metric.mem_ball.mp hz
      linarith [D.hr_pos]
    have hdi : δ₁ / 2 < Metric.infDist (D.zs i) (frontier Ω) := by
      by_contra hle; push Not at hle
      have := hdist_z (D.zs i) (by linarith [hδ₁]) i; simp only [dist_self] at this; linarith [D.hr_pos]
    rw [hf_one_near n z hzΩ hdz, hf_one_near n (D.zs i) (D.hball_sub i (Metric.mem_closedBall_self D.hr_pos.le)) hdi]
  obtain ⟨Mst, hMst_pos, hMst⟩ := smoothTransition_deriv_bound
  obtain ⟨Mρ, hMρ⟩ := hΩ.2.2.1.exists_bound_of_continuousOn
    ((contDiff_dx hρ_cd).continuous.abs.max (contDiff_dy hρ_cd).continuous.abs).continuousOn
  obtain ⟨Ms, hMs⟩ := hΩ.2.2.1.exists_bound_of_continuousOn
    ((contDiff_dx hs_cd).continuous.abs.max (contDiff_dy hs_cd).continuous.abs).continuousOn
  obtain ⟨Mχ, hMχ⟩ := hΩ.2.2.1.exists_bound_of_continuousOn D.hχ_cd.continuous.continuousOn
  obtain ⟨Mw, hMw_nn, hMw⟩ := wFun_bounded_away hΩ D (by linarith [D.hr_pos] : 0 < D.r / 2)
  have hMρ' : ∀ z ∈ closure Ω, |dx ρ z| ≤ max Mρ 0 ∧ |dy ρ z| ≤ max Mρ 0 := fun z hz => by
    have h := hMρ z hz; rw [Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left (abs_nonneg _))] at h
    exact ⟨(le_max_left _ _).trans (h.trans (le_max_left _ _)), (le_max_right _ _).trans (h.trans (le_max_left _ _))⟩
  have hMs' : ∀ z ∈ closure Ω, |dx s z| ≤ max Ms 0 ∧ |dy s z| ≤ max Ms 0 := fun z hz => by
    have h := hMs z hz; rw [Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left (abs_nonneg _))] at h
    exact ⟨(le_max_left _ _).trans (h.trans (le_max_left _ _)), (le_max_right _ _).trans (h.trans (le_max_left _ _))⟩
  let G_bd : ℝ := max Ms 0 + (4 * Mst / δ) * max Mρ 0 + 1
  have hgd_bd : ∀ n, ∀ z ∈ Ω, |dx (g n) z| ≤ G_bd ∧ |dy (g n) z| ≤ G_bd := fun n z hz =>
    dirichlet_grad_bd hΩ hρ_cd hα_cd hα_one hα_zero hδ₁ hfr_pos hm₀ hδ_pos hδ_m₀ (hε_pos n) (hε_lt n) hMst_pos hMst hMρ' hMs' z hz
  have hfin_Ω : volume Ω < ⊤ := hΩ.2.2.1.measure_lt_top.trans_le' (measure_mono subset_closure)
  let Bnd : Fin 3 × ℂ → ℝ := fun p =>
    if p.1 = 0 then 1 else if Metric.infDist p.2 (frontier Ω) ≤ δ₁ / 2 then G_bd else 0
  have hBnd_m : Measurable Bnd :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
      (Measurable.ite (measurableSet_le ((Metric.continuous_infDist_pt _).measurable.comp measurable_snd) measurable_const)
        measurable_const measurable_const)
  have hBnd_l2 : MemLp Bnd 2 (μtot D) := by
    have hwm_int : Integrable (fun z => (ENNReal.ofReal ((2 * Real.pi)⁻¹ * wFun D z)).toReal •
        (if Metric.infDist z (frontier Ω) ≤ δ₁ / 2 then G_bd ^ 2 else 0)) (volume.restrict Ω) := by
      have hm_w : Measurable (fun z => (ENNReal.ofReal ((2 * Real.pi)⁻¹ * wFun D z)).toReal *
          (if Metric.infDist z (frontier Ω) ≤ δ₁ / 2 then G_bd ^ 2 else 0)) :=
        (measurable_const.mul (measurable_wFun D)).ennreal_ofReal.ennreal_toReal.mul
          (Measurable.ite (measurableSet_le (Metric.continuous_infDist_pt (frontier Ω)).measurable measurable_const)
            measurable_const measurable_const)
      refine (integrableOn_const (C := (2 * Real.pi)⁻¹ * Mw * G_bd ^ 2) (hs := hfin_Ω.ne)).mono' hm_w.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with z hz
      simp only [smul_eq_mul, Real.norm_eq_abs]
      split_ifs with hd
      · have hwn : 0 ≤ (2 * Real.pi)⁻¹ * wFun D z :=
          mul_nonneg (by positivity) (inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _)))
        rw [ENNReal.toReal_ofReal hwn, abs_of_nonneg (mul_nonneg hwn (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMw z (subset_closure hz) (fun i => hdist_z z (by linarith [hδ₁, hd]) i)).2 (by positivity)) (sq_nonneg _)
      · simp only [mul_zero, abs_zero]; positivity
    refine (memLp_two_iff_integrable_sq hBnd_m.aestronglyMeasurable).mpr ?_
    unfold μtot
    refine Integrable.add_measure (Integrable.add_measure ?_ ?_) ?_
    · rw [integrable_map_measure (hBnd_m.pow_const 2).aestronglyMeasurable measurable_prodMk_left.aemeasurable]
      unfold μχ
      rw [integrable_withDensity_iff_integrable_smul₀'
        (f := fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z))
        (measurable_const.mul (measurable_χ D)).ennreal_ofReal.aemeasurable
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine (integrableOn_const (C := (2 * Real.pi)⁻¹ * max Mχ 0) (hs := hfin_Ω.ne)).mono'
        ((measurable_const.mul (measurable_χ D)).ennreal_ofReal.ennreal_toReal.mul measurable_const).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with z hz
      simp only [Function.comp_apply, Bnd, ↓reduceIte, one_pow, smul_eq_mul, mul_one, Real.norm_eq_abs]
      have hχn : 0 ≤ (2 * Real.pi)⁻¹ * D.χ z := mul_nonneg (by positivity) (D.hχ_pos z (subset_closure hz)).le
      rw [ENNReal.toReal_ofReal hχn, abs_of_nonneg hχn]
      exact mul_le_mul_of_nonneg_left (((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hMχ z (subset_closure hz)))).trans (le_max_left _ _)) (by positivity)
    · rw [integrable_map_measure (hBnd_m.pow_const 2).aestronglyMeasurable measurable_prodMk_left.aemeasurable]
      unfold μw
      rw [integrable_withDensity_iff_integrable_smul₀'
        (f := fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * wFun D z))
        (measurable_const.mul (measurable_wFun D)).ennreal_ofReal.aemeasurable
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact Integrable.congr hwm_int (Filter.Eventually.of_forall fun z => by
        dsimp only [Function.comp_apply, Bnd, smul_eq_mul]
        rw [ite_eq_right (by decide : (1 : Fin 3) ≠ 0)]
        split_ifs <;> simp)
    · rw [integrable_map_measure (hBnd_m.pow_const 2).aestronglyMeasurable measurable_prodMk_left.aemeasurable]
      unfold μw
      rw [integrable_withDensity_iff_integrable_smul₀'
        (f := fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * wFun D z))
        (measurable_const.mul (measurable_wFun D)).ennreal_ofReal.aemeasurable
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact Integrable.congr hwm_int (Filter.Eventually.of_forall fun z => by
        dsimp only [Function.comp_apply, Bnd, smul_eq_mul]
        rw [ite_eq_right (by decide : (2 : Fin 3) ≠ 0)]
        split_ifs <;> simp)
  have hfn_dom : ∀ n, ∀ᵐ p ∂μtot D, ‖packGrad (f n) p‖ ≤ Bnd p := fun n => by
    have hpg_m : Measurable (fun p : Fin 3 × ℂ => ‖packGrad (f n) p‖) := by
      have hm0 : Measurable (fun z => f n z) := ((hχ_cd n).mul (hg_cd n)).continuous.measurable
      have hm1 : Measurable (fun z => dx (f n) z) := (contDiff_dx ((hχ_cd n).mul (hg_cd n))).continuous.measurable
      have hm2 : Measurable (fun z => dy (f n) z) := (contDiff_dy ((hχ_cd n).mul (hg_cd n))).continuous.measurable
      have hpeq : packGrad (f n) = fun p => if p.1 = 0 then f n p.2 else if p.1 = 1 then dx (f n) p.2 else dy (f n) p.2 := by
        ext ⟨i, z⟩; fin_cases i <;> rfl
      rw [hpeq]
      exact (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) (hm0.comp measurable_snd)
        (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) (hm1.comp measurable_snd)
          (hm2.comp measurable_snd))).norm
    have hs_meas_le : MeasurableSet {p : Fin 3 × ℂ | ‖packGrad (f n) p‖ ≤ Bnd p} :=
      measurableSet_le hpg_m hBnd_m
    unfold μtot
    refine ae_add_measure_iff.mpr ⟨ae_add_measure_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · refine (ae_map_iff measurable_prodMk_left.aemeasurable hs_meas_le).mpr ?_
      filter_upwards [withDensity_absolutelyContinuous (volume.restrict Ω) _ (ae_restrict_mem hΩ.1.measurableSet)] with z hz
      simp only [Set.mem_setOf_eq, packGrad_zero, Bnd, ↓reduceIte, Real.norm_eq_abs, (hfg_eq n z hz).1]
      have hsb := hs_bd z hz; have ha := hα_bd z
      have hfac : 0 ≤ 1 - α z * (1 - σ n (ρ z)) ∧ 1 - α z * (1 - σ n (ρ z)) ≤ 1 := by
        have h0 := Real.smoothTransition.nonneg (ρ z / ε n - 1)
        have h1 := Real.smoothTransition.le_one (ρ z / ε n - 1)
        constructor <;> nlinarith
      dsimp [g]; rw [abs_of_nonneg (mul_nonneg hfac.1 hsb.1)]; nlinarith [hfac.2, hsb.2]
    · refine (ae_map_iff measurable_prodMk_left.aemeasurable hs_meas_le).mpr ?_
      filter_upwards [withDensity_absolutelyContinuous (volume.restrict Ω) _ (ae_restrict_mem hΩ.1.measurableSet)] with z hz
      simp only [Set.mem_setOf_eq, packGrad_one, Bnd, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, Real.norm_eq_abs, (hfg_eq n z hz).2.1]
      split_ifs with hd
      · exact (hgd_bd n z hz).1
      · have hev : g n =ᶠ[nhds z] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem ((hΩ.1.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt _))).mem_nhds ⟨hz, lt_of_not_ge hd⟩)
            fun q hq => by have := hf_one_near n q hq.1 hq.2; rwa [(hfg_eq n q hq.1).1] at this
        rw [dx_eq_fderiv ((hg_cd n).differentiable smTop_ne_zero z), hev.fderiv_eq.trans (fderiv_const_apply (1 : ℝ))]; simp
    · refine (ae_map_iff measurable_prodMk_left.aemeasurable hs_meas_le).mpr ?_
      filter_upwards [withDensity_absolutelyContinuous (volume.restrict Ω) _ (ae_restrict_mem hΩ.1.measurableSet)] with z hz
      simp only [Set.mem_setOf_eq, packGrad_two, Bnd, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, Real.norm_eq_abs, (hfg_eq n z hz).2.2]
      split_ifs with hd
      · exact (hgd_bd n z hz).2
      · have hev : g n =ᶠ[nhds z] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem ((hΩ.1.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt _))).mem_nhds ⟨hz, lt_of_not_ge hd⟩)
            fun q hq => by have := hf_one_near n q hq.1 hq.2; rwa [(hfg_eq n q hq.1).1] at this
        rw [dy_eq_fderiv ((hg_cd n).differentiable smTop_ne_zero z), hev.fderiv_eq.trans (fderiv_const_apply (1 : ℝ))]; simp
  have hfn_tend_ae : ∀ᵐ p ∂μtot D, Tendsto (fun n => packGrad (f n) p) atTop (𝓝 (packGrad s p)) := by
    have hev_z : ∀ z ∈ Ω, ∀ᶠ n in atTop, f n z = s z ∧ dx (f n) z = dx s z ∧ dy (f n) z = dy s z := fun z hz => by
      have hfd_eq : ∀ n, (f n =ᶠ[nhds z] s) → f n z = s z ∧ dx (f n) z = dx s z ∧ dy (f n) z = dy s z := fun n hev =>
        ⟨hev.self_of_nhds,
          by rw [dx_eq_fderiv (((hχ_cd n).mul (hg_cd n)).differentiable smTop_ne_zero z),
              dx_eq_fderiv (hs_cd.differentiable smTop_ne_zero z), hev.fderiv_eq],
          by rw [dy_eq_fderiv (((hχ_cd n).mul (hg_cd n)).differentiable smTop_ne_zero z),
              dy_eq_fderiv (hs_cd.differentiable smTop_ne_zero z), hev.fderiv_eq]⟩
      by_cases hlt : Metric.infDist z (frontier Ω) < δ₁
      · filter_upwards [hε_tend.eventually (gt_mem_nhds (half_pos (hfr_pos z hz hlt)))] with n hn
        exact hfd_eq n (Filter.eventually_of_mem ((hΩ.1.inter (isOpen_lt continuous_const hρ_cd.continuous)).mem_nhds
          ⟨hz, show 2 * ε n < ρ z by linarith⟩) fun q hq => by
            rw [(hfg_eq n q hq.1).1]; dsimp [g, σ]
            rw [Real.smoothTransition.one_of_one_le (by have : 2 ≤ ρ q / ε n := (le_div_iff₀ (hε_pos n)).mpr hq.2.le; linarith)]; ring)
      · push Not at hlt
        have hdz_gt : δ₁ / 2 < Metric.infDist z (frontier Ω) := by linarith [hδ₁, hlt]
        have hopen_far : IsOpen (Ω ∩ {q | δ₁ / 2 < Metric.infDist q (frontier Ω)}) :=
          hΩ.1.inter (isOpen_lt (continuous_const (y := δ₁ / 2)) (Metric.continuous_infDist_pt (frontier Ω)))
        exact Filter.Eventually.of_forall fun n => hfd_eq n (Filter.eventually_of_mem
          (hopen_far.mem_nhds ⟨hz, hdz_gt⟩)
          fun q hq => by rw [hf_one_near n q hq.1 hq.2, hs_one_ge q (subset_closure hq.1) hq.2.le])
    have hΩ_ae : ∀ᵐ p ∂μtot D, p.2 ∈ Ω := by
      unfold μtot
      refine ae_add_measure_iff.mpr ⟨ae_add_measure_iff.mpr ⟨?_, ?_⟩, ?_⟩ <;>
      · rw [ae_map_iff measurable_prodMk_left.aemeasurable (hΩ.1.measurableSet.preimage measurable_snd)]
        exact withDensity_absolutelyContinuous (volume.restrict Ω) _ (ae_restrict_mem hΩ.1.measurableSet)
    filter_upwards [hΩ_ae] with p hp
    have hev : ∀ᶠ n in atTop, packGrad (f n) p = packGrad s p :=
      match p with
      | (0, z) => (hev_z z hp).mono fun _ h => h.1
      | (1, z) => (hev_z z hp).mono fun _ h => h.2.1
      | (2, z) => (hev_z z hp).mono fun _ h => h.2.2
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact tendsto_atTop_of_eventually_const fun n hn => hN n hn
  have hs_meas : AEStronglyMeasurable (packGrad s) (μtot D) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (memLp_packGrad hΩ D (hf_test n)).aestronglyMeasurable) hfn_tend_ae
  have hs_l2 : MemLp (packGrad s) 2 (μtot D) := hBnd_l2.mono' hs_meas (by
    filter_upwards [hfn_tend_ae, ae_all_iff.mpr hfn_dom] with p hpt hdb
    exact le_of_tendsto hpt.norm (Filter.Eventually.of_forall hdb))
  let ηH : HSpace D := hs_l2.toLp (packGrad s)
  have htend : Tendsto (fun n => embedTest hΩ D (f n) (hf_test n)) atTop (𝓝 ηH) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n => ∫ p, ‖packGrad (f n) p - packGrad s p‖ ^ 2 ∂μtot D) atTop (𝓝 0) := by
      have ht := tendsto_integral_of_dominated_convergence (fun p => 4 * Bnd p ^ 2)
        (fun n => ((memLp_packGrad hΩ D (hf_test n)).aestronglyMeasurable.sub hs_meas).norm.pow 2)
        (hBnd_l2.integrable_sq.const_mul 4)
        (fun n => by
          filter_upwards [hfn_dom n, hfn_tend_ae, ae_all_iff.mpr hfn_dom] with p hd1 hpt hall
          have hd2 := le_of_tendsto hpt.norm (Filter.Eventually.of_forall hall)
          have hsub : ‖packGrad (f n) p - packGrad s p‖ ≤ 2 * Bnd p := by linarith [norm_sub_le (packGrad (f n) p) (packGrad s p)]
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact (pow_le_pow_left₀ (norm_nonneg _) hsub 2).trans_eq (by ring))
        (by filter_upwards [hfn_tend_ae] with p hpt; simpa using ((hpt.sub_const (packGrad s p)).norm.pow 2))
      simpa using ht
    have hsqt := (Real.continuous_sqrt.tendsto 0).comp h0; rw [Real.sqrt_zero] at hsqt
    refine hsqt.congr fun n => ?_
    have hsq : ‖embedTest hΩ D (f n) (hf_test n) - ηH‖ ^ 2 = ∫ p, ‖packGrad (f n) p - packGrad s p‖ ^ 2 ∂μtot D := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (embedTest hΩ D (f n) (hf_test n)) ηH,
        (memLp_packGrad hΩ D (hf_test n)).coeFn_toLp, hs_l2.coeFn_toLp] with p hps hp1 hp2
      change inner ℝ ((embedTest hΩ D (f n) (hf_test n) - ηH) p) ((embedTest hΩ D (f n) (hf_test n) - ηH) p) = _
      rw [hps, Pi.sub_apply]
      have he1 : (embedTest hΩ D (f n) (hf_test n)) p = packGrad (f n) p := hp1
      have he2 : ηH p = packGrad s p := hp2
      rw [he1, he2]; simp [RCLike.inner_apply, Real.norm_eq_abs, sq]
    dsimp only [Function.comp_apply]; rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hη_mem : ηH ∈ XSub hΩ D :=
    (testSub hΩ D).isClosed_topologicalClosure.mem_of_tendsto htend
      (Filter.Eventually.of_forall fun n => subset_closure ⟨f n, hf_test n, rfl⟩)
  let η : XSub hΩ D := ⟨ηH, hη_mem⟩
  have hη_ev : ∀ i : Fin D.N, evalCLM hΩ D i η = 1 := fun i => by
    have ht_sub : Tendsto (fun n => (⟨embedTest hΩ D (f n) (hf_test n), subset_closure ⟨f n, hf_test n, rfl⟩⟩ : XSub hΩ D)) atTop (𝓝 η) :=
      tendsto_subtype_rng.mpr htend
    have hl := ((evalCLM hΩ D i).continuous.tendsto η).comp ht_sub
    exact tendsto_nhds_unique (hl.congr fun n => by
      dsimp only [Function.comp_apply]
      rw [evalCLM_embedTest]
      have hdi : δ₁ / 2 < Metric.infDist (D.zs i) (frontier Ω) := by
        by_contra hle; push Not at hle
        have := hdist_z (D.zs i) (by linarith) i; simp only [dist_self] at this; linarith [D.hr_pos]
      exact hf_one_near n (D.zs i) (D.hball_sub i (Metric.mem_closedBall_self D.hr_pos.le)) hdi) tendsto_const_nhds
  exact ⟨η, hs_cd, hs_bd, fun z hz hge => hs_one_ge z (subset_closure hz) hge, hη_ev,
    ae_of_ae_map measurable_prodMk_left.aemeasurable
      (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) hs_l2.coeFn_toLp),
    ae_of_ae_map measurable_prodMk_left.aemeasurable
      (ae_mono ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)) hs_l2.coeFn_toLp),
    ae_of_ae_map measurable_prodMk_left.aemeasurable
      (ae_mono (Measure.le_add_left le_rfl) hs_l2.coeFn_toLp)⟩

/-! ### Nonnegative positive-part approximation of a test function `V` -/

private lemma exists_pos_test_approx {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {V : ℂ → ℝ} (hV : IsTestFun D V) :
    ∃ (P : XSub hΩ D) (U : ℕ → ℂ → ℝ) (hU : ∀ n, IsTestFun D (U n)),
      (∀ n z, 0 ≤ U n z) ∧
      ‖P‖ ≤ ‖embedTest hΩ D V hV‖ ∧
      (∀ j : Fin D.N, evalCLM hΩ D j P = max (V (D.zs j)) 0) ∧
      Tendsto (fun n => embedTest hΩ D (U n) (hU n)) atTop (𝓝 P.1) := by
  obtain ⟨Mst, hMst_pos, hMst⟩ := smoothTransition_deriv_bound
  let τ : ℕ → ℝ → ℝ := fun n t => Real.smoothTransition (((n : ℝ) + 1) * t) * t
  have hτ_cd : ∀ n, ContDiff ℝ smTop (τ n) := fun n =>
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.mul contDiff_id)).mul contDiff_id
  have hτ_nn : ∀ n t, 0 ≤ τ n t := fun n t => by
    dsimp [τ]; by_cases ht : t ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht), zero_mul]
    · exact mul_nonneg (Real.smoothTransition.nonneg _) (le_of_not_ge ht)
  have hτ_zero : ∀ n, τ n 0 = 0 := fun n => by dsimp [τ]; simp
  have hτ_eq_of_ge : ∀ (n : ℕ) (t : ℝ), 1 / ((n : ℝ) + 1) ≤ t → τ n t = t := fun n t ht => by
    dsimp [τ]; have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.smoothTransition.one_of_one_le (by rw [one_div, inv_le_iff_one_le_mul₀ hp] at ht; linarith), one_mul]
  have hτ_le_max : ∀ n t, τ n t ≤ max t 0 := fun n t => by
    dsimp [τ]; by_cases ht : t ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht), zero_mul, max_eq_right ht]
    · rw [max_eq_left (le_of_not_ge ht)]
      exact mul_le_of_le_one_left (le_of_not_ge ht) (Real.smoothTransition.le_one _)
  have hτ_deriv : ∀ n t, deriv (τ n) t =
      ((n : ℝ) + 1) * t * deriv Real.smoothTransition (((n : ℝ) + 1) * t) +
        Real.smoothTransition (((n : ℝ) + 1) * t) := fun n t => by
    have h1 : HasDerivAt (fun x => Real.smoothTransition (((n : ℝ) + 1) * x))
        (deriv Real.smoothTransition (((n : ℝ) + 1) * t) * ((n : ℝ) + 1)) t := by
      have h := ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable smTop_ne_zero
        (((n : ℝ) + 1) * t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_mul ((n : ℝ) + 1))
      simpa only [Function.comp_def, mul_one] using h
    exact (h1.mul (hasDerivAt_id' t)).deriv.trans (by ring)
  have hτ_d_bd : ∀ n t, |deriv (τ n) t| ≤ Mst + 1 := fun n t => by
    rw [hτ_deriv]
    have hst_bd : |Real.smoothTransition (((n : ℝ) + 1) * t)| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
    have hprod_bd : |((n : ℝ) + 1) * t * deriv Real.smoothTransition (((n : ℝ) + 1) * t)| ≤ Mst := by
      by_cases hmem : ((n : ℝ) + 1) * t ∈ Set.Icc (0 : ℝ) 1
      · rw [abs_mul, abs_of_nonneg hmem.1]; exact (mul_le_of_le_one_left (abs_nonneg _) hmem.2).trans (hMst _)
      · have h0 : deriv Real.smoothTransition (((n : ℝ) + 1) * t) = 0 := by
          by_cases hlt : ((n : ℝ) + 1) * t < 0
          · exact smoothTransition_deriv_zero_of_le_zero hlt.le
          · exact smoothTransition_deriv_zero_of_ge_one (le_of_not_ge fun hle => hmem ⟨le_of_not_gt hlt, hle⟩)
        rw [h0, mul_zero, abs_zero]; exact hMst_pos.le
    exact (abs_add_le _ _).trans (add_le_add hprod_bd hst_bd)
  let U : ℕ → ℂ → ℝ := fun n z => τ n (V z)
  have hU_test : ∀ n, IsTestFun D (U n) := fun n => by
    refine ⟨(hτ_cd n).comp hV.1, hV.2.1.comp_left (hτ_zero n),
      (closure_mono (Function.support_subset_iff.mpr fun z hz => by
        by_contra h0; exact hz (by dsimp [U]; rw [Function.notMem_support.mp h0, hτ_zero n]))).trans hV.2.2.1,
      fun i => ?_⟩
    obtain ⟨ρ, hρ, hc⟩ := hV.2.2.2 i
    exact ⟨ρ, hρ, fun z hz => by dsimp [U]; rw [hc z hz]⟩
  let lim_fn : Fin 3 × ℂ → ℝ
    | (0, z) => max (V z) 0
    | (1, z) => if 0 < V z then dx V z else 0
    | (2, z) => if 0 < V z then dy V z else 0
  have hlim_pt : ∀ p : Fin 3 × ℂ, Tendsto (fun n => packGrad (U n) p) atTop (𝓝 (lim_fn p)) := fun p => by
    have hτ_t : ∀ t, Tendsto (fun n => τ n t) atTop (𝓝 (max t 0)) := fun t => by
      by_cases ht : 0 < t
      · rw [max_eq_left ht.le]
        obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (ge_mem_nhds ht))
        exact tendsto_atTop_of_eventually_const fun n hn => hτ_eq_of_ge n t (hN n hn)
      · push Not at ht; rw [max_eq_right ht]
        exact tendsto_const_nhds.congr fun n => by
          dsimp [τ]; rw [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht), zero_mul]
    have hτ'_t : ∀ t, Tendsto (fun n => deriv (τ n) t) atTop (𝓝 (if 0 < t then 1 else 0)) := fun t => by
      by_cases ht : 0 < t
      · simp only [ht, ↓reduceIte]
        obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds ht))
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have hgt : 1 < ((n : ℝ) + 1) * t := by
          have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have h1 := hN n hn; rw [one_div, inv_lt_iff_one_lt_mul₀ hp] at h1; linarith
        rw [hτ_deriv, smoothTransition_deriv_zero_of_ge_one hgt.le, Real.smoothTransition.one_of_one_le hgt.le]; ring
      · simp only [ht, ↓reduceIte]; push Not at ht
        exact tendsto_const_nhds.congr fun n => by
          rw [hτ_deriv, smoothTransition_deriv_zero_of_le_zero (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht),
            Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht)]; ring
    match p with
    | (0, z) => exact hτ_t (V z)
    | (1, z) =>
      rw [show (fun n => packGrad (U n) (1, z)) = fun n => deriv (τ n) (V z) * dx V z from funext fun n =>
        dx_comp_real ((hτ_cd n).differentiable smTop_ne_zero) (hV.1.differentiable smTop_ne_zero) z]
      simpa only [ite_mul, one_mul, zero_mul] using (hτ'_t (V z)).mul_const (dx V z)
    | (2, z) =>
      rw [show (fun n => packGrad (U n) (2, z)) = fun n => deriv (τ n) (V z) * dy V z from funext fun n =>
        dy_comp_real ((hτ_cd n).differentiable smTop_ne_zero) (hV.1.differentiable smTop_ne_zero) z]
      simpa only [ite_mul, one_mul, zero_mul] using (hτ'_t (V z)).mul_const (dy V z)
  have hlim_dom : ∀ n p, ‖packGrad (U n) p‖ ≤ (Mst + 1) * |packGrad V p| := fun n p => by
    match p with
    | (0, z) =>
      rw [packGrad_zero, packGrad_zero, Real.norm_eq_abs]; change |τ n (V z)| ≤ _
      rw [abs_of_nonneg (hτ_nn n _)]
      exact (hτ_le_max n (V z)).trans ((max_le (le_abs_self _) (abs_nonneg _)).trans
        (le_mul_of_one_le_left (abs_nonneg _) (by linarith)))
    | (1, z) =>
      rw [packGrad_one, packGrad_one, dx_comp_real ((hτ_cd n).differentiable smTop_ne_zero) (hV.1.differentiable smTop_ne_zero) z,
        Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hτ_d_bd n _) (abs_nonneg _)
    | (2, z) =>
      rw [packGrad_two, packGrad_two, dy_comp_real ((hτ_cd n).differentiable smTop_ne_zero) (hV.1.differentiable smTop_ne_zero) z,
        Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hτ_d_bd n _) (abs_nonneg _)
  have hlim_m : AEStronglyMeasurable lim_fn (μtot D) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (memLp_packGrad hΩ D (hU_test n)).aestronglyMeasurable)
      (Filter.Eventually.of_forall hlim_pt)
  have hdom_l2 : MemLp (fun p => (Mst + 1) * |packGrad V p|) 2 (μtot D) :=
    ((memLp_packGrad hΩ D hV).norm).const_mul (Mst + 1) |>.congr_norm
      (((memLp_packGrad hΩ D hV).aestronglyMeasurable.norm).const_mul (Mst + 1))
      (Filter.Eventually.of_forall fun p => by simp [Real.norm_eq_abs])
  have hlim_l2 : MemLp lim_fn 2 (μtot D) := hdom_l2.mono' hlim_m (Filter.Eventually.of_forall fun p =>
    le_of_tendsto (hlim_pt p).norm (Filter.Eventually.of_forall fun n => hlim_dom n p))
  let PH : HSpace D := hlim_l2.toLp lim_fn
  have htend : Tendsto (fun n => embedTest hΩ D (U n) (hU_test n)) atTop (𝓝 PH) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n => ∫ p, ‖packGrad (U n) p - lim_fn p‖ ^ 2 ∂μtot D) atTop (𝓝 0) := by
      have ht := tendsto_integral_of_dominated_convergence (fun p => 4 * ((Mst + 1) * |packGrad V p|) ^ 2)
        (fun n => ((memLp_packGrad hΩ D (hU_test n)).aestronglyMeasurable.sub hlim_m).norm.pow 2)
        (hdom_l2.integrable_sq.const_mul 4)
        (fun n => Filter.Eventually.of_forall fun p => by
          have h2 := le_of_tendsto (hlim_pt p).norm (Filter.Eventually.of_forall fun m => hlim_dom m p)
          have hs : ‖packGrad (U n) p - lim_fn p‖ ≤ 2 * ((Mst + 1) * |packGrad V p|) := by
            linarith [norm_sub_le (packGrad (U n) p) (lim_fn p), hlim_dom n p]
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans_eq (by ring))
        (Filter.Eventually.of_forall fun p => by simpa using ((hlim_pt p).sub_const (lim_fn p)).norm.pow 2)
      simpa using ht
    have hsqt := (Real.continuous_sqrt.tendsto 0).comp h0; rw [Real.sqrt_zero] at hsqt
    refine hsqt.congr fun n => ?_
    have hsq : ‖embedTest hΩ D (U n) (hU_test n) - PH‖ ^ 2 = ∫ p, ‖packGrad (U n) p - lim_fn p‖ ^ 2 ∂μtot D := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (embedTest hΩ D (U n) (hU_test n)) PH,
        (memLp_packGrad hΩ D (hU_test n)).coeFn_toLp, hlim_l2.coeFn_toLp] with p hps hp1 hp2
      change inner ℝ ((embedTest hΩ D (U n) (hU_test n) - PH) p) ((embedTest hΩ D (U n) (hU_test n) - PH) p) = _
      rw [hps, Pi.sub_apply]
      have h1 : (embedTest hΩ D (U n) (hU_test n)) p = packGrad (U n) p := hp1
      have h2 : PH p = lim_fn p := hp2
      rw [h1, h2]; simp [RCLike.inner_apply, Real.norm_eq_abs, sq]
    dsimp only [Function.comp_apply]; rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hP_mem : PH ∈ XSub hΩ D :=
    (testSub hΩ D).isClosed_topologicalClosure.mem_of_tendsto htend
      (Filter.Eventually.of_forall fun n => subset_closure ⟨U n, hU_test n, rfl⟩)
  let P : XSub hΩ D := ⟨PH, hP_mem⟩
  have hP_norm : ‖P‖ ≤ ‖embedTest hΩ D V hV‖ := by
    have hsq : ‖P‖ ^ 2 ≤ ‖embedTest hΩ D V hV‖ ^ 2 := by
      change ‖PH‖ ^ 2 ≤ ‖embedTest hΩ D V hV‖ ^ 2
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine integral_mono_ae
        (hlim_l2.integrable_sq.congr (by filter_upwards [hlim_l2.coeFn_toLp] with p hp; change _ = inner ℝ (PH p) (PH p); rw [show PH p = lim_fn p from hp]; simp [RCLike.inner_apply, sq]))
        ((memLp_packGrad hΩ D hV).integrable_sq.congr (by filter_upwards [(memLp_packGrad hΩ D hV).coeFn_toLp] with p hp; change _ = inner ℝ ((embedTest hΩ D V hV) p) ((embedTest hΩ D V hV) p); rw [show (embedTest hΩ D V hV) p = packGrad V p from hp]; simp [RCLike.inner_apply, sq])) ?_
      filter_upwards [hlim_l2.coeFn_toLp, (memLp_packGrad hΩ D hV).coeFn_toLp] with p hp1 hp2
      change inner ℝ (PH p) (PH p) ≤ inner ℝ ((embedTest hΩ D V hV) p) ((embedTest hΩ D V hV) p)
      rw [show PH p = lim_fn p from hp1, show (embedTest hΩ D V hV) p = packGrad V p from hp2]
      simp only [RCLike.inner_apply, conj_trivial]
      match p with
      | (0, z) =>
        dsimp only [lim_fn, packGrad]
        have : |max (V z) 0| ≤ |V z| := by
          rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)
        nlinarith [sq_abs (max (V z) 0), sq_abs (V z), abs_nonneg (max (V z) 0)]
      | (1, z) => dsimp only [lim_fn, packGrad]; split_ifs <;> nlinarith [sq_nonneg (dx V z)]
      | (2, z) => dsimp only [lim_fn, packGrad]; split_ifs <;> nlinarith [sq_nonneg (dy V z)]
    nlinarith [norm_nonneg P, norm_nonneg (embedTest hΩ D V hV)]
  have hP_ev : ∀ j : Fin D.N, evalCLM hΩ D j P = max (V (D.zs j)) 0 := fun j => by
    have ht_sub : Tendsto (fun n => (⟨embedTest hΩ D (U n) (hU_test n), subset_closure ⟨U n, hU_test n, rfl⟩⟩ : XSub hΩ D)) atTop (𝓝 P) :=
      tendsto_subtype_rng.mpr htend
    exact tendsto_nhds_unique (((evalCLM hΩ D j).continuous.tendsto P).comp ht_sub |>.congr fun n => evalCLM_embedTest hΩ D j (hU_test n)) (hlim_pt (0, D.zs j))
  exact ⟨P, U, hU_test, fun n z => hτ_nn n (V z), hP_norm, hP_ev, htend⟩

/-! ### AM-GM Cauchy-Schwarz continuity for `f ↦ ∫_Ω χ * comp0 f * s` -/

private lemma chi_weighted_diff_le {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {s : ℂ → ℝ} (hs_m : AEStronglyMeasurable s (volume.restrict Ω))
    (hs_bd : ∀ z ∈ Ω, 0 ≤ s z ∧ s z ≤ 1) (f g : HSpace D) :
    |(∫ z in Ω, D.χ z * comp0 f z * s z) - ∫ z in Ω, D.χ z * comp0 g z * s z| ≤
      Real.sqrt (2 * Real.pi * ∫ z in Ω, D.χ z) * ‖f - g‖ := by
  have hχ_int : IntegrableOn D.χ Ω := intOn_of_contOn_compact hΩ.2.2.1 D.hχ_cd.continuous.continuousOn
  have hχ_nn : 0 ≤ ∫ z in Ω, D.χ z := setIntegral_nonneg hΩ.1.measurableSet fun z hz => (D.hχ_pos z (subset_closure hz)).le
  have hi_s : ∀ h : HSpace D, Integrable (fun z => D.χ z * comp0 h z * s z) (volume.restrict Ω) := fun h =>
    (chi_mul_comp0_int hΩ D h).abs.mono' ((chi_mul_comp0_int hΩ D h).aestronglyMeasurable.mul hs_m) (by
      filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs_bd z hz).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hs_bd z hz).2)
  have hsub_ae : ∀ᵐ z ∂volume.restrict Ω, comp0 f z - comp0 g z = comp0 (f - g) z :=
    vol_ac_much hΩ D (ae_of_ae_map measurable_prodMk_left.aemeasurable
      (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) ((Lp.coeFn_sub f g).mono fun _ h => h.symm)))
  have hsq_m : Integrable (fun z => comp0 (f - g) z ^ 2) (μχ D) := by
    have h0 := (Lp.memLp (f - g)).integrable_sq.mono_measure
      ((Measure.le_add_right (Measure.le_add_right le_rfl)) : (μχ D).map (Prod.mk 0) ≤ μtot D)
    exact (integrable_map_measure h0.aestronglyMeasurable measurable_prodMk_left.aemeasurable).mp h0
  have hsq_int : Integrable (fun z => D.χ z * comp0 (f - g) z ^ 2) (volume.restrict Ω) := by
    unfold μχ at hsq_m
    have h2 := (integrable_withDensity_iff_integrable_smul₀'
      (f := fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z))
      (measurable_const.mul (measurable_χ D)).ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hsq_m
    refine (h2.const_mul (2 * Real.pi)).congr ?_
    filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with z hz
    dsimp only [Function.comp_apply, smul_eq_mul, Pi.mul_apply]
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (D.hχ_pos z (subset_closure hz)).le)]; field_simp [Real.pi_pos.ne']
  have hsq_le : ∫ z in Ω, D.χ z * comp0 (f - g) z ^ 2 ≤ 2 * Real.pi * ‖f - g‖ ^ 2 := by
    have h0 : ∫ z, comp0 (f - g) z ^ 2 ∂μχ D ≤ ‖f - g‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hi_tot : Integrable (fun p => inner ℝ ((f - g) p) ((f - g) p)) (μtot D) :=
        (Lp.memLp (f - g)).integrable_sq.congr (Filter.Eventually.of_forall fun _ => by simp [RCLike.inner_apply, sq])
      have hm : ∫ z, comp0 (f - g) z ^ 2 ∂μχ D = ∫ p, inner ℝ ((f - g) p) ((f - g) p) ∂((μχ D).map (Prod.mk 0)) := by
        rw [integral_map measurable_prodMk_left.aemeasurable (hi_tot.mono_measure (Measure.le_add_right (Measure.le_add_right le_rfl))).aestronglyMeasurable]
        congr 1; ext z; simp [RCLike.inner_apply, comp0, sq]
      rw [hm]
      exact integral_mono_measure (Measure.le_add_right (Measure.le_add_right le_rfl))
        (Filter.Eventually.of_forall fun p => mul_self_nonneg ((f - g) p)) hi_tot
    have heq_m : ∫ z, comp0 (f - g) z ^ 2 ∂μχ D = (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * comp0 (f - g) z ^ 2 := by
      unfold μχ
      rw [integral_withDensity_eq_integral_toReal_smul
        (f := fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z))
        (measurable_const.mul (measurable_χ D)).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
      refine setIntegral_congr_fun hΩ.1.measurableSet fun z hz => ?_
      dsimp only [Function.comp_apply, smul_eq_mul, Pi.mul_apply]
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (D.hχ_pos z (subset_closure hz)).le)]; ring
    rw [heq_m] at h0
    have := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 2 * Real.pi)
    have hcan : 2 * Real.pi * ((2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * comp0 (f - g) z ^ 2) =
        ∫ z in Ω, D.χ z * comp0 (f - g) z ^ 2 := by field_simp [Real.pi_pos.ne']
    linarith
  have hi_a : Integrable (fun z => D.χ z * |comp0 (f - g) z|) (volume.restrict Ω) :=
    (chi_mul_comp0_int hΩ D (f - g)).abs.congr (by
      filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with z hz
      rw [abs_mul, abs_of_pos (D.hχ_pos z (subset_closure hz))])
  let A := ∫ z in Ω, D.χ z
  let B := ∫ z in Ω, D.χ z * comp0 (f - g) z ^ 2
  have ham : ∀ t : ℝ, 0 < t → ∫ z in Ω, D.χ z * |comp0 (f - g) z| ≤ (t / 2) * A + (1 / (2 * t)) * B := fun t ht => by
    calc ∫ z in Ω, D.χ z * |comp0 (f - g) z|
        ≤ ∫ z in Ω, ((t / 2) * D.χ z + (1 / (2 * t)) * (D.χ z * comp0 (f - g) z ^ 2)) := by
          refine integral_mono_ae hi_a ((hχ_int.const_mul _).add (hsq_int.const_mul _)) ?_
          filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with z hz
          have hsq' : t * |comp0 (f - g) z| ≤ (t ^ 2 + comp0 (f - g) z ^ 2) / 2 := by
            nlinarith [sq_nonneg (t - |comp0 (f - g) z|), sq_abs (comp0 (f - g) z)]
          have h1 : |comp0 (f - g) z| ≤ t / 2 + (1 / (2 * t)) * comp0 (f - g) z ^ 2 := by
            have := mul_le_mul_of_nonneg_left hsq' (inv_nonneg.mpr ht.le)
            have heq1 : t⁻¹ * (t * |comp0 (f - g) z|) = |comp0 (f - g) z| := by field_simp [ht.ne']
            have heq2 : t⁻¹ * ((t ^ 2 + comp0 (f - g) z ^ 2) / 2) = t / 2 + (1 / (2 * t)) * comp0 (f - g) z ^ 2 := by field_simp [ht.ne']
            rwa [heq1, heq2] at this
          have h2 := mul_le_mul_of_nonneg_left h1 (D.hχ_pos z (subset_closure hz)).le
          calc D.χ z * |comp0 (f - g) z|
              ≤ D.χ z * (t / 2 + 1 / (2 * t) * comp0 (f - g) z ^ 2) := h2
            _ = t / 2 * D.χ z + 1 / (2 * t) * (D.χ z * comp0 (f - g) z ^ 2) := by ring
      _ = (∫ z in Ω, (t / 2) * D.χ z) + ∫ z in Ω, (1 / (2 * t)) * (D.χ z * comp0 (f - g) z ^ 2) :=
          integral_add (hχ_int.const_mul (t / 2)) (hsq_int.const_mul (1 / (2 * t)))
      _ = (t / 2) * A + (1 / (2 * t)) * B := by
          rw [integral_const_mul, integral_const_mul]
  have hcs : ∫ z in Ω, D.χ z * |comp0 (f - g) z| ≤ Real.sqrt A * Real.sqrt B := by
    have hA_nn : 0 ≤ A := hχ_nn
    have hB_nn : 0 ≤ B := setIntegral_nonneg hΩ.1.measurableSet fun z hz => mul_nonneg (D.hχ_pos z (subset_closure hz)).le (sq_nonneg _)
    by_cases hA0 : A = 0
    · rw [hA0, Real.sqrt_zero, zero_mul]; refine le_of_forall_pos_le_add fun ε hε => ?_
      have h1 := ham ((B + 1) / (2 * ε)) (by positivity)
      rw [hA0, mul_zero, zero_add] at h1
      have h2 : 1 / (2 * ((B + 1) / (2 * ε))) * B ≤ ε := by
        rw [show 1 / (2 * ((B + 1) / (2 * ε))) * B = ε * (B / (B + 1)) by field_simp]
        exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).mpr (by linarith))
      linarith
    · by_cases hB0 : B = 0
      · rw [hB0, Real.sqrt_zero, mul_zero]; refine le_of_forall_pos_le_add fun ε hε => ?_
        have hA_p : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have h1 := ham (2 * ε / A) (by positivity)
        rw [hB0, mul_zero, add_zero, show (2 * ε / A) / 2 * A = ε by field_simp [hA_p.ne']] at h1
        linarith
      · have hA_p : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hB_p : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_p
        have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_p
        have h1 := ham (Real.sqrt B / Real.sqrt A) (by positivity)
        have heq : (Real.sqrt B / Real.sqrt A) / 2 * A + 1 / (2 * (Real.sqrt B / Real.sqrt A)) * B =
            Real.sqrt A * Real.sqrt B := by
          have hAA : A = Real.sqrt A * Real.sqrt A := (Real.mul_self_sqrt hA_p.le).symm
          have hBB : B = Real.sqrt B * Real.sqrt B := (Real.mul_self_sqrt hB_p.le).symm
          have hneA := hsA.ne'; have hneB := hsB.ne'
          calc (Real.sqrt B / Real.sqrt A) / 2 * A + 1 / (2 * (Real.sqrt B / Real.sqrt A)) * B
              = (Real.sqrt B / Real.sqrt A) / 2 * (Real.sqrt A * Real.sqrt A) +
                1 / (2 * (Real.sqrt B / Real.sqrt A)) * (Real.sqrt B * Real.sqrt B) := by rw [← hAA, ← hBB]
            _ = Real.sqrt A * Real.sqrt B := by field_simp [hneA, hneB]; ring
        linarith
  calc |(∫ z in Ω, D.χ z * comp0 f z * s z) - ∫ z in Ω, D.χ z * comp0 g z * s z|
      = |∫ z in Ω, D.χ z * (comp0 f z - comp0 g z) * s z| := by
        rw [← integral_sub (hi_s f) (hi_s g)]
        exact congrArg abs (integral_congr_ae (Filter.Eventually.of_forall fun z => by ring))
    _ ≤ ∫ z in Ω, |D.χ z * (comp0 f z - comp0 g z) * s z| := abs_integral_le_integral_abs
    _ ≤ ∫ z in Ω, D.χ z * |comp0 (f - g) z| := by
        refine integral_mono_ae (Integrable.congr ((hi_s f).sub (hi_s g))
          (Filter.Eventually.of_forall fun z => by dsimp only [Pi.sub_apply]; ring) |>.abs) hi_a ?_
        filter_upwards [ae_restrict_mem hΩ.1.measurableSet, hsub_ae] with z hz heq
        rw [heq, abs_mul, abs_mul, abs_of_pos (D.hχ_pos z (subset_closure hz)), abs_of_nonneg (hs_bd z hz).1]
        exact mul_le_of_le_one_right (mul_nonneg (D.hχ_pos z (subset_closure hz)).le (abs_nonneg _)) (hs_bd z hz).2
    _ ≤ Real.sqrt A * Real.sqrt B := hcs
    _ ≤ Real.sqrt A * Real.sqrt (2 * Real.pi * ‖f - g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq_le) (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * Real.pi * A) * ‖f - g‖ := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) (‖f - g‖ ^ 2), Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) A]; ring

/-! ### Test-function IBP lower bound against `η` -/

private lemma dirichlet_rem_bound {w dxw dyw dxρ dyρ d2ρ d1s Cw δ Mw0 Mw1 Mρ1 Mρ2 : ℝ}
    (hδ : 0 < δ) (hcs_nn : 0 ≤ d1s) (hcs_le : d1s ≤ 2)
    (hw0 : |w| ≤ max Mw0 0) (hw1 : |dxw| + |dyw| ≤ max Mw1 0)
    (hρ1 : |dxρ| + |dyρ| ≤ max Mρ1 0) (hρ2 : |d2ρ| ≤ max Mρ2 0)
    (hCw : 2 * (max Mw0 0 * max Mρ2 0 + max Mw1 0 * max Mρ1 0) ≤ Cw) :
    (d1s / δ) * (w * d2ρ + dxw * dxρ + dyw * dyρ) ≤ Cw / δ := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_div, abs_of_pos hδ, abs_of_nonneg hcs_nn]
  have htri : |w * d2ρ + dxw * dxρ + dyw * dyρ| ≤
      |w| * |d2ρ| + |dxw| * |dxρ| + |dyw| * |dyρ| := by
    have hA := abs_add_le (w * d2ρ + dxw * dxρ) (dyw * dyρ)
    have hB := abs_add_le (w * d2ρ) (dxw * dxρ)
    rw [abs_mul dyw] at hA; rw [abs_mul w, abs_mul dxw] at hB; linarith
  have hm1 : |w| * |d2ρ| ≤ max Mw0 0 * max Mρ2 0 :=
    mul_le_mul hw0 hρ2 (abs_nonneg _) (le_max_right _ _)
  have hm2 : |dxw| * |dxρ| + |dyw| * |dyρ| ≤ max Mw1 0 * max Mρ1 0 := by
    have hprod := mul_le_mul hw1 hρ1 (add_nonneg (abs_nonneg _) (abs_nonneg _)) (le_max_right _ _)
    have hnn1 : 0 ≤ |dxw| * |dyρ| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hnn2 : 0 ≤ |dyw| * |dxρ| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hsum : |w * d2ρ + dxw * dxρ + dyw * dyρ| ≤ max Mw0 0 * max Mρ2 0 + max Mw1 0 * max Mρ1 0 := by
    linarith
  have h1 := mul_le_mul (div_le_div_of_nonneg_right hcs_le hδ.le) hsum (abs_nonneg _) (div_nonneg (by norm_num) hδ.le)
  calc d1s / δ * |w * d2ρ + dxw * dxρ + dyw * dyρ|
      ≤ (2 / δ) * (max Mw0 0 * max Mρ2 0 + max Mw1 0 * max Mρ1 0) := h1
    _ = (2 * (max Mw0 0 * max Mρ2 0 + max Mw1 0 * max Mρ1 0)) / δ := by ring
    _ ≤ Cw / δ := div_le_div_of_nonneg_right hCw hδ.le

private lemma dirichlet_ibp_test {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {ρ α β : ℂ → ℝ} {δ₁ m₀ δ C_strip Mw0 Mw1 Mρ1 Mρ2 : ℝ}
    (hρ_cd : ContDiff ℝ smTop ρ) (hα_cd : ContDiff ℝ smTop α) (hβ_cd : ContDiff ℝ smTop β)
    (hδ₁ : 0 < δ₁) (hδ : 0 < δ) (hC_strip : 0 < C_strip)
    (hα_one : ∀ z ∈ closure Ω, Metric.infDist z (frontier Ω) ≤ δ₁ / 2 → α z = 1)
    (hα_zero : ∀ z, δ₁ ≤ Metric.infDist z (frontier Ω) → α z = 0)
    (hβ_one : ∀ z ∈ closure Ω, Metric.infDist z (frontier Ω) ≤ δ₁ → β z = 1)
    (hm₀ : ∀ z ∈ closure Ω, δ₁ / 2 ≤ Metric.infDist z (frontier Ω) →
      Metric.infDist z (frontier Ω) ≤ δ₁ → m₀ ≤ ρ z)
    (hδ_m₀ : δ < m₀ / 2)
    (hw_ext_cd : ContDiff ℝ smTop (fun z => β z * wFun D z))
    (hMw0 : ∀ z ∈ closure Ω, |β z * wFun D z| ≤ max Mw0 0)
    (hMw1 : ∀ z ∈ closure Ω, |dx (fun q => β q * wFun D q) z| + |dy (fun q => β q * wFun D q) z| ≤ max Mw1 0)
    (hMρ1 : ∀ z ∈ closure Ω, |dx ρ z| + |dy ρ z| ≤ max Mρ1 0)
    (hMρ2 : ∀ z ∈ closure Ω, |dx (dx ρ) z + dy (dy ρ) z| ≤ max Mρ2 0)
    {η : XSub hΩ D}
    (hs_cd : ContDiff ℝ smTop (fun z => 1 - α z * (1 - concaveStep (ρ z / δ))))
    (hs_one_ge : ∀ z ∈ Ω, δ₁ / 2 ≤ Metric.infDist z (frontier Ω) →
      (1 - α z * (1 - concaveStep (ρ z / δ))) = 1)
    (hae0 : comp0 η.1 =ᵐ[μχ D] fun z => 1 - α z * (1 - concaveStep (ρ z / δ)))
    (hae1 : comp1 η.1 =ᵐ[μw D] dx (fun z => 1 - α z * (1 - concaveStep (ρ z / δ))))
    (hae2 : comp2 η.1 =ᵐ[μw D] dy (fun z => 1 - α z * (1 - concaveStep (ρ z / δ))))
    {U : ℂ → ℝ} (hU : IsTestFun D U) (hU_nn : ∀ z, 0 ≤ U z)
    (hstrip_U : ∫ z in {z ∈ Ω | Metric.infDist z (frontier Ω) < δ₁ ∧ ρ z < δ}, |U z| ≤
      C_strip * (δ * Real.sqrt δ) * ‖embedTest hΩ D U hU‖) :
    let s : ℂ → ℝ := fun z => 1 - α z * (1 - concaveStep (ρ z / δ))
    let C_w : ℝ := 2 * (max Mw0 0 * max Mρ2 0 + max Mw1 0 * max Mρ1 0) + 1
    (2 * Real.pi)⁻¹ * (∫ z in Ω, D.χ z * U z * s z) -
      (2 * Real.pi)⁻¹ * (C_w * C_strip * Real.sqrt δ) * ‖embedTest hΩ D U hU‖ ≤
    @inner ℝ (HSpace D) _ (embedTest hΩ D U hU) η.1 := by
  intro s C_w
  let w_ext : ℂ → ℝ := fun z => β z * wFun D z
  have hC_w_pos : 0 < C_w := by dsimp [C_w]; positivity
  have hU_fr : ∀ z ∈ frontier Ω, U z = 0 := fun z hz => by
    by_contra hne
    have hmem : z ∈ Ω := hU.2.2.1 (subset_closure hne)
    exact hz.2 (by rwa [hΩ.1.interior_eq])
  have hs_d_zero : ∀ z ∈ Ω, δ₁ / 2 < Metric.infDist z (frontier Ω) → dx s z = 0 ∧ dy s z = 0 := fun z hz hgt => by
    have hev : s =ᶠ[nhds z] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem ((hΩ.1.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt _))).mem_nhds ⟨hz, hgt⟩)
        fun q hq => hs_one_ge q hq.1 hq.2.le
    have hfd : fderiv ℝ s z = 0 := hev.fderiv_eq.trans (fderiv_const_apply (1 : ℝ))
    exact ⟨by rw [dx_eq_fderiv (hs_cd.differentiable smTop_ne_zero z), hfd]; simp,
      by rw [dy_eq_fderiv (hs_cd.differentiable smTop_ne_zero z), hfd]; simp⟩
  have hinner_eq : @inner ℝ (HSpace D) _ (embedTest hΩ D U hU) η.1 =
      (2 * Real.pi)⁻¹ * ((∫ z in Ω, D.χ z * U z * s z) +
        ∫ z in Ω, w_ext z * (dx U z * dx s z + dy U z * dy s z)) := by
    have hi_tot : Integrable (fun p => (embedTest hΩ D U hU) p * η.1 p) (μtot D) :=
      (L2.integrable_inner (𝕜 := ℝ) (embedTest hΩ D U hU) η.1).congr
        (Filter.Eventually.of_forall fun p => by simp [RCLike.inner_apply, mul_comm])
    have heq_comm : @inner ℝ (HSpace D) _ (embedTest hΩ D U hU) η.1 =
        ∫ p, (embedTest hΩ D U hU) p * η.1 p ∂μtot D := by
      rw [L2.inner_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p => by
        show η.1 p * (embedTest hΩ D U hU) p = (embedTest hΩ D U hU) p * η.1 p; ring)
    have hadd_tot : ∫ p, (embedTest hΩ D U hU) p * η.1 p ∂μtot D =
        ((∫ p, (embedTest hΩ D U hU) p * η.1 p ∂((μχ D).map (Prod.mk 0))) +
         (∫ p, (embedTest hΩ D U hU) p * η.1 p ∂((μw D).map (Prod.mk 1)))) +
        (∫ p, (embedTest hΩ D U hU) p * η.1 p ∂((μw D).map (Prod.mk 2))) := by
      have h1 := integral_add_measure (μ := (μχ D).map (Prod.mk 0) + (μw D).map (Prod.mk 1)) (ν := (μw D).map (Prod.mk 2))
        (hi_tot.mono_measure (Measure.le_add_right le_rfl)) (hi_tot.mono_measure (Measure.le_add_left le_rfl))
      have h2 := integral_add_measure (μ := (μχ D).map (Prod.mk 0)) (ν := (μw D).map (Prod.mk 1))
        (hi_tot.mono_measure ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)))
        (hi_tot.mono_measure ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)))
      exact h1.trans (congrArg (· + _) h2)
    rw [heq_comm, hadd_tot]
    have hm0 : ∫ p, (embedTest hΩ D U hU) p * η.1 p ∂((μχ D).map (Prod.mk 0)) = ∫ z, U z * s z ∂μχ D := by
      rw [integral_map measurable_prodMk_left.aemeasurable
        (hi_tot.mono_measure ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl))).aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [ae_of_ae_map measurable_prodMk_left.aemeasurable
        (ae_mono ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)) (memLp_packGrad hΩ D hU).coeFn_toLp), hae0] with z h1 h2
      change (memLp_packGrad hΩ D hU).toLp (packGrad U) (0, z) * comp0 η.1 z = _; rw [h1, h2]; rfl
    have hm1 : ∫ p, (embedTest hΩ D U hU) p * η.1 p ∂((μw D).map (Prod.mk 1)) = ∫ z, dx U z * dx s z ∂μw D := by
      rw [integral_map measurable_prodMk_left.aemeasurable
        (hi_tot.mono_measure ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl))).aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [ae_of_ae_map measurable_prodMk_left.aemeasurable
        (ae_mono ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)) (memLp_packGrad hΩ D hU).coeFn_toLp), hae1] with z h1 h2
      change (memLp_packGrad hΩ D hU).toLp (packGrad U) (1, z) * comp1 η.1 z = _; rw [h1, h2]; rfl
    have hm2 : ∫ p, (embedTest hΩ D U hU) p * η.1 p ∂((μw D).map (Prod.mk 2)) = ∫ z, dy U z * dy s z ∂μw D := by
      rw [integral_map measurable_prodMk_left.aemeasurable
        (hi_tot.mono_measure (Measure.le_add_left le_rfl)).aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [ae_of_ae_map measurable_prodMk_left.aemeasurable
        (ae_mono (Measure.le_add_left le_rfl) (memLp_packGrad hΩ D hU).coeFn_toLp), hae2] with z h1 h2
      change (memLp_packGrad hΩ D hU).toLp (packGrad U) (2, z) * comp2 η.1 z = _; rw [h1, h2]; rfl
    rw [hm0, hm1, hm2]
    have hc_eq : ∫ z, U z * s z ∂μχ D = (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * U z * s z := by
      change ∫ z, U z * s z ∂((volume.restrict Ω).withDensity fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z)) = _
      rw [integral_withDensity_eq_integral_toReal_smul
        (f := fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z))
        (measurable_const.mul (measurable_χ D)).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
      refine setIntegral_congr_fun hΩ.1.measurableSet fun z hz => ?_
      dsimp only [Function.comp_apply, smul_eq_mul]
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (D.hχ_pos z (subset_closure hz)).le)]; ring
    have hw_int : ∀ (F : ℂ → ℝ), (∀ z ∈ Ω, δ₁ / 2 < Metric.infDist z (frontier Ω) → F z = 0) →
        ∫ z, F z ∂μw D = (2 * Real.pi)⁻¹ * ∫ z in Ω, w_ext z * F z := fun F hF0 => by
      change ∫ z, F z ∂((volume.restrict Ω).withDensity fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * wFun D z)) = _
      rw [integral_withDensity_eq_integral_toReal_smul
        (f := fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * wFun D z))
        (measurable_const.mul (measurable_wFun D)).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
      refine setIntegral_congr_fun hΩ.1.measurableSet fun z hz => ?_
      dsimp only [Function.comp_apply, smul_eq_mul]
      have hwnn : 0 ≤ (2 * Real.pi)⁻¹ * wFun D z :=
        mul_nonneg (by positivity) (inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _)))
      rw [ENNReal.toReal_ofReal hwnn]
      by_cases hd : Metric.infDist z (frontier Ω) ≤ δ₁ / 2
      · dsimp [w_ext]; rw [hβ_one z (subset_closure hz) (by linarith), one_mul]; ring
      · rw [hF0 z hz (lt_of_not_ge hd), mul_zero, mul_zero, mul_zero]
    rw [hc_eq, hw_int _ (fun z hz hd => by rw [(hs_d_zero z hz hd).1, mul_zero]),
      hw_int _ (fun z hz hd => by rw [(hs_d_zero z hz hd).2, mul_zero])]
    have hi1 := intOn_of_contOn_compact hΩ.2.2.1 (hw_ext_cd.continuous.mul ((contDiff_dx hU.1).continuous.mul (contDiff_dx hs_cd).continuous)).continuousOn
    have hi2 := intOn_of_contOn_compact hΩ.2.2.1 (hw_ext_cd.continuous.mul ((contDiff_dy hU.1).continuous.mul (contDiff_dy hs_cd).continuous)).continuousOn
    have hsum : ∫ z in Ω, w_ext z * (dx U z * dx s z + dy U z * dy s z) =
        (∫ z in Ω, w_ext z * (dx U z * dx s z)) + ∫ z in Ω, w_ext z * (dy U z * dy s z) :=
      (setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by ring).trans (integral_add hi1 hi2)
    rw [hsum]; ring
  rw [hinner_eq]
  have hibp_x := EL.integral_mul_dx_eq_neg hΩ (hU.1.mul hw_ext_cd) (contDiff_dx hs_cd) (fun z hz => by simp [hU_fr z hz])
  have hibp_y := EL.integral_mul_dy_eq_neg hΩ (hU.1.mul hw_ext_cd) (contDiff_dy hs_cd) (fun z hz => by simp [hU_fr z hz])
  have hgrad_ibp : ∫ z in Ω, w_ext z * (dx U z * dx s z + dy U z * dy s z) =
      -∫ z in Ω, U z * (w_ext z * (dx (dx s) z + dy (dy s) z) + dx w_ext z * dx s z + dy w_ext z * dy s z) := by
    have hix1 := intOn_of_contOn_compact hΩ.2.2.1 (((contDiff_dx hU.1).continuous.mul hw_ext_cd.continuous).mul (contDiff_dx hs_cd).continuous).continuousOn
    have hix2 := intOn_of_contOn_compact hΩ.2.2.1 ((hU.1.continuous.mul (contDiff_dx hw_ext_cd).continuous).mul (contDiff_dx hs_cd).continuous).continuousOn
    have hiy1 := intOn_of_contOn_compact hΩ.2.2.1 (((contDiff_dy hU.1).continuous.mul hw_ext_cd.continuous).mul (contDiff_dy hs_cd).continuous).continuousOn
    have hiy2 := intOn_of_contOn_compact hΩ.2.2.1 ((hU.1.continuous.mul (contDiff_dy hw_ext_cd).continuous).mul (contDiff_dy hs_cd).continuous).continuousOn
    have hixL := intOn_of_contOn_compact hΩ.2.2.1 ((hU.1.continuous.mul hw_ext_cd.continuous).mul (contDiff_dx (contDiff_dx hs_cd)).continuous).continuousOn
    have hiyL := intOn_of_contOn_compact hΩ.2.2.1 ((hU.1.continuous.mul hw_ext_cd.continuous).mul (contDiff_dy (contDiff_dy hs_cd)).continuous).continuousOn
    have heq_x : ∫ z in Ω, dx (fun q => U q * w_ext q) z * dx s z =
        (∫ z in Ω, dx U z * w_ext z * dx s z) + ∫ z in Ω, U z * dx w_ext z * dx s z :=
      (setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by rw [EL.dx_mul hU.1 hw_ext_cd z]; ring).trans
        (integral_add hix1 hix2)
    have heq_y : ∫ z in Ω, dy (fun q => U q * w_ext q) z * dy s z =
        (∫ z in Ω, dy U z * w_ext z * dy s z) + ∫ z in Ω, U z * dy w_ext z * dy s z :=
      (setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by rw [EL.dy_mul hU.1 hw_ext_cd z]; ring).trans
        (integral_add hiy1 hiy2)
    have hL : ∫ z in Ω, w_ext z * (dx U z * dx s z + dy U z * dy s z) =
        (∫ z in Ω, dx U z * w_ext z * dx s z) + ∫ z in Ω, dy U z * w_ext z * dy s z :=
      (setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by ring).trans (integral_add hix1 hiy1)
    have hR : ∫ z in Ω, U z * (w_ext z * (dx (dx s) z + dy (dy s) z) + dx w_ext z * dx s z + dy w_ext z * dy s z) =
        (∫ z in Ω, U z * w_ext z * dx (dx s) z) + (∫ z in Ω, U z * w_ext z * dy (dy s) z) +
          (∫ z in Ω, U z * dx w_ext z * dx s z) + (∫ z in Ω, U z * dy w_ext z * dy s z) := by
      have ha1 : ∫ z in Ω, (U z * w_ext z * dx (dx s) z + U z * w_ext z * dy (dy s) z) =
          (∫ z in Ω, U z * w_ext z * dx (dx s) z) + ∫ z in Ω, U z * w_ext z * dy (dy s) z :=
        integral_add hixL hiyL
      have ha2 : ∫ z in Ω, ((U z * w_ext z * dx (dx s) z + U z * w_ext z * dy (dy s) z) + U z * dx w_ext z * dx s z) =
          (∫ z in Ω, (U z * w_ext z * dx (dx s) z + U z * w_ext z * dy (dy s) z)) + ∫ z in Ω, U z * dx w_ext z * dx s z :=
        integral_add (hixL.add hiyL) hix2
      have ha3 : ∫ z in Ω, (((U z * w_ext z * dx (dx s) z + U z * w_ext z * dy (dy s) z) + U z * dx w_ext z * dx s z) + U z * dy w_ext z * dy s z) =
          (∫ z in Ω, ((U z * w_ext z * dx (dx s) z + U z * w_ext z * dy (dy s) z) + U z * dx w_ext z * dx s z)) + ∫ z in Ω, U z * dy w_ext z * dy s z :=
        integral_add ((hixL.add hiyL).add hix2) hiy2
      exact (setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by ring).trans (ha3.trans (congrArg (· + _) (ha2.trans (congrArg (· + _) ha1))))
    rw [hL, hR]; linarith [hibp_x, hibp_y, heq_x, heq_y]
  rw [hgrad_ibp]
  let S_δ : Set ℂ := {z ∈ Ω | Metric.infDist z (frontier Ω) < δ₁ ∧ ρ z < δ}
  have hS_δ_meas : MeasurableSet S_δ :=
    hΩ.1.measurableSet.inter ((isOpen_lt (Metric.continuous_infDist_pt _) continuous_const).measurableSet.inter
      (isOpen_lt hρ_cd.continuous continuous_const).measurableSet)
  have hpt_bd : ∀ z ∈ Ω, -(C_w / δ) * S_δ.indicator (fun q => |U q|) z ≤
      -(U z * (w_ext z * (dx (dx s) z + dy (dy s) z) + dx w_ext z * dx s z + dy w_ext z * dy s z)) := by
    intro z hz
    by_cases hge : δ₁ / 2 ≤ Metric.infDist z (frontier Ω)
    · have hev : s =ᶠ[nhds z] fun _ => (1 : ℝ) := by
        rcases lt_or_eq_of_le hge with hgt | heq
        · exact Filter.eventually_of_mem ((hΩ.1.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt _))).mem_nhds ⟨hz, hgt⟩)
            fun q hq => hs_one_ge q hq.1 hq.2.le
        · have hρgt : δ < ρ z := by linarith [hδ_m₀, hm₀ z (subset_closure hz) heq.le (by linarith [heq, hδ₁])]
          exact Filter.eventually_of_mem ((hΩ.1.inter (isOpen_lt continuous_const hρ_cd.continuous)).mem_nhds ⟨hz, hρgt⟩) fun q hq => by
            by_cases hq1 : Metric.infDist q (frontier Ω) < δ₁
            · dsimp [s]; rw [concaveStep_one_of_ge ((one_le_div hδ).mpr hq.2.le)]; ring
            · dsimp [s]; rw [hα_zero q (le_of_not_gt hq1)]; ring
      obtain ⟨U0, hU0, hU0o, hzU0⟩ := mem_nhds_iff.mp hev
      have hdx_ev : dx s =ᶠ[nhds z] fun _ => (0 : ℝ) := Filter.eventually_of_mem (hU0o.mem_nhds hzU0) fun q hq => by
        have hqe : s =ᶠ[nhds q] fun _ => (1 : ℝ) := Filter.eventually_of_mem (hU0o.mem_nhds hq) fun r hr => hU0 hr
        rw [dx_eq_fderiv (hs_cd.differentiable smTop_ne_zero q), hqe.fderiv_eq.trans (fderiv_const_apply 1)]; simp
      have hdy_ev : dy s =ᶠ[nhds z] fun _ => (0 : ℝ) := Filter.eventually_of_mem (hU0o.mem_nhds hzU0) fun q hq => by
        have hqe : s =ᶠ[nhds q] fun _ => (1 : ℝ) := Filter.eventually_of_mem (hU0o.mem_nhds hq) fun r hr => hU0 hr
        rw [dy_eq_fderiv (hs_cd.differentiable smTop_ne_zero q), hqe.fderiv_eq.trans (fderiv_const_apply 1)]; simp
      have hdxx : dx (dx s) z = 0 := by rw [dx_eq_fderiv ((contDiff_dx hs_cd).differentiable smTop_ne_zero z), hdx_ev.fderiv_eq.trans (fderiv_const_apply 0)]; simp
      have hdyy : dy (dy s) z = 0 := by rw [dy_eq_fderiv ((contDiff_dy hs_cd).differentiable smTop_ne_zero z), hdy_ev.fderiv_eq.trans (fderiv_const_apply 0)]; simp
      rw [hdx_ev.self_of_nhds, hdy_ev.self_of_nhds, hdxx, hdyy]
      linarith [mul_nonneg (by positivity : 0 ≤ C_w / δ) (Set.indicator_nonneg (s := S_δ) (f := fun q => |U q|) (fun q _ => abs_nonneg (U q)) z)]
    · push Not at hge
      have hcs_d : ContDiff ℝ smTop (deriv concaveStep) :=
        (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (smTop + 1) concaveStep from concaveStep_contDiff)).2.2
      have hds_ev : ∀ q ∈ Ω, Metric.infDist q (frontier Ω) < δ₁ / 2 →
          dx s q = (deriv concaveStep (ρ q / δ) / δ) * dx ρ q ∧
          dy s q = (deriv concaveStep (ρ q / δ) / δ) * dy ρ q := fun q hq2 hq1 => by
        have hevq : s =ᶠ[nhds q] fun r => concaveStep (ρ r / δ) :=
          Filter.eventually_of_mem ((hΩ.1.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)).mem_nhds ⟨hq2, hq1⟩)
            fun r hr => by dsimp [s]; rw [hα_one r (subset_closure hr.1) hr.2.le]; ring
        have hc := ((concaveStep_hasDerivAt (ρ q / δ)).comp_hasFDerivAt q
          ((hρ_cd.differentiable smTop_ne_zero q).hasFDerivAt.mul_const δ⁻¹))
        rw [← concaveStep_deriv_eq] at hc
        have hfn : (fun r => concaveStep (ρ r / δ)) = concaveStep ∘ fun r => ρ r * δ⁻¹ := by
          ext r; change concaveStep (ρ r / δ) = concaveStep (ρ r * δ⁻¹); rw [div_eq_mul_inv]
        exact ⟨by rw [dx_eq_fderiv (hs_cd.differentiable smTop_ne_zero q), hevq.fderiv_eq, hfn, hc.fderiv,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
            ← dx_eq_fderiv (hρ_cd.differentiable smTop_ne_zero q)]; ring,
          by rw [dy_eq_fderiv (hs_cd.differentiable smTop_ne_zero q), hevq.fderiv_eq, hfn, hc.fderiv,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
            ← dy_eq_fderiv (hρ_cd.differentiable smTop_ne_zero q)]; ring⟩
      have hd_z := hds_ev z hz hge
      have hcd_f : ContDiff ℝ smTop (fun q => deriv concaveStep (ρ q / δ) / δ) :=
        (hcs_d.comp (hρ_cd.div_const δ)).div_const δ
      have hdx2 : dx (dx s) z = (deriv (deriv concaveStep) (ρ z / δ) / δ ^ 2) * dx ρ z ^ 2 +
          (deriv concaveStep (ρ z / δ) / δ) * dx (dx ρ) z := by
        have hevq : dx s =ᶠ[nhds z] fun q => (deriv concaveStep (ρ q / δ) / δ) * dx ρ q :=
          Filter.eventually_of_mem ((hΩ.1.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)).mem_nhds ⟨hz, hge⟩)
            fun q hq => (hds_ev q hq.1 hq.2).1
        rw [dx_eq_fderiv ((contDiff_dx hs_cd).differentiable smTop_ne_zero z), hevq.fderiv_eq,
          ← dx_eq_fderiv ((hcd_f.mul (contDiff_dx hρ_cd)).differentiable smTop_ne_zero z),
          EL.dx_mul hcd_f (contDiff_dx hρ_cd) z, dx_eq_fderiv (hcd_f.differentiable smTop_ne_zero z)]
        have hc := ((hcs_d.differentiable smTop_ne_zero (ρ z / δ)).hasDerivAt.comp_hasFDerivAt z
          ((hρ_cd.differentiable smTop_ne_zero z).hasFDerivAt.mul_const δ⁻¹)).mul_const δ⁻¹
        have hfn2 : (fun q => deriv concaveStep (ρ q / δ) / δ) = fun y => (deriv concaveStep ∘ fun y => ρ y * δ⁻¹) y * δ⁻¹ := by
          ext q; change deriv concaveStep (ρ q / δ) / δ = deriv concaveStep (ρ q * δ⁻¹) * δ⁻¹; simp only [div_eq_mul_inv]
        rw [hfn2, hc.fderiv, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, ← dx_eq_fderiv (hρ_cd.differentiable smTop_ne_zero z)]; ring
      have hdy2 : dy (dy s) z = (deriv (deriv concaveStep) (ρ z / δ) / δ ^ 2) * dy ρ z ^ 2 +
          (deriv concaveStep (ρ z / δ) / δ) * dy (dy ρ) z := by
        have hevq : dy s =ᶠ[nhds z] fun q => (deriv concaveStep (ρ q / δ) / δ) * dy ρ q :=
          Filter.eventually_of_mem ((hΩ.1.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)).mem_nhds ⟨hz, hge⟩)
            fun q hq => (hds_ev q hq.1 hq.2).2
        rw [dy_eq_fderiv ((contDiff_dy hs_cd).differentiable smTop_ne_zero z), hevq.fderiv_eq,
          ← dy_eq_fderiv ((hcd_f.mul (contDiff_dy hρ_cd)).differentiable smTop_ne_zero z),
          EL.dy_mul hcd_f (contDiff_dy hρ_cd) z, dy_eq_fderiv (hcd_f.differentiable smTop_ne_zero z)]
        have hc := ((hcs_d.differentiable smTop_ne_zero (ρ z / δ)).hasDerivAt.comp_hasFDerivAt z
          ((hρ_cd.differentiable smTop_ne_zero z).hasFDerivAt.mul_const δ⁻¹)).mul_const δ⁻¹
        have hfn2 : (fun q => deriv concaveStep (ρ q / δ) / δ) = fun y => (deriv concaveStep ∘ fun y => ρ y * δ⁻¹) y * δ⁻¹ := by
          ext q; change deriv concaveStep (ρ q / δ) / δ = deriv concaveStep (ρ q * δ⁻¹) * δ⁻¹; simp only [div_eq_mul_inv]
        rw [hfn2, hc.fderiv, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, ← dy_eq_fderiv (hρ_cd.differentiable smTop_ne_zero z)]; ring
      by_cases hρ_lt : ρ z < δ
      · rw [Set.indicator_of_mem (show z ∈ S_δ from ⟨hz, by linarith, hρ_lt⟩), abs_of_nonneg (hU_nn z), hd_z.1, hd_z.2, hdx2, hdy2]
        have hw_nn : 0 ≤ w_ext z := by
          dsimp [w_ext]; rw [hβ_one z (subset_closure hz) (by linarith), one_mul]
          unfold wFun; exact inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _))
        have hconc : U z * w_ext z * ((deriv (deriv concaveStep) (ρ z / δ) / δ ^ 2) * (dx ρ z ^ 2 + dy ρ z ^ 2)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hU_nn z) hw_nn)
            (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (concaveStep_deriv2_nonpos _) (sq_nonneg _)) (by positivity))
        have hrem : (deriv concaveStep (ρ z / δ) / δ) * (w_ext z * (dx (dx ρ) z + dy (dy ρ) z) +
            dx w_ext z * dx ρ z + dy w_ext z * dy ρ z) ≤ C_w / δ :=
          dirichlet_rem_bound (Cw := C_w) hδ (concaveStep_deriv_bounds _).1 (concaveStep_deriv_le_two _)
            (hMw0 z (subset_closure hz)) (hMw1 z (subset_closure hz))
            (hMρ1 z (subset_closure hz)) (hMρ2 z (subset_closure hz))
            (le_add_of_nonneg_right zero_le_one)
        linarith [mul_le_mul_of_nonneg_left hrem (hU_nn z)]
      · push Not at hρ_lt
        rw [Set.indicator_of_notMem (fun h : z ∈ S_δ => by linarith [h.2.2]), mul_zero, hd_z.1, hd_z.2, hdx2, hdy2]
        have h1 : deriv concaveStep (ρ z / δ) = 0 := concaveStep_deriv_zero_of_ge ((one_le_div hδ).mpr hρ_lt)
        have h2 : deriv (deriv concaveStep) (ρ z / δ) = 0 := by
          have hsub : Set.Ioi (1 : ℝ) ⊆ {t | deriv (deriv concaveStep) t = 0} := fun t ht => by
            have hev : deriv concaveStep =ᶠ[nhds t] fun _ => (0 : ℝ) :=
              Filter.eventually_of_mem (Ioi_mem_nhds (show 1 < t from ht)) fun r hr =>
                concaveStep_deriv_zero_of_ge (show 1 < r from hr).le
            exact hev.deriv_eq.trans (deriv_const t 0)
          have hcd2 : ContDiff ℝ smTop (deriv (deriv concaveStep)) :=
            (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (smTop + 1) (deriv concaveStep) from hcs_d)).2.2
          have hcl : (1 : ℝ) ≤ ρ z / δ := (one_le_div hδ).mpr hρ_lt
          have hmem_cl : ρ z / δ ∈ closure (Set.Ioi (1 : ℝ)) := by rw [closure_Ioi]; exact hcl
          exact closure_minimal hsub (isClosed_eq hcd2.continuous continuous_const) hmem_cl
        rw [h1, h2]; simp only [zero_div, zero_mul, add_zero, mul_zero, neg_zero, le_refl]
  have hRHS_cont : ContinuousOn (fun z => -(U z * (w_ext z * (dx (dx s) z + dy (dy s) z) + dx w_ext z * dx s z + dy w_ext z * dy s z))) (closure Ω) :=
    (hU.1.continuous.mul (((hw_ext_cd.continuous.mul
      ((contDiff_dx (contDiff_dx hs_cd)).continuous.add (contDiff_dy (contDiff_dy hs_cd)).continuous)).add
      ((contDiff_dx hw_ext_cd).continuous.mul (contDiff_dx hs_cd).continuous)).add
      ((contDiff_dy hw_ext_cd).continuous.mul (contDiff_dy hs_cd).continuous))).neg.continuousOn
  have hLHS_int : IntegrableOn (fun z => -(C_w / δ) * S_δ.indicator (fun q => |U q|) z) Ω :=
    ((intOn_of_contOn_compact hΩ.2.2.1 hU.1.continuous.abs.continuousOn).indicator hS_δ_meas).const_mul (-(C_w / δ))
  have hmono : ∫ z in Ω, -(C_w / δ) * S_δ.indicator (fun q => |U q|) z ≤
      ∫ z in Ω, -(U z * (w_ext z * (dx (dx s) z + dy (dy s) z) + dx w_ext z * dx s z + dy w_ext z * dy s z)) :=
    setIntegral_mono_on hLHS_int (intOn_of_contOn_compact hΩ.2.2.1 hRHS_cont) hΩ.1.measurableSet hpt_bd
  rw [integral_const_mul, setIntegral_indicator hS_δ_meas, Set.inter_eq_right.mpr (fun _ (hz : _ ∈ S_δ) => hz.1), integral_neg] at hmono
  have hfac_eq : (C_w / δ) * (C_strip * (δ * Real.sqrt δ) * ‖embedTest hΩ D U hU‖) =
      C_w * C_strip * Real.sqrt δ * ‖embedTest hΩ D U hU‖ := by have := hδ.ne'; field_simp
  have hle_neg : -(C_w * C_strip * Real.sqrt δ * ‖embedTest hΩ D U hU‖) ≤
      -∫ z in Ω, U z * (w_ext z * (dx (dx s) z + dy (dy s) z) + dx w_ext z * dx s z + dy w_ext z * dy s z) := by
    linarith [mul_le_mul_of_nonneg_left hstrip_U (by positivity : 0 ≤ C_w / δ)]
  have hmul_p := mul_le_mul_of_nonneg_left hle_neg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
  linarith [hmul_p]

/-! ### Main row-sum lower bound `∑ j, Lmat i j ≥ (2π)⁻¹ ∫_Ω χ V_i > 0` -/

lemma rowSum_Lmat_ge_integral {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (i : Fin D.N) :
    (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * comp0 (Vvec hΩ D i).1 z ≤ ∑ j : Fin D.N, Lmat hΩ D i j := by
  obtain ⟨ρ, δ₀, hδ₀, hρ_cd, hfr, hiff⟩ := exists_global_bdf hΩ
  obtain ⟨δ₁, δ_max, C_strip, hδ₁, hδ₁_δ₀, _, hδ_max, hC_strip, hdist_z, hstrip⟩ :=
    l1_strip_bound_global hΩ D hδ₀ hρ_cd hfr hiff
  let K_tr : Set ℂ := {z ∈ closure Ω | δ₁ / 2 ≤ Metric.infDist z (frontier Ω) ∧ Metric.infDist z (frontier Ω) ≤ δ₁}
  have hK_tr_cpct : IsCompact K_tr := hΩ.2.2.1.of_isClosed_subset
    (isClosed_closure.inter ((isClosed_le continuous_const (Metric.continuous_infDist_pt _)).inter
      (isClosed_le (Metric.continuous_infDist_pt _) continuous_const))) (fun _ hz => hz.1)
  have hfr_pos : ∀ z ∈ Ω, Metric.infDist z (frontier Ω) < δ₁ → 0 < ρ z := fun z hz hlt =>
    (hiff z (by linarith)).mp hz
  obtain ⟨m₀, hm₀_pos, hm₀⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ z ∈ K_tr, m₀ ≤ ρ z := by
    by_cases hne : K_tr.Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := hK_tr_cpct.exists_isMinOn hne hρ_cd.continuous.continuousOn
      have hnfr : z₀ ∉ frontier Ω := fun hfr => by
        have hle := hz₀.2.1; rw [Metric.infDist_zero_of_mem hfr] at hle; linarith
      have hzΩ : z₀ ∈ Ω := hΩ.1.interior_eq ▸ (closure_eq_interior_union_frontier (s := Ω) ▸ hz₀.1).resolve_right hnfr
      exact ⟨ρ z₀, (hiff z₀ (by linarith [hz₀.2.2])).mp hzΩ, fun z hz => hmin hz⟩
    · exact ⟨1, one_pos, fun z hz => False.elim (hne ⟨z, hz⟩)⟩
  let K_α : Set ℂ := {z ∈ closure Ω | Metric.infDist z (frontier Ω) ≤ δ₁ / 2}
  have hK_α_cpct : IsCompact K_α := hΩ.2.2.1.of_isClosed_subset
    (isClosed_closure.inter (isClosed_le (Metric.continuous_infDist_pt _) continuous_const)) (fun _ hz => hz.1)
  obtain ⟨α, hα_cd, hα_bd, hα_one, _, hα_out⟩ :=
    Mollify.exists_smooth_cutoff (U := {z : ℂ | Metric.infDist z (frontier Ω) < δ₁}) hK_α_cpct
      (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)
      (fun z hz => show Metric.infDist z (frontier Ω) < δ₁ by linarith [hz.2])
  have hα_zero : ∀ z, δ₁ ≤ Metric.infDist z (frontier Ω) → α z = 0 := fun z hz =>
    hα_out z (fun hlt => by linarith [show Metric.infDist z (frontier Ω) < δ₁ from hlt])
  let K_ext : Set ℂ := {z ∈ closure Ω | Metric.infDist z (frontier Ω) ≤ δ₁}
  have hK_ext_cpct : IsCompact K_ext := hΩ.2.2.1.of_isClosed_subset
    (isClosed_closure.inter (isClosed_le (Metric.continuous_infDist_pt _) continuous_const)) (fun _ hz => hz.1)
  obtain ⟨ε_w, hε_w_pos, hε_w⟩ : ∃ ε_w : ℝ, 0 < ε_w ∧ ∀ z ∈ K_ext, ε_w ≤ D.k z ∧ ε_w ≤ ‖D.P z‖ := by
    by_cases hne : K_ext.Nonempty
    · obtain ⟨z₁, hz₁, hm1⟩ := hK_ext_cpct.exists_isMinOn hne D.hk_cd.continuous.continuousOn
      obtain ⟨z₂, hz₂, hm2⟩ := hK_ext_cpct.exists_isMinOn hne D.hP_cd.continuous.norm.continuousOn
      have hP2 : 0 < ‖D.P z₂‖ := by
        by_cases hfar : ∀ j, D.r ≤ dist z₂ (D.zs j)
        · exact lt_of_lt_of_le D.hc_f_pos (D.hP_far z₂ hz₂.1 hfar)
        · push Not at hfar; obtain ⟨j, hj⟩ := hfar
          exact lt_of_lt_of_le (mul_pos D.hc_lo_pos (by rw [← dist_eq_norm]; linarith [hdist_z z₂ hz₂.2 j, D.hr_pos]))
            (D.hP_near j z₂ (Metric.mem_closedBall.mpr hj.le)).1
      exact ⟨min (D.k z₁) ‖D.P z₂‖, lt_min (D.hk_pos z₁ hz₁.1) hP2,
        fun z hz => ⟨(min_le_left _ _).trans (hm1 hz), (min_le_right _ _).trans (hm2 hz)⟩⟩
    · exact ⟨1, one_pos, fun z hz => False.elim (hne ⟨z, hz⟩)⟩
  obtain ⟨β, hβ_cd, _, hβ_one, _, hβ_out⟩ := Mollify.exists_smooth_cutoff
    (U := {z : ℂ | ε_w / 2 < D.k z ∧ ε_w / 2 < ‖D.P z‖}) hK_ext_cpct
    ((isOpen_lt continuous_const D.hk_cd.continuous).inter (isOpen_lt continuous_const D.hP_cd.continuous.norm))
    (fun z hz => ⟨by linarith [(hε_w z hz).1], by linarith [(hε_w z hz).2]⟩)
  let w_ext : ℂ → ℝ := fun z => β z * wFun D z
  have hw_ext_cd : ContDiff ℝ smTop w_ext := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : ε_w / 3 < D.k z ∧ ε_w / 3 < ‖D.P z‖
    · have hnorm2 : ContDiffAt ℝ smTop (fun q => ‖D.P q‖ ^ 2) z := by
        rw [show (fun q => ‖D.P q‖ ^ 2) = fun q => (D.P q).re ^ 2 + (D.P q).im ^ 2 by
          ext q; rw [Complex.sq_norm, Complex.normSq_apply]; ring]
        exact (((Complex.reCLM.contDiff.comp D.hP_cd).pow 2).add
          ((Complex.imCLM.contDiff.comp D.hP_cd).pow 2)).contDiffAt
      exact hβ_cd.contDiffAt.mul ((D.hk_cd.contDiffAt.mul hnorm2).inv
        (mul_ne_zero (by linarith : (0 : ℝ) < D.k z).ne' (pow_ne_zero 2 (by linarith : (0 : ℝ) < ‖D.P z‖).ne')))
    · have hmem : D.k z < ε_w / 2 ∨ ‖D.P z‖ < ε_w / 2 := by
        by_contra h; rw [not_or, not_lt, not_lt] at h; exact hz ⟨by linarith [h.1], by linarith [h.2]⟩
      refine contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem
        (((isOpen_lt D.hk_cd.continuous continuous_const).union (isOpen_lt D.hP_cd.continuous.norm continuous_const)).mem_nhds hmem)
        fun q hq => by
          dsimp [w_ext]
          rw [hβ_out q (fun h => hq.elim (fun h1 => by linarith [h.1, show D.k q < ε_w / 2 from h1])
            (fun h2 => by linarith [h.2, show ‖D.P q‖ < ε_w / 2 from h2])), zero_mul])
  obtain ⟨Mρ1, hMρ1⟩ := hΩ.2.2.1.exists_bound_of_continuousOn
    ((contDiff_dx hρ_cd).continuous.abs.add (contDiff_dy hρ_cd).continuous.abs).continuousOn
  obtain ⟨Mρ2, hMρ2⟩ := hΩ.2.2.1.exists_bound_of_continuousOn
    ((contDiff_dx (contDiff_dx hρ_cd)).continuous.add (contDiff_dy (contDiff_dy hρ_cd)).continuous).abs.continuousOn
  obtain ⟨Mw0, hMw0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hw_ext_cd.continuous.abs.continuousOn
  obtain ⟨Mw1, hMw1⟩ := hΩ.2.2.1.exists_bound_of_continuousOn
    ((contDiff_dx hw_ext_cd).continuous.abs.add (contDiff_dy hw_ext_cd).continuous.abs).continuousOn
  let C_w : ℝ := 2 * (max Mw0 0 * max Mρ2 0 + max Mw1 0 * max Mρ1 0) + 1
  obtain ⟨xseq, hx_mem, hx_tend⟩ := mem_closure_iff_seq_limit.mp (Vvec hΩ D i).2
  choose Vseq hVseq_test hVseq_eq using hx_mem
  have hVseq_tend : Tendsto (fun k => embedTest hΩ D (Vseq k) (hVseq_test k)) atTop (𝓝 (Vvec hΩ D i).1) :=
    hx_tend.congr fun k => hVseq_eq k
  choose Pseq U_seq hU_seq hU_nn hP_norm hP_ev hP_tend using fun k => exists_pos_test_approx hΩ D (hVseq_test k)
  let c : ℕ → Fin D.N → ℝ := fun k j => evalCLM hΩ D j (Pseq k) - if i = j then 1 else 0
  let Wseq : ℕ → XSub hΩ D := fun k => Pseq k - ∑ j : Fin D.N, c k j • Vvec hΩ D j
  have hW_ev : ∀ k m, evalCLM hΩ D m (Wseq k) = if i = m then 1 else 0 := fun k m => by
    dsimp [Wseq, c]; simp [map_sub, map_sum, map_smul, evalCLM_Vvec]
  have hV_sub : Tendsto (fun k => (⟨embedTest hΩ D (Vseq k) (hVseq_test k), subset_closure ⟨Vseq k, hVseq_test k, rfl⟩⟩ : XSub hΩ D))
      atTop (𝓝 (Vvec hΩ D i)) := tendsto_subtype_rng.mpr hVseq_tend
  have hc_tend : ∀ j : Fin D.N, Tendsto (fun k => c k j) atTop (𝓝 0) := fun j => by
    have hev := (((evalCLM hΩ D j).continuous.tendsto (Vvec hΩ D i)).comp hV_sub).congr fun k => evalCLM_embedTest hΩ D j (hVseq_test k)
    rw [evalCLM_Vvec] at hev
    have hmax := (((continuous_id : Continuous (id : ℝ → ℝ)).max (continuous_const (y := (0 : ℝ)))).tendsto _).comp hev
    dsimp only [Function.comp_apply, id_eq] at hmax
    rw [show max (if i = j then (1 : ℝ) else 0) 0 = if i = j then 1 else 0 by split_ifs <;> norm_num] at hmax
    have := hmax.sub_const (if i = j then (1 : ℝ) else 0); rw [sub_self] at this
    exact this.congr fun k => by dsimp [c]; rw [hP_ev k j]
  have hcorr_tend : Tendsto (fun k => ∑ j : Fin D.N, c k j • Vvec hΩ D j) atTop (𝓝 0) := by
    have hgen : ∀ S : Finset (Fin D.N), Tendsto (fun k => ∑ j ∈ S, c k j • Vvec hΩ D j) atTop (𝓝 0) := fun S =>
      Finset.induction_on S (by simpa using tendsto_const_nhds) fun a S ha ih => by
        have hadd := ((hc_tend a).smul_const (Vvec hΩ D a)).add ih
        rw [zero_smul, zero_add] at hadd
        exact hadd.congr fun k => (Finset.sum_insert ha).symm
    exact hgen Finset.univ
  have hW_tend : Tendsto Wseq atTop (𝓝 (Vvec hΩ D i)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _)
      (fun k => by
      have := (Vvec_norm_le hΩ D i (hW_ev k)).2
      rw [← Real.sqrt_sq (norm_nonneg (Wseq k - Vvec hΩ D i)), this]) ?_
    rw [Metric.tendsto_atTop]; intro e he
    let δ' := min 1 (e ^ 2 / (2 * ‖Vvec hΩ D i‖ + 2))
    have hδ'_pos : 0 < δ' := lt_min one_pos (by positivity)
    have h1 := hVseq_tend.norm.eventually (gt_mem_nhds (by linarith : ‖Vvec hΩ D i‖ < ‖Vvec hΩ D i‖ + δ' / 2))
    have h2 := hcorr_tend.norm.eventually (gt_mem_nhds (by rw [norm_zero]; linarith : ‖(0 : XSub hΩ D)‖ < δ' / 2))
    obtain ⟨M, hM⟩ := eventually_atTop.mp (h1.and h2)
    refine ⟨M, fun k hk => ?_⟩
    have hWk : ‖Wseq k‖ ≤ ‖Vvec hΩ D i‖ + δ' := by
      linarith [norm_sub_le (Pseq k) (∑ j : Fin D.N, c k j • Vvec hΩ D j), hP_norm k, (hM k hk).1, (hM k hk).2]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (Real.sqrt_lt' he).mpr ?_
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hWk 2
    have hsq2 : δ' ^ 2 ≤ δ' := by nlinarith [min_le_left 1 (e ^ 2 / (2 * ‖Vvec hΩ D i‖ + 2))]
    have hlin : (2 * ‖Vvec hΩ D i‖ + 1) * δ' < e ^ 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_lt
        ((mul_lt_mul_of_pos_right (by linarith) (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity)))
    nlinarith [hsq1, hsq2, hlin, norm_nonneg (Vvec hΩ D i), hδ'_pos.le, (Vvec_norm_le hΩ D i (hW_ev k)).2]
  have hP_tend_V : Tendsto Pseq atTop (𝓝 (Vvec hΩ D i)) := by
    have := hW_tend.add hcorr_tend; rw [add_zero] at this; exact this.congr fun k => by dsimp [Wseq]; abel
  have hstep_δ : ∀ δ : ℝ, 0 < δ → δ < min (m₀ / 2) (min (δ₁ / 2) δ_max) →
      let s : ℂ → ℝ := fun z => 1 - α z * (1 - concaveStep (ρ z / δ))
      (2 * Real.pi)⁻¹ * (∫ z in Ω, D.χ z * comp0 (Vvec hΩ D i).1 z * s z) -
        (2 * Real.pi)⁻¹ * (C_w * C_strip * Real.sqrt δ) * ‖Vvec hΩ D i‖ ≤
      ∑ j : Fin D.N, Lmat hΩ D i j := by
    intro δ hδ hδ_lt s
    have hδ_m₀ : δ < m₀ / 2 := hδ_lt.trans_le (min_le_left _ _)
    have hδ_max_le : δ ≤ δ_max := (hδ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    obtain ⟨η, hs_cd, hs_bd, hs_one_ge, hη_ev, hae0, hae1, hae2⟩ :=
      exists_smooth_dirichlet_approx hΩ D hρ_cd (fun z hz => (hfr z hz).1) hα_cd hα_bd
        (fun z hz hle => hα_one z ⟨hz, hle⟩) hα_zero hδ₁ hfr_pos hm₀_pos (fun z hz h1 h2 => hm₀ z ⟨hz, h1, h2⟩) hδ hδ_m₀ hdist_z
    have hchi_tend : ∀ {fseq : ℕ → HSpace D} {flim : HSpace D}, Tendsto fseq atTop (𝓝 flim) →
        Tendsto (fun n => ∫ z in Ω, D.χ z * comp0 (fseq n) z * s z) atTop (𝓝 (∫ z in Ω, D.χ z * comp0 flim z * s z)) := by
      intro fseq flim hft; rw [Metric.tendsto_atTop]; intro e he
      let K := Real.sqrt (2 * Real.pi * ∫ z in Ω, D.χ z) + 1
      have hK : 0 < K := by dsimp [K]; positivity
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hft (e / K) (by positivity)
      refine ⟨M, fun n hn => ?_⟩; rw [Real.dist_eq]
      calc |(∫ z in Ω, D.χ z * comp0 (fseq n) z * s z) - ∫ z in Ω, D.χ z * comp0 flim z * s z|
          ≤ Real.sqrt (2 * Real.pi * ∫ z in Ω, D.χ z) * ‖fseq n - flim‖ :=
            chi_weighted_diff_le hΩ D hs_cd.continuous.aestronglyMeasurable hs_bd (fseq n) flim
        _ ≤ K * ‖fseq n - flim‖ := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)
        _ < K * (e / K) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hM n hn) hK
        _ = e := mul_div_cancel₀ e hK.ne'
    have hP_ineq : ∀ k, (2 * Real.pi)⁻¹ * (∫ z in Ω, D.χ z * comp0 (Pseq k).1 z * s z) -
          (2 * Real.pi)⁻¹ * (C_w * C_strip * Real.sqrt δ) * ‖Pseq k‖ ≤ @inner ℝ (XSub hΩ D) _ (Pseq k) η := fun k => by
      have hl_c : Tendsto (fun n => ∫ z in Ω, D.χ z * U_seq k n z * s z) atTop
          (𝓝 (∫ z in Ω, D.χ z * comp0 (Pseq k).1 z * s z)) :=
        (hchi_tend (hP_tend k)).congr fun n => by
          refine integral_congr_ae ?_
          filter_upwards [vol_ac_much hΩ D (ae_of_ae_map measurable_prodMk_left.aemeasurable
            (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) (memLp_packGrad hΩ D (hU_seq k n)).coeFn_toLp))] with z hz
          have hcomp : comp0 (embedTest hΩ D (U_seq k n) (hU_seq k n)) z = U_seq k n z := hz
          rw [hcomp]
      have hnorm_t : Tendsto (fun n => ‖embedTest hΩ D (U_seq k n) (hU_seq k n)‖) atTop (𝓝 ‖Pseq k‖) :=
        (hP_tend k).norm
      have hsub_inn : Tendsto (fun n => @inner ℝ (HSpace D) _ (embedTest hΩ D (U_seq k n) (hU_seq k n)) η.1) atTop
          (𝓝 (@inner ℝ (HSpace D) _ (Pseq k).1 η.1)) :=
        ((continuous_id.inner continuous_const).tendsto (Pseq k).1).comp (hP_tend k)
      have hl_sub : Tendsto (fun n =>
            (2 * Real.pi)⁻¹ * (∫ z in Ω, D.χ z * U_seq k n z * s z) -
              (2 * Real.pi)⁻¹ * (C_w * C_strip * Real.sqrt δ) * ‖embedTest hΩ D (U_seq k n) (hU_seq k n)‖) atTop
          (𝓝 ((2 * Real.pi)⁻¹ * (∫ z in Ω, D.χ z * comp0 (Pseq k).1 z * s z) -
              (2 * Real.pi)⁻¹ * (C_w * C_strip * Real.sqrt δ) * ‖Pseq k‖)) :=
        (hl_c.const_mul (2 * Real.pi)⁻¹).sub (hnorm_t.const_mul ((2 * Real.pi)⁻¹ * (C_w * C_strip * Real.sqrt δ)))
      exact le_of_tendsto_of_tendsto hl_sub hsub_inn
        (Filter.Eventually.of_forall fun n => dirichlet_ibp_test hΩ D (Mw0 := Mw0) (Mw1 := Mw1) (Mρ1 := Mρ1) (Mρ2 := Mρ2)
          hρ_cd hα_cd hβ_cd hδ₁ hδ hC_strip
          (fun z hz hle => hα_one z ⟨hz, hle⟩) hα_zero (fun z hz hle => hβ_one z ⟨hz, hle⟩) (fun z hz h1 h2 => hm₀ z ⟨hz, h1, h2⟩) hδ_m₀ hw_ext_cd
          (fun z hz => by simpa only [Real.norm_eq_abs, abs_abs] using (hMw0 z hz).trans (le_max_left Mw0 0))
          (fun z hz => by
            have h := (hMw1 z hz).trans (le_max_left Mw1 0)
            dsimp only [Pi.add_apply] at h
            rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg (dx w_ext z)) (abs_nonneg (dy w_ext z)))] at h
            exact h)
          (fun z hz => by
            have h := (hMρ1 z hz).trans (le_max_left Mρ1 0)
            dsimp only [Pi.add_apply] at h
            rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg (dx ρ z)) (abs_nonneg (dy ρ z)))] at h
            exact h)
          (fun z hz => by simpa only [Pi.add_apply, Real.norm_eq_abs, abs_abs] using (hMρ2 z hz).trans (le_max_left Mρ2 0))
          hs_cd hs_one_ge hae0 hae1 hae2 (hU_seq k n) (hU_nn k n) (hstrip δ hδ hδ_max_le _ _))
    rw [show ∑ j : Fin D.N, Lmat hΩ D i j = @inner ℝ (XSub hΩ D) _ (Vvec hΩ D i) η by rw [inner_Vvec]; simp [hη_ev]]
    have hP_val_tend : Tendsto (fun k => (Pseq k).1) atTop (𝓝 (Vvec hΩ D i).1) :=
      (continuous_subtype_val.tendsto (Vvec hΩ D i)).comp hP_tend_V
    have hP_inn_tend : Tendsto (fun k => @inner ℝ (XSub hΩ D) _ (Pseq k) η) atTop
        (𝓝 (@inner ℝ (XSub hΩ D) _ (Vvec hΩ D i) η)) :=
      ((continuous_id.inner continuous_const).tendsto (Vvec hΩ D i)).comp hP_tend_V
    exact le_of_tendsto_of_tendsto
      (((hchi_tend hP_val_tend).const_mul (2 * Real.pi)⁻¹).sub (hP_tend_V.norm.const_mul _))
      hP_inn_tend
      (Filter.Eventually.of_forall hP_ineq)
  let δ_min := min (m₀ / 2) (min (δ₁ / 2) δ_max)
  have hδ_min_pos : 0 < δ_min := lt_min (by positivity) (lt_min (by positivity) hδ_max)
  let δseq : ℕ → ℝ := fun n => δ_min / ((n : ℝ) + 2)
  have hδseq_pos : ∀ n, 0 < δseq n := fun n => by dsimp [δseq]; positivity
  have hδseq_lt : ∀ n, δseq n < δ_min := fun n => div_lt_self hδ_min_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδseq_tend : Tendsto δseq atTop (𝓝 0) := by
    have ht := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul δ_min
    rw [mul_zero] at ht
    exact ht.congr fun n => by dsimp [δseq, Function.comp_def]; push_cast; field_simp; ring
  let s_seq : ℕ → ℂ → ℝ := fun n z => 1 - α z * (1 - concaveStep (ρ z / δseq n))
  have hs_tend : Tendsto (fun n => ∫ z in Ω, D.χ z * comp0 (Vvec hΩ D i).1 z * s_seq n z) atTop
      (𝓝 (∫ z in Ω, D.χ z * comp0 (Vvec hΩ D i).1 z)) :=
    tendsto_integral_of_dominated_convergence (fun z => |D.χ z * comp0 (Vvec hΩ D i).1 z|)
      (fun n => (chi_mul_comp0_int hΩ D (Vvec hΩ D i).1).aestronglyMeasurable.mul
        (contDiff_const.sub (hα_cd.mul (contDiff_const.sub (concaveStep_contDiff.comp (hρ_cd.div_const (δseq n)))))).continuous.aestronglyMeasurable)
      (chi_mul_comp0_int hΩ D (Vvec hΩ D i).1).abs
      (fun n => by
        filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with z hz
        have hsb : 0 ≤ s_seq n z ∧ s_seq n z ≤ 1 := by
          by_cases hge : δ₁ / 2 ≤ Metric.infDist z (frontier Ω)
          · by_cases hlt : Metric.infDist z (frontier Ω) < δ₁
            · dsimp [s_seq]; rw [concaveStep_one_of_ge ((one_le_div (hδseq_pos n)).mpr (by linarith [hm₀ z ⟨subset_closure hz, hge, hlt.le⟩, (hδseq_lt n).trans_le (min_le_left _ _)]))]; norm_num
            · dsimp [s_seq]; rw [hα_zero z (le_of_not_gt hlt)]; norm_num
          · dsimp [s_seq]; rw [hα_one z ⟨subset_closure hz, le_of_not_ge hge⟩]
            simpa using concaveStep_bounds_nonneg (div_nonneg (hfr_pos z hz (by linarith)).le (hδseq_pos n).le)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsb.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hsb.2)
      (by
        filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with z hz
        have hev : ∀ᶠ n in atTop, s_seq n z = 1 := by
          by_cases hlt : Metric.infDist z (frontier Ω) < δ₁
          · filter_upwards [hδseq_tend.eventually (ge_mem_nhds (hfr_pos z hz hlt))] with n hn
            dsimp [s_seq]; rw [concaveStep_one_of_ge ((one_le_div (hδseq_pos n)).mpr hn)]; ring
          · exact Filter.Eventually.of_forall fun n => by dsimp [s_seq]; rw [hα_zero z (le_of_not_gt hlt)]; ring
        obtain ⟨N, hN⟩ := eventually_atTop.mp hev
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => by rw [hN n hn, mul_one])
  have hsqrt_tend : Tendsto (fun n => (2 * Real.pi)⁻¹ * (C_w * C_strip * Real.sqrt (δseq n)) * ‖Vvec hΩ D i‖) atTop (𝓝 0) := by
    have := (((Real.continuous_sqrt.tendsto 0).comp hδseq_tend).const_mul (C_w * C_strip)).const_mul (2 * Real.pi)⁻¹ |>.mul_const ‖Vvec hΩ D i‖
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero, zero_mul] using this
  have hlim_l := (hs_tend.const_mul (2 * Real.pi)⁻¹).sub hsqrt_tend; rw [sub_zero] at hlim_l
  exact le_of_tendsto hlim_l (Filter.Eventually.of_forall fun n => by
    simpa only [s_seq] using hstep_δ (δseq n) (hδseq_pos n) (hδseq_lt n))

lemma rowSum_Lmat_pos {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (i : Fin D.N) :
    0 < ∑ j : Fin D.N, Lmat hΩ D i j :=
  lt_of_lt_of_le (mul_pos (by positivity) (integral_chi_Vvec_pos hΩ D i)) (rowSum_Lmat_ge_integral hΩ D i)

end GeoFreeBdy.WeightedX
