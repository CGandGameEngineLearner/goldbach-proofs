import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedX
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXBasis
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.BlockElim

open MeasureTheory Filter Topology

namespace GeoFreeBdy.WeightedX

/-! ### Smooth 1D truncations `smoothPos`, `smoothMinOne` -/

noncomputable def smoothPos (δ t : ℝ) : ℝ :=
  (t + Real.sqrt (t ^ 2 + δ ^ 2) - δ) / 2

noncomputable def posInd (t : ℝ) : ℝ :=
  if 0 < t then 1 else if t = 0 then 1 / 2 else 0

lemma smoothPos_contDiff {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ smTop (smoothPos δ) := by
  unfold smoothPos
  have hpos : ∀ t : ℝ, t ^ 2 + δ ^ 2 ≠ 0 := fun t => by positivity
  have hsqrt : ContDiff ℝ smTop (fun t : ℝ => Real.sqrt (t ^ 2 + δ ^ 2)) :=
    (contDiff_id.pow 2 |>.add contDiff_const).sqrt hpos
  exact ((contDiff_id.add hsqrt).sub contDiff_const).div_const 2

lemma smoothPos_zero {δ : ℝ} (hδ : 0 < δ) : smoothPos δ 0 = 0 := by
  unfold smoothPos; simp [Real.sqrt_sq hδ.le]

lemma smoothPos_hasDerivAt {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (smoothPos δ) ((1 + t / Real.sqrt (t ^ 2 + δ ^ 2)) / 2) t := by
  have hpos : 0 < t ^ 2 + δ ^ 2 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + δ ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).add_const (δ ^ 2))
  have h2 : HasDerivAt (fun s : ℝ => Real.sqrt (s ^ 2 + δ ^ 2))
      (2 * t / (2 * Real.sqrt (t ^ 2 + δ ^ 2))) t :=
    h1.sqrt hpos.ne'
  have h3 := (((hasDerivAt_id t).add h2).sub_const δ).div_const 2
  refine h3.congr_deriv ?_
  have hs : Real.sqrt (t ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp

lemma smoothPos_deriv {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    deriv (smoothPos δ) t = (1 + t / Real.sqrt (t ^ 2 + δ ^ 2)) / 2 :=
  (smoothPos_hasDerivAt hδ t).deriv

lemma smoothPos_deriv_mem {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    0 ≤ deriv (smoothPos δ) t ∧ deriv (smoothPos δ) t ≤ 1 := by
  rw [smoothPos_deriv hδ t]
  have hs : 0 < Real.sqrt (t ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have habs : |t| ≤ Real.sqrt (t ^ 2 + δ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  have hdiv := abs_le.mp (show |t / Real.sqrt (t ^ 2 + δ ^ 2)| ≤ 1 by
    rw [abs_div, abs_of_pos hs]; exact (div_le_one hs).mpr habs)
  constructor <;> linarith

lemma smoothPos_abs_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : |smoothPos δ t| ≤ |t| := by
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := smoothPos δ) (s := Set.univ) (C := 1)
    (fun x _ => (smoothPos_hasDerivAt hδ x).differentiableAt)
    (fun x _ => by
      rw [Real.norm_eq_abs]
      have hd := smoothPos_deriv_mem hδ x
      rw [abs_of_nonneg hd.1]; exact hd.2)
    convex_univ (Set.mem_univ 0) (Set.mem_univ t)
  simpa [smoothPos_zero hδ, Real.norm_eq_abs] using hlip

lemma smoothPos_tendsto (t : ℝ) :
    Tendsto (fun m : ℕ => smoothPos (1 / ((m : ℝ) + 1)) t) atTop (𝓝 (max t 0)) := by
  have hδ0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsq : Tendsto (fun m : ℕ => Real.sqrt (t ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2)) atTop (𝓝 |t|) := by
    have h1 : Tendsto (fun m : ℕ => t ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2) atTop (𝓝 (t ^ 2 + 0 ^ 2)) :=
      (tendsto_const_nhds (x := t ^ 2)).add (hδ0.pow 2)
    have h2 : Tendsto (fun m : ℕ => Real.sqrt (t ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2)) atTop
        (𝓝 (Real.sqrt (t ^ 2 + 0 ^ 2))) := (Real.continuous_sqrt.tendsto _).comp h1
    simpa [Real.sqrt_sq_eq_abs] using h2
  have h2 : Tendsto (fun m : ℕ => (t + Real.sqrt (t ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2) - 1 / ((m : ℝ) + 1)) / 2)
      atTop (𝓝 ((t + |t| - 0) / 2)) :=
    (((tendsto_const_nhds (x := t)).add hsq).sub hδ0).div_const 2
  have heq : (t + |t| - 0) / 2 = max t 0 := by
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht, max_eq_left ht]; ring
    · rw [abs_of_neg (lt_of_not_ge ht), max_eq_right (le_of_not_ge ht)]; ring
  rw [heq] at h2
  exact h2

lemma smoothPos_deriv_tendsto (t : ℝ) :
    Tendsto (fun m : ℕ => deriv (smoothPos (1 / ((m : ℝ) + 1))) t) atTop (𝓝 (posInd t)) := by
  have hδ0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have heq : ∀ m : ℕ, deriv (smoothPos (1 / ((m : ℝ) + 1))) t =
      (1 + t / Real.sqrt (t ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2)) / 2 :=
    fun m => smoothPos_deriv (by positivity) t
  simp_rw [heq]
  by_cases hgt : 0 < t
  · have hsq : Tendsto (fun m : ℕ => Real.sqrt (t ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2)) atTop (𝓝 t) := by
      have h1 : Tendsto (fun m : ℕ => t ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2) atTop (𝓝 (t ^ 2 + 0 ^ 2)) :=
        (tendsto_const_nhds (x := t ^ 2)).add (hδ0.pow 2)
      have h2 := (Real.continuous_sqrt.tendsto _).comp h1
      change Tendsto (fun m : ℕ => Real.sqrt (t ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2)) atTop
        (𝓝 (Real.sqrt (t ^ 2 + 0 ^ 2))) at h2
      simpa [Real.sqrt_sq hgt.le] using h2
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := t)).div hsq hgt.ne')).div_const 2
    have hv : (1 + t / t) / 2 = posInd t := by simp [posInd, hgt, div_self hgt.ne']
    rwa [hv] at hlim
  · by_cases hzero : t = 0
    · subst hzero; simp [posInd]
    · have hlt : t < 0 := lt_of_le_of_ne (le_of_not_gt hgt) hzero
      have hsq : Tendsto (fun m : ℕ => Real.sqrt (t ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2)) atTop (𝓝 (-t)) := by
        have h1 : Tendsto (fun m : ℕ => t ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2) atTop (𝓝 (t ^ 2 + 0 ^ 2)) :=
          (tendsto_const_nhds (x := t ^ 2)).add (hδ0.pow 2)
        have h2 := (Real.continuous_sqrt.tendsto _).comp h1
        change Tendsto (fun m : ℕ => Real.sqrt (t ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2)) atTop
          (𝓝 (Real.sqrt (t ^ 2 + 0 ^ 2))) at h2
        simpa [Real.sqrt_sq_eq_abs, abs_of_neg hlt] using h2
      have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := t)).div hsq (by linarith))).div_const 2
      have hv : (1 + t / (-t)) / 2 = posInd t := by
        have hne : t ≠ 0 := hzero
        simp only [posInd, hgt, hzero, ↓reduceIte]; field_simp; ring
      rwa [hv] at hlim

noncomputable def smoothMinOne (δ t : ℝ) : ℝ :=
  t - smoothPos δ (t - 1) + smoothPos δ (-1)

lemma smoothMinOne_contDiff {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ smTop (smoothMinOne δ) :=
  (contDiff_id.sub ((smoothPos_contDiff hδ).comp (contDiff_id.sub contDiff_const))).add contDiff_const

lemma smoothMinOne_zero (δ : ℝ) : smoothMinOne δ 0 = 0 := by
  unfold smoothMinOne; ring

lemma smoothMinOne_hasDerivAt {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (smoothMinOne δ) (1 - deriv (smoothPos δ) (t - 1)) t := by
  have h1 := smoothPos_hasDerivAt hδ (t - 1)
  have h2 := h1.comp t ((hasDerivAt_id t).sub_const 1)
  have h3 := ((hasDerivAt_id t).sub h2).add_const (smoothPos δ (-1))
  refine h3.congr_deriv ?_
  rw [smoothPos_deriv hδ (t - 1)]; ring

lemma smoothMinOne_deriv_mem {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    0 ≤ deriv (smoothMinOne δ) t ∧ deriv (smoothMinOne δ) t ≤ 1 := by
  rw [(smoothMinOne_hasDerivAt hδ t).deriv]
  have hd := smoothPos_deriv_mem hδ (t - 1)
  constructor <;> linarith

lemma smoothMinOne_tendsto (t : ℝ) :
    Tendsto (fun m : ℕ => smoothMinOne (1 / ((m : ℝ) + 1)) t) atTop (𝓝 (min t 1)) := by
  have h1 := smoothPos_tendsto (t - 1)
  have h2 := smoothPos_tendsto (-1)
  have h3 : Tendsto (fun m : ℕ => smoothMinOne (1 / ((m : ℝ) + 1)) t) atTop
      (𝓝 (t - max (t - 1) 0 + max (-1 : ℝ) 0)) :=
    ((tendsto_const_nhds (x := t)).sub h1).add h2
  have heq : t - max (t - 1) 0 + max (-1 : ℝ) 0 = min t 1 := by
    by_cases ht : t ≤ 1
    · rw [max_eq_right (by linarith), max_eq_right (by norm_num), min_eq_left ht]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by norm_num), min_eq_right (le_of_not_ge ht)]; ring
  rwa [heq] at h3

lemma smoothMinOne_deriv_tendsto (t : ℝ) :
    Tendsto (fun m : ℕ => deriv (smoothMinOne (1 / ((m : ℝ) + 1))) t) atTop (𝓝 (1 - posInd (t - 1))) := by
  have heq : ∀ m : ℕ, deriv (smoothMinOne (1 / ((m : ℝ) + 1))) t =
      1 - deriv (smoothPos (1 / ((m : ℝ) + 1))) (t - 1) :=
    fun m => (smoothMinOne_hasDerivAt (by positivity) t).deriv
  simp_rw [heq]
  exact (tendsto_const_nhds (x := (1 : ℝ))).sub (smoothPos_deriv_tendsto (t - 1))

/-! ### Measure comparability and basic helpers -/

lemma muw_ac_much {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) : μw D ≪ μχ D := by
  obtain ⟨χ_lo, hχ_lo, hχ_bd⟩ := exists_chi_min hΩ D
  refine Measure.AbsolutelyContinuous.mk fun A hAm hA0 => ?_
  unfold μχ at hA0
  rw [withDensity_apply _ hAm, Measure.restrict_restrict hAm] at hA0
  have hle : ENNReal.ofReal ((2 * Real.pi)⁻¹ * χ_lo) * volume (A ∩ Ω) ≤
      ∫⁻ z in A ∩ Ω, ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' (hAm.inter hΩ.1.measurableSet) fun z hz =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hχ_bd z (subset_closure hz.2)) (by positivity))
  have hvol0 : volume (A ∩ Ω) = 0 :=
    (mul_eq_zero.mp (le_antisymm (hle.trans_eq hA0) bot_le)).resolve_left
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  unfold μw
  rw [withDensity_apply _ hAm, Measure.restrict_restrict hAm, Measure.restrict_eq_zero.mpr hvol0,
    lintegral_zero_measure]

private lemma isTestFun_comp {Ω : Set ℂ} {D : WeightData Ω} {τ : ℝ → ℝ}
    (hτ_cd : ContDiff ℝ smTop τ) (hτ_0 : τ 0 = 0) {V : ℂ → ℝ} (hV : IsTestFun D V) :
    IsTestFun D (fun z => τ (V z)) :=
  ⟨hτ_cd.comp hV.1, hV.2.1.comp_left hτ_0,
    (closure_mono (s := Function.support (fun z => τ (V z))) (t := Function.support V)
      fun z hz h0 => hz (by simp [h0, hτ_0])).trans hV.2.2.1,
    fun j => by
      obtain ⟨ρ, hρ, hconst⟩ := hV.2.2.2 j
      exact ⟨ρ, hρ, fun z hz => by dsimp only; rw [hconst z hz]⟩⟩

private lemma dx_comp_real {τ : ℝ → ℝ} {V : ℂ → ℝ} (hτ : Differentiable ℝ τ)
    (hV : Differentiable ℝ V) (z : ℂ) :
    dx (fun w => τ (V w)) z = deriv τ (V z) * dx V z := by
  have hd2 : HasDerivAt (fun t : ℝ => V (z + (t : ℂ))) (dx V z) 0 := by
    have hg : HasDerivAt (fun t : ℝ => z + (t : ℂ)) (1 : ℂ) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
    have hf : HasFDerivAt V (fderiv ℝ V z) (z + ((0 : ℝ) : ℂ)) := by simpa using (hV z).hasFDerivAt
    have h1 := hf.comp_hasDerivAt (0 : ℝ) hg
    rw [dx_eq_fderiv (hV z)]; exact h1
  have hd1 : HasDerivAt τ (deriv τ (V z)) (V (z + ((0 : ℝ) : ℂ))) := by
    simpa using (hτ (V z)).hasDerivAt
  exact (hd1.comp (0 : ℝ) hd2).deriv

private lemma dy_comp_real {τ : ℝ → ℝ} {V : ℂ → ℝ} (hτ : Differentiable ℝ τ)
    (hV : Differentiable ℝ V) (z : ℂ) :
    dy (fun w => τ (V w)) z = deriv τ (V z) * dy V z := by
  have hd2 : HasDerivAt (fun t : ℝ => V (z + Complex.I * (t : ℂ))) (dy V z) 0 := by
    have hg : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z
    have hf : HasFDerivAt V (fderiv ℝ V z) (z + Complex.I * ((0 : ℝ) : ℂ)) := by simpa using (hV z).hasFDerivAt
    have h1 := hf.comp_hasDerivAt (0 : ℝ) hg
    rw [dy_eq_fderiv (hV z)]; exact h1
  have hd1 : HasDerivAt τ (deriv τ (V z)) (V (z + Complex.I * ((0 : ℝ) : ℂ))) := by
    simpa using (hτ (V z)).hasDerivAt
  exact (hd1.comp (0 : ℝ) hd2).deriv

private lemma integral_map_prodMk (k : Fin 3) (μ : Measure ℂ) (f : Fin 3 × ℂ → ℝ)
    (hf : AEStronglyMeasurable f (μ.map (Prod.mk k))) :
    ∫ p, f p ∂μ.map (Prod.mk k) = ∫ z, f (k, z) ∂μ :=
  integral_map measurable_prodMk_left.aemeasurable hf

private lemma ae_of_ae_map_prodMk (k : Fin 3) {μ : Measure ℂ} {P : Fin 3 × ℂ → Prop}
    (h : ∀ᵐ p ∂μ.map (Prod.mk k), P p) : ∀ᵐ z ∂μ, P (k, z) :=
  ae_of_ae_map measurable_prodMk_left.aemeasurable h

private lemma μtot_le0 {Ω : Set ℂ} (D : WeightData Ω) : (μχ D).map (Prod.mk (0 : Fin 3)) ≤ μtot D :=
  Measure.le_add_right (Measure.le_add_right le_rfl)

private lemma μtot_le1 {Ω : Set ℂ} (D : WeightData Ω) : (μw D).map (Prod.mk (1 : Fin 3)) ≤ μtot D :=
  Measure.le_add_right (Measure.le_add_left le_rfl)

private lemma μtot_le2 {Ω : Set ℂ} (D : WeightData Ω) : (μw D).map (Prod.mk (2 : Fin 3)) ≤ μtot D :=
  Measure.le_add_left le_rfl

private lemma hspace_norm_sq {Ω : Set ℂ} {D : WeightData Ω} (f : HSpace D) :
    ‖f‖ ^ 2 = (∫ z, (comp0 f z) ^ 2 ∂μχ D) + (∫ z, (comp1 f z) ^ 2 ∂μw D) +
      (∫ z, (comp2 f z) ^ 2 ∂μw D) := by
  have h1 : ‖f‖ ^ 2 = @inner ℝ (HSpace D) _ f f := (real_inner_self_eq_norm_sq f).symm
  rw [h1, L2.inner_def]
  have hsq : Integrable (fun p => (f p) ^ 2) (μtot D) := (Lp.memLp f).integrable_sq
  have hcongr : ∫ p, @inner ℝ ℝ _ (f p) (f p) ∂μtot D = ∫ p, (f p) ^ 2 ∂μtot D :=
    integral_congr_ae (Filter.Eventually.of_forall fun p => by simp [sq])
  rw [hcongr]
  have hadd1 : ∫ p, (f p) ^ 2 ∂μtot D =
      (∫ p, (f p) ^ 2 ∂((μχ D).map (Prod.mk (0 : Fin 3)) + (μw D).map (Prod.mk (1 : Fin 3)))) +
      (∫ p, (f p) ^ 2 ∂(μw D).map (Prod.mk (2 : Fin 3))) :=
    integral_add_measure (hsq.mono_measure (Measure.le_add_right le_rfl)) (hsq.mono_measure (μtot_le2 D))
  have hadd2 : ∫ p, (f p) ^ 2 ∂((μχ D).map (Prod.mk (0 : Fin 3)) + (μw D).map (Prod.mk (1 : Fin 3))) =
      (∫ p, (f p) ^ 2 ∂(μχ D).map (Prod.mk (0 : Fin 3))) +
      (∫ p, (f p) ^ 2 ∂(μw D).map (Prod.mk (1 : Fin 3))) :=
    integral_add_measure (hsq.mono_measure (μtot_le0 D)) (hsq.mono_measure (μtot_le1 D))
  rw [hadd1, hadd2,
    integral_map_prodMk 0 (μχ D) (fun p => (f p) ^ 2) (hsq.mono_measure (μtot_le0 D)).aestronglyMeasurable,
    integral_map_prodMk 1 (μw D) (fun p => (f p) ^ 2) (hsq.mono_measure (μtot_le1 D)).aestronglyMeasurable,
    integral_map_prodMk 2 (μw D) (fun p => (f p) ^ 2) (hsq.mono_measure (μtot_le2 D)).aestronglyMeasurable]
  rfl

private lemma comp_le_mul_norm_sq {Ω : Set ℂ} {D : WeightData Ω} (f : HSpace D) :
    (∫ z, (comp0 f z) ^ 2 ∂μχ D) ≤ ‖f‖ ^ 2 ∧
    (∫ z, (comp1 f z) ^ 2 ∂μw D) ≤ ‖f‖ ^ 2 ∧
    (∫ z, (comp2 f z) ^ 2 ∂μw D) ≤ ‖f‖ ^ 2 := by
  have h := hspace_norm_sq f
  have h0 : 0 ≤ ∫ z, (comp0 f z) ^ 2 ∂μχ D := integral_nonneg fun _ => sq_nonneg _
  have h1 : 0 ≤ ∫ z, (comp1 f z) ^ 2 ∂μw D := integral_nonneg fun _ => sq_nonneg _
  have h2 : 0 ≤ ∫ z, (comp2 f z) ^ 2 ∂μw D := integral_nonneg fun _ => sq_nonneg _
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma measurable_comp_target {σ σ' : ℝ → ℝ} (hσ : Measurable σ) (hσ' : Measurable σ')
    {um : Fin 3 × ℂ → ℝ} (hum : Measurable um) :
    Measurable (fun p : Fin 3 × ℂ => match p.1 with
      | ⟨0, _⟩ => σ (um (0, p.2))
      | ⟨1, _⟩ => σ' (um (0, p.2)) * um (1, p.2)
      | ⟨2, _⟩ => σ' (um (0, p.2)) * um (2, p.2)) := by
  intro s hs
  have h0 : MeasurableSet ((fun p : Fin 3 × ℂ => σ (um (0, p.2))) ⁻¹' s) :=
    (hσ.comp (hum.comp (measurable_const.prodMk measurable_snd))) hs
  have h1 : MeasurableSet ((fun p : Fin 3 × ℂ => σ' (um (0, p.2)) * um (1, p.2)) ⁻¹' s) :=
    ((hσ'.comp (hum.comp (measurable_const.prodMk measurable_snd))).mul
      (hum.comp (measurable_const.prodMk measurable_snd))) hs
  have h2 : MeasurableSet ((fun p : Fin 3 × ℂ => σ' (um (0, p.2)) * um (2, p.2)) ⁻¹' s) :=
    ((hσ'.comp (hum.comp (measurable_const.prodMk measurable_snd))).mul
      (hum.comp (measurable_const.prodMk measurable_snd))) hs
  have heq : (fun p : Fin 3 × ℂ => match p.1 with
      | ⟨0, _⟩ => σ (um (0, p.2))
      | ⟨1, _⟩ => σ' (um (0, p.2)) * um (1, p.2)
      | ⟨2, _⟩ => σ' (um (0, p.2)) * um (2, p.2)) ⁻¹' s =
      (({(0 : Fin 3)} ×ˢ (Set.univ : Set ℂ)) ∩ ((fun p : Fin 3 × ℂ => σ (um (0, p.2))) ⁻¹' s)) ∪
      (({(1 : Fin 3)} ×ˢ (Set.univ : Set ℂ)) ∩ ((fun p : Fin 3 × ℂ => σ' (um (0, p.2)) * um (1, p.2)) ⁻¹' s)) ∪
      (({(2 : Fin 3)} ×ˢ (Set.univ : Set ℂ)) ∩ ((fun p : Fin 3 × ℂ => σ' (um (0, p.2)) * um (2, p.2)) ⁻¹' s)) := by
    ext ⟨k, z⟩; fin_cases k <;> simp
  rw [heq]
  exact (((MeasurableSet.singleton 0 |>.prod MeasurableSet.univ).inter h0).union
    ((MeasurableSet.singleton 1 |>.prod MeasurableSet.univ).inter h1)).union
    ((MeasurableSet.singleton 2 |>.prod MeasurableSet.univ).inter h2)

private lemma build_comp_elem {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {σ σ' : ℝ → ℝ} (hσ_m : Measurable σ) (hσ'_m : Measurable σ')
    (hσ_bd : ∀ t, |σ t| ≤ |t|) (hσ'_bd : ∀ t, |σ' t| ≤ 1)
    (u : HSpace D) :
    ∃ vH : HSpace D, ‖vH‖ ≤ ‖u‖ ∧
      (comp0 vH =ᵐ[μχ D] fun z => σ (comp0 u z)) ∧
      (comp1 vH =ᵐ[μw D] fun z => σ' (comp0 u z) * comp1 u z) ∧
      (comp2 vH =ᵐ[μw D] fun z => σ' (comp0 u z) * comp2 u z) := by
  let um : Fin 3 × ℂ → ℝ := (Lp.aestronglyMeasurable u).mk u
  have hum_m : Measurable um := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hae : (u : Fin 3 × ℂ → ℝ) =ᵐ[μtot D] um := (Lp.aestronglyMeasurable u).ae_eq_mk
  let tm : Fin 3 × ℂ → ℝ := fun p => match p.1 with
    | ⟨0, _⟩ => σ (um (0, p.2))
    | ⟨1, _⟩ => σ' (um (0, p.2)) * um (1, p.2)
    | ⟨2, _⟩ => σ' (um (0, p.2)) * um (2, p.2)
  have htm_m : Measurable tm := measurable_comp_target hσ_m hσ'_m hum_m
  have htm_bd : ∀ p : Fin 3 × ℂ, |tm p| ≤ |um p| := fun ⟨k, z⟩ => by
    fin_cases k
    · exact hσ_bd _
    · change |σ' (um (0, z)) * um (1, z)| ≤ |um (1, z)|
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hσ'_bd _)
    · change |σ' (um (0, z)) * um (2, z)| ≤ |um (2, z)|
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hσ'_bd _)
  have htm_mem : MemLp tm 2 (μtot D) :=
    ((Lp.memLp u).ae_eq hae).mono htm_m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using htm_bd p)
  let vH : HSpace D := htm_mem.toLp tm
  have hnorm : ‖vH‖ ≤ ‖u‖ := by
    have hsq : ‖vH‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      have hv_eq : ‖vH‖ ^ 2 = ∫ p, (tm p) ^ 2 ∂μtot D := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (htm_mem.coeFn_toLp.mono fun p hp => by
          change vH p * vH p = (tm p) ^ 2; rw [hp]; ring)
      have hu_eq : ‖u‖ ^ 2 = ∫ p, (um p) ^ 2 ∂μtot D := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (hae.mono fun p hp => by
          change u p * u p = (um p) ^ 2; rw [hp]; ring)
      rw [hv_eq, hu_eq]
      exact integral_mono htm_mem.integrable_sq (((Lp.memLp u).ae_eq hae).integrable_sq) fun p => by
        have := htm_bd p; nlinarith [sq_abs (tm p), sq_abs (um p), abs_nonneg (tm p), abs_nonneg (um p)]
    nlinarith [norm_nonneg vH, norm_nonneg u]
  have hae0_χ : comp0 u =ᵐ[μχ D] fun z => um (0, z) :=
    ae_of_ae_map_prodMk 0 (ae_mono (μtot_le0 D) hae)
  have hae0_w : comp0 u =ᵐ[μw D] fun z => um (0, z) := muw_ac_much hΩ D hae0_χ
  have hae1_w : comp1 u =ᵐ[μw D] fun z => um (1, z) :=
    ae_of_ae_map_prodMk 1 (ae_mono (μtot_le1 D) hae)
  have hae2_w : comp2 u =ᵐ[μw D] fun z => um (2, z) :=
    ae_of_ae_map_prodMk 2 (ae_mono (μtot_le2 D) hae)
  have hv0 : comp0 vH =ᵐ[μχ D] fun z => σ (comp0 u z) := by
    have h1 := ae_of_ae_map_prodMk 0 (ae_mono (μtot_le0 D) htm_mem.coeFn_toLp)
    filter_upwards [h1, hae0_χ] with z hz1 hz2
    change vH (0, z) = σ (comp0 u z); rw [hz1]; dsimp only [tm]; rw [hz2]
  have hv1 : comp1 vH =ᵐ[μw D] fun z => σ' (comp0 u z) * comp1 u z := by
    have h1 := ae_of_ae_map_prodMk 1 (ae_mono (μtot_le1 D) htm_mem.coeFn_toLp)
    filter_upwards [h1, hae0_w, hae1_w] with z hz1 hz2 hz3
    change vH (1, z) = σ' (comp0 u z) * comp1 u z; rw [hz1]; dsimp only [tm]; rw [hz2, hz3]
  have hv2 : comp2 vH =ᵐ[μw D] fun z => σ' (comp0 u z) * comp2 u z := by
    have h1 := ae_of_ae_map_prodMk 2 (ae_mono (μtot_le2 D) htm_mem.coeFn_toLp)
    filter_upwards [h1, hae0_w, hae2_w] with z hz1 hz2 hz3
    change vH (2, z) = σ' (comp0 u z) * comp2 u z; rw [hz1]; dsimp only [tm]; rw [hz2, hz3]
  exact ⟨vH, hnorm, hv0, hv1, hv2⟩

private lemma prod_int_tend {μ : Measure ℂ} {τ' : ℝ → ℝ} (hτ'_c : Continuous τ')
    (hτ'_bd : ∀ t, |τ' t| ≤ 1)
    {a_n : ℕ → ℂ → ℝ} {a : ℂ → ℝ} {c_n : ℕ → ℂ → ℝ} {c : ℂ → ℝ}
    (ha_m : AEStronglyMeasurable a μ) (han_m : ∀ n, AEStronglyMeasurable (a_n n) μ)
    (hc_m : AEStronglyMeasurable c μ) (_hcn_m : ∀ n, AEStronglyMeasurable (c_n n) μ)
    (hsub_i : ∀ n, Integrable (fun z => (c_n n z - c z) ^ 2) μ)
    (hc_i : Integrable (fun z => (c z) ^ 2) μ)
    (hae : ∀ᵐ z ∂μ, Tendsto (fun n => a_n n z) atTop (𝓝 (a z)))
    (hsub_t : Tendsto (fun n => ∫ z, (c_n n z - c z) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, (τ' (a_n n z) * c_n n z - τ' (a z) * c z) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hdom_m : ∀ n, AEStronglyMeasurable (fun z => (τ' (a_n n z) - τ' (a z)) ^ 2 * (c z) ^ 2) μ :=
    fun n => ((((hτ'_c.comp_aestronglyMeasurable (han_m n)).sub
      (hτ'_c.comp_aestronglyMeasurable ha_m)).pow 2).mul (hc_m.pow 2))
  have hdom_bd : ∀ n z, ‖(τ' (a_n n z) - τ' (a z)) ^ 2 * (c z) ^ 2‖ ≤ 4 * (c z) ^ 2 := fun n z => by
    have ha := abs_le.mp (hτ'_bd (a_n n z)); have hb := abs_le.mp (hτ'_bd (a z))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsq : (τ' (a_n n z) - τ' (a z)) ^ 2 ≤ 4 := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hdom_i : ∀ n, Integrable (fun z => (τ' (a_n n z) - τ' (a z)) ^ 2 * (c z) ^ 2) μ :=
    fun n => (hc_i.const_mul 4).mono' (hdom_m n) (Filter.Eventually.of_forall (hdom_bd n))
  have hdom_t : Tendsto (fun n => ∫ z, (τ' (a_n n z) - τ' (a z)) ^ 2 * (c z) ^ 2 ∂μ) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (fun z => 4 * (c z) ^ 2)
      hdom_m (hc_i.const_mul 4) (fun n => Filter.Eventually.of_forall (hdom_bd n))
      (hae.mono fun z hz => by
        have h1 := (hτ'_c.tendsto _).comp hz
        simpa using ((h1.sub tendsto_const_nhds).pow 2).mul tendsto_const_nhds)
    simpa using ht
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
    (by simpa using (hsub_t.const_mul 2).add (hdom_t.const_mul 2))
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hsub_i n).const_mul 2) ((hdom_i n).const_mul 2)]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (((hsub_i n).const_mul 2).add ((hdom_i n).const_mul 2))
    (Filter.Eventually.of_forall fun z => ?_)
  have ha := abs_le.mp (hτ'_bd (a_n n z))
  have hsq1 : (τ' (a_n n z) * (c_n n z - c z)) ^ 2 ≤ (c_n n z - c z) ^ 2 := by
    have : τ' (a_n n z) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (c_n n z - c z)]
  have hsplit : τ' (a_n n z) * c_n n z - τ' (a z) * c z =
      τ' (a_n n z) * (c_n n z - c z) + (τ' (a_n n z) - τ' (a z)) * c z := by ring
  dsimp only; rw [hsplit]
  nlinarith [sq_nonneg (τ' (a_n n z) * (c_n n z - c z) - (τ' (a_n n z) - τ' (a z)) * c z)]

/-- Smooth 1-Lipschitz composition on `XSub hΩ D`. -/
lemma compSmoothX {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {τ : ℝ → ℝ} (hτ_cd : ContDiff ℝ smTop τ) (hτ_0 : τ 0 = 0)
    (hτ_d : ∀ t : ℝ, 0 ≤ deriv τ t ∧ deriv τ t ≤ 1)
    (u : XSub hΩ D) :
    ∃ v : XSub hΩ D, ‖v‖ ≤ ‖u‖ ∧
      (comp0 v.1 =ᵐ[μχ D] fun z => τ (comp0 u.1 z)) ∧
      (comp1 v.1 =ᵐ[μw D] fun z => deriv τ (comp0 u.1 z) * comp1 u.1 z) ∧
      (comp2 v.1 =ᵐ[μw D] fun z => deriv τ (comp0 u.1 z) * comp2 u.1 z) ∧
      (∀ i : Fin D.N, evalCLM hΩ D i v = τ (evalCLM hΩ D i u)) := by
  have hτ_diff : Differentiable ℝ τ := hτ_cd.differentiable smTop_ne_zero
  have hτ'_cont : Continuous (deriv τ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (smTop + 1) τ from hτ_cd)).2.2.continuous
  have hτ_lip : ∀ a b : ℝ, |τ a - τ b| ≤ |a - b| := fun a b => by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := τ) (s := Set.univ) (C := 1)
      (fun x _ => hτ_diff x) (fun x _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hτ_d x).1]; exact (hτ_d x).2)
      convex_univ (Set.mem_univ b) (Set.mem_univ a)
    simpa [Real.norm_eq_abs] using h
  have hτ_abs : ∀ t : ℝ, |τ t| ≤ |t| := fun t => by simpa [hτ_0] using hτ_lip t 0
  have hτ'_abs : ∀ t : ℝ, |deriv τ t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (hτ_d t).1]; exact (hτ_d t).2
  obtain ⟨vH, hv_norm, hv_ae0, hv_ae1, hv_ae2⟩ :=
    build_comp_elem hΩ D hτ_diff.continuous.measurable hτ'_cont.measurable hτ_abs hτ'_abs u.1
  -- Approximate `u` by test functions converging in `HSpace D`
  have hex_seq : ∀ n : ℕ, ∃ V : ℂ → ℝ, ∃ hV : IsTestFun D V,
      ‖embedTest hΩ D V hV - u.1‖ < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨w, ⟨V, hV, rfl⟩, hwd⟩ := Metric.mem_closure_iff.mp u.2 (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨V, hV, by simpa [dist_eq_norm, norm_sub_rev] using hwd⟩
  choose Vseq hVseq hVdist using hex_seq
  let useq : ℕ → HSpace D := fun n => embedTest hΩ D (Vseq n) (hVseq n)
  have hu_tend : Tendsto useq atTop (𝓝 u.1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hVdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have htm : TendstoInMeasure (μtot D) (fun n => (useq n : Fin 3 × ℂ → ℝ)) atTop (u.1 : Fin 3 × ℂ → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) (by
      have h1 : Tendsto (fun n => ‖useq n - u.1‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hu_tend
      have h2 : ∀ n, eLpNorm ((useq n : Fin 3 × ℂ → ℝ) - (u.1 : Fin 3 × ℂ → ℝ)) 2 (μtot D) =
          ENNReal.ofReal ‖useq n - u.1‖ := fun n => by
        rw [eLpNorm_congr_ae (Lp.coeFn_sub (useq n) u.1).symm, Lp.norm_def,
          ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top (useq n - u.1)).ne]
      simp_rw [h2]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp h1)
  obtain ⟨ns, hns_mono, hns_ae⟩ := htm.exists_seq_tendsto_ae
  have hu_sub_tend : Tendsto (fun k => useq (ns k)) atTop (𝓝 u.1) :=
    hu_tend.comp hns_mono.tendsto_atTop
  have hae0_χ : ∀ᵐ z ∂μχ D, Tendsto (fun k => comp0 (useq (ns k)) z) atTop (𝓝 (comp0 u.1 z)) :=
    ae_of_ae_map_prodMk 0 (ae_mono (μtot_le0 D) hns_ae)
  have hae0_w : ∀ᵐ z ∂μw D, Tendsto (fun k => comp0 (useq (ns k)) z) atTop (𝓝 (comp0 u.1 z)) :=
    muw_ac_much hΩ D hae0_χ
  let wseq : ℕ → HSpace D := fun k =>
    embedTest hΩ D (fun z => τ (Vseq (ns k) z)) (isTestFun_comp hτ_cd hτ_0 (hVseq (ns k)))
  have hw_ae0 : ∀ k, comp0 (wseq k) =ᵐ[μχ D] fun z => τ (comp0 (useq (ns k)) z) := fun k => by
    have h1 := ae_of_ae_map_prodMk 0 (ae_mono (μtot_le0 D) (memLp_packGrad hΩ D (isTestFun_comp hτ_cd hτ_0 (hVseq (ns k)))).coeFn_toLp)
    have h2 := ae_of_ae_map_prodMk 0 (ae_mono (μtot_le0 D) (memLp_packGrad hΩ D (hVseq (ns k))).coeFn_toLp)
    filter_upwards [h1, h2] with z hz1 hz2
    change (wseq k) (0, z) = τ ((useq (ns k)) (0, z))
    have e1 : (wseq k) (0, z) = τ (Vseq (ns k) z) := hz1
    have e2 : (useq (ns k)) (0, z) = Vseq (ns k) z := hz2
    rw [e1, e2]
  have hw_ae1 : ∀ k, comp1 (wseq k) =ᵐ[μw D] fun z => deriv τ (comp0 (useq (ns k)) z) * comp1 (useq (ns k)) z := fun k => by
    have h1 := ae_of_ae_map_prodMk 1 (ae_mono (μtot_le1 D) (memLp_packGrad hΩ D (isTestFun_comp hτ_cd hτ_0 (hVseq (ns k)))).coeFn_toLp)
    have h2 := ae_of_ae_map_prodMk 1 (ae_mono (μtot_le1 D) (memLp_packGrad hΩ D (hVseq (ns k))).coeFn_toLp)
    have h3 := muw_ac_much hΩ D (ae_of_ae_map_prodMk 0 (ae_mono (μtot_le0 D) (memLp_packGrad hΩ D (hVseq (ns k))).coeFn_toLp))
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
    change (wseq k) (1, z) = deriv τ ((useq (ns k)) (0, z)) * (useq (ns k)) (1, z)
    have e1 : (wseq k) (1, z) = dx (fun w => τ (Vseq (ns k) w)) z := hz1
    have e2 : (useq (ns k)) (1, z) = dx (Vseq (ns k)) z := hz2
    have e3 : (useq (ns k)) (0, z) = Vseq (ns k) z := hz3
    rw [e1, e2, e3]; exact dx_comp_real hτ_diff ((hVseq (ns k)).1.differentiable smTop_ne_zero) z
  have hw_ae2 : ∀ k, comp2 (wseq k) =ᵐ[μw D] fun z => deriv τ (comp0 (useq (ns k)) z) * comp2 (useq (ns k)) z := fun k => by
    have h1 := ae_of_ae_map_prodMk 2 (ae_mono (μtot_le2 D) (memLp_packGrad hΩ D (isTestFun_comp hτ_cd hτ_0 (hVseq (ns k)))).coeFn_toLp)
    have h2 := ae_of_ae_map_prodMk 2 (ae_mono (μtot_le2 D) (memLp_packGrad hΩ D (hVseq (ns k))).coeFn_toLp)
    have h3 := muw_ac_much hΩ D (ae_of_ae_map_prodMk 0 (ae_mono (μtot_le0 D) (memLp_packGrad hΩ D (hVseq (ns k))).coeFn_toLp))
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
    change (wseq k) (2, z) = deriv τ ((useq (ns k)) (0, z)) * (useq (ns k)) (2, z)
    have e1 : (wseq k) (2, z) = dy (fun w => τ (Vseq (ns k) w)) z := hz1
    have e2 : (useq (ns k)) (2, z) = dy (Vseq (ns k)) z := hz2
    have e3 : (useq (ns k)) (0, z) = Vseq (ns k) z := hz3
    rw [e1, e2, e3]; exact dy_comp_real hτ_diff ((hVseq (ns k)).1.differentiable smTop_ne_zero) z
  have hmeas0_u : AEStronglyMeasurable (comp0 u.1) (μw D) :=
    ((Lp.aestronglyMeasurable u.1).mono_measure (μtot_le0 D) |>.comp_quasiMeasurePreserving
      ⟨measurable_prodMk_left.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩).mono_ac (muw_ac_much hΩ D)
  have hmeas0_n : ∀ k, AEStronglyMeasurable (comp0 (useq (ns k))) (μw D) := fun k =>
    ((Lp.aestronglyMeasurable (useq (ns k))).mono_measure (μtot_le0 D) |>.comp_quasiMeasurePreserving
      ⟨measurable_prodMk_left.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩).mono_ac (muw_ac_much hΩ D)
  have hmeas1_u : AEStronglyMeasurable (comp1 u.1) (μw D) :=
    (Lp.aestronglyMeasurable u.1).mono_measure (μtot_le1 D) |>.comp_quasiMeasurePreserving
      ⟨measurable_prodMk_left.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
  have hmeas2_u : AEStronglyMeasurable (comp2 u.1) (μw D) :=
    (Lp.aestronglyMeasurable u.1).mono_measure (μtot_le2 D) |>.comp_quasiMeasurePreserving
      ⟨measurable_prodMk_left.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
  have hmeas1_n : ∀ k, AEStronglyMeasurable (comp1 (useq (ns k))) (μw D) := fun k =>
    (Lp.aestronglyMeasurable (useq (ns k))).mono_measure (μtot_le1 D) |>.comp_quasiMeasurePreserving
      ⟨measurable_prodMk_left.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
  have hmeas2_n : ∀ k, AEStronglyMeasurable (comp2 (useq (ns k))) (μw D) := fun k =>
    (Lp.aestronglyMeasurable (useq (ns k))).mono_measure (μtot_le2 D) |>.comp_quasiMeasurePreserving
      ⟨measurable_prodMk_left.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
  have hsq_tend : Tendsto (fun k => ‖wseq k - vH‖ ^ 2) atTop (𝓝 0) := by
    have hu_sq_tend : Tendsto (fun k => ‖useq (ns k) - u.1‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu_sub_tend).pow 2
    have hi0 : Tendsto (fun k => ∫ z, (comp0 (wseq k - vH) z) ^ 2 ∂μχ D) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) hu_sq_tend
      have hae : (fun z => (comp0 (wseq k - vH) z) ^ 2) =ᵐ[μχ D]
          fun z => (τ (comp0 (useq (ns k)) z) - τ (comp0 u.1 z)) ^ 2 := by
        filter_upwards [ae_of_ae_map_prodMk 0 (ae_mono (μtot_le0 D) (Lp.coeFn_sub (wseq k) vH)), hw_ae0 k, hv_ae0] with z hsub hz1 hz2
        change ((wseq k - vH) (0, z)) ^ 2 = _
        have e1 : (wseq k) (0, z) = _ := hz1; have e2 : vH (0, z) = _ := hz2
        rw [hsub, Pi.sub_apply, e1, e2]
      have hae_u : (fun z => (comp0 (useq (ns k) - u.1) z) ^ 2) =ᵐ[μχ D]
          fun z => (comp0 (useq (ns k)) z - comp0 u.1 z) ^ 2 :=
        (ae_of_ae_map_prodMk 0 (ae_mono (μtot_le0 D) (Lp.coeFn_sub (useq (ns k)) u.1))).mono fun z hz => by
          change ((useq (ns k) - u.1) (0, z)) ^ 2 = (comp0 (useq (ns k)) z - comp0 u.1 z) ^ 2
          rw [hz, Pi.sub_apply]; rfl
      have hi_u : Integrable (fun z => (comp0 (useq (ns k)) z - comp0 u.1 z) ^ 2) (μχ D) :=
        (((Lp.memLp (useq (ns k) - u.1)).integrable_sq).mono_measure (μtot_le0 D) |>
          fun h => (integrable_map_measure h.aestronglyMeasurable measurable_prodMk_left.aemeasurable).mp h).congr hae_u
      calc ∫ z, (comp0 (wseq k - vH) z) ^ 2 ∂μχ D
          = ∫ z, (τ (comp0 (useq (ns k)) z) - τ (comp0 u.1 z)) ^ 2 ∂μχ D := integral_congr_ae hae
        _ ≤ ∫ z, (comp0 (useq (ns k)) z - comp0 u.1 z) ^ 2 ∂μχ D :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi_u
              (Filter.Eventually.of_forall fun z => by
                have := hτ_lip (comp0 (useq (ns k)) z) (comp0 u.1 z)
                nlinarith [sq_abs (τ (comp0 (useq (ns k)) z) - τ (comp0 u.1 z)),
                  sq_abs (comp0 (useq (ns k)) z - comp0 u.1 z),
                  abs_nonneg (τ (comp0 (useq (ns k)) z) - τ (comp0 u.1 z))])
        _ = ∫ z, (comp0 (useq (ns k) - u.1) z) ^ 2 ∂μχ D := (integral_congr_ae hae_u).symm
        _ ≤ ‖useq (ns k) - u.1‖ ^ 2 := (comp_le_mul_norm_sq _).1
    have hi1_sub : Tendsto (fun k => ∫ z, (comp1 (useq (ns k)) z - comp1 u.1 z) ^ 2 ∂μw D) atTop (𝓝 0) :=
      squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => by
        have hae_u : (fun z => (comp1 (useq (ns k) - u.1) z) ^ 2) =ᵐ[μw D]
            fun z => (comp1 (useq (ns k)) z - comp1 u.1 z) ^ 2 :=
          (ae_of_ae_map_prodMk 1 (ae_mono (μtot_le1 D) (Lp.coeFn_sub (useq (ns k)) u.1))).mono fun z hz => by
            change ((useq (ns k) - u.1) (1, z)) ^ 2 = (comp1 (useq (ns k)) z - comp1 u.1 z) ^ 2
            rw [hz, Pi.sub_apply]; rfl
        rw [← integral_congr_ae hae_u]; exact (comp_le_mul_norm_sq _).2.1) hu_sq_tend
    have hi2_sub : Tendsto (fun k => ∫ z, (comp2 (useq (ns k)) z - comp2 u.1 z) ^ 2 ∂μw D) atTop (𝓝 0) :=
      squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => by
        have hae_u : (fun z => (comp2 (useq (ns k) - u.1) z) ^ 2) =ᵐ[μw D]
            fun z => (comp2 (useq (ns k)) z - comp2 u.1 z) ^ 2 :=
          (ae_of_ae_map_prodMk 2 (ae_mono (μtot_le2 D) (Lp.coeFn_sub (useq (ns k)) u.1))).mono fun z hz => by
            change ((useq (ns k) - u.1) (2, z)) ^ 2 = (comp2 (useq (ns k)) z - comp2 u.1 z) ^ 2
            rw [hz, Pi.sub_apply]; rfl
        rw [← integral_congr_ae hae_u]; exact (comp_le_mul_norm_sq _).2.2) hu_sq_tend
    have hc1_i : Integrable (fun z => (comp1 u.1 z) ^ 2) (μw D) :=
      let h := ((Lp.memLp u.1).integrable_sq).mono_measure (μtot_le1 D)
      (integrable_map_measure h.aestronglyMeasurable measurable_prodMk_left.aemeasurable).mp h
    have hc2_i : Integrable (fun z => (comp2 u.1 z) ^ 2) (μw D) :=
      let h := ((Lp.memLp u.1).integrable_sq).mono_measure (μtot_le2 D)
      (integrable_map_measure h.aestronglyMeasurable measurable_prodMk_left.aemeasurable).mp h
    have hsub1_i : ∀ k, Integrable (fun z => (comp1 (useq (ns k)) z - comp1 u.1 z) ^ 2) (μw D) := fun k =>
      let h := ((Lp.memLp (useq (ns k) - u.1)).integrable_sq).mono_measure (μtot_le1 D)
      ((integrable_map_measure h.aestronglyMeasurable measurable_prodMk_left.aemeasurable).mp h).congr
        ((ae_of_ae_map_prodMk 1 (ae_mono (μtot_le1 D) (Lp.coeFn_sub (useq (ns k)) u.1))).mono fun z hz => by
            change ((useq (ns k) - u.1) (1, z)) ^ 2 = (comp1 (useq (ns k)) z - comp1 u.1 z) ^ 2
            rw [hz, Pi.sub_apply]; rfl)
    have hsub2_i : ∀ k, Integrable (fun z => (comp2 (useq (ns k)) z - comp2 u.1 z) ^ 2) (μw D) := fun k =>
      let h := ((Lp.memLp (useq (ns k) - u.1)).integrable_sq).mono_measure (μtot_le2 D)
      ((integrable_map_measure h.aestronglyMeasurable measurable_prodMk_left.aemeasurable).mp h).congr
        ((ae_of_ae_map_prodMk 2 (ae_mono (μtot_le2 D) (Lp.coeFn_sub (useq (ns k)) u.1))).mono fun z hz => by
            change ((useq (ns k) - u.1) (2, z)) ^ 2 = (comp2 (useq (ns k)) z - comp2 u.1 z) ^ 2
            rw [hz, Pi.sub_apply]; rfl)
    have hi1 : Tendsto (fun k => ∫ z, (comp1 (wseq k - vH) z) ^ 2 ∂μw D) atTop (𝓝 0) :=
      (prod_int_tend hτ'_cont hτ'_abs hmeas0_u hmeas0_n hmeas1_u hmeas1_n hsub1_i hc1_i hae0_w hi1_sub).congr
        fun k => integral_congr_ae <| by
          filter_upwards [ae_of_ae_map_prodMk 1 (ae_mono (μtot_le1 D) (Lp.coeFn_sub (wseq k) vH)), hw_ae1 k, hv_ae1] with z hsub hz1 hz2
          change _ = ((wseq k - vH) (1, z)) ^ 2
          have e1 : (wseq k) (1, z) = _ := hz1; have e2 : vH (1, z) = _ := hz2
          rw [hsub, Pi.sub_apply, e1, e2]
    have hi2 : Tendsto (fun k => ∫ z, (comp2 (wseq k - vH) z) ^ 2 ∂μw D) atTop (𝓝 0) :=
      (prod_int_tend hτ'_cont hτ'_abs hmeas0_u hmeas0_n hmeas2_u hmeas2_n hsub2_i hc2_i hae0_w hi2_sub).congr
        fun k => integral_congr_ae <| by
          filter_upwards [ae_of_ae_map_prodMk 2 (ae_mono (μtot_le2 D) (Lp.coeFn_sub (wseq k) vH)), hw_ae2 k, hv_ae2] with z hsub hz1 hz2
          change _ = ((wseq k - vH) (2, z)) ^ 2
          have e1 : (wseq k) (2, z) = _ := hz1; have e2 : vH (2, z) = _ := hz2
          rw [hsub, Pi.sub_apply, e1, e2]
    have hsum : Tendsto (fun k => (∫ z, (comp0 (wseq k - vH) z) ^ 2 ∂μχ D) +
        (∫ z, (comp1 (wseq k - vH) z) ^ 2 ∂μw D) +
        (∫ z, (comp2 (wseq k - vH) z) ^ 2 ∂μw D)) atTop (𝓝 0) := by
      simpa using (hi0.add hi1).add hi2
    exact hsum.congr fun k => (hspace_norm_sq _).symm
  have hw_tend : Tendsto wseq atTop (𝓝 vH) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun k => Real.sqrt_sq (norm_nonneg (wseq k - vH))
  have hwm : ∀ k, wseq k ∈ testSub hΩ D := fun k =>
    ⟨fun z => τ (Vseq (ns k) z), isTestFun_comp hτ_cd hτ_0 (hVseq (ns k)), rfl⟩
  have hum : ∀ k, useq (ns k) ∈ testSub hΩ D := fun k =>
    ⟨Vseq (ns k), hVseq (ns k), rfl⟩
  have hv_mem : vH ∈ XSub hΩ D :=
    mem_closure_of_tendsto hw_tend (Filter.Eventually.of_forall hwm)
  refine ⟨⟨vH, hv_mem⟩, hv_norm, hv_ae0, hv_ae1, hv_ae2, fun i => ?_⟩
  have hwX_tend : Tendsto (fun k => (⟨wseq k, Submodule.le_topologicalClosure _ (hwm k)⟩ : XSub hΩ D))
      atTop (𝓝 ⟨vH, hv_mem⟩) := tendsto_subtype_rng.mpr hw_tend
  have huX_tend : Tendsto (fun k => (⟨useq (ns k), Submodule.le_topologicalClosure _ (hum k)⟩ : XSub hΩ D))
      atTop (𝓝 u) := tendsto_subtype_rng.mpr hu_sub_tend
  have hl := ((evalCLM hΩ D i).continuous.tendsto _).comp hwX_tend
  have hr := (hτ_diff.continuous.tendsto _).comp (((evalCLM hΩ D i).continuous.tendsto _).comp huX_tend)
  refine tendsto_nhds_unique (hl.congr fun k => ?_) hr
  dsimp only [Function.comp_apply, wseq, useq]
  rw [evalCLM_embedTest hΩ D i (isTestFun_comp hτ_cd hτ_0 (hVseq (ns k))),
      evalCLM_embedTest hΩ D i (hVseq (ns k))]

private lemma compSeq_int0_tend {Ω : Set ℂ} (D : WeightData Ω)
    {σ : ℕ → ℝ → ℝ} {σ_lim : ℝ → ℝ} {f : ℂ → ℝ}
    (hσ_c : ∀ m, Continuous (σ m))
    (hσ_abs : ∀ m t, |σ m t| ≤ |t|)
    (hlim_m : Measurable σ_lim)
    (hlim_abs : ∀ t, |σ_lim t| ≤ |t|)
    (hσ_t : ∀ t, Tendsto (fun m => σ m t) atTop (𝓝 (σ_lim t)))
    (hf_m : AEStronglyMeasurable f (μχ D))
    (hf_i : Integrable (fun z => (f z) ^ 2) (μχ D)) :
    Tendsto (fun m => ∫ z, (σ m (f z) - σ_lim (f z)) ^ 2 ∂μχ D) atTop (𝓝 0) := by
  have hlim_aem : AEStronglyMeasurable (fun z => σ_lim (f z)) (μχ D) :=
    (hlim_m.comp_aemeasurable hf_m.aemeasurable).aestronglyMeasurable
  have h := tendsto_integral_of_dominated_convergence (fun z => 4 * (f z) ^ 2)
    (fun m => (((hσ_c m).comp_aestronglyMeasurable hf_m).sub hlim_aem).pow 2)
    (hf_i.const_mul 4)
    (fun m => Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |σ m (f z) - σ_lim (f z)| ≤ 2 * |f z| := by
        calc |σ m (f z) - σ_lim (f z)| ≤ |σ m (f z)| + |σ_lim (f z)| := abs_sub _ _
          _ ≤ |f z| + |f z| := add_le_add (hσ_abs m _) (hlim_abs _)
          _ = 2 * |f z| := by ring
      have h2 : (σ m (f z) - σ_lim (f z)) ^ 2 ≤ (2 * |f z|) ^ 2 := by
        rw [← sq_abs (σ m (f z) - σ_lim (f z))]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc (σ m (f z) - σ_lim (f z)) ^ 2 ≤ (2 * |f z|) ^ 2 := h2
        _ = 4 * (f z) ^ 2 := by rw [mul_pow, sq_abs]; ring)
    (Filter.Eventually.of_forall fun z => by
      have ht := ((hσ_t (f z)).sub (tendsto_const_nhds (x := σ_lim (f z)))).pow 2
      rw [sub_self, zero_pow two_ne_zero] at ht; exact ht)
  rw [integral_zero] at h; exact h

private lemma compSeq_intg_tend {Ω : Set ℂ} (D : WeightData Ω)
    {σ' : ℕ → ℝ → ℝ} {σ'_lim : ℝ → ℝ} {f c : ℂ → ℝ}
    (hσ'_c : ∀ m, Continuous (σ' m))
    (hσ'_bd : ∀ m t, 0 ≤ σ' m t ∧ σ' m t ≤ 1)
    (hlim'_m : Measurable σ'_lim)
    (hlim'_abs : ∀ t, |σ'_lim t| ≤ 1)
    (hσ'_t : ∀ t, Tendsto (fun m => σ' m t) atTop (𝓝 (σ'_lim t)))
    (hf_m : AEStronglyMeasurable f (μw D))
    (hc_m : AEStronglyMeasurable c (μw D))
    (hc_i : Integrable (fun z => (c z) ^ 2) (μw D)) :
    Tendsto (fun m => ∫ z, (σ' m (f z) * c z - σ'_lim (f z) * c z) ^ 2 ∂μw D) atTop (𝓝 0) := by
  have hlim'_aem : AEStronglyMeasurable (fun z => σ'_lim (f z)) (μw D) :=
    (hlim'_m.comp_aemeasurable hf_m.aemeasurable).aestronglyMeasurable
  have h := tendsto_integral_of_dominated_convergence (fun z => 4 * (c z) ^ 2)
    (fun m => ((((hσ'_c m).comp_aestronglyMeasurable hf_m).mul hc_m).sub (hlim'_aem.mul hc_m)).pow 2)
    (hc_i.const_mul 4)
    (fun m => Filter.Eventually.of_forall fun z => by
      have ha := hσ'_bd m (f z); have hb := abs_le.mp (hlim'_abs (f z))
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hsq : (σ' m (f z) - σ'_lim (f z)) ^ 2 ≤ 4 := by nlinarith
      change (σ' m (f z) * c z - σ'_lim (f z) * c z) ^ 2 ≤ 4 * (c z) ^ 2
      have heq : (σ' m (f z) * c z - σ'_lim (f z) * c z) ^ 2 =
          (σ' m (f z) - σ'_lim (f z)) ^ 2 * (c z) ^ 2 := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
    (Filter.Eventually.of_forall fun z => by
      have ht := (((hσ'_t (f z)).mul (tendsto_const_nhds (x := c z))).sub
        (tendsto_const_nhds (x := σ'_lim (f z) * c z))).pow 2
      rw [sub_self, zero_pow two_ne_zero] at ht; exact ht)
  rw [integral_zero] at h; exact h

/-- Generic limit of smooth 1-Lipschitz compositions on `XSub hΩ D`. -/
lemma compSeqX {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {σ : ℕ → ℝ → ℝ} {σ_lim σ'_lim : ℝ → ℝ}
    (hσ_cd : ∀ m, ContDiff ℝ smTop (σ m))
    (hσ_0 : ∀ m, σ m 0 = 0)
    (hσ_d : ∀ m t, 0 ≤ deriv (σ m) t ∧ deriv (σ m) t ≤ 1)
    (hσ_t : ∀ t, Tendsto (fun m => σ m t) atTop (𝓝 (σ_lim t)))
    (hσ'_t : ∀ t, Tendsto (fun m => deriv (σ m) t) atTop (𝓝 (σ'_lim t)))
    (hlim_m : Measurable σ_lim) (hlim'_m : Measurable σ'_lim)
    (u : XSub hΩ D) :
    ∃ v : XSub hΩ D, ‖v‖ ≤ ‖u‖ ∧
      (comp0 v.1 =ᵐ[μχ D] fun z => σ_lim (comp0 u.1 z)) ∧
      (comp1 v.1 =ᵐ[μw D] fun z => σ'_lim (comp0 u.1 z) * comp1 u.1 z) ∧
      (comp2 v.1 =ᵐ[μw D] fun z => σ'_lim (comp0 u.1 z) * comp2 u.1 z) ∧
      (∀ i : Fin D.N, evalCLM hΩ D i v = σ_lim (evalCLM hΩ D i u)) := by
  have hσ_abs : ∀ m t, |σ m t| ≤ |t| := fun m t => by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := σ m) (s := Set.univ) (C := 1)
      (fun x _ => (hσ_cd m).differentiable smTop_ne_zero x)
      (fun x _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hσ_d m x).1]; exact (hσ_d m x).2)
      convex_univ (Set.mem_univ 0) (Set.mem_univ t)
    simpa [hσ_0 m, Real.norm_eq_abs] using h
  have hlim_abs : ∀ t, |σ_lim t| ≤ |t| := fun t =>
    le_of_tendsto ((continuous_abs.tendsto _).comp (hσ_t t)) (Filter.Eventually.of_forall fun m => hσ_abs m t)
  have hlim'_abs : ∀ t, |σ'_lim t| ≤ 1 := fun t =>
    le_of_tendsto ((continuous_abs.tendsto _).comp (hσ'_t t))
      (Filter.Eventually.of_forall fun m => by
        change |deriv (σ m) t| ≤ 1
        rw [abs_of_nonneg (hσ_d m t).1]; exact (hσ_d m t).2)
  have hm_d : ∀ m, Continuous (deriv (σ m)) := fun m =>
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (smTop + 1) (σ m) from hσ_cd m)).2.2.continuous
  choose vm hvm_n hvm_0 hvm_1 hvm_2 hvm_ev using
    fun m => compSmoothX hΩ D (hσ_cd m) (hσ_0 m) (hσ_d m) u
  obtain ⟨vH, hv_norm, hv_ae0, hv_ae1, hv_ae2⟩ :=
    build_comp_elem hΩ D hlim_m hlim'_m hlim_abs hlim'_abs u.1
  have hmeas0_χ : AEStronglyMeasurable (comp0 u.1) (μχ D) :=
    (Lp.aestronglyMeasurable u.1).mono_measure (μtot_le0 D) |>.comp_quasiMeasurePreserving
      ⟨measurable_prodMk_left.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
  have hmeas0_w : AEStronglyMeasurable (comp0 u.1) (μw D) := hmeas0_χ.mono_ac (muw_ac_much hΩ D)
  have hmeas1_w : AEStronglyMeasurable (comp1 u.1) (μw D) :=
    (Lp.aestronglyMeasurable u.1).mono_measure (μtot_le1 D) |>.comp_quasiMeasurePreserving
      ⟨measurable_prodMk_left.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
  have hmeas2_w : AEStronglyMeasurable (comp2 u.1) (μw D) :=
    (Lp.aestronglyMeasurable u.1).mono_measure (μtot_le2 D) |>.comp_quasiMeasurePreserving
      ⟨measurable_prodMk_left.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
  have hc0_i : Integrable (fun z => (comp0 u.1 z) ^ 2) (μχ D) :=
    let h := ((Lp.memLp u.1).integrable_sq).mono_measure (μtot_le0 D)
    (integrable_map_measure h.aestronglyMeasurable measurable_prodMk_left.aemeasurable).mp h
  have hc1_i : Integrable (fun z => (comp1 u.1 z) ^ 2) (μw D) :=
    let h := ((Lp.memLp u.1).integrable_sq).mono_measure (μtot_le1 D)
    (integrable_map_measure h.aestronglyMeasurable measurable_prodMk_left.aemeasurable).mp h
  have hc2_i : Integrable (fun z => (comp2 u.1 z) ^ 2) (μw D) :=
    let h := ((Lp.memLp u.1).integrable_sq).mono_measure (μtot_le2 D)
    (integrable_map_measure h.aestronglyMeasurable measurable_prodMk_left.aemeasurable).mp h
  have hi0 : Tendsto (fun m => ∫ z, (comp0 ((vm m).1 - vH) z) ^ 2 ∂μχ D) atTop (𝓝 0) :=
    (compSeq_int0_tend D (fun m => (hσ_cd m).continuous) hσ_abs hlim_m hlim_abs hσ_t hmeas0_χ hc0_i).congr
      fun m => integral_congr_ae <| by
        filter_upwards [ae_of_ae_map_prodMk 0 (ae_mono (μtot_le0 D) (Lp.coeFn_sub (vm m).1 vH)),
          hvm_0 m, hv_ae0] with z hsub hz1 hz2
        change _ = (((vm m).1 - vH) (0, z)) ^ 2
        have e1 : (vm m).1 (0, z) = _ := hz1; have e2 : vH (0, z) = _ := hz2
        rw [hsub, Pi.sub_apply, e1, e2]
  have hi1 : Tendsto (fun m => ∫ z, (comp1 ((vm m).1 - vH) z) ^ 2 ∂μw D) atTop (𝓝 0) :=
    (compSeq_intg_tend D hm_d hσ_d hlim'_m hlim'_abs hσ'_t hmeas0_w hmeas1_w hc1_i).congr
      fun m => integral_congr_ae <| by
        filter_upwards [ae_of_ae_map_prodMk 1 (ae_mono (μtot_le1 D) (Lp.coeFn_sub (vm m).1 vH)),
          hvm_1 m, hv_ae1] with z hsub hz1 hz2
        change _ = (((vm m).1 - vH) (1, z)) ^ 2
        have e1 : (vm m).1 (1, z) = _ := hz1; have e2 : vH (1, z) = _ := hz2
        rw [hsub, Pi.sub_apply, e1, e2]
  have hi2 : Tendsto (fun m => ∫ z, (comp2 ((vm m).1 - vH) z) ^ 2 ∂μw D) atTop (𝓝 0) :=
    (compSeq_intg_tend D hm_d hσ_d hlim'_m hlim'_abs hσ'_t hmeas0_w hmeas2_w hc2_i).congr
      fun m => integral_congr_ae <| by
        filter_upwards [ae_of_ae_map_prodMk 2 (ae_mono (μtot_le2 D) (Lp.coeFn_sub (vm m).1 vH)),
          hvm_2 m, hv_ae2] with z hsub hz1 hz2
        change _ = (((vm m).1 - vH) (2, z)) ^ 2
        have e1 : (vm m).1 (2, z) = _ := hz1; have e2 : vH (2, z) = _ := hz2
        rw [hsub, Pi.sub_apply, e1, e2]
  have hsq_t : Tendsto (fun m => ‖(vm m).1 - vH‖ ^ 2) atTop (𝓝 0) :=
    (by simpa using (hi0.add hi1).add hi2 :
      Tendsto (fun m => (∫ z, (comp0 ((vm m).1 - vH) z) ^ 2 ∂μχ D) +
        (∫ z, (comp1 ((vm m).1 - vH) z) ^ 2 ∂μw D) +
        (∫ z, (comp2 ((vm m).1 - vH) z) ^ 2 ∂μw D)) atTop (𝓝 0)).congr
      fun m => (hspace_norm_sq _).symm
  have hvm_tend : Tendsto (fun m => (vm m).1) atTop (𝓝 vH) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_t
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun m => Real.sqrt_sq (norm_nonneg ((vm m).1 - vH))
  have hv_mem : vH ∈ XSub hΩ D :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hvm_tend
      (Filter.Eventually.of_forall fun m => (vm m).2)
  refine ⟨⟨vH, hv_mem⟩, hv_norm, hv_ae0, hv_ae1, hv_ae2, fun i => ?_⟩
  have hvm_sub : Tendsto vm atTop (𝓝 (⟨vH, hv_mem⟩ : XSub hΩ D)) :=
    tendsto_subtype_rng.mpr hvm_tend
  have hl := ((evalCLM hΩ D i).continuous.tendsto _).comp hvm_sub
  exact tendsto_nhds_unique (hl.congr fun m => hvm_ev m i) (hσ_t (evalCLM hΩ D i u))

lemma exists_posPartX {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (u : XSub hΩ D) :
    ∃ v : XSub hΩ D, ‖v‖ ≤ ‖u‖ ∧
      (comp0 v.1 =ᵐ[μχ D] fun z => max (comp0 u.1 z) 0) ∧
      (∀ i : Fin D.N, evalCLM hΩ D i v = max (evalCLM hΩ D i u) 0) := by
  have hm1 : Measurable (fun t : ℝ => max t 0) := measurable_id.max measurable_const
  have hm2 : Measurable posInd :=
    Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)
  obtain ⟨v, hvn, hv0, _, _, hvev⟩ := compSeqX hΩ D
    (σ := fun m => smoothPos (1 / ((m : ℝ) + 1))) (σ_lim := fun t => max t 0) (σ'_lim := posInd)
    (fun m => smoothPos_contDiff (by positivity))
    (fun m => smoothPos_zero (by positivity))
    (fun m t => smoothPos_deriv_mem (by positivity) t)
    smoothPos_tendsto smoothPos_deriv_tendsto hm1 hm2 u
  exact ⟨v, hvn, hv0, hvev⟩

lemma exists_minOneX {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (u : XSub hΩ D) :
    ∃ v : XSub hΩ D, ‖v‖ ≤ ‖u‖ ∧
      (comp0 v.1 =ᵐ[μχ D] fun z => min (comp0 u.1 z) 1) ∧
      (∀ i : Fin D.N, evalCLM hΩ D i v = min (evalCLM hΩ D i u) 1) := by
  have hm1 : Measurable (fun t : ℝ => min t 1) := measurable_id.min measurable_const
  have hm2 : Measurable (fun t : ℝ => 1 - posInd (t - 1)) :=
    measurable_const.sub ((Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)).comp
      (measurable_id.sub measurable_const))
  obtain ⟨v, hvn, hv0, _, _, hvev⟩ := compSeqX hΩ D
    (σ := fun m => smoothMinOne (1 / ((m : ℝ) + 1))) (σ_lim := fun t => min t 1)
    (σ'_lim := fun t => 1 - posInd (t - 1))
    (fun m => smoothMinOne_contDiff (by positivity))
    (fun m => smoothMinOne_zero _)
    (fun m t => smoothMinOne_deriv_mem (by positivity) t)
    smoothMinOne_tendsto smoothMinOne_deriv_tendsto hm1 hm2 u
  exact ⟨v, hvn, hv0, hvev⟩

/-! ### Off-diagonal nonpositivity of `L`, nonnegativity of `V_i`, `∑ V_i ≤ 1`, and `G ≥ 0` -/

lemma Lmat_offDiag_nonpos {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {i j : Fin D.N} (hij : i ≠ j) : Lmat hΩ D i j ≤ 0 := by
  have hbound : ∀ ε : ℝ, 0 < ε → 2 * Lmat hΩ D i j ≤ ε * ‖Vvec hΩ D j‖ ^ 2 := by
    intro ε hε
    obtain ⟨U, hUn, _, hUev⟩ := exists_posPartX hΩ D (Vvec hΩ D i - ε • Vvec hΩ D j)
    have hU_ev : ∀ k : Fin D.N, evalCLM hΩ D k U = if i = k then 1 else 0 := fun k => by
      rw [hUev k, map_sub, map_smul, smul_eq_mul, evalCLM_Vvec, evalCLM_Vvec]
      by_cases hik : i = k
      · subst hik; simp [hij.symm]
      · by_cases hjk : j = k
        · subst hjk; simp [hik, hε.le]
        · simp [hik, hjk]
    have hle1 : ‖Vvec hΩ D i‖ ≤ ‖U‖ := (Vvec_norm_le hΩ D i hU_ev).1
    have hsq : ‖Vvec hΩ D i‖ ^ 2 ≤ ‖Vvec hΩ D i - ε • Vvec hΩ D j‖ ^ 2 := by
      have h := hle1.trans hUn
      nlinarith [norm_nonneg (Vvec hΩ D i), norm_nonneg (Vvec hΩ D i - ε • Vvec hΩ D j)]
    have hsub : ‖Vvec hΩ D i - ε • Vvec hΩ D j‖ ^ 2 =
        ‖Vvec hΩ D i‖ ^ 2 - 2 * ε * Lmat hΩ D i j + ε ^ 2 * ‖Vvec hΩ D j‖ ^ 2 := by
      change ‖(Vvec hΩ D i).1 - ε • (Vvec hΩ D j).1‖ ^ 2 =
        ‖(Vvec hΩ D i).1‖ ^ 2 - 2 * ε * Lmat hΩ D i j + ε ^ 2 * ‖(Vvec hΩ D j).1‖ ^ 2
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hε.le]
      have hvv := inner_Vvec_Vvec hΩ D i j
      change @inner ℝ (HSpace D) _ (Vvec hΩ D i).1 (Vvec hΩ D j).1 = Lmat hΩ D i j at hvv
      rw [hvv]; ring
    rw [hsub] at hsq; nlinarith
  by_contra hpos; push Not at hpos
  let ε : ℝ := Lmat hΩ D i j / (‖Vvec hΩ D j‖ ^ 2 + 1)
  have hε : 0 < ε := div_pos hpos (by positivity)
  have hb := hbound ε hε
  have : ε * ‖Vvec hΩ D j‖ ^ 2 < Lmat hΩ D i j := by
    dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  linarith

lemma Vvec_comp0_nonneg {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (i : Fin D.N) :
    ∀ᵐ z ∂μχ D, 0 ≤ comp0 (Vvec hΩ D i).1 z := by
  obtain ⟨U, hUn, hU0, hUev⟩ := exists_posPartX hΩ D (Vvec hΩ D i)
  have hU_ev : ∀ k : Fin D.N, evalCLM hΩ D k U = if i = k then 1 else 0 := fun k => by
    rw [hUev k, evalCLM_Vvec]; split_ifs <;> simp
  have hpyth := (Vvec_norm_le hΩ D i hU_ev).2
  have heq : U = Vvec hΩ D i := by
    have h0 : ‖U - Vvec hΩ D i‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖U - Vvec hΩ D i‖, norm_nonneg U, norm_nonneg (Vvec hΩ D i)]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (U - Vvec hΩ D i)]))
  rw [heq] at hU0
  exact hU0.mono fun z hz => by rw [hz]; exact le_max_right _ _

lemma sum_Vvec_comp0_le_one {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) :
    ∀ᵐ z ∂μχ D, comp0 (∑ j : Fin D.N, Vvec hΩ D j).1 z ≤ 1 := by
  let S : XSub hΩ D := ∑ j : Fin D.N, Vvec hΩ D j
  have hS_ev : ∀ k : Fin D.N, evalCLM hΩ D k S = 1 := fun k => by
    simp [S, map_sum, evalCLM_Vvec]
  obtain ⟨U, hUn, hU0, hUev⟩ := exists_minOneX hΩ D S
  have hU_ev : ∀ k : Fin D.N, evalCLM hΩ D k U = 1 := fun k => by
    rw [hUev k, hS_ev k]; simp
  have horth : @inner ℝ (HSpace D) _ S.1 (U - S).1 = 0 := by
    have hS1 : S.1 = ∑ j : Fin D.N, (Vvec hΩ D j).1 := map_sum (XSub hΩ D).subtype _ _
    rw [hS1, sum_inner]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hvv := inner_Vvec hΩ D j (U - S)
    change @inner ℝ (HSpace D) _ (Vvec hΩ D j).1 (U - S).1 = _ at hvv
    rw [hvv]
    exact Finset.sum_eq_zero fun k _ => by simp [map_sub, hU_ev k, hS_ev k]
  have hpyth : ‖U‖ ^ 2 = ‖S‖ ^ 2 + ‖U - S‖ ^ 2 := by
    change ‖U.1‖ ^ 2 = ‖S.1‖ ^ 2 + ‖(U - S).1‖ ^ 2
    have h1 : U.1 = S.1 + (U - S).1 := by change U.1 = S.1 + (U.1 - S.1); abel
    conv_lhs => rw [h1]
    rw [norm_add_sq_real, horth]; ring
  have heq : U = S := by
    have h0 : ‖U - S‖ ^ 2 = 0 := by nlinarith [hUn, norm_nonneg U, norm_nonneg S, sq_nonneg ‖U - S‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (U - S)]))
  rw [heq] at hU0
  exact hU0.mono fun z hz => by rw [hz]; exact min_le_right _ _

lemma Gmat_nonneg {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (i j : Fin D.N) :
    0 ≤ Gmat hΩ D i j := by
  have hdet : IsUnit (Lmat hΩ D).det := isUnit_iff_ne_zero.mpr (Lmat_posDef hΩ D).det_pos.ne'
  have hGeq : Gmat hΩ D = (Lmat hΩ D)⁻¹ := by
    calc Gmat hΩ D = (Lmat hΩ D)⁻¹ * (Lmat hΩ D * Gmat hΩ D) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (Lmat hΩ D)⁻¹ := by rw [Lmat_mul_Gmat hΩ D, Matrix.mul_one]
  rw [hGeq]
  exact GeoFreeBdy.BlockElim.inv_nonneg_of_posDef_offDiag_nonpos (Lmat hΩ D)
    (Lmat_posDef hΩ D) (fun _ _ h => Lmat_offDiag_nonpos hΩ D h) i j

end GeoFreeBdy.WeightedX
