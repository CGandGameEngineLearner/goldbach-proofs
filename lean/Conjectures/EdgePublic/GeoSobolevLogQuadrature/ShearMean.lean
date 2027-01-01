import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllBridge
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.SpecPlanar

noncomputable section
namespace GSQ
open MeasureTheory Finset Filter
open scoped ENNReal

variable {R W T : ℝ} {η : ℂ} {f : ℂ → ℝ} {n : ℕ}

def planeMass (R : ℝ) : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal (rho R z))

lemma planeMass_finite (hR : 0 < R) : IsFiniteMeasure (planeMass R) :=
  isFiniteMeasure_withDensity_ofReal (Green.rho_int hR).hasFiniteIntegral

lemma planeMass_eval (R : ℝ) (F : ℂ → ℝ) :
    (∫ z, F z ∂planeMass R) = ∫ z, F z * rho R z := by
  rw [planeMass,integral_withDensity_eq_integral_toReal_smul
    (Green.contRho R).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (rho_pos R z).le,smul_eq_mul,mul_comm]

lemma nu_planeMass (x : Fin n → ℂ) (R : ℝ) (F : ℂ → ℝ) :
    nu x R F = (∑ i, F (x i)) - ∫ z, F z ∂planeMass R := by
  rw [nu,planeMass_eval]

lemma nu_move_int {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    (hR : 0 < R) (x : Fin n → ℂ) (F : ℂ → Z → ℝ) (hp : ∀ p, Integrable (F p) μ)
    (hi : Integrable (Function.uncurry F) ((planeMass R).prod μ)) :
    Integrable (fun z => nu x R (fun p => F p z)) μ := by
  let _ := planeMass_finite hR
  simp only [nu_planeMass]
  exact (integrable_finsetSum _ (fun i _ => hp (x i))).sub hi.integral_prod_right

lemma nu_move_swap {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    (hR : 0 < R) (x : Fin n → ℂ) (F : ℂ → Z → ℝ) (hp : ∀ p, Integrable (F p) μ)
    (hi : Integrable (Function.uncurry F) ((planeMass R).prod μ)) :
    nu x R (fun p => ∫ z, F p z ∂μ) = ∫ z, nu x R (fun p => F p z) ∂μ := by
  let _ := planeMass_finite hR
  have h (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (F (x i)) μ := hp (x i)
  have hm : Integrable (fun z => ∫ p, F p z ∂planeMass R) μ := hi.integral_prod_right
  simp only [nu_planeMass]
  rw [integral_sub (integrable_finsetSum _ h) hm, integral_finsetSum _ h,
    integral_integral_swap hi]

lemma ellTest_row_int (he : ‖η‖ ≤ 1/4) (hW : 0 < W) (hT : 0 < T)
    (hR : 0 < R) (hf : Continuous f) (hs : HasCompactSupport f) (p : ℂ) :
    Integrable (Function.uncurry fun q z => ellTest η W T f p q z)
      ((planeMass R).prod ellMeasure) := by
  let _ := planeMass_finite hR
  exact ellTest_prod (μ := planeMass R) (p := fun _ => p) (q := id) he hW hT hf hs measurable_const measurable_id

lemma ellTest_iterated_int (he : ‖η‖ ≤ 1/4) (hW : 0 < W) (hT : 0 < T)
    (hR : 0 < R) (hf : Continuous f) (hs : HasCompactSupport f) (x : Fin n → ℂ) :
    Integrable (Function.uncurry fun p z => nu x R (fun q => ellTest η W T f p q z))
      ((planeMass R).prod ellMeasure) := by
  let _ := planeMass_finite hR
  let _ := ellMeasure_sFinite
  let F (q : ℂ) (u : ℂ × ℂ × ℝ) := ellTest η W T f u.1 q u.2
  have hp (q : ℂ) : Integrable (F q) ((planeMass R).prod ellMeasure) :=
    ellTest_prod (μ := planeMass R) (p := id) (q := fun _ => q) he hW hT hf hs measurable_id measurable_const
  have ha : Integrable (fun u : (ℂ × ℂ) × ℂ × ℝ => ellTest η W T f u.1.2 u.1.1 u.2)
      (((planeMass R).prod (planeMass R)).prod ellMeasure) :=
    ellTest_prod (μ := (planeMass R).prod (planeMass R)) (p := Prod.snd) (q := Prod.fst) he hW hT hf hs measurable_snd measurable_fst
  have hb : Integrable (Function.uncurry F) ((planeMass R).prod ((planeMass R).prod ellMeasure)) :=
    (measurePreserving_prodAssoc (planeMass R) (planeMass R) ellMeasure).symm.integrable_comp_of_integrable ha
  exact nu_move_int hR x F hp hb

lemma ellTest_nu_int (he : ‖η‖ ≤ 1/4) (hW : 0 < W) (hT : 0 < T)
    (hR : 0 < R) (hf : Continuous f) (hs : HasCompactSupport f) (x : Fin n → ℂ) (p : ℂ) :
    Integrable (fun z => nu x R (fun q => ellTest η W T f p q z)) ellMeasure := by
  let _ := ellMeasure_sFinite
  exact nu_move_int hR x (fun q z => ellTest η W T f p q z)
    (fun q => ellTest_int he hW p q T hf) (ellTest_row_int he hW hT hR hf hs p)

def meanLoss (x : Fin n → ℂ) (R : ℝ) (η : ℂ) (W T : ℝ) (f : ℂ → ℝ) (z : ℂ × ℝ) :=
  f (ellA η z.1 / T) * pairVal x R (ellDelta η W (ellA η z.1) z.2)

lemma meanLoss_eq (x : Fin n → ℂ) (R : ℝ) (η : ℂ) (W T : ℝ) (f : ℂ → ℝ) (z : ℂ × ℝ) :
    meanLoss x R η W T f z =
      nu x R (fun p => nu x R (fun q => ellTest η W T f p q z)) := by
  simp only [meanLoss,pairVal,ellTest,Green.nu_const_mul]

lemma meanLoss_int (he : ‖η‖ ≤ 1/4) (hW : 0 < W) (hT : 0 < T)
    (hR : 0 < R) (hf : Continuous f) (hs : HasCompactSupport f) (x : Fin n → ℂ) :
    Integrable (meanLoss x R η W T f) ellMeasure := by
  let _ := ellMeasure_sFinite
  simp_rw [show meanLoss x R η W T f = _ from funext (meanLoss_eq x R η W T f)]
  exact nu_move_int hR x (fun p z => nu x R (fun q => ellTest η W T f p q z))
    (ellTest_nu_int he hW hT hR hf hs x) (ellTest_iterated_int he hW hT hR hf hs x)

lemma meanLoss_formula (he : ‖η‖ ≤ 1/4) (hW : 0 < W) (hT : 0 < T)
    (hR : 0 < R) (hf : Continuous f) (hs : HasCompactSupport f) (x : Fin n → ℂ) :
    pairVal x R (ellPair η W T f) = (W^2)⁻¹ * ∫ z, meanLoss x R η W T f z ∂ellMeasure := by
  let _ := ellMeasure_sFinite
  have hr (p : ℂ) := nu_move_swap hR x (fun q z => ellTest η W T f p q z)
    (fun q => ellTest_int he hW p q T hf) (ellTest_row_int he hW hT hR hf hs p)
  have hx := nu_move_swap hR x (fun p z => nu x R (fun q => ellTest η W T f p q z))
    (ellTest_nu_int he hW hT hR hf hs x) (ellTest_iterated_int he hW hT hR hf hs x)
  rw [← ellPair_val x he hW hT hR hf hs]
  simp only [pairVal,Green.nu_const_mul,hr,hx,meanLoss_eq]

def Competition : Prop :=
  ∀ D C : ℝ, 0 < D → 0 < C → ∃ M : ℝ, 0 < M ∧
    ∀ {n : ℕ} (x : Fin n → ℂ) (R : ℝ), PlanarData x R 64 D C →
    ∀ W : ℝ, 1 ≤ W → W ≤ R/8 → ∀ η y : ℂ, ‖η‖ ≤ 1/4 → ‖y‖ ≤ R →
    ∀ l ∈ Set.Icc (0:ℝ) 1, -(M*W^5/R) ≤ pairVal x R (ellDelta η W y l)

open Metric Set

lemma compact4 (h : ∀ u, 4 < ‖u‖ → f u = 0) : HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) 4)
  intro u hu
  exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun e => hu (h u e))

lemma bound4 (hc : Continuous f) (hs : ∀ u, 4 < ‖u‖ → f u = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ u, |f u| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 4).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 1, by positivity, fun u => ?_⟩
  rcases lt_or_ge 4 ‖u‖ with h|h
  · rw [hs u h, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)
  · exact (Real.norm_eq_abs _).ge.trans
      ((hB u (mem_closedBall_zero_iff.mpr h)).trans (le_max_left _ _))

lemma ell_interval : ∀ᵐ z ∂ellMeasure, z.2 ∈ Icc (0:ℝ) 1 := by
  unfold ellMeasure
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).mpr
  exact Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Icc

def centerCost (T K : ℝ) (z : ℂ) := (ball (0:ℂ) (6*T)).indicator (fun _ => K) z

lemma centerCost_int (T K : ℝ) : Integrable (fun z => centerCost T K z.1) ellMeasure := by
  have hh : Integrable (centerCost T K) :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  exact hh.comp_fst (volume.restrict (Icc (0:ℝ) 1))

lemma centerCost_value (hT : 0 < T) (K : ℝ) :
    (∫ z, centerCost T K z.1 ∂ellMeasure) = (6*T)^2 * Real.pi * K := by
  rw [ellMeasure,integral_fun_fst (centerCost T K)]
  have he : (volume.restrict (Icc (0:ℝ) 1)).real univ = 1 := by
    simp [Measure.real,Real.volume_Icc]
  rw [he,one_smul]
  unfold centerCost
  rw [integral_indicator measurableSet_ball,setIntegral_const,complex_ball _ (by positivity),
    smul_eq_mul]

lemma meanLoss_lower {D C M B : ℝ} {x : Fin n → ℂ} (hx : PlanarData x R 64 D C)
    (he : ‖η‖ ≤ 1/4) (hW : 1 ≤ W) (hWT : W ≤ T) (hT : T ≤ R/8)
    (hf : Continuous f) (hs : ∀ u, 4 < ‖u‖ → f u = 0) (hpos : ∀ u, 0 ≤ f u)
    (hB : 0 < B) (hb : ∀ u, |f u| ≤ B) (hM : 0 < M)
    (h : ∀ y : ℂ, ‖y‖ ≤ R → ∀ l ∈ Icc (0:ℝ) 1,
      -(M*W^5/R) ≤ pairVal x R (ellDelta η W y l)) :
    (6*T)^2 * Real.pi * (-(B*(M*W^5/R))) ≤ ∫ z, meanLoss x R η W T f z ∂ellMeasure := by
  have hR := hx.hR
  have hw := zero_lt_one.trans_le hW
  have ht := hw.trans_le hWT
  rw [← centerCost_value ht]
  apply integral_mono_ae (centerCost_int _ _) (meanLoss_int he hw ht hR hf (compact4 hs) x)
  filter_upwards [ell_interval] with z hz
  let y := ellA η z.1
  change centerCost T _ z.1 ≤ f (y / T) * pairVal x R (ellDelta η W y z.2)
  have htr : ‖y/T‖ = ‖y‖/T := by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  by_cases hm : 4*T < ‖y‖
  · rw [hs _ (by rw [htr]; exact (lt_div_iff₀ ht).mpr hm),zero_mul]
    unfold centerCost
    exact indicator_nonpos (fun _ _ => neg_nonpos.mpr (by positivity)) _
  have hz' : z.1 ∈ ball (0:ℂ) (6*T) := by
    rw [mem_ball_zero_iff]
    have ho : 3/4 * ‖z.1‖ ≤ ‖y‖ := ellA_norm_ge he _
    linarith
  rw [centerCost,indicator_of_mem hz']
  calc
    _ = B * (-(M*W^5/R)) := (mul_neg _ _).symm
    _ ≤ f (y/T) * (-(M*W^5/R)) :=
      mul_le_mul_of_nonpos_right ((le_abs_self _).trans (hb _)) (neg_nonpos.mpr (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_left (h y (by linarith) _ hz) (hpos _)

lemma comparison_lower (hc : Competition) {D C : ℝ} (hD : 0 < D) (hC : 0 < C)
    (hf : Continuous f) (hs : ∀ u, 4 < ‖u‖ → f u = 0) (hf0 : ∀ u, 0 ≤ f u) :
    ∃ P : ℝ, 0 < P ∧ ∀ {n : ℕ} (x : Fin n → ℂ) (R : ℝ), PlanarData x R 64 D C →
      ∀ L : ℝ, 1 ≤ L → L^16 ≤ R/8 → ∀ η : ℂ, ‖η‖ ≤ 1/4 →
        -(P*(L^16)^2/L^2) ≤ pairVal x R (ellPair η (L^4) (L^16) f) := by
  obtain ⟨M,hM,h⟩ := hc D C hD hC
  obtain ⟨B,hB,hb⟩ := bound4 hf hs
  refine ⟨36*Real.pi*B*M, by positivity, ?_⟩
  intro n x R hx L hL ht η he
  have hp := zero_lt_one.trans_le hL
  have hR := hx.hR
  have hw := pow_le_pow_right₀ hL (show 4 ≤ (16:ℕ) by norm_num)
  have hW := one_le_pow₀ hL (n := 4)
  have hv := meanLoss_lower hx he hW hw ht hf hs hf0 hB hb hM
    (h x R hx _ hW (hw.trans ht) η · he)
  rw [meanLoss_formula he (by positivity) (by positivity) hR hf (compact4 hs)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ ((L^4)^2)⁻¹))
  have h14 : L^14 ≤ R := (pow_le_pow_right₀ hL (show 14 ≤ (16:ℕ) by norm_num)).trans
    (by linarith)
  calc
    _ ≤ -(36*Real.pi*B*M*(L^16)^2/L^2 * (L^14/R)) :=
      neg_le_neg (mul_le_of_le_one_right (by positivity) ((div_le_one hR).mpr h14))
    _ = _ := by
      field_simp
      ring

end GSQ
