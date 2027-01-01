import Mathlib
import Conjectures.EdgePublic.TothCenteredSpectralDensity
import Conjectures.EdgePublic.TothAdditiveCorrelation
import Conjectures.EdgePublic.TothSpectralMultiplicity
import Conjectures.EdgePublic.TothPdInfiniteMultiplicityUnitaryModel.Part1

noncomputable section

open MeasureTheory Filter Topology Polynomial
open scoped Classical BigOperators RealInnerProductSpace

namespace TothUnitaryModel

lemma setIntegral_eq_of_subset_zero {s t : Set ℝ} {f : ℝ → ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hsub : s ⊆ t)
    (hz : ∀ x ∈ t, x ∉ s → f x = 0) :
    ∫ x in t, f x = ∫ x in s, f x := by
  have heq : ∫ x in t, s.indicator f x = ∫ x in t, f x :=
    setIntegral_congr_fun ht fun x hx => by
      by_cases hxs : x ∈ s
      · exact Set.indicator_of_mem hxs f
      · rw [Set.indicator_of_notMem hxs, hz x hx hxs]
  rw [← heq, integral_indicator hs, Measure.restrict_restrict hs, Set.inter_eq_left.mpr hsub]

lemma integrable_tsum_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hfm : ∀ k, Measurable (f k))
    (hf_fin : ∑' k : ℕ, ∫⁻ x, ‖f k x‖ₑ ∂μ ≠ ⊤) :
    Integrable (fun x => ∑' k : ℕ, f k x) μ := by
  have htsum_ne : ∫⁻ x, ∑' k : ℕ, ‖f k x‖ₑ ∂μ ≠ ⊤ := by
    rwa [lintegral_tsum fun k => (hfm k).eNorm.aemeasurable]
  have hmeas_sum : Measurable (fun x => ∑' k : ℕ, ‖f k x‖ₑ) := by
    rw [show (fun x => ∑' k : ℕ, ‖f k x‖ₑ) = fun x => ⨆ s : Finset ℕ, ∑ k ∈ s, ‖f k x‖ₑ from
      funext fun x => ENNReal.tsum_eq_iSup_sum]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun k _ => (hfm k).eNorm
  have hae_fin : ∀ᵐ x ∂μ, ∑' k : ℕ, ‖f k x‖ₑ < ⊤ := ae_lt_top hmeas_sum htsum_ne
  have hsumm_ae : ∀ᵐ x ∂μ, Summable (fun k : ℕ => ‖f k x‖) :=
    hae_fin.mono fun x hx =>
      (ENNReal.summable_toReal hx.ne).congr fun k => by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]
  have hae_lim : ∀ᵐ x ∂μ, Tendsto (fun n => ∑ k ∈ Finset.range n, f k x) atTop (𝓝 (∑' k : ℕ, f k x)) :=
    hsumm_ae.mono fun x hx => (Summable.of_norm hx).hasSum.tendsto_sum_nat
  have haesm : AEStronglyMeasurable (fun x => ∑' k : ℕ, f k x) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (Finset.measurable_sum (Finset.range n) fun k _ => hfm k).aestronglyMeasurable)
      hae_lim
  refine ⟨haesm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (lintegral_mono_ae ((hae_fin.and hsumm_ae).mono fun x ⟨hx, hxs⟩ => ?_)) htsum_ne.lt_top
  calc ‖∑' k : ℕ, f k x‖ₑ
      = ENNReal.ofReal ‖∑' k : ℕ, f k x‖ := Real.eNorm_eq_ofReal_abs _
    _ ≤ ENNReal.ofReal (∑' k : ℕ, ‖f k x‖) := ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hxs)
    _ = ∑' k : ℕ, ENNReal.ofReal ‖f k x‖ := ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hxs
    _ = ∑' k : ℕ, ‖f k x‖ₑ := tsum_congr fun k => (Real.eNorm_eq_ofReal_abs _).symm

lemma opNorm_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) {C : ℝ} (hC : 0 ≤ C) (hT : ‖T‖ ≤ C) (n : ℕ) (x : E) :
    ‖(T ^ n) x‖ ≤ C ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ']
    calc ‖T ((T ^ n) x)‖ ≤ ‖T‖ * ‖(T ^ n) x‖ := T.le_opNorm _
      _ ≤ C * (C ^ n * ‖x‖) := mul_le_mul hT ih (norm_nonneg _) hC
      _ = (C * C ^ n) * ‖x‖ := by ring

lemma cyclic_semigroup_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →L[ℝ] H} (hAsymm : ∀ x y : H, ⟪x, A y⟫ = ⟪A x, y⟫)
    (cs : ℕ → CyclicStep A)
    (horth : ∀ j k : ℕ, j ≠ k → ∀ ψ₁ ψ₂, ⟪(cs j).E ψ₁, (cs k).E ψ₂⟫ = 0)
    (htot : ∀ x : H, (∀ k ψ, ⟪x, (cs k).E ψ⟫ = 0) → x = 0)
    (x y : H) (t : ℝ) (ht : 0 ≤ t) :
    HasSum (fun k => ∫ s in posSupp (cs k).w,
        Real.exp (-t * s) * (cyclicProj (cs k) x : ℝ → ℝ) s * (cyclicProj (cs k) y : ℝ → ℝ) s)
      (∑' n : ℕ, (-t) ^ n / (n.factorial : ℝ) * ⟪x, (A ^ n) y⟫) := by
  have hA_bd : ∀ z : H, ‖A z‖ ≤ 2 * ‖z‖ := by
    intro z
    have hp := (cyclic_bessel_and_parseval cs horth htot (A z)).2.1
    have hzx := (cyclic_bessel_and_parseval cs horth htot z).2.1
    have hle : ∑' k, ‖cyclicProj (cs k) (A z)‖ ^ 2 ≤ 4 * ∑' k, ‖cyclicProj (cs k) z‖ ^ 2 := by
      have hs1 := (cyclic_bessel_and_parseval cs horth htot (A z)).1
      have hs2 := (cyclic_bessel_and_parseval cs horth htot z).1
      rw [← tsum_mul_left]
      refine hs1.tsum_le_tsum (fun k => ?_) (hs2.mul_left 4)
      rw [cyclicProj_intertwine hAsymm (cs k) z]
      have hmn := (mulSLin (volume.restrict (posSupp (cs k).w)) (restrict_posSupp_compl (cs k).hw_m)).le_opNorm (cyclicProj (cs k) z)
      have hop : ‖mulSLin (volume.restrict (posSupp (cs k).w)) (restrict_posSupp_compl (cs k).hw_m)‖ ≤ 2 :=
        LinearMap.mkContinuous_norm_le _ (by norm_num) _
      have h1 : ‖mulSLin (volume.restrict (posSupp (cs k).w)) (restrict_posSupp_compl (cs k).hw_m) (cyclicProj (cs k) z)‖ ≤
          2 * ‖cyclicProj (cs k) z‖ := hmn.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
      nlinarith [norm_nonneg (mulSLin (volume.restrict (posSupp (cs k).w)) (restrict_posSupp_compl (cs k).hw_m) (cyclicProj (cs k) z)),
        norm_nonneg (cyclicProj (cs k) z)]
    nlinarith [norm_nonneg (A z), norm_nonneg z]
  have hnorm_A : ‖A‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound A (by norm_num) hA_bd
  have hsum_term : Summable (fun n : ℕ => ((-t) ^ n / (n.factorial : ℝ)) • ((A ^ n) y)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => (2 * t) ^ n / (n.factorial : ℝ) * ‖y‖)
      ((Real.summable_pow_div_factorial (2 * t)).mul_right ‖y‖) fun n => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg ht,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ))]
    have hpow : ‖(A ^ n) y‖ ≤ (2 : ℝ) ^ n * ‖y‖ := opNorm_pow_le A (by norm_num) hnorm_A n y
    calc t ^ n / (n.factorial : ℝ) * ‖(A ^ n) y‖
        ≤ t ^ n / (n.factorial : ℝ) * ((2 : ℝ) ^ n * ‖y‖) := by gcongr
      _ = (2 * t) ^ n / (n.factorial : ℝ) * ‖y‖ := by rw [mul_pow]; ring
  set w : H := ∑' n : ℕ, ((-t) ^ n / (n.factorial : ℝ)) • ((A ^ n) y) with hw_def
  have hinner_w : ⟪x, w⟫ = ∑' n : ℕ, (-t) ^ n / (n.factorial : ℝ) * ⟪x, (A ^ n) y⟫ := by
    have hm : HasSum (fun n => ⟪x, ((-t) ^ n / (n.factorial : ℝ)) • (A ^ n) y⟫) ⟪x, w⟫ := by
      have h0 := hsum_term.hasSum.map (innerSL ℝ x) (innerSL ℝ x).continuous
      have heq_s : (innerSL ℝ x) (∑' n : ℕ, ((-t) ^ n / (n.factorial : ℝ)) • (A ^ n) y) = ⟪x, w⟫ := rfl
      simpa only [Function.comp_def, innerSL_apply_apply, heq_s] using h0
    have heq : (fun n => ⟪x, ((-t) ^ n / (n.factorial : ℝ)) • (A ^ n) y⟫) =
        fun n => (-t) ^ n / (n.factorial : ℝ) * ⟪x, (A ^ n) y⟫ := by
      funext n; rw [inner_smul_right]
    rw [heq] at hm
    exact hm.tsum_eq.symm
  rw [← hinner_w]
  refine (cyclic_parseval_inner cs horth htot x w).congr_fun fun k => ?_
  have hproj_w : cyclicProj (cs k) w =
      ∑' n : ℕ, ((-t) ^ n / (n.factorial : ℝ)) •
        ((mulSLin (volume.restrict (posSupp (cs k).w)) (restrict_posSupp_compl (cs k).hw_m) ^ n) (cyclicProj (cs k) y)) := by
    have hm : HasSum (fun n => cyclicProj (cs k) (((-t) ^ n / (n.factorial : ℝ)) • (A ^ n) y)) (cyclicProj (cs k) w) := by
      have h0 := hsum_term.hasSum.map (cyclicProj (cs k)) (cyclicProj (cs k)).continuous
      simpa only [Function.comp_def, ← hw_def] using h0
    have hpow : ∀ n : ℕ, cyclicProj (cs k) ((A ^ n) y) =
        (mulSLin (volume.restrict (posSupp (cs k).w)) (restrict_posSupp_compl (cs k).hw_m) ^ n) (cyclicProj (cs k) y) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ']
        change cyclicProj (cs k) (A ((A ^ n) y)) = _
        rw [cyclicProj_intertwine hAsymm (cs k), ih]; rfl
    have hconv : (fun n => cyclicProj (cs k) (((-t) ^ n / (n.factorial : ℝ)) • (A ^ n) y)) =
        fun n => ((-t) ^ n / (n.factorial : ℝ)) •
          ((mulSLin (volume.restrict (posSupp (cs k).w)) (restrict_posSupp_compl (cs k).hw_m) ^ n) (cyclicProj (cs k) y)) := by
      funext n; rw [map_smul, hpow]
    rw [hconv] at hm
    exact hm.tsum_eq.symm
  have hmul_pow : ∀ n : ℕ,
      (((mulSLin (volume.restrict (posSupp (cs k).w)) (restrict_posSupp_compl (cs k).hw_m) ^ n) (cyclicProj (cs k) y) :
        Lp ℝ 2 _) : ℝ → ℝ) =ᵐ[volume.restrict (posSupp (cs k).w)]
      fun s => s ^ n * (cyclicProj (cs k) y : ℝ → ℝ) s := by
    intro n
    induction n with
    | zero => exact Eventually.of_forall fun s => by simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      filter_upwards [mulSLin_coeFn (volume.restrict (posSupp (cs k).w)) (restrict_posSupp_compl (cs k).hw_m) _, ih] with s h1 h2
      rw [h1, h2, pow_succ']; ring
  have hexp_mem : MemLp (fun s => Real.exp (-t * s) * (cyclicProj (cs k) y : ℝ → ℝ) s) 2
      (volume.restrict (posSupp (cs k).w)) := by
    refine MemLp.mono' (Lp.memLp (cyclicProj (cs k) y)).norm
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (cyclicProj (cs k) y))) ?_
    filter_upwards [ae_restrict_mem (measurableSet_posSupp (cs k).hw_m)] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
    have hle1 : Real.exp (-t * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1.1])
    nlinarith [abs_nonneg ((cyclicProj (cs k) y : ℝ → ℝ) s)]
  have hproj_eq : cyclicProj (cs k) w = hexp_mem.toLp _ := by
    rw [hproj_w]
    let M := mulSLin (volume.restrict (posSupp (cs k).w)) (restrict_posSupp_compl (cs k).hw_m)
    let term : ℕ → Lp ℝ 2 (volume.restrict (posSupp (cs k).w)) :=
      fun n => ((-t) ^ n / (n.factorial : ℝ)) • ((M ^ n) (cyclicProj (cs k) y))
    have hnorm_sum : Summable (fun n : ℕ => ‖term n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        ((Real.summable_pow_div_factorial (2 * t)).mul_right ‖cyclicProj (cs k) y‖)
      dsimp only [term]
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg ht,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ))]
      have hop : ‖M‖ ≤ 2 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
      have hpow : ‖(M ^ n) (cyclicProj (cs k) y)‖ ≤ (2 : ℝ) ^ n * ‖cyclicProj (cs k) y‖ :=
        opNorm_pow_le M (by norm_num) hop n _
      calc t ^ n / (n.factorial : ℝ) * ‖(M ^ n) (cyclicProj (cs k) y)‖
          ≤ t ^ n / (n.factorial : ℝ) * (2 ^ n * ‖cyclicProj (cs k) y‖) := by gcongr
        _ = (2 * t) ^ n / (n.factorial : ℝ) * ‖cyclicProj (cs k) y‖ := by rw [mul_pow]; ring
    have hconv_L2 : HasSum term (hexp_mem.toLp _) := by
      rw [hasSum_iff_tendsto_nat_of_summable_norm hnorm_sum, Metric.tendsto_atTop]
      intro ε hε
      have htail_lim : Tendsto (fun N : ℕ => (∑' m : ℕ, (2 * t) ^ (m + N) / ((m + N).factorial : ℝ)) *
          ‖cyclicProj (cs k) y‖) atTop (𝓝 0) := by
        have h0 : Tendsto (fun N : ℕ => ∑' m : ℕ, (2 * t) ^ (m + N) / ((m + N).factorial : ℝ)) atTop (𝓝 0) :=
          tendsto_sum_nat_add (fun n => (2 * t) ^ n / (n.factorial : ℝ))
        simpa [zero_mul] using h0.mul_const ‖cyclicProj (cs k) y‖
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htail_lim) ε hε
      refine ⟨N₀, fun N hN => ?_⟩
      rw [dist_eq_norm]
      set R : ℝ := ∑' m : ℕ, (2 * t) ^ (m + N) / ((m + N).factorial : ℝ)
      have hR_nn : 0 ≤ R := tsum_nonneg fun m => by positivity
      have hdiff_ae : ((∑ n ∈ Finset.range N, term n - hexp_mem.toLp _ : Lp ℝ 2 _) : ℝ → ℝ) =ᵐ[volume.restrict (posSupp (cs k).w)]
          fun s => (∑ n ∈ Finset.range N, (-t * s) ^ n / (n.factorial : ℝ) - Real.exp (-t * s)) *
            (cyclicProj (cs k) y : ℝ → ℝ) s := by
        have hsum_ae : ∀ M' : ℕ, ((∑ n ∈ Finset.range M', term n : Lp ℝ 2 _) : ℝ → ℝ) =ᵐ[volume.restrict (posSupp (cs k).w)]
            fun s => (∑ n ∈ Finset.range M', (-t * s) ^ n / (n.factorial : ℝ)) * (cyclicProj (cs k) y : ℝ → ℝ) s := by
          intro M'
          induction M' with
          | zero =>
            filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (posSupp (cs k).w))] with s hs
            rw [Finset.sum_range_zero, Finset.sum_range_zero, zero_mul]
            exact hs
          | succ M' ih =>
            rw [Finset.sum_range_succ (f := term)]
            filter_upwards [Lp.coeFn_add (∑ n ∈ Finset.range M', term n) (term M'),
              ih, Lp.coeFn_smul ((-t) ^ M' / (M'.factorial : ℝ)) ((M ^ M') (cyclicProj (cs k) y)),
              hmul_pow M'] with s h1 h2 h3 h4
            rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4,
              Finset.sum_range_succ (f := fun n => (-t * s) ^ n / (n.factorial : ℝ)), mul_pow]
            ring
        filter_upwards [Lp.coeFn_sub (∑ n ∈ Finset.range N, term n) (hexp_mem.toLp _),
          hsum_ae N, hexp_mem.coeFn_toLp] with s h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]; ring
      have hbd : ‖∑ n ∈ Finset.range N, term n - hexp_mem.toLp _‖ ≤ R * ‖cyclicProj (cs k) y‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        have heq_le : eLpNorm ((∑ n ∈ Finset.range N, term n - hexp_mem.toLp _ : Lp ℝ 2 _) : ℝ → ℝ) 2
            (volume.restrict (posSupp (cs k).w)) ≤
            eLpNorm (fun s => R * (cyclicProj (cs k) y : ℝ → ℝ) s) 2 (volume.restrict (posSupp (cs k).w)) := by
          rw [eLpNorm_congr_ae hdiff_ae]
          refine eLpNorm_mono_ae (by fun_prop : AEStronglyMeasurable _ _) ?_
          filter_upwards [ae_restrict_mem (measurableSet_posSupp (cs k).hw_m)] with s hs
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hR_nn]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hexp_s : Real.exp (-t * s) = ∑' n : ℕ, (-t * s) ^ n / (n.factorial : ℝ) := by
            rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
          rw [hexp_s]
          have hsumm : Summable (fun n : ℕ => (-t * s) ^ n / (n.factorial : ℝ)) :=
            Real.summable_pow_div_factorial (-t * s)
          have htail : ∑ n ∈ Finset.range N, (-t * s) ^ n / (n.factorial : ℝ) -
              ∑' n : ℕ, (-t * s) ^ n / (n.factorial : ℝ) =
              -(∑' m : ℕ, (-t * s) ^ (m + N) / ((m + N).factorial : ℝ)) := by
            linarith [hsumm.sum_add_tsum_nat_add N]
          rw [htail, abs_neg, ← Real.norm_eq_abs]
          have hterm_le : ∀ m : ℕ,
              ‖(-t * s) ^ (m + N) / ((m + N).factorial : ℝ)‖ ≤
                (2 * t) ^ (m + N) / ((m + N).factorial : ℝ) := fun m => by
            rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_neg, abs_of_nonneg ht,
              abs_of_nonneg hs.1.1, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m + N).factorial : ℝ))]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact pow_le_pow_left₀ (mul_nonneg ht hs.1.1) (by nlinarith [hs.1.2]) _
          exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
            ((summable_nat_add_iff N).mpr (Real.summable_pow_div_factorial (2 * t))))).trans
            (((summable_nat_add_iff N).mpr (Real.summable_pow_div_factorial (-t * s)).norm).tsum_le_tsum
              hterm_le ((summable_nat_add_iff N).mpr (Real.summable_pow_div_factorial (2 * t))))
        have hsmul : eLpNorm (fun s => R * (cyclicProj (cs k) y : ℝ → ℝ) s) 2 (volume.restrict (posSupp (cs k).w)) =
            ENNReal.ofReal R * eLpNorm (cyclicProj (cs k) y : ℝ → ℝ) 2 (volume.restrict (posSupp (cs k).w)) := by
          rw [show (fun s => R * (cyclicProj (cs k) y : ℝ → ℝ) s) = R • (cyclicProj (cs k) y : ℝ → ℝ) from rfl,
            eLpNorm_const_smul, Real.eNorm_of_nonneg hR_nn]
        rw [hsmul] at heq_le
        have hne : ENNReal.ofReal R * eLpNorm (cyclicProj (cs k) y : ℝ → ℝ) 2
            (volume.restrict (posSupp (cs k).w)) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top (cyclicProj (cs k) y))
        simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR_nn] using ENNReal.toReal_mono hne heq_le
      have hR_lt := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hR_nn (norm_nonneg _))] at hR_lt
      exact lt_of_le_of_lt hbd hR_lt
    exact hconv_L2.tsum_eq
  rw [hproj_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hexp_mem.coeFn_toLp] with s hs
  simp only [RCLike.inner_apply, conj_trivial, hs]; ring

lemma ae_eq_zero_of_cont_integral_zero {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Icc (0 : ℝ) 2))
    (h : ∀ φ : C(Set.Icc (0 : ℝ) 2, ℝ), ∫ s : ℝ, (if hs : s ∈ Set.Icc (0 : ℝ) 2 then φ ⟨s, hs⟩ else 0) * f s ∂lam2 = 0) :
    f =ᵐ[lam2] 0 := by
  let g := hf_int.aestronglyMeasurable.mk f
  have hgm : Measurable g := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgae : f =ᵐ[lam2] g := hf_int.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g lam2 := hf_int.congr_fun_ae hgae
  have h1 : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Icc (0 : ℝ) 2 → ∫ s in A, g s = 0 := by
    intro A hA hAsub
    have hpos : ∫ s, A.indicator (fun _ => (1 : ℝ)) s * g s ∂lam2 = 0 := by
      have hind_m : Measurable (A.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hA
      have happrox : ∀ ε > 0, |∫ s, A.indicator (fun _ => (1 : ℝ)) s * g s ∂lam2| ≤ ε := by
        intro ε hε
        let μg : Measure ℝ := lam2.withDensity fun s => ENNReal.ofReal (|g s|)
        have hμ : μg Set.univ < ⊤ := by
          unfold μg
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          have hg := hg_int.hasFiniteIntegral
          simp only [HasFiniteIntegral, Real.norm_eq_abs, ← ofReal_norm] at hg
          exact hg
        haveI : IsFiniteMeasure μg := ⟨hμ⟩
        have hind_L1 : Integrable (A.indicator (fun _ => (1 : ℝ))) μg :=
          (integrable_const 1).mono' hind_m.aestronglyMeasurable (Eventually.of_forall fun s => by
            by_cases hs : s ∈ A <;> simp [hs])
        have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
        obtain ⟨φ, _, hφ_dist, hφ_cont, _⟩ :=
          (memLp_one_iff_integrable.mpr hind_L1).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε2
        let φC : C(Set.Icc (0 : ℝ) 2, ℝ) := ⟨fun s => φ s.1, hφ_cont.comp continuous_subtype_val⟩
        have hφ0 : ∫ s : ℝ, (if hs : s ∈ Set.Icc (0 : ℝ) 2 then φC ⟨s, hs⟩ else 0) * g s ∂lam2 = 0 :=
          (integral_congr_ae (hgae.symm.mono fun s hs => by rw [hs])).trans (h φC)
        have hdiff : ∫ s, A.indicator (fun _ => (1 : ℝ)) s * g s ∂lam2 =
            ∫ s, (A.indicator (fun _ => (1 : ℝ)) s - φ s) * g s ∂lam2 := by
          have heq : (fun s => (A.indicator (fun _ => (1 : ℝ)) s - φ s) * g s) =ᵐ[lam2]
              fun s => A.indicator (fun _ => (1 : ℝ)) s * g s -
                (if hs : s ∈ Set.Icc (0 : ℝ) 2 then φC ⟨s, hs⟩ else 0) * g s := by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            simp [φC, hs, sub_mul]
          rw [integral_congr_ae heq, integral_sub]
          · rw [hφ0, sub_zero]
          · exact hg_int.bdd_mul (c := 1) hind_m.aestronglyMeasurable (Eventually.of_forall fun s => by
              by_cases hs : s ∈ A <;> simp [hs])
          · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont.continuousOn
            refine hg_int.bdd_mul (c := M) ?_ ?_
            · exact hφ_cont.aestronglyMeasurable.congr (by
                filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; simp [φC, hs])
            · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
              simp only [hs, ↓reduceDIte, φC]
              exact hM s hs
        rw [hdiff]
        have hle1 : |∫ s, (A.indicator (fun _ => (1 : ℝ)) s - φ s) * g s ∂lam2| ≤
            ∫ s, |A.indicator (fun _ => (1 : ℝ)) s - φ s| * |g s| ∂lam2 := by
          simpa [Real.norm_eq_abs, abs_mul] using
            norm_integral_le_integral_norm (μ := lam2) (fun s => (A.indicator (fun _ => (1 : ℝ)) s - φ s) * g s)
        have hle2 : ∫ s, |A.indicator (fun _ => (1 : ℝ)) s - φ s| * |g s| ∂lam2 ≤ ε / 2 := by
          have hlin : ∫⁻ s, ENNReal.ofReal (|A.indicator (fun _ => (1 : ℝ)) s - φ s| * |g s|) ∂lam2 ≤
              ENNReal.ofReal (ε / 2) := by
            have h1 : ∫⁻ s, ‖((A.indicator fun _ => (1 : ℝ)) - φ) s‖ₑ ∂μg ≤ ENNReal.ofReal (ε / 2) := by
              have hmeas_sub : AEStronglyMeasurable ((A.indicator fun _ => (1 : ℝ)) - φ) μg :=
                (hind_m.sub hφ_cont.measurable).aestronglyMeasurable
              rwa [← eLpNorm_one_eq_lintegral_eNorm hmeas_sub]
            have h2 : ∫⁻ s, ‖((A.indicator fun _ => (1 : ℝ)) - φ) s‖ₑ ∂μg =
                ∫⁻ s, ENNReal.ofReal |g s| * ‖((A.indicator fun _ => (1 : ℝ)) - φ) s‖ₑ ∂lam2 :=
              lintegral_withDensity_eq_lintegral_mul₀ (μ := lam2)
                (f := fun s => ENNReal.ofReal |g s|)
                (g := fun s => ‖((A.indicator fun _ => (1 : ℝ)) - φ) s‖ₑ)
                (ENNReal.measurable_ofReal.comp hgm.abs).aemeasurable
                ((hind_m.sub hφ_cont.measurable).eNorm).aemeasurable
            calc ∫⁻ s, ENNReal.ofReal (|A.indicator (fun _ => (1 : ℝ)) s - φ s| * |g s|) ∂lam2
                = ∫⁻ s, ENNReal.ofReal |g s| * ‖((A.indicator fun _ => (1 : ℝ)) - φ) s‖ₑ ∂lam2 :=
                  lintegral_congr fun s => by
                    rw [ENNReal.ofReal_mul (abs_nonneg _), mul_comm, Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
              _ = ∫⁻ s, ‖((A.indicator fun _ => (1 : ℝ)) - φ) s‖ₑ ∂μg := h2.symm
              _ ≤ ENNReal.ofReal (ε / 2) := h1
          have hprod_int : Integrable (fun s => |A.indicator (fun _ => (1 : ℝ)) s - φ s| * |g s|) lam2 := by
            obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont.continuousOn
            refine hg_int.norm.bdd_mul (c := 1 + M) ((hind_m.sub hφ_cont.measurable).abs.aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            rw [Real.norm_eq_abs, abs_abs]
            have h1s : |A.indicator (fun _ => (1 : ℝ)) s| ≤ 1 := by by_cases hsA : s ∈ A <;> simp [hsA]
            have h2s : |φ s| ≤ M := by simpa [Real.norm_eq_abs] using hM s hs
            linarith [abs_sub (A.indicator (fun _ => (1 : ℝ)) s) (φ s)]
          rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => by positivity)
            hprod_int.aestronglyMeasurable]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq
            (ENNReal.toReal_ofReal (by linarith))
        linarith
      exact abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => by linarith [happrox ε hε]) (abs_nonneg _))
    have heq : ∫ s, A.indicator (fun _ => (1 : ℝ)) s * g s ∂lam2 = ∫ s in A, g s := by
      have : (fun s => A.indicator (fun _ => (1 : ℝ)) s * g s) = A.indicator g := by
        funext s; by_cases hs : s ∈ A <;> simp [hs]
      rw [this, integral_indicator hA, Measure.restrict_restrict hA, Set.inter_eq_left.mpr hAsub]
    rw [← heq, hpos]
  have hg_Icc : IntegrableOn g (Set.Icc (0 : ℝ) 2) volume := hg_int
  have hpos0 : volume ({s | 0 < g s} ∩ Set.Icc 0 2) = 0 := by
    have hA : MeasurableSet ({s | 0 < g s} ∩ Set.Icc 0 2) :=
      (measurableSet_lt measurable_const hgm).inter measurableSet_Icc
    have hi := h1 _ hA Set.inter_subset_right
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem hA fun s hs => hs.1.le) (hg_Icc.mono_set Set.inter_subset_right)).mp hi
    exact (ae_restrict_iff' hA).mp hae |> fun h0 => by
      have := ae_iff.mp h0
      refine measure_mono_null (fun s hs => ?_) this
      exact fun himp => hs.1.ne' (by simpa using himp hs)
  have hneg0 : volume ({s | g s < 0} ∩ Set.Icc 0 2) = 0 := by
    have hA : MeasurableSet ({s | g s < 0} ∩ Set.Icc 0 2) :=
      (measurableSet_lt hgm measurable_const).inter measurableSet_Icc
    have hi : ∫ s in ({s | g s < 0} ∩ Set.Icc 0 2), (-g s) = 0 := by
      rw [integral_neg, h1 _ hA Set.inter_subset_right, neg_zero]
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem hA fun s hs => show (0 : ℝ) ≤ (-g) s by
        have : g s < 0 := hs.1; change 0 ≤ -g s; linarith)
      (hg_Icc.neg.mono_set Set.inter_subset_right)).mp hi
    exact (ae_restrict_iff' hA).mp hae |> fun h0 => by
      have := ae_iff.mp h0
      refine measure_mono_null (fun s hs => ?_) this
      exact fun himp => (neg_pos.mpr hs.1).ne' (by simpa using himp hs)
  have hg0 : g =ᵐ[lam2] 0 := by
    change ∀ᵐ s ∂lam2, g s = 0
    rw [ae_iff]
    have hsub : {s | ¬g s = 0} ∩ Set.Icc 0 2 ⊆
        ({s | 0 < g s} ∩ Set.Icc 0 2) ∪ ({s | g s < 0} ∩ Set.Icc 0 2) := by
      rintro s ⟨hne, hI⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨h, hI⟩
      · exact Or.inl ⟨h, hI⟩
    have h0 := measure_mono_null hsub (measure_union_null hpos0 hneg0)
    rw [Measure.restrict_apply' measurableSet_Icc]
    exact h0
  exact hgae.trans hg0

lemma ae_eq_of_laplace_eq {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 2)) (hg : IntegrableOn g (Set.Icc (0 : ℝ) 2))
    (hlap : ∀ t : ℝ, 0 ≤ t → ∫ s, Real.exp (-t * s) * f s ∂lam2 = ∫ s, Real.exp (-t * s) * g s ∂lam2) :
    f =ᵐ[lam2] g := by
  have hsub_int : IntegrableOn (fun s => f s - g s) (Set.Icc (0 : ℝ) 2) := hf.sub hg
  have hsub_zero : ∀ m : ℕ, ∫ s, (Real.exp (-s)) ^ m * (f s - g s) ∂lam2 = 0 := by
    intro m
    have hpow : ∀ s : ℝ, (Real.exp (-s)) ^ m = Real.exp (-(m : ℝ) * s) := fun s => by
      rw [← Real.exp_nat_mul]; congr 1; ring
    simp_rw [hpow, mul_sub]
    have hbd : ∀ h : ℝ → ℝ, Integrable h lam2 → Integrable (fun s => Real.exp (-(m : ℝ) * s) * h s) lam2 :=
      fun h hh => hh.bdd_mul (c := 1)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [hs.1, Nat.cast_nonneg (α := ℝ) m]))
    rw [integral_sub (hbd f hf) (hbd g hg), hlap m (Nat.cast_nonneg m), sub_self]
  have hpoly : ∀ p : ℝ[X], ∫ s, p.eval (Real.exp (-s)) * (f s - g s) ∂lam2 = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, add_mul]
      have hbd : ∀ r : ℝ[X], Integrable (fun s => r.eval (Real.exp (-s)) * (f s - g s)) lam2 := fun r => by
        have hc : Continuous (fun s : ℝ => r.eval (Real.exp (-s))) :=
          r.continuous.comp (Real.continuous_exp.comp continuous_neg)
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
        exact hsub_int.bdd_mul hc.aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Icc hM)
      rw [integral_add (hbd p) (hbd q), hp, hq, add_zero]
    | monomial m c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, mul_assoc, integral_const_mul, hsub_zero m, mul_zero]
  suffices h0 : (fun s => f s - g s) =ᵐ[lam2] 0 by
    filter_upwards [h0] with s hs; exact sub_eq_zero.mp hs
  refine ae_eq_zero_of_cont_integral_zero hsub_int fun φ => ?_
  let a : ℝ := Real.exp (-2)
  have ha_pos : 0 < a := Real.exp_pos _
  let clamp : ℝ → Set.Icc (0 : ℝ) 2 := fun z =>
    ⟨-Real.log (max a (min 1 z)), by
      have h1 : a ≤ max a (min 1 z) := le_max_left _ _
      have h2 : max a (min 1 z) ≤ 1 := max_le (Real.exp_le_one_iff.mpr (by norm_num)) (min_le_left _ _)
      refine ⟨neg_nonneg.mpr (Real.log_nonpos (le_trans ha_pos.le h1) h2), ?_⟩
      have := Real.log_le_log ha_pos h1
      rw [Real.log_exp] at this; linarith⟩
  let ψ : ℝ → ℝ := fun z => φ (clamp z)
  have hψ_cont : Continuous ψ :=
    φ.continuous.comp (Continuous.subtype_mk
      (Continuous.neg (Real.continuousOn_log.comp_continuous
        (continuous_const.max (continuous_const.min continuous_id))
        fun z => (lt_of_lt_of_le ha_pos (le_max_left _ _)).ne')) _)
  have hψ_eq : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 2), ψ (Real.exp (-s)) = φ ⟨s, hs⟩ := by
    intro s hs
    have h1 : a ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith [hs.2])
    have h2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
    dsimp only [ψ, clamp]
    congr 1; apply Subtype.ext; dsimp only
    rw [min_eq_right h2, max_eq_right h1, Real.log_exp, neg_neg]
  have happrox : ∀ ε > 0, |∫ s : ℝ, (if hs : s ∈ Set.Icc (0 : ℝ) 2 then φ ⟨s, hs⟩ else 0) * (f s - g s) ∂lam2| ≤ ε := by
    intro ε hε
    set C : ℝ := 1 + ∫ s, |f s - g s| ∂lam2
    have hC_pos : 0 < C := by linarith [integral_nonneg (μ := lam2) fun s => abs_nonneg (f s - g s)]
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a 1 ψ hψ_cont.continuousOn (ε / C) (by positivity)
    have hdiff : ∫ s : ℝ, (if hs : s ∈ Set.Icc (0 : ℝ) 2 then φ ⟨s, hs⟩ else 0) * (f s - g s) ∂lam2 =
        ∫ s, (ψ (Real.exp (-s)) - p.eval (Real.exp (-s))) * (f s - g s) ∂lam2 := by
      have hL : (fun s : ℝ => (if hs : s ∈ Set.Icc (0 : ℝ) 2 then φ ⟨s, hs⟩ else 0) * (f s - g s)) =ᵐ[lam2]
          fun s => ψ (Real.exp (-s)) * (f s - g s) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [dite_eq_left hs, hψ_eq s hs]
      rw [integral_congr_ae hL]
      have h1 : Integrable (fun s => ψ (Real.exp (-s)) * (f s - g s)) lam2 := by
        have hc : Continuous (fun s : ℝ => ψ (Real.exp (-s))) :=
          hψ_cont.comp (Real.continuous_exp.comp continuous_neg)
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
        exact hsub_int.bdd_mul hc.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Icc hM)
      have h2 : Integrable (fun s => p.eval (Real.exp (-s)) * (f s - g s)) lam2 := by
        have hc : Continuous (fun s : ℝ => p.eval (Real.exp (-s))) :=
          p.continuous.comp (Real.continuous_exp.comp continuous_neg)
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
        exact hsub_int.bdd_mul hc.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Icc hM)
      simp_rw [sub_mul]
      rw [integral_sub h1 h2, hpoly p, sub_zero]
    rw [hdiff]
    have hbd : ∀ᵐ s ∂lam2, ‖(ψ (Real.exp (-s)) - p.eval (Real.exp (-s))) * (f s - g s)‖ ≤
        (ε / C) * |f s - g s| := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hmem : Real.exp (-s) ∈ Set.Icc a 1 :=
        ⟨Real.exp_le_exp.mpr (by linarith [hs.2]), Real.exp_le_one_iff.mpr (by linarith [hs.1])⟩
      rw [Real.norm_eq_abs, abs_mul]
      have hlt := (hp _ hmem).le
      rw [abs_sub_comm] at hlt
      exact mul_le_mul_of_nonneg_right hlt (abs_nonneg _)
    calc |∫ s, (ψ (Real.exp (-s)) - p.eval (Real.exp (-s))) * (f s - g s) ∂lam2|
        ≤ ∫ s, ‖(ψ (Real.exp (-s)) - p.eval (Real.exp (-s))) * (f s - g s)‖ ∂lam2 :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s, (ε / C) * |f s - g s| ∂lam2 := by
          refine integral_mono_ae ?_ (hsub_int.norm.const_mul (ε / C)) hbd
          have hc : Continuous (fun s : ℝ => ψ (Real.exp (-s)) - p.eval (Real.exp (-s))) :=
            (hψ_cont.comp (Real.continuous_exp.comp continuous_neg)).sub
              (p.continuous.comp (Real.continuous_exp.comp continuous_neg))
          obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
          exact (hsub_int.bdd_mul hc.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Icc hM)).norm
      _ = (ε / C) * ∫ s, |f s - g s| ∂lam2 := integral_const_mul _ _
      _ ≤ (ε / C) * C := mul_le_mul_of_nonneg_left (by dsimp only [C]; linarith) (by positivity)
      _ = ε := div_mul_cancel₀ ε hC_pos.ne'
  exact abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => by linarith [happrox ε hε]) (abs_nonneg _))

def gramKernel (i j : ℕ) (s : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1,
    let x := s / (2 * y)
    if x < y ∧ 1 < x + y then (x ^ (i + 1) - y ^ (i + 1)) * (x ^ (j + 1) - y ^ (j + 1)) / (2 * y)
    else 0

lemma gramKernel_integrand_bound {i j : ℕ} {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y) (hy1 : y ≤ 1)
    (hx : s / (2 * y) < y) (hxy : 1 < s / (2 * y) + y) :
    |((s / (2 * y)) ^ (i + 1) - y ^ (i + 1)) * ((s / (2 * y)) ^ (j + 1) - y ^ (j + 1)) / (2 * y)| ≤ 4 := by
  set x := s / (2 * y)
  have hx0 : 0 ≤ x := div_nonneg hs (by positivity)
  have hx1 : x ≤ 1 := hx.le.trans hy1
  have hy_lb : (1 : ℝ) / 2 < y := by linarith
  have h1 : |x ^ (i + 1) - y ^ (i + 1)| ≤ 2 := by
    have ha : x ^ (i + 1) ≤ 1 := pow_le_one₀ hx0 hx1
    have hb : y ^ (i + 1) ≤ 1 := pow_le_one₀ hy.le hy1
    have ha0 : 0 ≤ x ^ (i + 1) := pow_nonneg hx0 _
    have hb0 : 0 ≤ y ^ (i + 1) := pow_nonneg hy.le _
    rw [abs_le]; constructor <;> linarith
  have h2 : |x ^ (j + 1) - y ^ (j + 1)| ≤ 2 := by
    have ha : x ^ (j + 1) ≤ 1 := pow_le_one₀ hx0 hx1
    have hb : y ^ (j + 1) ≤ 1 := pow_le_one₀ hy.le hy1
    have ha0 : 0 ≤ x ^ (j + 1) := pow_nonneg hx0 _
    have hb0 : 0 ≤ y ^ (j + 1) := pow_nonneg hy.le _
    rw [abs_le]; constructor <;> linarith
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * y), div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg (x ^ (i + 1) - y ^ (i + 1)), abs_nonneg (x ^ (j + 1) - y ^ (j + 1))]

lemma gramKernel_integrable (i j : ℕ) : IntegrableOn (gramKernel i j) (Set.Icc (0 : ℝ) 2) := by
  let F : ℝ × ℝ → ℝ := fun p =>
    let x := p.1 / (2 * p.2)
    if x < p.2 ∧ 1 < x + p.2 then
      (x ^ (i + 1) - p.2 ^ (i + 1)) * (x ^ (j + 1) - p.2 ^ (j + 1)) / (2 * p.2)
    else 0
  have hFm : Measurable F := by
    dsimp only [F]
    have hm : Measurable (fun p : ℝ × ℝ => p.1 / (2 * p.2)) :=
      measurable_fst.div (measurable_const.mul measurable_snd)
    have hS : MeasurableSet {p : ℝ × ℝ | p.1 / (2 * p.2) < p.2 ∧ 1 < p.1 / (2 * p.2) + p.2} := by
      change MeasurableSet ({p : ℝ × ℝ | p.1 / (2 * p.2) < p.2} ∩ {p : ℝ × ℝ | 1 < p.1 / (2 * p.2) + p.2})
      exact (measurableSet_lt hm measurable_snd).inter
        (measurableSet_lt measurable_const (hm.add measurable_snd))
    refine Measurable.ite hS ?_ measurable_const
    exact (((hm.pow_const _).sub (measurable_snd.pow_const _)).mul
      ((hm.pow_const _).sub (measurable_snd.pow_const _))).div (measurable_const.mul measurable_snd)
  have hF_int : Integrable F (lam2.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    refine Integrable.mono' (integrable_const (4 : ℝ)) hFm.aestronglyMeasurable ?_
    have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂(lam2.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))),
        p.1 ∈ Set.Icc (0 : ℝ) 2 ∧ p.2 ∈ Set.Ioc (0 : ℝ) 1 := by
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Ioc)).mpr
        (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          exact ⟨hs, hy⟩)
    filter_upwards [hprod_ae] with p ⟨hs, hy⟩
    rw [Real.norm_eq_abs]; dsimp only [F]
    split_ifs with h
    · exact gramKernel_integrand_bound hs.1 hy.1 hy.2 h.1 h.2
    · norm_num
  have h := hF_int.integral_prod_left
  refine h.congr (Eventually.of_forall fun s => ?_)
  dsimp only [gramKernel]
  rw [intervalIntegral.integral_of_le zero_le_one]

lemma gramKernel_laplace (i j : ℕ) (t : ℝ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (max x (1 - x))..1,
      (x ^ (i + 1) - y ^ (i + 1)) * (x ^ (j + 1) - y ^ (j + 1)) * Real.exp (-2 * t * x * y) =
    ∫ s, Real.exp (-t * s) * gramKernel i j s ∂lam2 := by
  let S_xy : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ 1 < p.1 + p.2 ∧ p.2 < 1}
  have hS_xy_m : MeasurableSet S_xy := by
    change MeasurableSet ({p : ℝ × ℝ | p.1 < p.2} ∩ ({p : ℝ × ℝ | 1 < p.1 + p.2} ∩ {p : ℝ × ℝ | p.2 < 1}))
    exact (measurableSet_lt measurable_fst measurable_snd).inter
      ((measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
        (measurableSet_lt measurable_snd measurable_const))
  let G : ℝ → ℝ → ℝ := fun x y =>
    if (x, y) ∈ S_xy then
      (x ^ (i + 1) - y ^ (i + 1)) * (x ^ (j + 1) - y ^ (j + 1)) * Real.exp (-2 * t * x * y)
    else 0
  have hLHS : ∫ x in (0 : ℝ)..1, ∫ y in (max x (1 - x))..1,
      (x ^ (i + 1) - y ^ (i + 1)) * (x ^ (j + 1) - y ^ (j + 1)) * Real.exp (-2 * t * x * y) =
      ∫ x in Set.Ioc (0 : ℝ) 1, ∫ y in Set.Ioc (0 : ℝ) 1, G x y := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hmax_le : max x (1 - x) ≤ 1 := max_le hx.2 (by linarith [hx.1])
    have hmax_nn : 0 ≤ max x (1 - x) := le_max_of_le_left hx.1.le
    rw [intervalIntegral.integral_of_le hmax_le]
    have hsub_ae : (fun y => G x y) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
        (Set.Ioc (max x (1 - x)) 1).indicator (fun y =>
          (x ^ (i + 1) - y ^ (i + 1)) * (x ^ (j + 1) - y ^ (j + 1)) * Real.exp (-2 * t * x * y)) := by
      have hne1 : ∀ᵐ y : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), y ≠ 1 := by
        rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
        refine measure_mono_null (t := {(1 : ℝ)}) (fun y hy => ?_) Real.volume_singleton
        simp only [Set.mem_setOf_eq, not_imp, not_not] at hy
        exact hy.2
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with y hy hne
      have hy_lt : y < 1 := lt_of_le_of_ne hy.2 hne
      dsimp only [G, S_xy]
      by_cases h : max x (1 - x) < y
      · rw [Set.indicator_of_mem (show y ∈ Set.Ioc (max x (1 - x)) 1 from ⟨h, hy.2⟩),
          ite_eq_left ⟨(le_max_left _ _).trans_lt h, by linarith [(le_max_right _ _).trans_lt h], hy_lt⟩]
      · rw [Set.indicator_of_notMem (show y ∉ Set.Ioc (max x (1 - x)) 1 from fun hm => h hm.1), ite_eq_right]
        rintro ⟨h1, h2, _⟩; exact h (max_lt h1 (by linarith))
    rw [integral_congr_ae hsub_ae, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.Ioc_inter_Ioc, max_eq_left hmax_nn, min_eq_left le_rfl]
  rw [hLHS]
  let ν₁ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hG_int : Integrable (Function.uncurry G) (ν₁.prod ν₁) := by
    have hGm : Measurable (Function.uncurry G) := by
      refine Measurable.ite hS_xy_m ?_ measurable_const
      exact (((measurable_fst.pow_const _).sub (measurable_snd.pow_const _)).mul
        ((measurable_fst.pow_const _).sub (measurable_snd.pow_const _))).mul
        (Real.continuous_exp.measurable.comp ((measurable_const.mul measurable_fst).mul measurable_snd))
    refine Integrable.mono' (integrable_const (4 * Real.exp (2 * |t|))) hGm.aestronglyMeasurable ?_
    filter_upwards [(Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy; exact ⟨hx, hy⟩)] with p ⟨hx, hy⟩
    rw [Real.norm_eq_abs]; dsimp only [Function.uncurry, G]
    split_ifs with h
    · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |p.1 ^ (i + 1) - p.2 ^ (i + 1)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [pow_nonneg hx.1.le (i + 1), pow_le_one₀ hx.1.le hx.2 (n := i + 1),
          pow_nonneg hy.1.le (i + 1), pow_le_one₀ hy.1.le hy.2 (n := i + 1)]
      have h2 : |p.1 ^ (j + 1) - p.2 ^ (j + 1)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [pow_nonneg hx.1.le (j + 1), pow_le_one₀ hx.1.le hx.2 (n := j + 1),
          pow_nonneg hy.1.le (j + 1), pow_le_one₀ hy.1.le hy.2 (n := j + 1)]
      have h3 : Real.exp (-2 * t * p.1 * p.2) ≤ Real.exp (2 * |t|) := by
        refine Real.exp_le_exp.mpr ?_
        have hxy : p.1 * p.2 ≤ 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
        have hxy0 : 0 ≤ p.1 * p.2 := by nlinarith [hx.1, hy.1]
        have hm : -t * (p.1 * p.2) ≤ |t| * 1 :=
          mul_le_mul (neg_le_abs t) hxy hxy0 (abs_nonneg t)
        linarith
      calc |p.1 ^ (i + 1) - p.2 ^ (i + 1)| * |p.1 ^ (j + 1) - p.2 ^ (j + 1)| * Real.exp (-2 * t * p.1 * p.2)
          ≤ (2 * 2) * Real.exp (2 * |t|) :=
            mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) h3 (Real.exp_pos _).le (by norm_num)
        _ = 4 * Real.exp (2 * |t|) := by norm_num
    · positivity
  rw [integral_integral_swap hG_int]
  have hinner : ∀ᵐ y : ℝ ∂ν₁,
      ∫ x in Set.Ioc (0 : ℝ) 1, G x y =
      ∫ s in Set.Icc (0 : ℝ) 2, Real.exp (-t * s) *
        (let x := s / (2 * y);
         if x < y ∧ 1 < x + y then (x ^ (i + 1) - y ^ (i + 1)) * (x ^ (j + 1) - y ^ (j + 1)) / (2 * y)
         else 0) := by
    have hne1 : ∀ᵐ y : ℝ ∂ν₁, y ≠ 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
      refine measure_mono_null (t := {(1 : ℝ)}) (fun y hy => ?_) Real.volume_singleton
      simp only [Set.mem_setOf_eq, not_imp, not_not] at hy
      exact hy.2
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with y hy hy1
    have hy_lt : y < 1 := lt_of_le_of_ne hy.2 hy1
    have h2y_pos : 0 < 2 * y := by linarith [hy.1]
    let φ : ℝ → ℝ := fun s =>
      let x := s / (2 * y)
      if x < y ∧ 1 < x + y then Real.exp (-t * s) * ((x ^ (i + 1) - y ^ (i + 1)) * (x ^ (j + 1) - y ^ (j + 1))) else 0
    have hmul := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (f := φ) h2y_pos.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hmul
    have hL : ∫ x in Set.Ioc (0 : ℝ) 1, G x y = ∫ x in (0 : ℝ)..1, φ (2 * y * x) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      dsimp only [G, S_xy, φ]
      have hx_eq : 2 * y * x / (2 * y) = x := mul_div_cancel_left₀ x h2y_pos.ne'
      rw [hx_eq]
      by_cases h : x < y ∧ 1 < x + y
      · rw [ite_eq_left ⟨h.1, h.2, hy_lt⟩, ite_eq_left h]
        have he : -2 * t * x * y = -t * (2 * y * x) := by ring
        rw [he, mul_comm]
      · rw [ite_eq_right (fun hc => h ⟨hc.1, hc.2.1⟩), ite_eq_right h]
    rw [hL, hmul, intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * y)]
    have hR_eq : ∫ s in Set.Ioc (0 : ℝ) (2 * y), φ s = ∫ s in Set.Icc (0 : ℝ) 2, φ s := by
      have h1 : Set.Ioc (0 : ℝ) (2 * y) ⊆ Set.Ioc (0 : ℝ) 2 := Set.Ioc_subset_Ioc_right (by linarith)
      rw [integral_Icc_eq_integral_Ioc]
      refine (setIntegral_eq_of_subset_zero measurableSet_Ioc measurableSet_Ioc h1 fun s hs hnot => ?_).symm
      dsimp only [φ]
      rw [ite_eq_right]
      rintro ⟨hx, _⟩
      have hs_gt : 2 * y < s := lt_of_not_ge fun hle => hnot ⟨hs.1, hle⟩
      have : 1 < s / (2 * y) := (one_lt_div h2y_pos).mpr hs_gt
      linarith
    rw [hR_eq, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    dsimp only [φ]
    split_ifs <;> ring
  rw [integral_congr_ae hinner]
  have hF_int : Integrable (fun p : ℝ × ℝ => Real.exp (-t * p.2) *
      (let x := p.2 / (2 * p.1);
       if x < p.1 ∧ 1 < x + p.1 then (x ^ (i + 1) - p.1 ^ (i + 1)) * (x ^ (j + 1) - p.1 ^ (j + 1)) / (2 * p.1)
       else 0)) (ν₁.prod lam2) := by
    have hFm : Measurable (fun p : ℝ × ℝ => Real.exp (-t * p.2) *
        (let x := p.2 / (2 * p.1);
         if x < p.1 ∧ 1 < x + p.1 then (x ^ (i + 1) - p.1 ^ (i + 1)) * (x ^ (j + 1) - p.1 ^ (j + 1)) / (2 * p.1)
         else 0)) := by
      have hm : Measurable (fun p : ℝ × ℝ => p.2 / (2 * p.1)) :=
        measurable_snd.div (measurable_const.mul measurable_fst)
      refine (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).mul ?_
      have hS : MeasurableSet {p : ℝ × ℝ | p.2 / (2 * p.1) < p.1 ∧ 1 < p.2 / (2 * p.1) + p.1} := by
        change MeasurableSet ({p : ℝ × ℝ | p.2 / (2 * p.1) < p.1} ∩ {p : ℝ × ℝ | 1 < p.2 / (2 * p.1) + p.1})
        exact (measurableSet_lt hm measurable_fst).inter
          (measurableSet_lt measurable_const (hm.add measurable_fst))
      refine Measurable.ite hS ?_ measurable_const
      exact (((hm.pow_const _).sub (measurable_fst.pow_const _)).mul
        ((hm.pow_const _).sub (measurable_fst.pow_const _))).div (measurable_const.mul measurable_fst)
    refine Integrable.mono' (integrable_const (4 * Real.exp (2 * |t|))) hFm.aestronglyMeasurable ?_
    filter_upwards [(Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Icc)).mpr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact ⟨hy, hs⟩)] with p ⟨hy, hs⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-t * p.2) ≤ Real.exp (2 * |t|) := by
      refine Real.exp_le_exp.mpr ?_
      have hm : -t * p.2 ≤ |t| * 2 := mul_le_mul (neg_le_abs t) hs.2 hs.1 (abs_nonneg t)
      linarith
    dsimp only
    split_ifs with h
    · have hb := gramKernel_integrand_bound (i := i) (j := j) hs.1 hy.1 hy.2 h.1 h.2
      calc Real.exp (-t * p.2) * |((p.2 / (2 * p.1)) ^ (i + 1) - p.1 ^ (i + 1)) *
            ((p.2 / (2 * p.1)) ^ (j + 1) - p.1 ^ (j + 1)) / (2 * p.1)|
          ≤ Real.exp (2 * |t|) * 4 := mul_le_mul he hb (abs_nonneg _) (Real.exp_pos _).le
        _ = 4 * Real.exp (2 * |t|) := by ring
    · rw [abs_zero, mul_zero]; positivity
  rw [integral_integral_swap hF_int]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only [gramKernel]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]

lemma infinite_multiplicity_ae {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →L[ℝ] H} (hAsymm : ∀ x y : H, ⟪x, A y⟫ = ⟪A x, y⟫)
    (cs : ℕ → CyclicStep A)
    (horth : ∀ j k : ℕ, j ≠ k → ∀ ψ₁ ψ₂, ⟪(cs j).E ψ₁, (cs k).E ψ₂⟫ = 0)
    (htot : ∀ x : H, (∀ k ψ, ⟪x, (cs k).E ψ⟫ = 0) → x = 0)
    (v : ℕ → H)
    (hcorr : ∀ (i j : ℕ) (t : ℝ), 0 ≤ t →
      (∑' n : ℕ, (-t) ^ n / (n.factorial : ℝ) * ⟪v i, (A ^ n) (v j)⟫) =
        ∫ x in (0 : ℝ)..1, ∫ y in (max x (1 - x))..1,
          (x ^ (i + 1) - y ^ (i + 1)) * (x ^ (j + 1) - y ^ (j + 1)) * Real.exp (-2 * t * x * y))
    (rep : ∀ (k : ℕ) (u : Lp ℝ 2 (volume.restrict (posSupp (cs k).w))), ℝ → ℝ)
    (hrep_m : ∀ (k : ℕ) (u : Lp ℝ 2 (volume.restrict (posSupp (cs k).w))), Measurable (rep k u))
    (hrep_ae : ∀ (k : ℕ) (u : Lp ℝ 2 (volume.restrict (posSupp (cs k).w))),
      (u : ℝ → ℝ) =ᵐ[volume.restrict (posSupp (cs k).w)] rep k u)
    (hrep_zero : ∀ (k : ℕ) (u : Lp ℝ 2 (volume.restrict (posSupp (cs k).w))) (s : ℝ),
      s ∉ posSupp (cs k).w → rep k u s = 0) :
    ∀ᵐ s ∂lam2, {k : ℕ | s ∈ posSupp (cs k).w}.Infinite := by
  let α : ℕ → ℕ → ℝ → ℝ := fun i k s => rep k (cyclicProj (cs k) (v i)) s
  have hnorm_eq : ∀ (u : H) (k : ℕ),
      ∫ s, (rep k (cyclicProj (cs k) u) s) ^ 2 ∂lam2 = ‖cyclicProj (cs k) u‖ ^ 2 := by
    intro u k
    have h1 : ∫ s, (rep k (cyclicProj (cs k) u) s) ^ 2 ∂lam2 =
        ∫ s in posSupp (cs k).w, (rep k (cyclicProj (cs k) u) s) ^ 2 :=
      setIntegral_eq_of_subset_zero (measurableSet_posSupp (cs k).hw_m) measurableSet_Icc
        Set.inter_subset_left fun s _ hnot => by rw [hrep_zero k _ s hnot]; ring
    rw [h1]
    have h2 : ∫ s in posSupp (cs k).w, (rep k (cyclicProj (cs k) u) s) ^ 2 =
        ∫ s in posSupp (cs k).w, (cyclicProj (cs k) u : ℝ → ℝ) s ^ 2 :=
      integral_congr_ae ((hrep_ae k (cyclicProj (cs k) u)).symm.mono fun s hs => by
        dsimp only; rw [hs])
    rw [h2, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hsq_int : ∀ (u : H) (k : ℕ), Integrable (fun s => (rep k (cyclicProj (cs k) u) s) ^ 2) lam2 := by
    intro u k
    have hS : IntegrableOn (fun s => (rep k (cyclicProj (cs k) u) s) ^ 2) (posSupp (cs k).w) :=
      ((Lp.memLp (cyclicProj (cs k) u)).integrable_sq).congr
        ((hrep_ae k (cyclicProj (cs k) u)).mono fun s hs => by dsimp only; rw [hs])
    have hind : Integrable ((posSupp (cs k).w).indicator (fun s => (rep k (cyclicProj (cs k) u) s) ^ 2)) volume :=
      (integrable_indicator_iff (measurableSet_posSupp (cs k).hw_m)).mpr hS
    refine (hind.mono_measure Measure.restrict_le_self).congr (Eventually.of_forall fun s => ?_)
    by_cases hsp : s ∈ posSupp (cs k).w
    · rw [Set.indicator_of_mem hsp]
    · rw [Set.indicator_of_notMem hsp]; dsimp only; rw [hrep_zero k _ s hsp]; ring
  have hbound : ∀ (i j k : ℕ), ∫⁻ s, ‖α i k s * α j k s‖ₑ ∂lam2 ≤
      ENNReal.ofReal ((‖cyclicProj (cs k) (v i)‖ ^ 2 + ‖cyclicProj (cs k) (v j)‖ ^ 2) / 2) := by
    intro i j k
    have hsi' : Integrable (fun s => (α i k s) ^ 2) lam2 := hsq_int (v i) k
    have hsj' : Integrable (fun s => (α j k s) ^ 2) lam2 := hsq_int (v j) k
    have hadd_int : Integrable (fun s => ((α i k s) ^ 2 + (α j k s) ^ 2) / 2) lam2 :=
      (hsi'.add hsj').div_const 2
    have hnn : 0 ≤ᵐ[lam2] fun s => ((α i k s) ^ 2 + (α j k s) ^ 2) / 2 :=
      Eventually.of_forall fun s => by positivity
    have hpt : ∀ s, |α i k s * α j k s| ≤ ((α i k s) ^ 2 + (α j k s) ^ 2) / 2 := fun s => by
      rw [abs_mul]; nlinarith [sq_nonneg (|α i k s| - |α j k s|), sq_abs (α i k s), sq_abs (α j k s)]
    calc ∫⁻ s, ‖α i k s * α j k s‖ₑ ∂lam2
        = ∫⁻ s, ENNReal.ofReal |α i k s * α j k s| ∂lam2 :=
          lintegral_congr fun s => Real.eNorm_eq_ofReal_abs _
      _ ≤ ∫⁻ s, ENNReal.ofReal (((α i k s) ^ 2 + (α j k s) ^ 2) / 2) ∂lam2 :=
          lintegral_mono fun s => ENNReal.ofReal_le_ofReal (hpt s)
      _ = ENNReal.ofReal (∫ s, ((α i k s) ^ 2 + (α j k s) ^ 2) / 2 ∂lam2) :=
          (ofReal_integral_eq_lintegral_ofReal hadd_int hnn).symm
      _ = ENNReal.ofReal ((‖cyclicProj (cs k) (v i)‖ ^ 2 + ‖cyclicProj (cs k) (v j)‖ ^ 2) / 2) := by
          rw [integral_div, integral_add hsi' hsj', hnorm_eq, hnorm_eq]
  have hlint_sum : ∀ i j : ℕ, (∑' k : ℕ, ∫⁻ s, ‖α i k s * α j k s‖ₑ ∂lam2) ≠ ⊤ := by
    intro i j
    have hsi := (cyclic_bessel_and_parseval cs horth htot (v i)).1
    have hsj := (cyclic_bessel_and_parseval cs horth htot (v j)).1
    have hfin : ∑' k : ℕ, ENNReal.ofReal ((‖cyclicProj (cs k) (v i)‖ ^ 2 + ‖cyclicProj (cs k) (v j)‖ ^ 2) / 2) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) ((hsi.add hsj).div_const 2)]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum (hbound i j))
  have hα_int_prod : ∀ i j : ℕ, Integrable (fun s => ∑' k : ℕ, α i k s * α j k s) lam2 ∧
      (∑' k : ℕ, ∫ s in posSupp (cs k).w, (cyclicProj (cs k) (v i) : ℝ → ℝ) s *
        (cyclicProj (cs k) (v j) : ℝ → ℝ) s) =
      ∫ s, (∑' k : ℕ, α i k s * α j k s) ∂lam2 := by
    intro i j
    have hsum_int : Integrable (fun s => ∑' k : ℕ, α i k s * α j k s) lam2 :=
      integrable_tsum_real (fun k => (hrep_m k _).mul (hrep_m k _)) (hlint_sum i j)
    refine ⟨hsum_int, ?_⟩
    rw [integral_tsum (f := fun k s => α i k s * α j k s)
      (fun k => ((hrep_m k _).mul (hrep_m k _)).aestronglyMeasurable) (hlint_sum i j)]
    refine tsum_congr fun k => ?_
    have h1 : ∫ s in posSupp (cs k).w, (cyclicProj (cs k) (v i) : ℝ → ℝ) s *
        (cyclicProj (cs k) (v j) : ℝ → ℝ) s =
        ∫ s in posSupp (cs k).w, α i k s * α j k s := by
      refine integral_congr_ae ?_
      filter_upwards [hrep_ae k (cyclicProj (cs k) (v i)), hrep_ae k (cyclicProj (cs k) (v j))] with s h1 h2
      rw [h1, h2]
    rw [h1]
    exact (setIntegral_eq_of_subset_zero (measurableSet_posSupp (cs k).hw_m) measurableSet_Icc
      Set.inter_subset_left fun s _ hnot => by simp [α, hrep_zero k _ s hnot]).symm
  have hsum_eq : ∀ i j : ℕ, (fun s => ∑' k : ℕ, α i k s * α j k s) =ᵐ[lam2] gramKernel i j := by
    intro i j
    refine ae_eq_of_laplace_eq (hα_int_prod i j).1 (gramKernel_integrable i j) fun t ht => ?_
    have hsemi := cyclic_semigroup_inner hAsymm cs horth htot (v i) (v j) t ht
    rw [hcorr i j t ht, gramKernel_laplace i j t] at hsemi
    have hlint_t : (∑' k : ℕ, ∫⁻ s, ‖Real.exp (-t * s) * (α i k s * α j k s)‖ₑ ∂lam2) ≠ ⊤ := by
      have hle1 : (∑' k : ℕ, ∫⁻ s, ‖Real.exp (-t * s) * (α i k s * α j k s)‖ₑ ∂lam2) ≤
          ∑' k : ℕ, ∫⁻ s, ‖α i k s * α j k s‖ₑ ∂lam2 :=
        tsum_le_tsum fun k => lintegral_mono_ae (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [eNorm_mul, Real.eNorm_of_nonneg (Real.exp_pos _).le]
          have h1 : ENNReal.ofReal (Real.exp (-t * s)) ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
          calc ENNReal.ofReal (Real.exp (-t * s)) * ‖α i k s * α j k s‖ₑ
              ≤ 1 * ‖α i k s * α j k s‖ₑ := by gcongr
            _ = ‖α i k s * α j k s‖ₑ := one_mul _)
      exact ne_top_of_le_ne_top (hlint_sum i j) hle1
    have hL : ∫ s, Real.exp (-t * s) * ∑' k : ℕ, α i k s * α j k s ∂lam2 =
        ∑' k : ℕ, ∫ s in posSupp (cs k).w,
          Real.exp (-t * s) * (cyclicProj (cs k) (v i) : ℝ → ℝ) s * (cyclicProj (cs k) (v j) : ℝ → ℝ) s := by
      have hmul : (fun s => Real.exp (-t * s) * ∑' k : ℕ, α i k s * α j k s) =
          fun s => ∑' k : ℕ, Real.exp (-t * s) * (α i k s * α j k s) := by
        funext s; exact tsum_mul_left.symm
      rw [hmul, integral_tsum (f := fun k s => Real.exp (-t * s) * (α i k s * α j k s))
        (fun k => ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
          ((hrep_m k _).mul (hrep_m k _))).aestronglyMeasurable) hlint_t]
      refine tsum_congr fun k => ?_
      have h1 : ∫ s, Real.exp (-t * s) * (α i k s * α j k s) ∂lam2 =
          ∫ s in posSupp (cs k).w, Real.exp (-t * s) * (α i k s * α j k s) :=
        setIntegral_eq_of_subset_zero (measurableSet_posSupp (cs k).hw_m) measurableSet_Icc
          Set.inter_subset_left fun s _ hnot => by simp [α, hrep_zero k _ s hnot]
      rw [h1]
      refine integral_congr_ae ?_
      filter_upwards [hrep_ae k (cyclicProj (cs k) (v i)), hrep_ae k (cyclicProj (cs k) (v j))] with s h1 h2
      rw [h1, h2]; ring
    rw [hL, hsemi.tsum_eq]
  have hfin_ae : ∀ m : ℕ, ∀ᵐ s ∂lam2, ¬({k : ℕ | s ∈ posSupp (cs k).w}.Finite ∧
      ∃ F : Finset ℕ, (F : Set ℕ) = {k : ℕ | s ∈ posSupp (cs k).w} ∧ F.card < m) := by
    intro m
    have hpair_ae : ∀ᵐ s ∂lam2, ∀ i j : Fin m, (∑' k : ℕ, α i.1 k s * α j.1 k s) = gramKernel i.1 j.1 s :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hsum_eq i.1 j.1
    have hIoo : ∀ᵐ s ∂lam2, 0 < s ∧ s < 2 := by
      have h0 : lam2 {0} = 0 := measure_mono_null Set.Subset.rfl (by simp [lam2])
      have h2 : lam2 {2} = 0 := measure_mono_null Set.Subset.rfl (by simp [lam2])
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_iff.mpr (by simpa using h0 : lam2 {s | ¬s ≠ 0} = 0),
        ae_iff.mpr (by simpa using h2 : lam2 {s | ¬s ≠ 2} = 0)] with s hs hs0 hs2
      exact ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs2⟩
    filter_upwards [hpair_ae, hIoo] with s hs_eq ⟨hs0, hs2⟩ ⟨_, F, hF_eq, hF_lt⟩
    let L : (Fin m → ℝ) →ₗ[ℝ] (F → ℝ) :=
      { toFun := fun c k => ∑ i : Fin m, c i * α i.1 k.1 s
        map_add' := fun c d => by funext k; simp [Finset.sum_add_distrib, add_mul]
        map_smul' := fun r c => by funext k; simp [Finset.mul_sum, mul_assoc] }
    have hnot_inj : ¬Function.Injective L := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe] at hle
      omega
    obtain ⟨c, hc_ne, hc0⟩ : ∃ c : Fin m → ℝ, (∃ i, c i ≠ 0) ∧ L c = 0 := by
      by_contra h
      push Not at h
      refine hnot_inj fun c d hcd => ?_
      have hsub : L (c - d) = 0 := by rw [map_sub, hcd, sub_self]
      by_contra hne
      have hex : ∃ i, (c - d) i ≠ 0 := by
        by_contra ha; push Not at ha; exact hne (funext fun i => sub_eq_zero.mp (ha i))
      exact h (c - d) hex hsub
    have hzero_sum : ∑ i : Fin m, ∑ j : Fin m, c i * c j * gramKernel i.1 j.1 s = 0 := by
      have h1 : ∀ i j : Fin m, gramKernel i.1 j.1 s = ∑ k ∈ F, α i.1 k s * α j.1 k s := by
        intro i j
        rw [← hs_eq i j]
        refine tsum_eq_sum fun k hk => ?_
        have hnot : s ∉ posSupp (cs k).w := by
          intro hmem; apply hk
          change k ∈ (F : Set ℕ)
          rw [hF_eq]; exact hmem
        simp [α, hrep_zero k _ s hnot]
      simp_rw [h1, Finset.mul_sum]
      calc ∑ i : Fin m, ∑ j : Fin m, ∑ k ∈ F, c i * c j * (α i.1 k s * α j.1 k s)
          = ∑ i : Fin m, ∑ k ∈ F, ∑ j : Fin m, (c i * α i.1 k s) * (c j * α j.1 k s) :=
            Finset.sum_congr rfl fun i _ => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ k ∈ F, ∑ i : Fin m, ∑ j : Fin m, (c i * α i.1 k s) * (c j * α j.1 k s) :=
            Finset.sum_comm
        _ = ∑ k ∈ F, (∑ i : Fin m, c i * α i.1 k s) * (∑ j : Fin m, c j * α j.1 k s) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have := congrFun hc0 ⟨k, hk⟩
            simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
            rw [this, zero_mul]
    have hpos := SpecIntegral97.pos s m c hs0 hs2 (SpecPoly97.out s m c hc_ne)
    have hge_eq : ∑ i : Fin m, ∑ j : Fin m, c i * c j * gramKernel i.1 j.1 s =
        ∫ y in (0 : ℝ)..1,
          let x := s / (2 * y)
          if x < y ∧ 1 < x + y then (∑ i : Fin m, c i * (x ^ (i.1 + 1) - y ^ (i.1 + 1))) ^ 2 / (2 * y) else 0 := by
      have hint_ij : ∀ i j : Fin m, IntervalIntegrable
          (fun y => let x := s / (2 * y);
            if x < y ∧ 1 < x + y then (x ^ (i.1 + 1) - y ^ (i.1 + 1)) * (x ^ (j.1 + 1) - y ^ (j.1 + 1)) / (2 * y) else 0)
          volume 0 1 := by
        intro i j
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        refine Integrable.mono' (integrable_const (4 : ℝ)) ?_ ?_
        · have hm : Measurable (fun y : ℝ => s / (2 * y)) := measurable_const.div (measurable_const.mul measurable_id)
          have hS : MeasurableSet {y : ℝ | s / (2 * y) < y ∧ 1 < s / (2 * y) + y} := by
            change MeasurableSet ({y : ℝ | s / (2 * y) < y} ∩ {y : ℝ | 1 < s / (2 * y) + y})
            exact (measurableSet_lt hm measurable_id).inter
              (measurableSet_lt measurable_const (hm.add measurable_id))
          have hmeas : Measurable (fun y : ℝ =>
              let x := s / (2 * y);
              if x < y ∧ 1 < x + y then (x ^ (i.1 + 1) - y ^ (i.1 + 1)) * (x ^ (j.1 + 1) - y ^ (j.1 + 1)) / (2 * y) else 0) :=
            Measurable.ite hS
              ((((hm.pow_const _).sub (measurable_id.pow_const _)).mul
                ((hm.pow_const _).sub (measurable_id.pow_const _))).div (measurable_const.mul measurable_id))
              measurable_const
          exact hmeas.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          rw [Real.norm_eq_abs]; dsimp only; split_ifs with h
          · exact gramKernel_integrand_bound (i := i.1) (j := j.1) hs0.le hy.1 hy.2 h.1 h.2
          · norm_num
      simp_rw [gramKernel, ← intervalIntegral.integral_const_mul]
      have hsum_ij_int : ∀ i : Fin m, IntervalIntegrable
          (fun y => ∑ j : Fin m, c i * c j *
            (let x := s / (2 * y);
              if x < y ∧ 1 < x + y then (x ^ (i.1 + 1) - y ^ (i.1 + 1)) * (x ^ (j.1 + 1) - y ^ (j.1 + 1)) / (2 * y) else 0))
          volume 0 1 := fun i =>
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
          (integrable_finsetSum Finset.univ fun j _ =>
            (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp ((hint_ij i j).const_mul (c i * c j)))
      have hsum_inner : ∀ i : Fin m, ∑ j : Fin m, ∫ y in (0 : ℝ)..1,
          c i * c j * (let x := s / (2 * y);
            if x < y ∧ 1 < x + y then (x ^ (i.1 + 1) - y ^ (i.1 + 1)) * (x ^ (j.1 + 1) - y ^ (j.1 + 1)) / (2 * y) else 0) =
          ∫ y in (0 : ℝ)..1, ∑ j : Fin m,
            c i * c j * (let x := s / (2 * y);
              if x < y ∧ 1 < x + y then (x ^ (i.1 + 1) - y ^ (i.1 + 1)) * (x ^ (j.1 + 1) - y ^ (j.1 + 1)) / (2 * y) else 0) :=
        fun i => (intervalIntegral.integral_finsetSum fun j _ => (hint_ij i j).const_mul (c i * c j)).symm
      simp_rw [hsum_inner]
      rw [← intervalIntegral.integral_finsetSum fun i _ => hsum_ij_int i]
      refine intervalIntegral.integral_congr fun y _ => ?_
      dsimp only
      split_ifs with h
      · simp_rw [← mul_div_assoc, ← Finset.sum_div]
        congr 1
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · simp
    exact (lt_irrefl (0 : ℝ)) (by rwa [← hge_eq, hzero_sum] at hpos)
  filter_upwards [ae_all_iff.mpr hfin_ae] with s hs hfin
  obtain ⟨F, hF⟩ := hfin.exists_finset_coe
  exact hs (F.card + 1) ⟨hfin, F, hF, Nat.lt_succ_self _⟩

end TothUnitaryModel
