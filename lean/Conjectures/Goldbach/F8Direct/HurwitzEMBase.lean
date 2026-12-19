import Mathlib
import AnalyticNumberTheory.AnalyticTools.Transforms
import AnalyticNumberTheory.AnalyticTools.Summation.EulerMaclaurin

/- Source: lixiang90/AnalyticNumberTheory, Apache-2.0.
   Complete analytic continuation proofs from AsymptoticsAndMeans. -/

open Complex Real Filter MeasureTheory Set Asymptotics
open scoped Topology Nat ComplexConjugate
open AnalyticNumberTheory.AnalyticTools
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.RiemannZeta

section Helpers

private lemma isPathConnected_re_gt_sdiff_one' {σ₀ : ℝ} (hσ₀ : σ₀ < 1) :
    IsPathConnected {s : ℂ | σ₀ < s.re ∧ s ≠ 1} := by
  let U : Set ℂ := {s : ℂ | σ₀ < s.re ∧ s ≠ 1}
  have h2 : (2 : ℂ) ∈ U := ⟨by norm_num; linarith, by norm_num⟩
  refine ⟨(2 : ℂ), h2, fun {z} hz ↦ ?_⟩
  have hz_re : σ₀ < z.re := hz.1
  have hz_ne : z ≠ 1 := hz.2
  by_cases him : z.im ≠ 0
  · let γ : unitInterval → ℂ := fun t ↦ ((1 - (t : ℝ) : ℝ) : ℂ) * 2 + ((t : ℝ) : ℂ) * z
    refine ⟨⟨⟨γ, by fun_prop⟩, by simp [γ], by simp [γ]⟩, fun t ↦ ?_⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    refine ⟨?_, ?_⟩
    · change σ₀ < (γ t).re
      simp only [γ, add_re, mul_re, ofReal_re, ofReal_im, re_ofNat, im_ofNat, mul_zero, sub_zero,
        zero_mul]
      rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
      · rw [← ht_zero]; linarith
      · have h1 : (1 - (t : ℝ)) * σ₀ ≤ (1 - (t : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h2' : (t : ℝ) * σ₀ < (t : ℝ) * z.re := mul_lt_mul_of_pos_left hz_re ht_pos
        linarith
    · intro hEq
      have hEq' : γ t = 1 := hEq
      have hIm : (γ t).im = (1 : ℂ).im := congrArg Complex.im hEq'
      simp only [γ, add_im, mul_im, ofReal_re, ofReal_im, im_ofNat, mul_zero, zero_mul, add_zero,
        one_im, zero_add, mul_eq_zero] at hIm
      rcases hIm with ht_zero | him_zero
      · have h21 : (2 : ℂ) = 1 := calc
          (2 : ℂ) = γ t := by simp [γ, ht_zero]
          _ = 1 := hEq'
        exact absurd h21 (by norm_num)
      · exact him him_zero
  · push Not at him
    let mid : ℂ := (2 : ℂ) + I
    have hpath1 : JoinedIn U (2 : ℂ) mid := by
      refine ⟨⟨⟨fun t : unitInterval ↦ (2 : ℂ) + ((t : ℝ) : ℂ) * I, by fun_prop⟩,
        by simp, by simp [mid]⟩, fun t ↦ ?_⟩
      refine ⟨by simp; linarith, ?_⟩
      intro hEq
      have hRe := congrArg Complex.re hEq
      simp at hRe
    have hpath2 : JoinedIn U mid z := by
      let γ : unitInterval → ℂ := fun t ↦ ((1 - (t : ℝ) : ℝ) : ℂ) * mid + ((t : ℝ) : ℂ) * z
      refine ⟨⟨⟨γ, by fun_prop⟩, by simp [γ], by simp [γ]⟩, fun t ↦ ?_⟩
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      refine ⟨?_, ?_⟩
      · change σ₀ < (γ t).re
        simp only [γ, mid, add_re, mul_re, ofReal_re, ofReal_im, re_ofNat, I_re, add_zero,
          zero_mul, sub_zero]
        rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
        · rw [← ht_zero]; linarith
        · have h1 : (1 - (t : ℝ)) * σ₀ ≤ (1 - (t : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have h2' : (t : ℝ) * σ₀ < (t : ℝ) * z.re := mul_lt_mul_of_pos_left hz_re ht_pos
          linarith
      · intro hEq
        have hEq' : γ t = 1 := hEq
        rcases eq_or_lt_of_le ht1 with ht_one | ht_lt
        · have hEnd : γ t = z := by simp [γ, ht_one]
          exact hz_ne (hEnd ▸ hEq')
        · have hIm : (γ t).im = (1 : ℂ).im := congrArg Complex.im hEq'
          simp [γ, mid, him] at hIm
          linarith
    exact hpath1.trans hpath2

/-- Derivative of a shifted Dirichlet monomial on the positive real axis. -/
lemma cpow_shift_hasDerivAt {t a : ℝ} (hta : 0 < t + a) (c : ℂ) :
    HasDerivAt (fun u : ℝ ↦ ((u + a : ℝ) : ℂ) ^ c) (c * ((t + a : ℝ) : ℂ) ^ (c - 1)) t := by
  have hmem : ((t + a : ℝ) : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hta
  have hc : HasDerivAt (fun z : ℂ ↦ z ^ c) (c * ((t + a : ℝ) : ℂ) ^ (c - 1)) ((t + a : ℝ) : ℂ) :=
    (Complex.hasStrictDerivAt_cpow_const hmem).hasDerivAt
  have hr : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ c) (c * ((t + a : ℝ) : ℂ) ^ (c - 1)) (t + a) :=
    hc.comp_ofReal
  have hres := hr.scomp t ((hasDerivAt_id t).add_const a)
  rw [one_smul] at hres
  exact hres

private lemma cpow_shift_continuousOn {a₀ b c₀ : ℝ} (hpos : 0 < a₀ + c₀) (z : ℂ) :
    ContinuousOn (fun u : ℝ ↦ ((u + c₀ : ℝ) : ℂ) ^ z) (Set.Icc a₀ b) := by
  refine continuousOn_of_forall_continuousAt fun u hu ↦ ?_
  exact (cpow_shift_hasDerivAt (by linarith [hu.1]) z).continuousAt

private lemma integral_cpow_shift_ofReal_eq {a₀ b c₀ : ℝ} (hpos : 0 < a₀ + c₀) (hab : a₀ ≤ b)
    {s : ℂ} (hs : s ≠ 1) :
    ∫ u in a₀..b, ((u + c₀ : ℝ) : ℂ) ^ (-s) =
      (((b + c₀ : ℝ) : ℂ) ^ (1 - s) - ((a₀ + c₀ : ℝ) : ℂ) ^ (1 - s)) / (1 - s) := by
  have hne : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hderiv : ∀ u ∈ Set.uIcc a₀ b,
      HasDerivAt (fun x : ℝ ↦ ((x + c₀ : ℝ) : ℂ) ^ (1 - s) / (1 - s))
        (((u + c₀ : ℝ) : ℂ) ^ (-s)) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hd := (cpow_shift_hasDerivAt (t := u) (a := c₀) (by linarith [hu.1, hpos]) (1 - s)).div_const (1 - s)
    rw [show (1 - s) - 1 = -s by ring, mul_div_cancel_left₀ _ hne] at hd
    exact hd
  have hint : IntervalIntegrable (fun u : ℝ ↦ ((u + c₀ : ℝ) : ℂ) ^ (-s)) volume a₀ b :=
    (cpow_shift_continuousOn hpos (-s)).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

private lemma euler_maclaurin_Icc_complex {M N : ℕ} (hMN : M ≤ N)
    {f f' : ℝ → ℂ}
    (hf : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (M : ℝ) N)) :
    ∑ n ∈ Finset.Icc M N, f (n : ℝ) =
      (∫ t in (M : ℝ)..N, f t) + (f M + f N) / 2 +
        ∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * f' t := by
  have hle : (M : ℝ) ≤ N := Nat.cast_le.mpr hMN
  have hre_em := euler_maclaurin_first_order_Icc hMN
    (fun t ht ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf t ht))
    (Complex.continuous_re.comp_continuousOn hf')
  have him_em := euler_maclaurin_first_order_Icc hMN
    (fun t ht ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hf t ht))
    (Complex.continuous_im.comp_continuousOn hf')
  have hf_cont : ContinuousOn f (Set.Icc (M : ℝ) N) :=
    fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hf_int : IntervalIntegrable f volume (M : ℝ) N := hf_cont.intervalIntegrable_of_Icc hle
  have hsaw_int : IntervalIntegrable (fun t ↦ (sawtooth t : ℂ) * f' t) volume (M : ℝ) N := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    refine Integrable.mono' (hf'.norm.integrableOn_Icc.const_mul (1 / 2)) ?_ ?_
    · exact ((Complex.continuous_ofReal.aestronglyMeasurable.comp_measurable
        (measurable_fract.sub_const _)).mul (hf'.aestronglyMeasurable measurableSet_Icc))
    · filter_upwards with t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (sawtooth_abs_le t) (norm_nonneg _)
  have hint_re1 := Complex.reCLM.intervalIntegral_comp_comm hf_int
  have hint_im1 := Complex.imCLM.intervalIntegral_comp_comm hf_int
  have hint_re2 := Complex.reCLM.intervalIntegral_comp_comm hsaw_int
  have hint_im2 := Complex.imCLM.intervalIntegral_comp_comm hsaw_int
  apply Complex.ext
  · simp only [Complex.add_re, Complex.div_ofNat_re, Complex.re_sum]
    have h1 : (∫ t in (M : ℝ)..N, f t).re = Complex.reCLM (∫ t in (M : ℝ)..N, f t) := rfl
    have h2 : (∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * f' t).re =
        Complex.reCLM (∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * f' t) := rfl
    rw [h1, h2, ← hint_re1, ← hint_re2]
    simpa [Complex.reCLM_apply] using hre_em
  · simp only [Complex.add_im, Complex.div_ofNat_im, Complex.im_sum]
    have h1 : (∫ t in (M : ℝ)..N, f t).im = Complex.imCLM (∫ t in (M : ℝ)..N, f t) := rfl
    have h2 : (∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * f' t).im =
        Complex.imCLM (∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * f' t) := rfl
    rw [h1, h2, ← hint_im1, ← hint_im2]
    simpa [Complex.imCLM_apply] using him_em

private lemma euler_maclaurin_Ioc_complex' {M N : ℕ} (hMN : M ≤ N)
    {f f' : ℝ → ℂ}
    (hf : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (M : ℝ) N)) :
    ∑ n ∈ Finset.Ioc M N, f (n : ℝ) =
      (∫ t in (M : ℝ)..N, f t) + (f N - f M) / 2 +
        ∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * f' t := by
  have h := euler_maclaurin_Icc_complex hMN hf hf'
  rw [Finset.Icc_eq_cons_Ioc hMN, Finset.sum_cons] at h
  linear_combination h

private lemma integral_bernoulliKernel_one_mul_eq_sub_complex'' {M N : ℕ} (hMN : M ≤ N)
    {g g' : ℝ → ℂ}
    (hg : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Set.Icc (M : ℝ) N)) :
    ∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * g t =
      ((1 / 12 : ℂ) * g N - (1 / 12 : ℂ) * g M) -
        ∫ t in (M : ℝ)..N, (bernoulliKernel 2 t : ℂ) * g' t := by
  have hle : (M : ℝ) ≤ N := Nat.cast_le.mpr hMN
  have hre_deriv : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt (fun x ↦ (g x).re) (g' t).re t :=
    fun t ht ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hg t ht)
  have him_deriv : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt (fun x ↦ (g x).im) (g' t).im t :=
    fun t ht ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hg t ht)
  have hre_cont : ContinuousOn (fun x ↦ (g' x).re) (Set.Icc (M : ℝ) N) :=
    Complex.continuous_re.comp_continuousOn hg'
  have him_cont : ContinuousOn (fun x ↦ (g' x).im) (Set.Icc (M : ℝ) N) :=
    Complex.continuous_im.comp_continuousOn hg'
  have hre_ibp := integral_bernoulliKernel_mul_eq_sub (j := 1) le_rfl hle hre_deriv hre_cont
  have him_ibp := integral_bernoulliKernel_mul_eq_sub (j := 1) le_rfl hle him_deriv him_cont
  simp only [bernoulliKernel_one] at hre_ibp him_ibp
  have hg_cont : ContinuousOn g (Set.Icc (M : ℝ) N) :=
    fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  have h_int1 : IntervalIntegrable (fun t ↦ (sawtooth t : ℂ) * g t) volume (M : ℝ) N := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    refine Integrable.mono' (hg_cont.norm.integrableOn_Icc.const_mul (1 / 2)) ?_ ?_
    · exact ((Complex.continuous_ofReal.aestronglyMeasurable.comp_measurable
        (measurable_fract.sub_const _)).mul (hg_cont.aestronglyMeasurable measurableSet_Icc))
    · filter_upwards with t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (sawtooth_abs_le t) (norm_nonneg _)
  have h_int2 : IntervalIntegrable (fun t ↦ (bernoulliKernel 2 t : ℂ) * g' t) volume (M : ℝ) N := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    exact (Complex.continuous_ofReal.comp (continuous_bernoulliKernel (by norm_num))).continuousOn.mul hg'
  have hint_re1 := Complex.reCLM.intervalIntegral_comp_comm h_int1
  have hint_im1 := Complex.imCLM.intervalIntegral_comp_comm h_int1
  have hint_re2 := Complex.reCLM.intervalIntegral_comp_comm h_int2
  have hint_im2 := Complex.imCLM.intervalIntegral_comp_comm h_int2
  apply Complex.ext
  · have h1 : (∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * g t).re =
        Complex.reCLM (∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * g t) := rfl
    have h2 : (∫ t in (M : ℝ)..N, (bernoulliKernel 2 t : ℂ) * g' t).re =
        Complex.reCLM (∫ t in (M : ℝ)..N, (bernoulliKernel 2 t : ℂ) * g' t) := rfl
    rw [h1, ← hint_re1]
    simp only [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.div_ofNat_im, Complex.one_im, zero_div, zero_mul, sub_zero]
    rw [h2, ← hint_re2]
    simpa [Complex.reCLM_apply] using hre_ibp
  · have h1 : (∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * g t).im =
        Complex.imCLM (∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * g t) := rfl
    have h2 : (∫ t in (M : ℝ)..N, (bernoulliKernel 2 t : ℂ) * g' t).im =
        Complex.imCLM (∫ t in (M : ℝ)..N, (bernoulliKernel 2 t : ℂ) * g' t) := rfl
    rw [h1, ← hint_im1]
    simp only [Complex.sub_im, Complex.mul_im, Complex.div_ofNat_re, Complex.one_re,
      Complex.div_ofNat_im, Complex.one_im, zero_div, zero_mul, add_zero]
    rw [h2, ← hint_im2]
    simpa [Complex.imCLM_apply] using him_ibp

private lemma integrableOn_shift_rpow_Ioi {a₀ a : ℝ} (ha₀ : 0 ≤ a₀) (ha : 0 < a) {r : ℝ}
    (hr : r < -1) :
    IntegrableOn (fun u : ℝ ↦ (u + a) ^ r) (Set.Ioi a₀) := by
  let b : ℝ := max a₀ 1
  have hb1 : 1 ≤ b := le_max_right _ _
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have ha0_le_b : a₀ ≤ b := le_max_left _ _
  have h1 : IntegrableOn (fun u : ℝ ↦ (u + a) ^ r) (Set.Ioc a₀ b) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ (u + a) ^ r) (Set.Icc a₀ b) := by
      refine continuousOn_of_forall_continuousAt fun u hu ↦ ?_
      have hpos : 0 < u + a := by linarith [hu.1]
      exact (continuousAt_id.add continuousAt_const).rpow_const (Or.inl hpos.ne')
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun u : ℝ ↦ (u + a) ^ r) (Set.Ioi b) := by
    have hdom : IntegrableOn (fun u : ℝ ↦ u ^ r) (Set.Ioi b) := integrableOn_Ioi_rpow_of_lt hr hb_pos
    refine Integrable.mono' hdom ?_ ?_
    · refine (continuousOn_of_forall_continuousAt fun u hu ↦ ?_).aestronglyMeasurable measurableSet_Ioi
      have hbu : b < u := hu
      have hpos : 0 < u + a := by linarith
      exact (continuousAt_id.add continuousAt_const).rpow_const (Or.inl hpos.ne')
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hbu : b < u := hu
      have hu_pos : 0 < u := lt_trans hb_pos hbu
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.rpow_le_rpow_of_nonpos hu_pos (by linarith) (by linarith : r ≤ 0)
  rw [← Set.Ioc_union_Ioi_eq_Ioi ha0_le_b]
  exact h1.union h2

private lemma integral_shift_rpow_Ioi {a₀ a : ℝ} (ha₀ : 0 ≤ a₀) (ha : 0 < a) {r : ℝ}
    (hr : 1 < r) :
    ∫ u in Set.Ioi a₀, (u + a) ^ (-r) = (a₀ + a) ^ (1 - r) / (r - 1) := by
  have hint := integrableOn_shift_rpow_Ioi ha₀ ha (by linarith : -r < -1)
  have htend : Tendsto (fun R : ℝ ↦ ∫ u in a₀..R, (u + a) ^ (-r)) atTop
      (𝓝 (∫ u in Set.Ioi a₀, (u + a) ^ (-r))) :=
    intervalIntegral_tendsto_integral_Ioi a₀ hint tendsto_id
  have hcalc : ∀ R : ℝ, a₀ ≤ R →
      ∫ u in a₀..R, (u + a) ^ (-r) =
        ((a₀ + a) ^ (1 - r) - (R + a) ^ (1 - r)) / (r - 1) := by
    intro R hR
    rw [intervalIntegral.integral_comp_add_right (fun v : ℝ ↦ v ^ (-r)) a]
    rw [integral_rpow (Or.inr ⟨by linarith, fun h ↦ by
      rw [Set.uIcc_of_le (by linarith : a₀ + a ≤ R + a)] at h
      linarith [h.1]⟩)]
    have hexp : -r + 1 = 1 - r := by ring
    rw [hexp]
    field_simp [show r - 1 ≠ 0 by linarith, show 1 - r ≠ 0 by linarith]
    ring
  have hlim : Tendsto (fun R : ℝ ↦ ((a₀ + a) ^ (1 - r) - (R + a) ^ (1 - r)) / (r - 1))
      atTop (𝓝 ((a₀ + a) ^ (1 - r) / (r - 1))) := by
    have hadd : Tendsto (fun R : ℝ ↦ R + a) atTop atTop :=
      tendsto_atTop_add_const_right atTop a tendsto_id
    have hr' : Tendsto (fun R : ℝ ↦ (R + a) ^ (1 - r)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < r - 1)).comp hadd).congr fun R ↦ by
        dsimp; rw [show -(r - 1) = 1 - r by ring]
    simpa using (tendsto_const_nhds (x := (a₀ + a) ^ (1 - r)).sub hr').div_const (r - 1)
  exact tendsto_nhds_unique htend (hlim.congr' (by
    filter_upwards [eventually_ge_atTop a₀] with R hR; exact (hcalc R hR).symm))

private lemma integrableOn_sawtooth_shift_cpow_Ioi {a₀ a : ℝ} (ha₀ : 0 ≤ a₀) (ha : 0 < a)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ ↦ (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)) (Set.Ioi a₀) := by
  have hpow_int : IntegrableOn (fun u : ℝ ↦ (1 / 2 : ℝ) * (u + a) ^ (-s.re - 1)) (Set.Ioi a₀) :=
    (integrableOn_shift_rpow_Ioi ha₀ ha (by linarith)).const_mul (1 / 2)
  refine Integrable.mono' hpow_int ?_ ?_
  · have hmeas_saw : Measurable fun u : ℝ ↦ (sawtooth u : ℂ) :=
      Complex.continuous_ofReal.measurable.comp (measurable_fract.sub_const _)
    have hcont_pow : ContinuousOn (fun u : ℝ ↦ ((u + a : ℝ) : ℂ) ^ (-s - 1)) (Set.Ioi a₀) :=
      continuousOn_of_forall_continuousAt fun u hu ↦ by
        have hu_gt : a₀ < u := hu
        exact (cpow_shift_hasDerivAt (by linarith) (-s - 1)).continuousAt
    exact (hmeas_saw.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
      (hcont_pow.aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_gt : a₀ < u := hu
    have hu_pos : 0 < u + a := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    simp only [sub_re, neg_re, one_re]
    exact mul_le_mul (sawtooth_abs_le u) le_rfl (by positivity) (by positivity)

/-- Absolute convergence of the second Euler–Maclaurin remainder for Hurwitz zeta. -/
lemma integrableOn_bernoulliKernel_two_shift_cpow_Ioi {a₀ a : ℝ} (ha₀ : 0 ≤ a₀) (ha : 0 < a)
    {s : ℂ} (hs : -1 < s.re) :
    IntegrableOn (fun u : ℝ ↦ (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2))
      (Set.Ioi a₀) := by
  have hpow_int : IntegrableOn (fun u : ℝ ↦ (1 / 12 : ℝ) * (u + a) ^ (-s.re - 2)) (Set.Ioi a₀) :=
    (integrableOn_shift_rpow_Ioi ha₀ ha (by linarith)).const_mul (1 / 12)
  refine Integrable.mono' hpow_int ?_ ?_
  · have hcont_b2 : Continuous fun u : ℝ ↦ (bernoulliKernel 2 u : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_bernoulliKernel (by norm_num))
    have hcont_pow : ContinuousOn (fun u : ℝ ↦ ((u + a : ℝ) : ℂ) ^ (-s - 2)) (Set.Ioi a₀) :=
      continuousOn_of_forall_continuousAt fun u hu ↦ by
        have hu_gt : a₀ < u := hu
        exact (cpow_shift_hasDerivAt (by linarith) (-s - 2)).continuousAt
    exact (hcont_b2.continuousOn.mul hcont_pow).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_gt : a₀ < u := hu
    have hu_pos : 0 < u + a := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    simp only [sub_re, neg_re, re_ofNat]
    exact mul_le_mul (bernoulliKernel_two_abs_le u) le_rfl (by positivity) (by positivity)

private lemma shift_Ioi_integral_sawtooth {N : ℕ} {a : ℝ} (z : ℂ) :
    ∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 1) =
      ∫ v in Set.Ioi ((N : ℝ) + a), (sawtooth (v - a) : ℂ) * (v : ℂ) ^ (-z - 1) := by
  have hmp : MeasurePreserving (fun v : ℝ ↦ v - a) volume volume :=
    measurePreserving_sub_right volume a
  have hset : (fun v : ℝ ↦ v - a) ⁻¹' Set.Ioi (N : ℝ) = Set.Ioi ((N : ℝ) + a) := by
    ext v; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
  rw [← hset]
  simpa [sub_add_cancel] using (MeasurePreserving.setIntegral_preimage_emb hmp
    (measurableEmbedding_subRight a)
    (fun u : ℝ ↦ (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 1))
    (Set.Ioi (N : ℝ))).symm

private lemma shift_Ioi_integral_bernoulliKernel_two {N : ℕ} {a : ℝ} (z : ℂ) :
    ∫ u in Set.Ioi (N : ℝ), (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 2) =
      ∫ v in Set.Ioi ((N : ℝ) + a), (bernoulliKernel 2 (v - a) : ℂ) * (v : ℂ) ^ (-z - 2) := by
  have hmp : MeasurePreserving (fun v : ℝ ↦ v - a) volume volume :=
    measurePreserving_sub_right volume a
  have hset : (fun v : ℝ ↦ v - a) ⁻¹' Set.Ioi (N : ℝ) = Set.Ioi ((N : ℝ) + a) := by
    ext v; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
  rw [← hset]
  simpa [sub_add_cancel] using (MeasurePreserving.setIntegral_preimage_emb hmp
    (measurableEmbedding_subRight a)
    (fun u : ℝ ↦ (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 2))
    (Set.Ioi (N : ℝ))).symm

private lemma differentiableOn_integral_sawtooth_shift (N : ℕ) {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1))
      {s : ℂ | 0 < s.re} := by
  have hNa_pos : (0 : ℝ) < (N : ℝ) + a := by positivity
  let f : ℝ → ℂ := Set.indicator (Set.Ioi ((N : ℝ) + a)) (fun v : ℝ ↦ (sawtooth (v - a) : ℂ))
  have hf_loc : LocallyIntegrableOn f (Set.Ioi 0) := by
    have hm : Measurable f :=
      Measurable.indicator (Complex.continuous_ofReal.measurable.comp
        ((measurable_fract.sub_const _).comp (measurable_id.sub_const a))) measurableSet_Ioi
    have hloc : LocallyIntegrable f volume := by
      refine (locallyIntegrable_const (1 / 2 : ℝ)).mono hm.aestronglyMeasurable
        (Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_of_nonneg (by norm_num)]
      by_cases hv : (N : ℝ) + a < v
      · simpa [f, hv, Complex.norm_real, Real.norm_eq_abs] using sawtooth_abs_le (v - a)
      · simp [f, hv]
    exact hloc.locallyIntegrableOn _
  have hf_top : f =O[atTop] (fun u : ℝ ↦ u ^ (0 : ℝ)) := by
    refine IsBigO.of_bound (1 / 2) ?_
    filter_upwards [eventually_gt_atTop ((N : ℝ) + a)] with v hv
    simpa [f, hv, Complex.norm_real, Real.norm_eq_abs] using sawtooth_abs_le (v - a)
  intro s hs
  let b : ℝ := -(s.re + 1)
  have hf_bot : f =O[𝓝[>] 0] (fun u : ℝ ↦ u ^ (-b)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT hNa_pos] with v hv
    have hvNa : ¬ (N : ℝ) + a < v := not_lt.mpr hv.2.le
    simp [f, hvNa]
  have hmel := mellin_differentiableOn_strip (a := 0) (b := b) hf_loc hf_top hf_bot
  have hstrip : -s ∈ {z : ℂ | b < z.re ∧ z.re < 0} := by
    have hs_gt : 0 < s.re := hs
    simp only [Set.mem_ofPred_eq, neg_re, b]
    exact ⟨by linarith, by linarith⟩
  have hdiff := (hmel (-s) hstrip).differentiableAt (by
    exact ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds hstrip)
  have hcomp : DifferentiableAt ℂ (fun z : ℂ ↦ mellin f (-z)) s :=
    DifferentiableAt.comp (g := mellin f) (f := fun z : ℂ ↦ -z) s hdiff (hasDerivAt_neg s).differentiableAt
  have heq :
      (fun z : ℂ ↦ ∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 1)) =
        fun z : ℂ ↦ mellin f (-z) := by
    ext z
    rw [shift_Ioi_integral_sawtooth z, mellin]
    have hcongr : Set.EqOn
        (fun v : ℝ ↦ (v : ℂ) ^ (-z - 1) • f v)
        (Set.indicator (Set.Ioi ((N : ℝ) + a))
          (fun v : ℝ ↦ (sawtooth (v - a) : ℂ) * (v : ℂ) ^ (-z - 1)))
        (Set.Ioi (0 : ℝ)) := by
      intro v _
      by_cases hv : (N : ℝ) + a < v
      · simp [f, Set.mem_Ioi, hv, smul_eq_mul, mul_comm]
      · simp [f, Set.mem_Ioi, hv]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hNa_pos.le)]
  rw [heq]
  exact hcomp.differentiableWithinAt

private lemma differentiableOn_integral_bernoulliKernel_two_shift (N : ℕ) {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦
        ∫ u in Set.Ioi (N : ℝ), (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2))
      {s : ℂ | -1 < s.re} := by
  have hNa_pos : (0 : ℝ) < (N : ℝ) + a := by positivity
  let f : ℝ → ℂ := Set.indicator (Set.Ioi ((N : ℝ) + a)) (fun v : ℝ ↦ (bernoulliKernel 2 (v - a) : ℂ))
  have hf_loc : LocallyIntegrableOn f (Set.Ioi 0) := by
    have hcont : Continuous (fun v : ℝ ↦ (bernoulliKernel 2 (v - a) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_bernoulliKernel (by norm_num)).comp (continuous_sub_right a))
    have hloc : LocallyIntegrable f volume := by
      refine (locallyIntegrable_const (1 / 12 : ℝ)).mono
        (hcont.measurable.indicator measurableSet_Ioi).aestronglyMeasurable
        (Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_of_nonneg (by norm_num)]
      by_cases hv : (N : ℝ) + a < v
      · simpa [f, hv, Complex.norm_real, Real.norm_eq_abs] using bernoulliKernel_two_abs_le (v - a)
      · simp [f, hv]
    exact hloc.locallyIntegrableOn _
  have hf_top : f =O[atTop] (fun u : ℝ ↦ u ^ (0 : ℝ)) := by
    refine IsBigO.of_bound (1 / 12) ?_
    filter_upwards [eventually_gt_atTop ((N : ℝ) + a)] with v hv
    simpa [f, hv, Complex.norm_real, Real.norm_eq_abs] using bernoulliKernel_two_abs_le (v - a)
  intro s hs
  let b : ℝ := -(s.re + 2)
  have hf_bot : f =O[𝓝[>] 0] (fun u : ℝ ↦ u ^ (-b)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT hNa_pos] with v hv
    have hvNa : ¬ (N : ℝ) + a < v := not_lt.mpr hv.2.le
    simp [f, hvNa]
  have hmel := mellin_differentiableOn_strip (a := 0) (b := b) hf_loc hf_top hf_bot
  have hstrip : -s - 1 ∈ {z : ℂ | b < z.re ∧ z.re < 0} := by
    have hs_gt : -1 < s.re := hs
    simp only [Set.mem_ofPred_eq, sub_re, neg_re, one_re, b]
    exact ⟨by linarith, by linarith⟩
  have hdiff := (hmel (-s - 1) hstrip).differentiableAt (by
    exact ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds hstrip)
  have hcomp : DifferentiableAt ℂ (fun z : ℂ ↦ mellin f (-z - 1)) s :=
    DifferentiableAt.comp (g := mellin f) (f := fun z : ℂ ↦ -z - 1) s hdiff
      ((hasDerivAt_neg s).differentiableAt.sub_const 1)
  have heq :
      (fun z : ℂ ↦
        ∫ u in Set.Ioi (N : ℝ), (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 2)) =
        fun z : ℂ ↦ mellin f (-z - 1) := by
    ext z
    rw [shift_Ioi_integral_bernoulliKernel_two z, mellin]
    have hcongr : Set.EqOn
        (fun v : ℝ ↦ (v : ℂ) ^ ((-z - 1) - 1) • f v)
        (Set.indicator (Set.Ioi ((N : ℝ) + a))
          (fun v : ℝ ↦ (bernoulliKernel 2 (v - a) : ℂ) * (v : ℂ) ^ (-z - 2)))
        (Set.Ioi (0 : ℝ)) := by
      intro v _
      have hexp : (-z - 1) - 1 = -z - 2 := by ring
      by_cases hv : (N : ℝ) + a < v
      · simp [f, Set.mem_Ioi, hv, smul_eq_mul, mul_comm, hexp]
      · simp [f, Set.mem_Ioi, hv]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hNa_pos.le)]
  rw [heq]
  exact hcomp.differentiableWithinAt

end Helpers

section HurwitzEulerMaclaurin

/-- **First-order Euler–Maclaurin continuation** of `HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s`
to `0 < s.re` (`s ≠ 1`) for `a ∈ (0, 1]`. -/
theorem hurwitzZeta_eq_eulerMaclaurin_of_re_pos {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s =
      (a : ℂ) ^ (1 - s) / (s - 1) + (1 / 2 : ℂ) * (a : ℂ) ^ (-s) -
        s * ∫ u in Set.Ioi (0 : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  let L : ℂ → ℂ := HurwitzZeta.hurwitzZeta (a : UnitAddCircle)
  let R : ℂ → ℂ := fun z ↦ (a : ℂ) ^ (1 - z) / (z - 1) + (1 / 2 : ℂ) * (a : ℂ) ^ (-z) -
    z * ∫ u in Set.Ioi (0 : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 1)
  have ha_pos : 0 < a := ha.1
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  have hL_diff : DifferentiableOn ℂ L U := fun z hz ↦
    (HurwitzZeta.differentiableAt_hurwitzZeta (a : UnitAddCircle) hz.2).differentiableWithinAt
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re : IsOpen {z : ℂ | (0 : ℝ) < z.re}).inter
      (isOpen_ne : IsOpen {z : ℂ | z ≠ 1})
  have hL_an : AnalyticOnNhd ℂ L U := hL_diff.analyticOnNhd hU_open
  have hR_diff : DifferentiableOn ℂ R U := by
    intro z hz
    have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (a : ℂ) ^ (1 - w) / (w - 1)) z := by
      fun_prop (disch := first | exact hne | exact Or.inl ha_ne)
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 / 2 : ℂ) * (a : ℂ) ^ (-w)) z :=
      (differentiableAt_id.neg.const_cpow (Or.inl ha_ne)).const_mul _
    have hint : DifferentiableAt ℂ
        (fun w : ℂ ↦ ∫ u in Set.Ioi (0 : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-w - 1)) z :=
      (differentiableOn_integral_sawtooth_shift 0 ha_pos z hz.1).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz.1)
    have h3 : DifferentiableAt ℂ
        (fun w : ℂ ↦ w * ∫ u in Set.Ioi (0 : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-w - 1))
        z := differentiableAt_id.mul hint
    exact ((h1.add h2).sub h3).differentiableWithinAt
  have hR_an : AnalyticOnNhd ℂ R U := hR_diff.analyticOnNhd hU_open
  have h_gt_one : ∀ {z : ℂ}, 1 < z.re → L z = R z := by
    intro z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hz0 : 0 < z.re := lt_trans zero_lt_one hz
    have hem (M : ℕ) :
        ∑ n ∈ Finset.Icc 0 M, ((n : ℂ) + a) ^ (-z) =
          (((M : ℝ) + a : ℝ) : ℂ) ^ (1 - z) / (1 - z) - (a : ℂ) ^ (1 - z) / (1 - z) +
            ((a : ℂ) ^ (-z) + (((M : ℝ) + a : ℝ) : ℂ) ^ (-z)) / 2 -
            z * ∫ t in (0 : ℝ)..M, (sawtooth t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 1) := by
      have hf : ∀ t ∈ Set.Icc ((0 : ℕ) : ℝ) M,
          HasDerivAt (fun u : ℝ ↦ ((u + a : ℝ) : ℂ) ^ (-z))
            (-z * ((t + a : ℝ) : ℂ) ^ (-z - 1)) t := by
        intro t ht
        simp only [Nat.cast_zero] at ht
        exact cpow_shift_hasDerivAt (by linarith [ht.1]) (-z)
      have hf' : ContinuousOn (fun u : ℝ ↦ -z * ((u + a : ℝ) : ℂ) ^ (-z - 1))
          (Set.Icc ((0 : ℕ) : ℝ) M) := by
        simp only [Nat.cast_zero]
        exact continuousOn_const.mul (cpow_shift_continuousOn (by linarith) (-z - 1))
      have h_em := euler_maclaurin_Icc_complex (Nat.zero_le M) hf hf'
      simp only [Nat.cast_zero, zero_add] at h_em
      rw [integral_cpow_shift_ofReal_eq (by linarith) (Nat.cast_nonneg M) hz1] at h_em
      simp only [zero_add] at h_em
      have hpull : ∫ t in (0 : ℝ)..M, (sawtooth t : ℂ) * (-z * ((t + a : ℝ) : ℂ) ^ (-z - 1)) =
          -z * ∫ t in (0 : ℝ)..M, (sawtooth t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 1) := by
        have hcongr : (fun t : ℝ ↦ (sawtooth t : ℂ) * (-z * ((t + a : ℝ) : ℂ) ^ (-z - 1))) =
            fun t : ℝ ↦ (-z) * ((sawtooth t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 1)) := by
          ext t; ring
        rw [hcongr, intervalIntegral.integral_const_mul]
      rw [hpull] at h_em
      have hcast_sum : ∑ n ∈ Finset.Icc 0 M, (((n : ℝ) + a : ℝ) : ℂ) ^ (-z) =
          ∑ n ∈ Finset.Icc 0 M, ((n : ℂ) + a) ^ (-z) :=
        Finset.sum_congr rfl fun n _ ↦ by push_cast; rfl
      rw [hcast_sum] at h_em
      linear_combination h_em
    have hsum_lim : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 0 M, ((n : ℂ) + a) ^ (-z))
        atTop (𝓝 (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) z)) := by
      have hhas := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨ha.1.le, ha.2⟩ hz
      refine (hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun M ↦ ?_
      have hrg : Finset.Icc 0 M = Finset.range (M + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
      rw [Function.comp_apply, hrg]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [one_div, cpow_neg]
    have hpow1 : Tendsto (fun M : ℕ ↦ (((M : ℝ) + a : ℝ) : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hadd : Tendsto (fun M : ℕ ↦ (M : ℝ) + a) atTop atTop :=
        tendsto_atTop_add_const_right atTop a tendsto_natCast_atTop_atTop
      have hreal : Tendsto (fun M : ℕ ↦ ((M : ℝ) + a) ^ (1 - z.re)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : 0 < z.re - 1)).comp hadd).congr fun M ↦ by
          dsimp; rw [show -(z.re - 1) = 1 - z.re by ring]
      refine hreal.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with M _
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), sub_re, one_re]
    have hpow2 : Tendsto (fun M : ℕ ↦ (((M : ℝ) + a : ℝ) : ℂ) ^ (-z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hadd : Tendsto (fun M : ℕ ↦ (M : ℝ) + a) atTop atTop :=
        tendsto_atTop_add_const_right atTop a tendsto_natCast_atTop_atTop
      have hreal : Tendsto (fun M : ℕ ↦ ((M : ℝ) + a) ^ (-z.re)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hz0).comp hadd
      refine hreal.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with M _
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
    have hint_lim : Tendsto
        (fun M : ℕ ↦ ∫ t in (0 : ℝ)..M, (sawtooth t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 1))
        atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 1))) :=
      (intervalIntegral_tendsto_integral_Ioi 0
        (integrableOn_sawtooth_shift_cpow_Ioi le_rfl ha_pos hz0) tendsto_id).comp
        tendsto_natCast_atTop_atTop
    have hrhs_lim : Tendsto (fun M : ℕ ↦
        (((M : ℝ) + a : ℝ) : ℂ) ^ (1 - z) / (1 - z) - (a : ℂ) ^ (1 - z) / (1 - z) +
          ((a : ℂ) ^ (-z) + (((M : ℝ) + a : ℝ) : ℂ) ^ (-z)) / 2 -
          z * ∫ t in (0 : ℝ)..M, (sawtooth t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 1))
        atTop (𝓝 (R z)) := by
      have hlim1 : Tendsto (fun M : ℕ ↦
          (((M : ℝ) + a : ℝ) : ℂ) ^ (1 - z) / (1 - z) - (a : ℂ) ^ (1 - z) / (1 - z) +
            ((a : ℂ) ^ (-z) + (((M : ℝ) + a : ℝ) : ℂ) ^ (-z)) / 2)
          atTop (𝓝 (0 / (1 - z) - (a : ℂ) ^ (1 - z) / (1 - z) + ((a : ℂ) ^ (-z) + 0) / 2)) :=
        ((hpow1.div_const (1 - z)).sub_const _).add ((tendsto_const_nhds.add hpow2).div_const 2)
      have hlim2 := hlim1.sub (hint_lim.const_mul z)
      refine hlim2.trans_eq (congrArg 𝓝 ?_)
      dsimp only [R]
      have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
      have hne' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      field_simp [hne, hne']
      ring
    exact tendsto_nhds_unique hsum_lim (hrhs_lim.congr fun M ↦ (hem M).symm)
  have h2mem : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hev : L =ᶠ[𝓝 (2 : ℂ)] R := by
    have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hopen] with z hz
    exact h_gt_one hz
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an
    (isPathConnected_re_gt_sdiff_one' (by norm_num : (0 : ℝ) < 1)).isConnected.isPreconnected
    h2mem hev ⟨hs, hs1⟩

/-- **Truncated Euler–Maclaurin continuation** of `HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s`
to `0 < s.re` (`s ≠ 1`) at any cutoff `N : ℕ` for `a ∈ (0, 1]`. -/
theorem hurwitzZeta_eq_eulerMaclaurin_Icc_of_re_pos {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) (N : ℕ)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s =
      ∑ n ∈ Finset.Icc 0 N, ((n : ℂ) + a) ^ (-s) -
        ((N : ℂ) + a) ^ (1 - s) / (1 - s) - (1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-s) -
        s * ∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1) := by
  have ha_pos : 0 < a := ha.1
  have h0 := hurwitzZeta_eq_eulerMaclaurin_of_re_pos ha hs hs1
  have hint_full := integrableOn_sawtooth_shift_cpow_Ioi le_rfl ha_pos hs
  have hIoi_split : ∫ u in Set.Ioi (0 : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1) =
      (∫ u in (0 : ℝ)..N, (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)) +
        ∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1) := by
    have hle : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hint_tail := hint_full.mono_set (Set.Ioi_subset_Ioi hle)
    rw [← Set.Ioc_union_Ioi_eq_Ioi hle, setIntegral_union Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hint_full.mono_set Set.Ioc_subset_Ioi_self) hint_tail,
      intervalIntegral.integral_of_le hle]
  have hf : ∀ t ∈ Set.Icc ((0 : ℕ) : ℝ) N,
      HasDerivAt (fun u : ℝ ↦ ((u + a : ℝ) : ℂ) ^ (-s))
        (-s * ((t + a : ℝ) : ℂ) ^ (-s - 1)) t := by
    intro t ht
    simp only [Nat.cast_zero] at ht
    exact cpow_shift_hasDerivAt (by linarith [ht.1]) (-s)
  have hf' : ContinuousOn (fun u : ℝ ↦ -s * ((u + a : ℝ) : ℂ) ^ (-s - 1))
      (Set.Icc ((0 : ℕ) : ℝ) N) := by
    simp only [Nat.cast_zero]
    exact continuousOn_const.mul (cpow_shift_continuousOn (by linarith [ha_pos] : 0 < (0 : ℝ) + a) (-s - 1))
  have h_em := euler_maclaurin_Ioc_complex' (Nat.zero_le N) hf hf'
  simp only [Nat.cast_zero, zero_add] at h_em
  rw [integral_cpow_shift_ofReal_eq (by linarith [ha_pos] : 0 < (0 : ℝ) + a)
    (Nat.cast_nonneg N) hs1] at h_em
  simp only [zero_add] at h_em
  have hpull : ∫ t in (0 : ℝ)..N, (sawtooth t : ℂ) * (-s * ((t + a : ℝ) : ℂ) ^ (-s - 1)) =
      -s * ∫ t in (0 : ℝ)..N, (sawtooth t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-s - 1) := by
    have hcongr : (fun t : ℝ ↦ (sawtooth t : ℂ) * (-s * ((t + a : ℝ) : ℂ) ^ (-s - 1))) =
        fun t : ℝ ↦ (-s) * ((sawtooth t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-s - 1)) := by
      ext t; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  rw [hpull] at h_em
  have hIcc : ∑ n ∈ Finset.Icc 0 N, ((n : ℂ) + a) ^ (-s) =
      (a : ℂ) ^ (-s) + ∑ n ∈ Finset.Ioc 0 N, ((n : ℂ) + a) ^ (-s) := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le N), Finset.sum_cons]
    simp
  rw [h0, hIoi_split, hIcc]
  have hne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hne' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hrecip : (a : ℂ) ^ (1 - s) / (s - 1) = -((a : ℂ) ^ (1 - s) / (1 - s)) := by
    field_simp [hne, hne']
    ring
  rw [hrecip]
  have hcast : ((N + a : ℝ) : ℂ) = (N : ℂ) + (a : ℂ) := by push_cast; rfl
  have hsum_cast : (∑ n ∈ Finset.Ioc 0 N, (((n : ℝ) + a : ℝ) : ℂ) ^ (-s)) =
      ∑ n ∈ Finset.Ioc 0 N, ((n : ℂ) + a) ^ (-s) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast; rfl
  rw [hcast, hsum_cast] at h_em
  linear_combination -h_em

/-- **Second-order Euler–Maclaurin continuation** of `HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s`
to `-1 < s.re` (`s ≠ 1`) at any cutoff `N : ℕ` for `a ∈ (0, 1]`. -/
theorem hurwitzZeta_eq_eulerMaclaurin_second_order_of_re_gt_neg_one
    {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) (N : ℕ) {s : ℂ} (hs : -1 < s.re) (hs1 : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s =
      ∑ n ∈ Finset.Icc 0 N, ((n : ℂ) + a) ^ (-s) -
        ((N : ℂ) + a) ^ (1 - s) / (1 - s) - (1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-s) +
        (1 / 12 : ℂ) * s * ((N : ℂ) + a) ^ (-s - 1) -
        s * (s + 1) * ∫ u in Set.Ioi (N : ℝ),
          (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2) := by
  let U : Set ℂ := {z : ℂ | -1 < z.re ∧ z ≠ 1}
  let L : ℂ → ℂ := HurwitzZeta.hurwitzZeta (a : UnitAddCircle)
  let R : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.Icc 0 N, ((n : ℂ) + a) ^ (-z) -
    ((N : ℂ) + a) ^ (1 - z) / (1 - z) - (1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-z) +
    (1 / 12 : ℂ) * z * ((N : ℂ) + a) ^ (-z - 1) -
    z * (z + 1) * ∫ u in Set.Ioi (N : ℝ),
      (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 2)
  have ha_pos : 0 < a := ha.1
  have hNa_pos : (0 : ℝ) < (N : ℝ) + a := by positivity
  have hNa_ne : ((N : ℂ) + a) ≠ 0 := by
    have : ((N : ℂ) + a) = (((N : ℝ) + a : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    exact Complex.ofReal_ne_zero.mpr hNa_pos.ne'
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re : IsOpen {z : ℂ | (-1 : ℝ) < z.re}).inter
      (isOpen_ne : IsOpen {z : ℂ | z ≠ 1})
  have hL_diff : DifferentiableOn ℂ L U := fun z hz ↦
    (HurwitzZeta.differentiableAt_hurwitzZeta (a : UnitAddCircle) hz.2).differentiableWithinAt
  have hL_an : AnalyticOnNhd ℂ L U := hL_diff.analyticOnNhd hU_open
  have hR_diff : DifferentiableOn ℂ R U := by
    intro z hz
    have hsum : DifferentiableAt ℂ
        (fun w : ℂ ↦ ∑ n ∈ Finset.Icc 0 N, ((n : ℂ) + a) ^ (-w)) z := by
      refine DifferentiableAt.fun_sum fun n _ ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) + a := by positivity
      have hne : ((n : ℂ) + a) ≠ 0 := by
        rw [show ((n : ℂ) + a) = (((n : ℝ) + a : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_ne_zero.mpr hn_pos.ne'
      exact differentiableAt_id.neg.const_cpow (Or.inl hne)
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ ((N : ℂ) + a) ^ (1 - w) / (1 - w)) z := by
      have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz.2.symm
      fun_prop (disch := first | exact hne | exact Or.inl hNa_ne)
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-w)) z :=
      (differentiableAt_id.neg.const_cpow (Or.inl hNa_ne)).const_mul _
    have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 / 12 : ℂ) * w * ((N : ℂ) + a) ^ (-w - 1)) z :=
      (differentiableAt_id.const_mul _).mul
        ((differentiableAt_id.neg.sub_const 1).const_cpow (Or.inl hNa_ne))
    have hint : DifferentiableAt ℂ
        (fun w : ℂ ↦ ∫ u in Set.Ioi (N : ℝ),
          (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-w - 2)) z :=
      (differentiableOn_integral_bernoulliKernel_two_shift N ha_pos z hz.1).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz.1)
    have h4 : DifferentiableAt ℂ
        (fun w : ℂ ↦ w * (w + 1) * ∫ u in Set.Ioi (N : ℝ),
          (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-w - 2)) z :=
      (differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul hint
    exact ((((hsum.sub h1).sub h2).add h3).sub h4).differentiableWithinAt
  have hR_an : AnalyticOnNhd ℂ R U := hR_diff.analyticOnNhd hU_open
  have h_pos : ∀ {z : ℂ}, 0 < z.re → z ≠ 1 → L z = R z := by
    intro z hz hz1
    have h1 := hurwitzZeta_eq_eulerMaclaurin_Icc_of_re_pos ha N hz hz1
    have hibp (M : ℕ) (hNM : N ≤ M) :
        ∫ t in (N : ℝ)..M, (sawtooth t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 1) =
          ((1 / 12 : ℂ) * (((M : ℝ) + a : ℝ) : ℂ) ^ (-z - 1) -
            (1 / 12 : ℂ) * (((N : ℝ) + a : ℝ) : ℂ) ^ (-z - 1)) +
            (z + 1) * ∫ t in (N : ℝ)..M,
              (bernoulliKernel 2 t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 2) := by
      have hg : ∀ t ∈ Set.Icc (N : ℝ) M,
          HasDerivAt (fun u : ℝ ↦ ((u + a : ℝ) : ℂ) ^ (-z - 1))
            ((-z - 1) * ((t + a : ℝ) : ℂ) ^ (-z - 2)) t := by
        intro t ht
        have hd := cpow_shift_hasDerivAt (t := t) (a := a)
          (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) N, ha_pos]) (-z - 1)
        rw [show (-z - 1) - 1 = -z - 2 by ring] at hd
        exact hd
      have hg' : ContinuousOn (fun u : ℝ ↦ (-z - 1) * ((u + a : ℝ) : ℂ) ^ (-z - 2))
          (Set.Icc (N : ℝ) M) :=
        continuousOn_const.mul (cpow_shift_continuousOn hNa_pos (-z - 2))
      have hres := integral_bernoulliKernel_one_mul_eq_sub_complex'' hNM hg hg'
      have hpull : ∫ t in (N : ℝ)..M,
          (bernoulliKernel 2 t : ℂ) * ((-z - 1) * ((t + a : ℝ) : ℂ) ^ (-z - 2)) =
          (-z - 1) * ∫ t in (N : ℝ)..M,
            (bernoulliKernel 2 t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 2) := by
        have hcongr :
            (fun t : ℝ ↦ (bernoulliKernel 2 t : ℂ) * ((-z - 1) * ((t + a : ℝ) : ℂ) ^ (-z - 2))) =
              fun t : ℝ ↦ (-z - 1) * ((bernoulliKernel 2 t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 2)) := by
          ext t; ring
        rw [hcongr, intervalIntegral.integral_const_mul]
      rw [hpull] at hres
      linear_combination hres
    have hint1 :
        Tendsto (fun M : ℕ ↦ ∫ t in (N : ℝ)..M, (sawtooth t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 1))
          atTop (𝓝 (∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 1))) :=
      (intervalIntegral_tendsto_integral_Ioi N
        (integrableOn_sawtooth_shift_cpow_Ioi (Nat.cast_nonneg N) ha_pos hz) tendsto_id).comp
        tendsto_natCast_atTop_atTop
    have hint2 : Tendsto (fun M : ℕ ↦
        ∫ t in (N : ℝ)..M, (bernoulliKernel 2 t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 2))
        atTop (𝓝 (∫ u in Set.Ioi (N : ℝ),
          (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 2))) :=
      (intervalIntegral_tendsto_integral_Ioi N
        (integrableOn_bernoulliKernel_two_shift_cpow_Ioi (Nat.cast_nonneg N) ha_pos (by linarith))
        tendsto_id).comp tendsto_natCast_atTop_atTop
    have hpowM : Tendsto (fun M : ℕ ↦ (((M : ℝ) + a : ℝ) : ℂ) ^ (-z - 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hadd : Tendsto (fun M : ℕ ↦ (M : ℝ) + a) atTop atTop :=
        tendsto_atTop_add_const_right atTop a tendsto_natCast_atTop_atTop
      have hreal : Tendsto (fun M : ℕ ↦ ((M : ℝ) + a) ^ (-z.re - 1)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : 0 < z.re + 1)).comp hadd).congr fun M ↦ by
          dsimp; rw [show -(z.re + 1) = -z.re - 1 by ring]
      refine hreal.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with M _
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), sub_re, neg_re, one_re]
    have hlim_rhs : Tendsto (fun M : ℕ ↦
        ((1 / 12 : ℂ) * (((M : ℝ) + a : ℝ) : ℂ) ^ (-z - 1) -
          (1 / 12 : ℂ) * (((N : ℝ) + a : ℝ) : ℂ) ^ (-z - 1)) +
          (z + 1) * ∫ t in (N : ℝ)..M,
            (bernoulliKernel 2 t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 2))
        atTop (𝓝 (-(1 / 12 : ℂ) * (((N : ℝ) + a : ℝ) : ℂ) ^ (-z - 1) +
          (z + 1) * ∫ u in Set.Ioi (N : ℝ),
            (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 2))) := by
      have hsub : Tendsto (fun M : ℕ ↦
          (1 / 12 : ℂ) * (((M : ℝ) + a : ℝ) : ℂ) ^ (-z - 1) -
            (1 / 12 : ℂ) * (((N : ℝ) + a : ℝ) : ℂ) ^ (-z - 1))
          atTop (𝓝 (0 - (1 / 12 : ℂ) * (((N : ℝ) + a : ℝ) : ℂ) ^ (-z - 1))) := by
        simpa using (hpowM.const_mul (1 / 12 : ℂ)).sub_const
          ((1 / 12 : ℂ) * (((N : ℝ) + a : ℝ) : ℂ) ^ (-z - 1))
      have hres := hsub.add (hint2.const_mul (z + 1))
      refine hres.trans_eq (congrArg 𝓝 ?_)
      ring
    have heq_tail :
        ∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 1) =
          -(1 / 12 : ℂ) * (((N : ℝ) + a : ℝ) : ℂ) ^ (-z - 1) +
            (z + 1) * ∫ u in Set.Ioi (N : ℝ),
              (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 2) :=
      tendsto_nhds_unique hint1 (hlim_rhs.congr' (by
        filter_upwards [eventually_ge_atTop N] with M hNM; exact (hibp M hNM).symm))
    dsimp only [L, R]
    rw [h1, heq_tail]
    have hcast : ((N + a : ℝ) : ℂ) = (N : ℂ) + (a : ℂ) := by push_cast; rfl
    rw [hcast]
    ring
  have h2mem : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hev : L =ᶠ[𝓝 (2 : ℂ)] R := by
    have hopen : {z : ℂ | 0 < z.re ∧ z ≠ 1} ∈ 𝓝 (2 : ℂ) :=
      ((isOpen_lt continuous_const Complex.continuous_re : IsOpen {z : ℂ | (0 : ℝ) < z.re}).inter
        (isOpen_ne : IsOpen {z : ℂ | z ≠ 1})).mem_nhds ⟨by norm_num, by norm_num⟩
    filter_upwards [hopen] with z hz
    exact h_pos hz.1 hz.2
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an
    (isPathConnected_re_gt_sdiff_one' (by norm_num : (-1 : ℝ) < 1)).isConnected.isPreconnected
    h2mem hev ⟨hs, hs1⟩

end HurwitzEulerMaclaurin

end AnalyticNumberTheory.RiemannZeta
