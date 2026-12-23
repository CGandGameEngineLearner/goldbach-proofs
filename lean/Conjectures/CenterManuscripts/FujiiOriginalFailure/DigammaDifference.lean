import Conjectures.CenterManuscripts.FujiiOriginalFailure.GammaBranch
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Fujii

private def eulerWeight (n : ℕ) : ℝ → ℝ :=
  (Ioc 0 (n : ℝ)).indicator (fun x => (1 - x / n) ^ n)

private lemma eulerWeight_measurable (n : ℕ) : Measurable (eulerWeight n) :=
  Measurable.indicator (by fun_prop) measurableSet_Ioc

private lemma eulerWeight_bounds (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ eulerWeight n x ∧ eulerWeight n x ≤ Real.exp (-x) := by
  by_cases hxn : x ≤ n
  · rw [eulerWeight, indicator_of_mem (show x ∈ Ioc 0 (n : ℝ) from ⟨hx, hxn⟩)]
    exact ⟨pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hxn (by positivity))) _,
      Real.one_sub_div_pow_le_exp_neg hxn⟩
  · simp [eulerWeight, indicator_of_notMem (fun h : x ∈ Ioc 0 (n : ℝ) => hxn h.2),
      (Real.exp_pos _).le]

private lemma eulerWeight_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => eulerWeight n x) atTop (𝓝 (Real.exp (-x))) := by
  apply (Real.tendsto_one_add_div_pow_exp (-x)).congr'
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
  rw [eulerWeight, indicator_of_mem (show x ∈ Ioc 0 (n : ℝ) from ⟨hx, Nat.ceil_le.mp hn⟩), neg_div, ← sub_eq_add_neg]

private lemma gammaSeq_integral {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    Complex.GammaSeq s n = ∫ x in Ioi (0 : ℝ), (eulerWeight n x : ℂ) * (x : ℂ) ^ (s - 1) := by
  rw [Complex.GammaSeq_eq_approx_Gamma_integral hs hn,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ n)]
  have he : (fun x : ℝ => (eulerWeight n x : ℂ) * (x : ℂ) ^ (s - 1)) =
      (Ioc 0 (n : ℝ)).indicator (fun x : ℝ => (((1 - x / n) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) := by
    ext x
    by_cases h : x ∈ Ioc 0 (n : ℝ) <;> simp [eulerWeight, h]
  rw [he, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]

private lemma rpow_strip_bound {p q t x : ℝ} (hx : 0 < x) (hp : p ≤ t) (hq : t ≤ q) :
    x ^ (t - 1) ≤ x ^ (p - 1) + x ^ (q - 1) := by
  rcases le_total x 1 with h | h
  · exact (Real.rpow_le_rpow_of_exponent_ge hx h (by linarith)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))
  · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith)).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hx.le _))


private lemma gammaSeq_locallyUniform :
    TendstoLocallyUniformlyOn (fun n s => Complex.GammaSeq s n) Complex.Gamma atTop rightHalfPlane := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  change 0 < z.re at hz
  let p := z.re / 2
  let q := z.re + 1
  have hp : 0 < p := half_pos hz
  have hq : 0 < q := by dsimp [q]; linarith
  let strip := {s : ℂ | p < s.re ∧ s.re < q}
  have hstrip : strip ∈ 𝓝[rightHalfPlane] z := by
    apply mem_nhdsWithin_of_mem_nhds
    exact ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
      (show p < z.re ∧ z.re < q by dsimp [p, q]; constructor <;> linarith)
  refine ⟨strip, hstrip, ?_⟩
  let P := fun x : ℝ => x ^ (p - 1) + x ^ (q - 1)
  let B := fun x : ℝ => Real.exp (-x) * P x
  let E := fun (n : ℕ) (x : ℝ) => (Real.exp (-x) - eulerWeight n x) * P x
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hB : Integrable B μ := by
    simpa [B, P, μ, IntegrableOn, Pi.add_def, mul_add] using (Real.GammaIntegral_convergent hp).add (Real.GammaIntegral_convergent hq)
  have hP (x : ℝ) (hx : 0 < x) : 0 ≤ P x := by dsimp [P]; positivity
  have hEm (n : ℕ) : AEStronglyMeasurable (E n) μ := by
    have hm := eulerWeight_measurable n
    dsimp [E, P]; fun_prop
  have hEb (n : ℕ) : ∀ᵐ x ∂μ, ‖E n x‖ ≤ B x := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    obtain ⟨hw, he⟩ := eulerWeight_bounds n hx
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr he) (hP _ hx))]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ hw) (hP _ hx)
  have hEt : Tendsto (fun n => ∫ x, E n x ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ)) B hEm hB hEb (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      simpa [E] using ((eulerWeight_tendsto hx).const_sub (Real.exp (-x))).mul_const (P x))
    simpa using h
  filter_upwards [hEt.eventually (gt_mem_nhds hε), eventually_ne_atTop 0] with n hεn hn
  intro s hs
  obtain ⟨hps, hsq⟩ := hs
  have hspos := hp.trans hps
  let G := fun x : ℝ => (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)
  let A := fun x : ℝ => (eulerWeight n x : ℂ) * (x : ℂ) ^ (s - 1)
  have hG : Integrable G μ := Complex.GammaIntegral_convergent hspos
  have hA : Integrable A μ := by
    apply hG.norm.mono'
    · have hm := eulerWeight_measurable n
      dsimp [A]; fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      dsimp [A, G]
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (eulerWeight_bounds n hx).1,
        Complex.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (eulerWeight_bounds n hx).2 (norm_nonneg _)
  rw [dist_eq_norm, Complex.Gamma_eq_integral hspos, Complex.GammaIntegral, gammaSeq_integral hspos hn]
  change ‖(∫ x, G x ∂μ) - ∫ x, A x ∂μ‖ < ε
  rw [← integral_sub hG hA]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hB.mono' (hEm n) (hEb n)) ?_) hεn
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  change 0 < x at hx
  dsimp [G, A, E]
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr (eulerWeight_bounds n hx).2),
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
  exact mul_le_mul_of_nonneg_left (rpow_strip_bound hx hps.le hsq.le) (sub_nonneg.mpr (eulerWeight_bounds n hx).2)
private lemma add_nat_ne_zero {z : ℂ} (hz : 0 < z.re) (k : ℕ) : z + k ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp at hh
  linarith [show (0 : ℝ) ≤ k by positivity]

private lemma gammaSeq_diff (n : ℕ) (hn : n ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w => Complex.GammaSeq w n) z := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold Complex.GammaSeq
  apply DifferentiableAt.div
  · exact (Complex.hasStrictDerivAt_const_cpow (y := z) (Or.inl hnc)).hasDerivAt.differentiableAt.mul_const _
  · exact DifferentiableAt.fun_finsetProd (fun k _ => differentiableAt_id.add_const (k : ℂ))
  · exact Finset.prod_ne_zero_iff.mpr fun k _ => add_nat_ne_zero hz k

private lemma logDeriv_gammaSeq {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    logDeriv (fun w => Complex.GammaSeq w n) z =
      Complex.log n - ∑ k ∈ Finset.range (n + 1), (z + k)⁻¹ := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hd := (Complex.hasStrictDerivAt_const_cpow (y := z) (Or.inl hnc)).hasDerivAt
  have hp : (n : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnc)
  have hk (k : ℕ) : DifferentiableAt ℂ (fun w : ℂ => w + (k : ℂ)) z := differentiableAt_id.add_const _
  unfold Complex.GammaSeq
  rw [logDeriv_fun_div (f := fun w : ℂ => (n : ℂ) ^ w * n.factorial)
      (g := fun w : ℂ => ∏ k ∈ Finset.range (n + 1), (w + k)) z (mul_ne_zero hp hfac) (Finset.prod_ne_zero_iff.mpr fun k _ => add_nat_ne_zero hz k)
    (hd.differentiableAt.mul_const _) (DifferentiableAt.fun_finsetProd fun k _ => hk k),
    logDeriv_mul_const (f := fun w : ℂ => (n : ℂ) ^ w) z _ hfac, logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ hp,
    logDeriv_fun_prod (f := fun (k : ℕ) (w : ℂ) => w + k) (fun k _ => add_nat_ne_zero hz k) (fun k _ => hk k)]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by simp [logDeriv_apply, one_div]

private lemma gammaSeq_logDeriv_tendsto {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n => logDeriv (fun w => Complex.GammaSeq w n) z) atTop (𝓝 (Complex.digamma z)) := by
  apply Complex.logDeriv_tendsto isOpen_rightHalfPlane hz gammaSeq_locallyUniform _ (Complex.Gamma_ne_zero_of_re_pos hz)
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact fun w hw => (gammaSeq_diff n hn hw).differentiableWithinAt



theorem hasSum_digamma_sub {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    HasSum (fun k : ℕ => (s + k)⁻¹ - (w + k)⁻¹) (Complex.digamma w - Complex.digamma s) := by
  have hsum : Summable (fun k : ℕ => ‖(s + k)⁻¹ - (w + k)⁻¹‖) := by
    have hp := (Real.summable_nat_pow_inv (p := 2)).mpr (by decide) |>.mul_left ‖w - s‖
    apply hp.of_norm_bounded_eventually_nat
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
    have hle (z : ℂ) (hz : 0 < z.re) : (k : ℝ) ≤ ‖z + k‖ := by
      apply le_trans _ (Complex.re_le_norm _)
      simp; linarith
    have he : (s + k)⁻¹ - (w + k)⁻¹ = (w - s) / ((s + k) * (w + k)) := by
      field_simp [add_nat_ne_zero hs k, add_nat_ne_zero hw k]; ring
    rw [norm_norm, he, norm_div, norm_mul, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity : 0 < (k : ℝ) ^ 2)
    simpa [pow_two] using mul_le_mul (hle s hs) (hle w hw) hkr.le (norm_nonneg _)
  apply (hasSum_iff_tendsto_nat_of_summable_norm hsum).mpr
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply ((gammaSeq_logDeriv_tendsto hw).sub (gammaSeq_logDeriv_tendsto hs)).congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [logDeriv_gammaSeq hn hw, logDeriv_gammaSeq hn hs, Finset.sum_sub_distrib]
  abel


theorem hasSum_digammaDifference {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (γ : ℝ) :
    HasSum (fun n : ℕ => 1 / ((c : ℂ) + a * n) - 1 / ((c : ℂ) + a * n + γ * Complex.I))
      ((Complex.digamma (((c : ℂ) + γ * Complex.I) / a) - Complex.digamma ((c : ℂ) / a)) / a) := by
  have hs : 0 < ((c : ℂ) / a).re := by simpa using div_pos hc ha
  have hw : 0 < (((c : ℂ) + γ * Complex.I) / a).re := by simpa using div_pos hc ha
  convert (hasSum_digamma_sub hs hw).div_const (a : ℂ) using 1
  ext n
  have hA : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have he (s : ℂ) : (s / a + n)⁻¹ / (a : ℂ) = 1 / (s + a * n) := by
    rw [one_div, div_eq_mul_inv _ (a : ℂ), ← mul_inv_rev]
    congr 1; field_simp
  rw [sub_div, he, he]
  congr 2; ring


theorem hasDerivAt_logGamma_digamma {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt logGamma (Complex.digamma z) z := by
  have hd := (differentiableAt_logGamma hz).hasDerivAt
  have hΓ : HasDerivAt Complex.Gamma (Complex.exp (logGamma z) * deriv logGamma z) z := by
    apply hd.cexp.congr_of_eventuallyEq
    filter_upwards [isOpen_rightHalfPlane.mem_nhds hz] with w hw using (exp_logGamma hw).symm
  rwa [Complex.digamma_def, logDeriv_apply, hΓ.deriv, exp_logGamma hz,
    mul_div_cancel_left₀ _ (Complex.Gamma_ne_zero_of_re_pos hz)]


theorem hasDerivAt_mellinSymbol_digamma {a : ℝ} (ha : 0 < a) (r : ℝ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (mellinSymbol a r) (mellinSymbol a r z * (r * Complex.digamma (z / a) / a)) z := by
  have hza : 0 < (z / (a : ℂ)).re := by simpa using div_pos hz ha
  have hd := (hasDerivAt_logGamma_digamma hza).comp z ((hasDerivAt_id z).div_const (a : ℂ))
  unfold mellinSymbol
  simpa only [Function.comp_def, id_eq, div_eq_mul_inv, one_mul, mul_assoc] using
    ((hd.sub_const (Real.log a : ℂ)).const_mul (r : ℂ)).cexp



theorem logDeriv_mellinSymbol_ratio_digamma {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (r γ : ℝ) :
    logDeriv (fun z : ℂ => mellinSymbol a r (z + γ * Complex.I) / mellinSymbol a r z) (c : ℂ) =
      (r : ℂ) * ((Complex.digamma (((c : ℂ) + γ * Complex.I) / a) - Complex.digamma ((c : ℂ) / a)) / a) := by
  have hw : 0 < ((c : ℂ) + γ * Complex.I).re := by simpa using hc
  have hd := (hasDerivAt_mellinSymbol_digamma ha r hw).comp (c : ℂ)
    ((hasDerivAt_id (c : ℂ)).add_const ((γ : ℂ) * Complex.I))
  have hb := hasDerivAt_mellinSymbol_digamma ha r (z := c) hc
  have hnum := mellinSymbol_ne_zero a r ((c : ℂ) + γ * Complex.I)
  have hden := mellinSymbol_ne_zero a r (c : ℂ)
  rw [logDeriv_fun_div (f := fun z : ℂ => mellinSymbol a r (z + γ * Complex.I)) (g := mellinSymbol a r)
    (c : ℂ) hnum hden hd.differentiableAt hb.differentiableAt,
    logDeriv_apply, logDeriv_apply, hb.deriv]
  simp only [Function.comp_def, id_eq, mul_one] at hd
  rw [hd.deriv, mul_div_cancel_left₀ _ hnum, mul_div_cancel_left₀ _ hden]
  ring


theorem hasDerivAt_mellinSymbol_ratio_digamma {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (r γ : ℝ) :
    HasDerivAt (fun σ : ℝ => mellinSymbol a r ((σ : ℂ) + γ * Complex.I) / mellinSymbol a r σ)
      ((mellinSymbol a r ((c : ℂ) + γ * Complex.I) / mellinSymbol a r c) *
        ((r : ℂ) * ((Complex.digamma (((c : ℂ) + γ * Complex.I) / a) -
          Complex.digamma ((c : ℂ) / a)) / a))) c := by
  let Q (z : ℂ) := mellinSymbol a r (z + γ * Complex.I) / mellinSymbol a r z
  have hw : 0 < ((c : ℂ) + γ * Complex.I).re := by simpa using hc
  have hn := (hasDerivAt_mellinSymbol_digamma ha r hw).comp (c : ℂ)
    ((hasDerivAt_id (c : ℂ)).add_const ((γ : ℂ) * Complex.I))
  have hd := hasDerivAt_mellinSymbol_digamma ha r (z := c) hc
  have hQ : DifferentiableAt ℂ Q (c : ℂ) :=
    hn.differentiableAt.fun_div hd.differentiableAt (mellinSymbol_ne_zero a r (c : ℂ))
  have hne : Q c ≠ 0 := div_ne_zero (mellinSymbol_ne_zero a r _) (mellinSymbol_ne_zero a r _)
  rw [← logDeriv_mellinSymbol_ratio_digamma ha hc r γ]
  change HasDerivAt (fun σ : ℝ => Q σ) (Q c * logDeriv Q c) c
  rw [logDeriv_apply, mul_div_cancel₀ _ hne]
  exact hQ.hasDerivAt.comp_ofReal


def digammaLaplaceKernel (a c γ v : ℝ) : ℂ :=
  (1 - Complex.exp (-((γ : ℂ) * Complex.I) * v)) *
    ((Real.exp (-c * v) / (1 - Real.exp (-a * v)) : ℝ) : ℂ)


def digammaLaplaceTerm (a c γ : ℝ) (n : ℕ) (v : ℝ) : ℂ :=
  Complex.exp (-((c : ℂ) + a * n) * v) - Complex.exp (-((c : ℂ) + a * n + γ * Complex.I) * v)

private lemma digammaLaplaceTerm_factor (a c γ : ℝ) (n : ℕ) (v : ℝ) :
    digammaLaplaceTerm a c γ n v =
      ((1 - Complex.exp (-((γ : ℂ) * Complex.I) * v)) * (Real.exp (-c * v) : ℂ)) *
        (Real.exp (-a * v) : ℂ) ^ n := by
  simp only [digammaLaplaceTerm, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    ← Complex.exp_nat_mul, sub_mul, one_mul, ← Complex.exp_add]
  congr 1 <;> congr 1 <;> ring

private lemma geom_exp_lt_one {a v : ℝ} (ha : 0 < a) (hv : 0 < v) : Real.exp (-a * v) < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hv)


theorem hasSum_digammaLaplaceTerm {a v : ℝ} (ha : 0 < a) (c γ : ℝ) (hv : 0 < v) :
    HasSum (fun n : ℕ => digammaLaplaceTerm a c γ n v) (digammaLaplaceKernel a c γ v) := by
  have hq : ‖(Real.exp (-a * v) : ℂ)‖ < 1 := by
    simpa only [Complex.norm_of_nonneg (Real.exp_pos _).le] using geom_exp_lt_one ha hv
  simpa only [digammaLaplaceTerm_factor, digammaLaplaceKernel, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv, mul_assoc] using
    (hasSum_geometric_of_norm_lt_one hq).mul_left
      ((1 - Complex.exp (-((γ : ℂ) * Complex.I) * v)) * (Real.exp (-c * v) : ℂ))

private lemma hasSum_norm_digammaLaplaceTerm {a v : ℝ} (ha : 0 < a) (c γ : ℝ) (hv : 0 < v) :
    HasSum (fun n : ℕ => ‖digammaLaplaceTerm a c γ n v‖) ‖digammaLaplaceKernel a c γ v‖ := by
  have hq := geom_exp_lt_one ha hv
  have hc := (Real.exp_pos (-c * v)).le
  have ha' := (Real.exp_pos (-a * v)).le
  rw [digammaLaplaceKernel, norm_mul, Complex.norm_of_nonneg (div_nonneg hc (sub_nonneg.mpr hq.le))]
  simpa only [digammaLaplaceTerm_factor, norm_mul, norm_pow, Complex.norm_of_nonneg hc,
    Complex.norm_of_nonneg ha', div_eq_mul_inv, mul_assoc] using
    (hasSum_geometric_of_lt_one ha' hq).mul_left
      (‖1 - Complex.exp (-((γ : ℂ) * Complex.I) * v)‖ * Real.exp (-c * v))

private lemma laplaceTerm_re_neg {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (γ : ℝ) (n : ℕ) :
    (-((c : ℂ) + a * n)).re < 0 ∧ (-((c : ℂ) + a * n + γ * Complex.I)).re < 0 := by
  have h : 0 < c + a * n := by positivity
  simpa using (show -(a * (n : ℝ)) < c by linarith only [h])


theorem integrableOn_digammaLaplaceTerm {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (γ : ℝ) (n : ℕ) :
    IntegrableOn (digammaLaplaceTerm a c γ n) (Ioi 0) := by
  obtain ⟨hs, hw⟩ := laplaceTerm_re_neg ha hc γ n
  exact (integrableOn_exp_mul_complex_Ioi hs 0).sub (integrableOn_exp_mul_complex_Ioi hw 0)


theorem integral_digammaLaplaceTerm {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (γ : ℝ) (n : ℕ) :
    (∫ v in Ioi (0 : ℝ), digammaLaplaceTerm a c γ n v) =
      1 / ((c : ℂ) + a * n) - 1 / ((c : ℂ) + a * n + γ * Complex.I) := by
  obtain ⟨hs, hw⟩ := laplaceTerm_re_neg ha hc γ n
  simp only [digammaLaplaceTerm,
    integral_sub (integrableOn_exp_mul_complex_Ioi hs 0) (integrableOn_exp_mul_complex_Ioi hw 0),
    integral_exp_mul_complex_Ioi hs, integral_exp_mul_complex_Ioi hw,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]

private lemma laplace_geom_weight_le {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    v / (1 - Real.exp (-a * v)) ≤ v + 1 / a := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a * v)) (Real.exp_pos (-a * v)).le
  rw [← Real.exp_add, show a * v + -a * v = 0 by ring, Real.exp_zero] at h
  apply (div_le_iff₀ (sub_pos.mpr (geom_exp_lt_one ha hv))).mpr
  apply (mul_le_mul_iff_of_pos_left ha).mp
  calc
    a * v ≤ (a * v + 1) * (1 - Real.exp (-a * v)) := by nlinarith only [h]
    _ = a * ((v + 1 / a) * (1 - Real.exp (-a * v))) := by field_simp

private lemma linear_exp_weight_le {a c v : ℝ} (ha : 0 < a) (hc : 0 < c) (hv : 0 < v) :
    (v + 1 / a) * Real.exp (-c * v) ≤ (2 / c + 1 / a) * Real.exp (-(c / 2) * v) := by
  have hv' : v ≤ (2 / c) * Real.exp ((c / 2) * v) := by
    apply (mul_le_mul_iff_of_pos_left (half_pos hc)).mp
    calc
      (c / 2) * v ≤ Real.exp ((c / 2) * v) := by linarith only [Real.add_one_le_exp ((c / 2) * v)]
      _ = (c / 2) * ((2 / c) * Real.exp ((c / 2) * v)) := by field_simp
  have h1 := Real.one_le_exp (show 0 ≤ (c / 2) * v by positivity)
  have ha' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / a)
  calc
    _ ≤ ((2 / c + 1 / a) * Real.exp ((c / 2) * v)) * Real.exp (-c * v) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [add_mul]
      exact add_le_add hv' (by simpa using ha')
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring


theorem norm_digammaLaplaceKernel_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (γ : ℝ) {v : ℝ} (hv : 0 < v) :
    ‖digammaLaplaceKernel a c γ v‖ ≤ |γ| * (2 / c + 1 / a) * Real.exp (-(c / 2) * v) := by
  have hweight := div_nonneg (Real.exp_pos (-c * v)).le (sub_nonneg.mpr (geom_exp_lt_one ha hv).le)
  have hp : ‖1 - Complex.exp (-((γ : ℂ) * Complex.I) * v)‖ ≤ |γ| * v := by
    rw [norm_sub_rev, show -((γ : ℂ) * Complex.I) * v = Complex.I * ((-γ * v : ℝ) : ℂ) by push_cast; ring]
    simpa only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hv] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -γ * v))
  rw [digammaLaplaceKernel, norm_mul, Complex.norm_of_nonneg hweight]
  calc
    _ ≤ (|γ| * v) * (Real.exp (-c * v) / (1 - Real.exp (-a * v))) :=
      mul_le_mul_of_nonneg_right hp hweight
    _ = |γ| * ((v / (1 - Real.exp (-a * v))) * Real.exp (-c * v)) := by ring
    _ ≤ |γ| * ((v + 1 / a) * Real.exp (-c * v)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (laplace_geom_weight_le ha hv) (Real.exp_pos _).le) (abs_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (linear_exp_weight_le ha hc hv) (abs_nonneg _)

private lemma integrableOn_digammaMajorant {c : ℝ} (hc : 0 < c) (A : ℝ) :
    IntegrableOn (fun v : ℝ => A * Real.exp (-(c / 2) * v)) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hc)) 0).const_mul A


theorem integrableOn_digammaLaplaceKernel {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (γ : ℝ) :
    IntegrableOn (digammaLaplaceKernel a c γ) (Ioi 0) := by
  apply (integrableOn_digammaMajorant hc (|γ| * (2 / c + 1 / a))).mono'
  · unfold digammaLaplaceKernel; fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    exact norm_digammaLaplaceKernel_le ha hc γ hv


theorem integrableOn_const_mul_digammaLaplaceKernel {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (γ : ℝ) (b : ℂ) :
    IntegrableOn (fun v => b * digammaLaplaceKernel a c γ v) (Ioi 0) :=
  (integrableOn_digammaLaplaceKernel ha hc γ).const_mul b


theorem integral_norm_const_mul_digammaLaplaceKernel_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (γ : ℝ) (b : ℂ) :
    (∫ v in Ioi (0 : ℝ), ‖b * digammaLaplaceKernel a c γ v‖) ≤
      ‖b‖ * |γ| * (2 / c + 1 / a) * (2 / c) := by
  let A := ‖b‖ * |γ| * (2 / c + 1 / a)
  calc
    _ ≤ ∫ v in Ioi (0 : ℝ), A * Real.exp (-(c / 2) * v) := by
      apply integral_mono_ae (integrableOn_const_mul_digammaLaplaceKernel ha hc γ b).norm
        (integrableOn_digammaMajorant hc A)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
      rw [norm_mul]
      simpa only [A, mul_assoc] using mul_le_mul_of_nonneg_left (norm_digammaLaplaceKernel_le ha hc γ hv) (norm_nonneg b)
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hc))]
      simp [A, div_eq_mul_inv, mul_assoc]


theorem digammaDifference_eq_integral {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (γ : ℝ) :
    (Complex.digamma (((c : ℂ) + γ * Complex.I) / a) - Complex.digamma ((c : ℂ) / a)) / a =
      ∫ v in Ioi (0 : ℝ), digammaLaplaceKernel a c γ v := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hnorm : ∀ᵐ v ∂μ, HasSum (fun n : ℕ => ‖digammaLaplaceTerm a c γ n v‖) ‖digammaLaplaceKernel a c γ v‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv using hasSum_norm_digammaLaplaceTerm ha c γ hv
  have hint := hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun n v => digammaLaplaceTerm a c γ n v) (f := digammaLaplaceKernel a c γ)
    (fun n v => ‖digammaLaplaceTerm a c γ n v‖)
    (fun n => (integrableOn_digammaLaplaceTerm ha hc γ n).aestronglyMeasurable)
    (fun _ => Eventually.of_forall fun _ => le_rfl)
    (hnorm.mono fun _ h => h.summable)
    ((integrableOn_digammaLaplaceKernel ha hc γ).norm.congr (hnorm.mono fun _ h => h.tsum_eq.symm)) (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv using hasSum_digammaLaplaceTerm ha c γ hv)
  dsimp only [μ] at hint
  simp_rw [integral_digammaLaplaceTerm ha hc γ] at hint
  exact (hasSum_digammaDifference ha hc γ).unique hint


theorem logDeriv_mellinSymbol_ratio_laplace {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (r γ : ℝ) :
    logDeriv (fun z : ℂ => mellinSymbol a r (z + γ * Complex.I) / mellinSymbol a r z) (c : ℂ) =
      (r : ℂ) * ∫ v in Ioi (0 : ℝ), digammaLaplaceKernel a c γ v := by
  rw [logDeriv_mellinSymbol_ratio_digamma ha hc r γ, digammaDifference_eq_integral ha hc γ]


theorem hasDerivAt_mellinSymbol_ratio_laplace {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (r γ : ℝ) :
    HasDerivAt (fun σ : ℝ => mellinSymbol a r ((σ : ℂ) + γ * Complex.I) / mellinSymbol a r σ)
      ((mellinSymbol a r ((c : ℂ) + γ * Complex.I) / mellinSymbol a r c) *
        ((r : ℂ) * ∫ v in Ioi (0 : ℝ), digammaLaplaceKernel a c γ v)) c := by
  rw [← digammaDifference_eq_integral ha hc γ]
  exact hasDerivAt_mellinSymbol_ratio_digamma ha hc r γ

end Fujii
