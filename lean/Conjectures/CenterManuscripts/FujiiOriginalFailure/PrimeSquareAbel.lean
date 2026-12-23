import Conjectures.CenterManuscripts.FujiiOriginalFailure.ContourBounds
import Conjectures.CenterManuscripts.FujiiOriginalFailure.KernelDerivative
import Conjectures.CenterManuscripts.FujiiOriginalFailure.SquareKernel
import Conjectures.CenterManuscripts.FujiiOriginalFailure.ExplicitFormulaBridge
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.PSeries

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Set MeasureTheory Filter Asymptotics
open scoped Topology
namespace Fujii.PrimeSquareAbel
open Fujii.ExplicitFormulaBridge (liFromTwo primeCounting_sub_liFromTwo_isBigO)


def primeWindowSum (f : ℝ → ℂ) (l u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊l⌋₊ ⌊u⌋₊, if n.Prime then f n else 0


def primeError (t : ℝ) : ℝ := (Nat.primeCounting ⌊t⌋₊ : ℝ) - liFromTwo t

private lemma primeIndicator_sum (N : ℕ) :
    (∑ k ∈ Finset.Icc 0 N, if k.Prime then (1 : ℂ) else 0) = (Nat.primeCounting N : ℂ) := by
  have hs : (Finset.Icc 0 N).filter Nat.Prime = N.primesLE := by
    ext k
    simp [Nat.mem_primesLE]
  rw [← Finset.sum_filter, hs, ← Nat.primesLE_card_eq_primeCounting]
  simp

private lemma hasDerivAt_liFromTwo {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun x => (liFromTwo x : ℂ)) ((1 / Real.log t : ℝ) : ℂ) t := by
  have hc (x : ℝ) (hx : 1 < x) : ContinuousAt (fun s => 1 / Real.log s) x :=
    continuousAt_const.div (Real.continuousAt_log (by linarith)) (Real.log_pos hx).ne'
  apply HasDerivAt.ofReal_comp
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact fun x hx => (hc x (one_lt_two.trans_le hx.1)).continuousWithinAt
  · exact (measurable_const.div Real.measurable_log).stronglyMeasurable.stronglyMeasurableAtFilter
  · exact hc t (one_lt_two.trans_le ht)



theorem primeWindow_abel {f : ℝ → ℂ} {l u : ℝ} (hl : 2 ≤ l) (hlu : l ≤ u)
    (hf : ∀ t ∈ Icc l u, DifferentiableAt ℝ f t) (hf' : ContinuousOn (deriv f) (Icc l u)) :
    primeWindowSum f l u - (∫ t in l..u, f t / (Real.log t : ℂ)) =
      f u * (primeError u : ℂ) - f l * (primeError l : ℂ) -
        ∫ t in l..u, deriv f t * (primeError t : ℂ) := by
  let c (k : ℕ) : ℂ := if k.Prime then 1 else 0
  have h0 : 0 ≤ l := by linarith
  have hI : IntegrableOn (deriv f) (Icc l u) := hf'.integrableOn_compact isCompact_Icc
  have hA := sum_mul_eq_sub_sub_integral_mul c h0 hlu hf hI
  simp_rw [show ∀ t : ℝ, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = (Nat.primeCounting ⌊t⌋₊ : ℂ) from
    fun t => primeIndicator_sum _, ← intervalIntegral.integral_of_le hlu] at hA
  have hsum : primeWindowSum f l u = ∑ k ∈ Finset.Ioc ⌊l⌋₊ ⌊u⌋₊, f k * c k := by
    apply Finset.sum_congr rfl
    intro k _
    simp [c, mul_ite]
  have h2 {t} (ht : t ∈ Icc l u) := hl.trans ht.1
  have hiLi : IntervalIntegrable (fun t => ((1 / Real.log t : ℝ) : ℂ)) volume l u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlu]
    intro t ht
    apply Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith only [h2 ht]))
      (Real.log_pos (one_lt_two.trans_le (h2 ht))).ne').continuousWithinAt
  have hB := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := f)
    (v := fun t => (liFromTwo t : ℂ)) (u' := deriv f) (v' := fun t => ((1 / Real.log t : ℝ) : ℂ))
    (fun t ht => (hf t (uIcc_of_le hlu ▸ ht)).hasDerivAt)
    (fun t ht => hasDerivAt_liFromTwo (h2 (uIcc_of_le hlu ▸ ht)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hlu).mpr hI) hiLi
  simp_rw [Complex.ofReal_div, Complex.ofReal_one, mul_one_div] at hB
  have hPiI := integrableOn_mul_sum_Icc c (m := 0) h0 hI
  simp_rw [show ∀ t : ℝ, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = (Nat.primeCounting ⌊t⌋₊ : ℂ) from
    fun t => primeIndicator_sum _] at hPiI
  have hLiI : IntervalIntegrable (fun t => deriv f t * (liFromTwo t : ℂ)) volume l u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlu]
    exact hf'.mul fun _ ht => (hasDerivAt_liFromTwo (h2 ht)).continuousAt.continuousWithinAt
  simp_rw [primeError, Complex.ofReal_sub, Complex.ofReal_natCast, mul_sub]
  rw [intervalIntegral.integral_sub ((intervalIntegrable_iff_integrableOn_Icc_of_le hlu).mpr hPiI)
    hLiI, hsum, hA, hB]
  ring


def oddPrimeSquareSum (K : ℝ → ℂ) (X : ℝ) : ℂ :=
  ∑' p : ℕ, if p.Prime ∧ 2 < p then K ((p : ℝ) ^ 2 / X) else 0

private def scaledWeight (a r T t : ℝ) : ℂ := inverseKernel a r ((t / T) ^ 2)

private lemma sq_rpow {v : ℝ} (hv : 0 ≤ v) (b : ℝ) :
    (v ^ 2) ^ b = v ^ (2 * b) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hv]

private lemma kernel_scaled_bound {a r v d : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hd : 0 < d) (hv : 0 < v) :
    ‖inverseKernel a r (v ^ 2)‖ ≤ lineMass a r d * v ^ (-(2 * d)) := by
  simpa only [sq_rpow hv.le, mul_neg] using norm_inverseKernel_le ha hr (sq_pos_of_pos hv) hd

private def variation (a r v : ℝ) : ℝ :=
  2 * ‖((v ^ 2 : ℝ) : ℂ) * deriv (inverseKernel a r) (v ^ 2)‖

private lemma variation_le {a r v d : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hd : 0 < d) (hv : 0 < v) :
    variation a r v ≤ 2 * lineDerivMass a r d * v ^ (-(2 * d)) := by
  have h := norm_mul_deriv_inverseKernel_le ha hr hd (sq_pos_of_pos hv)
  rw [sq_rpow hv.le, mul_neg] at h
  unfold variation
  linarith only [h]

private lemma variation_cont {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ContinuousOn (variation a r) (Ioi 0) := by
  have h := (continuousOn_deriv_inverseKernel ha hr).comp (continuous_pow 2).continuousOn
    (fun v (hv : v ∈ Ioi (0 : ℝ)) => (sq_pos_of_pos hv : 0 < v ^ 2))
  exact continuousOn_const.mul (((Complex.continuous_ofReal.comp (continuous_pow 2)).continuousOn.mul h).norm)

private lemma variation_integrable {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (variation a r) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  apply IntegrableOn.union
  · have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(2 * (1/8 : ℝ))))
    apply (hi.const_mul (2 * lineDerivMass a r (1/8))).mono'
      ((variation_cont ha hr).mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold variation; positivity)]
    exact variation_le ha hr (by norm_num) hv.1
  · apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 * (2 : ℝ)) < -1) one_pos).const_mul
      (2 * lineDerivMass a r 2)).mono'
      ((variation_cont ha hr).mono (Ioi_subset_Ioi zero_le_one) |>.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold variation; positivity)]
    exact variation_le ha hr (by norm_num) (zero_lt_one.trans hv)

private lemma scaled_hasDerivAt {a r T t : ℝ} (ha : 0 < a) (hr : 0 < r) (hT : 0 < T)
    (ht : 0 < t) : HasDerivAt (scaledWeight a r T)
      ((2 * (t / T) / T) • deriv (inverseKernel a r) ((t / T) ^ 2)) t := by
  have hk := (hasDerivAt_inverseKernel ha hr one_pos (sq_pos_of_pos (div_pos ht hT))).differentiableAt.hasDerivAt
  unfold scaledWeight
  simpa [Function.comp_def, div_eq_mul_inv, mul_assoc] using
    hk.scomp t (((hasDerivAt_id t).div_const T).pow 2)

private lemma scaled_deriv_cont {a r T : ℝ} (ha : 0 < a) (hr : 0 < r) (hT : 0 < T) :
    ContinuousOn (deriv (scaledWeight a r T)) (Ioi 0) := by
  have hi : Continuous (fun t : ℝ => (t / T) ^ 2) := by fun_prop
  have hk := (continuousOn_deriv_inverseKernel ha hr).comp hi.continuousOn
    (fun t (ht : t ∈ Ioi (0:ℝ)) => (sq_pos_of_pos (div_pos ht hT) : 0 < (t/T)^2))
  have hc : Continuous (fun t : ℝ => 2 * (t / T) / T) := by fun_prop
  exact (hc.continuousOn.smul hk).congr fun _ ht => (scaled_hasDerivAt ha hr hT ht).deriv

private lemma scaled_variation {a r T t : ℝ} (ha : 0 < a) (hr : 0 < r) (hT : 0 < T)
    (ht : 0 < t) : t * ‖deriv (scaledWeight a r T) t‖ = variation a r (t / T) := by
  rw [(scaled_hasDerivAt ha hr hT ht).deriv, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), variation, norm_mul, Complex.norm_of_nonneg (sq_nonneg _)]
  ring

private lemma scaled_endpoint {a r T t : ℝ} (ha : 0 < a) (hr : 0 < r) (hT : 0 < T)
    (ht : 0 < t) : t * ‖scaledWeight a r T t‖ ≤ T * lineMass a r (1/2) := by
  have h := kernel_scaled_bound ha hr (by norm_num : 0 < (1/2 : ℝ)) (div_pos ht hT)
  rw [show 2 * (1/2 : ℝ) = 1 by norm_num, Real.rpow_neg (div_pos ht hT).le, Real.rpow_one] at h
  exact (mul_le_mul_of_nonneg_left h ht.le).trans_eq (by field_simp)



private lemma scaled_window_error {a r T l u B : ℝ} (ha : 0 < a) (hr : 0 < r) (hT : 0 < T)
    (hl : 2 ≤ l) (hlu : l ≤ u) (hB : 0 ≤ B) (herr : ∀ t ∈ Icc l u, |primeError t| ≤ B * t) :
    ‖primeWindowSum (scaledWeight a r T) l u -
      (∫ t in l..u, scaledWeight a r T t / (Real.log t : ℂ))‖ ≤
      B * T * (2 * lineMass a r (1/2) + ∫ v in Ioi 0, variation a r v) := by
  have hpos {t : ℝ} (ht : t ∈ Icc l u) : 0 < t := by linarith only [hl, ht.1]
  have he {t : ℝ} (ht : t ∈ Icc l u) : ‖scaledWeight a r T t * (primeError t : ℂ)‖ ≤
      B * (T * lineMass a r (1/2)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ ‖scaledWeight a r T t‖ * (B * t) := by gcongr; exact herr t ht
      _ = B * (t * ‖scaledWeight a r T t‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (scaled_endpoint ha hr hT (hpos ht)) hB
  have hc : ContinuousOn (fun t => B * variation a r (t / T)) (Icc l u) :=
    continuousOn_const.mul ((variation_cont ha hr).comp (continuous_id.div_const T).continuousOn
      fun t ht => (div_pos (hpos ht) hT : 0 < t / T))
  have hInt : ‖∫ t in l..u, deriv (scaledWeight a r T) t * (primeError t : ℂ)‖ ≤
      B * T * ∫ v in Ioi 0, variation a r v := by
    calc
      _ ≤ ∫ t in l..u, B * variation a r (t / T) := by
        apply intervalIntegral.norm_integral_le_of_norm_le hlu (Eventually.of_forall ?_)
          ((uIcc_of_le hlu).symm ▸ hc).intervalIntegrable
        intro t ht
        have hm := Ioc_subset_Icc_self ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← scaled_variation ha hr hT (hpos hm)]
        exact (mul_le_mul_of_nonneg_left (herr t hm) (norm_nonneg _)).trans_eq (by ring)
      _ = B * T * ∫ v in l / T..u / T, variation a r v := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ hT.ne',
          smul_eq_mul, mul_assoc]
      _ ≤ _ := by
        gcongr
        rw [intervalIntegral.integral_of_le (div_le_div_of_nonneg_right hlu hT.le)]
        exact setIntegral_mono_set (variation_integrable ha hr) (.of_forall fun v =>
          show 0 ≤ variation a r v by unfold variation; positivity) (.of_forall fun _ hv =>
            (div_pos (by linarith only [hl]) hT).trans hv.1)
  rw [primeWindow_abel hl hlu (fun _ ht => (scaled_hasDerivAt ha hr hT (hpos ht)).differentiableAt)
    ((scaled_deriv_cont ha hr hT).mono fun _ ht => hpos ht)]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (he (right_mem_Icc.mpr hlu)) (he (left_mem_Icc.mpr hlu)))) hInt).trans_eq (by ring))

private lemma pnt_on_window : ∃ C > 0, ∀ᶠ y : ℝ in atTop, 2 ≤ Real.exp (y / 4) ∧
    ∀ t : ℝ, Real.exp (y / 4) ≤ t → |primeError t| ≤ (C / y ^ 4) * t := by
  obtain ⟨c, hc, h⟩ := primeCounting_sub_liFromTwo_isBigO.exists_pos
  obtain ⟨b, hb⟩ := eventually_atTop.mp h.bound
  have hlim : Tendsto (fun y : ℝ => Real.exp (y / 4)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : 0 < (4 : ℝ)))
  refine ⟨256 * c, by positivity, ?_⟩
  filter_upwards [hlim.eventually_ge_atTop (max 2 b), eventually_gt_atTop (0 : ℝ)] with y hy hy0
  refine ⟨(le_max_left _ _).trans hy, ?_⟩
  intro t ht
  have ht0 := (Real.exp_pos _).trans_le ht
  have hlog := (Real.le_log_iff_exp_le ht0).mpr ht
  have hlog0 : 0 < Real.log t := (by positivity : 0 < y/4).trans_le hlog
  have hE := hb t ((le_max_right _ _).trans (hy.trans ht))
  simp only [Real.norm_eq_abs, abs_of_pos (div_pos ht0 (pow_pos hlog0 4))] at hE
  apply hE.trans
  calc
    c * (t / Real.log t ^ 4) ≤ c * (t / (y/4) ^ 4) := by gcongr
    _ = _ := by ring


theorem normalized_primeWindow_integral (K : ℝ → ℂ) {y : ℝ} (hy : 0 < y) :
    (y / (2 * Real.exp (y/2))) • (∫ t in Real.exp (y/4)..Real.exp (3*y/4),
      K ((t / Real.exp (y/2)) ^ 2) / (Real.log t : ℂ)) = squareCentralIntegral K y := by
  let T := Real.exp (y / 2)
  let l := Real.exp (y / 4)
  let u := Real.exp (3 * y / 4)
  let g (v : ℝ) := K (v ^ 2) / ((1 + 2 * Real.log v / y : ℝ) : ℂ)
  have hT : 0 < T := Real.exp_pos _
  have hlu : l ≤ u := Real.exp_le_exp.mpr (by linarith)
  have hl1 : 1 < l := Real.one_lt_exp_iff.mpr (by positivity)
  have hl : l / T = Real.exp (-y / 4) := by
    dsimp [l, T]; rw [← Real.exp_sub]; congr 1; ring
  have hu : u / T = Real.exp (y / 4) := by
    dsimp [u, T]; rw [← Real.exp_sub]; congr 1; ring
  have hpoint {t : ℝ} (ht : t ∈ Icc l u) : K ((t / T)^2) / (Real.log t : ℂ) =
      (2 / y : ℝ) • g (t / T) := by
    have ht1 := hl1.trans_le ht.1
    have he : 1 + 2 * Real.log (t / T) / y = 2 * Real.log t / y := by
      rw [Real.log_div (zero_lt_one.trans ht1).ne' hT.ne', show Real.log T = y/2 from Real.log_exp _]
      field_simp; ring
    dsimp only [g]
    rw [he, Complex.real_smul]
    push_cast
    have hcy : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hcl : (Real.log t : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos ht1).ne'
    field_simp
  change (y / (2 * T)) • (∫ t in l..u, K ((t/T)^2) / (Real.log t : ℂ)) = _
  rw [intervalIntegral.integral_congr (g := fun t => (2/y : ℝ) • g (t / T))
    (fun t ht => hpoint (uIcc_of_le hlu ▸ ht)), intervalIntegral.integral_smul,
    intervalIntegral.integral_comp_div _ hT.ne', smul_smul, smul_smul,
    show y / (2 * T) * (2/y) * T = 1 by field_simp, one_smul, hl, hu,
    intervalIntegral.integral_of_le (Real.exp_le_exp.mpr (by linarith)), ← integral_Icc_eq_integral_Ioc]
  rfl

private lemma mass_nonneg (a r d : ℝ) : 0 ≤ lineMass a r d := by
  unfold lineMass
  positivity

private lemma scaled_power_bound {a r T t d : ℝ} (ha : 0 < a) (hr : 0 < r) (hT : 0 < T)
    (ht : 0 < t) (hd : 0 < d) :
    ‖scaledWeight a r T t‖ ≤ lineMass a r d * T ^ (2*d) * t ^ (-(2*d)) := by
  have h := kernel_scaled_bound ha hr hd (div_pos ht hT)
  rw [Real.div_rpow ht.le hT.le, Real.rpow_neg hT.le, div_inv_eq_mul] at h
  exact h.trans_eq (by ring)

private lemma scaled_summable_norm {a r T : ℝ} (ha : 0 < a) (hr : 0 < r) (hT : 0 < T) :
    Summable (fun p : ℕ => ‖if p.Prime ∧ 2 < p then scaledWeight a r T p else 0‖) := by
  have h := Real.summable_nat_rpow.mpr (by norm_num : -(2 * (2 : ℝ)) < -1)
  apply Summable.of_norm_bounded (h.mul_left (lineMass a r 2 * T ^ (2*(2:ℝ))))
  intro p
  rw [norm_norm]
  split_ifs with hp
  · exact scaled_power_bound ha hr hT (Nat.cast_pos.mpr hp.1.pos) (by norm_num)
  · simp only [norm_zero]
    have := mass_nonneg a r 2
    positivity


theorem oddPrimeSquareSum_norm_summable {a r X : ℝ} (ha : 0 < a) (hr : 0 < r) (hX : 0 < X) :
    Summable (fun p : ℕ => ‖if p.Prime ∧ 2 < p then inverseKernel a r ((p : ℝ)^2 / X) else 0‖) := by
  simpa only [scaledWeight, div_pow, Real.sq_sqrt hX.le] using
    scaled_summable_norm ha hr (Real.sqrt_pos.mpr hX)



theorem primeSquare_mangoldt_factor {p : ℕ} (hp : p.Prime) :
    chi4 ((p ^ 2 : ℕ) : ZMod 4) * (ArithmeticFunction.vonMangoldt (p ^ 2) : ℂ) /
      (Real.log ((p ^ 2 : ℕ) : ℝ) : ℂ) = if 2 < p then (1 / 2 : ℂ) else 0 := by
  by_cases hodd : 2 < p
  · have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hp.eq_two_or_odd with h | h <;> omega
    have hχ : chi4 (p : ZMod 4) ^ 2 = 1 := by
      rcases hmod with h | h
      · simp [chi4, ZMod.χ₄_nat_one_mod_four h]
      · simp [chi4, ZMod.χ₄_nat_three_mod_four h]
    rw [ite_eq_left hodd, ArithmeticFunction.vonMangoldt_apply_pow (by decide : 2 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    simp only [Nat.cast_pow, map_pow, hχ, one_mul, Real.log_pow, Complex.ofReal_mul,
      Nat.cast_ofNat, Complex.ofReal_ofNat]
    field_simp [Complex.ofReal_ne_zero.mpr hp.log_ne_zero]
    exact div_self (Complex.ofReal_ne_zero.mpr hp.log_ne_zero)
  · have he : p = 2 := le_antisymm (le_of_not_gt hodd) hp.two_le
    subst p
    norm_num [chi4, ZMod.χ₄_nat_eq_if_mod_four]



theorem mangoldtPrimeSquares_hasSum {a r X : ℝ} (ha : 0 < a) (hr : 0 < r) (hX : 0 < X) :
    HasSum (fun p : Nat.Primes =>
      chi4 ((p.val ^ 2 : ℕ) : ZMod 4) * (ArithmeticFunction.vonMangoldt (p.val ^ 2) : ℂ) /
        (Real.log ((p.val ^ 2 : ℕ) : ℝ) : ℂ) * inverseKernel a r ((p.val : ℝ) ^ 2 / X))
      (oddPrimeSquareSum (inverseKernel a r) X / 2) := by
  let f (p : ℕ) := if p.Prime ∧ 2 < p then inverseKernel a r ((p : ℝ) ^ 2 / X) else 0
  have hs : HasSum f (oddPrimeSquareSum (inverseKernel a r) X) :=
    (oddPrimeSquareSum_norm_summable ha hr hX).of_norm.hasSum
  have hsup : Function.support f ⊆ {p : ℕ | p.Prime} := by
    intro p hp
    by_contra hn
    exact hp (by simp [f, show ¬p.Prime from hn])
  have hpSum : HasSum (fun p : Nat.Primes => f p.val / 2)
      (oddPrimeSquareSum (inverseKernel a r) X / 2) :=
    ((hasSum_subtype_iff_of_support_subset hsup).mpr hs).div_const (2 : ℂ)
  convert hpSum using 1
  funext p
  rw [primeSquare_mangoldt_factor p.property]
  by_cases hp : 2 < p.val <;> simp [f, p.property, hp, div_eq_mul_inv, mul_comm]

private def tailSeries : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(3/2 : ℝ))



private lemma scaled_tails {a r T l u : ℝ} (ha : 0 < a) (hr : 0 < r) (hT : 0 < T)
    (hl : 2 ≤ l) (hlu : l ≤ u) :
    ‖oddPrimeSquareSum (inverseKernel a r) (T ^ 2) - primeWindowSum (scaledWeight a r T) l u‖ ≤
      l * (lineMass a r (1/8) * T ^ (1/4 : ℝ)) +
        (lineMass a r 2 * T ^ (4 : ℝ) * u ^ (-(5/2 : ℝ))) * tailSeries := by
  let W := Finset.Ioc ⌊l⌋₊ ⌊u⌋₊
  let S := Finset.Ioc 0 ⌊l⌋₊
  let f (p : ℕ) : ℂ := if p.Prime ∧ 2 < p then scaledWeight a r T p else 0
  let w (p : ℕ) : ℂ := if p ∈ W then (if p.Prime then scaledWeight a r T p else 0) else 0
  let A := lineMass a r (1/8) * T ^ (1/4 : ℝ)
  let D := lineMass a r 2 * T ^ (4 : ℝ) * u ^ (-(5/2 : ℝ))
  have hl0 : 0 < l := by linarith
  have hu0 := hl0.trans_le hlu
  have hA : 0 ≤ A := mul_nonneg (mass_nonneg ..) (Real.rpow_pos_of_pos hT _).le
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (mass_nonneg ..) (Real.rpow_pos_of_pos hT _).le)
    (Real.rpow_pos_of_pos hu0 _).le
  have hf : Summable f := (scaled_summable_norm ha hr hT).of_norm
  have hw : HasSum w (primeWindowSum (scaledWeight a r T) l u) := by
    have hz : ∀ n ∉ W, w n = 0 := by intro n hn; simp [w, hn]
    convert hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hz using 1
    exact Finset.sum_congr rfl fun n hn => by simp [w, hn]
  have hL : HasSum (fun p : ℕ => if p ∈ S then A else 0) ((⌊l⌋₊ : ℝ) * A) := by
    have hz : ∀ n ∉ S, (if n ∈ S then A else 0) = 0 := fun _ hn => ite_eq_right hn
    convert hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hz using 1
    rw [Finset.sum_congr rfl (g := fun _ => A) (fun _ hn => ite_eq_left hn)]
    simp [S]
  have hH := (Real.summable_nat_rpow.mpr (by norm_num : -(3/2 : ℝ) < -1)).hasSum.mul_left D
  have hbound (n : ℕ) : ‖f n - w n‖ ≤ (if n ∈ S then A else 0) + D * (n : ℝ) ^ (-(3/2 : ℝ)) := by
    have hlow : 0 ≤ (if n ∈ S then A else 0) := by split_ifs <;> positivity
    have hhigh : 0 ≤ D * (n : ℝ) ^ (-(3/2 : ℝ)) := by positivity
    by_cases hn : n ∈ W
    · have hlt := (Nat.floor_lt hl0.le).mp (Finset.mem_Ioc.mp hn).1
      have hn2 : 2 < n := by exact_mod_cast hl.trans_lt hlt
      simp only [f, w, hn2, and_true, ite_eq_left hn, sub_self, norm_zero]
      exact add_nonneg hlow hhigh
    · rw [show w n = 0 by simp [w, hn], sub_zero]
      by_cases hp : n.Prime ∧ 2 < n
      · have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hp.1.pos
        rw [show f n = scaledWeight a r T n from ite_eq_left hp]
        by_cases hnl : n ≤ ⌊l⌋₊
        · have hns : n ∈ S := Finset.mem_Ioc.mpr ⟨hp.1.pos, hnl⟩
          rw [ite_eq_left hns]
          refine (le_add_of_nonneg_right hhigh).trans' ?_
          have hb := scaled_power_bound ha hr hT hn0 (by norm_num : 0 < (1/8 : ℝ))
          rw [show 2 * (1/8 : ℝ) = 1/4 by norm_num] at hb
          refine hb.trans ((mul_le_mul_of_nonneg_left ?_ hA).trans_eq (mul_one A))
          exact (Real.rpow_le_rpow_of_nonpos one_pos (by exact_mod_cast hp.1.one_le)
            (by norm_num : -(1/4 : ℝ) ≤ 0)).trans_eq (Real.one_rpow _)
        · have hnu : ⌊u⌋₊ < n := lt_of_not_ge fun h => hn (Finset.mem_Ioc.mpr ⟨lt_of_not_ge hnl, h⟩)
          have hun := ((Nat.floor_lt hu0.le).mp hnu).le
          refine (le_add_of_nonneg_left hlow).trans' ?_
          have hb := scaled_power_bound ha hr hT hn0 (by norm_num : 0 < (2 : ℝ))
          rw [show 2 * (2 : ℝ) = 4 by norm_num, show -(4 : ℝ) = -(5/2) + -(3/2) by norm_num,
            Real.rpow_add hn0, ← mul_assoc] at hb
          exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hu0 hun (by norm_num : -(5/2 : ℝ) ≤ 0))
            (mul_nonneg (mass_nonneg ..) (Real.rpow_pos_of_pos hT _).le)) (Real.rpow_pos_of_pos hn0 _).le)
      · rw [show f n = 0 from ite_eq_right hp, norm_zero]; exact add_nonneg hlow hhigh
  have hsum : oddPrimeSquareSum (inverseKernel a r) (T ^ 2) = ∑' n : ℕ, f n := by
    simp only [oddPrimeSquareSum, f, scaledWeight, div_pow]
  rw [hsum, ← hw.tsum_eq, ← hf.tsum_sub hw.summable]
  exact (tsum_of_norm_bounded (hL.add hH) hbound).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.floor_le hl0.le) hA) le_rfl)

private lemma sq_exp_half (y : ℝ) : Real.exp (y/2) ^ 2 = Real.exp y := by
  rw [sq, ← Real.exp_add]; congr 1; ring

private lemma exponential_tails {a r y : ℝ} (ha : 0 < a) (hr : 0 < r) (hl : 2 ≤ Real.exp (y/4))
    (hy : 0 < y) :
    ‖oddPrimeSquareSum (inverseKernel a r) (Real.exp y) -
      primeWindowSum (scaledWeight a r (Real.exp (y/2))) (Real.exp (y/4)) (Real.exp (3*y/4))‖ ≤
      (lineMass a r (1/8) + lineMass a r 2 * tailSeries) * Real.exp (y/2) * Real.exp (-y/8) := by
  have hlu : Real.exp (y/4) ≤ Real.exp (3*y/4) := Real.exp_le_exp.mpr (by linarith)
  have h := scaled_tails ha hr (Real.exp_pos (y/2)) hl hlu
  rw [sq_exp_half] at h
  simp_rw [← Real.exp_mul] at h
  have he : Real.exp (y/4) * Real.exp (y/2 * (1/4)) = Real.exp (y/2) * Real.exp (-y/8) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he' : Real.exp (y/2*4) * Real.exp (3*y/4 * -(5/2)) ≤ Real.exp (y/2) * Real.exp (-y/8) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; linarith
  have hs : 0 ≤ tailSeries := tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc
    _ ≤ _ := h
    _ = lineMass a r (1/8) * (Real.exp (y/4) * Real.exp (y/2 * (1/4))) +
        (lineMass a r 2 * tailSeries) * (Real.exp (y/2*4) * Real.exp (3*y/4 * -(5/2))) := by ring
    _ ≤ _ := by
      rw [he, show (lineMass a r (1/8) + lineMass a r 2 * tailSeries) * Real.exp (y/2) * Real.exp (-y/8) =
        lineMass a r (1/8) * (Real.exp (y/2) * Real.exp (-y/8)) +
          (lineMass a r 2 * tailSeries) * (Real.exp (y/2) * Real.exp (-y/8)) by ring]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he' (mul_nonneg (mass_nonneg ..) hs))

private lemma exp_tail_le : ∀ᶠ y : ℝ in atTop, Real.exp (-y/8) ≤ 4096 / y ^ 4 := by
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    (tendsto_id.atTop_div_const (by norm_num : 0 < (8:ℝ)))
  filter_upwards [h0.eventually_lt_const (by norm_num : (0:ℝ) < 1), eventually_gt_atTop (0 : ℝ)] with y h hy
  change (y/8)^4 * Real.exp (-(y/8)) < 1 at h
  rw [neg_div, le_div_iff₀ (pow_pos hy 4)]
  linarith only [h]


def normalizedOddPrimeSquares (a r y : ℝ) : ℂ :=
  (y / (2 * Real.exp (y/2))) • oddPrimeSquareSum (inverseKernel a r) (Real.exp y)

private def abelConstant (a r C : ℝ) : ℝ :=
  (4096 * (lineMass a r (1/8) + lineMass a r 2 * tailSeries) +
    C * (2 * lineMass a r (1/2) + ∫ v in Ioi 0, variation a r v)) / 2

private lemma normalized_bound : ∃ C > 0, ∀ᶠ y : ℝ in atTop, ∀ {a r : ℝ}, 0 < a → 0 < r →
    ‖normalizedOddPrimeSquares a r y - squareCentralIntegral (inverseKernel a r) y‖ ≤
      abelConstant a r C / y ^ 3 := by
  obtain ⟨C, hC, hP⟩ := pnt_on_window
  refine ⟨C, hC, ?_⟩
  filter_upwards [hP, exp_tail_le, eventually_gt_atTop (0 : ℝ)] with y hyp hex hy
  intro a r ha hr
  let T := Real.exp (y/2)
  let l := Real.exp (y/4)
  let u := Real.exp (3*y/4)
  have hT : 0 < T := Real.exp_pos _
  have hlu : l ≤ u := Real.exp_le_exp.mpr (by linarith)
  have hw := scaled_window_error ha hr hT hyp.1 hlu (by positivity : 0 ≤ C/y^4)
    (fun t ht => hyp.2 t ht.1)
  have ht := exponential_tails ha hr hyp.1 hy
  have hs : 0 ≤ tailSeries := tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hcoef : 0 ≤ (lineMass a r (1/8) + lineMass a r 2 * tailSeries) * T :=
    mul_nonneg (add_nonneg (mass_nonneg ..) (mul_nonneg (mass_nonneg ..) hs)) hT.le
  have ht' := ht.trans (mul_le_mul_of_nonneg_left hex hcoef)
  rw [normalizedOddPrimeSquares, ← normalized_primeWindow_integral _ hy, ← smul_sub,
    norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hy (mul_pos (by norm_num) hT))]
  change y / (2*T) * ‖_ - (∫ t in l..u, scaledWeight a r T t / (Real.log t : ℂ))‖ ≤ _
  calc
    _ ≤ y/(2*T) * (((lineMass a r (1/8) + lineMass a r 2 * tailSeries) * T * (4096/y^4)) +
        ((C/y^4) * T * (2 * lineMass a r (1/2) + ∫ v in Ioi 0, variation a r v))) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ (primeWindowSum (scaledWeight a r T) l u) _).trans
        (add_le_add ht' hw)) (div_pos hy (mul_pos (by norm_num) hT)).le
    _ = _ := by unfold abelConstant; field_simp


theorem oddPrimeSquares_sub_central_isBigO {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (fun y : ℝ => normalizedOddPrimeSquares a r y - squareCentralIntegral (inverseKernel a r) y)
      =O[atTop] (fun y : ℝ => 1 / y ^ 3) := by
  obtain ⟨C, _, hC⟩ := normalized_bound
  apply IsBigO.of_bound (abelConstant a r C)
  filter_upwards [hC, eventually_gt_atTop (0:ℝ)] with y h hy
  simpa only [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (pow_pos hy 3)), mul_one_div] using h ha hr



theorem oddPrimeSquares_secondOrder {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (fun y : ℝ => normalizedOddPrimeSquares a r y -
      (mellinSymbol a r (1/2) / 2 - deriv (mellinSymbol a r) (1/2) / (2 * (y : ℂ))))
      =O[atTop] (fun y : ℝ => 1 / y ^ 2) := by
  obtain ⟨C, hC, h⟩ := (oddPrimeSquares_sub_central_isBigO ha hr).exists_pos
  apply IsBigO.of_bound (C + squareErrorConstant a r)
  filter_upwards [h.bound, eventually_ge_atTop (1:ℝ)] with y h₁ hy
  have hy0 := zero_lt_one.trans_le hy
  simp only [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (pow_pos hy0 3))] at h₁
  rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (pow_pos hy0 2)), add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (squareCentralIntegral (inverseKernel a r) y) _).trans
    (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left ?_ hC.le)) ?_)
  · apply one_div_le_one_div_of_le (pow_pos hy0 2)
    exact pow_le_pow_right₀ hy (by decide : 2 ≤ 3)
  · simpa only [mul_one_div] using inverseKernel_squareCentral_error ha hr hy0


private lemma line_masses_box {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ d ∈ Icc (1/8 : ℝ) 2,
      lineMass a r d ≤ B ∧ lineDerivMass a r d ≤ B := by
  obtain ⟨C, hC, hM⟩ := mellinSymbol_polyBound_box (a₁ := a₁) (r₁ := r₁) (b := 2)
    ha₀ hr₀ (by norm_num : 0 < (1/8 : ℝ)) 3
  let g (t : ℝ) := 3 * C * (1 + ‖t‖) ^ (-(2 : ℝ))
  have hi : Integrable g :=
    (integrable_one_add_norm (E := ℝ) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)).const_mul (3*C)
  have hg : 0 ≤ ∫ t, g t := integral_nonneg fun t => by dsimp [g]; positivity
  refine ⟨(1/(2 * Real.pi)) * ∫ t, g t, by positivity, fun a ha r hr d hd => ?_⟩
  have hd0 : 0 < d := lt_of_lt_of_le (by norm_num) hd.1
  have hdom (t : ℝ) : (1 + ‖vertical d t‖) * ‖mellinSymbol a r (vertical d t)‖ ≤ g t := by
    have hbase : 0 < 1 + |t| := by positivity
    have hv : ‖vertical d t‖ ≤ d + |t| := by
      simpa [vertical, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0] using
        (norm_add_le (d : ℂ) ((t : ℂ) * Complex.I))
    calc
      _ ≤ (3 * (1 + |t|)) * (C / (1 + |t|)^3) :=
        mul_le_mul (by linarith only [hv, hd.2, abs_nonneg t]) (hM a ha r hr d hd t)
          (norm_nonneg _) (by positivity)
      _ = g t := by
        dsimp [g]
        rw [Real.rpow_neg hbase.le, Real.rpow_two]
        field_simp
  have hfac : 0 ≤ 1 / (2 * Real.pi) := by positivity
  constructor
  · apply mul_le_mul_of_nonneg_left _ hfac
    apply integral_mono_of_nonneg (.of_forall fun t => norm_nonneg _) hi
    exact .of_forall fun t => (le_mul_of_one_le_left (norm_nonneg _) (by linarith only [norm_nonneg (vertical d t)])).trans (hdom t)
  · apply mul_le_mul_of_nonneg_left _ hfac
    apply integral_mono_of_nonneg (.of_forall fun t => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hi
    exact .of_forall fun t => (mul_le_mul_of_nonneg_right (by linarith : ‖vertical d t‖ ≤ 1 + ‖vertical d t‖)
      (norm_nonneg _)).trans (hdom t)


private def squareEnvelope (v : ℝ) : ℝ := if v ≤ 1 then v ^ (-(1/2 : ℝ)) else v ^ (-(2 : ℝ))

private lemma squareEnvelope_integrable : IntegrableOn squareEnvelope (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  apply IntegrableOn.union
  · have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(1/2 : ℝ)))
    exact h.congr_fun (fun _ hv => (ite_eq_left hv.2).symm) measurableSet_Ioc
  · have h := integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) one_pos
    exact h.congr_fun (fun _ hv => (ite_eq_right (not_le.mpr hv)).symm) measurableSet_Ioi

private lemma log_sq_power {v : ℝ} (hv : 0 < v) :
    Real.log v ^ 2 ≤ 64 * (if v ≤ 1 then v ^ (-(1/4 : ℝ)) else v ^ (1/4 : ℝ)) := by
  let z := |Real.log v| / 8
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have h := pow_le_pow_left₀ hz (by linarith only [Real.add_one_le_exp z] : z ≤ Real.exp z) 2
  rw [sq (Real.exp z), ← Real.exp_add] at h
  have he : z + z = |Real.log v| / 4 := by dsimp [z]; ring
  have hz2 : z ^ 2 = Real.log v ^ 2 / 64 := by dsimp [z]; rw [div_pow, sq_abs]; norm_num
  rw [hz2, he] at h
  split_ifs with hv1
  · rw [abs_of_nonpos (Real.log_nonpos hv.le hv1)] at h
    rw [Real.rpow_def_of_pos hv, show Real.log v * -(1/4 : ℝ) = -Real.log v / 4 by ring]
    linarith only [h]
  · rw [abs_of_nonneg (Real.log_nonneg (le_of_not_ge hv1))] at h
    rw [Real.rpow_def_of_pos hv, mul_one_div]; linarith only [h]

private lemma envelope_bounds {a r B v : ℝ} (ha : 0 < a) (hr : 0 < r) (hB : 0 ≤ B) (hv : 0 < v)
    (hline : ∀ d ∈ Icc (1/8 : ℝ) 2, lineMass a r d ≤ B ∧ lineDerivMass a r d ≤ B) :
    variation a r v ≤ (2*B) * squareEnvelope v ∧
      Real.log v ^ 2 * ‖inverseKernel a r (v ^ 2)‖ ≤ (64*B) * squareEnvelope v := by
  have hp {d : ℝ} (hd : d ∈ Icc (1/8 : ℝ) 2) :
      variation a r v ≤ (2*B) * v ^ (-(2*d)) ∧ ‖inverseKernel a r (v^2)‖ ≤ B * v ^ (-(2*d)) := by
    have hd0 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/8) hd.1
    exact ⟨(variation_le ha hr hd0 hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hline d hd).2 (by norm_num)) (Real.rpow_pos_of_pos hv _).le),
      (kernel_scaled_bound ha hr hd0 hv).trans (mul_le_mul_of_nonneg_right (hline d hd).1 (Real.rpow_pos_of_pos hv _).le)⟩
  by_cases hv1 : v ≤ 1
  · obtain ⟨hd, hk⟩ := hp (left_mem_Icc.mpr (by norm_num : (1/8:ℝ) ≤ 2))
    rw [show 2 * (1/8 : ℝ) = 1/4 by norm_num] at hd hk
    rw [squareEnvelope, ite_eq_left hv1]
    constructor
    · exact hd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hv hv1 (by norm_num)) (by positivity))
    · have hl := log_sq_power hv
      rw [ite_eq_left hv1] at hl
      refine (mul_le_mul hl hk (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [mul_mul_mul_comm, ← Real.rpow_add hv, show -(1/4 : ℝ) + -(1/4) = -(1/2) by norm_num]
  · obtain ⟨hd, hk⟩ := hp (right_mem_Icc.mpr (by norm_num : (1/8:ℝ) ≤ 2))
    rw [show 2 * (2 : ℝ) = 4 by norm_num] at hd hk
    rw [squareEnvelope, ite_eq_right hv1]
    constructor
    · exact hd.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hv1) (by norm_num)) (by positivity))
    · have hl := log_sq_power hv
      rw [ite_eq_right hv1] at hl
      refine (mul_le_mul hl hk (norm_nonneg _) (by positivity)).trans ?_
      rw [mul_mul_mul_comm, ← Real.rpow_add hv]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hv1) (by norm_num)) (by positivity)



private lemma error_constants_box {a₀ a₁ r₀ r₁ P : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hP : 0 ≤ P) : ∃ A ≥ 0, ∃ D ≥ 0, ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁,
      abelConstant a r P ≤ A ∧ squareErrorConstant a r ≤ D := by
  obtain ⟨B, hB, hmass⟩ := line_masses_box (a₁ := a₁) (r₁ := r₁) ha₀ hr₀
  let I := ∫ v in Ioi (0 : ℝ), squareEnvelope v
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun v hv => by
    unfold squareEnvelope
    split <;> exact (Real.rpow_pos_of_pos hv _).le
  have ht : 0 ≤ tailSeries := tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  let A := (4096 * (B + B * tailSeries) + P * (2 * B + (2 * B) * I)) / 2
  let D := 24 * ((64 * B) * I)
  refine ⟨A, by dsimp only [A]; positivity, D, by dsimp only [D]; positivity, ?_⟩
  intro a ha r hr
  have ha' := ha₀.trans_le ha.1
  have hr' := hr₀.trans_le hr.1
  have hm := hmass a ha r hr
  have hv (v : ℝ) (hv : 0 < v) := envelope_bounds ha' hr' hB hv hm
  have hV := setIntegral_mono_on (variation_integrable ha' hr')
    (squareEnvelope_integrable.const_mul (2 * B)) measurableSet_Ioi (fun v hv₀ => (hv v hv₀).1)
  have hL := setIntegral_mono_on (inverseKernel_squareLogSq_integrable ha' hr')
    (squareEnvelope_integrable.const_mul (64 * B)) measurableSet_Ioi (fun v hv₀ => (hv v hv₀).2)
  rw [integral_const_mul] at hV hL
  have hsmall := (hm (1/8) ⟨le_rfl, by norm_num⟩).1
  have hmid := (hm (1/2) ⟨by norm_num, by norm_num⟩).1
  have hlarge := (hm 2 ⟨by norm_num, le_rfl⟩).1
  constructor
  · exact div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hsmall (mul_le_mul_of_nonneg_right hlarge ht)) (by norm_num))
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmid (by norm_num)) hV) hP))
      (by norm_num)
  · exact mul_le_mul_of_nonneg_left hL (by norm_num)



theorem oddPrimeSquares_uniform_box {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) :
    ∃ C > 0, ∀ᶠ y : ℝ in atTop, ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁,
      ‖normalizedOddPrimeSquares a r y - squareCentralIntegral (inverseKernel a r) y‖ ≤ C / y ^ 3 ∧
      ‖normalizedOddPrimeSquares a r y -
        (mellinSymbol a r (1/2) / 2 - deriv (mellinSymbol a r) (1/2) / (2 * (y : ℂ)))‖ ≤ C / y ^ 2 := by
  obtain ⟨P, hP, hbridge⟩ := normalized_bound
  obtain ⟨A, hA, D, hD, hconst⟩ := error_constants_box (a₁ := a₁) (r₁ := r₁) ha₀ hr₀ hP.le
  refine ⟨1 + A + D, by positivity, ?_⟩
  filter_upwards [hbridge, eventually_ge_atTop (1 : ℝ)] with y h hy
  intro a ha r hr
  have ha' := ha₀.trans_le ha.1
  have hr' := hr₀.trans_le hr.1
  have hy' := zero_lt_one.trans_le hy
  obtain ⟨hab, hsq⟩ := hconst a ha r hr
  have h₃ := (h ha' hr').trans (div_le_div_of_nonneg_right hab (pow_pos hy' 3).le)
  have h₂ := (inverseKernel_squareCentral_error ha' hr' hy').trans
    (div_le_div_of_nonneg_right hsq (pow_pos hy' 2).le)
  constructor
  · exact h₃.trans (div_le_div_of_nonneg_right (by linarith) (pow_pos hy' 3).le)
  · have hpow : A / y ^ 3 ≤ A / y ^ 2 :=
      div_le_div_of_nonneg_left hA (pow_pos hy' 2) (pow_le_pow_right₀ hy (by decide : 2 ≤ 3))
    calc
      _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (squareCentralIntegral (inverseKernel a r) y) _
      _ ≤ A / y ^ 2 + D / y ^ 2 := add_le_add (h₃.trans hpow) h₂
      _ ≤ _ := by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (pow_pos hy' 2).le



theorem oddPrimeSquares_uniform_compact {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hpos : S ⊆ Ioi 0 ×ˢ Ioi 0) :
    ∃ C > 0, ∀ᶠ y : ℝ in atTop, ∀ q ∈ S,
      ‖normalizedOddPrimeSquares q.1 q.2 y - squareCentralIntegral (inverseKernel q.1 q.2) y‖ ≤ C / y ^ 3 ∧
      ‖normalizedOddPrimeSquares q.1 q.2 y -
        (mellinSymbol q.1 q.2 (1/2) / 2 - deriv (mellinSymbol q.1 q.2) (1/2) / (2 * (y : ℂ)))‖ ≤ C / y ^ 2 := by
  rcases S.eq_empty_or_nonempty with he | hne
  · subst S
    exact ⟨1, one_pos, .of_forall (by simp)⟩
  obtain ⟨al, hal, hminA⟩ := hS.exists_isMinOn hne continuous_fst.continuousOn
  obtain ⟨au, _, hmaxA⟩ := hS.exists_isMaxOn hne continuous_fst.continuousOn
  obtain ⟨rl, hrl, hminR⟩ := hS.exists_isMinOn hne continuous_snd.continuousOn
  obtain ⟨ru, _, hmaxR⟩ := hS.exists_isMaxOn hne continuous_snd.continuousOn
  obtain ⟨C, hC, hb⟩ := oddPrimeSquares_uniform_box (a₁ := au.1) (r₁ := ru.2) (hpos hal).1 (hpos hrl).2
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with y hy
  intro q hq
  exact hy q.1 ⟨hminA hq, hmaxA hq⟩ q.2 ⟨hminR hq, hmaxR hq⟩

end Fujii.PrimeSquareAbel
