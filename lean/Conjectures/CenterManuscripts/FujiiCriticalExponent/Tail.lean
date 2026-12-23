import Conjectures.CenterManuscripts.FujiiOriginalFailure.LogWeightedInversion
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Cubes
import Mathlib.Analysis.PSeries
import Conjectures.CenterManuscripts.FujiiOriginalFailure.DigammaDifference
import Conjectures.CenterManuscripts.FujiiOriginalFailure.BetaZeroMassArchimedean
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: EffectiveMangoldtTail, EffectiveBetaLine
-/

noncomputable section
open MeasureTheory Set Filter
namespace Fujii.EffectiveMangoldt
open CubeBounds

abbrev startingLine (a y u : ℝ) : ℂ := VerticalIntegral' (shiftedIntegrand a 1 u y) 2

private lemma char_eq_real (n : ℕ) : ((chi4 (n : ZMod 4)).re : ℂ) = chi4 (n : ZMod 4) := by
  simp [chi4]

private lemma damped_small (a y u : ℝ) {n : ℕ} (hn : n ≤ 2) : dampedMangoldtTerm a 1 y n u = 0 := by
  interval_cases n <;> norm_num [dampedMangoldtTerm, signedMangoldt, chi4,
    ArithmeticFunction.vonMangoldt_apply_one, ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₄]

private lemma factor (a y u : ℝ) (n : ℕ) : dampedMangoldtTerm a 1 y n u =
    (Real.exp (-Real.log n * u) : ℂ) * dampedMangoldtTerm a 1 y n 0 := by
  simp only [dampedMangoldtTerm, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one]; ring

private lemma exp_slice {a : ℝ} (ha : 0 < a) (y : ℝ) {n : ℕ} (hn : 0 < n) :
    inverseKernel a 1 (n / Real.exp y) = (expWeight a (Real.exp y) n : ℂ) :=
  mellinInv_symbol_one ha one_pos (div_pos (Nat.cast_pos.mpr hn) (Real.exp_pos _))

private lemma logWeighted_exp {a : ℝ} (ha : 0 < a) (y : ℝ) (n : ℕ) :
    logWeightedTerm a 1 y n = (mangoldtTerm a (Real.exp y) n : ℂ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [logWeightedTerm, signedMangoldt, mangoldtTerm]
  rw [logWeightedTerm, signedMangoldt, exp_slice ha y hn, mangoldtTerm]
  push_cast
  rw [char_eq_real]

private lemma abs_mangoldt_le_one {a X : ℝ} (hX : 0 < X) {n : ℕ} (hn : 1 < n) :
    |mangoldtTerm a X n| ≤ 1 := by
  have hl := Real.log_pos (Nat.one_lt_cast.mpr hn : 1 < (n : ℝ))
  have hc : |(chi4 (n : ZMod 4)).re| ≤ 1 := by
    change |(((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ)).re| ≤ 1
    rw [Complex.intCast_re, ZMod.χ₄_nat_eq_if_mod_four]; split_ifs <;> norm_num
  have hw : expWeight a X n ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hX.le) _))
  rw [mangoldtTerm, abs_mul, abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    abs_of_pos hl, abs_of_pos (expWeight_pos ..)]
  exact (mul_le_of_le_one_left (expWeight_pos ..).le ((div_le_one₀ hl).mpr
    ((mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hc).trans
      ArithmeticFunction.vonMangoldt_le_log))).trans hw

theorem integrableOn_startingLine {a : ℝ} (ha : 0 < a) (y : ℝ) :
    IntegrableOn (startingLine a y) (Ioi 0) := by
  let mass := ∑' n, ‖dampedMangoldtTerm a 1 y n 0‖
  have hc := (dampedMangoldt_hasSum ha one_pos (le_refl 0) y).summable.norm
  have hm : Measurable (fun u ↦ ∑' n, dampedMangoldtTerm a 1 y n u) :=
    .tsum (fun n ↦ by unfold dampedMangoldtTerm; fun_prop)
  have he : (fun u ↦ ∑' n, dampedMangoldtTerm a 1 y n u) =ᵐ[volume.restrict (Ioi 0)] startingLine a y := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with u hu
    exact (dampedMangoldt_hasSum ha one_pos hu.le y).tsum_eq
  apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (Real.log_pos (by norm_num : (1:ℝ)<2))) 0).mul_const mass).mono'
    (hm.aestronglyMeasurable.congr he)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with u hu
  have hs := dampedMangoldt_hasSum ha one_pos hu.le y
  rw [startingLine, ← hs.tsum_eq]
  apply (norm_tsum_le_tsum_norm hs.summable.norm).trans
  dsimp only [mass]
  rw [← tsum_mul_left]
  apply hs.summable.norm.tsum_le_tsum _ (hc.mul_left _)
  intro n
  by_cases hn : n ≤ 2
  · simp only [damped_small _ _ _ hn, norm_zero, mul_zero, le_refl]
  rw [factor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (Real.log_le_log (by norm_num)
    (by exact_mod_cast (show 2 ≤ n by omega)))) hu.le)

private lemma square_series (k : ℕ) : Summable (fun j : ℕ ↦ 1 / ((j + k : ℕ) : ℝ)^2) :=
  (summable_nat_add_iff k).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))

theorem sum_inv_sq_from_three_le : (∑' j : ℕ, 1 / ((j+3 : ℕ) : ℝ)^2) ≤ 25/63 := by
  have partialBound (N : ℕ) : ∑ j ∈ Finset.range N, 1 / ((j+4 : ℕ) : ℝ)^2 ≤
      2 / 7 - 1 / ((N : ℝ) + 7/2) := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      apply (add_le_add ih (le_refl _)).trans
      push_cast
      have hn := Nat.cast_nonneg (α := ℝ) N
      field_simp; nlinarith
  have tail : (∑' j : ℕ, 1 / ((j+4 : ℕ) : ℝ)^2) ≤ 2/7 :=
    le_of_tendsto (square_series 4).hasSum.tendsto_sum_nat (.of_forall fun N ↦
      (partialBound N).trans (sub_le_self _ (by positivity)))
  rw [← (square_series 3).sum_add_tsum_nat_add 1, Finset.sum_range_one]
  change 1 / (3:ℝ)^2 + (∑' j : ℕ, 1 / ((j+4 : ℕ) : ℝ)^2) ≤ 25/63
  linarith

private lemma damping_at_two {n : ℕ} (hn : 0 < n) : Real.exp (-Real.log n * 2) = 1 / (n : ℝ)^2 := by
  rw [show -Real.log n * 2 = -(2 * Real.log n) by ring, Real.exp_neg,
    two_mul, Real.exp_add, Real.exp_log (Nat.cast_pos.mpr hn), pow_two, one_div]

private lemma integrable_term (a y : ℝ) (n : ℕ) : IntegrableOn (dampedMangoldtTerm a 1 y n) (Ioi 2) := by
  by_cases hn : n ≤ 2
  · rw [show dampedMangoldtTerm a 1 y n = 0 from funext fun _ ↦ damped_small _ _ _ hn]
    exact integrable_zero _ _ _
  have hl := Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < n))
  rw [show dampedMangoldtTerm a 1 y n = _ from funext fun u ↦ factor a y u n]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hl) 2).ofReal.mul_const _

private lemma term_integrals {a : ℝ} (ha : 0 < a) (y : ℝ) (n : ℕ) :
    (∫ u in Ioi (2:ℝ), dampedMangoldtTerm a 1 y n u) =
        ((mangoldtTerm a (Real.exp y) n / (n:ℝ)^2 : ℝ) : ℂ) ∧
    (∫ u in Ioi (2:ℝ), ‖dampedMangoldtTerm a 1 y n u‖) = |mangoldtTerm a (Real.exp y) n| / (n:ℝ)^2 := by
  by_cases hn : n ≤ 2
  · simp_rw [damped_small _ _ _ hn]
    interval_cases n <;> norm_num [mangoldtTerm, chi4, ArithmeticFunction.vonMangoldt_apply_one, ZMod.χ₄]
  have hl := Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < n))
  have hd : dampedMangoldtTerm a 1 y n 0 =
      ((mangoldtTerm a (Real.exp y) n * Real.log n : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← logWeighted_exp ha]
    simp only [dampedMangoldtTerm, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one, logWeightedTerm]
    conv_lhs => rw [← div_mul_cancel₀ (signedMangoldt n) (Complex.ofReal_ne_zero.mpr hl.ne')]
    ring
  have hf : dampedMangoldtTerm a 1 y n = fun u ↦ (Real.exp (-Real.log n * u) : ℂ) *
      ((mangoldtTerm a (Real.exp y) n * Real.log n : ℝ) : ℂ) :=
    funext fun u ↦ (factor a y u n).trans (congrArg _ hd)
  rw [hf]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_pos hl]
  rw [integral_mul_const, integral_complex_ofReal, integral_mul_const,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hl), neg_div_neg_eq, damping_at_two (by omega)]
  constructor
  · rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  · field_simp

private lemma norm_majorant {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Summable (fun n ↦ ∫ u in Ioi (2:ℝ), ‖dampedMangoldtTerm a 1 y n u‖) := by
  apply (summable_nat_add_iff 3).mp
  apply (square_series 3).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
  intro j
  rw [(term_integrals ha y _).2]
  exact div_le_div_of_nonneg_right (abs_mangoldt_le_one (a := a) (Real.exp_pos y) (by omega : 1 < j+3)) (sq_nonneg _)

theorem tail_hasSum {a : ℝ} (ha : 0 < a) (y : ℝ) :
    HasSum (fun n : ℕ ↦ ((mangoldtTerm a (Real.exp y) n / (n:ℝ)^2 : ℝ) : ℂ))
      (∫ u in Ioi (2:ℝ), startingLine a y u) := by
  have h := hasSum_integral_of_summable_integral_norm (integrable_term a y) (norm_majorant ha y)
  rw [setIntegral_congr_fun (f := fun u ↦ ∑' n, dampedMangoldtTerm a 1 y n u) measurableSet_Ioi
    (fun u hu ↦ (dampedMangoldt_hasSum ha one_pos (by linarith [show 2 < u from hu]) y).tsum_eq)] at h
  simpa only [(term_integrals ha y _).1] using h

theorem startingLine_tail_norm_le {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ‖∫ u in Ioi (2:ℝ), startingLine a y u‖ ≤ 25/63 := by
  let f (n : ℕ) : ℂ := ((mangoldtTerm a (Real.exp y) n / (n:ℝ)^2 : ℝ) : ℂ)
  have hs : HasSum f _ := tail_hasSum ha y
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add 3]
  have hzero : ∑ n ∈ Finset.range 3, f n = 0 := by
    norm_num [Finset.sum_range_succ, f, mangoldtTerm, chi4, ArithmeticFunction.vonMangoldt_apply_one, ZMod.χ₄]
  rw [hzero, zero_add]
  have hs' := ((summable_nat_add_iff 3).mpr hs.summable).norm
  apply (norm_tsum_le_tsum_norm hs').trans ((hs'.tsum_le_tsum _ (square_series 3)).trans sum_inv_sq_from_three_le)
  intro j
  simp only [f, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ((j+3 : ℕ) : ℝ))]
  exact div_le_div_of_nonneg_right (abs_mangoldt_le_one (a := a) (Real.exp_pos y) (by omega : 1 < j+3)) (sq_nonneg _)

theorem mangoldt_sub_startingLine_norm_le {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    ‖((∑' n, mangoldtTerm a X n : ℝ) : ℂ) - ∫ u in (0:ℝ)..2, startingLine a (Real.log X) u‖ ≤ 25/63 := by
  have h := (logWeighted_hasSum ha one_pos (Real.log X)).tsum_eq
  simp_rw [logWeighted_exp ha, Real.exp_log hX] at h
  rw [Complex.ofReal_tsum, h, ← intervalIntegral.integral_Ioi_sub_Ioi
    (integrableOn_startingLine ha (Real.log X)) (by norm_num : (0:ℝ) ≤ 2), sub_sub_cancel]
  exact startingLine_tail_norm_le ha _

end Fujii.EffectiveMangoldt

end

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology
namespace Fujii.EffectiveMangoldt

private lemma summable_shift {p : ℝ} (hp : p < -1) (k : ℕ) :
    Summable (fun j : ℕ ↦ ((j+k : ℕ) : ℝ)^p) :=
  (Real.summable_nat_rpow.mpr hp).comp_injective (add_left_injective k)

private lemma sum_from_two {p : ℝ} (hp : p < -1) :
    (∑' j : ℕ, ((j+2 : ℕ) : ℝ)^p) ≤ -1 / (p+1) := by
  apply le_of_tendsto' (summable_shift hp 2).tendsto_sum_tsum_nat
  intro N
  have h : AntitoneOn (fun x : ℝ ↦ x^p) (Icc 1 (1+N)) := fun x hx _ _ hxy ↦
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx.1) hxy (by linarith)
  calc
    _ = ∑ i ∈ Finset.range N, ((1 : ℝ) + ((i+1 : ℕ) : ℝ))^p := by
      apply Finset.sum_congr rfl; intro i _; push_cast; ring_nf
    _ ≤ ∫ x in (1:ℝ)..1+N, x^p := h.sum_le_integral
    _ ≤ ∫ x in Ioi (1:ℝ), x^p := by
      rw [intervalIntegral.integral_of_le (by simp)]
      have hsub : Ioc (1:ℝ) (1+N) ⊆ Ioi 1 := fun _ hx ↦ hx.1
      apply setIntegral_mono_set (s := Ioc (1:ℝ) (1+N)) (integrableOn_Ioi_rpow_of_lt hp zero_lt_one) _ (.of_forall fun _ hx ↦ hsub hx)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact Real.rpow_nonneg (zero_le_one.trans (le_of_lt hx)) _
    _ = _ := by rw [integral_Ioi_rpow_of_lt hp zero_lt_one, Real.one_rpow]

private lemma log_le_fractional_power {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 3/2 * x^(1/4:ℝ) := by
  have h := Real.add_one_le_exp (Real.log x / 4 - 1)
  have h' : Real.log x / 4 ≤ Real.exp (Real.log x / 4) / Real.exp 1 := by
    rw [← Real.exp_sub]; linarith only [h]
  have hE : (8/3:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h'' : Real.exp (Real.log x / 4) / Real.exp 1 ≤ (3/8) * Real.exp (Real.log x / 4) := by
    apply (div_le_iff₀ (Real.exp_pos 1)).mpr
    have hmul := mul_le_mul_of_nonneg_left hE (Real.exp_pos (Real.log x / 4)).le
    linarith only [hmul]
  rw [Real.rpow_def_of_pos hx, show Real.log x * (1/4) = Real.log x / 4 by ring]
  linarith only [h', h'']

theorem beta_logDeriv_three_halves_le {z : ℂ} (hz : z.re = 3/2) : ‖logDeriv chi4.LFunction z‖ ≤ 6 := by
  obtain ⟨hs,hv⟩ := ExplicitFormulaBridge.chi4_vonMangoldt (show 1 < z.re by rw [hz]; norm_num)
  change Summable (LSeries.term signedMangoldt z) at hs
  have he : (∑' n, LSeries.term signedMangoldt z n) = -logDeriv chi4.LFunction z := by
    change LSeries signedMangoldt z = _ at hv
    simpa only [LSeries, logDeriv_apply, neg_div] using hv
  let p : ℝ := -5/4
  have hp : p < -1 := by norm_num [p]
  have hterm (n : ℕ) : ‖LSeries.term signedMangoldt z (n+2)‖ ≤ 3/2 * ((n+2 : ℕ):ℝ)^p := by
    let k : ℕ := n+2
    have hkp : 0 < (k : ℝ) := by dsimp [k]; positivity
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := k)
    have hL : ‖signedMangoldt k‖ ≤ Real.log k := by
      rw [signedMangoldt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ]
      exact (mul_le_of_le_one_left hΛ (chi4.norm_le_one _)).trans ArithmeticFunction.vonMangoldt_le_log
    change ‖LSeries.term signedMangoldt z k‖ ≤ _
    simp only [LSeries.norm_term_eq, ite_eq_right (show k ≠ 0 by dsimp [k]; omega), hz]
    calc _ ≤ (3/2 * (k:ℝ)^(1/4:ℝ)) / (k:ℝ)^(3/2:ℝ) := by
           exact div_le_div_of_nonneg_right (hL.trans (log_le_fractional_power hkp)) (Real.rpow_pos_of_pos hkp _).le
         _ = _ := by rw [mul_div_assoc, ← Real.rpow_sub hkp]; norm_num [p, k]
  have h0 : (∑ i ∈ Finset.range 2, ‖LSeries.term signedMangoldt z i‖) = 0 := by
    simp [Finset.sum_range_succ, signedMangoldt, ArithmeticFunction.vonMangoldt_apply_one, LSeries.term]
  calc
    _ = ‖∑' n, LSeries.term signedMangoldt z n‖ := by rw [he, norm_neg]
    _ ≤ ∑' n, ‖LSeries.term signedMangoldt z n‖ := norm_tsum_le_tsum_norm hs.norm
    _ = ∑' n : ℕ, ‖LSeries.term signedMangoldt z (n+2)‖ := by
      rw [← hs.norm.sum_add_tsum_nat_add 2, h0, zero_add]
    _ ≤ ∑' n : ℕ, 3/2 * ((n+2 : ℕ) : ℝ)^p :=
      (hs.norm.comp_injective (add_left_injective 2)).tsum_le_tsum hterm ((summable_shift hp 2).mul_left _)
    _ ≤ _ := by
      rw [tsum_mul_left]
      have h := sum_from_two hp
      have he : -1 / (p+1) = 4 := by norm_num [p]
      rw [he] at h
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3/2)).trans (by norm_num)

private lemma inv_sq_sum : (∑' n : ℕ, ((n+1 : ℕ) : ℝ)^(-2:ℝ)) ≤ 2 := by
  rw [(summable_shift (by norm_num : (-2:ℝ) < -1) 1).tsum_eq_zero_add]
  simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, Nat.add_assoc, Nat.reduceAdd]
  have h := sum_from_two (by norm_num : (-2:ℝ) < -1)
  linarith

private lemma reciprocal_diff_bound {z : ℂ} (hz : 1 ≤ z.re) (k : ℕ) :
    ‖((1:ℂ)+k)⁻¹ - (z+k)⁻¹‖ ≤ ‖z-1‖ * ((k+1:ℕ):ℝ)^(-2:ℝ) := by
  have hpos : 0 < (k : ℝ) + 1 := by positivity
  have hzr : (z+k).re = z.re + k := by simp
  have hkr : ((1:ℂ)+k).re = 1 + k := by simp
  have hk : z+k ≠ 0 := Complex.ne_zero_of_re_pos (by rw [hzr]; linarith only [hz,hpos])
  have hk' : (1:ℂ)+k ≠ 0 := Complex.ne_zero_of_re_pos (by rw [hkr]; linarith only [hpos])
  have hdiv : ((1:ℂ)+k)⁻¹ - (z+k)⁻¹ = (z-1)/(((1:ℂ)+k)*(z+k)) := by field_simp [hk,hk']; ring
  have hb : (k:ℝ)+1 ≤ ‖z+k‖ := by linarith only [hz,hzr,Complex.re_le_norm (z+k)]
  have hb' : (k:ℝ)+1 ≤ ‖(1:ℂ)+k‖ := by linarith only [hkr,Complex.re_le_norm (1+k)]
  rw [hdiv, norm_div, norm_mul]
  calc _ ≤ ‖z-1‖ / ((k:ℝ)+1)^2 := div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hpos)
           (by rw [sq]; exact mul_le_mul hb' hb hpos.le (norm_nonneg _))
       _ = _ := by
         rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg hpos.le]
         norm_num [div_eq_mul_inv]

private lemma digamma_diff_bound {z : ℂ} (hz : 1 ≤ z.re) :
    ‖digamma z - digamma 1‖ ≤ ‖z-1‖ * 2 := by
  let b (k : ℕ) : ℝ := ((k+1 : ℕ) : ℝ)^(-2 : ℝ)
  have hdiff := hasSum_digamma_sub (s := (1:ℂ)) (w := z) (by norm_num) (zero_lt_one.trans_le hz)
  have hsum : Summable b := summable_shift (p := -2) (by norm_num) 1
  have hcomp : HasSum (fun k ↦ ‖z-1‖ * b k) (‖z-1‖ * ∑' k, b k) := hsum.hasSum.mul_left _
  have hn := HasSum.norm_le_of_bounded (f := fun k : ℕ ↦ ((1:ℂ)+k)⁻¹ - (z+k)⁻¹)
    (g := fun k ↦ ‖z-1‖ * b k) hdiff hcomp (reciprocal_diff_bound hz)
  exact hn.trans (mul_le_mul_of_nonneg_left inv_sq_sum (norm_nonneg _))

private lemma norm_digamma_one : ‖digamma 1‖ = Real.eulerMascheroniConstant := by
  rw [digamma_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant)]

theorem norm_digamma_le_euler_add {z : ℂ} (hz : 1 ≤ z.re) :
    ‖digamma z‖ ≤ Real.eulerMascheroniConstant + 2 * ‖z-1‖ := by
  calc ‖digamma z‖ ≤ ‖digamma z - digamma 1‖ + ‖digamma 1‖ := (norm_le_insert' (digamma z) (digamma 1)).trans_eq (add_comm ..)
       _ ≤ ‖z-1‖ * 2 + Real.eulerMascheroniConstant := add_le_add (digamma_diff_bound hz) norm_digamma_one.le
       _ = _ := by ring

private theorem betaOdd : chi4.Odd := by
  change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
  rw [show ZMod.χ₄ (-1 : ZMod 4) = -1 from by decide]
  norm_num

private abbrev completed := chi4.completedLFunction

private lemma completed_reflect (w : ℂ) : completed (1-w) =
    (4:ℂ)^(w-1/2) * chi4.rootNumber * completed w := by
  have hi : chi4⁻¹ = chi4 := (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).inv
  simpa only [hi, Nat.cast_ofNat] using ExplicitFormulaBridge.chi4_isPrimitive.completedLFunction_one_sub w

private lemma gamma_nonzero {w : ℂ} (hw : -1 < w.re) : chi4.gammaFactor w ≠ 0 := by
  rw [betaOdd.gammaFactor_def]
  exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

private lemma beta_as_quotient : chi4.LFunction = fun w ↦ completed w / chi4.gammaFactor w :=
  funext fun w ↦ chi4.LFunction_eq_completed_div_gammaFactor w (.inr (by decide))

private lemma completed_nonzero_pair {z : ℂ} (hz : z.re = -1/2) : completed z ≠ 0 ∧ completed (1-z) ≠ 0 := by
  have hr : chi4.LFunction (1-z) ≠ 0 := ExplicitFormulaBridge.chi4_nonzero_of_one_le_re (by simp [hz]; norm_num)
  rw [beta_as_quotient] at hr
  have hc : completed (1-z) ≠ 0 := fun h ↦ hr (by simp [h])
  exact ⟨fun h ↦ hc (by simp [completed_reflect, h]), hc⟩

theorem beta_nonzero_neg_half {z : ℂ} (hz : z.re = -1/2) : chi4.LFunction z ≠ 0 := by
  rw [beta_as_quotient]
  exact div_ne_zero (completed_nonzero_pair hz).1 (gamma_nonzero (by rw [hz]; norm_num))

private lemma logDeriv_beta_completed {w : ℂ} (hw : -1 < w.re) (hc : completed w ≠ 0) :
    logDeriv chi4.LFunction w = logDeriv completed w - (-Complex.log (Real.pi:ℂ) + digamma ((w+1)/2))/2 := by
  have hg := gamma_nonzero hw
  have hg' : Gammaℝ (w+1) ≠ 0 := by rwa [betaOdd.gammaFactor_def] at hg
  have hd := (differentiable_Gammaℝ_inv (w+1)).inv (inv_ne_zero hg')
  change DifferentiableAt ℂ (fun s : ℂ ↦ ((Gammaℝ s)⁻¹)⁻¹) (w+1) at hd
  have hd' : DifferentiableAt ℂ chi4.gammaFactor w := by
    rw [funext betaOdd.gammaFactor_def]
    exact (show DifferentiableAt ℂ Gammaℝ (w+1) by simpa only [inv_inv] using hd).comp w (differentiableAt_id.add_const 1)
  rw [beta_as_quotient, logDeriv_fun_div w hc hg (DirichletCharacter.differentiable_completedLFunction chi4_ne_one w) hd',
    GBLinnikWeilRightDecomp.logDeriv_gammaFactor_eq_digamma hg, ite_eq_right betaOdd.not_even]

private lemma completed_logDeriv_reflect (z : ℂ) (hc : completed z ≠ 0) :
    -logDeriv completed (1-z) = Complex.log 4 + logDeriv completed z := by
  let P (s : ℂ) := (4:ℂ)^(s-1/2)
  have h4 : (4:ℂ) ≠ 0 := by norm_num
  have hε := DirichletCharacter.rootNumber_ne_zero ExplicitFormulaBridge.chi4_isPrimitive
  have hp : P z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl h4)
  have hdP := ((hasDerivAt_id z).sub_const (1/2:ℂ)).const_cpow (.inl h4)
  have hdp : HasDerivAt P (Complex.log 4 * P z) z := by simpa [P, mul_comm] using hdP
  have hlP : logDeriv P z = Complex.log 4 := by rw [logDeriv_apply, hdp.deriv, mul_div_cancel_right₀ _ hp]
  have hd := DirichletCharacter.differentiable_completedLFunction chi4_ne_one
  have hEq : (fun s : ℂ ↦ completed (1-s)) = fun s ↦ (P s * chi4.rootNumber) * completed s := funext completed_reflect
  have hinner : HasDerivAt (fun s : ℂ ↦ 1-s) (-1) z := (hasDerivAt_id z).const_sub 1
  calc -logDeriv completed (1-z) = logDeriv completed (1-z) * (-1) := by ring
       _ = logDeriv (fun s : ℂ ↦ completed (1-s)) z := by
         rw [logDeriv_fun_comp (f := completed) (g := fun s : ℂ ↦ 1-s) (hd _) hinner.differentiableAt, hinner.deriv]
       _ = logDeriv (fun s ↦ (P s * chi4.rootNumber) * completed s) z := congrArg (fun f : ℂ → ℂ ↦ logDeriv f z) hEq
       _ = logDeriv (fun s ↦ P s * chi4.rootNumber) z + logDeriv completed z :=
           logDeriv_fun_mul (f := fun s ↦ P s * chi4.rootNumber) (g := completed) z (mul_ne_zero hp hε) hc
             (hdp.differentiableAt.mul_const _) (hd z)
       _ = _ := by rw [logDeriv_mul_const (f := P) z _ hε, hlP]

theorem beta_logDeriv_reflect_neg_half {z : ℂ} (hz : z.re = -1/2) :
    logDeriv chi4.LFunction z = -logDeriv chi4.LFunction (1-z) - (Real.log (4/Real.pi):ℂ) -
      (digamma ((z+1)/2) + digamma (((1-z)+1)/2))/2 := by
  obtain ⟨hc, hr⟩ := completed_nonzero_pair hz
  rw [logDeriv_beta_completed (by rw [hz]; norm_num) hc,
    logDeriv_beta_completed (by simp [hz]; norm_num) hr,
    Real.log_div (by norm_num) Real.pi_ne_zero, Complex.ofReal_sub,
    Complex.ofReal_log (show 0 ≤ (4:ℝ) by norm_num), Complex.ofReal_log Real.pi_nonneg, Complex.ofReal_ofNat]
  linear_combination -(completed_logDeriv_reflect z hc)

private lemma log_conductor_bound : ‖(Real.log (4/Real.pi):ℂ)‖ ≤ 1/3 := by
  have h1 : 1 ≤ 4/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have h2 : 4/Real.pi ≤ 4/3 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1)]
  linarith only [h2, Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1)]

theorem beta_logDeriv_neg_half_le {z : ℂ} (hz : z.re = -1/2) : ‖logDeriv chi4.LFunction z‖ ≤ 10 + |z.im| := by
  let w : ℂ := (z+1)/2
  let v : ℂ := (1-z+1)/2
  have hwr : w.re = 1/4 := by simp [w,hz]; norm_num
  have hvr : v.re = 5/4 := by simp [v,hz]; norm_num
  have hwi : w.im = z.im/2 := by simp [w]
  have hvi : v.im = -z.im/2 := by simp [v]
  have hw : ‖w‖ ≤ 1/4 + |z.im|/2 := by simpa [hwr,hwi,abs_div] using Complex.norm_le_abs_re_add_abs_im w
  have hv : ‖v-1‖ ≤ 1/4 + |z.im|/2 := by
    have := Complex.norm_le_abs_re_add_abs_im (v-1)
    norm_num [hvr,hvi,abs_div] at this ⊢; exact this
  have hwI : ‖w⁻¹‖ ≤ 4 := by
    have h := Complex.re_le_norm w
    rw [hwr] at h
    rw [norm_inv, inv_eq_one_div]
    exact (div_le_iff₀ (by linarith : 0 < ‖w‖)).mpr (by linarith only [h])
  have hrec := Complex.digamma_apply_add_one w (fun n e ↦ by
    have h := congrArg Complex.re e; simp [hwr] at h; linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hdw := norm_digamma_le_euler_add (z := w+1) (by simp [hwr])
  rw [add_sub_cancel_right] at hdw
  have hdv := norm_digamma_le_euler_add (z := v) (by rw [hvr]; norm_num)
  have hw' : ‖digamma w‖ ≤ ‖digamma (w+1)‖ + ‖w⁻¹‖ := by
    calc _ = ‖digamma (w+1) - w⁻¹‖ := by rw [hrec,add_sub_cancel_right]
         _ ≤ _ := norm_sub_le ..
  have hb := beta_logDeriv_three_halves_le (z := 1-z) (by simp [hz]; norm_num)
  rw [beta_logDeriv_reflect_neg_half hz]
  change ‖-logDeriv chi4.LFunction (1-z) - (Real.log (4/Real.pi):ℂ) - (digamma w + digamma v)/2‖ ≤ _
  calc _ ≤ (‖logDeriv chi4.LFunction (1-z)‖ + ‖(Real.log (4/Real.pi):ℂ)‖) + (‖digamma w‖ + ‖digamma v‖)/2 := by
          apply (norm_sub_le ..).trans
          rw [norm_div, Complex.norm_ofNat]
          gcongr
          · simpa only [norm_neg] using norm_sub_le (-logDeriv chi4.LFunction (1-z)) (Real.log (4/Real.pi):ℂ)
          · exact norm_add_le ..
       _ ≤ _ := by linarith only [hb, log_conductor_bound, hw', hwI, hdw, hdv, hw, hv, Real.eulerMascheroniConstant_lt_two_thirds]

end Fujii.EffectiveMangoldt

end
