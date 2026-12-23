import Conjectures.CenterManuscripts.FujiiCriticalExponent.Line
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Mass
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Assembly
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Displacement
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: EffectiveTranslatedZeros, EffectiveCriticalBound
-/

noncomputable section
open Complex Set
namespace Fujii.EffectiveMangoldt

theorem zero_ordinate_sq_gt (hRH : RH4) (ρ : StripZero) : 23/4 < ρ.val.im^2 := by
  have h := (betaZeroMass_hasSum_completed hRH).summable.le_tsum ρ (fun z _ ↦ by positivity)
  change (zeroMultiplicity ρ : ℝ) / (1/4 + ρ.val.im^2) ≤ betaZeroMass at h
  have hp : 0 < 1/4 + ρ.val.im^2 := by positivity
  have hm : (1 : ℝ) ≤ zeroMultiplicity ρ := by exact_mod_cast zeroMultiplicity_pos ρ
  linarith only [(div_lt_iff₀ hp).mp (h.trans_lt (betaZeroMass_lt_one_sixth hRH)),hm]

private lemma inv_sq_point (hRH : RH4) (ρ : StripZero) :
    (zeroMultiplicity ρ : ℝ)/ρ.val.im^2 ≤ (24/23) * ((zeroMultiplicity ρ : ℝ)/(1/4 + ρ.val.im^2)) := by
  have h := zero_ordinate_sq_gt hRH ρ
  have hp : 0 < ρ.val.im^2 := by linarith
  calc _ = (zeroMultiplicity ρ : ℝ) * (1 / ρ.val.im^2) := by ring
       _ ≤ (zeroMultiplicity ρ : ℝ) * ((24/23) / (1/4 + ρ.val.im^2)) := by
         apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
         exact (div_le_div_iff₀ hp (by positivity)).mpr (by linarith only [h])
       _ = _ := by ring

theorem zero_inverse_sq_mass (hRH : RH4) :
    Summable (fun ρ : StripZero ↦ (zeroMultiplicity ρ : ℝ)/ρ.val.im^2) ∧
    (∑' ρ : StripZero, (zeroMultiplicity ρ : ℝ)/ρ.val.im^2) ≤ (24/23) * betaZeroMass := by
  have hs := (betaZeroMass_hasSum_completed hRH).summable.mul_left (24/23 : ℝ)
  have ht := hs.of_nonneg_of_le (fun ρ ↦ by positivity) (inv_sq_point hRH)
  exact ⟨ht, (ht.tsum_le_tsum (inv_sq_point hRH) hs).trans_eq (tsum_mul_left ..)⟩

lemma translated_zero_ne (hRH : RH4) (ρ : StripZero) (u : ℝ) : ρ.val - (u:ℂ) ≠ 0 := by
  intro h
  have hi : ρ.val.im = 0 := by simpa using congrArg Complex.im h
  have hh := zero_ordinate_sq_gt hRH ρ
  norm_num [hi] at hh

private lemma slope_along_zero (hRH : RH4) {a v : ℝ} (ha : 10 ≤ a) (hv : v ∈ Icc (0:ℝ) 2)
    (ρ : StripZero) : DifferentiableAt ℂ (continuedSymbol a) (ρ.val-v) ∧
      ‖deriv (continuedSymbol a) (ρ.val-v)‖ ≤ (5/2) / ρ.val.im^2 := by
  let p : ℂ := ρ.val - v
  have hA : 0 < a := by linarith
  have hr : (p/(a:ℂ)).re = (1/2-v)/a := by simp [p,Complex.div_ofReal_re,re_stripZero hRH]
  have hl : -(3/20) ≤ (p/(a:ℂ)).re := by rw [hr]; exact (le_div_iff₀ hA).mpr (by linarith [hv.2])
  have hu : (p/(a:ℂ)).re ≤ 1/20 := by rw [hr]; exact (div_le_iff₀ hA).mpr (by linarith [hv.1])
  have hn := continuedSymbol_scaled_deriv_le (translated_zero_ne hRH ρ v) hl hu
  rw [norm_mul,norm_pow] at hn
  have hi : |ρ.val.im| ≤ ‖p‖ := by simpa [p] using Complex.abs_im_le_norm p
  have hi' := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hi'
  refine ⟨(continuedSymbol_deriv_recurrence (translated_zero_ne hRH ρ v) (by linarith only [hl])).1,?_⟩
  apply (le_div_iff₀ (lt_trans (by norm_num) (zero_ordinate_sq_gt hRH ρ))).mpr
  rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hi' (norm_nonneg _)).trans hn

theorem translated_symbol_sub_le (hRH : RH4) {a u : ℝ} (ha : 10 ≤ a) (hu : u ∈ Icc (0:ℝ) 2)
    (ρ : StripZero) : ‖continuedSymbol a (ρ.val-u) - continuedSymbol a ρ.val‖ ≤ (5/2)/ρ.val.im^2 * u := by
  let f (v : ℝ) := continuedSymbol a (ρ.val-v)
  let d (v : ℝ) := -deriv (continuedSymbol a) (ρ.val-v)
  have hd (v : ℝ) (hv : v ∈ Icc (0:ℝ) 2) : HasDerivAt f (d v) v := by
    have h := ((slope_along_zero hRH ha hv ρ).1.hasDerivAt.comp (v:ℂ) ((hasDerivAt_id (v:ℂ)).const_sub ρ.val)).comp_ofReal
    simpa [f,d,Function.comp_def] using h
  have h := (convex_Icc (0:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv ↦ (hd v hv).hasDerivWithinAt)
    (fun v hv ↦ (norm_neg _).trans_le (slope_along_zero hRH ha hv ρ).2)
    (show (0:ℝ) ∈ Icc 0 2 by constructor <;> norm_num) hu
  simpa only [f,ofReal_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hu.1] using h

theorem translated_symbol_mass_le (hRH : RH4) {a u : ℝ} (ha : 10 ≤ a) (hu : u ∈ Icc (0:ℝ) 2) :
    let e (ρ : StripZero) := (zeroMultiplicity ρ : ℝ) * ‖continuedSymbol a (ρ.val-u) - continuedSymbol a ρ.val‖
    Summable e ∧ ∑' ρ, e ρ ≤ (10/23)*u := by
  dsimp only
  let c := (5/2)*u
  have hc : 0 ≤ c := mul_nonneg (by norm_num) hu.1
  have hs := (zero_inverse_sq_mass hRH).1.mul_left c
  have he (ρ : StripZero) : (zeroMultiplicity ρ : ℝ) * ‖continuedSymbol a (ρ.val-u) - continuedSymbol a ρ.val‖ ≤
      c * ((zeroMultiplicity ρ : ℝ)/ρ.val.im^2) :=
    (mul_le_mul_of_nonneg_left (translated_symbol_sub_le hRH ha hu ρ) (Nat.cast_nonneg _)).trans_eq (by dsimp [c]; ring)
  have ht := hs.of_nonneg_of_le (fun _ ↦ by positivity) he
  refine ⟨ht,(ht.tsum_le_tsum he hs).trans ?_⟩
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left (zero_inverse_sq_mass hRH).2 hc).trans
  have h := mul_le_mul_of_nonneg_left (betaZeroMass_lt_one_sixth hRH).le (by dsimp [c]; positivity [hu.1] : 0 ≤ c*(24/23))
  dsimp only [c] at h ⊢; linarith only [h]

def translatedResidue (a u y : ℝ) (ρ : StripZero) : ℂ :=
  -(zeroMultiplicity ρ : ℂ) * continuedSymbol a (ρ.val-u) * Complex.exp ((ρ.val-u)*y)

private def phased (a u y : ℝ) (ρ : StripZero) : ℂ :=
  -(zeroMultiplicity ρ : ℂ) * continuedSymbol a (ρ.val-u) * Complex.exp (I*(ρ.val.im:ℂ)*y)

private lemma phased_zero_summable {a : ℝ} (ha : 0 < a) (hRH : RH4) (y : ℝ) : Summable (phased a 0 y) := by
  apply Summable.of_norm
  apply (betaZero_symbol_norm_summable hRH ha (r:=1) one_pos (σ:=1/2) (by norm_num)).congr
  intro ρ
  have he : vertical (1/2) ρ.val.im = ρ.val := Complex.ext (by simp [re_stripZero hRH]) (by simp)
  rw [he]
  simp [phased,continuedSymbol_eq_mellinSymbol ha ρ.property.1,norm_zeroPhase]

private lemma phased_sub_norm (a u y : ℝ) (ρ : StripZero) : ‖phased a u y ρ - phased a 0 y ρ‖ =
    (zeroMultiplicity ρ : ℝ) * ‖continuedSymbol a (ρ.val-u) - continuedSymbol a ρ.val‖ := by
  simp only [phased,ofReal_zero,sub_zero,← sub_mul,← mul_sub,norm_mul,norm_neg,norm_natCast,norm_zeroPhase,mul_one]

private lemma phased_sub_summable (hRH : RH4) {a u : ℝ} (ha : 10 ≤ a) (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) :
    Summable (fun ρ ↦ ‖phased a u y ρ - phased a 0 y ρ‖) :=
  (translated_symbol_mass_le hRH ha hu).1.congr fun ρ ↦ (phased_sub_norm a u y ρ).symm

private lemma residue_factor (hRH : RH4) (a u y : ℝ) (ρ : StripZero) :
    translatedResidue a u y ρ = (Real.exp ((1/2-u)*y) : ℂ) * phased a u y ρ := by
  have he : ρ.val-(u:ℂ) = ((1/2-u:ℝ):ℂ) + I*(ρ.val.im:ℂ) := Complex.ext (by simp [re_stripZero hRH]) (by simp)
  have hexp : (ρ.val-(u:ℂ))*(y:ℂ) = (((1/2-u)*y:ℝ):ℂ) + I*(ρ.val.im:ℂ)*y := by
    rw [he, Complex.ofReal_mul, add_mul]
  rw [translatedResidue, phased, hexp, Complex.exp_add, Complex.ofReal_exp]
  ring

theorem translatedResidue_absSummable (hRH : RH4) {a u : ℝ} (ha : 10 ≤ a) (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) :
    Summable fun ρ ↦ ‖translatedResidue a u y ρ‖ := by
  have hs := (phased_sub_summable hRH ha hu y).of_norm.add (phased_zero_summable (by linarith : 0 < a) hRH y)
  have ht : Summable (phased a u y) := hs.congr fun ρ ↦ sub_add_cancel ..
  simpa only [residue_factor hRH, norm_mul] using ht.norm.mul_left ‖(Real.exp ((1/2-u)*y):ℂ)‖

theorem translatedResidue_sum_re_le (hRH : RH4) {a u : ℝ} (ha : 10 ≤ a) (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) :
    (∑' ρ, translatedResidue a u y ρ).re ≤ Real.exp ((1/2-u)*y) * (max (EffectiveAssembly.oscillation a y) 0 + 0.44*u) := by
  have hA : 0 < a := by linarith
  let err (ρ : StripZero) := phased a u y ρ - phased a 0 y ρ
  have hE : Summable (fun ρ ↦ ‖err ρ‖) := phased_sub_summable hRH ha hu y
  have h0 : (∑' ρ, phased a 0 y ρ).re = EffectiveAssembly.oscillation a y := by
    have hc (ρ : StripZero) : continuedSymbol a ρ.val = Complex.Gamma (ρ.val / (a:ℂ)) / (a:ℂ) :=
      (continuedSymbol_eq_mellinSymbol hA ρ.property.1).trans (mellinSymbol_one hA ρ.property.1)
    simp only [phased, ofReal_zero, sub_zero, hc, neg_mul, tsum_neg, Complex.neg_re, EffectiveAssembly.oscillation]
  have hsum : (∑' ρ, phased a u y ρ) = (∑' ρ, err ρ) + ∑' ρ, phased a 0 y ρ := by
    rw [← hE.of_norm.tsum_add (phased_zero_summable hA hRH y)]; simp [err]
  simp_rw [residue_factor hRH,tsum_mul_left,Complex.re_ofReal_mul,hsum,Complex.add_re,h0]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have h := (Complex.re_le_norm (∑' ρ, err ρ)).trans (norm_tsum_le_tsum_norm hE)
  simp only [err,phased_sub_norm] at h
  linarith only [h.trans (translated_symbol_mass_le hRH ha hu).2,le_max_left (EffectiveAssembly.oscillation a y) 0,hu.1]

end Fujii.EffectiveMangoldt

end

noncomputable section
open MeasureTheory Set
namespace Fujii.EffectiveMangoldt

private lemma norm_translatedResidue (hRH : RH4) (a u y : ℝ) (ρ : StripZero) :
    ‖translatedResidue a u y ρ‖ = Real.exp ((1/2-u)*y) *
      ((zeroMultiplicity ρ : ℝ) * ‖continuedSymbol a (ρ.val-u)‖) := by
  simp only [translatedResidue, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_exp,
    Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    re_stripZero hRH]
  ring

theorem continuousOn_translatedResidue_sum (hRH : RH4) {a : ℝ} (ha : 10 ≤ a) (y : ℝ) :
    ContinuousOn (fun u : ℝ ↦ ∑' ρ, translatedResidue a u y ρ) (Icc (0:ℝ) 2) := by
  let mass (ρ : StripZero) := (zeroMultiplicity ρ : ℝ) / ρ.val.im^2
  let base (ρ : StripZero) := (zeroMultiplicity ρ : ℝ) * ‖continuedSymbol a ρ.val‖
  have hz : (0 : ℝ) ∈ Icc (0:ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have hb : Summable base := (translatedResidue_absSummable hRH ha hz 0).congr fun ρ ↦ by
    simp only [norm_translatedResidue hRH, Complex.ofReal_zero, sub_zero, mul_zero,
      Real.exp_zero, one_mul, base]
  have hm : Summable mass := (zero_inverse_sq_mass hRH).1
  have hs := (hb.add (hm.mul_left 5)).mul_left (Real.exp (2*|y|))
  refine continuousOn_tsum (f := fun ρ u ↦ translatedResidue a u y ρ) ?_ hs ?_
  · intro ρ u hu
    have ha₀ : 0 < a := by linarith
    have hr : -1 < ((ρ.val-(u:ℂ))/(a:ℂ)).re := by
      rw [Complex.div_ofReal_re, Complex.sub_re, re_stripZero hRH, Complex.ofReal_re]
      exact (lt_div_iff₀ ha₀).mpr (by linarith only [ha, hu.2])
    have harg : ContinuousAt (fun t : ℝ ↦ ρ.val - (t:ℂ)) u := by fun_prop
    have hsym := (continuedSymbol_deriv_recurrence (translated_zero_ne hRH ρ u) hr).1.continuousAt.comp
      (f := fun t : ℝ ↦ ρ.val - (t:ℂ)) harg
    exact ((continuousAt_const.mul hsym).mul ((harg.mul_const (y:ℂ)).cexp)).continuousWithinAt
  · intro ρ u hu
    have harg : |1/2-u| ≤ 2 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have he : Real.exp ((1/2-u)*y) ≤ Real.exp (2*|y|) := Real.exp_le_exp.mpr <| calc
      _ ≤ |(1/2-u)*y| := le_abs_self _
      _ ≤ _ := (abs_mul ..).trans_le (mul_le_mul_of_nonneg_right harg (abs_nonneg _))
    have hdiff := translated_symbol_sub_le hRH ha hu ρ
    have hcoeff : ‖continuedSymbol a (ρ.val-u)‖ ≤ ‖continuedSymbol a ρ.val‖ + 5 / ρ.val.im^2 := by
      have ht := (norm_sub_norm_le (continuedSymbol a (ρ.val-u)) (continuedSymbol a ρ.val)).trans hdiff
      have hmul := mul_le_mul_of_nonneg_left hu.2 (show (0:ℝ) ≤ (5/2)/ρ.val.im^2 by positivity)
      have h := ht.trans hmul
      rw [show (5/2)/ρ.val.im^2 * 2 = 5/ρ.val.im^2 by ring] at h
      linarith only [h]
    rw [norm_translatedResidue hRH]
    apply mul_le_mul he _ (by positivity) (Real.exp_pos _).le
    calc _ ≤ (zeroMultiplicity ρ : ℝ) * (‖continuedSymbol a ρ.val‖ + 5 / ρ.val.im^2) :=
            mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _)
         _ = _ := by change _ = base ρ + 5 * mass ρ; dsimp only [base, mass]; ring

private lemma damping_first_moment {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-y*u)) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), u * Real.exp (-y*u)) = 1/y^2 := by
  constructor
  · simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (by norm_num : (-1:ℝ) < 1) (p:=1) one_pos hy
  · have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (by norm_num) hy
    norm_num only [show (2:ℝ)-1=1 by norm_num, Real.rpow_one, Real.rpow_two, Real.Gamma_two,
      mul_one, neg_mul, div_pow, one_pow] at h
    simpa only [neg_mul] using h

private lemma affine_damping_integral_le {y b c : ℝ} (hy : 0 < y) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∫ u in (0:ℝ)..2, Real.exp (-y*u) * (b+c*u)) ≤ b/y + c/y^2 := by
  let w (u : ℝ) := b * Real.exp (-y*u) + c * (u * Real.exp (-y*u))
  have h₀ := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hy) 0
  obtain ⟨h₁, hm⟩ := damping_first_moment hy
  have hi : IntegrableOn w (Ioi 0) := (h₀.const_mul b).add (h₁.const_mul c)
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] w := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
    exact add_nonneg (mul_nonneg hb (Real.exp_pos _).le) (mul_nonneg hc (mul_nonneg hu.le (Real.exp_pos _).le))
  rw [show (fun u : ℝ ↦ Real.exp (-y*u) * (b+c*u)) = w from funext fun u ↦ by dsimp [w]; ring,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]
  have hsub : Ioc (0:ℝ) 2 ⊆ Ioi 0 := Ioc_subset_Ioi_self
  apply (setIntegral_mono_set hi hnon (.of_forall fun _ hx ↦ hsub hx)).trans_eq
  simp only [w, integral_add (h₀.const_mul b) (h₁.const_mul c), integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hy), mul_zero, Real.exp_zero, neg_div_neg_eq, hm]
  ring

theorem integrated_translatedResidue_sum_re_le (hRH : RH4) {a X : ℝ} (ha : 10 ≤ a) (hX : 1 < X) :
    (∫ u in (0:ℝ)..2, ∑' ρ, translatedResidue a u (Real.log X) ρ).re ≤
      Real.sqrt X / Real.log X * (max (EffectiveAssembly.oscillation a (Real.log X)) 0 +
        0.44 / Real.log X) := by
  let y := Real.log X
  let b := max (EffectiveAssembly.oscillation a y) 0
  have hy : 0 < y := Real.log_pos hX
  have hab : (0:ℝ) ≤ 2 := by norm_num
  have hsum := continuousOn_translatedResidue_sum hRH ha y
  have hi := hsum.intervalIntegrable_of_Icc (μ:=volume) hab
  have hre := (Complex.continuous_re.comp_continuousOn hsum).intervalIntegrable_of_Icc (μ:=volume) hab
  have hscale : Real.exp (y/2) = Real.sqrt X := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (zero_lt_one.trans hX)]
    dsimp only [y]; congr 1; ring
  let w (u : ℝ) := Real.sqrt X * (Real.exp (-y*u) * (b+0.44*u))
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hp (u : ℝ) (hu : u ∈ Icc 0 2) : (∑' ρ, translatedResidue a u y ρ).re ≤ w u := by
    apply (translatedResidue_sum_re_le hRH ha hu y).trans_eq
    dsimp only [w,b]; rw [← hscale, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have h := intervalIntegral.integral_mono_on hab hre (hw.intervalIntegrable ..) hp
  change (∫ u in (0:ℝ)..2, ∑' ρ, translatedResidue a u y ρ).re ≤ Real.sqrt X / y * (b + 0.44/y)
  have hre_int : (∫ u in (0:ℝ)..2, (∑' ρ, translatedResidue a u y ρ).re) =
      (∫ u in (0:ℝ)..2, ∑' ρ, translatedResidue a u y ρ).re := intervalIntegral.intervalIntegral_re hi
  rw [← hre_int]
  apply h.trans
  dsimp only [w]
  rw [intervalIntegral.integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (affine_damping_integral_le hy (le_max_right _ 0) (by norm_num : (0:ℝ) ≤ 0.44)) (Real.sqrt_nonneg X)).trans_eq
  dsimp only [b]; ring

private lemma integral_shift_re {f line pole zeros : ℝ → ℂ}
    (hl : IntervalIntegrable line volume 0 2) (hp : IntervalIntegrable pole volume 0 2)
    (hz : IntervalIntegrable zeros volume 0 2)
    (he : ∀ u ∈ Icc (0:ℝ) 2, f u = line u + pole u + zeros u) :
    (∫ u in (0:ℝ)..2, f u).re - (∫ u in (0:ℝ)..2, (pole u).re) =
      (∫ u in (0:ℝ)..2, line u).re + (∫ u in (0:ℝ)..2, zeros u).re := by
  have hp_re : (∫ u in (0:ℝ)..2, (pole u).re) = (∫ u in (0:ℝ)..2, pole u).re :=
    intervalIntegral.intervalIntegral_re hp
  have hfun : EqOn f (fun u ↦ line u + pole u + zeros u) (uIcc 0 2) := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]; exact he
  have htotal := intervalIntegral.integral_congr (μ:=volume) hfun
  rw [intervalIntegral.integral_add (hl.add hp) hz, intervalIntegral.integral_add hl hp] at htotal
  rw [htotal, hp_re, Complex.add_re, Complex.add_re]; ring

private lemma intervalIntegrable_pole :
    IntervalIntegrable (fun u : ℝ ↦ -logDeriv chi4.LFunction (u:ℂ)) volume 0 2 := by
  refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
  intro u hu
  have hn : chi4.LFunction (u:ℂ) ≠ 0 := by
    rcases hu.1.eq_or_lt with he | he
    · subst u; simp [beta_at_zero]
    · exact Complex.ne_zero_of_re_pos (beta_re_pos_of_real_pos he)
  have h := ((analyticAt_beta (u:ℂ)).deriv.div (analyticAt_beta (u:ℂ)) hn).continuousAt.neg
  exact (h.comp (f:=Complex.ofReal) Complex.continuous_ofReal.continuousAt).continuousWithinAt

theorem centralWithoutZero_eq_of_shift (hRH : RH4) {a y : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45)
    (hy : 0 ≤ y) (hshift : ∀ u ∈ Icc (0:ℝ) 2, startingLine a y u =
      VerticalIntegral' (continuedIntegrand a u y) (-u-1/2) - logDeriv chi4.LFunction (u:ℂ) +
        ∑' ρ, translatedResidue a u y ρ) :
    centralWithoutZero a y = (∫ u in (0:ℝ)..2, VerticalIntegral' (continuedIntegrand a u y) (-u-1/2)).re +
      (∫ u in (0:ℝ)..2, ∑' ρ, translatedResidue a u y ρ).re := by
  unfold centralWithoutZero
  refine integral_shift_re (f := startingLine a y)
    (line := fun u ↦ VerticalIntegral' (continuedIntegrand a u y) (-u-1/2))
    (pole := fun u ↦ -logDeriv chi4.LFunction (u:ℂ))
    (zeros := fun u ↦ ∑' ρ, translatedResidue a u y ρ)
    (displacedLine_intervalIntegrable ha ha' hy) intervalIntegrable_pole
    ((continuousOn_translatedResidue_sum hRH ha y).intervalIntegrable_of_Icc (by norm_num)) ?_
  intro u hu; simpa only [sub_eq_add_neg] using hshift u hu

theorem mangoldtUpperAt_of_shift (hRH : RH4) {a X : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45) (hX : 1 < X)
    (hshift : ∀ u ∈ Icc (0:ℝ) 2, startingLine a (Real.log X) u =
      VerticalIntegral' (continuedIntegrand a u (Real.log X)) (-u-1/2) - logDeriv chi4.LFunction (u:ℂ) +
        ∑' ρ, translatedResidue a u (Real.log X) ρ) : EffectiveAssembly.MangoldtUpperAt a X := by
  apply mangoldtUpperAt_of_centralWithoutZero (by linarith) (zero_lt_one.trans hX)
  rw [centralWithoutZero_eq_of_shift hRH ha ha' (Real.log_pos hX).le hshift]
  have hline := (Complex.re_le_norm _).trans (integrated_displacedLine_norm_le ha ha' hX)
  linarith only [hline, integrated_translatedResidue_sum_re_le hRH ha hX]

end Fujii.EffectiveMangoldt

end
