import Conjectures.Collatz.BasinUnitDensity.Density30

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCanonicalFirstPassageTails
section
namespace Erdos1135.ND.PositiveDensity

open Tao Tao.TaoSection7Lemma77

open scoped BigOperators

noncomputable section

theorem explicitRenewal_horizontalPMF_le
    (start : TaoSection7RenewalPoint) (s r : ℕ) :
    lemma77CanonicalFirstPassageHorizontalPMF start s r ≤
      ENNReal.ofReal (lemma77HorizontalPointwiseKernel
        ((1 / 128 : ℝ) ^ 2) (1 / 128) (300 * 2 ^ 21) s r) := by
  rw [lemma77CanonicalFirstPassageHorizontalPMF_apply_eq_tsum_overshoot]
  calc
    _ ≤ ∑' u : ℕ, ENNReal.ofReal (lemma77PointwiseEndpointKernel
        ((1 / 128 : ℝ) ^ 2) (1 / 128) (15 * 2 ^ 21) (Real.log (21 / 20 : ℝ))
        s r ((u + 1 : ℕ) : ℤ)) := by
      apply tsum_le_tsum
      intro u
      have hover : relativeVerticalOvershoot s ((s : ℤ) + 1 + (u : ℤ)) =
          ((u + 1 : ℕ) : ℤ) := by unfold relativeVerticalOvershoot; omega
      simpa only [hover] using explicitRenewal_endpointPMF_le start s r
        ((s : ℤ) + 1 + (u : ℤ)) (by omega)
    _ = ENNReal.ofReal (∑' u : ℕ, lemma77PointwiseEndpointKernel
        ((1 / 128 : ℝ) ^ 2) (1 / 128) (15 * 2 ^ 21) (Real.log (21 / 20 : ℝ))
        s r ((u + 1 : ℕ) : ℤ)) := by
      symm
      apply ENNReal.ofReal_tsum_of_nonneg
      · intro u
        unfold lemma77PointwiseEndpointKernel
        positivity
      · unfold lemma77PointwiseEndpointKernel
        simp only [Int.cast_natCast]
        exact lemma77_summable_exp_neg_log_21_div_20_positiveOvershoot.mul_left _
    _ = _ := by rw [lemma77_tsum_pointwiseEndpointKernel_positiveOvershoot]

theorem explicitRenewal_horizontalTail_envelope
    (start : TaoSection7RenewalPoint) (s : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (lemma77CanonicalFirstPassageHorizontalPMF start s).toOuterMeasure
      (lemma77CanonicalHorizontalDeviationEvent s t) ≤
        ENNReal.ofReal (lemma77HorizontalDeviationTailEnvelope
          ((1 / 128 : ℝ) ^ 2) (1 / 128) (300 * 2 ^ 21) s t) := by
  let f : ℕ → ℝ := lemma77HorizontalPointwiseKernel
    ((1 / 128 : ℝ) ^ 2) (1 / 128) (300 * 2 ^ 21) s
  have hf0 (r : ℕ) : 0 ≤ f r := by dsimp [f, lemma77HorizontalPointwiseKernel]; positivity
  have hf : Summable f := lemma77HorizontalPointwiseKernel_summable
    (by norm_num) (by norm_num) s
  apply le_trans (pmf_toOuterMeasure_le_of_apply_le_ofReal
    (lemma77CanonicalFirstPassageHorizontalPMF start s)
    (lemma77CanonicalHorizontalDeviationEvent s t) f hf0 (hf.indicator _)
    (fun r _ => explicitRenewal_horizontalPMF_le start s r))
  apply ENNReal.ofReal_le_ofReal
  exact lemma77HorizontalPointwiseKernel_deviation_tsum_le
    (by norm_num) (by norm_num) (by positivity) ht s

theorem explicitRenewal_verticalTail_envelope
    (start : TaoSection7RenewalPoint) (s T : ℕ) (hT : 1 ≤ T) :
    (lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
      (lemma77CanonicalVerticalOvershootTailEvent s T) ≤
        ENNReal.ofReal (lemma77VerticalOvershootTailEnvelope
          ((1 / 128 : ℝ) ^ 2) (1 / 128) (15 * 2 ^ 21) T) := by
  let f : ℕ × ℤ → ℝ := fun x => lemma77PointwiseEndpointKernel
    ((1 / 128 : ℝ) ^ 2) (1 / 128) (15 * 2 ^ 21) (Real.log (21 / 20 : ℝ))
    s x.1 (relativeVerticalOvershoot s x.2)
  have hf0 (x : ℕ × ℤ) : 0 ≤ f x := by dsimp [f, lemma77PointwiseEndpointKernel]; positivity
  have hf : Summable ((lemma77CanonicalVerticalOvershootTailEvent s T).indicator f) :=
    lemma77PointwiseEndpointKernel_verticalTail_summable
      (by norm_num) (by norm_num) (by positivity)
      (by linarith [explicitRenewal_log_bounds.1]) s T
  apply le_trans (pmf_toOuterMeasure_le_of_apply_le_ofReal
    (lemma77CanonicalFirstPassageEndpointPMF start s)
    (lemma77CanonicalVerticalOvershootTailEvent s T) f hf0 hf (fun x hx => ?_))
  · exact ENNReal.ofReal_le_ofReal (lemma77PointwiseEndpointKernel_verticalTail_tsum_le
      (by norm_num) (by norm_num) (by positivity) s T)
  · have hx' : (s : ℤ) + (T : ℤ) ≤ x.2 := hx
    exact explicitRenewal_endpointPMF_le start s x.1 x.2 (by omega)

theorem explicitRenewal_gaussianCount_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    lemma77HorizontalGaussianCountConstant a ≤ 64 / a := by
  have he : Real.exp (5 * a / 64) ≤ 2 := by
    apply le_trans (Real.exp_bound_div_one_sub_of_interval
      (by positivity : 0 ≤ 5 * a / 64) (by linarith : 5 * a / 64 < 1))
    apply (div_le_iff₀ (by linarith : 0 < 1 - 5 * a / 64)).mpr
    linarith
  unfold lemma77HorizontalGaussianCountConstant
  calc
    _ = 32 * (Real.exp ((a / 16) / 4) * Real.exp (a / 16)) / a := by ring
    _ = 32 * Real.exp (5 * a / 64) / a := by
      rw [← Real.exp_add]
      rw [show (a / 16) / 4 + a / 16 = 5 * a / 64 by ring]
    _ ≤ 64 / a := div_le_div_of_nonneg_right (by linarith) ha.le

theorem explicitRenewal_linearCount_le {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    lemma77HorizontalLinearCountConstant b ≤ 16 / b := by
  have he : Real.exp (-(b / 4)) ≤ 1 / (1 + b / 4) := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith [Real.add_one_le_exp (b / 4)]
  have he' : Real.exp (-(b / 4)) ≤ 1 - b / 8 := by
    apply he.trans
    apply (div_le_iff₀ (by positivity : 0 < 1 + b / 4)).mpr
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hb1)]
  have hgap : b / 8 ≤ 1 - Real.exp (-(b / 4)) := by linarith
  unfold lemma77HorizontalLinearCountConstant
  rw [← div_eq_mul_inv]
  calc
    _ ≤ 2 / (b / 8) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hgap
    _ = 16 / b := by ring

theorem explicitRenewal_horizontalTail
    (start : TaoSection7RenewalPoint) (s : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (lemma77CanonicalFirstPassageHorizontalPMF start s).toOuterMeasure
      (lemma77CanonicalHorizontalDeviationEvent s t) ≤
        ENNReal.ofReal ((2 : ℝ) ^ 54 *
          (Real.exp (-(1 / 32768 : ℝ) * (t ^ 2 / (1 + (s : ℝ)))) +
            Real.exp (-(1 / 256 : ℝ) * t))) := by
  have hG : lemma77HorizontalGaussianCountConstant (((1 / 128 : ℝ) ^ 2) / 2) ≤ 2 ^ 21 := by
    have h := explicitRenewal_gaussianCount_le
      (by norm_num : (0 : ℝ) < ((1 / 128 : ℝ) ^ 2) / 2) (by norm_num)
    norm_num at h ⊢
    exact h
  have hL : lemma77HorizontalLinearCountConstant ((1 / 128 : ℝ) / 2) ≤ 2 ^ 12 := by
    have h := explicitRenewal_linearCount_le
      (by norm_num : (0 : ℝ) < (1 / 128 : ℝ) / 2) (by norm_num)
    norm_num at h ⊢
    exact h
  have hCG : (300 * 2 ^ 21 : ℝ) *
      lemma77HorizontalGaussianCountConstant (((1 / 128 : ℝ) ^ 2) / 2) ≤ 2 ^ 54 := by
    norm_num at hG ⊢
    linarith
  have hCL : (300 * 2 ^ 21 : ℝ) *
      lemma77HorizontalLinearCountConstant ((1 / 128 : ℝ) / 2) ≤ 2 ^ 54 := by
    norm_num at hL ⊢
    linarith
  apply (explicitRenewal_horizontalTail_envelope start s ht).trans
  apply ENNReal.ofReal_le_ofReal
  unfold lemma77HorizontalDeviationTailEnvelope
  have h1 := mul_le_mul_of_nonneg_right hCG
    (Real.exp_pos (-(((1 / 128 : ℝ) ^ 2) / 2) * (t ^ 2 / (1 + (s : ℝ))))).le
  have h2 := mul_le_mul_of_nonneg_right hCL
    (Real.exp_pos (-((1 / 128 : ℝ) / 2) * t)).le
  norm_num at h1 h2 ⊢
  nlinarith

theorem explicitRenewal_verticalTail
    (start : TaoSection7RenewalPoint) (s T : ℕ) (hT : 1 ≤ T) :
    (lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
      (lemma77CanonicalVerticalOvershootTailEvent s T) ≤
        ENNReal.ofReal ((2 : ℝ) ^ 54 * Real.exp (-(1 / 32 : ℝ) * (T : ℝ))) := by
  have hG : lemma77HorizontalGaussianCountConstant ((1 / 128 : ℝ) ^ 2) ≤ 2 ^ 20 := by
    have h := explicitRenewal_gaussianCount_le
      (by norm_num : (0 : ℝ) < (1 / 128 : ℝ) ^ 2) (by norm_num)
    norm_num at h ⊢
    exact h
  have hL : lemma77HorizontalLinearCountConstant (1 / 128 : ℝ) ≤ 2 ^ 11 := by
    have h := explicitRenewal_linearCount_le (by norm_num : (0 : ℝ) < 1 / 128) (by norm_num)
    norm_num at h ⊢
    exact h
  have hcoeff : (21 * (15 * 2 ^ 21) : ℝ) *
      (lemma77HorizontalGaussianCountConstant ((1 / 128 : ℝ) ^ 2) +
        lemma77HorizontalLinearCountConstant (1 / 128 : ℝ)) ≤ 2 ^ 54 := by
    norm_num at hG hL ⊢
    linarith
  have hexp : Real.exp (-(Real.log (21 / 20 : ℝ) * (T : ℝ))) ≤
      Real.exp (-(1 / 32 : ℝ) * (T : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right explicitRenewal_log_bounds.1 (Nat.cast_nonneg T)
    nlinarith
  apply (explicitRenewal_verticalTail_envelope start s T hT).trans
  apply ENNReal.ofReal_le_ofReal
  unfold lemma77VerticalOvershootTailEnvelope
  exact mul_le_mul hcoeff hexp (Real.exp_pos _).le (by positivity)

theorem explicitRenewal_threeFifthsTail
    (start : TaoSection7RenewalPoint) (s : ℕ) (hs : 1 ≤ s) :
    (lemma77CanonicalFirstPassageHorizontalPMF start s).toOuterMeasure
      (lemma77CanonicalHorizontalDeviationEvent s ((s : ℝ) ^ (3 / 5 : ℝ))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ 55 *
          Real.exp (-(1 / 65536 : ℝ) * ((s : ℝ) ^ (1 / 5 : ℝ)))) := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hp := lemma77_threeFifths_sq_div_one_add_ge_half_oneFifth hs'
  have hl : (s : ℝ) ^ (1 / 5 : ℝ) ≤ (s : ℝ) ^ (3 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hs' (by norm_num)
  have hy : 0 ≤ (s : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg s) _
  have hEg : Real.exp (-(1 / 32768 : ℝ) *
      (((s : ℝ) ^ (3 / 5 : ℝ)) ^ 2 / (1 + (s : ℝ)))) ≤
      Real.exp (-(1 / 65536 : ℝ) * ((s : ℝ) ^ (1 / 5 : ℝ))) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hEl : Real.exp (-(1 / 256 : ℝ) * ((s : ℝ) ^ (3 / 5 : ℝ))) ≤
      Real.exp (-(1 / 65536 : ℝ) * ((s : ℝ) ^ (1 / 5 : ℝ))) := by
    apply Real.exp_le_exp.mpr
    linarith
  apply (explicitRenewal_horizontalTail start s (Real.rpow_nonneg (Nat.cast_nonneg s) _)).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2 : ℝ) ^ 54 *
        (Real.exp (-(1 / 65536 : ℝ) * ((s : ℝ) ^ (1 / 5 : ℝ))) +
          Real.exp (-(1 / 65536 : ℝ) * ((s : ℝ) ^ (1 / 5 : ℝ)))) :=
      mul_le_mul_of_nonneg_left (add_le_add hEg hEl) (by positivity)
    _ = _ := by ring

private theorem exp_quarter_budget (K x : ℝ) (hbudget : 4 * K ≤ 1 + x) :
    K * Real.exp (-x) ≤ 1 / 4 := by
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos x)).mpr
  linarith [Real.add_one_le_exp x]

set_option maxRecDepth 4096 in
theorem explicitRenewal_quarterTailRadius {B : ℕ} (hB : 2 ^ 80 ≤ B)
    (start : TaoSection7RenewalPoint) (s : ℕ) :
    (lemma77CanonicalFirstPassageHorizontalPMF start s).toOuterMeasure
      (lemma77CanonicalHorizontalDeviationEvent s
        ((B : ℝ) * Real.sqrt (1 + (s : ℝ)))) ≤ ENNReal.ofReal (1 / 4 : ℝ) ∧
    (lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
      (lemma77CanonicalVerticalOvershootTailEvent s B) ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
  have hB' : (2 : ℝ) ^ 80 ≤ B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by norm_num only at hB'; linarith
  have hBN : 1 ≤ B := by exact_mod_cast hB1
  let S : ℝ := 1 + (s : ℝ)
  let t : ℝ := (B : ℝ) * Real.sqrt S
  have hS : 0 < S := by dsimp [S]; positivity
  have hroot : 1 ≤ Real.sqrt S := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Nat.cast_nonneg s))
  have ht : (B : ℝ) ≤ t := le_mul_of_one_le_right (Nat.cast_nonneg B) hroot
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have hquad : t ^ 2 / S = (B : ℝ) ^ 2 := by
    dsimp [t]
    rw [mul_pow, Real.sq_sqrt hS.le]
    field_simp
  have hEg : Real.exp (-(1 / 32768 : ℝ) * (t ^ 2 / S)) ≤
      Real.exp (-(1 / 32768 : ℝ) * (B : ℝ)) := by
    apply Real.exp_le_exp.mpr
    rw [hquad]
    nlinarith only [hB1]
  have hEl : Real.exp (-(1 / 256 : ℝ) * t) ≤
      Real.exp (-(1 / 32768 : ℝ) * (B : ℝ)) := by
    apply Real.exp_le_exp.mpr
    linarith only [hB1,ht]
  have hHB : (2 : ℝ) ^ 55 * Real.exp (-((B : ℝ) / 32768)) ≤ 1 / 4 := by
    apply exp_quarter_budget
    norm_num only at hB' ⊢
    linarith
  have hVB : (2 : ℝ) ^ 54 * Real.exp (-((B : ℝ) / 32)) ≤ 1 / 4 := by
    apply exp_quarter_budget
    norm_num only at hB' ⊢
    linarith
  constructor
  · apply (explicitRenewal_horizontalTail start s ht0).trans
    apply ENNReal.ofReal_le_ofReal
    change (2 : ℝ) ^ 54 * (Real.exp (-(1 / 32768 : ℝ) * (t ^ 2 / S)) +
      Real.exp (-(1 / 256 : ℝ) * t)) ≤ 1 / 4
    have hEq : -((B : ℝ) / 32768) = -(1 / 32768 : ℝ) * (B : ℝ) := by ring
    rw [hEq] at hHB
    calc
      _ ≤ (2 : ℝ) ^ 54 * (Real.exp (-(1 / 32768 : ℝ) * (B : ℝ)) +
          Real.exp (-(1 / 32768 : ℝ) * (B : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hEg hEl) (by positivity)
      _ = (2 : ℝ) ^ 55 * Real.exp (-(1 / 32768 : ℝ) * (B : ℝ)) := by ring
      _ ≤ 1 / 4 := hHB
  · apply (explicitRenewal_verticalTail start s B hBN).trans
    apply ENNReal.ofReal_le_ofReal
    have hEq : -((B : ℝ) / 32) = -(1 / 32 : ℝ) * (B : ℝ) := by ring
    rw [hEq] at hVB
    exact hVB

theorem explicitRenewal_localized_mass {B : ℕ} (hB : 2 ^ 80 ≤ B)
    (start : TaoSection7RenewalPoint) (s : ℕ) :
    (1 / 2 : ℝ) ≤ ((lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
      (lemma77CanonicalLocalizedEndpointEvent s B)).toReal := by
  let p := lemma77CanonicalFirstPassageEndpointPMF start s
  let H : Set (ℕ × ℤ) := Prod.fst ⁻¹' lemma77CanonicalHorizontalDeviationEvent s
    ((B : ℝ) * Real.sqrt (1 + (s : ℝ)))
  let V : Set (ℕ × ℤ) := lemma77CanonicalVerticalOvershootTailEvent s B
  have htail := explicitRenewal_quarterTailRadius hB start s
  have hHlift : p.toOuterMeasure H =
      (lemma77CanonicalFirstPassageHorizontalPMF start s).toOuterMeasure
        (lemma77CanonicalHorizontalDeviationEvent s ((B : ℝ) * Real.sqrt (1 + (s : ℝ)))) := by
    exact (PMF.toOuterMeasure_map_apply Prod.fst p
        (lemma77CanonicalHorizontalDeviationEvent s
          ((B : ℝ) * Real.sqrt (1 + (s : ℝ))))).symm
  have hH : (p.toOuterMeasure H).toReal ≤ 1 / 4 := by
    rw [hHlift]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htail.1).trans_eq
      (ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have hV : (p.toOuterMeasure V).toReal ≤ 1 / 4 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top htail.2).trans_eq
      (ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have hgood := pmf_compl_union_toReal_ge_half p H V hH hV
  have hevent : lemma77CanonicalLocalizedEndpointEvent s B = (H ∪ V)ᶜ := by
    ext x
    simp [lemma77CanonicalLocalizedEndpointEvent, H, V,
      lemma77CanonicalHorizontalDeviationEvent, lemma77CanonicalVerticalOvershootTailEvent]
  rw [hevent]
  exact hgood

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCanonicalFreshEprime
section
namespace Erdos1135.ND.PositiveDensity

open Tao Tao.TaoSection7Lemma77

open Tao.TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

noncomputable section

theorem explicitRenewal_freshEprime_largeBranch
    {J p Aweight fpGap : ℕ} {entry : TaoSection7RenewalPoint}
    {old : TaoSection7Triangle} {horizontalCenter sMin : ℝ}
    (hA : 8 ≤ Aweight) (hpJ : p ≤ J)
    (hgap : old.cornerL - entry.l = (fpGap : ℤ))
    (hcenter : horizontalCenter = entry.toPoint.jReal + (fpGap : ℝ) / 4)
    (hmaster : sMin ^ 2 ≤ 100 * (fpGap : ℝ))
    (hlarge : 30 * ((Aweight : ℝ) ^ 2 * ((p : ℝ) + 1)) ≤ sMin) :
    (lemma79CanonicalEndpointFreshPMF J entry fpGap).toOuterMeasure
      (lemma79CanonicalEndpointFreshEprimeAt entry old horizontalCenter
        (2 * ((Aweight : ℝ) ^ 2 * ((p : ℝ) + 1)))
        (2 * (fpGap : ℝ) ^ (3 / 5 : ℝ)) p) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 112 * ((Aweight : ℝ) ^ 2 * ((p : ℝ) + 1)) / sMin +
        (2 : ℝ) ^ 112 * Real.exp (-(1 / 256 : ℝ) *
          ((Aweight : ℝ) ^ 2 * ((p : ℝ) + 1)))) := by
  let Xn : ℕ := Aweight ^ 2 * (p + 1)
  let X : ℝ := (Aweight : ℝ) ^ 2 * ((p : ℝ) + 1)
  let E : ℝ := Real.exp (-(1 / 256 : ℝ) * X)
  let Cpoly : ℝ := 270 * (2 : ℝ) ^ 55 / (1 / 65536 : ℝ) ^ 3
  have hXcast : (Xn : ℝ) = X := by dsimp [Xn, X]; push_cast; ring
  have hX : 1 ≤ X := by
    have hA' : (8 : ℝ) ≤ Aweight := by exact_mod_cast hA
    dsimp [X]
    nlinarith [show (0 : ℝ) ≤ p from Nat.cast_nonneg p, sq_nonneg ((Aweight : ℝ) - 8)]
  have hXN : 1 ≤ Xn := by exact_mod_cast (show (1 : ℝ) ≤ Xn by rwa [hXcast])
  have hsMin : 1 ≤ sMin := by nlinarith [hX, hlarge]
  have hgapNat : 1 ≤ fpGap := by
    by_contra hn
    have hz : fpGap = 0 := by omega
    rw [hz] at hmaster
    norm_num at hmaster
    nlinarith
  have hthreeFifths : sMin / 16 ≤ (fpGap : ℝ) ^ (3 / 5 : ℝ) :=
    lemma79_sMin_div_sixteen_le_gap_threeFifths (Nat.cast_nonneg fpGap) hsMin hmaster
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hVexp : Real.exp (-(1 / 32 : ℝ) * X) ≤ E := by
    apply Real.exp_le_exp.mpr
    linarith
  have hAexp : Real.exp (-(Real.log (21 / 20 : ℝ) / 8) * X) ≤ E := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right explicitRenewal_log_bounds.1 (by linarith : 0 ≤ X)
    nlinarith
  have hBexp : Real.exp (-(7 / 64 : ℝ) * X) ≤ E := by
    apply Real.exp_le_exp.mpr
    linarith
  have hVpre : (lemma77CanonicalFirstPassageEndpointPMF entry fpGap).toOuterMeasure
      (lemma77CanonicalVerticalOvershootTailEvent fpGap Xn) ≤
        ENNReal.ofReal ((2 : ℝ) ^ 54 * E) := by
    apply (explicitRenewal_verticalTail entry fpGap Xn hXN).trans
    apply ENNReal.ofReal_le_ofReal
    rw [hXcast]
    exact mul_le_mul_of_nonneg_left hVexp (by positivity)
  have hVfresh : (taoSection7HoldListPMF p).toOuterMeasure
      (lemma79CanonicalFreshVerticalTailEvent entry p Xn) ≤ ENNReal.ofReal E := by
    have h := lemma79CanonicalFreshVerticalTailEvent_outerMeasure_le_alphaEighth p Aweight entry hA
    apply (show _ ≤ ENNReal.ofReal (Real.exp (-(Real.log (21 / 20 : ℝ) / 8) * X)) by
      simpa [Xn, X] using h).trans
    exact ENNReal.ofReal_le_ofReal hAexp
  have hHpre : (lemma77CanonicalFirstPassageHorizontalPMF entry fpGap).toOuterMeasure
      (lemma77CanonicalHorizontalDeviationEvent fpGap ((fpGap : ℝ) ^ (3 / 5 : ℝ))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ 112 * X / sMin) := by
    apply (explicitRenewal_threeFifthsTail entry fpGap hgapNat).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Cpoly * X / sMin := lemma79_threeFifthsTail_le_scale
        (by positivity : (0 : ℝ) < 2 ^ 55) (by norm_num : (0 : ℝ) < 1 / 65536)
        hsMin hX hmaster
      _ ≤ (2 : ℝ) ^ 112 * X / sMin := by
        have hc : Cpoly ≤ (2 : ℝ) ^ 112 := by norm_num [Cpoly]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by linarith))
          (by linarith)
  have hHfresh : (taoSection7HoldListPMF p).toOuterMeasure
      (lemma79CanonicalFreshHorizontalTailEvent p ((fpGap : ℝ) ^ (3 / 5 : ℝ))) ≤
        ENNReal.ofReal E := by
    have h := lemma79CanonicalFreshHorizontalTailEvent_outerMeasure_le_sevenSixtyFour
      p Aweight fpGap sMin hA hlarge hthreeFifths
    apply (show _ ≤ ENNReal.ofReal (Real.exp (-(7 / 64 : ℝ) * X)) by
      simpa [X] using h).trans
    exact ENNReal.ofReal_le_ofReal hBexp
  have hfour := lemma79CanonicalEndpointFreshEprimeAt_outerMeasure_le_fourMarginals
    (J := J) (p := p) (fpGap := fpGap) (X := Xn) (entry := entry) (old := old)
    (horizontalCenter := horizontalCenter) (t := (fpGap : ℝ) ^ (3 / 5 : ℝ))
    hpJ hgap hcenter
  have hpoly0 : 0 ≤ (2 : ℝ) ^ 112 * X / sMin := by positivity
  have hV0 : 0 ≤ (2 : ℝ) ^ 54 * E := by positivity
  calc
    _ ≤ (lemma77CanonicalFirstPassageEndpointPMF entry fpGap).toOuterMeasure
        (lemma77CanonicalVerticalOvershootTailEvent fpGap Xn) +
      ((taoSection7HoldListPMF p).toOuterMeasure
        (lemma79CanonicalFreshVerticalTailEvent entry p Xn) +
        ((lemma77CanonicalFirstPassageHorizontalPMF entry fpGap).toOuterMeasure
          (lemma77CanonicalHorizontalDeviationEvent fpGap ((fpGap : ℝ) ^ (3 / 5 : ℝ))) +
          (taoSection7HoldListPMF p).toOuterMeasure
            (lemma79CanonicalFreshHorizontalTailEvent p ((fpGap : ℝ) ^ (3 / 5 : ℝ))))) := by
      simpa [hXcast] using hfour
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ 54 * E) +
        (ENNReal.ofReal E + (ENNReal.ofReal ((2 : ℝ) ^ 112 * X / sMin) + ENNReal.ofReal E)) := add_le_add hVpre (add_le_add hVfresh (add_le_add hHpre hHfresh))
    _ = ENNReal.ofReal ((2 : ℝ) ^ 112 * X / sMin + ((2 : ℝ) ^ 54 + 2) * E) := by
      rw [← ENNReal.ofReal_add hpoly0 hE0,
        ← ENNReal.ofReal_add hE0 (add_nonneg hpoly0 hE0),
        ← ENNReal.ofReal_add hV0 (add_nonneg hE0 (add_nonneg hpoly0 hE0))]
      apply congrArg ENNReal.ofReal
      ring
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ 112 * X / sMin + (2 : ℝ) ^ 112 * E) := by
      apply ENNReal.ofReal_le_ofReal
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ^ 54 + 2 ≤ 2 ^ 112) hE0

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCanonicalSourceMargin
section
namespace Erdos1135.ND.PositiveDensity

open Tao

open Tao.TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

noncomputable section

theorem explicitRenewal_log_margin_bounds :
    (5 / 16 : ℝ) ≤ Real.log 2 / Real.log 9 ∧
      Real.log 2 / Real.log 9 ≤ (2 / 5 : ℝ) := by
  refine ⟨?_, taoSection7_log2_div_log9_lt_two_fifths.le⟩
  have hlog9 : 0 < Real.log (9 : ℝ) := Real.log_pos (by norm_num)
  have hpow : (9 : ℝ) ^ 5 < (2 : ℝ) ^ 16 := by norm_num
  have h := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at h
  apply (le_div_iff₀ hlog9).mpr
  norm_num at h
  linarith

theorem explicitRenewal_threeFifths_le_linear {S : ℝ} (hS : (2 : ℝ) ^ 20 ≤ S) :
    S ^ (3 / 5 : ℝ) ≤ S / 256 := by
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 2 ^ 20) hS
    (by norm_num : (0 : ℝ) ≤ 2 / 5)
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at hp
  norm_num at hp
  have hprod : S ^ (3 / 5 : ℝ) * S ^ (2 / 5 : ℝ) = S := by
    rw [← Real.rpow_add hS0]
    norm_num
  have h := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hS0.le (3 / 5 : ℝ))
  rw [hprod] at h
  linarith

theorem explicitRenewal_sourceMargin {Pmax fpGap p : ℕ}
    (hgap : 2 ^ 34 * (Pmax + 1) ≤ fpGap) (hp : p ≤ Pmax) :
    2 * (fpGap : ℝ) ^ (3 / 5 : ℝ) +
      ((Real.log 2 / Real.log 9) * (2 * lemma79OutsideEprimeScale 8192 p) + 1) ≤
        (fpGap : ℝ) * (Real.log 2 / Real.log 9 - (1 / 4 : ℝ)) := by
  have hbig : (2 : ℝ) ^ 34 * ((Pmax : ℝ) + 1) ≤ fpGap := by exact_mod_cast hgap
  have hP : (0 : ℝ) ≤ Pmax := Nat.cast_nonneg Pmax
  have hsmall : (2 : ℝ) ^ 20 ≤ fpGap := by norm_num only at hbig ⊢; nlinarith
  have hJ := explicitRenewal_threeFifths_le_linear hsmall
  have hscale : lemma79OutsideEprimeScale 8192 p ≤
      (2 : ℝ) ^ 26 * ((Pmax : ℝ) + 1) := by
    have hp' : (p : ℝ) ≤ Pmax := by exact_mod_cast hp
    unfold lemma79OutsideEprimeScale lemma79OutsideEprimeScaleNat
    push_cast
    norm_num
    linarith
  have hscale0 : 0 ≤ lemma79OutsideEprimeScale 8192 p := by
    unfold lemma79OutsideEprimeScale lemma79OutsideEprimeScaleNat
    positivity
  have hLmul := mul_le_mul_of_nonneg_right explicitRenewal_log_margin_bounds.2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hscale0)
  have hL : (Real.log 2 / Real.log 9) * (2 * lemma79OutsideEprimeScale 8192 p) + 1 ≤
      (fpGap : ℝ) / 32 := by
    norm_num only at hbig hscale
    nlinarith
  have hmargin := mul_le_mul_of_nonneg_left explicitRenewal_log_margin_bounds.1
    (Nat.cast_nonneg fpGap)
  apply lemma79OutsideEprimeErrorMargin_of_split_absorption
  · nlinarith [show (0 : ℝ) ≤ fpGap from Nat.cast_nonneg fpGap]
  · nlinarith

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCanonicalOutsideEprime
section
namespace Erdos1135.ND.PositiveDensity

open Tao Tao.TaoSection7Lemma77 Tao.TaoSection7Lemma710

open Tao.TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

open scoped BigOperators

noncomputable section

theorem
    explicitRenewal_nearSigma_bound :
      ∀ (entry : TaoSection7RenewalPoint) (fpGap p R : ℕ)
        (family : Set TaoSection7Triangle) (old : TaoSection7Triangle)
        (sMin K B : ℝ) (fresh : List TaoSection7RenewalPoint),
        TaoSection7TriangleFamilyPairwiseDisjoint family →
        TaoSection7Triangle.lemma710GapAbsorbs K B sMin →
        (R : ℝ) ^ 2 ≤ 1 + (fpGap : ℝ) →
        1 ≤ sigmaSeparationScale sMin →
        (sigmaSeparationScale sMin) ^ 2 ≤ 1 + (fpGap : ℝ) →
        (lemma77CanonicalFirstPassageHorizontalPMF entry fpGap).toOuterMeasure
            (lemma79EndpointFreshNearSigmaHorizontalEvent
              entry family old sMin K B p R fresh) ≤
          ((2 * R + 1 : ℕ) : ENNReal) *
            ENNReal.ofReal
              (lemma79NearSigmaHorizontalCenterMassBound (2 ^ 21) (1 / 128) sMin) := by
  let C32 : ℝ := 2 ^ 21
  let c32 : ℝ := 1 / 128
  have hC32 : 0 ≤ C32 := by positivity
  have hc32 : 0 < c32 := by norm_num [c32]
  have hcanonical := explicitRenewal_horizontalPMF_le
  intro entry fpGap p R family old sMin K B fresh
    hpair habsorb hRwidth hscale hsepwidth
  let shift := lemma79EndpointFreshHorizontalShift entry p fresh
  let amplitude : ℝ := 2 * Real.exp (c32 ^ 2)
  let kernel : ℤ → ℝ := fun z =>
    lemma77SignedTranslatedHorizontalKernel
      (300 * C32) (c32 / 2) shift fpGap z
  let centerBound : ℤ → ENNReal := fun z =>
    ENNReal.ofReal (amplitude * kernel z)
  let sparseBound : ℝ :=
    (2 * Real.exp ((c32 / 2) ^ 2) /
        (Nat.floor (sigmaSeparationScale sMin) : ℝ)) *
      ((300 * C32) *
        (lemma77HorizontalGaussianCountConstant ((c32 / 4) ^ 2) +
          lemma77HorizontalLinearCountConstant (c32 / 4)))
  have hC300 : 0 ≤ 300 * C32 :=
    mul_nonneg (by norm_num) hC32
  have hAmplitude : 0 ≤ amplitude := by
    dsimp [amplitude]
    positivity
  have hkernel0 (z : ℤ) : 0 ≤ kernel z := by
    exact lemma77SignedTranslatedHorizontalKernel_nonneg
      hC300 shift fpGap z
  have hkernelSummable :
      Summable fun c : sigmaHorizontalCenters family old sMin K B =>
        kernel c.1 := by
    simpa only [kernel, Function.comp_apply] using!
      (lemma77SignedTranslatedHorizontalKernel_summable
        (C := 300 * C32) (r := c32 / 2)
        (half_pos hc32) shift fpGap).comp_injective
          Subtype.val_injective
  have hcenterSummable :
      Summable fun c : sigmaHorizontalCenters family old sMin K B =>
        amplitude * kernel c.1 :=
    hkernelSummable.mul_left amplitude
  have hcenter0 :
      ∀ c : sigmaHorizontalCenters family old sMin K B,
        0 ≤ amplitude * kernel c.1 :=
    fun c => mul_nonneg hAmplitude (hkernel0 c.1)
  have hcenterReal :
      (∑' c : sigmaHorizontalCenters family old sMin K B,
        kernel c.1) ≤ sparseBound := by
    have hsparse :=
      lemma77SignedTranslatedHorizontalKernel_tsum_sigma_le
        (old := old) hpair habsorb hC300 hc32 shift fpGap hscale hsepwidth
    rw [tsum_sigma_eq_tsum_horizontalCenters] at hsparse
    simpa only [kernel, sparseBound] using hsparse
  have hcenterENNReal :
      (∑' c : sigmaHorizontalCenters family old sMin K B,
        centerBound c.1) ≤
          ENNReal.ofReal (amplitude * sparseBound) := by
    change
      (∑' c : sigmaHorizontalCenters family old sMin K B,
        ENNReal.ofReal (amplitude * kernel c.1)) ≤
          ENNReal.ofReal (amplitude * sparseBound)
    rw [← ENNReal.ofReal_tsum_of_nonneg hcenter0 hcenterSummable]
    apply ENNReal.ofReal_le_ofReal
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hcenterReal hAmplitude
  have hwindow :=
    lemma79CanonicalFirstPassageHorizontalPMF_nearSigmaEvent_outerMeasure_le_windowBounds
      entry fpGap p R family old sMin K B fresh centerBound
      (by
        intro center r hr
        exact
          lemma79CanonicalFirstPassageHorizontalPMF_windowAtom_le_signedCenter
            hC32 hc32 hcanonical entry fpGap R shift center.1 r
              hRwidth (by simpa [shift] using hr))
  calc
    (lemma77CanonicalFirstPassageHorizontalPMF entry fpGap).toOuterMeasure
        (lemma79EndpointFreshNearSigmaHorizontalEvent
          entry family old sMin K B p R fresh) ≤
      ((2 * R + 1 : ℕ) : ENNReal) *
        ∑' c : sigmaHorizontalCenters family old sMin K B,
          centerBound c.1 := hwindow
    _ ≤ ((2 * R + 1 : ℕ) : ENNReal) *
        ENNReal.ofReal (amplitude * sparseBound) :=
      by gcongr
    _ = ((2 * R + 1 : ℕ) : ENNReal) *
        ENNReal.ofReal
          (lemma79NearSigmaHorizontalCenterMassBound C32 c32 sMin) := by
      simp only [lemma79NearSigmaHorizontalCenterMassBound,
        amplitude, sparseBound]

theorem
    explicitRenewal_outsideEprime_raw :
      ∀ (J fpGap base Kcut p R : ℕ)
        (entry : TaoSection7RenewalPoint)
        (family : Set TaoSection7Triangle) (old : TaoSection7Triangle)
        (horizontalCenter verticalSourceThreshold horizontalSourceThreshold
          sMin S Lerr Jerr gap geomK geomB Jgeo : ℝ),
        p ≤ J →
        old.cornerL - entry.l = (fpGap : ℤ) →
        old.Mem entry.toPoint →
        S = ((old.cornerL - entry.toPoint.l : ℤ) : ℝ) →
        horizontalCenter = entry.toPoint.jReal + S / 4 →
        verticalSourceThreshold ≤ Lerr →
        horizontalSourceThreshold ≤ Jerr →
        0 ≤ gap →
        0 ≤ Lerr →
        0 ≤ Jerr →
        Jerr + ((Real.log 2 / Real.log 9) * Lerr + 1) ≤
          S * (Real.log 2 / Real.log 9 - (1 / 4 : ℝ)) →
        TaoSection7TriangleFamilyPairwiseDisjoint family →
        old ∈ family →
        sMin ≤ taoSection7Case3LargeTriangleBoundWithBase
          (base : ℝ) Kcut p →
        (Real.log 2 / Real.log 9) *
            (geomK * geomB + geomK * geomB) ≤ Jgeo →
        Jgeo ^ 2 + (geomK * geomB) ^ 2 ≤ (R : ℝ) ^ 2 →
        gap ≤ geomK * geomB →
        Lerr ≤ geomK * geomB →
        TaoSection7Triangle.lemma710GapAbsorbs geomK geomB sMin →
        (R : ℝ) ^ 2 ≤ 1 + (fpGap : ℝ) →
        1 ≤ sigmaSeparationScale sMin →
        (sigmaSeparationScale sMin) ^ 2 ≤ 1 + (fpGap : ℝ) →
        (lemma79CanonicalEndpointFreshPMF J entry fpGap).toOuterMeasure
            (lemma79CanonicalEndpointFreshEStarOutsideEprimeAt
              entry family old base Kcut p horizontalCenter
                verticalSourceThreshold horizontalSourceThreshold) ≤
          ((2 * R + 1 : ℕ) : ENNReal) *
            ENNReal.ofReal
              (lemma79NearSigmaHorizontalCenterMassBound (2 ^ 21) (1 / 128) sMin) := by
  let C32 : ℝ := 2 ^ 21
  let c32 : ℝ := 1 / 128
  have hhorizontal := explicitRenewal_nearSigma_bound
  intro J fpGap base Kcut p R entry family old horizontalCenter
    verticalSourceThreshold horizontalSourceThreshold sMin S Lerr Jerr gap
    geomK geomB Jgeo hpJ hgapAlign hbase hS hcenter hV hJerr hgap0 hL0
    hJ0 hmargin hpair hold hsize hJgeo hradius hgapKB hLerrKB habsorb
    hRwidth hscale hsepwidth
  exact
    lemma79CanonicalEndpointFreshEStarOutsideEprimeAt_outerMeasure_le_of_horizontalEvents
      (J := J) (fpGap := fpGap) (base := base) (Kcut := Kcut)
      (p := p) (R := R) (entry := entry) (family := family) (old := old)
      (horizontalCenter := horizontalCenter)
      (verticalSourceThreshold := verticalSourceThreshold)
      (horizontalSourceThreshold := horizontalSourceThreshold)
      (sMin := sMin) (S := S) (Lerr := Lerr) (Jerr := Jerr)
      (gap := gap) (K := geomK) (B := geomB) (Jgeo := Jgeo)
      (Bbound := ((2 * R + 1 : ℕ) : ENNReal) *
        ENNReal.ofReal
          (lemma79NearSigmaHorizontalCenterMassBound C32 c32 sMin))
      hpJ hgapAlign hbase hS hcenter hV hJerr hgap0 hL0 hJ0 hmargin
      hpair hold hsize hJgeo hradius hgapKB hLerrKB
      (fun fresh _ =>
        hhorizontal entry fpGap p R family old sMin geomK geomB fresh
          hpair habsorb hRwidth hscale hsepwidth)

theorem explicitRenewal_outsideEprime_constant_le :
    lemma79OutsideEprimeNativeConstant (2 ^ 21) (1 / 128) ≤ (2 : ℝ) ^ 68 := by
  have h1 : Real.exp ((1 / 128 : ℝ) ^ 2) ≤ 2 := by
    exact (Real.exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans
      (by norm_num)
  have h2 : Real.exp (((1 / 128 : ℝ) / 2) ^ 2) ≤ 2 := by
    exact (Real.exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans
      (by norm_num)
  have h12 : Real.exp ((1 / 128 : ℝ) ^ 2) * Real.exp (((1 / 128 : ℝ) / 2) ^ 2) ≤ 4 := by
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
      mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 2)
  have hG : lemma77HorizontalGaussianCountConstant (((1 / 128 : ℝ) / 4) ^ 2) ≤ 2 ^ 24 := by
    have h := explicitRenewal_gaussianCount_le
      (by norm_num : (0 : ℝ) < ((1 / 128 : ℝ) / 4) ^ 2) (by norm_num)
    norm_num at h ⊢
    exact h
  have hL : lemma77HorizontalLinearCountConstant ((1 / 128 : ℝ) / 4) ≤ 2 ^ 13 := by
    have h := explicitRenewal_linearCount_le (by norm_num : (0 : ℝ) < (1 / 128 : ℝ) / 4)
      (by norm_num)
    norm_num at h ⊢
    exact h
  have hGL0 : 0 ≤ lemma77HorizontalGaussianCountConstant (((1 / 128 : ℝ) / 4) ^ 2) +
      lemma77HorizontalLinearCountConstant ((1 / 128 : ℝ) / 4) := add_nonneg (lemma77HorizontalGaussianCountConstant_nonneg (by norm_num))
      (lemma77HorizontalLinearCountConstant_nonneg (by norm_num))
  have hprod := mul_le_mul h12 (add_le_add hG hL) hGL0 (by norm_num : (0 : ℝ) ≤ 4)
  unfold lemma79OutsideEprimeNativeConstant lemma79OutsideEprimeMassConstant
  norm_num only at hprod ⊢
  nlinarith only [hprod]

theorem explicitRenewal_outsideEprime_native :
    ∀ (Pmax : ℕ) (allowed : Finset ℕ)
            (n m J fpGap base Kcut p : ℕ)
            (entry : TaoSection7RenewalPoint)
            (family : Set TaoSection7Triangle)
            (old : TaoSection7Triangle) (M : ℝ),
            2 ^ 34 * (Pmax + 1) ≤ fpGap →
            p ≤ J →
            old.cornerL - entry.l = (fpGap : ℤ) →
            old.Mem entry.toPoint →
            TaoSection7TriangleFamilyPairwiseDisjoint family →
            old ∈ family →
            TaoSection7Lemma710CurrentScaleControls
              n old entry.toPoint M (fpGap : ℝ) →
            2 ≤ m →
            M = (m : ℝ) →
            TaoSection7Case3BaseKcutAllowedCapAdmissibility
              allowed base m Kcut Pmax →
            p ∈ allowed →
            (lemma79CanonicalEndpointFreshPMF J entry fpGap).toOuterMeasure
                (lemma79CanonicalEndpointFreshEStarOutsideEprimeAt
                  entry family old base Kcut p
                    (entry.toPoint.jReal + (fpGap : ℝ) / 4)
                    (2 * lemma79OutsideEprimeScale 8192 p)
                    (2 * (fpGap : ℝ) ^ (3 / 5 : ℝ))) ≤
              ENNReal.ofReal
                (lemma79OutsideEprimeNativeConstant (2 ^ 21) (1 / 128) * lemma79OutsideEprimeScale 8192 p /
                  taoSection7Case3LargeTriangleBoundWithBase
                    (base : ℝ) Kcut p) := by
  let C32 : ℝ := 2 ^ 21
  let c32 : ℝ := 1 / 128
  have hC32 : 0 ≤ C32 := by positivity
  have hc32 : 0 < c32 := by norm_num [c32]
  have hexplicit := explicitRenewal_outsideEprime_raw
  let Aweight : ℕ := 8192
  have hAweight : 3 ≤ Aweight := by norm_num [Aweight]
  intro Pmax
  have hmarginCap : ∀ fpGap : ℕ, 2 ^ 34 * (Pmax + 1) ≤ fpGap →
      ∀ p : ℕ, p ≤ Pmax →
      2 * (fpGap : ℝ) ^ (3 / 5 : ℝ) +
        ((Real.log 2 / Real.log 9) * (2 * lemma79OutsideEprimeScale Aweight p) + 1) ≤
          (fpGap : ℝ) * (Real.log 2 / Real.log 9 - (1 / 4 : ℝ)) := by
    intro fpGap hS p hp
    exact explicitRenewal_sourceMargin hS hp
  intro allowed n m J fpGap base Kcut p entry family old M
    hS0 hpJ hgapAlign hbase hpair hold hscale hm hM hcap hpAllowed
  have hpPmax : p ≤ Pmax :=
    hcap.allowed_le_Pmax p hpAllowed
  have hschedule :
      TaoSection7Case3BaseKcutAdmissibilitySchedule
        allowed base m Kcut :=
    hcap.to_admissibilitySchedule
  let X : ℝ := lemma79OutsideEprimeScale Aweight p
  let sMin : ℝ :=
    taoSection7Case3LargeTriangleBoundWithBase
      (base : ℝ) Kcut p
  let R : ℕ := lemma79OutsideEprimeRadius Aweight p
  let mu := lemma79CanonicalEndpointFreshPMF J entry fpGap
  let Event :=
    lemma79CanonicalEndpointFreshEStarOutsideEprimeAt
      entry family old base Kcut p
        (entry.toPoint.jReal + (fpGap : ℝ) / 4)
        (2 * X) (2 * (fpGap : ℝ) ^ (3 / 5 : ℝ))
  change
    mu.toOuterMeasure Event ≤
      ENNReal.ofReal
        (lemma79OutsideEprimeNativeConstant C32 c32 * X / sMin)
  have hadmissible :
      TaoSection7Case3EStarUsedOffsetAdmissible m p sMin := by
    simpa [sMin] using hschedule.admissible hpAllowed
  have hsMinOne : 1 ≤ sMin := hadmissible.2.1
  have hsMin0 : 0 ≤ sMin :=
    le_trans (by norm_num) hsMinOne
  have hsMinPos : 0 < sMin :=
    lt_of_lt_of_le (by norm_num) hsMinOne
  have hA2 : 9 ≤ Aweight ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hAweight hAweight
  have hXnat9 :
      9 ≤ lemma79OutsideEprimeScaleNat Aweight p := by
    apply hA2.trans
    dsimp [lemma79OutsideEprimeScaleNat]
    simpa using Nat.mul_le_mul_left (Aweight ^ 2)
      (show 1 ≤ p + 1 by omega)
  have hXnine : (9 : ℝ) ≤ X := by
    have hcast :
        (9 : ℝ) ≤
          (lemma79OutsideEprimeScaleNat Aweight p : ℝ) := by
      exact_mod_cast hXnat9
    simpa [X, lemma79OutsideEprimeScale] using hcast
  have hX0 : 0 ≤ X := le_trans (by norm_num) hXnine
  have hten : (10 : ℝ) ≤ 2 * X := by
    nlinarith
  have hCmass0 :
      0 ≤ lemma79OutsideEprimeMassConstant C32 c32 :=
    lemma79OutsideEprimeMassConstant_nonneg hC32 hc32
  have hthirty :
      (30 : ℝ) ≤ lemma79OutsideEprimeNativeConstant C32 c32 := by
    unfold lemma79OutsideEprimeNativeConstant
    linarith
  have hCmass :
      lemma79OutsideEprimeMassConstant C32 c32 ≤
        lemma79OutsideEprimeNativeConstant C32 c32 := by
    unfold lemma79OutsideEprimeNativeConstant
    linarith
  by_cases hsmall : sMin < 30 * X
  · have hmassSmall :
        mu.toOuterMeasure Event ≤
          ENNReal.ofReal (30 * X / sMin) :=
      lemma79PMFEvent_outerMeasure_le_smallBranch
        mu Event hsMinOne hsmall
    exact hmassSmall.trans
      (lemma79OutsideEprimeCoefficient_le_native
        hthirty hX0 hsMin0)
  · have hlarge : 30 * X ≤ sMin := le_of_not_gt hsmall
    have hscaleData :
        Lemma79OutsideEprimeLargeBranchScaleData
          Aweight p sMin := by
      apply lemma79OutsideEprimeLargeBranchScaleData_of_thirty_mul_le
        hAweight
      simpa [X] using hlarge
    have hwidth :
        (R : ℝ) ^ 2 ≤ 1 + (fpGap : ℝ) ∧
          (sigmaSeparationScale sMin) ^ 2 ≤
            1 + (fpGap : ℝ) := by
      have hwidthExact :=
        lemma79OutsideEprimeKernelWidths_of_baseKcutSchedule
          hscale hm hM hgapAlign hschedule hpAllowed
            (by simpa [R, sMin] using hscaleData.radius_le_tenth)
      simpa [R, sMin] using hwidthExact
    have hmargin :
        2 * (fpGap : ℝ) ^ (3 / 5 : ℝ) +
            ((Real.log 2 / Real.log 9) * (2 * X) + 1) ≤
          (fpGap : ℝ) *
            (Real.log 2 / Real.log 9 - (1 / 4 : ℝ)) := by
      simpa [X] using hmarginCap fpGap hS0 p hpPmax
    have hSAlign :
        (fpGap : ℝ) =
          ((old.cornerL - entry.toPoint.l : ℤ) : ℝ) := by
      have hcast :=
        congrArg (fun z : ℤ => (z : ℝ)) hgapAlign
      simpa [TaoSection7RenewalPoint.toPoint] using hcast.symm
    have hraw :
        mu.toOuterMeasure Event ≤
          ((2 * R + 1 : ℕ) : ENNReal) *
            ENNReal.ofReal
              (lemma79NearSigmaHorizontalCenterMassBound C32 c32 sMin) := by
      have h :=
        hexplicit
          J fpGap base Kcut p R entry family old
          (entry.toPoint.jReal + (fpGap : ℝ) / 4)
          (2 * X)
          (2 * (fpGap : ℝ) ^ (3 / 5 : ℝ))
          sMin (fpGap : ℝ)
          (2 * X)
          (2 * (fpGap : ℝ) ^ (3 / 5 : ℝ))
          10 2 X (2 * X)
          hpJ hgapAlign hbase hSAlign rfl le_rfl le_rfl
          (by norm_num) (by positivity) (by positivity)
          hmargin hpair hold
          (by simp [sMin])
          hscaleData.sourceJ hscaleData.radius_absorbs
          hten le_rfl hscaleData.gap_absorbs
          hwidth.1 hscaleData.separation_ge_one hwidth.2
      simpa [mu, Event, R, C32, c32] using h
    have hcompressed :
        ((2 * R + 1 : ℕ) : ENNReal) *
            ENNReal.ofReal
              (lemma79NearSigmaHorizontalCenterMassBound C32 c32 sMin) ≤
          ENNReal.ofReal
            (lemma79OutsideEprimeMassConstant C32 c32 * X / sMin) :=
      lemma79OutsideEprimeExplicitRHS_le_scale
        hC32 hc32 hsMinPos
        (by simpa [R, X] using hscaleData.window_card_le)
        hscaleData.floor_separation_lower
    exact (hraw.trans hcompressed).trans
      (lemma79OutsideEprimeCoefficient_le_native
        hCmass hX0 hsMin0)

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCanonicalFreshEStar
section
namespace Erdos1135.ND.PositiveDensity

open Tao Tao.TaoSection7Lemma77 Tao.TaoSection7Lemma710

open Tao.TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

noncomputable section

theorem explicitRenewal_freshEStar_fixedOffset :
    ∀ (Pmax : ℕ) (allowed : Finset ℕ)
            (n m J fpGap base Kcut p : ℕ)
            (entry : TaoSection7RenewalPoint)
            (family : Set TaoSection7Triangle)
            (old : TaoSection7Triangle) (M : ℝ),
            2 ^ 34 * (Pmax + 1) ≤ fpGap →
            p ≤ J →
            old.cornerL - entry.l = (fpGap : ℤ) →
            old.Mem entry.toPoint →
            TaoSection7TriangleFamilyPairwiseDisjoint family →
            old ∈ family →
            TaoSection7Lemma710CurrentScaleControls
              n old entry.toPoint M (fpGap : ℝ) →
            2 ≤ m →
            M = (m : ℝ) →
            TaoSection7Case3BaseKcutAllowedCapAdmissibility
              allowed base m Kcut Pmax →
            p ∈ allowed →
            (lemma79CanonicalEndpointFreshPMF J entry fpGap).toOuterMeasure
                (lemma79CanonicalEndpointFreshEStarAt
                  entry family base Kcut p) ≤
              ENNReal.ofReal
                (((2 : ℝ) ^ 116) * lemma79OutsideEprimeScale 8192 p /
                    taoSection7Case3LargeTriangleBoundWithBase
                      (base : ℝ) Kcut p +
                  ((2 : ℝ) ^ 116) * Real.exp
                    (-((1 / 256 : ℝ) *
                      lemma79OutsideEprimeScale 8192 p))) := by
  let C61 : ℝ := 2 ^ 112
  let c61 : ℝ := 1 / 256
  have hC61 : 0 ≤ C61 := by positivity
  have hc61 : 0 < c61 := by norm_num [c61]
  let C762 : ℝ := lemma79OutsideEprimeNativeConstant (2 ^ 21) (1 / 128)
  have hC762 : 0 ≤ C762 := lemma79OutsideEprimeNativeConstant_nonneg
    (by positivity) (by norm_num)
  have hC762bound := explicitRenewal_outsideEprime_constant_le
  let constants : TaoSection7Lemma710Constants :=
    { C710 := 2 ^ 116
      c710 := 1 / 256
      C710_nonneg := by positivity
      c710_pos := by norm_num }
  let Aweight : ℕ := 8192
  have hAweight : 8 ≤ Aweight := by norm_num [Aweight]
  intro Pmax
  have h762Rows := explicitRenewal_outsideEprime_native Pmax
  intro allowed n m J fpGap base Kcut p entry family old M
    hS0 hpJ hgap hbase hpair hold hscale hm hM hcap hpAllowed
  let X : ℝ := lemma79OutsideEprimeScale Aweight p
  let sMin : ℝ :=
    taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) Kcut p
  let mu := lemma79CanonicalEndpointFreshPMF J entry fpGap
  let EStar :=
    lemma79CanonicalEndpointFreshEStarAt entry family base Kcut p
  have hschedule :
      TaoSection7Case3BaseKcutAdmissibilitySchedule
        allowed base m Kcut :=
    hcap.to_admissibilitySchedule
  have hsMinOne : 1 ≤ sMin := by
    simpa [sMin] using (hschedule.admissible hpAllowed).2.1
  have hsMin0 : 0 ≤ sMin := le_trans (by norm_num) hsMinOne
  have hX0 : 0 ≤ X := by
    dsimp [X, lemma79OutsideEprimeScale,
      lemma79OutsideEprimeScaleNat]
    positivity
  have hquot0 : 0 ≤ X / sMin := div_nonneg hX0 hsMin0
  have hC710 : 0 ≤ constants.C710 := constants.C710_nonneg
  by_cases hsmall : sMin < 30 * X
  · have hmass :
        mu.toOuterMeasure EStar ≤
          ENNReal.ofReal (30 * X / sMin) :=
      lemma79PMFEvent_outerMeasure_le_smallBranch
        mu EStar hsMinOne hsmall
    apply hmass.trans
    apply ENNReal.ofReal_le_ofReal
    have hthirty : (30 : ℝ) ≤ constants.C710 := by
      dsimp [constants, C61, C762]
      linarith
    have hpoly :
        30 * (X / sMin) ≤ constants.C710 * (X / sMin) :=
      mul_le_mul_of_nonneg_right hthirty hquot0
    have hexpTerm :
        0 ≤ constants.C710 *
          Real.exp (-(constants.c710 * X)) :=
      mul_nonneg hC710 (Real.exp_pos _).le
    calc
      30 * X / sMin = 30 * (X / sMin) := by ring
      _ ≤ constants.C710 * (X / sMin) := hpoly
      _ ≤ constants.C710 * (X / sMin) +
          constants.C710 * Real.exp (-(constants.c710 * X)) :=
        le_add_of_nonneg_right hexpTerm
      _ = constants.C710 * X / sMin +
          constants.C710 * Real.exp (-(constants.c710 * X)) := by
        ring
  · have hlarge : 30 * X ≤ sMin := le_of_not_gt hsmall
    have hscaleM :
        TaoSection7Lemma710CurrentScaleControls
          n old entry.toPoint (m : ℝ) (fpGap : ℝ) := by
      simpa [hM] using hscale
    have hmaster : sMin ^ 2 ≤ 100 * (fpGap : ℝ) := by
      have hwidth :=
        lemma79EprimeMasterWidth_and_threeFifths_of_baseKcutSchedule
          hscaleM hschedule hpAllowed
      simpa [sMin] using hwidth.1
    have h61Bound :
        mu.toOuterMeasure
            (lemma79CanonicalEndpointFreshEprimeAt
              entry old
                (entry.toPoint.jReal + (fpGap : ℝ) / 4)
                (2 * X) (2 * (fpGap : ℝ) ^ (3 / 5 : ℝ)) p) ≤
          ENNReal.ofReal
            (C61 * X / sMin + C61 * Real.exp (-c61 * X)) := by
      have hlargeRaw :
          30 * ((Aweight : ℝ) ^ 2 * ((p : ℝ) + 1)) ≤ sMin := by
        simpa [X, lemma79OutsideEprimeScale,
          lemma79OutsideEprimeScaleNat] using hlarge
      have h :=
        explicitRenewal_freshEprime_largeBranch (J := J) (p := p) (Aweight := Aweight)
          (fpGap := fpGap) (entry := entry) (old := old)
          (horizontalCenter := entry.toPoint.jReal + (fpGap : ℝ) / 4)
          (sMin := sMin) hAweight hpJ hgap rfl hmaster hlargeRaw
      norm_num [mu, X, lemma79OutsideEprimeScale,
        lemma79OutsideEprimeScaleNat, C61, c61, Aweight] at h ⊢
      exact h
    have h762Bound :
        mu.toOuterMeasure
            (lemma79CanonicalEndpointFreshEStarOutsideEprimeAt
              entry family old base Kcut p
                (entry.toPoint.jReal + (fpGap : ℝ) / 4)
                (2 * X) (2 * (fpGap : ℝ) ^ (3 / 5 : ℝ))) ≤
          ENNReal.ofReal (C762 * X / sMin) := by
      have h :=
        h762Rows allowed n m J fpGap base Kcut p entry family old M
          hS0 hpJ hgap hbase hpair hold hscale hm hM hcap hpAllowed
      simpa [mu, X, sMin, C762, Aweight] using h
    have hsplit :
        mu.toOuterMeasure EStar ≤
          mu.toOuterMeasure
              (lemma79CanonicalEndpointFreshEprimeAt
                entry old
                  (entry.toPoint.jReal + (fpGap : ℝ) / 4)
                  (2 * X) (2 * (fpGap : ℝ) ^ (3 / 5 : ℝ)) p) +
            mu.toOuterMeasure
              (lemma79CanonicalEndpointFreshEStarOutsideEprimeAt
                entry family old base Kcut p
                  (entry.toPoint.jReal + (fpGap : ℝ) / 4)
                  (2 * X) (2 * (fpGap : ℝ) ^ (3 / 5 : ℝ))) := by
      simpa [EStar] using
        (lemma79CanonicalEndpointFreshEStarAt_outerMeasure_le_eprime_add_outside
          mu entry family old base Kcut p
            (entry.toPoint.jReal + (fpGap : ℝ) / 4)
            (2 * X) (2 * (fpGap : ℝ) ^ (3 / 5 : ℝ)))
    have h61Real0 :
        0 ≤ C61 * X / sMin + C61 * Real.exp (-c61 * X) := by
      exact add_nonneg
        (div_nonneg (mul_nonneg hC61 hX0) hsMin0)
        (mul_nonneg hC61 (Real.exp_pos _).le)
    have h762Real0 : 0 ≤ C762 * X / sMin :=
      div_nonneg (mul_nonneg hC762 hX0) hsMin0
    calc
      mu.toOuterMeasure EStar ≤
          mu.toOuterMeasure
              (lemma79CanonicalEndpointFreshEprimeAt
                entry old
                  (entry.toPoint.jReal + (fpGap : ℝ) / 4)
                  (2 * X) (2 * (fpGap : ℝ) ^ (3 / 5 : ℝ)) p) +
            mu.toOuterMeasure
              (lemma79CanonicalEndpointFreshEStarOutsideEprimeAt
                entry family old base Kcut p
                  (entry.toPoint.jReal + (fpGap : ℝ) / 4)
                  (2 * X) (2 * (fpGap : ℝ) ^ (3 / 5 : ℝ))) := hsplit
      _ ≤ ENNReal.ofReal
            (C61 * X / sMin + C61 * Real.exp (-c61 * X)) +
          ENNReal.ofReal (C762 * X / sMin) := add_le_add h61Bound h762Bound
      _ = ENNReal.ofReal
          ((C61 * X / sMin + C61 * Real.exp (-c61 * X)) +
            C762 * X / sMin) :=
        (ENNReal.ofReal_add h61Real0 h762Real0).symm
      _ ≤ ENNReal.ofReal
          (constants.C710 * X / sMin +
            constants.C710 *
              Real.exp (-(constants.c710 * X))) := by
        apply ENNReal.ofReal_le_ofReal
        have hsumCoefficient : C61 + C762 ≤ constants.C710 := by
          dsimp [constants, C61, C762]
          linarith
        have h61Coefficient : C61 ≤ constants.C710 := by
          dsimp [constants, C61, C762]
          linarith
        have hpoly :
            (C61 + C762) * (X / sMin) ≤
              constants.C710 * (X / sMin) :=
          mul_le_mul_of_nonneg_right hsumCoefficient hquot0
        have hexp :
            C61 * Real.exp (-c61 * X) ≤
              constants.C710 * Real.exp (-c61 * X) :=
          mul_le_mul_of_nonneg_right h61Coefficient (Real.exp_pos _).le
        calc
          (C61 * X / sMin + C61 * Real.exp (-c61 * X)) +
              C762 * X / sMin =
            (C61 + C762) * (X / sMin) +
              C61 * Real.exp (-c61 * X) := by ring
          _ ≤ constants.C710 * (X / sMin) +
              constants.C710 * Real.exp (-c61 * X) := add_le_add hpoly hexp
          _ = constants.C710 * X / sMin +
              constants.C710 *
                Real.exp (-(constants.c710 * X)) := by
            dsimp [constants, c61]
            ring

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCanonicalCase3Parameters
section
namespace Erdos1135.ND.PositiveDensity

open Tao

open Tao.TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

noncomputable section

def explicitRenewalConstants : TaoSection7Lemma710Constants :=
  { C710 := 2 ^ 116
    c710 := 1 / 256
    C710_nonneg := by positivity
    c710_pos := by norm_num }

private theorem sharpTail_half_of_bounds
    (constants : TaoSection7Lemma710Constants) {A : ℕ} (hA : 1 ≤ A)
    (hq : 256 * Real.exp (-(constants.c710 * (A : ℝ))) ≤ 1 / 2)
    (hgeom : 2 * constants.C710 * (1 / 2 : ℝ) ^ A ≤ 1 / 2) :
    constants.C710 * taoSection7Case3BaseKcutSharpExpTail constants A *
      ((4 : ℝ) ^ (4 * A)) ≤ (1 / 2 : ℝ) * (A : ℝ) ^ 2 := by
  have hAreal : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hAsq : (A : ℝ) ≤ (A : ℝ) ^ 2 := by nlinarith
  have hexpSqLe : Real.exp (-(constants.c710 * (A : ℝ) ^ 2)) ≤
      Real.exp (-(constants.c710 * (A : ℝ))) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hAsq constants.c710_pos.le]
  have hexpHalf : Real.exp (-(constants.c710 * (A : ℝ) ^ 2)) ≤ 1 / 2 := by
    have hsmall : Real.exp (-(constants.c710 * (A : ℝ))) ≤ 1 / 2 := by
      nlinarith [Real.exp_pos (-(constants.c710 * (A : ℝ)))]
    exact hexpSqLe.trans hsmall
  have hdenPos : 0 < 1 - Real.exp (-(constants.c710 * (A : ℝ) ^ 2)) := by
    linarith
  have hinv : (1 - Real.exp (-(constants.c710 * (A : ℝ) ^ 2)))⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hdenPos]
    linarith
  have hpow4 : (4 : ℝ) ^ (4 * A) = (256 : ℝ) ^ A := by
    rw [pow_mul]
    norm_num
  have hexpPow : Real.exp (-(constants.c710 * (A : ℝ))) ^ A =
      Real.exp (-(constants.c710 * (A : ℝ) ^ 2)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hfactor : Real.exp (-(constants.c710 * (A : ℝ) ^ 2)) *
      (4 : ℝ) ^ (4 * A) =
        (256 * Real.exp (-(constants.c710 * (A : ℝ)))) ^ A := by
    rw [hpow4, mul_pow, hexpPow]
    ring
  have hqPow : (256 * Real.exp (-(constants.c710 * (A : ℝ)))) ^ A ≤
      (1 / 2 : ℝ) ^ A := pow_le_pow_left₀ (by positivity) hq A
  unfold taoSection7Case3BaseKcutSharpExpTail
  calc
    _ = constants.C710 * (1 - Real.exp (-(constants.c710 * (A : ℝ) ^ 2)))⁻¹ *
        (Real.exp (-(constants.c710 * (A : ℝ) ^ 2)) * (4 : ℝ) ^ (4 * A)) := by ring
    _ ≤ constants.C710 * 2 *
        (Real.exp (-(constants.c710 * (A : ℝ) ^ 2)) * (4 : ℝ) ^ (4 * A)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv constants.C710_nonneg) (by positivity)
    _ = constants.C710 * 2 *
        (256 * Real.exp (-(constants.c710 * (A : ℝ)))) ^ A := by rw [hfactor]
    _ ≤ constants.C710 * 2 * (1 / 2 : ℝ) ^ A :=
      mul_le_mul_of_nonneg_left hqPow
        (mul_nonneg constants.C710_nonneg (by norm_num))
    _ ≤ (1 / 2 : ℝ) := by simpa [mul_comm] using hgeom
    _ ≤ (1 / 2 : ℝ) * (A : ℝ) ^ 2 := by nlinarith

private theorem halfPow8192_le :
    (1 / 2 : ℝ) ^ 8192 ≤ (1 / 2 : ℝ) ^ 118 :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)

def explicitRenewal_case3Slack :
    TaoSection7Case3BaseKcutFactorizedSlackSchedule
      8192 8 32768 explicitRenewalConstants := by
  have hgeom : 2 * explicitRenewalConstants.C710 * (1 / 2 : ℝ) ^ 8192 ≤ 1 / 2 := by
    calc
      _ ≤ 2 * explicitRenewalConstants.C710 * (1 / 2 : ℝ) ^ 118 :=
        mul_le_mul_of_nonneg_left halfPow8192_le
          (mul_nonneg (by norm_num) explicitRenewalConstants.C710_nonneg)
      _ ≤ 1 / 2 := by norm_num [explicitRenewalConstants]
  have hq : 256 * Real.exp (-(explicitRenewalConstants.c710 * (8192 : ℝ))) ≤ 1 / 2 := by
    have hlog : Real.log (2 : ℝ) ≤ 1 := by
      convert Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) using 1; norm_num
    have he : Real.exp (-32 : ℝ) ≤ (1 / 512 : ℝ) := by
      calc
        _ ≤ Real.exp (-(9 * Real.log (2 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / 512 := by
          rw [Real.exp_neg, show (9 : ℝ) * Real.log 2 = (9 : ℕ) * Real.log 2 by norm_num,
            Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          norm_num
    norm_num only [explicitRenewalConstants] at ⊢
    linarith
  refine
    { base_ge_four := by norm_num
      polySlack := 1 / 2
      expSlack := 1 / 2
      polySlack_nonneg := by norm_num
      expSlack_nonneg := by norm_num
      slack_sum := by norm_num
      polynomial_base_slack := ?_
      exponential_kcut_slack := sharpTail_half_of_bounds explicitRenewalConstants (by norm_num) hq hgeom }
  have hp : (1 / 16 : ℝ) ^ 8192 ≤ (1 / 2 : ℝ) ^ 8192 :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ = 2 * explicitRenewalConstants.C710 * (1 / 16 : ℝ) ^ 8192 := by
      rw [show 32768 = 4 * 8192 by norm_num, pow_mul, pow_mul, ← div_pow]
      norm_num only [Nat.cast_ofNat]
      rw [mul_comm explicitRenewalConstants.C710 2]
    _ ≤ 2 * explicitRenewalConstants.C710 * (1 / 2 : ℝ) ^ 8192 :=
      mul_le_mul_of_nonneg_left hp
        (mul_nonneg (by norm_num) explicitRenewalConstants.C710_nonneg)
    _ ≤ 1 / 2 := hgeom

def explicitRenewalEpsilon (E : ℕ) : ℝ := ((2 : ℝ) ^ E)⁻¹

def explicitRenewalPriority (E : ℕ) : ℕ := 10 * 6409 * 2 ^ (3 * E)

def explicitRenewalWhiteStops (E : ℕ) : ℕ :=
  2 ^ E * (explicitRenewalPriority E + 3 * (8192 + 3) + 1) + 1

theorem explicitRenewal_epsilon_exp (E : ℕ) :
    explicitRenewalEpsilon E = Real.exp (-(E : ℝ) * Real.log 2) := by
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rfl

theorem explicitRenewal_scalar {E : ℕ} (hE : 20 ≤ E) :
    TaoSection7ClaimStarScalarPacket (explicitRenewalEpsilon E) := by
  apply TaoSection7ClaimStarScalarPacket.of_le_exp_neg_ten
  · unfold explicitRenewalEpsilon
    positivity
  · rw [explicitRenewal_epsilon_exp]
    apply Real.exp_le_exp.mpr
    have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
      convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1; norm_num
    have hEreal : (20 : ℝ) ≤ E := by exact_mod_cast hE
    nlinarith

theorem explicitRenewal_priority_exact (E : ℕ) :
    (explicitRenewalEpsilon E) ^ 3 * (explicitRenewalPriority E : ℝ) = 10 * 6409 := by
  unfold explicitRenewalEpsilon explicitRenewalPriority
  push_cast
  rw [show 3 * E = E * 3 by omega, pow_mul]
  field_simp
  norm_num

theorem explicitRenewal_white_room (E : ℕ) :
    (explicitRenewalPriority E : ℝ) + (8195 : ℝ) * Real.log 10 +
        explicitRenewalEpsilon E <
      explicitRenewalEpsilon E * (explicitRenewalWhiteStops E : ℝ) := by
  have hlog : Real.log (10 : ℝ) < 3 := by
    have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
    norm_num [Finset.sum_range_succ] at hexp
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
  have hD : (2 : ℝ) ^ E ≠ 0 := ne_of_gt (by positivity)
  have hid : explicitRenewalEpsilon E * (explicitRenewalWhiteStops E : ℝ) =
      (explicitRenewalPriority E : ℝ) + 3 * 8195 + 1 + explicitRenewalEpsilon E := by
    unfold explicitRenewalWhiteStops explicitRenewalEpsilon
    push_cast
    field_simp
    ring
  rw [hid]
  linarith

def explicitRenewal_fixed {E : ℕ} (hE : 20 ≤ E) :
    TaoSection7Case3FixedParameters explicitRenewalConstants 6409
      (explicitRenewalEpsilon E) := by
  let T := explicitRenewalPriority E
  let R := explicitRenewalWhiteStops E
  let Pmax := lemma79CanonicalSurvivalMaxTime 8 32768 T R
  let P := Pmax + 1
  have hpriority : (10 : ℝ) * (6409 : ℝ) ≤
      (explicitRenewalEpsilon E) ^ 3 * ((T + 1 : ℕ) : ℝ) := by
    have h := explicitRenewal_priority_exact E
    change (explicitRenewalEpsilon E) ^ 3 * (T : ℝ) = _ at h
    push_cast
    nlinarith [pow_nonneg (show 0 ≤ explicitRenewalEpsilon E by
      unfold explicitRenewalEpsilon; positivity) 3]
  have hiterate : taoSection7Case3BaseKcutNextBoundIterateRoom
      8 32768 T (R - 1) T P := by
    simp [taoSection7Case3BaseKcutNextBoundIterateRoom,
      taoSection7Case3IterateRoom, P, Pmax, lemma79CanonicalSurvivalMaxTime]
  exact
    { scalar := explicitRenewal_scalar hE
      A_pos := by norm_num
      Aweight := 8192
      A_le_Aweight := by norm_num
      Aweight_ge_eight := by norm_num
      factorizedSlack := explicitRenewal_case3Slack
      T := T
      priority_threshold := hpriority
      Amarkov := 8193
      Amarkov_eq := rfl
      R := R
      R_pos := by dsimp [R, explicitRenewalWhiteStops]; omega
      white_room := by simpa only [Nat.cast_ofNat] using! explicitRenewal_white_room E
      Pmax := Pmax
      Pmax_eq := rfl
      P := P
      P_eq := rfl
      iterate_room := hiterate }

theorem explicitRenewal_canonicalEStar {E : ℕ} (hE : 20 ≤ E) :
    TaoSection7Case3CanonicalEStarData (explicitRenewal_fixed hE)
      (2 ^ 34 * ((explicitRenewal_fixed hE).Pmax + 1)) := by
  refine ⟨?_⟩
  intro n m J fpGap entry family old M
    hS0 hPmaxJ hgap hbase hpair hold hscale hm hM hcap
  let fixed := explicitRenewal_fixed hE
  let allowed := Finset.range (fixed.Pmax + 1)
  let mu := lemma79CanonicalEndpointFreshPMF J entry fpGap
  let constants := explicitRenewalConstants
  have hpoly0 (p : ℕ) :
      0 ≤ taoSection7Case3BaseKcutPolynomialBudgetTerm constants 8192 8 32768 p := by
    unfold taoSection7Case3BaseKcutPolynomialBudgetTerm
      taoSection7Case3LargeTriangleBoundWithBase
    exact mul_nonneg constants.C710_nonneg (by positivity)
  have hexp0 (p : ℕ) :
      0 ≤ taoSection7Case3BaseKcutExponentialBudgetTerm constants 8192 p := by
    unfold taoSection7Case3BaseKcutExponentialBudgetTerm
    exact mul_nonneg constants.C710_nonneg (Real.exp_pos _).le
  have hrow : ∀ p, p ∈ allowed →
      (mu.toOuterMeasure (lemma79CanonicalEndpointFreshEStarAt
        entry family 8 32768 p)).toReal ≤
      taoSection7Case3BaseKcutPolynomialBudgetTerm constants 8192 8 32768 p +
        taoSection7Case3BaseKcutExponentialBudgetTerm constants 8192 p := by
    intro p hp
    have hpPmax : p ≤ fixed.Pmax := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
    have hbound := explicitRenewal_freshEStar_fixedOffset fixed.Pmax allowed
      n m J fpGap 8 32768 p entry family old M hS0
      (hpPmax.trans hPmaxJ) hgap hbase hpair hold hscale hm hM hcap hp
    have hbudget := lemma79FixedOffsetBudget_eq_baseKcutTerms constants 8192 8 32768 p
    norm_num only [Nat.cast_ofNat] at hbudget
    have hfixedBudget0 : 0 ≤ constants.C710 * lemma79OutsideEprimeScale 8192 p /
        taoSection7Case3LargeTriangleBoundWithBase (8 : ℝ) 32768 p +
      constants.C710 * Real.exp (-(constants.c710 * lemma79OutsideEprimeScale 8192 p)) := by
      rw [hbudget]
      exact add_nonneg (hpoly0 p) (hexp0 p)
    change mu.toOuterMeasure _ ≤ ENNReal.ofReal
      (constants.C710 * lemma79OutsideEprimeScale 8192 p /
        taoSection7Case3LargeTriangleBoundWithBase (8 : ℝ) 32768 p +
      constants.C710 * Real.exp (-(constants.c710 * lemma79OutsideEprimeScale 8192 p))) at hbound
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [ENNReal.toReal_ofReal hfixedBudget0] at hreal
    rw [hbudget] at hreal
    exact hreal
  calc
    _ ≤ ∑ p ∈ allowed,
        (mu.toOuterMeasure (lemma79CanonicalEndpointFreshEStarAt
          entry family 8 32768 p)).toReal := by
      exact lemma79CanonicalEndpointFreshEStarEvent_toReal_le_sum
        mu entry family 8 32768 fixed.T fixed.R
    _ ≤ ∑ p ∈ allowed,
        (taoSection7Case3BaseKcutPolynomialBudgetTerm constants 8192 8 32768 p +
          taoSection7Case3BaseKcutExponentialBudgetTerm constants 8192 p) :=
      Finset.sum_le_sum hrow
    _ ≤ (fixed.Aweight : ℝ) ^ 2 / (4 : ℝ) ^ (4 * fixed.Aweight) :=
      fixed.to_absorptionInputs.sum_canonicalTerms_le

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCanonicalCase1Threshold
section
namespace Erdos1135.ND.PositiveDensity

open Tao

noncomputable section

theorem explicitRenewal_log_le_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h := Real.log_le_sub_one_of_pos (div_pos hs (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_div (ne_of_gt hs) (by norm_num), Real.log_sqrt hx.le] at h
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

theorem explicitRenewal_case1Tau_lower {delta : ℝ}
    (hd : 0 ≤ delta) (hd1 : delta ≤ 1) :
    delta / 8 ≤ taoSection7Case1Tau delta := by
  have he := Real.add_one_le_exp delta
  have hprod := mul_le_mul_of_nonneg_right he (Real.exp_pos (-delta)).le
  rw [← Real.exp_add] at hprod
  simp only [add_neg_cancel, Real.exp_zero] at hprod
  have hehalf : Real.exp (-delta) ≤ 1 - delta / 2 := by
    apply (mul_le_mul_iff_left₀ (show 0 < delta + 1 by linarith)).mp
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hd1)]
  have hden : 0 < 3 + Real.exp (-delta) := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos
    (div_pos (by norm_num : (0 : ℝ) < 4) hden)
  rw [inv_div] at hlog
  unfold taoSection7Case1Tau
  linarith

theorem explicitRenewal_case1Rate_le_sqrt (A : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    taoSection7Case1Rate A m ≤ 8 * (A : ℝ) / Real.sqrt (m : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hs0 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
  have hs1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    simpa using Real.sqrt_le_sqrt hm1
  have hnum : 4 * (A : ℝ) * (1 + Real.log (m : ℝ)) ≤
      8 * (A : ℝ) * Real.sqrt (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left
      (show 1 + Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) by
        linarith [explicitRenewal_log_le_sqrt hm0])
      (show 0 ≤ 4 * (A : ℝ) by positivity)
    nlinarith
  unfold taoSection7Case1Rate
  calc
    _ ≤ (8 * (A : ℝ) * Real.sqrt (m : ℝ)) / m :=
      div_le_div_of_nonneg_right hnum hm0.le
    _ = (8 * (A : ℝ) * Real.sqrt (m : ℝ)) /
        (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by rw [Real.mul_self_sqrt hm0.le]
    _ = 8 * (A : ℝ) / Real.sqrt (m : ℝ) := by field_simp

def explicitRenewalCase1Threshold (A E : ℕ) : ℕ :=
  (128 * A * 2 ^ (3 * E)) ^ 2 + 2

theorem explicitRenewal_case1Rate {A E m : ℕ}
    (hm : explicitRenewalCase1Threshold A E ≤ m) :
    2 ≤ m ∧ taoSection7Case1Rate A m ≤
      taoSection7Case1Tau ((explicitRenewalEpsilon E) ^ 3 / 2) := by
  have hm2 : 2 ≤ m := by unfold explicitRenewalCase1Threshold at hm; omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hs0 : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt (m : ℝ) := by
    simpa using Real.sqrt_le_sqrt hm1
  let K : ℝ := 128 * (A : ℝ) * (2 : ℝ) ^ (3 * E)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hKsq : K ^ 2 ≤ (m : ℝ) := by
    have hnat : (128 * A * 2 ^ (3 * E)) ^ 2 ≤ m := by
      unfold explicitRenewalCase1Threshold at hm
      omega
    dsimp [K]
    exact_mod_cast hnat
  have hKsqrt : K ≤ Real.sqrt (m : ℝ) := by
    have h := Real.sqrt_le_sqrt hKsq
    simpa only [Real.sqrt_sq hK0] using h
  have heps0 : 0 < explicitRenewalEpsilon E := by unfold explicitRenewalEpsilon; positivity
  have heps1 : explicitRenewalEpsilon E ≤ 1 := by
    unfold explicitRenewalEpsilon
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hc0 : 0 ≤ (explicitRenewalEpsilon E) ^ 3 := (pow_pos heps0 3).le
  have hc1 : (explicitRenewalEpsilon E) ^ 3 ≤ 1 := by
    simpa using pow_le_pow_left₀ heps0.le heps1 3
  have hKeps : (explicitRenewalEpsilon E) ^ 3 * K = 128 * (A : ℝ) := by
    unfold explicitRenewalEpsilon K
    rw [show 3 * E = E * 3 by omega, pow_mul]
    field_simp
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hKsqrt hc0) hs0
  rw [hKeps] at hmul
  have hsquared : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = m :=
    Real.mul_self_sqrt hm0.le
  rw [mul_assoc ((explicitRenewalEpsilon E) ^ 3), hsquared] at hmul
  have hnum : 4 * (A : ℝ) * (1 + Real.log (m : ℝ)) ≤
      8 * (A : ℝ) * Real.sqrt (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left
      (show 1 + Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) by
        linarith [explicitRenewal_log_le_sqrt hm0])
      (show 0 ≤ 4 * (A : ℝ) by positivity)
    nlinarith
  have hrate : taoSection7Case1Rate A m ≤ (explicitRenewalEpsilon E) ^ 3 / 16 := by
    unfold taoSection7Case1Rate
    apply (div_le_iff₀ hm0).mpr
    nlinarith
  refine ⟨hm2, hrate.trans ?_⟩
  convert explicitRenewal_case1Tau_lower
    (div_nonneg hc0 (by norm_num)) (show (explicitRenewalEpsilon E) ^ 3 / 2 ≤ 1 by linarith) using 1
  ring

theorem explicitRenewal_case1_halfDiscount {n A E m : ℕ}
    {xi : ZMod (3 ^ n)} {p : TaoSection7RenewalPoint}
    (hm : explicitRenewalCase1Threshold A E ≤ m)
    (hp : taoSection7QmBoundary (n / 2) m p)
    (hwhite : taoSection7SourceActualW n xi (explicitRenewalEpsilon E) p) :
    taoSection7SourceActualQ n xi (explicitRenewalEpsilon E) p ≤
      Real.exp (-((explicitRenewalEpsilon E) ^ 3 / 2)) * ((m : ℝ) ^ A)⁻¹ *
        taoSection7SourceActualQmAtCutoff n A (m - 1) xi (explicitRenewalEpsilon E) := by
  have heps : 0 < explicitRenewalEpsilon E := by unfold explicitRenewalEpsilon; positivity
  have hscale := explicitRenewal_case1Rate hm
  exact taoSection7Prop78_case1_cutoffWhite_of_halfContraction heps.le hscale.1 hp hwhite
    (taoSection7Case1Geom4Contraction_half_of_rate A m hscale.1 heps hscale.2)

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCanonicalCase2Moment
section
namespace Erdos1135.ND.PositiveDensity

open Tao

noncomputable section

theorem explicitRenewal_case2_mgf_of_log {A m : ℕ} {epsilon : ℝ}
    (hA : 1 ≤ A) (hm : 2 ≤ m) (heps : 0 < epsilon) (heps1 : epsilon ≤ 1)
    (hlarge : 4096 * (A : ℝ) ≤ epsilon ^ 3 * Real.log (m : ℝ))
    (s : ℕ) (hs : (s : ℝ) ≤ taoSection7Prop78BoundaryThreshold m) :
    0 ≤ taoSection7Case1Rate A m ∧
      3 * Real.exp (taoSection7Case1Rate A m) < 4 ∧
      taoSection7Geom4ExpMoment (taoSection7Case1Rate A m) ^ (s + 1) ≤
        1 + epsilon ^ 3 / 8 := by
  let L := Real.log (m : ℝ)
  let t := taoSection7Case1Rate A m
  let z := epsilon ^ 3
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hL0 : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hz0 : 0 < z := pow_pos heps 3
  have hz1 : z ≤ 1 := by simpa [z] using pow_le_pow_left₀ heps.le heps1 3
  have hAreal : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hL1 : 1 ≤ L := by
    have h := mul_le_mul_of_nonneg_right hz1 hL0.le
    change 4096 * (A : ℝ) ≤ z * L at hlarge
    nlinarith
  have hratio : (A : ℝ) / L ≤ z / 4096 := by
    apply (div_le_iff₀ hL0).mpr
    change 4096 * (A : ℝ) ≤ z * L at hlarge
    linarith
  have ht0 : 0 ≤ t := by
    unfold t taoSection7Case1Rate
    exact div_nonneg (mul_nonneg (by positivity) (by change 0 ≤ 1 + L; linarith)) hm0.le
  have htrate : t ≤ 8 * (A : ℝ) / L :=
    (explicitRenewal_case1Rate_le_sqrt A (by omega)).trans
      (div_le_div_of_nonneg_left (by positivity) hL0 (explicitRenewal_log_le_sqrt hm0))
  have ht : t ≤ z / 512 := by
    have h := mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 8)
    simp only [div_eq_mul_inv] at htrate h
    nlinarith
  have hi0 : 0 ≤ L⁻¹ := inv_nonneg.mpr hL0.le
  have hi1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
  have hisq : L⁻¹ ^ 2 ≤ L⁻¹ := by nlinarith
  have hfirst : 32 * (A : ℝ) * (L⁻¹ ^ 2 + L⁻¹) ≤ 64 * (A : ℝ) / L := by
    have h := mul_le_mul_of_nonneg_left
      (show L⁻¹ ^ 2 + L⁻¹ ≤ 2 * L⁻¹ by linarith)
      (show 0 ≤ 32 * (A : ℝ) by positivity)
    simpa only [div_eq_mul_inv] using (show
      32 * (A : ℝ) * (L⁻¹ ^ 2 + L⁻¹) ≤ 64 * (A : ℝ) * L⁻¹ by nlinarith)
  have hidentity : 8 * t * (taoSection7Prop78BoundaryThreshold m + 1) =
      32 * (A : ℝ) * (L⁻¹ ^ 2 + L⁻¹) + 8 * t := by
    unfold t taoSection7Case1Rate taoSection7Prop78BoundaryThreshold L
    field_simp [ne_of_gt hm0, ne_of_gt hL0]
    ring
  have hproduct : 8 * t * (taoSection7Prop78BoundaryThreshold m + 1) ≤ z / 32 := by
    rw [hidentity]
    have h := mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 64)
    simp only [div_eq_mul_inv] at hfirst h
    nlinarith
  have hq0 : 0 < 1 + z / 8 := by linarith
  have hqInv : (1 + z / 8)⁻¹ ≤ 1 - z / 16 := by
    apply (inv_le_iff_one_le_mul₀ hq0).mpr
    nlinarith [mul_nonneg hz0.le (sub_nonneg.mpr hz1)]
  have hlogq : z / 16 ≤ Real.log (1 + z / 8) := by
    have h := Real.one_sub_inv_le_log_of_pos hq0
    linarith
  have hsmall : 8 * t ≤ 1 := by linarith
  have henv := taoSection7Geom4ExpMoment_le_exp_eight_mul ht0 hsmall
  have hmgf0 : 0 ≤ taoSection7Geom4ExpMoment t := by
    unfold taoSection7Geom4ExpMoment
    exact tsum_nonneg (fun _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
  have hs1 : ((s + 1 : ℕ) : ℝ) ≤ taoSection7Prop78BoundaryThreshold m + 1 := by
    push_cast
    linarith
  have hexponent : 8 * t * ((s + 1 : ℕ) : ℝ) ≤ Real.log (1 + z / 8) := by
    have h := mul_le_mul_of_nonneg_left hs1
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) ht0)
    linarith
  refine ⟨ht0, henv.1, ?_⟩
  calc
    _ ≤ Real.exp (8 * t) ^ (s + 1) := pow_le_pow_left₀ hmgf0 henv.2 _
    _ = Real.exp (8 * t * ((s + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ Real.exp (Real.log (1 + z / 8)) := Real.exp_le_exp.mpr hexponent
    _ = 1 + epsilon ^ 3 / 8 := by rw [Real.exp_log hq0]

def explicitRenewalCase2MomentThreshold (A E : ℕ) : ℕ :=
  2 ^ (8192 * A * 2 ^ (3 * E))

theorem explicitRenewal_case2_mgf {A E m : ℕ} (hA : 1 ≤ A)
    (hm : explicitRenewalCase2MomentThreshold A E ≤ m)
    (s : ℕ) (hs : (s : ℝ) ≤ taoSection7Prop78BoundaryThreshold m) :
    0 ≤ taoSection7Case1Rate A m ∧
      3 * Real.exp (taoSection7Case1Rate A m) < 4 ∧
      taoSection7Geom4ExpMoment (taoSection7Case1Rate A m) ^ (s + 1) ≤
        1 + (explicitRenewalEpsilon E) ^ 3 / 8 := by
  let k := 8192 * A * 2 ^ (3 * E)
  have hk : 1 ≤ k := by
    have hA0 : 0 < A := by omega
    have hk0 : 0 < k := by dsimp [k]; positivity
    omega
  have hm2 : 2 ≤ m := by
    apply le_trans (b := 2 ^ k) _ hm
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0 < 2) hk)
  have hcast : (2 : ℝ) ^ k ≤ m := by exact_mod_cast hm
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ k) hcast
  rw [Real.log_pow] at hlog
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1; norm_num
  have hklog : (k : ℝ) / 2 ≤ Real.log (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg k)
    linarith
  have heps : 0 < explicitRenewalEpsilon E := by unfold explicitRenewalEpsilon; positivity
  have heps1 : explicitRenewalEpsilon E ≤ 1 := by
    unfold explicitRenewalEpsilon
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hKeps : (explicitRenewalEpsilon E) ^ 3 * (k : ℝ) = 8192 * (A : ℝ) := by
    unfold explicitRenewalEpsilon k
    push_cast
    rw [show 3 * E = E * 3 by omega, pow_mul]
    field_simp
  apply explicitRenewal_case2_mgf_of_log hA hm2 heps heps1 _ s hs
  have h := mul_le_mul_of_nonneg_left hklog (pow_pos heps 3).le
  nlinarith

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCanonicalCollar
section
namespace Erdos1135.ND.PositiveDensity

open Tao Tao.TaoSection7Lemma77

noncomputable section

theorem explicitRenewal_collar_bound {B : ℕ} (hB : 1 ≤ B) :
    taoSection7Case2HorizontalCollar B ≤ 6 * (B : ℝ) ^ 2 := by
  let d := taoSection7Case2TopRowDrift
  have hd : (1 / 16 : ℝ) ≤ d ∧ d ≤ 3 / 20 := by
    have h := explicitRenewal_log_margin_bounds
    dsimp [d, taoSection7Case2TopRowDrift, taoSection7Case2TopRowSlope]
    constructor <;> linarith [h.1, h.2]
  have hd0 : 0 < 4 * d := by linarith [hd.1]
  have hquot : (B : ℝ) ^ 2 / (4 * d) ≤ 4 * (B : ℝ) ^ 2 := by
    apply (div_le_iff₀ hd0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hd.1 (sq_nonneg (B : ℝ))]
  have hBreal : (1 : ℝ) ≤ B := by exact_mod_cast hB
  change 1 + d + (B : ℝ) ^ 2 / (4 * d) ≤ _
  nlinarith [hd.2]

theorem explicitRenewal_separation_eq (E : ℕ) :
    taoSection7TriangleSeparation (explicitRenewalEpsilon E) =
      (E : ℝ) * Real.log 2 / 10 := by
  unfold taoSection7TriangleSeparation taoSection7TriangleLogScale explicitRenewalEpsilon
  simp only [one_div, inv_inv, Real.log_pow]
  ring

theorem explicitRenewal_collar {B E : ℕ} (hB : 1 ≤ B)
    (hE : 160 * B ^ 2 ≤ E) :
    taoSection7Case2HorizontalCollar B ^ 2 + (B : ℝ) ^ 2 ≤
      taoSection7TriangleSeparation (explicitRenewalEpsilon E) ^ 2 := by
  have hBreal : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hEreal : (160 : ℝ) * (B : ℝ) ^ 2 ≤ E := by exact_mod_cast hE
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1; norm_num
  have hsep : 8 * (B : ℝ) ^ 2 ≤
      taoSection7TriangleSeparation (explicitRenewalEpsilon E) := by
    rw [explicitRenewal_separation_eq]
    nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg E)]
  have hC := explicitRenewal_collar_bound hB
  have hC0 := (taoSection7Case2HorizontalCollar_pos B).le
  have hCsq := mul_le_mul hC hC hC0 (by positivity : 0 ≤ 6 * (B : ℝ) ^ 2)
  have hSsq := mul_le_mul hsep hsep (by positivity : 0 ≤ 8 * (B : ℝ) ^ 2)
    (by nlinarith : 0 ≤ taoSection7TriangleSeparation (explicitRenewalEpsilon E))
  nlinarith [sq_nonneg ((B : ℝ) ^ 2 - 1)]

theorem explicitRenewal_numericalCollar :
    taoSection7Case2HorizontalCollar (2 ^ 80) ^ 2 + ((2 ^ 80 : ℕ) : ℝ) ^ 2 ≤
      taoSection7TriangleSeparation (explicitRenewalEpsilon (2 ^ 170)) ^ 2 :=
  explicitRenewal_collar (by norm_num) (by norm_num)

theorem explicitRenewal_numericalLocalizedMass (start : TaoSection7RenewalPoint) (s : ℕ) :
    (1 / 2 : ℝ) ≤
      ((lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
        (lemma77CanonicalLocalizedEndpointEvent s (2 ^ 80))).toReal :=
  explicitRenewal_localized_mass (by rfl) start s

end

end Erdos1135.ND.PositiveDensity
end
