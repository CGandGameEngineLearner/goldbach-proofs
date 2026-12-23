import Conjectures.CenterManuscripts.FujiiCriticalExponent.GrowthOrder
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Conjectures.CenterManuscripts.FujiiOriginalFailure.ZeroDensityBridge
import Conjectures.CenterManuscripts.FujiiOriginalFailure.ExplicitFormulaBridge
import Conjectures.CenterManuscripts.FujiiOriginalFailure.BetaZeroMassArchimedean
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Arithmetic
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.HadamardGeneralFactorization
import Conjectures.CenterManuscripts.FujiiOriginalFailure.BetaZeroMassBound

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Includes adaptations of JiangZhexin, linnik-69-slab, Goldbach Proofs
d55dbbb417bb4e5f3a36f8401180c1a0057e90f9.
Hadamard library copyright 2026 Nicholas Bulka. All rights reserved.
Sources: BetaZeroMassGBLinnikMajorAnalyticGlobalRow, BetaZeroMassGBLinnikMajorAnalyticHadamardOrder, BetaZeroMassGBLinnikMajorAnalyticCanonicalProduct, BetaZeroMassIdentity, BetaZeroMassRounding, BetaZeroMassBound
-/

section
open Complex Finset

namespace GBLinnikMajorAnalyticGlobalRow

noncomputable def point (σ t : ℝ) : ℂ := (σ:ℂ) + (t:ℂ)*I

noncomputable def term (ρ s : ℂ) : ℂ := (s-ρ)⁻¹ + ρ⁻¹

noncomputable def lorentz (a d : ℝ) : ℝ := 2*a/(a^2+d^2)

def canonicalLogDeriv {ι : Type*} (f : ℂ → ℂ) (ρ : ι → ℂ) (m : ι → ℕ) : Prop :=
  ∃ B : ℂ, ∀ s : ℂ, f s ≠ 0 →
    Summable (fun i => (m i:ℂ) * term (ρ i) s) ∧
    logDeriv f s = B + ∑' i, (m i:ℂ) * term (ρ i) s

theorem term_difference {z : ℂ} (hz : z.re = 1/2) (σ t : ℝ) :
    (term z (point σ t)-term z (point (1-σ) t)).re =
      lorentz (σ-1/2) (t-z.im) := by
  have hR : (point σ t - z).re = σ-1/2 := by simp [point, Complex.mul_re,hz]
  have hL : (point (1-σ) t - z).re = -(σ-1/2) := by
    simp [point, Complex.mul_re,hz]
    ring
  have hIR : (point σ t - z).im = t-z.im := by simp [point,Complex.mul_im]
  have hIL : (point (1-σ) t - z).im = t-z.im := by simp [point,Complex.mul_im]
  simp only [term,add_sub_add_right_eq_sub,Complex.sub_re,Complex.inv_re,Complex.normSq_apply,
    hR,hL,hIR,hIL,neg_mul_neg,lorentz,sq]
  ring

end GBLinnikMajorAnalyticGlobalRow

end

section
open Complex Filter
namespace GBLinnikMajorAnalyticHadamardOrder
open GBLinnikMajorAnalyticCompletedZeros.Primitive
  GBLinnikMajorAnalyticHadamardInputs Hadamard

theorem completion_hasFiniteOrder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) : hasFiniteOrder (completion χ) := by
  have h := order_eventual χ hχ hp (ε:=1) zero_lt_one
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  exact ⟨completion_differentiable χ hχ, 1+1, R, fun z hz => hR ‖z‖ hz z rfl⟩

theorem completion_order_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) : order (completion χ) ≤ 1 := by
  apply order_le_one_of_forall_pos_eventually_maxModulus_le_exp_rpow_one_add
    _ (completion_differentiable χ hχ)
  intro ε hε
  filter_upwards [eventually_ge_atTop (0:ℝ),order_eventual χ hχ hp hε] with r hr h
  exact maxModulus_le_of_forall_norm_le _ (completion_differentiable χ hχ).continuous hr
    (fun z hz => (h z hz).le)

end GBLinnikMajorAnalyticHadamardOrder

end

section
open Complex Filter Finset
namespace GBLinnikMajorAnalyticCanonicalProduct
open GBLinnikMajorAnalyticGlobalRow
open Hadamard
open Hadamard.OrderOne

theorem canonical_from_product {ι : Type} (f : ℂ → ℂ) (ρ : ι → ℂ) (m : ι → ℕ)
    (hne : ∀ z, f z ≠ 0 → ∀ i, z ≠ ρ i) (hρ : ∀ i, ρ i ≠ 0)
    (hM : Summable (fun i => (m i:ℝ)/‖ρ i‖^2))
    (A B : ℂ) (hF : ∀ z, f z = Complex.exp (A*z+B) *
      ∏' j : (Σ i : ι, Fin (m i)), weierstrass_E 1 (z/ρ j.1)) :
    canonicalLogDeriv f ρ m := by
  let J := (Σ i : ι, Fin (m i))
  have hM' : Summable (fun j : J => (1:ℝ)/‖ρ j.1‖^2) := by
    apply (summable_sigma_of_nonneg (fun _ : J => by positivity)).2
    constructor
    · intro i; exact (hasSum_fintype _).summable
    · simpa [J,tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one_div,div_eq_mul_inv] using hM
  refine ⟨A,?_⟩
  intro z hz
  let g (i : ι) := z/(ρ i * (z-ρ i))
  have hE (i : ι) : g i = term (ρ i) z := by
    unfold g term
    field_simp [hρ i, sub_ne_zero.mpr (hne z hz i)]
    ring
  have hS : Summable (fun j : J => g j.1) := by
    have h := summable_logDeriv_weierstrass_E_one_div_of_summable_inv_norm_sq
      (z := fun j : J => ρ j.1) (fun j => hρ j.1) hM' z (fun j => hne z hz j.1)
    have hEq (j : J) : logDeriv (fun w : ℂ => weierstrass_E 1 (w/ρ j.1)) z = g j.1 :=
      logDeriv_weierstrass_E_one_div (hρ j.1) (hne z hz j.1)
    simpa only [hEq] using h
  have hSM : Summable (fun i : ι => (m i:ℂ) * g i) := by
    have h := hS.sigma' (fun i => (hasSum_fintype (fun _ : Fin (m i) => g i)).summable)
    simpa only [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using h
  constructor
  · simpa only [hE] using hSM
  · have hlog := logDeriv_exp_mul_tprod_weierstrass_E_one_eq_tsum_of_summable_inv_norm_sq
      (z := fun j : J => ρ j.1) (fun j => hρ j.1) hM' z (fun j => hne z hz j.1) A B
    rw [funext hF]
    rw [hlog, hS.tsum_sigma' (fun i => (hasSum_fintype (fun _ : Fin (m i) => g i)).summable)]
    simp only [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, hE]

end GBLinnikMajorAnalyticCanonicalProduct

end

noncomputable section
open Complex
open GBLinnikMajorAnalyticCompletedZeros.Primitive GBLinnikMajorAnalyticCompletionOrder
open GBLinnikMajorAnalyticHadamardOrder GBLinnikMajorAnalyticCanonicalProduct
open GBLinnikMajorAnalyticGlobalRow Hadamard
namespace Fujii

lemma betaCompletion_nonzero_right {s : ℂ} (hs : 1 ≤ s.re) : betaCompletion s ≠ 0 := by
  intro h
  change completion chi4 s = 0 at h
  have he := uncomplete_apply chi4 (zero_lt_one.trans_le hs)
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4 (Or.inl chi4_ne_one) hs
    (by rw [he,h,zero_mul])

lemma betaCompletion_zero_iff (s : ℂ) : betaCompletion s = 0 ↔ ∃ ρ : StripZero, s = ρ.val := by
  constructor
  · intro hs
    have h₁ : s.re < 1 := lt_of_not_ge (fun h ↦ betaCompletion_nonzero_right h hs)
    have h₀ : 0 < s.re := by
      by_contra! hn
      have hr : 1 ≤ (1-s).re := by rw [sub_re, one_re]; linarith
      exact betaCompletion_nonzero_right hr (by rw [betaCompletion_reflect,hs,mul_zero])
    change completion chi4 s = 0 at hs
    exact ⟨⟨s,h₀,h₁,by rw [uncomplete_apply chi4 h₀,hs,zero_mul]⟩,rfl⟩
  · rintro ⟨ρ,rfl⟩
    have h := ρ.property.2.2
    rw [uncomplete_apply chi4 ρ.property.1] at h
    exact (mul_eq_zero.mp h).resolve_right (uncompletionFactor_nonzero chi4 ρ.property.1)

private def betaZeroFamily : ZeroSetMultiplicity betaCompletion where
  Zero := StripZero
  z := Subtype.val
  isZero z := (betaCompletion_zero_iff z.val).mpr ⟨z,rfl⟩
  mult := zeroMultiplicity
  mult_pos := zeroMultiplicity_pos

theorem betaCompletion_canonicalLogDeriv : canonicalLogDeriv betaCompletion
    (fun z : StripZero ↦ z.val) zeroMultiplicity := by
  let Z := betaZeroFamily
  let _ : Countable Z.Zero := stripZeroCountable
  have hd := completion_differentiable chi4 chi4_ne_one
  have hf := completion_hasFiniteOrder chi4 chi4_ne_one ExplicitFormulaBridge.chi4_isPrimitive
  have ho := completion_order_le_one chi4 chi4_ne_one ExplicitFormulaBridge.chi4_isPrimitive
  have hz (s : ℂ) : betaCompletion s = 0 ↔ ∃ z : Z.Zero, s = Z.z z := betaCompletion_zero_iff s
  have hi : Function.Injective Z.z := fun x y h ↦ Subtype.ext h
  have hn (z : Z.Zero) : Z.z z ≠ 0 := fun e ↦ by
    have h : 0 < (Z.z z).re := z.property.1
    simp [e] at h
  have hm (z : Z.Zero) : analyticOrderNatAt betaCompletion (Z.z z) = Z.mult z :=
    completion_orderNatAt chi4 chi4_ne_one z.property.1
  have hs := Hadamard.General.summable_mult_div_norm_pow_of_order_le
    hd hf (by norm_num : (0:ℝ) ≤ 1) ho Z hz hi hn hm
  have hs' : Summable (fun z : StripZero ↦ (zeroMultiplicity z : ℝ)/‖z.val‖^2) := by
    norm_num at hs
    exact hs
  obtain ⟨g,hg,hF⟩ := Hadamard.General.hadamard_factorization_general _ hd hf
    (by norm_num : (0:ℝ) ≤ 1) ho Z hz hi hn hm
  obtain ⟨a,b,hab⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one (by simpa using hg)
  apply canonical_from_product betaCompletion (fun z : StripZero ↦ z.val) zeroMultiplicity
    (fun s h z e ↦ h ((betaCompletion_zero_iff s).mpr ⟨z,e⟩)) hn hs' a b
  intro s
  have he := hF s
  norm_num only [Nat.floor_one] at he
  change betaCompletion s = exp (g.eval s) *
    ∏' j : (Σ i : StripZero, Fin (zeroMultiplicity i)), weierstrass_E 1 (s/j.1.val) at he
  simpa [hab] using he

private lemma betaCompletion_logDeriv_zero : logDeriv betaCompletion 0 = -logDeriv betaCompletion 1 := by
  have hd := completion_differentiable chi4 chi4_ne_one
  have hL := ((hd (1-(0:ℂ))).hasDerivAt.comp 0 ((hasDerivAt_id (0:ℂ)).const_sub 1))
  have hR := (hd 0).hasDerivAt.const_mul chi4.rootNumber
  have hL' : HasDerivAt (fun s : ℂ ↦ chi4.rootNumber * betaCompletion s)
      (-(deriv betaCompletion 1)) 0 := by
    simpa only [Function.comp_def, id_eq, sub_zero, neg_mul, mul_neg, mul_one, betaCompletion_reflect] using hL
  have hd' := hL'.unique hR
  have he := betaCompletion_reflect 0
  rw [sub_zero] at he
  have hε := DirichletCharacter.rootNumber_ne_zero ExplicitFormulaBridge.chi4_isPrimitive
  rw [logDeriv_apply, logDeriv_apply, ← neg_div, hd', he, mul_div_mul_left _ _ hε]

theorem betaZeroMass_hasSum_completed (hRH : RH4) : HasSum
    (fun ρ : StripZero ↦ (zeroMultiplicity ρ : ℝ) / (1/4 + ρ.val.im^2))
    (2 * (logDeriv betaCompletion 1).re) := by
  obtain ⟨b,hb⟩ := betaCompletion_canonicalLogDeriv
  have h₁ := betaCompletion_nonzero_right (s := 1) (by simp)
  have h₀ : betaCompletion 0 ≠ 0 := by
    intro h
    have he := betaCompletion_reflect 0
    simp [h] at he
    exact h₁ he
  obtain ⟨hs₁,he₁⟩ := hb 1 h₁
  obtain ⟨hs₀,he₀⟩ := hb 0 h₀
  have h := Complex.hasSum_re (hs₁.hasSum.sub hs₀.hasSum)
  have htotal : ((∑' ρ : StripZero, (zeroMultiplicity ρ : ℂ) * term ρ.val 1) -
      ∑' ρ : StripZero, (zeroMultiplicity ρ : ℂ) * term ρ.val 0).re =
      2 * (logDeriv betaCompletion 1).re := by
    have hA := congrArg Complex.re he₁
    have hB := congrArg Complex.re he₀
    rw [betaCompletion_logDeriv_zero, neg_re] at hB
    simp only [add_re] at hA hB
    rw [sub_re]
    linarith only [hA,hB]
  rw [htotal] at h
  apply h.congr_fun
  intro ρ
  change _ = ((zeroMultiplicity ρ : ℂ)*term ρ.val 1 - (zeroMultiplicity ρ : ℂ)*term ρ.val 0).re
  have he := term_difference (hRH ρ.val ρ.property.1 ρ.property.2.1 ρ.property.2.2) 1 0
  norm_num [point, lorentz] at he
  rw [← mul_sub, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.sub_re, he]
  ring

def betaZeroMass : ℝ := ∑' ρ : StripZero, (zeroMultiplicity ρ : ℝ) / (1/4 + ρ.val.im^2)

private lemma beta_odd_for_mass : chi4.Odd := by
  change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
  rw [show ZMod.χ₄ (-1 : ZMod 4) = -1 from by decide]
  norm_num

theorem betaZeroMass_eq_logDeriv (hRH : RH4) : betaZeroMass =
    Real.log (4/Real.pi) - Real.eulerMascheroniConstant + 2 * (logDeriv chi4.LFunction 1).re := by
  have hc : chi4.completedLFunction 1 ≠ 0 := by
    intro h
    exact betaCompletion_nonzero_right (s := 1) (by simp) (by simp [betaCompletion,completion,h])
  have hΓ := GBLinnikWeilRightDecomp.gamma_nonzero chi4 (s := 1) (by norm_num)
  have hg := GBLinnikWeilRightDecomp.logDeriv_gammaFactor_eq_digamma hΓ
  rw [ite_eq_right beta_odd_for_mass.not_even, show (1+1:ℂ)/2=1 by norm_num, Complex.digamma_one] at hg
  rw [betaZeroMass, (betaZeroMass_hasSum_completed hRH).tsum_eq,
    GBLinnikWeilRightDecomp.log_deriv_normalized_nonzero chi4 chi4_ne_one (by norm_num) hc,
    hg, Real.log_div (by norm_num) Real.pi_ne_zero]
  norm_num [Complex.log_re, Real.pi_pos.le]
  ring

end Fujii

end

noncomputable section
open Real
namespace Fujii.BetaMassCalc
theorem archimedean_plus_half_lt :
    log (4/π) - eulerMascheroniConstant + 1/2 < 83/500 := by
  have he : 1.2735 < exp 0.242 := by dyadic_interval [prec := 28]
  have hl : log (4/π) < 0.242 := by
    apply (Real.log_lt_iff_lt_exp (div_pos (by norm_num) Real.pi_pos)).mpr
    exact (show 4/π < 1.2735 by
      apply (div_lt_iff₀ Real.pi_pos).mpr
      linarith only [Real.pi_gt_d4]).trans he
  have hs : 3.14^2 < π^2 := by nlinarith only [Real.pi_gt_d2, sq_nonneg (π-3.14)]
  nlinarith only [hl,hs,Fujii.LargeScaleArithmetic.digamma_majorant_rounding]

end Fujii.BetaMassCalc

end

section
namespace Fujii
open BetaMassCalc
theorem betaZeroMass_lt_83_div_500 (hRH : RH4) : betaZeroMass < 83/500 := by
  rw [betaZeroMass_eq_logDeriv hRH]
  linarith only [beta_logDeriv_one_re_lt_quarter,archimedean_plus_half_lt]

theorem betaZeroMass_lt_one_sixth (hRH : RH4) : betaZeroMass < 1/6 :=
  (betaZeroMass_lt_83_div_500 hRH).trans (by norm_num)

end Fujii

end
