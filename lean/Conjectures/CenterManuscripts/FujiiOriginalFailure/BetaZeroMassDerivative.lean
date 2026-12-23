import Conjectures.CenterManuscripts.FujiiOriginalFailure.BetaPositive
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
open LeanLab.PNTPort.DirichletZF (A measurable_A LFunction_eq_integral)
namespace Fujii.BetaMassCalc

def tile (t : ℝ) : ℝ := if ⌊t⌋₊ % 4 = 1 ∨ ⌊t⌋₊ % 4 = 2 then 1 else 0

private lemma charSum (n : ℕ) : ∑ j ∈ Finset.Icc 1 n, chi4 (j : ZMod 4) =
    (if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    change _ + ((ZMod.χ₄ ((n+1 : ℕ) : ZMod 4) : ℤ) : ℂ) = _
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> norm_num <;> omega

lemma tile_cast (t : ℝ) : A chi4 t = (tile t : ℂ) := by
  rw [A, charSum, tile]; split_ifs <;> simp

lemma measurable_tile : Measurable tile := by
  simpa only [Function.comp_def,tile_cast,Complex.ofReal_re] using
    Complex.continuous_re.measurable.comp (measurable_A chi4)

lemma tile_mem (t : ℝ) : tile t ∈ Icc (0:ℝ) 1 := by
  unfold tile; split_ifs <;> constructor <;> norm_num

lemma tile_shift {t : ℝ} (ht : 0 ≤ t) : tile (t+2) = 1 - tile t := by
  have hf : ⌊t+2⌋₊ = ⌊t⌋₊+2 := Nat.floor_add_natCast ht 2
  simp only [tile,hf]; split_ifs <;> norm_num <;> omega

private def F (σ t : ℝ) := tile t * t ^ (-(σ+1))
private def DF (σ t : ℝ) := -(tile t * (Real.log t * t ^ (-(σ+1))))

private lemma beta_integral {σ : ℝ} (hσ : 0 < σ) :
    (chi4.LFunction (σ : ℂ)).re = σ * ∫ t in Ioi (1:ℝ), F σ t := by
  rw [LFunction_eq_integral chi4_ne_one (by simpa)]
  have he : (∫ t in Ioi (1:ℝ), A chi4 t * (t:ℂ)^(-((σ:ℂ)+1))) =
      ((∫ t in Ioi (1:ℝ), F σ t : ℝ) : ℂ) := by
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (f := F σ) (μ := volume.restrict (Ioi 1)))
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change A chi4 t * (t:ℂ)^(-((σ:ℂ)+1)) = ((tile t * t ^ (-(σ+1)) : ℝ) : ℂ)
    simp only [tile_cast, Complex.ofReal_mul, Complex.ofReal_cpow (zero_lt_one.trans ht).le,
      Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one]
  rw [he, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma F_int : IntegrableOn (F 1) (Ioi (1 : ℝ)) := by
  apply (integrableOn_Ioi_rpow_of_lt (show -((1:ℝ)+1)< -1 by norm_num) zero_lt_one).mono'
    (measurable_tile.mul (measurable_id.pow measurable_const)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with t ht
  have hp := Real.rpow_nonneg (zero_lt_one.trans ht).le (-((1:ℝ)+1))
  change ‖tile t * t^(-((1:ℝ)+1))‖ ≤ t^(-((1:ℝ)+1))
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (tile_mem _).1 hp)]
  exact mul_le_of_le_one_left hp (tile_mem _).2

private lemma integral_hasDeriv_one : IntegrableOn (DF 1) (Ioi (1 : ℝ)) ∧
    HasDerivAt (fun σ : ℝ ↦ ∫ t in Ioi (1:ℝ), F σ t) (∫ t in Ioi (1:ℝ), DF 1 t) 1 := by
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := DF)
    (bound := fun t : ℝ ↦ 4 * t ^ (-(5/4:ℝ))) (s := Ioi (1/2:ℝ)) (Ioi_mem_nhds (by norm_num))
  · exact .of_forall fun σ ↦ (measurable_tile.mul (measurable_id.pow measurable_const)).aestronglyMeasurable
  · exact F_int
  · exact (measurable_tile.mul (Real.measurable_log.mul (measurable_id.pow measurable_const))).neg.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with t ht σ hσ
    change 1 < t at ht
    have hp : 0 < t := zero_lt_one.trans ht
    have hl := Real.log_nonneg ht.le
    have hpow := Real.rpow_nonneg hp.le (-(σ+1))
    have hlog := Real.log_le_rpow_div hp.le (show (0:ℝ)<1/4 by norm_num)
    have hshift : t ^ (-(σ+1)) ≤ t ^ (-(3/2:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le ht.le (by change 1/2 < σ at hσ; linarith)
    change ‖-(tile t * (Real.log t * t ^ (-(σ+1))))‖ ≤ 4 * t ^ (-(5/4:ℝ))
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tile_mem _).1 (mul_nonneg hl hpow))]
    calc
      _ ≤ Real.log t * t ^ (-(σ+1)) := mul_le_of_le_one_left (mul_nonneg hl hpow) (tile_mem _).2
      _ ≤ (t^(1/4:ℝ)/(1/4)) * t^(-(3/2:ℝ)) := mul_le_mul hlog hshift hpow (by positivity)
      _ = 4 * t^(-(5/4:ℝ)) := by
        rw [show -(5/4:ℝ) = 1/4 + -(3/2) by ring, Real.rpow_add hp]; ring
  · exact (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5/4:ℝ) < -1) zero_lt_one).const_mul 4
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with t ht σ _
    change 1 < t at ht
    have hd := (HasDerivAt.const_rpow (zero_lt_one.trans ht) ((hasDerivAt_id σ).add_const 1).neg).const_mul (tile t)
    convert hd using 1 <;> simp [F,DF] <;> ring


def kernel (t : ℝ) := (1 - Real.log t) / t^2

private lemma F_add_DF {t : ℝ} (ht : 0 < t) : F 1 t + DF 1 t = tile t * kernel t := by
  simp only [F, DF, kernel, show -((1:ℝ)+1) = -(2:ℝ) by norm_num, Real.rpow_neg ht.le,
    Real.rpow_two]
  ring

lemma tile_kernel_integrable : IntegrableOn (fun t ↦ tile t * kernel t) (Ioi (1 : ℝ)) := by
  apply (F_int.add integral_hasDeriv_one.1).congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with t ht
  exact F_add_DF (zero_lt_one.trans ht)


theorem beta_deriv_one_integral : (deriv chi4.LFunction 1).re =
    ∫ t in Ioi (1:ℝ), tile t * kernel t := by
  have h := (hasDerivAt_id (1:ℝ)).mul integral_hasDeriv_one.2
  have he : (fun σ : ℝ ↦ (chi4.LFunction (σ:ℂ)).re) =ᶠ[𝓝 1]
      fun σ ↦ σ * ∫ t in Ioi (1:ℝ), F σ t := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0:ℝ)<1)] with σ hσ using beta_integral hσ
  have h' := ((DirichletCharacter.differentiable_LFunction chi4_ne_one) (1:ℂ)).hasDerivAt.real_of_complex
  have h'' := h.congr_of_eventuallyEq he
  have hderiv := h'.unique h''
  simp only [id_eq,one_mul] at hderiv
  rw [hderiv, ← integral_add F_int integral_hasDeriv_one.1]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact F_add_DF (zero_lt_one.trans ht)

end Fujii.BetaMassCalc
