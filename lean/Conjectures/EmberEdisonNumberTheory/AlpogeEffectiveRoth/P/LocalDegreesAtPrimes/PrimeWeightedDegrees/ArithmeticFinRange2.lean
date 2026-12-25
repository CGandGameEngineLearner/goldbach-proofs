import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.ErrBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop4
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.PadicValIntBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Range
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.PrimesIsCoprimeCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.AevalIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.FromColsHS
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Row
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.HpSumLeSum2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.ArithmeticDataShare2

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds
open ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace DegSubSummableDegData
open ArithmeticProofFramework.ArakelovDegree
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)
theorem _root_.ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.massFin {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (gam :
    d.LogDegCondition C₀)
    (hC : 16 * C₀ + 416 ≤ C) : d.IsCoprimeMassCondition C := by
  intro k E p hp
  exact ⟨ArithmeticGaussianGeometry.massInProof E.toData E.fin (ResTrivTheory.zModNeZero_3 ℚ hp),
      ResTrivTheory.errBound d E h₀ gam hC hp⟩


theorem _root_.ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.arithmeticMassFin {C : ℝ} (hC : 16 * 90 + 416 ≤
    C) : d.IsCoprimeMassCondition C :=
  ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.massFin d (h₀ := by norm_num)
      (gam := ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.eNNRealToRealNonneg d
      (le_refl (90 : ℝ))) hC


theorem _root_.ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.finInProof_7 {C₀ C : ℝ} (hC₀ :
    d.LogDegCondition C₀)
    (hC : C₀ + 96 ≤ C) : d.PrimesLogCondition_3 C := by
  intro k E h₀
  exact ⟨PadicValIntPureTheory.rangeInProof_2 E, PadicValIntPureTheory.rangeNonneg_2 E, PadicValIntPureTheory.rangeLeLog d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => PadicValIntPureTheory.padicValIntBound_2 d E ℓ h₀ hu hoff fin hz⟩


theorem _root_.ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.arithmeticFin {C : ℝ} (hC : 90 + 96 ≤
    C) : d.PrimesLogCondition_3 C :=
  ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.finInProof_7 d (hC₀ :=
      ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.eNNRealToRealNonneg d
      (le_refl (90 : ℝ))) hC


theorem _root_.ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.finRangeInProof {C₁ C₂ C₃ C : ℝ} (star :
    d.PrimesIsCoprimeCondition C₁)
    (hC₁ : 0 ≤ C₁) (gam : d.LogCondition_6 C₂) (hC₂ : 0 ≤ C₂) (hValuePos_31 : 0 ≤ C₃)
    (sectionsInProof_2 : ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.IsFiniteStepGenerated z → BinaryForms.IsIntegerStepWithin z R → 1 ≤ |x| →
      d.rationalMapDegreeDefect (ArithmeticGaussianGeometry.subInProof_37 z R) (matrixInProof_110 x R) ≤ z.firstMoment * Real.log |(x : ℝ)| + C₃ * R ^ 2 *
          Real.log (2 * R)) (hC : C₁ + 8 * C₂ + 2 * C₃ + 329 ≤ C) : d.SupportMonomialDataCondition C := by
  intro a b c E R₀ R₁ ν ha hab add isRelPrimeBind hR₀ hR₁
    fin range mvPolynomialIffEval off
  have h : FromColsSubTheory.SubIffFamCondition a b c E R₀ R₁ ν := ⟨ha, hab, add, isRelPrimeBind, hR₀, hR₁, fin, range, mvPolynomialIffEval, off⟩
  have dEqAdd := h.dEqAdd
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2
                                                 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have towerImpl := sectionsInProof_2 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at towerImpl
  have above := h.aevalEqZero_3 d star
  have below := h.finitePlaceEqFinrank d towerImpl
  have sections := gam h.aevalIdentity_8 ν (2 * E.sumR) (by rw [h.aevalIdentityEqMul]; omega)
  simp only [FromColsSubTheory.SubIffFamCondition.aevalIdentity_8, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.degSupp ν (h.aevalIdentity_8.sections (2 * E.sumR)) at sections
  have m₁ := FromColsSubTheory.logBound_25 (m := 2 * E.sumR + 2 * R₁) (n := E.sumR) (by omega) (by nlinarith)
  have m₂ := FromColsSubTheory.logBound_25 (m := 4 * R₀ + 3) (n := E.sumR) (by omega) (by nlinarith)
  have m₃ := FromColsSubTheory.logBound_25 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.sumR + 2 * R₁)) (n := E.sumR)
      (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : R₀ ≤ E.sumR)
  have n₁ : (R₁ : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : R₁ ≤ E.sumR)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.sumR : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have expIdentity : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * lamBinEntropy (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := valueNonneg_22 (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left expIdentity hC₁
  have e₆ := mul_le_mul_of_nonneg_left expIdentity hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith


theorem _root_.ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.arithmeticFinRange {C : ℝ} (hC : 200 + 8 * 90
    + 2 * 160 + 329 ≤ C) :
    d.SupportMonomialDataCondition C :=
  ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.finRangeInProof d (star :=
      ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.mulLeMulOfNonnegRightMulNonneg d
      (le_refl (200 :
          ℝ))) (hC₁ := by norm_num) (gam := ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.logBound_58 d
                                        (le_refl (90 : ℝ)))
      (hC₂ := by norm_num) (hValuePos_31 := by norm_num)
    (sectionsInProof_2 := fun _ _ _ hfin hz hx => FromColsCardSumTheory.oneLeLog_4 d hfin hz hx) hC

end DegSubSummableDegData
end ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds
