import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.IndependenceAndRenaming.SubgroupEquiv
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.DependsOnRenamingTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

theorem explicitBounds_75 : ExplicitBoundsCondition_28 := by
  intro _ _ _ S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP logHeightInProof_8 => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP logHeightInProof_8
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩

theorem logBoundLtOfLtOfLe (hR : SubalgebraDifferentiableOnCondition.DistConditionMConditionCondition) : SumIdentityCondition := by
  intro A d _ S I Φ a a' μ hΦ ha ha' hμ hByIdentity_2 j
  have c0 : 0 ≤ S.rootAck := S.finrankFinrankPos_2.nonneg
  have matrixInProof_11 : 0 ≤ S.rootAck * (S.dimCondition : ℝ) ^ 2 := by positivity
  have htrImpl : 0 ≤ S.dimCondition_2 := Real.sqrt_nonneg _
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs1 : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  have hLe_89 : √2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m xEqZero ly hD hρ hMaxBound_2 _ _ _
    simp only [pow_zero, one_mul] at hρ hMaxBound_2
    have h1 := hΦ.le y ⟨xEqZero, ly.mono hρ, by linarith⟩
    have h2 : 0 ≤ a' * radius y.shiftByNegFirstMoment := mul_nonneg ha' (valueNonneg _)
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D e m xEqZero ly hD hρ hMaxBound_2 hsym he hm
    have hD0 := d.valueNonneg_4 xEqZero
    have hRStrictBound : ρ ≤ S.dimCondition := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have algebraMapInProof_151 : 2 ^ j * (2 * ρ) ≤ S.dimCondition := by rwa [← mul_assoc, ← pow_succ]
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    rw [pow_succ] at hMaxBound_2
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.rootAck_2 := mul_nonneg (Nat.cast_nonneg j) hByIdentity_2
    have hDD : D + 2 * S.rootAck * (S.dimCondition : ℝ) ^ 2 ≤ S.ackCondition := by nlinarith
    have low : S.NumberFieldLogHeightCondition_3 y := ⟨xEqZero, ly.mono hRStrictBound, by linarith⟩
    obtain ⟨g, hoff, hnorm, hIsSymmEqMatrix⟩ := subgroupEquiv_16 hR S I y e m low hsym he (by linarith)
    have fg : A.IsFiniteStepGenerated (g • y) := xEqZero.valuationStrictBound g
    have logLeNatAbs : BinaryForms.IsIntegerStepWithin (g • y) S.dimCondition := TransIsBigOCeilLtAddOneTheory.mapTopMapBot (ly.mono hRStrictBound) g
    have Dg : d.D (g • y) = d.D y := d.actNatAbsEq g xEqZero
    have hMonoIdentity_8 : S.NumberFieldLogHeightCondition_3 (g • y) := ⟨fg, logLeNatAbs, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low hMonoIdentity_8
    have hi := hΦ.inv g y hoff low
    have mvPolynomialInProof_15 : BinaryForms.IsIntegerStepWithin (y ⊞₂ g • y) (2 * ρ) := by
      rw [two_mul]; exact ly.box (TransIsBigOCeilLtAddOneTheory.mapTopMapBot ly g)
    have prodMulDistribHprod := TransIsBigOCeilLtAddOneTheory.logBound_70 d c0 S.finrankFinrankPos_2.box S.hOneLeDimCondition xEqZero fg (ly.mono
        hRStrictBound) logLeNatAbs
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.rootAck * (S.dimCondition : ℝ) ^ 2) (2 *
        e + S.dimCondition_2)
      (m + S.rootAck_2) (xEqZero.box fg) mvPolynomialInProof_15 (by linarith) algebraMapInProof_151 (by linarith) hIsSymmEqMatrix (by linarith)
      (by linarith)
    have hT : a / √2 ^ (j + 1) * √2 = a / √2 ^ j := by
      rw [pow_succ]; field_simp
    have htle : a / √2 ^ j ≤ a := div_le_self ha (one_le_pow₀ hs1)
    have ht0Impl : 0 ≤ a / √2 ^ j := by positivity
    set t := a / √2 ^ j
    set T := a / √2 ^ (j + 1)
    set s := √2
    set Y := radius y.shiftByNegFirstMoment
    set Z := radius (y ⊞₂ g • y).shiftByNegFirstMoment
    have hY : 0 ≤ Y := valueNonneg _
    have hPowEqLeTrans_3 : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hc : 0 ≤ 4 * e + S.dimCondition_2 := by linarith
    have k2Impl : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.dimCondition_2)) :=
      mul_le_mul_of_nonneg_left hnorm (by linarith)
    have k3 : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * hPowEqLeTrans_3
    have k4 : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLe_89 hY) ha'
    have k5 : t * (4 * e + S.dimCondition_2) ≤ a * (4 * e + S.dimCondition_2) :=
        mul_le_mul_of_nonneg_right htle hc
    have frameInProof_7 : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.dimCondition_2) := by positivity
    nlinarith

end ExplicitBounds.DependsOnRenamingTheory
