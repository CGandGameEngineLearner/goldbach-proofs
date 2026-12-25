module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.HasSumLogMulPadicValInt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace GeometryPlace
variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)

theorem boundedDegreeMvPolynomial_7 (n : v.T.toLatticeSystem.X) : v.b 0 n = 0 := by
  simpa using v.natAbsEqMul 0 0 0 n

theorem distBound_26 (y y' : L2Filtration 𝔏) : dist (v.isUnitIffEval y) (v.isUnitIffEval y') ≤ dist y y' :=
  (v.integralIdentityIdentity y y').1.trans (L2Filtration.distBound_2 v.totalRank_eq_one y y')

theorem subLeDist_20 (y y' z z' : L2Filtration 𝔏) :
    v.b y (v.isUnitIffEval z) - v.b y' (v.isUnitIffEval z') ≤ dist y y' * radius z + radius y' * dist z z' := by
  have integralIdentity : ∀ w, v.integralIdentity (v.isUnitIffEval w) = 0 := fun w => (v.integralIdentityIdentity w w).2.1
  have h₁ := (v.integralIdentityIdentity y y').2.2.2.2 (v.isUnitIffEval z) L2Point.o (integralIdentity z) v.integralIdentityEqZero
  have h₂ := (v.integralIdentityIdentity y' 0).2.2.2.2 (v.isUnitIffEval z) (v.isUnitIffEval z') (integralIdentity z) (integralIdentity z')
  rw [v.valueEqZero_16, v.valueEqZero_16, v.distIdentity_5] at h₁
  rw [v.boundedDegreeMvPolynomial_7, v.boundedDegreeMvPolynomial_7] at h₂
  have e₁ : dist y.shiftByNegFirstMoment y'.shiftByNegFirstMoment * radius z.shiftByNegFirstMoment ≤ dist y y' * radius z :=
    mul_le_mul (L2Filtration.distBound_2 v.totalRank_eq_one y y') (L2Filtration.rBound_2 v.totalRank_eq_one z) (valueNonneg _) dist_nonneg
  have e₂ : dist y'.shiftByNegFirstMoment (0 : L2Filtration 𝔏).shiftByNegFirstMoment * dist (v.isUnitIffEval z) (v.isUnitIffEval z') ≤ radius y' * dist z z' :=
    mul_le_mul (L2Filtration.distBound_2 v.totalRank_eq_one y' 0) (v.distBound_26 z z') dist_nonneg (valueNonneg _)
  linarith [le_of_abs_le h₁, le_of_abs_le h₂]
end GeometryPlace

namespace ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry}

theorem valueEqZero_725 {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.logPadicValInt ℓ u y z = 0 := by
  rw [logPadicValInt, h, Nat.cast_zero, ((A.pl ℓ).integralIdentityIdentity z z).2.2.2.1, GeometryPlace.valueEqZero_16, mul_zero]

theorem hasSumGtMvPolynomial (u : ℤ) (y z : A.M.F) : HasSum (fun ℓ => A.logPadicValInt ℓ u y z) (A.mvPolynomialInProof_4 u y z) := by
  rcases eq_or_ne u 0 with rfl | hu
  · have zero : ∀ ℓ, A.logPadicValInt ℓ 0 y z = 0 := fun ℓ => valueEqZero_725 (padicValInt.zero) y z
    simpa only [mvPolynomialInProof_4, zero, finsum_zero] using hasSum_zero
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  rw [mvPolynomialEqSum_2 hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ =>
    valueEqZero_725 (padicValInt.eq_zero_of_not_dvd fun h => hℓ (fin.mem_toFinset.2 h)) y z

theorem mvPolynomialLeLog_2 (u : ℤ) (y y' z z' : A.M.F) :
    A.mvPolynomialInProof_4 u y z - A.mvPolynomialInProof_4 u y' z' ≤ Real.log |(u : ℝ)| * (dist y y' * radius z + radius y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((hasSumGtMvPolynomial u y z).sub (hasSumGtMvPolynomial u y' z'))
    ((hasSum_log_mul_padicValInt u).mul_right _)
  have h := (A.pl ℓ).subLeDist_20 y y' ((padicValInt ℓ u : ℝ≥0) • z) ((padicValInt ℓ u : ℝ≥0) • z')
  rw [valuationIdentity_3, RadialMetricAction.distIdentity, NNReal.coe_natCast] at h
  rw [logPadicValInt, logPadicValInt, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)

theorem mvPolynomialEqZero_22 (u : ℤ) (z : A.M.F) : A.mvPolynomialInProof_4 u 0 z = 0 := by
  simp only [mvPolynomialInProof_4, logPadicValInt, GeometryPlace.boundedDegreeMvPolynomial_7, mul_zero, finsum_zero]

theorem mvPolynomialLeLog_4 (u : ℤ) (y z : A.M.F) : |A.mvPolynomialInProof_4 u y z| ≤ Real.log |(u : ℝ)| * (radius y * radius z) := by
  have h₁ := mvPolynomialLeLog_2 u y 0 z z
  have h₂ := mvPolynomialLeLog_2 u 0 y z z
  rw [mvPolynomialEqZero_22, dist_self, mul_zero, add_zero] at h₁ h₂
  rw [dist_comm] at h₂
  exact abs_le.2 ⟨by rw [radius]; linarith, by rw [radius]; linarith⟩

theorem mvPolynomialLog_2 {v' u : ℤ} (hvImpl : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.mvPolynomialInProof_4 (v' * u ^ r) y z - A.mvPolynomialInProof_4 u y w| ≤
      Real.log |(v' : ℝ)| * (radius y * radius z) + Real.log |(u : ℝ)| * (radius y * dist w ((r : ℝ≥0) • z)) := by
  have one : ∀ ℓ : Nat.Primes, |A.logPadicValInt ℓ (v' * u ^ r) y z - A.logPadicValInt ℓ u y w| ≤
      Real.log ℓ * padicValInt ℓ v' * (radius y * radius z) +
        Real.log ℓ * padicValInt ℓ u * (radius y * dist w ((r : ℝ≥0) • z)) := fun ℓ => by
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    have val : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + padicValInt ℓ u * r := by
      rw [padicValInt.mul hvImpl (pow_ne_zero r hu), padicValInt, padicValInt, padicValInt, Int.natAbs_pow,
        padicValNat.pow, mul_comm]
    rw [logPadicValInt, logPadicValInt, val]
    generalize padicValInt ℓ v' = α
    generalize padicValInt ℓ u = β
    have isOpenMemTarget : dist (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w) ≤ α * radius z + β * dist w ((r : ℝ≥0) • z) := by
      refine (dist_triangle _ ((β : ℝ≥0) • (r : ℝ≥0) • z) _).trans (le_of_eq ?_)
      rw [RadialMetricAction.distIdentity, ← mul_smul, dist_smul_smul_eq_abs_sub, dist_comm _ w, radius]
      push_cast
      rw [add_sub_cancel_right, Nat.abs_cast]
    have h₁ := (A.pl ℓ).subLeDist_20 y y (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w)
    have h₂ := (A.pl ℓ).subLeDist_20 y y ((β : ℝ≥0) • w) (((α + β * r : ℕ) : ℝ≥0) • z)
    rw [dist_self, zero_mul, zero_add] at h₁ h₂
    rw [dist_comm] at h₂
    have h₃ := mul_le_mul_of_nonneg_left isOpenMemTarget (valueNonneg y)
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (Real.log_natCast_nonneg _)
  have diff := (hasSumGtMvPolynomial (v' * u ^ r) y z).sub (hasSumGtMvPolynomial u y w)
  have bound := ((hasSum_log_mul_padicValInt v').mul_right (radius y * radius z)).add
    ((hasSum_log_mul_padicValInt u).mul_right (radius y * dist w ((r : ℝ≥0) • z)))
  exact abs_le.2 ⟨hasSum_le (fun ℓ => neg_le_of_abs_le (one ℓ)) bound.neg diff,
    hasSum_le (fun ℓ => le_of_abs_le (one ℓ)) diff bound⟩
end ArithmeticGaussianGeometry

end ArithmeticProofFramework
