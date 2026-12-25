module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.MidLeMinIff
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.EvalIff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.Ultralimits.AddMonoidAlgebraCondition
open RadialMetricAction L2Filtration

section Shift
variable {L : Type*} [CompleteRankLattice L] (a : ℝ) (k : ℝ≥0) (y : L2Filtration L)

def shift : ℤ := ⌊(mid a k y).firstMoment⌋

def midNatAbs : L2Filtration L := (mid a k y).shift (-shift a k y : ℤ)

def natAbsShift : L2Filtration L := (sumMemSubmodule_2 a k y).shift (shift a k y)

theorem yIdentity_20 : natAbsShift a k y ⊞₂ midNatAbs a k y = y := by
  rw [natAbsShift, midNatAbs, natAbsIdentity_2, boxMidIdentityEq, natAbsIdentity_2, boxMidIdentityEq, midEqY, natAbsIdentity]
  simp

theorem stepCondition_13 : StepCondition_4 (natAbsShift a k y) (midNatAbs a k y) :=
  (stepCondition_5.natAbsInProof _).stepCondition_7 (stepConditionMid.natAbsInProof _)

variable (hm : ArithmeticProofFramework.totalRank L = 1)
include hm

theorem oneBound_101 : |(midNatAbs a k y).firstMoment| ≤ 1 := by
  rw [midNatAbs, natAbsEqAdd, hm, shift, abs_le]
  push_cast
  constructor <;> linarith [Int.floor_le (mid a k y).firstMoment, Int.lt_floor_add_one (mid a k y).firstMoment]

theorem shiftLeAdd : |(shift a k y : ℝ)| ≤ k + 1 := by
  have mean := abs_le.1 (TransIsBigOCeilLtAddOneTheory.subZeroLattice hm (midInProof (a := a) (k := k) (y := y)) k.coe_nonneg)
  rw [shift, abs_le]
  constructor <;> linarith [Int.floor_le (mid a k y).firstMoment, Int.lt_floor_add_one (mid a k y).firstMoment]

theorem castNegAbsNeg : (midNatAbs a k y).LowStepFtopData (2 * k + 1) :=
  (natAbsInProof_9 midInProof (by simpa only [Int.cast_neg, abs_neg] using shiftLeAdd a k y hm)).mono
    (by linarith)

theorem distBound_120 {v : L2Filtration L} {r : ℝ} (h : v.LowStepFtopData r) :
    ∃ w : L2Filtration L, w.LowStepFtopData (r + (2 * k + 1)) ∧ dist (natAbsShift a k y) w ≤ dist y v :=
  ⟨(sumMemSubmodule_2 a k v).shift (shift a k y), (natAbsInProof_9 (lowStepIdentity h) (shiftLeAdd a k y hm)).mono (by linarith),
    (distIdentity_17 _ _ _).trans_le (distBound_62 y v)⟩

theorem distLeStep_4 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (midNatAbs a k y).shiftByNegFirstMoment (t • ofLatticeElement (y.step j)).shiftByNegFirstMoment ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have logPos : dist (mid a k y) (k • ofLatticeElement (y.step j)) ≤ k * √(val (y.step a) - val (y.step (a + k))) := by
    have root := Real.le_sqrt_of_sq_le (distLeStep_2 (y := y) h₀ h₁)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg] at root
  have one : RadialMetricAction.radius (ofLatticeElement (y.step j)) ≤ 1 :=
    (sq_le_one_iff₀ (valueNonneg _)).1 ((powIdentity_5 _).trans_le ((leTopOrdNonnegLe _).trans_eq hm))
  have mvPolynomialEqLam : dist (k • ofLatticeElement (y.step j)) (t • ofLatticeElement (y.step j)) ≤ |(k : ℝ) - t| :=
    (dist_smul_smul_eq_abs_sub k t _).trans_le (mul_le_of_le_one_right (abs_nonneg _) one)
  rw [midNatAbs, natAbsIdentity_6 hm]
  exact (distBound_2 hm _ _).trans ((dist_triangle _ _ _).trans (add_le_add logPos mvPolynomialEqLam))
end Shift

section OnePointZModCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

private theorem iffCeilLe_3 (c : ℝ) (n : ℤ) : ((⌈c⌉ : ℤ) : ℝ) ≤ n ↔ c ≤ n := by exact_mod_cast Int.ceil_le

theorem supportMonomialMid (h : BinaryForms.IsIntegerStepWithin y ρ) : BinaryForms.IsIntegerStepWithin (mid a k y) k := by
  refine .lowLeRfl (fun c => ?_) midInProof
  have low := iffCeilLe_3 c 0
  have high := iffCeilLe_3 c k
  push_cast at low high
  simp only [midEqStep, NNReal.coe_natCast, low, high]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]

theorem supportMonomial_10 (h : BinaryForms.IsIntegerStepWithin y ρ) : BinaryForms.IsIntegerStepWithin (sumMemSubmodule_2 a k y) (ρ + k) := by
  refine .lowLeRfl (fun c => ?_) ((lowStepIdentity h.existsComputableEffectiveCase).mono (by simp))
  simp only [stepIdentity_10, NNReal.coe_natCast, iffCeilLe_3, ← h.1 c]
  rw [h.1 (c + k), Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]

private theorem shiftLeAdd_2 (hm : ArithmeticProofFramework.totalRank (M.Sub Unit) = 1) (y : M.F) : (shift a k y).natAbs ≤ k + 1 := by
  have := shiftLeAdd a k y hm
  rw [← Int.cast_abs, ← Nat.cast_natAbs, NNReal.coe_natCast] at this
  exact_mod_cast this

theorem supportMonomial_26 (hm : ArithmeticProofFramework.totalRank (M.Sub Unit) = 1) (h : BinaryForms.IsIntegerStepWithin y ρ) : BinaryForms.IsIntegerStepWithin (midNatAbs a k y) (2 * k + 1) :=
  ((supportMonomialMid a k h).natAbsInProof _).lamInProof_2 (by have := shiftLeAdd_2 a k hm y; omega)

theorem supportMonomial_24 (hm : ArithmeticProofFramework.totalRank (M.Sub Unit) = 1) (h : BinaryForms.IsIntegerStepWithin y ρ) :
    BinaryForms.IsIntegerStepWithin (natAbsShift a k y) (ρ + (2 * k + 1)) :=
  ((supportMonomial_10 a k h).natAbsInProof _).lamInProof_2 (by have := shiftLeAdd_2 a k hm y; omega)
end OnePointZModCondition

section HyperbolicUniformPointsCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem subBoundNatAbs (h : S.A.IsFiniteStepGenerated y) : S.A.IsFiniteStepGenerated (midNatAbs a k y) := h.subBound_6 (stepConditionMid.natAbsInProof _)

theorem subBoundNatAbs_2 (h : S.A.IsFiniteStepGenerated y) : S.A.IsFiniteStepGenerated (natAbsShift a k y) := h.subBound_6 (stepCondition_5.natAbsInProof _)

theorem addIdentity_240 (h : BinaryForms.IsIntegerStepWithin y ρ) : S.d.D (natAbsShift a k y) + S.d.D (midNatAbs a k y) = S.d.D y := by
  have hSupportMonomialIdentity_13 := supportMonomial_24 a k (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 S.A) h
  have hSupportMonomialIdentity_14 := supportMonomial_26 a k (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 S.A) h
  obtain ⟨lab, sum⟩ := IndepCondition.iocIdentity_10 hSupportMonomialIdentity_13 hSupportMonomialIdentity_14 (stepCondition_13 _ _ y) S.d.deg
  rw [← lab.stepEqIoc _ S.d.degEqZero S.d.degEqZero_2, ← hSupportMonomialIdentity_13.stepEqIoc _ S.d.degEqZero S.d.degEqZero_2,
    ← hSupportMonomialIdentity_14.stepEqIoc _ S.d.degEqZero S.d.degEqZero_2, yIdentity_20] at sum
  simp only [ArakelovDegree.D, sum, neg_add]

theorem aLtDeg (fin : S.A.IsFiniteStepGenerated y) (h : BinaryForms.IsIntegerStepWithin y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (midNatAbs a k y) := by
  obtain ⟨j, hj, powMemO⟩ := (Finset.Ioc a (a + k)).exists_max_image (fun j : ℤ => S.d.deg (y.step j))
    ⟨a + k, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
  refine ⟨j, (Finset.mem_Ioc.1 hj).1, (Finset.mem_Ioc.1 hj).2, ?_⟩
  have flat : S.d.D ((k : ℝ≥0) • ofLatticeElement (y.step j)) = k * -S.d.deg (y.step j) := by
    rw [← S.d.degIdentity, ← NNReal.coe_natCast, ← S.d.natAbsEqMul_2 _ 0, natAbsEqX]
  rw [← flat, midNatAbs, TransIsBigOCeilLtAddOneTheory.natAbsIdentity_5]
  refine neg_le_neg (integral_mono (S.d.integrableGtDeg (fin.subBound_6 stepConditionMid))
    (S.d.integrableGtDeg ((ArithmeticGaussianGeometry.IsFiniteStepGenerated.adjoinEqTop (fin.2 _)).smul _)) fun c => ?_)
  simp only [midEqStep, stepEqBot_9, NNReal.coe_natCast]
  split_ifs with c₀ c₁
  · exact le_rfl
  · rw [h.1 (a + c), Int.ceil_intCast_add]
    refine powMemO _ (Finset.mem_Ioc.2 ⟨?_, ?_⟩)
    · linarith [Int.ceil_pos.2 (not_le.1 c₀)]
    · linarith [Int.ceil_le.2 (show c ≤ (k : ℤ) by exact_mod_cast c₁)]
  · exact le_rfl
end HyperbolicUniformPointsCondition

end ArithmeticProofFramework.Ultralimits.AddMonoidAlgebraCondition
