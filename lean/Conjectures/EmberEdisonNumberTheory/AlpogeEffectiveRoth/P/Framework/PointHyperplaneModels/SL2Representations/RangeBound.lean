module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.SubBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.ExistsStab
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.RangeConditionGt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointFlagTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

section CoprimeCardCondition
omit [CharP K p] [IsAlgClosed K]
theorem zModEqOnePoint : onePointEmbedding (K := K) p (0 : ZMod p) = (0 : K) := congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
theorem evalIdentity_34 : onePointEmbedding (K := K) p (1 : ZMod p) = (1 : K) := congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
theorem onePointIdentity_4 : onePointEmbedding (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
def rangeBound : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}

theorem onePointIdentity : (rangeBound p).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨(0 : ZMod p), (1 : ZMod p), _, by simp, OnePoint.coe_ne_infty _,
    OnePoint.coe_ne_infty _, by unfold rangeBound; congr⟩

open Classical in
theorem rangeBound_61 : (rangeBound p).map (onePointEmbedding (K := K) p) =
    {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
  ext v
  simp only [rangeBound, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    zModEqOnePoint, evalIdentity_34, onePointIdentity_4, eq_comm]
end CoprimeCardCondition

theorem stepEqOnePoint {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L) (ha : OnePointCondition_2 p L) (j : ℕ) :
    ∃ S : SpecialLinearGroupSubalgebraEndOne M, (∀ y, OnePointInftyCondition L y → ∀ a, S.DerivationIntermediateFieldCondition (y.step a)) ∧
      (∀ i : ℤ, S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank i).subInProof_3 (S.u 1) = (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 i = (L OnePoint.infty).step (-(i / p ^ j)) := by
  have pos : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have finiteIndexInProof_14 : L2Filtration.IsOpposite (L (0 : K)) (L OnePoint.infty) :=
    zModEqOnePoint (K := K) p ▸ hL.topInProof (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁ : L2Filtration.IsOpposite (L (1 : K)) (L OnePoint.infty) :=
    evalIdentity_34 (K := K) p ▸ hL.topInProof (1 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₂ : L2Filtration.IsOpposite (L (1 : K)) (L (0 : K)) :=
    evalIdentity_34 (K := K) p ▸ zModEqOnePoint (K := K) p ▸ hL.topInProof (1 : ZMod p) (0 : ZMod p) (by simp)
  have a₀ : ∀ a, (L (0 : K)).rankMeasure {a} = 0 := zModEqOnePoint (K := K) p ▸ ha (0 : ZMod p)
  have a₁ : ∀ a, (L (1 : K)).rankMeasure {a} = 0 := evalIdentity_34 (K := K) p ▸ ha (1 : ZMod p)
  obtain ⟨G, ge, lt, adjoinLeSubmodule⟩ := existsStepStab finiteIndexInProof_14 (inv_pos.2 pos)
  simp only [← div_eq_mul_inv, a₀, forall_const] at ge lt
  have ge' : ∀ i : ℤ, G.oneLeFinrank (-i) = (L (0 : K)).step (-(i / p ^ j)) := fun i => by rw [ge, Int.cast_neg, neg_div]
  let P : ℤ → OneCoordSub M := fun i => (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := fun i i' h => (L (1 : K)).anti (div_le_div_of_nonneg_right (Int.cast_le.2 h) pos.le)
  obtain ⟨k₁, k₂⟩ := subBound_24 G P anti fun n i => by
    simpa only [P, Int.cast_sub, Int.cast_natCast, sub_div] using
      hL.stepBoundInProof_2 p ha j G (fun i => ⟨ge i, lt i⟩) n (i / p ^ j)
  obtain ⟨S, rfl, flag, intermediateFieldAlgebraicNumbers⟩ := existsStab G P anti (fun i => lt i ▸ o₁.isComplLinearMap (a₁ _))
    (fun i => ge' i ▸ o₂.isComplLinearMap (a₁ _)) k₁ k₂
  obtain ⟨S, rfl⟩ := S.stepLePow
  refine ⟨S, fun y hy a => intermediateFieldAlgebraicNumbers _ (adjoinLeSubmodule _ (hy.2.1 a)) (fun i => ?_) fun i => ?_, ge, flag, lt⟩
  · rw [lt]
    exact (o₁.sEqStep_2 _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge']
    exact (o₂.sEqStep_2 _).1 (hy.1 a).symm _ (a₁ _)

theorem distLeMul_57 {L : Type*} [CompleteRankLattice L] {x w : L2Filtration L} {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) : dist (Q⁻¹ • w) x ≤ 1 / 2 * √(totalRank L) / Q := by
  have pos : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a => by
    rw [L2Filtration.stepBoundInProof (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  rw [mul_div_right_comm]
  refine L2Filtration.distLeMul_4 (by positivity) (fun a => ?_) fun a => ?_
  · rw [step, L2Filtration.natAbsEqStep]
    refine x.anti ?_
    rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    exact Int.le_ceil _
  · rw [L2Filtration.natAbsEqStep, step]
    refine x.anti ?_
    rw [div_le_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    linarith [Int.ceil_lt_add_one (a * Q - 1 / 2 - 1 / 2)]

omit [IsAlgClosed K] in
theorem stepInProof_13 (S : SubalgebraEndUZeroStabData M) (a : ℝ) : S.DerivationIntermediateFieldCondition ((0 : OneCoordFiltration M).step a) := by
  rw [L2Filtration.stepEqBot]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  · exact ⟨fun _ => (SubmoduleSystem.Sub.subEqBot_5 _).le, fun _ => ⟨(SubmoduleSystem.Sub.subEqBot_5 _).le, (SubmoduleSystem.Sub.subEqBot_5 _).le⟩⟩

theorem rangeBoundIdentity_8 (S : SpecialLinearGroupSubalgebraEndOne M) (s : OnePoint (ZMod p)) :
    frobeniusLimit p ((rangeBound p).map (onePointEmbedding p)) S.isWeightedHomogeneousIffFilter (onePointEmbedding p s) = S.isWeightedHomogeneousIffFilter (onePointEmbedding p s) := by
  obtain ⟨completionIdentity, line⟩ := cardInProof_21 (rangeBound p) 1 (by norm_num [onePointIdentity]) le_rfl
  have one : onePointZMod_10 (rangeBound p) 1 = 1 := NNReal.eq (by rw [completionIdentity, onePointIdentity]; norm_num)
  have := S.rangeConditionGt p (rangeBound p) (fun _ => 0) (fun _ _ => stepInProof_13 _) (fun _ => 1) (fun _ => 1) (fun _ _ => rfl) s
  rw [show onePointZMod_7 _ _ = 1 from one, show onePointZMod_14 _ _ = id from line (one_pos.trans_eq one.symm), valueEqZero_45] at this
  simpa using this

theorem rangeBoundEqPow (S : SpecialLinearGroupSubalgebraEndOne M) (j : ℕ) (s : OnePoint (ZMod p)) :
    frobeniusLimit p ((rangeBound p).map (onePointEmbedding p)) (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.isWeightedHomogeneousIffFilter v) (onePointEmbedding p s) =
      ((p : ℝ≥0) ^ j)⁻¹ • S.isWeightedHomogeneousIffFilter (onePointEmbedding p s) := by
  have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := powIdentity_16 p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.isWeightedHomogeneousIffFilter v) (onePointEmbedding p s) (rangeBound p) j
  simp only [(inftyMapPow p j s).1, smul_smul, mul_inv_cancel₀ ne, one_smul] at this
  rw [← rangeBoundIdentity_8 p S s, this, smul_smul, inv_mul_cancel₀ ne, one_smul]

theorem stepLePow {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L) (ha : OnePointCondition_2 p L) (j : ℕ) :
    ∃ S : SpecialLinearGroupSubalgebraEndOne M, (∀ y, OnePointInftyCondition L y → ∀ a, S.DerivationIntermediateFieldCondition (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.isWeightedHomogeneousIffFilter (onePointEmbedding p s)) (L (onePointEmbedding p s)) ≤ 3 / 2 * √M.mass / p ^ j := by
  obtain ⟨S, intermediateFieldAlgebraicNumbers, f₀, f₁, f₂⟩ := stepEqOnePoint p hL ha j
  have pos : (0 : ℝ≥0) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have isOpenMemTarget : ∀ v ∈ (rangeBound p).map (onePointEmbedding (K := K) p),
      dist (((p : ℝ≥0) ^ j)⁻¹ • S.isWeightedHomogeneousIffFilter v) (L v) ≤ 1 / 2 * √M.mass / p ^ j := fun v hvImpl => by
    refine (distLeMul_57 pos fun a => ?_).trans_eq (by simp [FiniteMassSubmoduleSystem.matrixEqRange])
    simp only [rangeBound_61, Finset.mem_insert, Finset.mem_singleton] at hvImpl
    push_cast
    rcases hvImpl with rfl | rfl | rfl
    · rw [S.valuationIdentity_37, SubalgebraEndIdemSupportIdentityData_2.valuationEqSub, f₀]
    · rw [S.stepEqSub_4, f₁]
    · rw [S.onePointIdentity_13, SubalgebraEndIdemSupportIdentityData_2.stepEqSub, f₂, Int.cast_neg, neg_div, neg_neg]
  refine ⟨S, intermediateFieldAlgebraicNumbers, fun s => ?_⟩
  rw [← rangeBoundEqPow, ← hL.placeInProof s, ← rangeBound_61 p]
  refine (distBound_8 p _ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ isOpenMemTarget).trans_eq ?_)
  rw [Finset.card_map, onePointIdentity, nsmul_eq_mul]
  push_cast
  ring
end ArithmeticProofFramework.ResidueGeometry.OnePointFlagTheory
