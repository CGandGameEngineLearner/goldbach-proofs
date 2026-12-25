module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.AckMembershipIdentity

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SizedPrimeCondition

variable {F F' : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}

theorem aevalIffIdentity_3 (x : PartitionPath BinaryIndex) : aevalIffEvalIff x 0 = PartitionPath.zero := ite_eq_left le_rfl

theorem powIdentity_319 (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : valuationBound_22 I x ^ 2 = PartitionPath.entropyProfilePairing I x x :=
  Real.sq_sqrt (valueNonneg_53 I x)

theorem aevalIffNegZero (h : TagMatrixCondition_4 F r) (hx : TagCondition I x)
    (one : ∀ y ≥ (0 : ℝ), r.ackMembership ⟨PartitionPath.zero, 0⟩ ⟨aevalIffEvalIff x y, 0⟩ = Real.exp (y ^ 2 * valuationBound_22 I x ^ 2 / 2))
    (two : ∀ y ≥ (0 : ℝ), ∀ β, r.matrixInProof_112 (fun _ : Unit => ⟨PartitionPath.zero, 0⟩)
      (fun o : Bool => if o then ⟨aevalIffEvalIff x y, β⟩ else ⟨PartitionPath.zero, 0⟩) = expMax (y * valuationBound_22 I x) β 0) :
    FlatTendstoElimDistinctUltrafilter F I x where
  one y hy := by
    rw [← one y hy]
    refine (h I (fun _ : Unit => ⟨PartitionPath.zero, 0⟩) (fun _ : Unit => ⟨aevalIffEvalIff x y, 0⟩) 1 (fun _ => aevalIff_10 I)
      fun _ => hx.aevalIffEvalIff y).congr fun j => ?_
    simp only [neg_zero, onePointIdentity_2]
    rw [adjoinIdentityIdentity]
    exact leAntisymmMatrixEq one_pos aevalIff_13 (eqvInProof_2 _)
  two y hy β := by
    rw [← two y hy β]
    refine (h I (fun _ : Unit => ⟨PartitionPath.zero, 0⟩) (fun o : Bool => if o then ⟨aevalIffEvalIff x y, β⟩ else ⟨PartitionPath.zero, 0⟩)
      (fun _ _ => 1) (fun _ => aevalIff_10 I) fun o => ?_).congr fun j => leAntisymmEq one_pos (fun _ => ?_)
        (fun o => ?_) _
    · cases o
      exacts [aevalIff_10 I, hx.aevalIffEvalIff y]
    · rw [neg_zero, onePointIdentity_2]
      exact aevalIff_13
    · cases o
      · change ((cMFieldProperties_2 I j PartitionPath.zero).up 0).MvPolynomialLenData
        rw [onePointIdentity_2]
        exact aevalIff_13
      · exact eqvInProof_2 _

theorem chainGt (h0 : MatrixMoveTagData r) (hx : TagCondition I x) :
    EuclideanSpaceInnerCondition r (fun _ : Bool => aevalIffEvalIff x) (fun _ : Bool => aevalIffEvalIff x) fun _ _ => PartitionPath.entropyProfilePairing I x x :=
  h0.chain I (fun _ => x) (fun _ => hx.1) hx.valueNonnegMatrix

theorem chainGtPowIdentity_2 (h : TagMatrixCondition_4 F r) (h0 : MatrixMoveTagData r) (hx : TagCondition I x) : FlatTendstoElimDistinctUltrafilter F I x := by
  have hf := chainGt h0 hx
  refine aevalIffNegZero h hx (fun y hy => ?_) fun y hy β => ?_
  · rw [hf.ackMembershipEqExp (fun _ => aevalIffIdentity_3 x) (fun _ => aevalIffIdentity_3 x) true hy, powIdentity_319, sub_zero, zero_add]
  · exact hf.matrixEqMul_13 (fun _ => aevalIffIdentity_3 x) (fun _ => aevalIffIdentity_3 x) true hy β 0

theorem chainGtPowIdentity (hm : ExpMulCondition F F') (h : TagMatrixCondition_4 F r) (h0 : MatrixMoveTagData r) (hx : TagCondition I x) : FlatTendstoElimDistinctUltrafilter F' I x := by
  have hf := chainGt h0 hx
  refine aevalIffNegZero (h.matrixGeneralLinearGroup hm) hx (fun y hy => ?_) fun y hy β => ?_
  · rw [ackMembershipIdentity, hf.ackMembershipEqExp_3 (fun _ => aevalIffIdentity_3 x) (fun _ => aevalIffIdentity_3 x) true hy, powIdentity_319, sub_zero, zero_add]
  · refine Eq.trans ?_ (hf.matrixEqMul_16 (fun _ => aevalIffIdentity_3 x) (fun _ => aevalIffIdentity_3 x) true hy β 0)
    refine congrArg NNReal.toReal ((r.tagIdentity _ _ _).trans ?_)
    congr 1
    · funext o
      cases o <;> rfl
    · funext _
      simp [Tag.existsCharZeroIsAlgClosed]

theorem subBound_20 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : gaussianRealReal_2 σ b ≤ 1 - gaussianRealReal_2 σ (-b) := by
  have hmeas : MeasurableSet {z : ℝ | -b ≤ σ * z} := measurableSet_le measurable_const (by fun_prop)
  have hneg : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hsym : gaussianRealReal_2 σ b = (gaussianReal 0 1).real {z | σ * z ≤ -b} := by
    rw [← hneg, map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const), gaussianRealReal_2]
    congr 1
    ext z
    simp
  have hsub : {z | σ * z ≤ -b} ⊆ {z | -b ≤ σ * z}ᶜ ∪ {-b / σ} := fun z hz => by
    by_cases h : -b ≤ σ * z
    · exact Or.inr (eq_div_of_mul_eq hσ.ne' (by rw [mul_comm]; exact le_antisymm hz h))
    · exact Or.inl h
  have hatom : (gaussianReal 0 1).real {-b / σ} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [Measure.real, measure_singleton, ENNReal.toReal_zero]
  calc gaussianRealReal_2 σ b ≤ (gaussianReal 0 1).real ({z | -b ≤ σ * z}ᶜ ∪ {-b / σ}) := hsym ▸ measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real {z | -b ≤ σ * z}ᶜ + (gaussianReal 0 1).real {-b / σ} := measureReal_union_le _ _
    _ = 1 - gaussianRealReal_2 σ (-b) := by rw [probReal_compl_eq_one_sub hmeas, hatom, add_zero, gaussianRealReal_2]

end ArithmeticProofFramework.FlatRealization.SizedPrimeCondition
