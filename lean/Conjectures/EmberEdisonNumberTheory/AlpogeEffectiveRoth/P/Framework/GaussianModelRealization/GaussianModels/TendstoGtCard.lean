module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.GramRead
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.HcolsMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.TagSteps
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.TendstoGtLog

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open MeasureTheory
variable {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ]

theorem integrableOnEqExp (h : MatrixMoveTagData r) {ρ : PreorderSubMonotoneTagData r} (m : AevalIffStepReadTagData ρ) {I : Finset BinaryIndex} (A : InjectiveIdentityMatrixAgreeTagData r I)
    (s : FilteredColumnSystem BinaryIndex σ κ) (hs : s.IsAdmissible (TagCondition I)) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun β => Real.exp (a * β) * FiniteMassSubmoduleSystem.rank (columnSpan s.v fun i => (m.F (s.x i)).step (β - s.β i)))
      Set.univ ∧
    aevalIff_22 r s a = ∫ β, a * Real.exp (a * β) * FiniteMassSubmoduleSystem.rank (columnSpan s.v fun i => (m.F (s.x i)).step (β - s.β i)) := by
  obtain ⟨ρ'⟩ := A.r.hcolsMatrix
  obtain ⟨hi, e⟩ := BotSupEqIntegrableOnExpMulIicTheory.integrableEqExp ρ' (s.v.map (↑)) s.β h hs.1 ha
  simp only [BotSupEqIntegrableOnExpMulIicTheory.stepIdentity_37 m ρ' s.v hs.1]
  refine ⟨integrableOn_univ.2 ((hi.const_mul a⁻¹).congr (.of_forall fun β => ?_)), Eq.trans ?_ e⟩
  · simp only [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  · exact congrArg NNReal.toReal (A.agree _ (fun i => ⟨aevalIffEvalIff (s.x i) a, a * s.β i⟩) _ (fun _ => aevalIff_10 I)
      fun i => (hs.1 i).aevalIffEvalIff a).symm

theorem tendstoGtCard (h : MatrixMoveTagData r) {ρ : PreorderSubMonotoneTagData r} (m : AevalIffStepReadTagData ρ) {I : Finset BinaryIndex} (A : InjectiveIdentityMatrixAgreeTagData r I)
    (s : FilteredColumnSystem BinaryIndex σ κ) (hs : s.IsAdmissible (TagCondition I)) :
    Tendsto (fun L : ℕ => (Fintype.card σ : ℝ) * (L * (Real.log (aevalIff_22 r s (1 / L)) - Real.log (Fintype.card σ))))
      atTop (𝓝 (integratedColumnRank m.F s)) := by
  set f := fun β => FiniteMassSubmoduleSystem.rank (columnSpan s.v fun i => (m.F (s.x i)).step (β - s.β i)) with hf
  have deg : integratedColumnRank m.F s = ∫ β, (f β - if β < 0 then (Fintype.card σ : ℝ) else 0) := by
    rw [integratedColumnRank, dite_eq_left (Finite.of_fintype σ), Subsingleton.elim (Fintype.ofFinite σ) ‹_›]
  have top : FiniteMassSubmoduleSystem.rank (⊤ : m.W.N.Sub σ) = Fintype.card σ := by rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, h.eNNRealLeMetric m, mul_one]
  have anti : Antitone f := fun β β' hβ =>
    FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (iSup_mono fun i => BotSupEqIntegrableOnExpMulIicTheory.scalarColumnImageInclusion _ ((m.F (s.x i)).anti (sub_le_sub_right hβ _)))
  have le : ∀ β, f β ≤ Fintype.card σ := fun β => top ▸ FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le_top
  choose e he using hs.2
  rw [deg]
  refine BotSupEqIntegrableOnExpMulIicTheory.tendstoGtLog_12 anti.measurable (fun _ => FiniteMassSubmoduleSystem.valueNonneg_5 _) le
    (fun a ha => (integrableOnEqExp h m A s hs ha).imp_left integrableOn_univ.1) ?_
  have tail : ∀ j, IntegrableOn (fun β => m.W.N.mass - FiniteMassSubmoduleSystem.rank ((m.F (s.x (e j))).step (β - s.β (e j))))
      (Set.Iio 0) := fun j => by
    have := (BotSupEqIntegrableOnExpMulIicTheory.integrableOnGtStep (m.F (s.x (e j))) (-s.β (e j))).integrable_indicator measurableSet_Iio
    refine (integrable_indicator_iff measurableSet_Iio).1 ((this.comp_sub_right (s.β (e j))).congr
      (.of_forall fun β => ?_))
    simp only [Set.indicator, Set.mem_Iio, sub_lt_iff_lt_add, neg_add_cancel]
    rfl
  refine (integrable_finsetSum univ fun j _ => tail j).mono' (measurable_const.sub anti.measurable).aestronglyMeasurable
    (.of_forall fun β => ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.2 (le β)), ← top]
  exact BotSupEqIntegrableOnExpMulIicTheory.subLeSum_5 s.v _ e he

end ArithmeticProofFramework.FlatRealization
