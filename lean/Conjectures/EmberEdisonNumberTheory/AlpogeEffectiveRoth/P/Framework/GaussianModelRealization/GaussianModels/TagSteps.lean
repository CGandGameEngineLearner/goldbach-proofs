module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.Step

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BotSupEqIntegrableOnExpMulIicTheory
open SubmoduleSystem SubmoduleSystem.Sub

variable {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {I : Finset BinaryIndex} {A : InjectiveIdentityMatrixAgreeTagData r I}
  {ι σ : Type} [Fintype ι] [Fintype σ]

def tagInProof_4 {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
  ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem relIdentity_82 (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData A.r) (v : Matrix σ ι ℚ) {x : ι → PartitionPath BinaryIndex} (hx : ∀ i, TagCondition I (x i))
    (b : ι → ℝ) : ρ'.M.rel ((detNeZero_2 v fun i => step1Impl ρ' (x i) 0 (b i)) ⊔ pow σ (submoduleMatrix_5 ρ')) (pow σ (submoduleMatrix_5 ρ')) =
      ρ.M.rel ((detNeZero_2 v fun i => subInProof_75 ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨PartitionPath.zero, 0⟩))
        (pow σ (ρ.K ⟨PartitionPath.zero, 0⟩)) := by
  let val : Tag {y // TagCondition I y} →o Tag (PartitionPath BinaryIndex) := tagInProof_4 Subtype.val
  let ρ₀ := ρ.pull val val
  let ρ₁ := ρ'.pull (tagInProof_4 fun y : {y // TagCondition I y} => A.pc y) (tagInProof_4 fun y : {y // TagCondition I y} => A.pr y)
  let k₀ : Tag {y // TagCondition I y} := ⟨⟨PartitionPath.zero, aevalIff_10 I⟩, 0⟩
  have steps := univInductionOnGt v fun i => ρ₀.readGt ρ₁ k₀ (fun y => ⟨aevalIffEvalIff (x i) y, (hx i).aevalIffEvalIff y⟩) 0 (b i)
  have := PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.idealIdentity_5 (c := 1) (fun b a m => (A.agree (val ∘ b) (val ∘ a) m (fun k => (b k).c.2)
    fun i => (a i).c.2).trans (one_mul _).symm) steps (basicEmptyGt k₀)
  rw [ENNReal.coe_one, one_mul] at this
  exact this

theorem stepIdentity_37 {ρ : PreorderSubMonotoneTagData r} (m : AevalIffStepReadTagData ρ) (ρ' : PreorderSubMonotoneTagData A.r) (v : Matrix σ ι ℤ) {x : ι → PartitionPath BinaryIndex}
    (hx : ∀ i, TagCondition I (x i)) (β₀ : ι → ℝ) (β : ℝ) :
    FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (m.F (x i)).step (β - β₀ i)) = relCardBound ρ' (v.map (↑)) x β₀ β := by
  have up : ∀ i, subInProof_75 ρ (x i) 0 (β - β₀ i) ≤ ρ.U ⟨PartitionPath.zero, 0⟩ ⊔ ρ.K ⟨PartitionPath.zero, 0⟩ := fun i => by
    simpa only [aevalIffIdentity_3] using zeroMulSubZeroLe ρ ⟨PartitionPath.zero, 0⟩ (aevalIffEvalIff (x i)) 0 (β - β₀ i)
  rw [relCardBound, cardBound_2, relIdentity_82 ρ ρ' _ hx, ← readEqRel_2 m.W le_sup_right v (fun i => traceEqZero_2 ρ _ _ _ _) up]
  simp only [fun i => m.step (x i) (hx i).1]

end ArithmeticProofFramework.FlatRealization.BotSupEqIntegrableOnExpMulIicTheory
