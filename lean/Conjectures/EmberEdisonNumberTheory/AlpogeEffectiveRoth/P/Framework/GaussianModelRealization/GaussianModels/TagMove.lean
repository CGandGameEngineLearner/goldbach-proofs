module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.ValueNonneg
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Reindex
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.UnivInductionOnGt

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagDensLeOneTheory
open SubmoduleSystem.Sub

def tagInProof_4 {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem relIdentity_36 {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : MatrixMoveTagData r) (ρ : PreorderSubMonotoneTagData r) {ι σ : Type} [Fintype ι]
    [Fintype σ] (v : Matrix σ ι ℚ) {x : ι → PartitionPath BinaryIndex} (hx : ∀ i, (x i).IsNonnegativeFiltration) (b : ι → ℝ)
    {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : IsRenaming g) :
    ρ.M.rel ((detNeZero_2 v fun i => subInProof_75 ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨PartitionPath.zero, 0⟩))
        (pow σ (ρ.K ⟨PartitionPath.zero, 0⟩)) =
      ρ.M.rel ((detNeZero_2 v fun i => subInProof_75 ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨PartitionPath.zero, 0⟩))
        (pow σ (ρ.K ⟨PartitionPath.zero, 0⟩)) := by
  let val : Tag {y : PartitionPath BinaryIndex // y.IsNonnegativeFiltration} →o Tag (PartitionPath BinaryIndex) := tagInProof_4 Subtype.val
  let existsMatrixFull : Tag {y : PartitionPath BinaryIndex // y.IsNonnegativeFiltration} →o Tag (PartitionPath BinaryIndex) := tagInProof_4 fun y => y.1.move g
  let k₀ : Tag {y : PartitionPath BinaryIndex // y.IsNonnegativeFiltration} := ⟨⟨PartitionPath.zero, (aevalIff_10 ∅).1⟩, 0⟩
  have steps := BotSupEqIntegrableOnExpMulIicTheory.univInductionOnGt v fun i => (ρ.pull val val).readGt (ρ.pull existsMatrixFull existsMatrixFull) k₀
    (fun y => ⟨aevalIffEvalIff (x i) y, unfoldExacts (hx i) y⟩) 0 (b i)
  have statement_eq_proof_type := PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.idealIdentity_5 (c := 1) (fun b a m => (h.move (val ∘ b) (val ∘ a) m g (fun k => (b k).c.2)
    (fun i => (a i).c.2) hg).trans (one_mul _).symm) steps (BotSupEqIntegrableOnExpMulIicTheory.basicEmptyGt k₀)
  rw [ENNReal.coe_one, one_mul] at statement_eq_proof_type
  refine Eq.trans ?_ statement_eq_proof_type
  change _ = ρ.M.rel ((detNeZero_2 v fun i => ρ.aevalEqRange ⟨PartitionPath.zero.move g, 0⟩ (fun y => (aevalIffEvalIff (x i) y).move g) 0 (b i)) ⊔
    pow σ (ρ.K ⟨PartitionPath.zero.move g, 0⟩)) (pow σ (ρ.K ⟨PartitionPath.zero.move g, 0⟩))
  simp only [aevalIffIdentity_2, ← moveIdentity_19]

end ArithmeticProofFramework.FlatRealization.TagDensLeOneTheory
