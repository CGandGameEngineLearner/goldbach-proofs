module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.AevalIff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.TagMove
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.MatrixIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.UnivInductionOnGt

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open RadialMetricAction
variable {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}

theorem aevalIff_10 (I : Finset BinaryIndex) : TagCondition I PartitionPath.zero := TagDensLeOneTheory.aevalIff_10 I
theorem TagCondition.aevalIffEvalIff {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : TagCondition I x) (y : ℝ) : TagCondition I (aevalIffEvalIff x y) := TagDensLeOneTheory.unfoldExacts_2 h y
theorem TagCondition.add {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex} (h : TagCondition I x) (h' : TagCondition I' x') : TagCondition (I ∪ I') (x.add x') :=
  TagDensLeOneTheory.negPosSubsetUnionLeft h h'
theorem TagCondition.mono {I J : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : TagCondition I x) (hJImpl : I ⊆ J) : TagCondition J x := TagDensLeOneTheory.elimConditionMonoFinite_2 h hJImpl
theorem TagCondition.move {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : TagCondition I x) {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I) :
    TagCondition I (x.move g) := TagDensLeOneTheory.moveInProof_2 h hg
theorem aevalIffEqX (x : PartitionPath BinaryIndex) : x.add PartitionPath.zero = x ∧ PartitionPath.zero.add x = x := TagDensLeOneTheory.aevalIffIdentity_7 x
theorem unfoldEvalIffEq (x x' : PartitionPath BinaryIndex) (y : ℝ) : aevalIffEvalIff (x.add x') y = (aevalIffEvalIff x y).add (aevalIffEvalIff x' y) := TagDensLeOneTheory.unfoldEvalIffEq x x' y
theorem TagCondition.valueNonnegMatrix {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : TagCondition I x) : PartitionPath.OnCommonChain I x x := TagDensLeOneTheory.leTotalImp h.2
theorem valueNonneg_53 (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : 0 ≤ PartitionPath.entropyProfilePairing I x x :=
  TagDensLeOneTheory.valueNonneg_53 I x

namespace MatrixMoveTagData
variable (h : MatrixMoveTagData r) (ρ : PreorderSubMonotoneTagData r)
include h

private theorem derivativeEqHahnSeries {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (hx : TagCondition I x) :
    EuclideanSpaceInnerCondition r (fun _ : Bool => aevalIffEvalIff x) (fun _ => aevalIffEvalIff x) fun _ _ => PartitionPath.entropyProfilePairing I x x :=
  h.chain I (fun _ => x) (fun _ => hx.1) hx.valueNonnegMatrix

theorem leSupRightAevalIff : Nonempty (AevalIffStepReadTagData ρ) := by
  classical
  obtain ⟨W⟩ := primeLeIcc ρ.M _ _ le_sup_right
    ((TagDensLeOneTheory.relEqOne (h.derivativeEqHahnSeries (aevalIff_10 ∅)) (fun _ => TagDensLeOneTheory.aevalIffIdentity_3 _) (fun _ => TagDensLeOneTheory.aevalIffIdentity_3 _) ρ true).trans_ne
      ENNReal.one_ne_top)
  have stepInProof_4 : ∀ x : PartitionPath BinaryIndex, x.IsNonnegativeFiltration → IsL2Filtration fun b => W.read Unit (subInProof_75 ρ x 0 b) := fun x hx =>
    let ⟨_, on⟩ := hx.1
    TagDensLeOneTheory.readGt_2 (h.derivativeEqHahnSeries ⟨hx, on⟩) (fun _ => TagDensLeOneTheory.aevalIffIdentity_3 _) (fun _ => TagDensLeOneTheory.aevalIffIdentity_3 _) W true
  exact ⟨⟨W, fun x => if hx : x.IsNonnegativeFiltration then .ofIsL2Filtration _ (stepInProof_4 x hx) else 0, fun x hx b => by rw [dite_eq_left hx]⟩⟩

variable {ρ} (m : AevalIffStepReadTagData ρ)

theorem eNNRealLeMetric : m.W.N.mass = 1 :=
  TagDensLeOneTheory.subEqOne_3 (h.derivativeEqHahnSeries (aevalIff_10 ∅)) (fun _ => TagDensLeOneTheory.aevalIffIdentity_3 _) (fun _ => TagDensLeOneTheory.aevalIffIdentity_3 _) m.W true

theorem moveEqStep {σ κ : Type} [Fintype σ] [Fintype κ] (v : Matrix σ κ ℤ) (x : κ → PartitionPath BinaryIndex) (a : κ → ℝ)
    (g : Equiv.Perm (SampleSpace BinaryIndex)) (hx : ∀ i, (x i).IsNonnegativeFiltration) (hg : IsRenaming g) :
    FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (m.F ((x i).move g)).step (a i)) =
      FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (m.F (x i)).step (a i)) := by
  have existsMatrixFull : ∀ i, ((x i).move g).IsNonnegativeFiltration := fun i => by
    obtain ⟨I, on⟩ := (hx i).1
    obtain ⟨J, hg⟩ := hg
    exact ((TagCondition.mono ⟨hx i, on⟩ subset_union_left).move (ElimCondition.renamingInProof hg subset_union_right)).1
  have read : ∀ y : κ → PartitionPath BinaryIndex, (∀ i, (y i).IsNonnegativeFiltration) → FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (m.F (y i)).step (a i)) = _ :=
    fun y hy => by
      simp only [fun i => m.step (y i) (hy i)]
      exact BotSupEqIntegrableOnExpMulIicTheory.readEqRel_2 m.W le_sup_right v (fun i => TagDensLeOneTheory.traceEqZero_2 ρ _ _ _ _)
        fun i => TagDensLeOneTheory.leRflZeroMulLe ρ _ (TagDensLeOneTheory.aevalIffIdentity_3 _) _ _
  rw [read _ existsMatrixFull, read x hx, TagDensLeOneTheory.relIdentity_36 h ρ _ hx a hg]

theorem subEqSubmoduleSystem : HasGaussianChainLaw PartitionPath.IsNonnegativeFiltration m.F := fun I x x' hx hx' one p q s hp hq hs a b => by
  rw [m.step x hx, m.step x' hx']
  exact TagDensLeOneTheory.readReadIdentity (h.chain I (fun j => cond j x' x) (Bool.rec hx hx') one) (fun _ => TagDensLeOneTheory.aevalIffIdentity_3 _)
    (fun _ => TagDensLeOneTheory.aevalIffIdentity_3 _) m.W (j := false) (j' := true) hp hq hs a b

theorem add' (I I' : Finset BinaryIndex) (x x' : PartitionPath BinaryIndex) (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (hI : x.IsFiltrationOn I)
    (hI' : x'.IsFiltrationOn I') (hd : Disjoint I I') : m.F (x.add x') = m.F x ⊞₂ m.F x' := by
  have frame := h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd
  have hz := (TagCondition.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ ^ 2 = PartitionPath.entropyProfilePairing I x x := ⟨_, Real.sq_sqrt (valueNonneg_53 I x)⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ ^ 2 = PartitionPath.entropyProfilePairing I' x' x' := ⟨_, Real.sq_sqrt (valueNonneg_53 I' x')⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν ^ 2 = σ ^ 2 + τ ^ 2 := ⟨_, Real.sq_sqrt (by positivity)⟩
  rw [← hσ, ← hτ] at frame
  have gram := @TagDensLeOneTheory.matrixIdentity_292 _ _ _ _ _ _ _ _ _ _ frame (fun _ => TagDensLeOneTheory.aevalIffIdentity_3 _) (fun _ => TagDensLeOneTheory.aevalIffIdentity_3 _) m.W
  have matrixLog : conePairing (m.F x) (m.F x) = σ ^ 2 :=
    gram (j := 0) (j' := 0) (p := σ) (q := σ) (s := 0) rfl (sq σ).symm (by simp) (m.step x hx) (m.step x hx)
  have hMatrixEqPow_2 : conePairing (m.F x') (m.F x') = τ ^ 2 :=
    gram (j := 1) (j' := 1) (p := τ) (q := τ) (s := 0) rfl (sq τ).symm (by simp) (m.step x' hx') (m.step x' hx')
  have hMatrixIdentity_218 : conePairing (m.F x) (m.F x') = 0 :=
    gram (j := 0) (j' := 1) (p := σ) (q := 0) (s := τ) rfl (mul_zero σ) (by simp) (m.step x hx) (m.step x' hx')
  have xz : conePairing (m.F x) (m.F (x.add x')) = σ ^ 2 :=
    gram (j := 0) (j' := 2) (p := σ) (q := σ) (s := τ) rfl (sq σ).symm rfl (m.step x hx) (m.step _ hz)
  have hMatrixEqPow_3 : conePairing (m.F x') (m.F (x.add x')) = τ ^ 2 :=
    gram (j := 1) (j' := 2) (p := τ) (q := τ) (s := σ) rfl (sq τ).symm (add_comm _ _) (m.step x' hx') (m.step _ hz)
  have zzImpl : conePairing (m.F (x.add x')) (m.F (x.add x')) = σ ^ 2 + τ ^ 2 :=
    gram (j := 2) (j' := 2) (p := ν) (q := ν) (s := 0) hν ((sq ν).symm.trans hν) (by simpa using hν)
      (m.step _ hz) (m.step _ hz)
  have norm : radius (m.F x ⊞₂ m.F x') ^ 2 = σ ^ 2 + τ ^ 2 := by
    rw [powEqMatrix, ← matrixEqPow, ← matrixEqPow, matrixLog, hMatrixEqPow_2, hMatrixIdentity_218, mul_zero, add_zero]
  refine wIdentity ?_ ?_
  · rw [← sq_le_sq₀ (valueNonneg _) (valueNonneg _), norm, ← matrixEqPow, zzImpl]
  · rw [norm, matrixIdentity, xz, matrixIdentity, hMatrixEqPow_3]

end MatrixMoveTagData
end ArithmeticProofFramework.FlatRealization
