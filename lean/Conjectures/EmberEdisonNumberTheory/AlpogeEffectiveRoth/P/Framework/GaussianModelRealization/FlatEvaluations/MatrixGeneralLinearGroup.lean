module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.SelfSumOfIsEmpty
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.UniformSampleSplitting
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.GramRead
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.TagKroneckerMap

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {I I' : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {j : ℕ}

theorem singleIdentity_16 (hx : x.IsFinitelySupportedFiltration) : RenamingCondition_2 x (singleIdentity_5 x) := FlatRecTheory.singleIdentity_16 hx
theorem eInclusion {E : Finset ℝ} (h : RenamingCondition_2 x E) : singleIdentity_5 x ⊆ E := FlatRecTheory.eInclusion h
theorem aevalIff_13 : (cMFieldProperties_2 I j PartitionPath.zero).MvPolynomialLenData := FlatRecTheory.aevalIff_13
theorem eqvEvalIff (hx : x.IsFinitelySupportedFiltration) {y : ℝ} (hy : 0 ≤ y) : (cMFieldProperties_2 I j (aevalIffEvalIff x y)).Eqv ((cMFieldProperties_2 I j x).evalIff y) :=
  FlatRecTheory.eqvEvalIff hx hy
theorem eqvInProof_12 : (cMFieldProperties_2 I j x).matrixGeneralLinearGroup.Eqv (cMFieldProperties_2 I j x) := FlatRecTheory.eqvInProof_12
theorem tendstoGtAtTop_12 (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : Tendsto (fun j => (cMFieldProperties_2 I j x).idealMembership) atTop (𝓝 0) :=
  FlatRecTheory.tendstoGtAtTop_12 I x
theorem atTopLeB (F : Flat) {x y : PartitionPath BinaryIndex} (hx : TagCondition I x) (hy : TagCondition I y) {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (evalEqZero s (cMFieldProperties_2 I j y) (cMFieldProperties_2 I j x)).ex F s ≤ B := FlatRecTheory.atTopLeB F hx hy hs

theorem atTopInProof_2 (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, TagCondition I (b k).c.1 ∧ TagCondition I' (b k).c.2) (ha : ∀ i, TagCondition I (a i).c.1 ∧ TagCondition I' (a i).c.2) {η : ℝ}
    (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (adjoinIdentity 1 (fun k => (cMFieldProperties_2 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (cMFieldProperties_2 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (adjoinIdentity 1 (fun k => ((cMFieldProperties_2 I j (b k).c.1).mul (cMFieldProperties_2 I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((cMFieldProperties_2 I j (a i).c.1).mul (cMFieldProperties_2 I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := FlatRecTheory.atTopInProof_2 F hd b a m hb ha hη

theorem existsUltrafilterOfLe (F : Flat) : ∃ r, TagMatrixCondition_4 F r ∧ r.LocSubmoduleCondition_2 := FlatRecTheory.existsUltrafilterOfLe F

theorem TagMatrixCondition_4.matrixGeneralLinearGroup {F F' : Flat} (hm : ExpMulCondition F F') {r} (h : TagMatrixCondition_4 F r) : TagMatrixCondition_4 F' r.matrixGeneralLinearGroup :=
  FlatRecTheory.tagTranspose_3 hm h

end ArithmeticProofFramework.FlatRealization
