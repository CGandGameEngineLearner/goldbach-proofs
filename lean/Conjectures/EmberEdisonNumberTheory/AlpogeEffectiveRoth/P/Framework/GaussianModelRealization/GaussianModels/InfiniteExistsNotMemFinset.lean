module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.GramRead
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.SubSumMatrixCases
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.AevalIff2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}

open TagReadTheory in
theorem singleIdentityHcolsMatrix (h : MatrixMoveTagData r) {ρ : PreorderSubMonotoneTagData r} (m : AevalIffStepReadTagData ρ) {I I' : Finset BinaryIndex} (hd : Disjoint I I')
    (w : MatrixTagMatrixData r I I') {ι κ : Type} [Fintype ι] [Fintype κ] (S : m.W.N.Sub ι) (T : m.W.N.Sub κ)
    (hS : SubSumMatrixCases (stepSubspacesOn PartitionPath.IsNonnegativeFiltration m.F I) ι S) (hT : SubSumMatrixCases (stepSubspacesOn PartitionPath.IsNonnegativeFiltration m.F I') κ T) :
    FiniteMassSubmoduleSystem.rank (M := m.W.N) (S.rectProd T) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T := by
  obtain ⟨ρ'⟩ := w.r.hcolsMatrix
  obtain ⟨W⟩ : Nonempty (AddMonoidAlgebraCondition ρ' (w.A.pc PartitionPath.zero, w.B.pc PartitionPath.zero) (w.A.pr PartitionPath.zero, w.B.pr PartitionPath.zero)) :=
    primeLeIcc _ _ _ le_sup_right (by rw [ρ'.M.relIdentity, ρ'.relEqENNReal_3]; exact ENNReal.ofReal_ne_top)
  have L := integralIdentityIdentity_2 ρ ρ'
  obtain ⟨S', eSImpl, _, _, U, hU, dualInProof_2⟩ := existsSubReadCondition_2 W m h hS
  obtain ⟨T', eT, _, _, U', hU', submoduleInProof_51⟩ := existsSubReadCondition W m h hT
  exact (L.relIdentity_11 (L.singleIdentity_2 eSImpl eT)).trans ((singleIdentityEqFinrank W hU hU' dualInProof_2 submoduleInProof_51).trans
    (congrArg₂ (· * ·) (L.relIdentity_11 eSImpl).symm (L.relIdentity_11 eT).symm))

theorem infiniteExistsNotMemFinset (h : MatrixMoveTagData r) {ρ : PreorderSubMonotoneTagData r} (m : AevalIffStepReadTagData ρ)
    (w : ∀ I I', Disjoint I I' → Nonempty (MatrixTagMatrixData r I I')) : IndependentRanksMultiply PartitionPath.IsNonnegativeFiltration m.F :=
  fun I I' hd _ _ _ _ S T hS hT => (w I I' hd).elim fun w =>
    singleIdentitySub _ _ (fun S T hS hT => singleIdentityHcolsMatrix h m hd w S T hS hT) S T hS hT

end ArithmeticProofFramework.FlatRealization
