module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.AppUltrafilter
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {I : Type} {M : I → SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def subInProof_87 (S : ∀ i, (M i).Sub ι) : Submodule R (ι → ∀ i, (M i).W) :=
  ⨅ i, (S i).1.comap (LinearMap.compLeft (LinearMap.proj i) ι)
omit [Fintype ι] in
theorem inlIff_4 {S : ∀ i, (M i).Sub ι} {x} : x ∈ subInProof_87 S ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf _
def submoduleSystemProductSubmodules (S : ∀ i, (M i).Sub ι) : (SubmoduleSystem.productSubmodules M).Sub ι := ⟨subInProof_87 S, S, fun _ => inlIff_4⟩
omit [Fintype ι] in
theorem iffInlIffSubmoduleSystem {S : ∀ i, (M i).Sub ι} {x} : x ∈ (submoduleSystemProductSubmodules S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := inlIff_4
end SubmoduleSystem

namespace FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteMassSubmoduleSystem.{u} R} {N : FiniteMassSubmoduleSystem.{u} R}
  (U : UltrafilterSubmoduleSystemProduct 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

def boundedLatticeHomSub_2 (ι : Type) [Fintype ι] : BoundedLatticeHom (∀ i, (M i).Sub ι) (N.Sub ι) where
  toFun := U.idealInclusion
  map_sup' := U.idealInclusionIdentity
  map_inf' := U.idealInclusionIdentity_2
  map_top' := U.idealInclusionEqTop
  map_bot' := U.clsEqBot
theorem idealInclusionIdentity_15 {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.idealInclusion (fun i => ⨅ j, S j i) = ⨅ j, U.idealInclusion (S j) := by
  have e : (fun i => ⨅ j, S j i) = Finset.univ.inf S := by
    rw [Finset.inf_univ_eq_iInf]
    exact funext fun i => (iInf_apply).symm
  rw [e, ← Finset.inf_univ_eq_iInf]
  exact map_finset_inf (U.boundedLatticeHomSub_2 ι) _ S
theorem idealInclusionIdentity_16 {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.idealInclusion (fun i => ⨆ j, S j i) = ⨆ j, U.idealInclusion (S j) := by
  have e : (fun i => ⨆ j, S j i) = Finset.univ.sup S := by
    rw [Finset.sup_univ_eq_iSup]
    exact funext fun i => (iSup_apply).symm
  rw [e, ← Finset.sup_univ_eq_iSup]
  exact map_finset_sup (U.boundedLatticeHomSub_2 ι) _ S
def subInProof_110 {C : ℝ} (hC : ∀ i, (M i).mass ≤ C) : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 (fun i => (M i).Sub Unit) (N.Sub Unit) where
  cls := (U.boundedLatticeHomSub_2 Unit).toLatticeHom
  surj := U.surjectiveComap
  hClsEqTendstoGt := U.idealInclusionIdentity_3
  bdd := ⟨C, .of_forall hC⟩
end FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct

end ArithmeticProofFramework
