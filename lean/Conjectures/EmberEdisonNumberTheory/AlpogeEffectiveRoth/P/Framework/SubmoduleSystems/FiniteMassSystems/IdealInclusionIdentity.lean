module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.AppUltrafilter
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.FiniteMassSubmoduleSystemLaxHom

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework.UltrafilterLeNhdsLimTheory
universe u
open FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → FiniteMassSubmoduleSystem.{u} R} {N N' : FiniteMassSubmoduleSystem.{u} R}
  (U : UltrafilterSubmoduleSystemProduct 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem idealInclusionBound_5 (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') {φ : ∀ i, (M i).toSubmoduleSystem.Hom (M' i).toSubmoduleSystem}
    (h : ∀ᶠ i in (𝒰 : Filter I), SubAppCondition (φ i)) {S T : ∀ i, (M i).Sub ι} (l : U.idealInclusion S ≤ U.idealInclusion T) :
    U'.idealInclusion (fun i => (φ i).app ι (S i)) ≤ U'.idealInclusion fun i => (φ i).app ι (T i) :=
  (U'.subInProof_35 ι).clsIffTendsto.2 <| ((U.subInProof_35 ι).clsIffTendsto.1 l).congr' <|
    h.mono fun i hi => (hi.relInProof_7 (S i) (T i)).symm

theorem idealInclusionIdentity_19 (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') {φ : ∀ i, (M i).toSubmoduleSystem.Hom (M' i).toSubmoduleSystem}
    (h : ∀ᶠ i in (𝒰 : Filter I), SubAppCondition (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.idealInclusion S = U.idealInclusion T) :
    U'.idealInclusion (fun i => (φ i).app ι (S i)) = U'.idealInclusion fun i => (φ i).app ι (T i) :=
  le_antisymm (idealInclusionBound_5 U U' h e.le) (idealInclusionBound_5 U U' h e.ge)

end ArithmeticProofFramework.UltrafilterLeNhdsLimTheory
