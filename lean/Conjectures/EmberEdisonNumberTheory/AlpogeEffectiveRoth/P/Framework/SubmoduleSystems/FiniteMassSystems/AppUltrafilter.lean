module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.UltrafilterSubmoduleSystemProduct
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.SymPartialSups
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.SubForallCongrGt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R]
structure UltrafilterSubmoduleSystemProduct {I : Type} (𝒰 : Ultrafilter I) (M : I → FiniteMassSubmoduleSystem.{u} R) (N : FiniteMassSubmoduleSystem.{u} R) where
  hom : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Hom N.toSubmoduleSystem
  surj : ∀ ι [Fintype ι], Function.Surjective (hom.app ι)
  hSubGt : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι) (A : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Sub ι),
    (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → rank (M := N) (hom.app ι A) = ultralimit 𝒰 fun i => rank (S i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), (M i).mass ≤ C
theorem existsLimUniv {I : Type} (𝒰 : Ultrafilter I) (M : I → FiniteMassSubmoduleSystem.{u} R) (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), (M i).mass ≤ C) : ∃ N, Nonempty (UltrafilterSubmoduleSystemProduct 𝒰 M N) := by
  obtain ⟨N, φ, hs, lim⟩ := UltrafilterLeNhdsLimTheory.surjectiveEqRel 𝒰 (fun i => (M i).toMeasuredSubmoduleSystem)
    ⟨fun _ => Set.univ, fun _ => univ_mem, fun i _ => (M i).complete⟩
  have hSubInProof_7 : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι),
      Tendsto (fun i => (M i).rel (S i) ⊥) 𝒰 (𝓝 (N.rel (φ.app ι (SubmoduleSystem.productSubmodulesSub S)) ⊥)) := fun ι _ S => by
    simpa only [SubmoduleSystem.subEqBot_11, φ.appEqBot, Pi.bot_apply] using lim ι S ⊥
  have fin : N.rel (⊤ : N.toSubmoduleSystem.Sub Unit) ⊥ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
    rw [← φ.appEqTop, ← SubmoduleSystem.subEqTop_8]
    exact le_of_tendsto (hSubInProof_7 Unit ⊤) (h.mono fun i hi =>
      (ENNReal.ofReal_toReal (M i).fin).ge.trans (ENNReal.ofReal_le_ofReal hi))
  refine ⟨⟨N, fin⟩, ⟨φ, hs, fun ι _ S A hA => ?_, C, h⟩⟩
  obtain rfl : A = SubmoduleSystem.productSubmodulesSub S := SubmoduleSystem.Sub.ext fun x => (hA x).trans SubmoduleSystem.iffSubmoduleMemIInf_2.symm
  exact (subEqZeroAbsNonposIffGt ((ENNReal.tendsto_toReal (relDistinct (M := ⟨N, fin⟩) _ _)).comp (hSubInProof_7 ι S))).symm
theorem subGt {I : Type} (𝒰 : Ultrafilter I) (M : I → FiniteMassSubmoduleSystem.{u} R) (C : ℝ) (h : ∀ i, (M i).mass ≤ C) :
    ∃ N, Nonempty (UltrafilterSubmoduleSystemProduct 𝒰 M N) := existsLimUniv 𝒰 M C (.of_forall h)
theorem surjectiveGtRel {I : Type} (𝒰 : Ultrafilter I) (M : I → MeasuredSubmoduleSystem.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Hom N.toSubmoduleSystem), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toSubmoduleSystem.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (SubmoduleSystem.productSubmodulesSub S)) (φ.app ι (SubmoduleSystem.productSubmodulesSub T)))) :=
  let ⟨s, hs, empty⟩ := hc
  UltrafilterLeNhdsLimTheory.surjectiveEqRel 𝒰 M ⟨s, hs, fun _ hi => absurd (empty ▸ Set.mem_iInter.2 hi) (Set.notMem_empty _)⟩
theorem tendstoIff_2 {I : Type} (𝒰 : Ultrafilter I) (M : I → MeasuredSubmoduleSystem.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Hom N.toSubmoduleSystem), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toSubmoduleSystem.Sub ι) (A B : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Sub ι),
        (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → (∀ x, x ∈ B.1 ↔ ∀ i, (fun k => x k i) ∈ (T i).1) →
        Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (N.rel (φ.app ι A) (φ.app ι B))) := by
  obtain ⟨N, φ, hs, h⟩ := surjectiveGtRel 𝒰 M hc
  refine ⟨N, φ, hs, fun ι _ S T A B hA hB => ?_⟩
  rw [show A = SubmoduleSystem.productSubmodulesSub S from SubmoduleSystem.Sub.ext fun x => (hA x).trans SubmoduleSystem.iffSubmoduleMemIInf_2.symm,
    show B = SubmoduleSystem.productSubmodulesSub T from SubmoduleSystem.Sub.ext fun x => (hB x).trans SubmoduleSystem.iffSubmoduleMemIInf_2.symm]
  exact h ι S T

namespace UltrafilterSubmoduleSystemProduct
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteMassSubmoduleSystem.{u} R} {N : FiniteMassSubmoduleSystem.{u} R} (U : UltrafilterSubmoduleSystemProduct 𝒰 M N)
  {ι κ : Type} [Fintype ι] [Fintype κ]
def idealInclusion (S : ∀ i, (M i).Sub ι) : N.Sub ι := U.hom.app ι (SubmoduleSystem.productSubmodulesSub S)
theorem idealInclusionIdentity_3 (S : ∀ i, (M i).Sub ι) : rank (U.idealInclusion S) = ultralimit 𝒰 fun i => rank (S i) :=
  U.hSubGt ι S _ fun _ => SubmoduleSystem.iffSubmoduleMemIInf_2
theorem surjectiveComap : Function.Surjective (U.idealInclusion : (∀ i, (M i).Sub ι) → N.Sub ι) :=
  (U.surj ι).comp SubmoduleSystem.bijectiveSub.2
theorem idealInclusionIdentity_2 (S T : ∀ i, (M i).Sub ι) : U.idealInclusion (S ⊓ T) = U.idealInclusion S ⊓ U.idealInclusion T :=
  (congrArg _ (SubmoduleSystem.mapInfSubEq S T)).trans (U.hom.appIdentity _ _)
theorem idealInclusionIdentity (S T : ∀ i, (M i).Sub ι) : U.idealInclusion (S ⊔ T) = U.idealInclusion S ⊔ U.idealInclusion T :=
  (congrArg _ (SubmoduleSystem.mapSupSubEq S T)).trans (U.hom.appIdentity_3 _ _)
theorem idealInclusionEqTop : U.idealInclusion (⊤ : ∀ i, (M i).Sub ι) = ⊤ := (congrArg _ SubmoduleSystem.subEqTop_8).trans U.hom.appEqTop
theorem clsEqBot : U.idealInclusion (⊥ : ∀ i, (M i).Sub ι) = ⊥ := (congrArg _ SubmoduleSystem.subEqBot_11).trans U.hom.appEqBot
theorem idealInclusionIdentity_4 (t : Matrix κ ι R) (S : ∀ i, (M i).Sub ι) : U.idealInclusion (fun i => (S i).map t) = (U.idealInclusion S).map t :=
  (congrArg _ (SubmoduleSystem.subTheoreGt t S)).trans (U.hom.app_map _ _)
theorem idealInclusionIdentity_6 (t : Matrix κ ι R) (S : ∀ i, (M i).Sub κ) :
    U.idealInclusion (fun i => (S i).comap t) = (U.idealInclusion S).comap t :=
  (congrArg _ (SubmoduleSystem.comapSubmoduleIdentity_9 t S)).trans (U.hom.app_comap _ _)
theorem idealInclusionIdentity_12 (S : ∀ i, (M i).Sub ι) (T : ∀ i, (M i).Sub κ) :
    U.idealInclusion (fun i => (S i).directSum (T i)) = (U.idealInclusion S).directSum (U.idealInclusion T) := by
  simp only [SubmoduleSystem.Sub.directSumSubmodulesEqComap, ← idealInclusionIdentity_6, ← idealInclusionIdentity_2]; rfl
theorem idealInclusionIdentity_9 (S : ∀ i, (M i).Sub Unit) : U.idealInclusion (fun i => (S i).pow ι) = (U.idealInclusion S).pow ι :=
  (congrArg _ (UltrafilterLeNhdsLimTheory.subForallCongrGt S)).trans (U.hom.appIdentity_11 _)
include U in
theorem filterLeC_3 (ι : Type) [Fintype ι] : ∃ C, ∀ᶠ i in (𝒰 : Filter I), ArithmeticProofFramework.totalRank ((M i).Sub ι) ≤ C := by
  obtain ⟨C, h⟩ := U.bdd
  exact ⟨Fintype.card ι * C, h.mono fun i hi => by rw [subEqCard_3]; gcongr⟩
def subInProof_35 (ι : Type) [Fintype ι] : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 (fun i => (M i).Sub ι) (N.Sub ι) where
  cls := { toFun := U.idealInclusion, map_sup' := U.idealInclusionIdentity, map_inf' := U.idealInclusionIdentity_2 }
  surj := U.surjectiveComap
  hClsEqTendstoGt := U.idealInclusionIdentity_3
  bdd := U.filterLeC_3 ι
@[simp] theorem clsEqIdealInclusion (S : ∀ i, (M i).Sub ι) : (U.subInProof_35 ι).cls S = U.idealInclusion S := rfl
theorem monotoneIdealInclusion : Monotone (U.idealInclusion (ι := ι)) := OrderHomClass.mono (U.subInProof_35 ι).cls
theorem clsIdentity {S T : ∀ i, (M i).Sub ι} (h : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.idealInclusion S = U.idealInclusion T :=
  (U.subInProof_35 ι).clsIdentity h
include U in
theorem tendstoGtLam_4 : Tendsto (fun i => (M i).mass) 𝒰 (𝓝 N.mass) := (U.subInProof_35 Unit).tendstoGtLam_4
end UltrafilterSubmoduleSystemProduct
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
