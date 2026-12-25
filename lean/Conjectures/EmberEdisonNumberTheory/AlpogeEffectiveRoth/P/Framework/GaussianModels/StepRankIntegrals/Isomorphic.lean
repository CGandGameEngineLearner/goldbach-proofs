module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.SMembership
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.GenDirectSumSubmodules

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace GenDirectSumSubmodulesMatrixSubCases
variable {R : Type} [CommRing R] {A : Type}

theorem subEqSubmoduleSystem_4 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (e : κ → GenDirectSumSubmodulesMatrixSubCases R A Unit)
    (B : GenDirectSumSubmodulesMatrixSubCases R A ρ) : ∃ E : GenDirectSumSubmodulesMatrixSubCases R A ρ, ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit),
      E.eval U = SubmoduleSystem.Sub.isUnitGtElim v (fun i => (e i).eval U) ⊔ B.eval U := by
  classical
  unfold SubmoduleSystem.Sub.isUnitGtElim
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨B, fun M U => by simp⟩
  | insert i s _ ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨((e i).directSumSubmodules E).map (fromCols (of fun j _ => v j i) 1) (matrixFromCols _), fun M U => ?_⟩
    simp only [GenDirectSumSubmodulesMatrixSubCases.eval]
    rw [SubmoduleSystem.Sub.directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS, hE, Finset.sup_insert, sup_assoc]
    rfl
end GenDirectSumSubmodulesMatrixSubCases

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem SubCondition_4.isomorphicImpl {s : Set (T.Sub ι)} (h : T.SubCondition_4 s S) (h' : T.SubCondition_4 s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem relDistinct_2 (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.scale φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.relIdentity]
  exact relDistinct_6 (isomMem φ hS) (hSTendstoMem φ (T.pow_mem ι))

theorem tendstoGt_23 {α : Type} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.toMeasuredSubmoduleSystem.CondSuccCondition l A fun _ => T.subInProof φ S) : Tendsto (fun t => T.normLeN (A t) φ) l (𝓝 (T.normLeN S φ)) := by
  refine (ENNReal.tendsto_toReal (relDistinct_2 hS φ)).comp ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Tendsto.add_const (T.rel S (T.scale φ (T.o.pow ι))) h) (fun t => T.relBound_3 (le t) _)
    fun t => (T.relBound_2 _ (T.subInProof φ S) _).trans_eq ?_
  rw [subInProof, T.relIdentity]

theorem submoduleSystemGt_2 {α : Type} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.toMeasuredSubmoduleSystem.CondSuccCondition l (A i) fun _ => T.subInProof φ (B i)) :
    T.toMeasuredSubmoduleSystem.CondSuccCondition l (fun t => SubmoduleSystem.Sub.isUnitGtElim v fun i => A i t) fun _ => T.subInProof φ (SubmoduleSystem.Sub.isUnitGtElim v B) := by
  refine MeasuredSubmoduleSystem.CondSuccCondition.supGt fun i hi => .tendstoOfTendstoOfTendstoOfLeOfLe (h i) (.of_forall fun t => ?_)
  refine le_trans (T.relBound _ ?_) (T.relBound_5 (of fun j _ => v j i) _ _)
  rw [subInProof, SubmoduleSystem.Sub.subDirectSumSubmodules, ← mapMatrixEqUnits φ _ hSSIdentityMem]
  exact sup_le_sup (Finset.le_sup (f := fun i => SubmoduleSystem.Sub.columnImage (fun j => v j i) (B i)) hi)
    ((monotoneInProof φ (T.map_mem_C _ _ hSSIdentityMem) hSSIdentityMem).2 (SubmoduleSystem.Sub.arithmeticActionSumMemLe _ _))

theorem relIdentity_49 (hS : S ∈ T.C ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.normLeN (T.o.pow ι ⊓ S) φ = (T.rel S (T.scale φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  have le : T.scale φ (T.o.pow ι) ≤ T.o.pow ι := T.scale_le φ hφ _ hSSIdentityMem
  have e := T.rel_add (inf_le_inf_left S le) (inf_le_left : S ⊓ T.o.pow ι ≤ S)
  have e' : T.rel (S ⊓ T.o.pow ι) (S ⊓ T.scale φ (T.o.pow ι)) = T.rel (T.o.pow ι ⊓ S) (T.scale φ (T.o.pow ι)) := by
    rw [inf_comm S (T.o.pow ι)]
    exact T.relIdentity_3 (by rw [← inf_assoc, inf_assoc _ S S, inf_idem])
  rw [T.rel_inf, T.rel_inf, e'] at e
  rw [e, ENNReal.toReal_add (relDistinct_3 hS) (relDistinct_2 ((T.C ι).inf_mem hSSIdentityMem hS) φ), add_sub_cancel_left,
    normLeN]
end ClosedSubmoduleSystem

end ArithmeticProofFramework
