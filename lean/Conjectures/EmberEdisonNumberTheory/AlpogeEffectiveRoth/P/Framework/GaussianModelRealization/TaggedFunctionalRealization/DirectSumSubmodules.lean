module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Shift2

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.LatticeSystem.subsemiringDep
open SubmoduleSystem SubmoduleSystem.Sub DepCondition
universe u
variable {R : Type} [CommRing R] {N N' : LatticeSystem.{u} R} (e : N.subsemiringDep N') {ι κ : Type} [Fintype ι] [Fintype κ]

def SubInfinitePlaceBasicTagCases (A : N.toSubmoduleSystem.Sub ι) (A' : N'.toSubmoduleSystem.Sub ι) : Prop := ∃ h : A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'

theorem subtypeShift (φ : ℝ) : e.SubInfinitePlaceBasicTagCases (N.subInProof_45 φ ι) (N'.subInProof_45 φ ι) :=
  ⟨shiftMem φ, congrArg Subtype.val ((e.shift (-φ) ι ⟨_, N.pow_mem ι⟩).trans (by rw [e.o]))⟩

theorem subtypeInProof : e.SubInfinitePlaceBasicTagCases (N.o.pow ι) (N'.o.pow ι) := ⟨N.pow_mem ι, congrArg Subtype.val (e.o ι)⟩

namespace SubInfinitePlaceBasicTagCases
variable {e} {A B : N.toSubmoduleSystem.Sub ι} {A' B' : N'.toSubmoduleSystem.Sub ι} {C : N.toSubmoduleSystem.Sub κ} {C' : N'.toSubmoduleSystem.Sub κ}

theorem zModIff (h : e.SubInfinitePlaceBasicTagCases A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι ⟨A, h.1⟩).2

theorem isomorphicImpl (h : e.SubInfinitePlaceBasicTagCases A A') (h' : e.SubInfinitePlaceBasicTagCases A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.SubInfinitePlaceBasicTagCases A A') (hB : e.SubInfinitePlaceBasicTagCases B B') : N'.rel A' B' = N.rel A B := by
  rw [← hA.2, ← hB.2, e.rel]

theorem integralIdentity (hA : e.SubInfinitePlaceBasicTagCases A A') : N'.logIndex A' = N.logIndex A := by
  rw [LatticeSystem.logIndex, LatticeSystem.logIndex, hA.rel e.subtypeInProof, e.subtypeInProof.rel hA]

theorem mono (hA : e.SubInfinitePlaceBasicTagCases A A') (hB : e.SubInfinitePlaceBasicTagCases B B') (h : A ≤ B) : A' ≤ B' :=
  N'.strict ((hA.rel hB).trans (N.rel_eq_zero_of_le h))

theorem submoduleEqTop (hA : e.SubInfinitePlaceBasicTagCases A A') (hB : e.SubInfinitePlaceBasicTagCases B B') : e.SubInfinitePlaceBasicTagCases (A ⊔ B) (A' ⊔ B') :=
  ⟨(N.L ι).supClosed hA.1 hB.1, by
    rw [← hA.2, ← hB.2]
    exact congrArg Subtype.val ((e.e ι).map_sup ⟨A, hA.1⟩ ⟨B, hB.1⟩)⟩

theorem comapSubmodule_2 (t : Matrix κ ι R) (hA : e.SubInfinitePlaceBasicTagCases A A') (hC : e.SubInfinitePlaceBasicTagCases C C') :
    e.SubInfinitePlaceBasicTagCases (A ⊓ C.comap t) (A' ⊓ C'.comap t) :=
  ⟨N.inf_comap_mem t _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.comapSubmodule_2 t ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩

theorem directSumSubmodules (hA : e.SubInfinitePlaceBasicTagCases A A') (hC : e.SubInfinitePlaceBasicTagCases C C') : e.SubInfinitePlaceBasicTagCases (A.directSum C) (A'.directSum C') :=
  ⟨N.directSum_mem _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.directSumSubmodules ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩

theorem map {t : Matrix κ ι R} (ht : ValuationSubringFintyCondition t) (hA : e.SubInfinitePlaceBasicTagCases A A') : e.SubInfinitePlaceBasicTagCases (A.map t) (A'.map t) := by
  classical
  obtain ⟨s, hs⟩ := matrixIff_17.1 ht
  have h := (N.map_mem' t s hs).1 A hA.1
  exact ⟨h, by rw [← hA.2]; exact e.map t ⟨A, hA.1⟩ h ht⟩

theorem subDirectSumSubmodules (t : Matrix κ ι R) (hA : e.SubInfinitePlaceBasicTagCases A A') (hC : e.SubInfinitePlaceBasicTagCases C C') :
    e.SubInfinitePlaceBasicTagCases (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  simpa only [directSumSubmodulesIdentity, Sub.matrixEqS] using (hA.directSumSubmodules hC).map (matrixFromCols t)

theorem unfoldUniv (v : Matrix ι κ R) {U : κ → N.toSubmoduleSystem.Sub Unit} {U' : κ → N'.toSubmoduleSystem.Sub Unit}
    (hU : ∀ i, e.SubInfinitePlaceBasicTagCases (U i) (U' i)) (hA : e.SubInfinitePlaceBasicTagCases A A') : e.SubInfinitePlaceBasicTagCases (isUnitGtElim v U ⊔ A) (isUnitGtElim v U' ⊔ A') := by
  classical
  unfold isUnitGtElim
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty, bot_sup_eq] using hA
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_assoc, sup_assoc]
    exact (hU i).subDirectSumSubmodules _ ih

theorem shift (s : ℝ) (hA : e.SubInfinitePlaceBasicTagCases A A') :
    e.SubInfinitePlaceBasicTagCases (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.zModIff⟩).1 := by
  obtain ⟨h, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι _)⟩

theorem eval {T : Type} {U : T → N.toSubmoduleSystem.Sub Unit} {U' : T → N'.toSubmoduleSystem.Sub Unit} (hU : ∀ a, e.SubInfinitePlaceBasicTagCases (U a) (U' a))
    (x : GenDirectSumSubmodulesMatrixSubCases R T ι) : e.SubInfinitePlaceBasicTagCases (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | directSumSubmodules _ _ h h' => exact h.directSumSubmodules h'
  | map _ ht _ h => exact h.map ht
  | elimFromRows t _ _ h h' => exact h.comapSubmodule_2 t h'
end SubInfinitePlaceBasicTagCases

theorem gen {T : Type} {U : T → N.toSubmoduleSystem.Sub Unit} {U' : T → N'.toSubmoduleSystem.Sub Unit} (hU : ∀ a, e.SubInfinitePlaceBasicTagCases (U a) (U' a))
    (h : N.GeneralPositionImpl U) : N'.GeneralPositionImpl U' := by
  refine ⟨fun a => (hU a).zModIff, fun ι _ S' hS' ε hε => ?_⟩
  let S := (e.e ι).symm ⟨S', hS'⟩
  have hS : e.SubInfinitePlaceBasicTagCases S.1 S' := ⟨S.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S', hS'⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι S.1 S.2 ε hε
  exact ⟨x, by rwa [hS.rel (SubInfinitePlaceBasicTagCases.eval hU x), (SubInfinitePlaceBasicTagCases.eval hU x).rel hS]⟩

end ArithmeticProofFramework.LatticeSystem.subsemiringDep
