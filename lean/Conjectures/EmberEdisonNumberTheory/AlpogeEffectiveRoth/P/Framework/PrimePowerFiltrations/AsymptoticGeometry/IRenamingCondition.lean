module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OrderDualCondition

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ILeSqrtOfSqLeTheory
open IsCompleteCAT0

variable {X : Type} [MulAction mixedRenamingGroup X]

def renamingDisjoint (X : Type) [MulAction mixedRenamingGroup X] (Q : mixedRenamingGroup → Finset MixedAlphabetIndex → Prop) (J : Finset MixedAlphabetIndex) : Set X :=
  {y | ∀ (g : mixedRenamingGroup) (I' : Finset MixedAlphabetIndex), Q g I' → Renaming g.1 I' → Disjoint I' J → g • y = y}

theorem monotoneRenamingDisjoint (Q : mixedRenamingGroup → Finset MixedAlphabetIndex → Prop) : Monotone (renamingDisjoint X Q) :=
  fun _ _ hJImpl _ hy g I' hQ hg hd => hy g I' hQ hg (hd.mono_right hJImpl)

def IRenamingCondition (Q : mixedRenamingGroup → Finset MixedAlphabetIndex → Prop) (A : Finset MixedAlphabetIndex) : Prop :=
  ∀ (σ g : mixedRenamingGroup) (S I' I'' : Finset MixedAlphabetIndex), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem mulSmulMulInvCancelLeftEq {σ g : mixedRenamingGroup} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  rw [← mul_smul, ← mul_inv_cancel_left σ (g * σ), mul_smul, ← mul_assoc, h]

theorem renamingDisjointMembership {Q : mixedRenamingGroup → Finset MixedAlphabetIndex → Prop} {A J J' : Finset MixedAlphabetIndex} (hQ : IRenamingCondition Q A) {σ : mixedRenamingGroup}
    (hσ : EquivPermCondition σ J J') (hA : Disjoint A (J ∪ J')) {y : X} (hy : y ∈ renamingDisjoint X Q J) : σ • y ∈ renamingDisjoint X Q J' := by
  intro g I' q hg hd
  obtain ⟨I'', hg', hJImpl, hB⟩ := existsIRenaming hσ hg
  exact mulSmulMulInvCancelLeftEq (hy _ I'' (hQ σ g _ I' I'' hσ.renaming.1 hA (fun B hBA => hB B (hA.mono_left hBA)) q)
    hg' (hJImpl hd))

variable [MetricSpace X] [IsCompleteCAT0 X] [IsIsometricSMul mixedRenamingGroup X]

theorem renamingDisjoint_2 {o : X} (ho : ∀ g : mixedRenamingGroup, g • o = o) (Q : mixedRenamingGroup → Finset MixedAlphabetIndex → Prop) (J : Finset MixedAlphabetIndex) :
    IsClosedConvexNonempty (renamingDisjoint X Q J) := by
  refine ⟨?_, fun x hx y hy t ht g I' q hg hd => ?_, o, fun g _ _ _ _ => ho g⟩
  · simp only [renamingDisjoint, Set.ofPred_forall]
    refine isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
  · rw [isometrySmulClosureEq g x y ht, hx g I' q hg hd, hy g I' q hg hd]

theorem projIdentity_10 {o : X} (ho : ∀ g : mixedRenamingGroup, g • o = o) {Q : mixedRenamingGroup → Finset MixedAlphabetIndex → Prop} {A : Finset MixedAlphabetIndex}
    (hQ : IRenamingCondition Q A) {u : X}
    (hu : ∀ (g : mixedRenamingGroup) (I' : Finset MixedAlphabetIndex), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset MixedAlphabetIndex} (hJImpl : Disjoint J A) : proj (renamingDisjoint X Q J) u = proj (renamingDisjoint X Q ∅) u := by
  have cc := renamingDisjoint_2 ho Q
  let D : Set X := ⋃ J : Finset MixedAlphabetIndex, renamingDisjoint X Q (J \ A)
  have hD : IsClosedConvexNonempty (closure D) :=
    (closureGtProj (fun J => cc (J \ A))
      (fun _ _ h => monotoneRenamingDisjoint Q (Finset.sdiff_subset_sdiff h le_rfl)) u).1
  have sub : ∀ J, Disjoint J A → renamingDisjoint X Q J ⊆ D := fun J hJImpl =>
    Set.subset_iUnion_of_subset J (by rw [Finset.sdiff_eq_self_of_disjoint hJImpl])
  have fixed : proj (closure D) u ∈ renamingDisjoint X Q ∅ := fun g I' q hg _ => by
    refine projMemL (L := {y | g • y = y}) hD
      (isClosed_eq (isometry_smul X g).continuous continuous_id) u fun y hy => ?_
    obtain ⟨J, hy⟩ := Set.mem_iUnion.1 hy
    obtain ⟨σ, J', indepFunGt, hσ⟩ := existsDisjoint (J \ A) (A ∪ I')
    simp only [Finset.disjoint_union_right] at indepFunGt
    have hA : Disjoint A (J \ A ∪ J') := Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, indepFunGt.2.1.symm⟩
    have mem := renamingDisjointMembership hQ hσ hA hy
    refine ⟨σ • y, sub J' indepFunGt.2.1 mem, mem g I' q hg indepFunGt.2.2.symm, le_of_eq ?_⟩
    rw [← dist_smul σ u y, hu σ _ hσ.renaming.1 hA]
  have statement_eq_proof_type : ∀ J, Disjoint J A → proj (renamingDisjoint X Q J) u = proj (closure D) u := fun J hJImpl =>
    projIdentity_4 (cc J) hD ((sub J hJImpl).trans subset_closure) (monotoneRenamingDisjoint Q (Finset.empty_subset J) fixed)
  rw [statement_eq_proof_type J hJImpl, statement_eq_proof_type ∅ (Finset.disjoint_empty_left A)]

end ArithmeticProofFramework.ResidueGeometry.ILeSqrtOfSqLeTheory
