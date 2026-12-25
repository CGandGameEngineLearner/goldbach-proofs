module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.EqvEvalIff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ImageUnivEquivFactorsThroughTheory

variable {I : Finset BinaryIndex} {j : ℕ} {g : Equiv.Perm (SampleSpace BinaryIndex)}

theorem singleIdentityIdentity_10 (x : PartitionPath BinaryIndex) : singleIdentity_5 (x.move g) = singleIdentity_5 x := by
  have h : RenamingCondition_2 (x.move g) = RenamingCondition_2 x := funext fun E => propext (and_congr_right fun _ =>
    forall₅_congr fun _ _ _ _ _ => (ElimCondition.elimInr_8 g).injective.eq_iff)
  rw [singleIdentity_5, singleIdentity_5, h]

private theorem univIdentity_22 {A B : Type} [Fintype A] [DecidableEq B] {f f' : A → B}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : #(univ.image f) = #(univ.image f') := by
  have le {f f' : A → B} (h : ∀ a a', f a = f a' → f' a = f' a') : #(univ.image f') ≤ #(univ.image f) := by
    refine card_le_card_of_surjOn (Function.extend f f' id) fun b hb => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 hb
    exact ⟨f a, mem_image_of_mem f (mem_univ a), Function.FactorsThrough.extend_apply (fun _ _ => h _ _) id a⟩
  exact le_antisymm (le fun a a' => (h a a').2) (le fun a a' => (h a a').1)

variable {e : UniformDyadicSample I j ≃ UniformDyadicSample I j}
  (he : ∀ (Y : SamplePartition BinaryIndex) ω ω', (e ω).lab (Y.move g) = (e ω').lab (Y.move g) ↔ ω.lab Y = ω'.lab Y)
include he

theorem moveIdentity_34 (Y : SamplePartition BinaryIndex) : logUniv_2 (Y.move g) I j = logUniv_2 Y I j := by
  rw [logUniv_2, logUniv_2, ← univIdentity_22 (he Y), ← image_univ_equiv e, image_image, image_univ_equiv]
  rfl

theorem moveIdentity_24 (x : PartitionPath BinaryIndex) : ioiLogUniv (x.move g) I j = ioiLogUniv x I j := by
  simp only [ioiLogUniv, PartitionPath.move, moveIdentity_34 he]

theorem moveComapSubmodule (x : PartitionPath BinaryIndex) : ((cMFieldProperties_2 I j (x.move g)).comapSubmodule e).Eqv (cMFieldProperties_2 I j x) := by
  have hw : ((cMFieldProperties_3 I j (x.move g) (singleIdentity_5 x)).comapSubmodule e).finsuppStrictBound = (cMFieldProperties_3 I j x (singleIdentity_5 x)).finsuppStrictBound :=
    congrArg Neg.neg (moveIdentity_24 he x)
  rw [cMFieldProperties_2, cMFieldProperties_2, singleIdentityIdentity_10]
  refine ⟨FlatRecTheory.zXCondition_3 ((FlatRecTheory.recGt_2 ..).comapSubmodule e) (FlatRecTheory.recGt_2 ..) (fun l => .inr ⟨l, rfl⟩) ?_ hw.le,
    FlatRecTheory.zXCondition_3 (FlatRecTheory.recGt_2 ..) ((FlatRecTheory.recGt_2 ..).comapSubmodule e) (fun l => .inr ⟨l, rfl⟩) ?_ hw.ge⟩
  · rintro (_ | u) ω ω' h
    exacts [congrArg e (h none rfl), (he _ ω ω').2 (h (some u) rfl)]
  · rintro (_ | u) ω ω' h
    exacts [e.injective (h none rfl), (he _ ω ω').1 (h (some u) rfl)]

end ArithmeticProofFramework.FlatRealization.ImageUnivEquivFactorsThroughTheory
