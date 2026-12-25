module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.PartitionPathsAndColumnAxioms
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.Restrict
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.EquivPerm

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false

section General
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

theorem Renaming.mono {g : Equiv.Perm (SampleSpace N)} {I I' : Finset N} (h : Renaming g I) (le : I ⊆ I') :
    Renaming g I' := ElimCondition.renamingInProof h le
theorem Renaming.mul {g h : Equiv.Perm (SampleSpace N)} {I : Finset N} (hg : Renaming g I) (hh : Renaming h I) :
    Renaming (g * h) I :=
  ⟨fun ω => (outsidePartition I).trans (hg.1 (h ω)) (hh.1 ω), fun _ _ e => hg.2 _ _ (hh.2 _ _ e)⟩
theorem Renaming.fderivIdentity {g : Equiv.Perm (SampleSpace N)} {I : Finset N} (hg : Renaming g I) : Renaming g⁻¹ I :=
  RenamingMemFinsetImageTheory.renamingInProof_2 hg
theorem Renaming.ackMembership (I : Finset N) : Renaming (1 : Equiv.Perm (SampleSpace N)) I :=
  ⟨fun _ => (outsidePartition I).refl' _, fun _ _ h => h⟩
theorem IsRenaming.mul {g h : Equiv.Perm (SampleSpace N)} (hg : IsRenaming g) (hh : IsRenaming h) :
    IsRenaming (g * h) :=
  let ⟨I, hI⟩ := hg
  let ⟨J, hJImpl⟩ := hh
  ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (hJImpl.mono Finset.subset_union_right)⟩

def subgroupEquiv_7 (I : Finset N) : Subgroup (Equiv.Perm (SampleSpace N)) where
  carrier := {g | Renaming g I}
  mul_mem' := Renaming.mul
  one_mem' := Renaming.ackMembership I
  inv_mem' := Renaming.fderivIdentity

def renamingGroup (N : Type) [CoordinateAlphabet N] [DecidableEq N] : Subgroup (Equiv.Perm (SampleSpace N)) where
  carrier := {g | IsRenaming g}
  mul_mem' := IsRenaming.mul
  one_mem' := ⟨∅, Renaming.ackMembership ∅⟩
  inv_mem' := fun ⟨I, h⟩ => ⟨I, h.fderivIdentity⟩

theorem subgroupEquiv_11 (I : Finset N) : Finite (subgroupEquiv_7 I) :=
  Finite.of_injective (fun g : subgroupEquiv_7 I => RenamingMemFinsetImageTheory.subInProof_86 I g.1) fun g g' e =>
    Subtype.ext (RenamingMemFinsetImageTheory.gIdentity_10 g.2 g'.2 e)
theorem renamingGroup.adjoinIntegralClosure_2 (s : Finset (renamingGroup N)) : Finite (Subgroup.closure (s : Set (renamingGroup N))) := by
  choose I hI using fun g : renamingGroup N => (g.2 : IsRenaming g.1)
  have le : Subgroup.closure (s : Set (renamingGroup N)) ≤ (subgroupEquiv_7 (s.sup I)).subgroupOf (renamingGroup N) :=
    (Subgroup.closure_le _).2 fun g hg => (hI g).mono (Finset.le_sup (f := I) hg)
  have := subgroupEquiv_11 (s.sup I)
  exact Finite.of_injective (fun g : Subgroup.closure (s : Set (renamingGroup N)) => (⟨g.1.1, le g.2⟩ : subgroupEquiv_7 (s.sup I)))
    fun g g' e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
theorem moveIdentity_8 (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (CoordinateAlphabet.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m => ω m) n :=
  ⟨RenamingMemFinsetImageTheory.equivPerm_17 I e, RenamingMemFinsetImageTheory.renamingEquivPerm_3 e, fun ω n => congrFun (RenamingMemFinsetImageTheory.restrictIdentity_3 e ω) n⟩

theorem SamplePartition.tagIdentity_3 (Y : SamplePartition N) : Y.move 1 = Y := rfl
theorem SamplePartition.move_mul (g h : Equiv.Perm (SampleSpace N)) (Y : SamplePartition N) : Y.move (g * h) = (Y.move h).move g := rfl
theorem SamplePartition.moveIdentity_7 (g : Equiv.Perm (SampleSpace N)) (Y Y' : SamplePartition N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g := rfl
theorem SamplePartition.moveIdentity_12 (g : Equiv.Perm (SampleSpace N)) (Y Y' : SamplePartition N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (ElimCondition.elimInr_8 g).map_sup Y Y'
theorem SamplePartition.moveIff (g : Equiv.Perm (SampleSpace N)) {Y Y' : SamplePartition N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (ElimCondition.elimInr_8 g).le_iff_le
theorem Renaming.valuationBoundIdentity {g : Equiv.Perm (SampleSpace N)} {I : Finset N} (h : Renaming g I) :
    (coordinatePartition I).move g = coordinatePartition I ∧ (outsidePartition I).move g = outsidePartition I :=
  ⟨ElimCondition.elimInrIdentity_3 h h.fderivIdentity, ElimCondition.elimInrIdentity_4 h.fderivIdentity⟩
theorem Renaming.moveEqX {g : Equiv.Perm (SampleSpace N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : SamplePartition N} (hY : Y.IsSupportedOn I') : Y.move g = Y := by
  ext a b
  exact RenamingMemFinsetImageTheory.subringIff_2 hY (RenamingMemFinsetImageTheory.valuationBoundBound_2 hd (h.fderivIdentity.1 a)) (RenamingMemFinsetImageTheory.valuationBoundBound_2 hd (h.fderivIdentity.1 b))
theorem Renaming.moveIdentity_11 {g : Equiv.Perm (SampleSpace N)} {I : Finset N} (h : Renaming g I) {Y : SamplePartition N}
    (hY : Y.IsSupportedOn I) : (Y.move g).IsSupportedOn I ∧ partitionEntropy I (Y.move g) = partitionEntropy I Y :=
  ⟨h.valuationBoundIdentity.1.ge.trans ((SamplePartition.moveIff g).2 hY), RenamingMemFinsetImageTheory.moveIdentity_11 h hY⟩
theorem PartitionPath.tagIdentity_3 (x : PartitionPath N) : x.move 1 = x := rfl
theorem PartitionPath.move_mul (g h : Equiv.Perm (SampleSpace N)) (x : PartitionPath N) : x.move (g * h) = (x.move h).move g := rfl

open Classical in
def univFilter_27 {α : Type} (I : Finset N) (f : SampleSpace N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun b : (n : I) → Fin (CoordinateAlphabet.size (n : N)) => f (extendByZero I b) = a).card
theorem algebraicNumbersEqConj {α : Type} (I : Finset N) (f f' : SampleSpace N → α) (hf : SamplePartition.IsSupportedOn (Setoid.ker f) I)
    (hf' : SamplePartition.IsSupportedOn (Setoid.ker f') I) (h : ∀ a, univFilter_27 I f a = univFilter_27 I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  obtain ⟨e, he⟩ := RenamingMemFinsetImageTheory.existsEquivPerm_4 (fun b => f (extendByZero I b)) (fun b => f' (extendByZero I b)) h
  refine ⟨RenamingMemFinsetImageTheory.equivPerm_17 I e, RenamingMemFinsetImageTheory.renamingEquivPerm_3 e, fun ω => ?_⟩
  have h₁ : f' (extendByZero I (RenamingMemFinsetImageTheory.restrictImpl I (RenamingMemFinsetImageTheory.equivPerm_17 I e ω))) = f' (RenamingMemFinsetImageTheory.equivPerm_17 I e ω) :=
    hf' (RenamingMemFinsetImageTheory.valuationBoundRestrict _)
  have h₂ : f (extendByZero I (RenamingMemFinsetImageTheory.restrictImpl I ω)) = f ω := hf (RenamingMemFinsetImageTheory.valuationBoundRestrict _)
  rw [← h₁, RenamingMemFinsetImageTheory.restrictIdentity_3, he, h₂]
theorem renamingEqValuationBound (σ : Equiv.Perm N) (hσ : ∀ n, CoordinateAlphabet.size (σ n) = CoordinateAlphabet.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (coordinatePartition I).move g = coordinatePartition (I.image σ) ∧ (outsidePartition I).move g = outsidePartition (I.image σ) :=
  ⟨RenamingMemFinsetImageTheory.equivPerm_9 σ hσ, RenamingMemFinsetImageTheory.renamingEquivPerm hσ hS, RenamingMemFinsetImageTheory.equivPermIdentity_2 hσ,
    fun I => ⟨RenamingMemFinsetImageTheory.valuationBoundIdentity_7 hσ I, RenamingMemFinsetImageTheory.moveEqImage hσ I⟩⟩
end General

theorem transStab (Z : SamplePartition MixedAlphabetIndex) {g h : renamingGroup MixedAlphabetIndex} (hg : ∀ ω, Z (g.1 ω) ω) (hh : ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g * h).1 ω) ω := Z.trans' (hg _) (hh ω)
theorem stabInProof_3 (Z : SamplePartition MixedAlphabetIndex) {g : renamingGroup MixedAlphabetIndex} (hg : ∀ ω, Z (g.1 ω) ω) (ω) : Z ((g⁻¹).1 ω) ω := by
  simpa using Z.symm' (hg (g.1⁻¹ ω))
def adjoinLeSubmodule (Z : SamplePartition MixedAlphabetIndex) : Subgroup (renamingGroup MixedAlphabetIndex) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh => transStab Z hg hh
  one_mem' := fun _ => Z.refl' _
  inv_mem' := fun hg => stabInProof_3 Z hg

theorem nIdentity_4 (J A : Finset MixedAlphabetIndex) : ∃ σ : Equiv.Perm MixedAlphabetIndex, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := RenamingMemFinsetImageTheory.nIdentity_4 J A

def MixedAlphabetIndex.supIdentity (c : ℕ) (n : MixedAlphabetIndex) : MixedAlphabetIndex := (n.1, Nat.pair c n.2)
theorem MixedAlphabetIndex.supIdentityIff {c c' : ℕ} {n n' : MixedAlphabetIndex} (h : MixedAlphabetIndex.supIdentity c n = MixedAlphabetIndex.supIdentity c' n') : c = c' ∧ n = n' := by
  obtain ⟨hc, h₂⟩ := Nat.pair_eq_pair.1 (congrArg Prod.snd h :)
  exact ⟨hc, Prod.ext (congrArg Prod.fst h :) h₂⟩
def MixedAlphabetIndex.finrankBound (c : ℕ) (ω : SampleSpace MixedAlphabetIndex) : SampleSpace MixedAlphabetIndex := fun n => ω (MixedAlphabetIndex.supIdentity c n)
def MixedAlphabetIndex.elimInr_42 (c : ℕ) : SamplePartition MixedAlphabetIndex := Setoid.ker fun (ω : SampleSpace MixedAlphabetIndex) (n : {n // ∀ m, MixedAlphabetIndex.supIdentity c m ≠ n}) => ω n
def PartitionPath.mvPolynomialIffAeval_2 (c : ℕ) (x : PartitionPath MixedAlphabetIndex) : PartitionPath MixedAlphabetIndex := fun t =>
  if t ≤ 0 then Setoid.comap (MixedAlphabetIndex.finrankBound c) (x t) ⊓ MixedAlphabetIndex.elimInr_42 c else Setoid.comap (MixedAlphabetIndex.finrankBound c) (x t)
private theorem setoidEqImage (c : ℕ) (I : Finset MixedAlphabetIndex) :
    Setoid.comap (MixedAlphabetIndex.finrankBound c) (outsidePartition I) ⊓ MixedAlphabetIndex.elimInr_42 c = outsidePartition (I.image (MixedAlphabetIndex.supIdentity c)) := by
  ext a b
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ElimCondition.iffElimCondition.2 fun n hn => ?_
    by_cases copy : ∃ m, MixedAlphabetIndex.supIdentity c m = n
    · obtain ⟨m, rfl⟩ := copy
      exact ElimCondition.iffElimCondition.1 h₁ m fun hm => hn (Finset.mem_image_of_mem _ hm)
    · exact congrFun h₂ ⟨n, fun m hm => copy ⟨m, hm⟩⟩
  · intro h
    refine ⟨ElimCondition.iffElimCondition.2 fun m hm => ElimCondition.iffElimCondition.1 h (MixedAlphabetIndex.supIdentity c m) fun mem => ?_,
      funext fun n => ElimCondition.iffElimCondition.1 h n fun mem => ?_⟩
    · obtain ⟨m', hm', e⟩ := Finset.mem_image.1 mem
      exact hm ((MixedAlphabetIndex.supIdentityIff e).2 ▸ hm')
    · obtain ⟨m, -, e⟩ := Finset.mem_image.1 mem
      exact n.2 m e

theorem moveIdentity_5 (c : ℕ) (I : Finset MixedAlphabetIndex) : ∃ g : renamingGroup MixedAlphabetIndex,
    (coordinatePartition I).move g.1 = coordinatePartition (I.image (MixedAlphabetIndex.supIdentity c)) ∧ (outsidePartition I).move g.1 = outsidePartition (I.image (MixedAlphabetIndex.supIdentity c)) ∧
      ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn I → x.mvPolynomialIffAeval_2 c = x.move g.1 := by
  obtain ⟨σ, S, keep, hSetoidEqMove, fix⟩ :=
    RenamingMemFinsetImageTheory.nIdentity_7 I (MixedAlphabetIndex.supIdentity c) (fun _ _ _ _ e => (MixedAlphabetIndex.supIdentityIff e).2) fun _ _ => rfl
  obtain ⟨g, hg, encodeBound, atTopAlgebraMap⟩ := renamingEqValuationBound σ (fun n => congrArg (· + 2) (keep n)) S fix
  have image : I.image σ = I.image (MixedAlphabetIndex.supIdentity c) := Finset.image_congr hSetoidEqMove
  have agree (ω : SampleSpace MixedAlphabetIndex) : coordinatePartition I (MixedAlphabetIndex.finrankBound c ω) (g.symm ω) :=
    ElimCondition.valuationBoundIff.2 fun n hn => Fin.ext <| by
      rw [← encodeBound (g.symm ω) n, g.apply_symm_apply]
      exact RenamingMemFinsetImageTheory.labelEq ω (hSetoidEqMove n hn).symm
  have comap_eq {Y : SamplePartition MixedAlphabetIndex} (hY : Y.IsSupportedOn I) : Setoid.comap (MixedAlphabetIndex.finrankBound c) Y = Y.move g := by
    ext a b
    exact RenamingMemFinsetImageTheory.subringIff_2 hY (agree a) (agree b)
  refine ⟨⟨g, S, hg⟩, image ▸ (atTopAlgebraMap I).1, image ▸ (atTopAlgebraMap I).2, fun x hx => funext fun t => ?_⟩
  change PartitionPath.mvPolynomialIffAeval_2 c x t = SamplePartition.move g (x t)
  rcases le_or_gt t 0 with ht | ht
  · rw [PartitionPath.mvPolynomialIffAeval_2, ite_eq_left ht, hx.neg t ht, SamplePartition.moveIdentity_7, (atTopAlgebraMap I).2, image, ← setoidEqImage,
      ← comap_eq (Y := x.restrict I t) le_sup_right, ← inf_assoc]
    rfl
  · rw [PartitionPath.mvPolynomialIffAeval_2, ite_eq_right ht.not_ge, comap_eq (hx.pos t ht)]

end ArithmeticProofFramework
