module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.RenamingMemFinsetImageTheory
open ElimCondition
set_option linter.unusedSectionVars false

section Swap
variable {α : Type} [DecidableEq α] [Nonempty α] {J : Finset α} {f : α → α}

def imageInvFunOn (J : Finset α) (f : α → α) (n : α) : α :=
  if n ∈ J then f n else if n ∈ J.image f then Function.invFunOn f J n else n

theorem pairIdentity_6 {n : α} (hn : n ∈ J) : imageInvFunOn J f n = f n := ite_eq_left hn

theorem nIdentity_30 {n : α} (hn : n ∉ J ∪ J.image f) : imageInvFunOn J f n = n := by
  rw [Finset.notMem_union] at hn
  rw [imageInvFunOn, ite_eq_right hn.1, ite_eq_right hn.2]

theorem nIdentity_36 (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) {n : α} (hn : n ∈ J) :
    imageInvFunOn J f (f n) = n := by
  have mem := Finset.mem_image_of_mem f hn
  rw [imageInvFunOn, ite_eq_right (Finset.disjoint_left.1 hd mem), ite_eq_left mem]
  exact hf.leftInvOn_invFunOn hn

theorem involutiveInProof (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) :
    Function.Involutive (imageInvFunOn J f) := by
  intro n
  by_cases hn : n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [pairIdentity_6 hn, nIdentity_36 hf hd hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [nIdentity_36 hf hd hm, pairIdentity_6 hm]
  · rw [nIdentity_30 hn, nIdentity_30 hn]

theorem labelEqImage {β : Type} (label : α → β) (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J)
    (hl : ∀ n ∈ J, label (f n) = label n) : ∃ σ : Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ * σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  refine ⟨(involutiveInProof hf hd).toPerm, fun n => ?_, Equiv.ext (involutiveInProof hf hd),
    fun n hn => pairIdentity_6 hn, fun n hn => nIdentity_30 hn⟩
  change label (imageInvFunOn J f n) = label n
  by_cases hn : n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [pairIdentity_6 hn, hl n hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [nIdentity_36 hf hd hm, hl m hm]
  · rw [nIdentity_30 hn]

end Swap

section Action
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {σ : Equiv.Perm N}

theorem sizeIdentity_7 (hσ : ∀ n, CoordinateAlphabet.size (σ n) = CoordinateAlphabet.size n) (n : N) :
    CoordinateAlphabet.size (σ.symm n) = CoordinateAlphabet.size n := by
  rw [← hσ, σ.apply_symm_apply]

theorem labelEq (ω : SampleSpace N) {m n : N} (h : m = n) : (ω m : ℕ) = ω n := by rw [h]

def equivPerm_9 (σ : Equiv.Perm N) (hσ : ∀ n, CoordinateAlphabet.size (σ n) = CoordinateAlphabet.size n) : Equiv.Perm (SampleSpace N) where
  toFun ω n := (ω (σ.symm n)).cast (sizeIdentity_7 hσ n)
  invFun ω n := (ω (σ n)).cast (hσ n)
  left_inv ω := funext fun n => Fin.ext (labelEq ω (σ.symm_apply_apply n))
  right_inv ω := funext fun n => Fin.ext (labelEq ω (σ.apply_symm_apply n))

variable (hσ : ∀ n, CoordinateAlphabet.size (σ n) = CoordinateAlphabet.size n)

theorem equivPermIdentity_2 (ω : SampleSpace N) (n : N) : (equivPerm_9 σ hσ ω (σ n) : ℕ) = ω n :=
  labelEq ω (σ.symm_apply_apply n)

theorem equivPermIff_4 {a b : SampleSpace N} {n : N} :
    (equivPerm_9 σ hσ).symm a n = (equivPerm_9 σ hσ).symm b n ↔ a (σ n) = b (σ n) :=
  (Fin.cast_injective (hσ n)).eq_iff

theorem renamingEquivPerm {S : Finset N} (hS : ∀ n ∉ S, σ n = n) : Renaming (equivPerm_9 σ hσ) S := by
  refine ⟨fun ω => iffElimCondition.2 fun n hn => Fin.ext ?_, fun ω ω' e => valuationBoundIff.2 fun n hn => ?_⟩
  · exact labelEq ω (σ.symm_apply_eq.2 (hS n hn).symm)
  · have mem : σ.symm n ∈ S := by
      by_contra out
      have := hS _ out
      rw [σ.apply_symm_apply] at this
      exact out (this ▸ hn)
    exact congrArg (Fin.cast (sizeIdentity_7 hσ n)) (valuationBoundIff.1 e _ mem)

theorem valuationBoundIdentity_7 (I : Finset N) : (coordinatePartition I).move (equivPerm_9 σ hσ) = coordinatePartition (I.image σ) := by
  ext a b
  simp only [elimInrIff, valuationBoundIff, equivPermIff_4, Finset.forall_mem_image]

theorem moveEqImage (I : Finset N) : (outsidePartition I).move (equivPerm_9 σ hσ) = outsidePartition (I.image σ) := by
  ext a b
  simp only [elimInrIff, iffElimCondition, equivPermIff_4]
  rw [σ.surjective.forall (p := fun n => n ∉ I.image σ → a n = b n)]
  simp only [σ.injective.mem_finset_image]

end Action

instance : Nonempty MixedAlphabetIndex := ⟨(0, 0)⟩

theorem nIdentity_4 (J A : Finset MixedAlphabetIndex) : ∃ σ : Equiv.Perm MixedAlphabetIndex, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  let B := (A ∪ J).sup (fun n => n.2) + 1
  let f : MixedAlphabetIndex → MixedAlphabetIndex := fun n => (n.1, n.2 + B)
  have indepFunGt : Disjoint (J.image f) (A ∪ J) := by
    refine Finset.disjoint_left.2 fun n hn hn' => ?_
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    have : m.2 + B ≤ (A ∪ J).sup fun n => n.2 := Finset.le_sup (f := fun n : MixedAlphabetIndex => n.2) hn'
    omega
  have inj : Set.InjOn f J := fun m _ n _ e =>
    Prod.ext (congrArg Prod.fst e :) (Nat.add_right_cancel (congrArg Prod.snd e :))
  obtain ⟨σ, keep, xIdentity_14, equivPerm_22, fix⟩ := labelEqImage (fun n : MixedAlphabetIndex => n.1) inj
    (indepFunGt.mono_right Finset.subset_union_right) fun _ _ => rfl
  have image : J.image σ = J.image f := Finset.image_congr equivPerm_22
  exact ⟨σ, keep, xIdentity_14, image ▸ indepFunGt, image ▸ fix⟩

theorem nIdentity_7 (I : Finset MixedAlphabetIndex) (f : MixedAlphabetIndex → MixedAlphabetIndex) (hf : Set.InjOn f I)
    (hl : ∀ n ∈ I, (f n).1 = n.1) : ∃ (σ : Equiv.Perm MixedAlphabetIndex) (S : Finset MixedAlphabetIndex), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨σ, keep, xIdentity_14, indepFunGt, fix⟩ := nIdentity_4 I (I.image f)
  have back (n) : σ (σ n) = n := congrArg (fun e : Equiv.Perm MixedAlphabetIndex => e n) xIdentity_14
  have image : (I.image σ).image (f ∘ σ) = I.image f := by
    rw [Finset.image_image]
    exact Finset.image_congr fun n _ => congrArg f (back n)
  have inj : Set.InjOn (f ∘ σ) (I.image σ : Finset MixedAlphabetIndex) := by
    intro m hm n hn e
    obtain ⟨m, hm', rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
    simp only [Function.comp_apply, back] at e
    rw [hf hm' hn' e]
  obtain ⟨τ, keep', -, equivPerm_22, fix'⟩ := labelEqImage (fun n : MixedAlphabetIndex => n.1) inj
    (image ▸ (indepFunGt.mono_right Finset.subset_union_left).symm) fun n hn => by
      obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
      rw [Function.comp_apply, back, hl n hn', keep]
  refine ⟨τ * σ, (I ∪ I.image σ) ∪ (I.image σ ∪ (I.image σ).image (f ∘ σ)), fun n => ?_, fun n hn => ?_,
    fun n hn => ?_⟩
  · exact (keep' _).trans (keep n)
  · rw [Equiv.Perm.mul_apply, equivPerm_22 _ (Finset.mem_image_of_mem σ hn), Function.comp_apply, back]
  · rw [Finset.notMem_union] at hn
    rw [Equiv.Perm.mul_apply, fix n hn.1, fix' n hn.2]

end ArithmeticProofFramework.RenamingMemFinsetImageTheory
