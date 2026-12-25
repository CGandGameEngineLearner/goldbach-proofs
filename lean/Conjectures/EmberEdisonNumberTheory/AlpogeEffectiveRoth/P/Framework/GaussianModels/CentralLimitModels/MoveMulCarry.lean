module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.PartitionConditions.FoundationsLemmas

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PairwiseDisjointMemSigmaTheory

private theorem valuationBoundIff {I : Finset MixedAlphabetIndex} {ω ω' : SampleSpace MixedAlphabetIndex} : coordinatePartition I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

private theorem iffElimCondition {I : Finset MixedAlphabetIndex} {ω ω' : SampleSpace MixedAlphabetIndex} : outsidePartition I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

structure NullCondition (g : Equiv.Perm (SampleSpace MixedAlphabetIndex)) (I B : Finset MixedAlphabetIndex) : Prop where
  atTopAlgebraMap : (coordinatePartition I).move g = coordinatePartition B
  hMoveIdentity : (outsidePartition I).move g = outsidePartition B

namespace NullCondition
variable {g g' : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {I B B' : Finset MixedAlphabetIndex}

theorem mul (h' : NullCondition g' B B') (h : NullCondition g I B) : NullCondition (g' * g) I B' :=
  ⟨by rw [SamplePartition.move_mul, h.atTopAlgebraMap, h'.atTopAlgebraMap], by rw [SamplePartition.move_mul, h.hMoveIdentity, h'.hMoveIdentity]⟩

theorem fderivIdentity (h : NullCondition g I B) : NullCondition g⁻¹ B I :=
  ⟨by rw [← h.atTopAlgebraMap, ← SamplePartition.move_mul, inv_mul_cancel, SamplePartition.tagIdentity_3],
    by rw [← h.hMoveIdentity, ← SamplePartition.move_mul, inv_mul_cancel, SamplePartition.tagIdentity_3]⟩

theorem moveInProof (h : NullCondition g I B) {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I) : (x.move g).IsFiltrationOn B := hx.move h.atTopAlgebraMap h.hMoveIdentity

theorem coeffIff_11 (h : NullCondition g I B) {ω ω' : SampleSpace MixedAlphabetIndex} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← valuationBoundIff, ← valuationBoundIff, ← h.atTopAlgebraMap]
  change coordinatePartition I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [g.symm_apply_apply, g.symm_apply_apply]
end NullCondition

section Swap
variable {u : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {B B' : Finset MixedAlphabetIndex}

private def imageInvFunOn (u : Equiv.Perm (SampleSpace MixedAlphabetIndex)) (B B' : Finset MixedAlphabetIndex) (ω : SampleSpace MixedAlphabetIndex) : SampleSpace MixedAlphabetIndex :=
  fun n => if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n

private theorem iteEqLeftEq_2 {n : MixedAlphabetIndex} (hn : n ∈ B') (ω : SampleSpace MixedAlphabetIndex) : imageInvFunOn u B B' ω n = u ω n :=
  ite_eq_left hn

private theorem iteEqRightDisjointLeftEq (hd : Disjoint B B') {n : MixedAlphabetIndex} (hn : n ∈ B) (ω : SampleSpace MixedAlphabetIndex) :
    imageInvFunOn u B B' ω n = u⁻¹ ω n := by
  rw [imageInvFunOn, ite_eq_right (Finset.disjoint_left.1 hd hn), ite_eq_left hn]

private theorem iteEqRightHnEq {n : MixedAlphabetIndex} (hn : n ∉ B) (hn' : n ∉ B') (ω : SampleSpace MixedAlphabetIndex) :
    imageInvFunOn u B B' ω n = ω n := by
  rw [imageInvFunOn, ite_eq_right hn', ite_eq_right hn]

private theorem involutiveInProof (hu : NullCondition u B B') (hd : Disjoint B B') :
    Function.Involutive (imageInvFunOn u B B') := fun ω => funext fun n => by
  by_cases hn' : n ∈ B'
  · rw [iteEqLeftEq_2 hn', hu.coeffIff_11.2 (fun m hm => iteEqRightDisjointLeftEq hd hm ω) n hn']
    simp
  by_cases hn : n ∈ B
  · rw [iteEqRightDisjointLeftEq hd hn, hu.fderivIdentity.coeffIff_11.2 (fun m hm => iteEqLeftEq_2 hm ω) n hn]
    simp
  · rw [iteEqRightHnEq hn hn', iteEqRightHnEq hn hn']

theorem NullCondition.moveIdentity_8 (hu : NullCondition u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn B → x.move h = x.move u := by
  have inv := involutiveInProof hu hd
  have on : ∀ Y : SamplePartition MixedAlphabetIndex, Y.IsSupportedOn B → Y.move inv.toPerm = Y.move u := fun Y hY => by
    have isOpenMemTarget : ∀ ω, Y (imageInvFunOn u B B' ω) (u⁻¹ ω) := fun ω => hY (valuationBoundIff.2 fun n hn => iteEqRightDisjointLeftEq hd hn ω)
    ext ω ω'
    exact ⟨fun e => Y.trans' (Y.symm' (isOpenMemTarget ω)) (Y.trans' e (isOpenMemTarget ω')),
      fun e => Y.trans' (isOpenMemTarget ω) (Y.trans' e (Y.symm' (isOpenMemTarget ω')))⟩
  have away : (outsidePartition B).move inv.toPerm = outsidePartition B' := by
    ext ω ω'
    change outsidePartition B (imageInvFunOn u B B' ω) (imageInvFunOn u B B' ω') ↔ _
    rw [iffElimCondition, iffElimCondition]
    refine ⟨fun e n hn' => ?_, fun e n hn => ?_⟩
    · by_cases hn : n ∈ B
      · refine hu.coeffIff_11.1 (fun m hm => ?_) n hn
        simpa only [iteEqLeftEq_2 hm] using e m (Finset.disjoint_right.1 hd hm)
      · simpa only [iteEqRightHnEq hn hn'] using e n hn
    · by_cases hn' : n ∈ B'
      · rw [iteEqLeftEq_2 hn', iteEqLeftEq_2 hn']
        exact hu.coeffIff_11.2 (fun m hm => e m (Finset.disjoint_left.1 hd hm)) n hn'
      · rw [iteEqRightHnEq hn hn', iteEqRightHnEq hn hn', e n hn']
  refine ⟨inv.toPerm, ⟨fun ω => iffElimCondition.2 fun n hn => ?_, fun ω ω' e => valuationBoundIff.2 fun n hn => ?_⟩, fun x hx => ?_⟩
  · rw [Finset.notMem_union] at hn
    exact iteEqRightHnEq hn.1 hn.2 ω
  · rw [valuationBoundIff] at e
    change imageInvFunOn u B B' ω n = imageInvFunOn u B B' ω' n
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [iteEqRightDisjointLeftEq hd hn, iteEqRightDisjointLeftEq hd hn]
      exact hu.fderivIdentity.coeffIff_11.2 (fun m hm => e m (Finset.mem_union_right _ hm)) n hn
    · rw [iteEqLeftEq_2 hn, iteEqLeftEq_2 hn]
      exact hu.coeffIff_11.2 (fun m hm => e m (Finset.mem_union_left _ hm)) n hn
  · funext t
    rcases le_or_gt t 0 with ht | ht
    · rw [PartitionPath.move, PartitionPath.move, hx.neg t ht, SamplePartition.moveIdentity_7, SamplePartition.moveIdentity_7, away, hu.hMoveIdentity,
        on (x.restrict B t) le_sup_right]
    · exact on _ (hx.pos t ht)
end Swap

variable {A : Type} {s : Finset A} {u : A → Equiv.Perm (SampleSpace MixedAlphabetIndex)} {B B' : A → Finset MixedAlphabetIndex}

private theorem moveIdentity_38 (hu : ∀ a ∈ s, NullCondition (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a => B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a => B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.ackMembership _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, supportEqAlgebraMap, e⟩ := ih (fun b hb => hu b (Finset.mem_insert_of_mem hb))
      (fun b hb => hd b (Finset.mem_insert_of_mem hb)) (hs.subset (by simp))
    obtain ⟨h₀, hMemInsertSelfMoveIdentity, e₀⟩ := (hu a (Finset.mem_insert_self _ _)).moveIdentity_8 (hd a (Finset.mem_insert_self _ _))
    have matrixInProof_15 : ∀ b ∈ s, Disjoint (B a ∪ B' a) (B b ∪ B' b) := fun b hb =>
      hs (by simp) (by simp [hb]) fun eq => ha (eq ▸ hb)
    rw [Finset.biUnion_insert]
    refine ⟨h₀ * h, (hMemInsertSelfMoveIdentity.mono Finset.subset_union_left).mul (supportEqAlgebraMap.mono Finset.subset_union_right), fun b hb x hx => ?_⟩
    rw [PartitionPath.move_mul]
    rcases Finset.mem_insert.1 hb with rfl | hb'
    · rw [hx.moveEqX supportEqAlgebraMap, e₀ x hx]
      exact (Finset.disjoint_biUnion_left _ _ _).2 fun c hc => (matrixInProof_15 c hc).symm.mono_right Finset.subset_union_left
    · rw [e b hb' x hx]
      exact ((hu b hb).moveInProof hx).moveEqX hMemInsertSelfMoveIdentity ((matrixInProof_15 b hb').mono_right Finset.subset_union_right)

theorem moveIdentity_29 (hu : ∀ a ∈ s, NullCondition (u a) (B a) (B' a)) (hB : (s : Set A).PairwiseDisjoint B)
    (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ h, IsRenaming h ∧ ∀ a ∈ s, ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn (B a) → x.move h = x.move (u a) := by
  obtain ⟨σ, size, -, indepFunGt, fix⟩ := nIdentity_4 (s.biUnion B') (s.biUnion B)
  obtain ⟨τ, supportEqAlgebraMap, -, carry⟩ := renamingEqValuationBound σ (fun n => congrArg (· + 2) (size n)) _ fix
  have matrixInProof_15 : ∀ a ∈ s, ∀ b ∈ s, Disjoint (B a) ((B' b).image σ) := fun a ha b hb =>
    indepFunGt.symm.mono ((Finset.subset_biUnion_of_mem B ha).trans Finset.subset_union_left)
      (Finset.image_subset_image (Finset.subset_biUnion_of_mem B' hb))
  obtain ⟨h, hMoveIdentityImage, e⟩ := moveIdentity_38 (u := fun a => τ * u a) (B' := fun a => (B' a).image σ)
    (fun a ha => NullCondition.mul ⟨(carry _).1, (carry _).2⟩ (hu a ha)) (fun a ha => matrixInProof_15 a ha a ha)
    fun a ha b hb ne => Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_right.2 ⟨hB ha hb ne, matrixInProof_15 a ha b hb⟩, Finset.disjoint_union_right.2
        ⟨(matrixInProof_15 b hb a ha).symm, (Finset.disjoint_image σ.injective).2 (hB' ha hb ne)⟩⟩
  refine ⟨τ⁻¹ * h, IsRenaming.mul ⟨_, supportEqAlgebraMap.fderivIdentity⟩ ⟨_, hMoveIdentityImage⟩, fun a ha x hx => ?_⟩
  rw [PartitionPath.move_mul, e a ha x hx, ← PartitionPath.move_mul, inv_mul_cancel_left]

def NullConditionMoveCondition (φ : PartitionPath MixedAlphabetIndex → PartitionPath MixedAlphabetIndex) (I B : Finset MixedAlphabetIndex) : Prop :=
  ∃ g, IsRenaming g ∧ NullCondition g I B ∧ ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn I → φ x = x.move g

namespace NullConditionMoveCondition
variable {φ φ' : PartitionPath MixedAlphabetIndex → PartitionPath MixedAlphabetIndex} {I B B' : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex}

theorem moveInProof (h : NullConditionMoveCondition φ I B) (hx : x.IsFiltrationOn I) : (φ x).IsFiltrationOn B :=
  let ⟨_, _, carry, e⟩ := h
  e x hx ▸ carry.moveInProof hx

theorem norm (h : NullConditionMoveCondition φ I B) (hx : x.IsFiltrationOn I) : (φ x).norm = x.norm :=
  let ⟨_, supportEqAlgebraMap, _, e⟩ := h
  e x hx ▸ PartitionPath.IsFinitelySupportedFiltration.moveEqNorm ⟨I, hx⟩ supportEqAlgebraMap

theorem comp (h' : NullConditionMoveCondition φ' B B') (h : NullConditionMoveCondition φ I B) : NullConditionMoveCondition (fun x => φ' (φ x)) I B' :=
  let ⟨g, supportEqAlgebraMap, carry, e⟩ := h
  let ⟨g', closedInProof_4, hPointsIdentity, e'⟩ := h'
  ⟨g' * g, closedInProof_4.mul supportEqAlgebraMap, hPointsIdentity.mul carry, fun x hx => by
    rw [PartitionPath.move_mul, ← e x hx, ← e' _ (h.moveInProof hx)]⟩
end NullConditionMoveCondition

theorem imageSupIdentity_2 (c : ℕ) (I : Finset MixedAlphabetIndex) : NullConditionMoveCondition (PartitionPath.mvPolynomialIffAeval_2 c) I (I.image (MixedAlphabetIndex.supIdentity c)) :=
  let ⟨g, valuationBound_2, off, e⟩ := moveIdentity_5 c I
  ⟨g.1, g.2, ⟨valuationBound_2, off⟩, e⟩

theorem moveInProof_4 {m : ℕ} (c : BlockCopies m) (j : Fin m) (k : Fin (c.q j)) :
    NullConditionMoveCondition (PartitionPath.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.move_coordinatePartition j k, c.move_outsidePartition j k⟩, fun _ _ => rfl⟩

theorem moveIdentity_22 {I : A → Finset MixedAlphabetIndex} {φ φ' : A → PartitionPath MixedAlphabetIndex → PartitionPath MixedAlphabetIndex}
    (h : ∀ a ∈ s, NullConditionMoveCondition (φ a) (I a) (B a)) (h' : ∀ a ∈ s, NullConditionMoveCondition (φ' a) (I a) (B' a))
    (hB : (s : Set A).PairwiseDisjoint B) (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ g, IsRenaming g ∧ ∀ a ∈ s, ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn (I a) → (φ a x).move g = φ' a x := by
  choose! g _ carry e using h
  choose! g' _ hPointsIdentity e' using h'
  obtain ⟨r, supportEqAlgebraMap, hr⟩ := moveIdentity_29 (u := fun a => g' a * (g a)⁻¹)
    (fun a ha => (hPointsIdentity a ha).mul (carry a ha).fderivIdentity) hB hB'
  refine ⟨r, supportEqAlgebraMap, fun a ha x hx => ?_⟩
  rw [e a ha x hx, hr a ha _ ((carry a ha).moveInProof hx), ← PartitionPath.move_mul, inv_mul_cancel_right, e' a ha x hx]

end ArithmeticProofFramework.PairwiseDisjointMemSigmaTheory
