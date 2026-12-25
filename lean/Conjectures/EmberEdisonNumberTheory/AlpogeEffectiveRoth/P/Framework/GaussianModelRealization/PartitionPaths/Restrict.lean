module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.RenamingMemFinsetImageTheory
open ElimCondition
set_option linter.unusedSectionVars false
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I I' : Finset N} {g : Equiv.Perm (SampleSpace N)}

abbrev SizeCarrier_5 (I : Finset N) : Type := (n : I) → Fin (CoordinateAlphabet.size (n : N))

def restrictImpl (I : Finset N) (ω : SampleSpace N) : SizeCarrier_5 I := fun n => ω n

def sizeCarrier (I : Finset N) (ω : SampleSpace N) (a : SizeCarrier_5 I) : SampleSpace N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else ω n

theorem valuationBoundIffRestrict {ω ω' : SampleSpace N} : coordinatePartition I ω ω' ↔ restrictImpl I ω = restrictImpl I ω' := Iff.rfl

theorem restrictEqA_2 (ω : SampleSpace N) (a : SizeCarrier_5 I) : restrictImpl I (sizeCarrier I ω a) = a :=
  funext fun n => by simp [restrictImpl, sizeCarrier]

theorem sizeCarrier_4 (ω : SampleSpace N) (a : SizeCarrier_5 I) : outsidePartition I (sizeCarrier I ω a) ω :=
  iffElimCondition.2 fun n hn => by simp [sizeCarrier, hn]

theorem restrictEqA (a : SizeCarrier_5 I) : restrictImpl I (extendByZero I a) = a :=
  funext fun n => by simp [restrictImpl, extendByZero]

theorem renamingInProof_8 (a b : SizeCarrier_5 I) : outsidePartition I (extendByZero I a) (extendByZero I b) :=
  iffElimCondition.2 fun n hn => by simp [extendByZero, hn]

theorem valuationBoundRestrict (ω : SampleSpace N) : coordinatePartition I (extendByZero I (restrictImpl I ω)) ω :=
  valuationBoundIffRestrict.2 (restrictEqA _)

theorem exactsEq_2 {ω ω' : SampleSpace N} (h : coordinatePartition I ω ω') (h' : outsidePartition I ω ω') : ω = ω' := by
  funext n
  by_cases hn : n ∈ I
  exacts [valuationBoundIff.1 h n hn, iffElimCondition.1 h' n hn]

theorem valuationBoundBound_2 (hd : Disjoint I I') : outsidePartition I ≤ coordinatePartition I' :=
  fun _ _ e => valuationBoundIff.2 fun n hn => iffElimCondition.1 e n (Finset.disjoint_right.1 hd hn)

def subInProof_86 (I : Finset N) (g : Equiv.Perm (SampleSpace N)) (a : SizeCarrier_5 I) : SizeCarrier_5 I :=
  restrictImpl I (g (extendByZero I a))

theorem toNNRealIdentity_9 (hg : Renaming g I) (ω : SampleSpace N) : restrictImpl I (g ω) = subInProof_86 I g (restrictImpl I ω) :=
  (hg.2 _ _ (valuationBoundRestrict ω)).symm

theorem injectiveInProof_110 (hg : Renaming g I) : Function.Injective (subInProof_86 I g) := by
  intro a b e
  have hoff : outsidePartition I (g (extendByZero I a)) (g (extendByZero I b)) :=
    (outsidePartition I).trans (hg.1 _) ((outsidePartition I).trans (renamingInProof_8 a b) ((outsidePartition I).symm (hg.1 _)))
  have := g.injective (exactsEq_2 (valuationBoundIffRestrict.2 e) hoff)
  rw [← restrictEqA a, this, restrictEqA]

theorem gIdentity_10 {g' : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (hg' : Renaming g' I)
    (e : subInProof_86 I g = subInProof_86 I g') : g = g' := by
  ext1 ω
  refine exactsEq_2 (valuationBoundIffRestrict.2 ?_) ((outsidePartition I).trans (hg.1 ω) ((outsidePartition I).symm (hg'.1 ω)))
  rw [toNNRealIdentity_9 hg, toNNRealIdentity_9 hg', e]

theorem renamingInProof_2 (hg : Renaming g I) : Renaming g.symm I := by
  refine ⟨fun ω => ?_, fun ω ω' e => injectiveInProof_110 hg ?_⟩
  · simpa using (outsidePartition I).symm (hg.1 (g.symm ω))
  · change subInProof_86 I g (restrictImpl I _) = subInProof_86 I g (restrictImpl I _)
    rw [← toNNRealIdentity_9 hg, ← toNNRealIdentity_9 hg, g.apply_symm_apply, g.apply_symm_apply]
    exact e

def equivPerm_19 (hg : Renaming g I) : Equiv.Perm (SizeCarrier_5 I) :=
  Equiv.ofBijective (subInProof_86 I g) (injectiveInProof_110 hg).bijective_of_finite

theorem valuationBoundEquivPerm (hg : Renaming g I) (a : SizeCarrier_5 I) :
    coordinatePartition I (extendByZero I (equivPerm_19 hg a)) (g (extendByZero I a)) := valuationBoundRestrict _

theorem sizeCarrierIdentity_3 (e : Equiv.Perm (SizeCarrier_5 I)) (ω : SampleSpace N) :
    sizeCarrier I (sizeCarrier I ω (e (restrictImpl I ω))) (e.symm (restrictImpl I (sizeCarrier I ω (e (restrictImpl I ω))))) = ω := by
  refine exactsEq_2 (I := I) (valuationBoundIffRestrict.2 ?_) ((outsidePartition I).trans (sizeCarrier_4 _ _) (sizeCarrier_4 _ _))
  rw [restrictEqA_2, restrictEqA_2, e.symm_apply_apply]

def equivPerm_17 (I : Finset N) (e : Equiv.Perm (SizeCarrier_5 I)) : Equiv.Perm (SampleSpace N) where
  toFun ω := sizeCarrier I ω (e (restrictImpl I ω))
  invFun ω := sizeCarrier I ω (e.symm (restrictImpl I ω))
  left_inv := sizeCarrierIdentity_3 e
  right_inv := sizeCarrierIdentity_3 e.symm

theorem restrictIdentity_3 (e : Equiv.Perm (SizeCarrier_5 I)) (ω : SampleSpace N) :
    restrictImpl I (equivPerm_17 I e ω) = e (restrictImpl I ω) := restrictEqA_2 _ _

theorem renamingEquivPerm_3 (e : Equiv.Perm (SizeCarrier_5 I)) : Renaming (equivPerm_17 I e) I := by
  refine ⟨fun ω => sizeCarrier_4 _ _, fun ω ω' h => valuationBoundIffRestrict.2 ?_⟩
  rw [restrictIdentity_3, restrictIdentity_3, valuationBoundIffRestrict.1 h]

theorem subringIff_2 {Y : SamplePartition N} (hY : Y.IsSupportedOn I) {a a' b b' : SampleSpace N} (ha : coordinatePartition I a a') (hb : coordinatePartition I b b') :
    Y a b ↔ Y a' b' :=
  ⟨fun e => Y.trans (Y.symm (hY ha)) (Y.trans e (hY hb)), fun e => Y.trans (hY ha) (Y.trans e (Y.symm (hY hb)))⟩

theorem moveIdentity_11 (hg : Renaming g I) {Y : SamplePartition N} (hY : Y.IsSupportedOn I) : partitionEntropy I (Y.move g) = partitionEntropy I Y := by
  classical
  have hg' := renamingInProof_2 hg
  unfold partitionEntropy
  refine Fintype.expect_equiv (equivPerm_19 hg') _ _ fun a => ?_
  simp only [Finset.dens]
  congr 5
  refine Finset.card_equiv (equivPerm_19 hg') fun b => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (subringIff_2 hY (valuationBoundEquivPerm hg' a) (valuationBoundEquivPerm hg' b)).symm

theorem existsEquivPerm_4 {X α : Type} [Fintype X] [DecidableEq α] (f f' : X → α)
    (h : ∀ a, (Finset.univ.filter fun b => f b = a).card = (Finset.univ.filter fun b => f' b = a).card) :
    ∃ e : Equiv.Perm X, ∀ b, f' (e b) = f b := by
  have fib (a : α) : {b // f b = a} ≃ {b // f' b = a} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])
  exact ⟨Equiv.ofFiberEquiv fib, Equiv.ofFiberEquiv_map fib⟩

end ArithmeticProofFramework.RenamingMemFinsetImageTheory
