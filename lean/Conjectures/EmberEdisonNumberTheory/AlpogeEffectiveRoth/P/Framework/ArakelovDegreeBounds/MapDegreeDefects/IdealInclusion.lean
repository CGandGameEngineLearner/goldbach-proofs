module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.EvalDistinctIdentity

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.WordSumSumSumCommTheory
open ArithmeticGaussianGeometry

structure FamIsClosedIInterData (A : ArithmeticGaussianGeometry) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  S : A.M.Sub ι
  word : A.IsStepGenerated S
attribute [instance] FamIsClosedIInterData.fin

variable {A : ArithmeticGaussianGeometry} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

instance (A : ArithmeticGaussianGeometry) : Setoid (FamIsClosedIInterData A) where
  r x y := ∃ e : x.ι ≃ y.ι, reindexSubspace e x.S = y.S
  iseqv := {
    refl := fun x => ⟨.refl _, equivEqS _⟩
    symm := fun ⟨e, h⟩ => ⟨e.symm, by rw [← h, sIdentityEq, e.self_trans_symm, equivEqS]⟩
    trans := fun ⟨e, h⟩ ⟨f, h'⟩ => ⟨e.trans f, by rw [← sIdentityEq, h, h']⟩ }

def subsemiringDep (A : ArithmeticGaussianGeometry) : Type 1 := Quotient (inferInstance : Setoid (FamIsClosedIInterData A))

def idealInclusion (S : A.M.Sub ι) (h : A.IsStepGenerated S) : subsemiringDep A := Quotient.mk _ ⟨ι, S, h⟩

theorem idealInclusionIffLow {S : A.M.Sub ι} {S' : A.M.Sub κ} {h h'} : idealInclusion S h = idealInclusion S' h' ↔ ∃ e : ι ≃ κ, reindexSubspace e S = S' :=
  Quotient.eq

theorem idealInclusionIdentity_11 (e : ι ≃ κ) {S : A.M.Sub ι} (h : A.IsStepGenerated S) (h') : idealInclusion (reindexSubspace e S) h' = idealInclusion S h :=
  (idealInclusionIffLow.2 ⟨e, rfl⟩).symm

theorem clsIdentity {S S' : A.M.Sub ι} (e : S = S') (h h') : idealInclusion S h = idealInclusion S' h' := by subst e; rfl

@[elab_as_elim]
theorem subsemiringDep.adjoinEqTop {P : subsemiringDep A → Prop} (h : ∀ (ι : Type) [Fintype ι] (S : A.M.Sub ι) (h : A.IsStepGenerated S), P (idealInclusion S h))
    (a : subsemiringDep A) : P a := Quotient.ind (fun x => h x.ι x.S x.word) a

theorem wordInProof_6 ⦃x x' : FamIsClosedIInterData A⦄ (h : x ≈ x') ⦃y y' : FamIsClosedIInterData A⦄ (h' : y ≈ y') :
    (⟨_, directSumSubspace x.S y.S, submoduleSystemDirectSumSubmodules x.word y.word⟩ : FamIsClosedIInterData A) ≈ ⟨_, directSumSubspace x'.S y'.S, submoduleSystemDirectSumSubmodules x'.word y'.word⟩ := by
  obtain ⟨e, h⟩ := h
  obtain ⟨f, h'⟩ := h'
  exact ⟨e.sumCongr f, by rw [sumCongrIdentity, h, h']⟩

instance : Add (subsemiringDep A) := ⟨Quotient.map₂ (fun x y => ⟨_, directSumSubspace x.S y.S, submoduleSystemDirectSumSubmodules x.word y.word⟩) wordInProof_6⟩
instance : Zero (subsemiringDep A) := ⟨idealInclusion (⊥ : A.M.Sub Empty) subInProof_21⟩

theorem idealInclusionIdentity_13 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.IsStepGenerated S) (h' : A.IsStepGenerated S') (h'') :
    idealInclusion (directSumSubspace S S') h'' = idealInclusion S h + idealInclusion S' h' := rfl

theorem subsemiringDep.addIdentity_185 (a b : subsemiringDep A) : a + b = b + a := by
  induction a using subsemiringDep.adjoinEqTop
  induction b using subsemiringDep.adjoinEqTop
  exact idealInclusionIffLow.2 ⟨_, sumCommIdentity _ _⟩

theorem subsemiringDep.addIdentity_183 (a b c : subsemiringDep A) : a + b + c = a + (b + c) := by
  induction a using subsemiringDep.adjoinEqTop
  induction b using subsemiringDep.adjoinEqTop
  induction c using subsemiringDep.adjoinEqTop
  exact idealInclusionIffLow.2 ⟨_, sumAssocEqS _ _ _⟩

theorem idealInclusionEqA [IsEmpty ι] {S : A.M.Sub ι} (h : A.IsStepGenerated S) (a : subsemiringDep A) : idealInclusion S h + a = a := by
  induction a using subsemiringDep.adjoinEqTop
  exact idealInclusionIffLow.2 ⟨_, emptySumIdentity _ _⟩

instance : AddCommMonoid (subsemiringDep A) where
  add_assoc := subsemiringDep.addIdentity_183
  add_comm := subsemiringDep.addIdentity_185
  zero_add := idealInclusionEqA _
  add_zero a := (subsemiringDep.addIdentity_185 a 0).trans (idealInclusionEqA _ a)
  nsmul := nsmulRec

theorem idealInclusionEqZero [IsEmpty ι] {S : A.M.Sub ι} (h : A.IsStepGenerated S) : idealInclusion S h = 0 :=
  (add_zero _).symm.trans (idealInclusionEqA h 0)

theorem actApp_6 (g : renamingGroup MixedAlphabetIndex) ⦃x y : FamIsClosedIInterData A⦄ (h : x ≈ y) :
    (⟨_, (A.act.hom g).app _ x.S, actApp g x.word⟩ : FamIsClosedIInterData A) ≈ ⟨_, (A.act.hom g).app _ y.S, actApp g y.word⟩ := by
  obtain ⟨e, h⟩ := h
  exact ⟨e, ((A.act.hom g).app_map _ _).symm.trans (congrArg _ h)⟩

instance : SMul (renamingGroup MixedAlphabetIndex) (subsemiringDep A) :=
  ⟨fun g => Quotient.map (fun x => ⟨_, (A.act.hom g).app _ x.S, actApp g x.word⟩) (actApp_6 g)⟩

theorem idealInclusionIdentity_10 (g : renamingGroup MixedAlphabetIndex) {S : A.M.Sub ι} (h : A.IsStepGenerated S) :
    g • idealInclusion S h = idealInclusion ((A.act.hom g).app ι S) (actApp g h) := rfl

instance : MulAction (renamingGroup MixedAlphabetIndex) (subsemiringDep A) where
  one_smul a := by
    induction a using subsemiringDep.adjoinEqTop
    exact clsIdentity (A.act.one _ _) _ _
  mul_smul g h a := by
    induction a using subsemiringDep.adjoinEqTop
    exact clsIdentity (A.act.mul g h _ _) _ _

theorem subsemiringDep.addIdentity_184 (g : renamingGroup MixedAlphabetIndex) (a b : subsemiringDep A) : g • (a + b) = g • a + g • b := by
  induction a using subsemiringDep.adjoinEqTop
  induction b using subsemiringDep.adjoinEqTop
  exact clsIdentity (appIdentity_23 _ _ _) _ _

end ArithmeticProofFramework.WordSumSumSumCommTheory
