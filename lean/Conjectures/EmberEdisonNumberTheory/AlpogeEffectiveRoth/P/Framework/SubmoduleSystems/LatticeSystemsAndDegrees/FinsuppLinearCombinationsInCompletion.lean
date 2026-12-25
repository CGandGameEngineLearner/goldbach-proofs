module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.GrothendieckAddGroupSuccNsmul
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.GramEqDet
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.RenamingGroup
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.PartitionConditions.FoundationsLemmas

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.WordSumSumSumCommTheory
open ArithmeticGaussianGeometry

variable {A : ArithmeticGaussianGeometry}

abbrev mvPolynomialIdentity (a : subsemiringDep A) : subsemiringDep A →₀ ℤ := Finsupp.single a 1

inductive SubsemiringDepNegStepMoveCases (A : ArithmeticGaussianGeometry) : (subsemiringDep A →₀ ℤ) → ℝ → Prop
  | neg (t : subsemiringDep A) : SubsemiringDepNegStepMoveCases A (-mvPolynomialIdentity t) 0
  | step {U : A.M.Sub Unit} (hU : U ∈ A.stepSubspaces) :
      SubsemiringDepNegStepMoveCases A (mvPolynomialIdentity (idealInclusion U (submoduleSystemGen hU))) (-Real.binEntropy (FiniteMassSubmoduleSystem.rank U))
  | add (a b : subsemiringDep A) : SubsemiringDepNegStepMoveCases A (mvPolynomialIdentity (a + b) - (mvPolynomialIdentity a + mvPolynomialIdentity b)) 0
  | sub (a b : subsemiringDep A) : SubsemiringDepNegStepMoveCases A (mvPolynomialIdentity a + mvPolynomialIdentity b - mvPolynomialIdentity (a + b)) 0
  | evalDistinct {ι κ : Type} [Fintype ι] [Fintype κ] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
      {S : A.M.Sub ι} (h : A.IsStepGenerated S) : SubsemiringDepNegStepMoveCases A (mvPolynomialIdentity (idealInclusion (rationalImage g S) (subInProof_16 _ h)) - mvPolynomialIdentity (idealInclusion S h))
        (A.globalImageDefect g S - FiniteMassSubmoduleSystem.rank S * Real.log (maxEntryNatAbs g) - logRowSupportCost g)
  | cut {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)} (h : A.IsStepGenerated S) :
      SubsemiringDepNegStepMoveCases A (mvPolynomialIdentity (idealInclusion (flat S) (comapSubmoduleSub _ h)) + mvPolynomialIdentity (idealInclusion (firstProjection S) (subInProof_16 _ h)) - mvPolynomialIdentity (idealInclusion S h))
        (A.globalImageDefect (projLeftMatrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2)

theorem actMembership_2 (g : renamingGroup MixedAlphabetIndex) {U : A.M.Sub Unit} (hU : U ∈ A.stepSubspaces) : (A.act.hom g).app Unit U ∈ A.stepSubspaces := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  exact ⟨x.move g.1, a, hx.move g.2, A.act_step_eq_step_move g x a hx⟩

def move (g : renamingGroup MixedAlphabetIndex) : (subsemiringDep A →₀ ℤ) →+ (subsemiringDep A →₀ ℤ) := Finsupp.mapDomain.addMonoidHom (g • ·)

theorem moveIdentity_35 (g : renamingGroup MixedAlphabetIndex) (a : subsemiringDep A) : move g (mvPolynomialIdentity a) = mvPolynomialIdentity (g • a) := Finsupp.mapDomain_single

theorem SubsemiringDepNegStepMoveCases.move (g : renamingGroup MixedAlphabetIndex) {c : subsemiringDep A →₀ ℤ} {γ : ℝ} (h : SubsemiringDepNegStepMoveCases A c γ) : SubsemiringDepNegStepMoveCases A (move g c) γ := by
  cases h with
  | neg t => simpa only [map_neg, moveIdentity_35] using SubsemiringDepNegStepMoveCases.neg (g • t)
  | step hU => simpa only [moveIdentity_35, idealInclusionIdentity_10, A.rank_act] using SubsemiringDepNegStepMoveCases.step (actMembership_2 g hU)
  | add a b => simpa only [map_sub, map_add, moveIdentity_35, subsemiringDep.addIdentity_184] using SubsemiringDepNegStepMoveCases.add (g • a) (g • b)
  | sub a b => simpa only [map_sub, map_add, moveIdentity_35, subsemiringDep.addIdentity_184] using SubsemiringDepNegStepMoveCases.sub (g • a) (g • b)
  | evalDistinct hg h =>
    simpa only [map_sub, moveIdentity_35, idealInclusionIdentity_10, SubmoduleSystem.Hom.app_map, actIdentity_3, A.rank_act] using SubsemiringDepNegStepMoveCases.evalDistinct hg (actApp g h)
  | cut h =>
    simpa only [map_sub, map_add, moveIdentity_35, idealInclusionIdentity_10, SubmoduleSystem.Hom.app_map, SubmoduleSystem.Hom.app_comap, actIdentity_3]
      using SubsemiringDepNegStepMoveCases.cut (actApp g h)

def ElimRowCondition (A : ArithmeticGaussianGeometry) : Type 1 := {r : (subsemiringDep A →₀ ℤ) × ℝ // SubsemiringDepNegStepMoveCases A r.1 r.2}

instance : SMul (renamingGroup MixedAlphabetIndex) (ElimRowCondition A) := ⟨fun g r => ⟨(move g r.1.1, r.1.2), r.2.move g⟩⟩

theorem tagIdentity_3 (c : subsemiringDep A →₀ ℤ) : move 1 c = c := by
  simp only [move, one_smul]
  exact Finsupp.mapDomain_id

theorem move_mul (g h : renamingGroup MixedAlphabetIndex) (c : subsemiringDep A →₀ ℤ) : move (g * h) c = move g (move h c) := by
  simp only [move, mul_smul]
  exact Finsupp.mapDomain_comp (f := (h • ·)) (g := (g • ·))

instance : MulAction (renamingGroup MixedAlphabetIndex) (ElimRowCondition A) where
  one_smul _ := Subtype.ext (Prod.ext (tagIdentity_3 _) rfl)
  mul_smul g h _ := Subtype.ext (Prod.ext (move_mul g h _) rfl)

def tosubmoduleCompletion : (subsemiringDep A →₀ ℤ) →+ submoduleCompletion A := (Finsupp.linearCombination ℤ grImpl).toAddMonoidHom

theorem finsuppLinearCombinationSingleEq (a : subsemiringDep A) : tosubmoduleCompletion (mvPolynomialIdentity a) = grImpl a := (Finsupp.linearCombination_single ℤ 1 a).trans (one_smul _ _)

theorem SubsemiringDepNegStepMoveCases.negMapNeg {c : subsemiringDep A →₀ ℤ} {γ : ℝ} (h : SubsemiringDepNegStepMoveCases A c γ) : SubmoduleCondition_48 (tosubmoduleCompletion c) γ := by
  cases h with
  | neg t => simpa only [map_neg, finsuppLinearCombinationSingleEq] using SubmoduleCondition_48.existsCharZeroIsAlgClosed t
  | step hU => simpa only [finsuppLinearCombinationSingleEq] using SubmoduleCondition_48.indepFunGt (.polynomialIdentity_2 hU)
  | add a b => simpa only [map_sub, map_add, finsuppLinearCombinationSingleEq, sub_self] using SubmoduleCondition_48.aevalIff
  | sub a b => simpa only [map_sub, map_add, finsuppLinearCombinationSingleEq, sub_self] using SubmoduleCondition_48.aevalIff
  | evalDistinct hg h => simpa only [map_sub, finsuppLinearCombinationSingleEq] using SubmoduleCondition_48.optionEquivLeftEqAeval_3 (.evalDistinct hg h)
  | cut h => simpa only [map_sub, map_add, finsuppLinearCombinationSingleEq] using SubmoduleCondition_48.optionEquivLeftEqAeval_3 (.aevalEqRange h)

def matrixInProof_74 (r : ElimRowCondition A) : subsemiringDep A →₀ ℤ := r.1.1

theorem addIdentity_7 (n n' : ElimRowCondition A →₀ ℕ) : AddSubmonoidNsmulMemTheory.gramEqDet matrixInProof_74 (n + n') = AddSubmonoidNsmulMemTheory.gramEqDet matrixInProof_74 n + AddSubmonoidNsmulMemTheory.gramEqDet matrixInProof_74 n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem finsuppIdentity_3 (r : ElimRowCondition A) (k : ℕ) : AddSubmonoidNsmulMemTheory.gramEqDet matrixInProof_74 (Finsupp.single r k) = k • matrixInProof_74 r :=
  Finsupp.sum_single_index (zero_smul _ _)

theorem matrixGtMul_3 (n : ElimRowCondition A →₀ ℕ) : SubmoduleCondition_48 (tosubmoduleCompletion (AddSubmonoidNsmulMemTheory.gramEqDet matrixInProof_74 n)) (n.sum fun r k => (k : ℝ) * r.1.2) := by
  induction n using Finsupp.induction_linear with
  | zero => simpa [AddSubmonoidNsmulMemTheory.gramEqDet] using SubmoduleCondition_48.aevalIff
  | add n n' h h' =>
    rw [addIdentity_7, map_add, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
    exact h.add h'
  | single r k =>
    rw [finsuppIdentity_3, map_nsmul, Finsupp.sum_single_index (by simp)]
    exact r.2.negMapNeg.valuationLeSize k

def MatrixCondition_64 (c : subsemiringDep A →₀ ℤ) : Prop := ∃ n, AddSubmonoidNsmulMemTheory.gramEqDet matrixInProof_74 n = c

theorem SubsemiringDepNegStepMoveCases.matrixCondition_46 {c : subsemiringDep A →₀ ℤ} {γ : ℝ} (h : SubsemiringDepNegStepMoveCases A c γ) : MatrixCondition_64 c :=
  ⟨Finsupp.single ⟨(c, γ), h⟩ 1, (finsuppIdentity_3 _ _).trans (one_smul _ _)⟩

theorem MatrixCondition_64.add {c c' : subsemiringDep A →₀ ℤ} (h : MatrixCondition_64 c) (h' : MatrixCondition_64 c') : MatrixCondition_64 (c + c') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  exact ⟨n + n', addIdentity_7 n n'⟩

theorem matrixCondition_57 (a : subsemiringDep A) : MatrixCondition_64 (mvPolynomialIdentity a) := by
  induction a using subsemiringDep.adjoinEqTop with | _ ι S h
  refine closedSub (P := fun ι _ S => ∀ h : A.IsStepGenerated S, MatrixCondition_64 (mvPolynomialIdentity (idealInclusion S h))) ?_ ?_ ?_ ?_ ?_ h h
  · exact fun U hU _ => (SubsemiringDepNegStepMoveCases.step hU).matrixCondition_46
  · intro ι κ _ _ S S' h h' ih ih' _
    have := (SubsemiringDepNegStepMoveCases.add (idealInclusion S h) (idealInclusion S' h')).matrixCondition_46.add ((ih h).add (ih' h'))
    rwa [sub_add_cancel] at this
  · intro ι κ _ _ e S h ih _
    rw [idealInclusionIdentity_11 e h]
    exact ih h
  · intro ι κ _ _ g S h hg ih _
    have := (SubsemiringDepNegStepMoveCases.evalDistinct hg h).matrixCondition_46.add (ih h)
    rwa [sub_add_cancel] at this
  · intro ι κ _ _ S h ih
    have := (SubsemiringDepNegStepMoveCases.cut h).matrixCondition_46.add (ih h)
    rw [sub_add_cancel] at this
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · have h₁ := this.add (SubsemiringDepNegStepMoveCases.neg (idealInclusion (firstProjection S) (subInProof_16 _ h))).matrixCondition_46
      rwa [add_neg_cancel_right] at h₁
    · have h₁ := this.add (SubsemiringDepNegStepMoveCases.neg (idealInclusion (flat S) (comapSubmoduleSub _ h))).matrixCondition_46
      rwa [add_neg_cancel_comm] at h₁

theorem aevalIdentity_30 (A : ArithmeticGaussianGeometry) : ∃ f : subsemiringDep A → ℝ, (∀ (g : renamingGroup MixedAlphabetIndex) a, f (g • a) = f a) ∧
    ∃ φ : (subsemiringDep A →₀ ℤ) →+ ℝ, (∀ a, φ (mvPolynomialIdentity a) = f a) ∧ ∀ c γ, SubsemiringDepNegStepMoveCases A c γ → γ ≤ φ c := by
  obtain ⟨f, hf, hg⟩ := AddSubmonoidNsmulMemTheory.sumIdentity_166 (G := renamingGroup MixedAlphabetIndex) renamingGroup.adjoinIntegralClosure_2
    (matrixInProof_74 (A := A)) (fun r => r.1.2)
    (fun g r b => Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _) (fun _ _ => rfl)
    (fun n hn => SubmoduleCondition_48.eNonpos (A := A) (by simpa only [hn, map_zero] using matrixGtMul_3 n))
    matrixCondition_57 (fun b => (SubsemiringDepNegStepMoveCases.neg b).matrixCondition_46)
  refine ⟨f, hg, (Finsupp.linearCombination ℤ f).toAddMonoidHom, fun a => by simp, fun c γ h => ?_⟩
  simpa [Finsupp.linearCombination_apply, matrixInProof_74] using hf ⟨(c, γ), h⟩

end ArithmeticProofFramework.WordSumSumSumCommTheory
