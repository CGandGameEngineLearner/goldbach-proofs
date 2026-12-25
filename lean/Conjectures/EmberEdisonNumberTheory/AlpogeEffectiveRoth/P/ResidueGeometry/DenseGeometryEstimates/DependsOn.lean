import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition

noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem dependsOnInProof_7 : SubmoduleIndepCondition_2 := by
  intro Γ Δ Θ T Z E h hE
  obtain ⟨I, hI⟩ := (h.1.evalEqZero h.2.1).evalEqZero hE
  have natDegreeLeIffCoeffEqZeroCoeffEq : DependsOn T (I : Set MixedAlphabetIndex) := fun _ _ e => congrArg (fun x => x.1.1) (hI e)
  have derivationInProof_3 : DependsOn Z (I : Set MixedAlphabetIndex) := fun _ _ e => congrArg (fun x => x.1.2) (hI e)
  have hDependsOnIdentity_7 : DependsOn (pairVariables E T) (I : Set MixedAlphabetIndex) := fun _ _ e =>
    Prod.ext (congrArg Prod.snd (hI e)) (congrArg (fun x => x.1.1) (hI e))
  obtain ⟨σ, I', indepFunGt, hσ⟩ := existsDisjoint I ∅
  have hDependsOnEqBy_3 : DependsOn (moveVar σ Z) (I' : Set MixedAlphabetIndex) := by
    simpa using hσ.dependsOnInProof_4 (Finset.disjoint_empty_left _) (Z := Z) (by simpa using derivationInProof_3)
  have disjointSpan : Disjoint I I' := (indepFunGt.mono_right Finset.subset_union_left).symm
  have law : SameLaw (pairVariables T (moveVar σ Z)) (pairVariables T Z) :=
    ExportDependsOnTheory.extIffHE (indepInProof natDegreeLeIffCoeffEqZeroCoeffEq hDependsOnEqBy_3 disjointSpan) h (fun _ => rfl)
      (ExportDependsOnTheory.locInProof_6 h.2.1 σ)
  obtain ⟨g, hg⟩ := conj' (h.1.evalEqZero (h.2.1.locInProof σ)) (h.1.evalEqZero h.2.1) law
  have hT : moveVar g T = T := congrArg (fun W ω => (W ω).1) hg
  have hZImpl : moveVar g (moveVar σ Z) = Z := congrArg (fun W ω => (W ω).2) hg
  refine ⟨g, hT, ?_⟩
  have key := (indepInProof hDependsOnIdentity_7 hDependsOnEqBy_3 disjointSpan).locInProof g
  rwa [show moveVar g (pairVariables E T) = pairVariables (moveVar g E) (moveVar g T) from rfl, hT, hZImpl] at key

end Arithmetic.E.DenseGeometryEstimates
