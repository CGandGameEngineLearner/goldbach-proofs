import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.IndependenceAndRenaming.SubmoduleConditionCondition

noncomputable section
namespace ExplicitBounds.DependsOnRenamingTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

private def submoduleInProof_654 (I : Finset MixedAlphabetIndex) (t : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))) (ω : MixedSampleSpace) :
    MixedSampleSpace :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n

private theorem submoduleIdentity_273 {I : Finset MixedAlphabetIndex} {t : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))}
    {ω : MixedSampleSpace} (h : submoduleSize I ω = t) : submoduleInProof_654 I t ω = ω := by
  subst h
  funext n
  unfold submoduleInProof_654
  split_ifs <;> rfl

private theorem dependsOnGtSubmodule {Γ : Type} {E : MixedSampleSpace → Γ} {I K : Finset MixedAlphabetIndex}
    (hE : DependsOn E ((I ∪ K : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex))
    (t : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))) :
    DependsOn (fun ω => E (submoduleInProof_654 I t ω)) (K : Set MixedAlphabetIndex) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold submoduleInProof_654
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)

private theorem submoduleSizePos_2 (I : Finset MixedAlphabetIndex) (t : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))) :
    0 < eventProbability (fun ω => submoduleSize I ω = t) :=
  ExportDependsOnTheory.valuePos_22 ((ExportDependsOnTheory.locSubmoduleSize I).comp (· = t)) (ω := extendByZero I t)
    (ExportDependsOnTheory.submoduleSizeEqX I t)

theorem disjointMonoRight_2 : SubmoduleSubgroupEquivCondition_12 := by
  intro Γ E I K K' g hDisjointEqDisjointUnionRight hKInclusion hDepPos_3 hex hind
  classical
  have hIK : Disjoint I K := hDisjointEqDisjointUnionRight.mono_right Finset.subset_union_left
  have hgIImpl : moveVar g (submoduleSize I) = submoduleSize I :=
    Renaming.zIdentity_2 (EquivPermCondition.renaming hex).1 hDisjointEqDisjointUnionRight.symm (ExportDependsOnTheory.dependsOnSubmoduleSize I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))),
      DependsOn (fun ω => E (submoduleInProof_654 I t ω) = b) (K : Set MixedAlphabetIndex) := fun b t =>
    ExportDependsOnTheory.dependsOnInProof_3 (dependsOnGtSubmodule hDepPos_3 t)
      (ExportDependsOnTheory.dependsOnGt _ (· = b))
  have hgB : ∀ (a : Γ) (t : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))),
      DependsOn (moveVar g fun ω => E (submoduleInProof_654 I t ω) = a) (K' : Set MixedAlphabetIndex) := fun a t => by
    simpa using EquivPermCondition.dependsOnInProof_4 hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (submoduleInProof_654 I t ω) = a) (by simpa using hB a t)
  have hT : ∀ t : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex)),
      DependsOn (fun ω => submoduleSize I ω = t) (I : Set MixedAlphabetIndex) := fun t =>
    ExportDependsOnTheory.dependsOnInProof_3 (ExportDependsOnTheory.dependsOnSubmoduleSize I)
      (ExportDependsOnTheory.dependsOnGt _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))),
      eventProbability (fun ω => E (submoduleInProof_654 I t ω) = b) = eventProbability (fun ω => E ω = b) := fun b t => by
    have h : eventProbability (fun ω => E ω = b ∧ submoduleSize I ω = t) =
        eventProbability (fun ω => submoduleSize I ω = t) * eventProbability (fun ω => E (submoduleInProof_654 I t ω) = b) := by
      rw [← ExportDependsOnTheory.mulIdentity_115 (hT t) (hB b t) hIK]
      exact ExportDependsOnTheory.propextSubmoduleEq fun ω =>
        ⟨fun ⟨e, x⟩ => ⟨x, by rwa [submoduleIdentity_273 x]⟩,
          fun ⟨x, e⟩ => ⟨by rwa [submoduleIdentity_273 x] at e, x⟩⟩
    exact mul_left_cancel₀ (submoduleSizePos_2 I t).ne'
      (h.symm.trans ((hind.2.2 b t).trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))),
      eventProbability (fun ω => submoduleSize I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) =
        eventProbability (fun ω => submoduleSize I ω = t) * (eventProbability (fun ω => E ω = a) * eventProbability (fun ω => E ω = b)) :=
      fun a b t => by
    have hKK' : DependsOn (fun ω => E (submoduleInProof_654 I t ω) = b ∧
        moveVar g (fun ω => E (submoduleInProof_654 I t ω) = a) ω) ((K ∪ K' : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
      fun ω ω' e =>
        congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
          (hgB a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have mvPolynomialInProof_404 : eventProbability (fun ω => submoduleSize I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) =
        eventProbability (fun ω => submoduleSize I ω = t ∧
          (E (submoduleInProof_654 I t ω) = b ∧ moveVar g (fun ω => E (submoduleInProof_654 I t ω) = a) ω)) := by
      refine ExportDependsOnTheory.propextSubmoduleEq fun ω => and_congr_right fun x => ?_
      have x' : submoduleSize I (g.1.symm ω) = t := (congrFun hgIImpl ω).trans x
      have hg : (moveVar g E ω = a) ↔ moveVar g (fun ω => E (submoduleInProof_654 I t ω) = a) ω := by
        change E (g.1.symm ω) = a ↔ E (submoduleInProof_654 I t (g.1.symm ω)) = a
        rw [submoduleIdentity_273 x']
      rw [hg, submoduleIdentity_273 x, and_comm]
    rw [mvPolynomialInProof_404, ExportDependsOnTheory.mulIdentity_115 (hT t) hKK' hDisjointEqDisjointUnionRight,
      ExportDependsOnTheory.mulIdentity_115 (hB b t) (hgB a t) hKInclusion.symm,
      locIdentity_2 g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (eventProbability fun ω => E ω = b)]
  have valuationLtOne_7 : ∀ a b : Γ, eventProbability (fun ω => moveVar g E ω = a ∧ E ω = b) =
      eventProbability (fun ω => E ω = a) * eventProbability (fun ω => E ω = b) := fun a b => by
    have hLoc : Loc (fun ω => moveVar g E ω = a ∧ E ω = b) :=
      ((hind.1.locInProof g).evalEqZero hind.1).comp fun x => x.1 = a ∧ x.2 = b
    rw [← ExportDependsOnTheory.sumIdentity_27 (ExportDependsOnTheory.locSubmoduleSize I) hLoc (s := Finset.univ)
        fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      ExportDependsOnTheory.iccEqW (ExportDependsOnTheory.locSubmoduleSize I) fun _ => Finset.mem_univ _, one_mul]
  have law : ∀ a : Γ, eventProbability (fun ω => moveVar g E ω = a) = eventProbability (fun ω => E ω = a) := fun a =>
    locIdentity_2 g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.locInProof g, hind.1, fun a b => by rw [valuationLtOne_7, law]⟩,
    (hind.1.locInProof g).evalEqZero hind.1, ExportDependsOnTheory.locSubmoduleSize I, fun ⟨a, b⟩ t => ?_⟩
  have pairInProof_27 : eventProbability (fun ω => pairVariables (moveVar g E) E ω = (a, b) ∧ submoduleSize I ω = t) =
      eventProbability (fun ω => submoduleSize I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) :=
    ExportDependsOnTheory.propextSubmoduleEq fun ω => by rw [Prod.ext_iff, and_comm]
  have hAdjoinEqBy_4 : eventProbability (fun ω => pairVariables (moveVar g E) E ω = (a, b)) =
      eventProbability (fun ω => moveVar g E ω = a ∧ E ω = b) :=
    ExportDependsOnTheory.propextSubmoduleEq fun ω => Prod.ext_iff
  rw [pairInProof_27, hAdjoinEqBy_4, triple, valuationLtOne_7, mul_comm]

theorem lawLoc : MetricSpaceMulActionCondition_2 := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have law : SameLaw (moveVar g E) (moveVar g' E) := fun c =>
    (ExportDependsOnTheory.locInProof_6 h1.2.1 g c).trans (ExportDependsOnTheory.locInProof_6 h1.2.1 g' c).symm
  obtain ⟨γ, hγ, hSplittingField_2⟩ := ExportDependsOnTheory.residualByPowEqDecayLog (h1.1.evalEqZero h1.2.1) (h2.1.evalEqZero h2.2.1)
    (ExportDependsOnTheory.extIffHE h1 h2 law fun _ => rfl)
  have hk : moveVar (g'⁻¹ * γ * g) E = E := by
    funext ω
    change E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine (congrFun hγ (g'.1 ω)).trans ?_
    change E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have hCardLeG_3 : γ • g • w = g' • w := by
    simpa [mul_smul] using congrArg (g' • ·) (hfix _ hk)
  rw [← dist_smul γ w (g • w), hfix γ hSplittingField_2, hCardLeG_3]

end ExplicitBounds.DependsOnRenamingTheory
