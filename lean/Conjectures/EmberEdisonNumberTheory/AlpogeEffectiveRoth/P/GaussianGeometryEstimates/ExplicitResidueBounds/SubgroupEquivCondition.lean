import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.ZModCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Box
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.PrimesResSubmoduleErrData

open MeasureTheory
noncomputable section
namespace ExplicitBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits

def DependsOnSubgroupEquivCondition : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → submoduleInProof_63) (I : Finset MixedAlphabetIndex)
  (π : ℝ), (∀ α, DependsOn (Z α) (I : Set MixedAlphabetIndex)) → (∀ α, DependsOn (Z' α) (I : Set MixedAlphabetIndex)) →
  fderivEqAdd (measureInProof_12 Z) (measureInProof_12 Z') ≤ π →
  ∃ g : subgroupEquiv, Renaming g.1 I ∧ ExplicitBoundsCondition (submoduleInProof_91 g Z) Z' π

def LocSubgroupEquivCondition : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → submoduleInProof_63) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → fderivEqAdd (measureInProof_12 Z) (measureInProof_12 Z') ≤ π →
  ∃ g : subgroupEquiv, ExplicitBoundsCondition (submoduleInProof_91 g Z) Z' π

def SubgroupEquivLocCondition_4 : Prop := ∀ (X : submoduleInProof_63) (x π : ℝ), PosCardLeCardVectorData X x π → 0 ≤ x →
  ∃ g : subgroupEquiv, eventProbability (fun ω => moveVar g (ResidueGeometry.submoduleInProof_60 x 0) ω ≠ X ω) ≤ π

def SubgroupEquivCondition_3 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → submoduleInProof_63)
  (z : σ → ℝ) (π π' : ℝ), LocMeasureCondition_4 Z z π → LocMeasureCondition_4 Z' z π' →
  ∃ g : subgroupEquiv, ExplicitBoundsCondition (submoduleInProof_91 g Z) Z' (π + π')

private theorem unfoldLeOfEqOfLe {σ : Type} (g : subgroupEquiv) (Z Z' : σ → submoduleInProof_63) (π : ℝ)
    (h : productUniformMeasure.real {ω | moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) :
    ExplicitBoundsCondition (submoduleInProof_91 g Z) Z' π := by
  unfold ExplicitBoundsCondition eventProbability
  refine le_of_eq_of_le (congrArg productUniformMeasure.real (Set.ext fun ω => ?_)) h
  simp only [Set.mem_ofPred_eq, Ne, funext_iff, not_forall]
  rfl

private instance instIsProbabilityMeasureInProof {σ : Type} (Z : σ → submoduleInProof_63) :
    IsProbabilityMeasure (measureInProof_12 Z) := by
  unfold measureInProof_12
  infer_instance

theorem hZDependsOn_2 : DependsOnSubgroupEquivCondition := by
  intro σ _ Z Z' I π hZImpl hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set MixedAlphabetIndex) := fun _ _ e => funext fun α => hZImpl α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set MixedAlphabetIndex) := fun _ _ e => funext fun α => hZ' α e
  have m := measurableInProof ⟨I, d⟩
  have m' := measurableInProof ⟨I, d'⟩
  obtain ⟨g, hg, hoff⟩ := ResidueGeometry.renamingBound d d' (ε := π) fun A => by
    have := realBound (measureInProof_12 Z) (measureInProof_12 Z') A
    rw [measureInProof_12, measureInProof_12, map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, unfoldLeOfEqOfLe g Z Z' π hoff⟩

theorem hZRealBound : LocSubgroupEquivCondition := by
  intro σ _ Z Z' π hZImpl hZ' hπ
  obtain ⟨g, hg⟩ := realBound_2 (ResidueGeometry.Loc.productSubmodules hZImpl) (ResidueGeometry.Loc.productSubmodules hZ')
  exact ⟨g, unfoldLeOfEqOfLe g Z Z' π (hg.trans hπ)⟩

theorem analyticAtLoc : SubgroupEquivLocCondition_4 := by
  intro X x π hX hx
  have analyticAtInProof := BoundedDegreeCondition.locInProof_9 x
  obtain ⟨g, hg⟩ := realBound_2 analyticAtInProof hX.1
  refine ⟨g, hg.trans ?_⟩
  refine (addBound_17 _ (measureInProof_4 x) _).trans ?_
  rw [absSubCommMeasureEq (measureInProof_4 x)]
  linarith [BoundedDegreeCondition.measureNonpos hx, hX.2]

theorem hZAddBound : SubgroupEquivCondition_3 := by
  intro σ _ Z Z' z π π' hZImpl hZ'
  refine hZRealBound Z Z' (π + π') hZImpl.1 hZ'.1 ?_
  refine (addBound_17 _ (Measure.pi fun α => measureInProof_4 (z α)) _).trans ?_
  rw [absSubCommMeasureEq (Measure.pi fun α => measureInProof_4 (z α))]
  exact add_le_add hZImpl.2 hZ'.2

end ExplicitBounds
