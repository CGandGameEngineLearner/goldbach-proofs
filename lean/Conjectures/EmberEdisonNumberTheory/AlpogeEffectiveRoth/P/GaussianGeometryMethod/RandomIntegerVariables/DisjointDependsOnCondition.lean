import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.ZModCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Box
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.Box
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits

def DisjointCondition_2 : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset MixedAlphabetIndex) (w : τ → ℝ),
  ∃ (V : τ → submoduleInProof_63) (I' : Finset MixedAlphabetIndex), Disjoint I I' ∧ DependsOnMeasureCondition_2 V w I'

def DisjointDependsOnCondition : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → submoduleInProof_63)
  (z : σ → ℝ) (π π' : ℝ) (V Y : τ → submoduleInProof_63) (w N : τ → ℝ) (I I' : Finset MixedAlphabetIndex),
  DependsOnMeasureCondition_2 V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set MixedAlphabetIndex)) →
  (∀ α, DependsOn (Z α) (I : Set MixedAlphabetIndex)) → LocMeasureCondition_4 Z z π → (∀ β, 0 ≤ N β) →
  eventProbability (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  LocMeasureCondition_4 (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w)
    (π + π' + ∑ β, 2 * N β / Real.exp (w β))

open Classical in
private theorem measureIdentity_28 {τ : Type} [Fintype τ] {w : τ → ℝ}
    {E : MixedSampleSpace → ∀ β, ArithmeticAbelianHeightsCondition_6.box (w β)} (hE : ResidueGeometry.IsUniformLocal E) :
    productUniformMeasure.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => measureInProof_4 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := measurableInProof (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [ArithmeticAbelianHeightsCondition_6.measureEqBox]
  by_cases hx : ∀ β, x β ∈ ArithmeticAbelianHeightsCondition_6.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : productUniformMeasure.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

open Classical in
theorem disjointCondition : DisjointCondition_2 := by
  intro τ _ I w
  have : Nonempty (∀ β, ArithmeticAbelianHeightsCondition_6.box (w β)) := ⟨fun β => ⟨0, ArithmeticAbelianHeightsCondition_6.zeroMemBox _⟩⟩
  obtain ⟨E, J, hd, hE, hDepPos_3⟩ := ResidueGeometry.InjInjectivePadicValNatData.existsSubmoduleDisjoint (∀ β, ArithmeticAbelianHeightsCondition_6.box (w β)) I
  exact ⟨fun β ω => (E ω β : ℤ), J, hd,
    fun β _ _ h => congrArg (fun e => ((e β : ArithmeticAbelianHeightsCondition_6.box (w β)) : ℤ)) (hDepPos_3 h),
    measureIdentity_28 hE⟩

private theorem measureLeExp_8 {α τ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] [Fintype τ] (μ : Measure (α × (τ → ℤ))) [IsProbabilityMeasure μ] (w N : τ → ℝ)
    (hN : ∀ β, 0 ≤ N β) :
    fderivEqAdd (((Measure.pi fun β => measureInProof_4 (w β)).prod μ).map fun c => (c.1 + c.2.2, c.2))
             ((Measure.pi fun β => measureInProof_4 (w β)).prod μ) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|} := by
  refine prodLeReal (Measure.pi fun β => measureInProof_4 (w β)) (Measure.pi fun β => measureInProof_4 (w β)) μ
    (fun v x => x + v.2) _
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v hvImpl => ?_
  have e : (Measure.pi fun β => measureInProof_4 (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (measureInProof_4 (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β)
      fun _ => Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (measureLeSum _ _).trans
    (Finset.sum_le_sum fun β _ => (measureLeExp_2 (w β) (v.2 β)).trans ?_)
  gcongr
  exact not_lt.1 fun h => hvImpl ⟨β, h⟩

theorem submoduleFinrankCondition : DisjointDependsOnCondition := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY hZImpl hc hN hUnivGtGood
  set IsIntegralSubgroupCondition : MixedSampleSpace → σ → ℤ := fun ω α => Z α ω
  set PosDefCondition : MixedSampleSpace → τ → ℤ := fun ω β => Y β ω
  set FinrankCondition : MixedSampleSpace → τ → ℤ := fun ω β => V β ω
  set P := Measure.pi fun β => measureInProof_4 (w β)
  set μ := productUniformMeasure.map fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω)
  have derivationInProof_3 : DependsOn IsIntegralSubgroupCondition (I : Set MixedAlphabetIndex) := fun _ _ h => funext fun α => hZImpl α h
  have detLaw : DependsOn PosDefCondition (I : Set MixedAlphabetIndex) := fun _ _ h => funext fun β => hY β h
  have mvPolynomialInProof_44 : DependsOn FinrankCondition (I' : Set MixedAlphabetIndex) := fun _ _ h => funext fun β => hV.1 β h
  have dA : DependsOn (fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω)) (I : Set MixedAlphabetIndex) := fun _ _ h =>
    Prod.ext (derivationInProof_3 h) (detLaw h)
  have submoduleSubfield_3 : Loc fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω) := ⟨I, dA⟩
  have hind : productUniformMeasure.map (fun ω => (FinrankCondition ω, (IsIntegralSubgroupCondition ω, PosDefCondition ω))) = P.prod μ := by
    rw [(indepFunInProof (ResidueGeometry.indepInProof mvPolynomialInProof_44 dA hd.symm)).map_prod_eq_prod_map_map
      (measurableInProof ⟨I', mvPolynomialInProof_44⟩).aemeasurable (measurableInProof submoduleSubfield_3).aemeasurable]
    exact congrArg (·.prod μ) hV.2
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (ResidueGeometry.Loc.evalEqZero ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2
  have hMeasurableIdentity_11 : Measurable fun ω => (FinrankCondition ω, (IsIntegralSubgroupCondition ω, PosDefCondition ω)) :=
    measurableInProof (ResidueGeometry.Loc.evalEqZero ⟨I', mvPolynomialInProof_44⟩ submoduleSubfield_3)
  have e1 : measureInProof_12 (Sum.elim Z fun β ω => V β ω + Y β ω) =
      ((P.prod μ).map fun c => (c.1 + c.2.2, c.2)).map g := by
    rw [← hind, Measure.map_map Measurable.of_discrete hMeasurableIdentity_11,
      Measure.map_map Measurable.of_discrete (Measurable.of_discrete.comp hMeasurableIdentity_11)]
    unfold measureInProof_12
    congr 1
    funext ω i
    cases i <;> rfl
  have e2 : (P.prod μ).map g = ((productUniformMeasure.map IsIntegralSubgroupCondition).prod P).map h := by
    have hMem_26 : productUniformMeasure.map IsIntegralSubgroupCondition = μ.map Prod.fst := by
      rw [Measure.map_map measurable_fst (measurableInProof submoduleSubfield_3)]
      rfl
    have hfst := Measure.map_prod_map μ P measurable_fst measurable_id
    rw [Measure.map_id] at hfst
    rw [hMem_26, hfst, ← Measure.prod_swap, Measure.map_map Measurable.of_discrete
      Measurable.of_discrete, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have e3Impl : Measure.pi (fun i => measureInProof_4 (Sum.elim z w i)) =
      ((Measure.pi fun α => measureInProof_4 (z α)).prod P).map h := by
    rw [ArithmeticAbelianHeightsCondition_6.measureIdentity_15]
    congr 1
    funext i
    cases i <;> rfl
  have h4 := prodLeAdd (productUniformMeasure.map IsIntegralSubgroupCondition) (Measure.pi fun α => measureInProof_4 (z α)) P P
  rw [valueEqZero_39, add_zero] at h4
  have hFinrankLtLog : μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|} ≤ π' := by
    rw [map_measureReal_apply (measurableInProof submoduleSubfield_3) MeasurableSet.of_discrete]
    exact hUnivGtGood
  rw [e1, e3Impl]
  calc _ ≤ _ := addBound_17 _ ((P.prod μ).map g) _
    _ ≤ (∑ β, 2 * N β / Real.exp (w β) + μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|}) + π := by
      refine add_le_add ((ciSupLeMapMeasureRealApplyLe _ _ g).trans (measureLeExp_8 μ w N hN)) ?_
      rw [e2]
      exact (ciSupLeMapMeasureRealApplyLe _ _ h).trans (h4.trans hc.2)
    _ ≤ _ := by linarith

end ExplicitBounds
