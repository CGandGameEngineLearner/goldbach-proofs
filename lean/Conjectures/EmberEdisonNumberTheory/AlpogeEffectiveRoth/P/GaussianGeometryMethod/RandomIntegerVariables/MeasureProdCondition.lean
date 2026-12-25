module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.Measure

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.IndexOfDiscreteTheory
open UltrafilterFilterAtTopUniformOnData

theorem fIdentity_5 {ι : Type} {l : Filter ι} {f a g : ι → ℝ} (ha : a =O[l] g) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ᶠ i in l, f i ≤ a i) : f =O[l] g :=
  (IsBigO.of_bound' (h.mono fun i hi => by
    rw [Real.norm_of_nonneg (h0 i)]; exact hi.trans (le_abs_self _))).trans ha

variable {R : UltrafilterFilterAtTopUniformOnData} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem mulOneDivIsBigOReflGt (C : ℝ) : R.FilterRealCondition fun i => C / R.J i := by
  simpa only [mul_one_div, FilterRealCondition] using (isBigO_refl (fun i => 1 / R.J i) (R.U : Filter ℕ)).const_mul_left C

theorem valuePos_18 : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i := tendstoFilter.eventually_gt_atTop 0

theorem expGt_6 {z : ℕ → ℝ} {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i ≤ Real.exp (z i)) :
    R.FilterRealCondition fun i => 2 * u i / Real.exp (z i) := by
  refine fIdentity_5 (mulOneDivIsBigOReflGt 2) (fun i => by positivity) ?_
  filter_upwards [hu, valuePos_18] with i h hJImpl
  rw [div_le_div_iff₀ (Real.exp_pos _) hJImpl]
  linarith

theorem measureMapMapGt {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] {Z : MixedSampleSpace → α}
    (l : Loc Z) (f : α → β) : (productUniformMeasure.map Z).map f = productUniformMeasure.map fun ω => f (Z ω) :=
  Measure.map_map Measurable.of_discrete (measurableInProof l)

theorem discreteMeasurableSpaceLe {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] {Z : MixedSampleSpace → α} (l : Loc Z) (f : α → β) (p : Measure α) [IsProbabilityMeasure p] :
    fderivEqAdd (productUniformMeasure.map fun ω => f (Z ω)) (p.map f) ≤ fderivEqAdd (productUniformMeasure.map Z) p := by
  rw [← measureMapMapGt l]
  exact ciSupLeMapMeasureRealApplyLe _ _ _

theorem measureIdentity_26 {Z : MixedSampleSpace → ℤ} (l : Loc Z) (p : Measure ℤ) [IsProbabilityMeasure p] :
    fderivEqAdd (productUniformMeasure.map fun ω (_ : Unit) => Z ω) (Measure.pi fun _ => p) = fderivEqAdd (productUniformMeasure.map Z) p := by
  have e := measurePreserving_funUnique p Unit
  refine le_antisymm ?_ ?_
  · have h := discreteMeasurableSpaceLe l (MeasurableEquiv.funUnique Unit ℤ).symm p
    rwa [e.symm.map_eq] at h
  · have h := discreteMeasurableSpaceLe (l.comp fun x (_ : Unit) => x) (MeasurableEquiv.funUnique Unit ℤ) (Measure.pi fun _ => p)
    rwa [e.map_eq] at h

theorem locIff_2 {Z : submoduleProjectiveVarieties} {z} : R.MeasureUniformOnCondition Z z ↔
    (∀ i, Loc (Z i)) ∧ R.FilterLogCondition z ∧ R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map (Z i)) (measureInProof_4 (z i)) := by
  constructor
  · rintro ⟨l, hz, h⟩
    exact ⟨l (), hz (), by simpa only [measureIdentity_26 (l () _)] using h⟩
  · rintro ⟨l, hz, h⟩
    exact ⟨fun _ => l, fun _ => hz, by simpa only [measureIdentity_26 (l _)] using h⟩

def MeasureProdCondition (R : UltrafilterFilterAtTopUniformOnData) (Z : submoduleProjectiveVarieties) (z : ℕ → ℝ) (V : τ → submoduleProjectiveVarieties) : Prop :=
  R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, fun β => V β i ω)) ((measureInProof_4 (z i)).prod (productUniformMeasure.map fun ω β => V β i ω))

theorem fIdentityLocIff {Z : submoduleProjectiveVarieties} {z} {V : τ → submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition Z z) (hi : R.ProdRealCondition Z V) : MeasureProdCondition R Z z V := by
  refine fIdentity_5 (hi.add (locIff_2.1 h).2.2) (fun _ => valueNonneg_27 _ _) (Eventually.of_forall fun i => ?_)
  refine (addBound_17 _ ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map fun ω β => V β i ω)) _).trans (add_le_add le_rfl ?_)
  simpa using prodLeAdd (productUniformMeasure.map (Z i)) (measureInProof_4 (z i)) (productUniformMeasure.map fun ω β => V β i ω) (productUniformMeasure.map fun ω β => V β i ω)

theorem MeasureProdCondition.measureFIdentity {Z : submoduleProjectiveVarieties} {z} {V : τ → submoduleProjectiveVarieties} (h : MeasureProdCondition R Z z V) (l : ∀ i, Loc (Z i))
    (l' : ∀ β i, Loc (V β i)) (hz : R.FilterLogCondition z) : R.MeasureUniformOnCondition Z z ∧ R.ProdRealCondition Z V := by
  have h₁ : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map (Z i)) (measureInProof_4 (z i)) := by
    refine fIdentity_5 h (fun _ => valueNonneg_27 _ _) (Eventually.of_forall fun i => ?_)
    have := discreteMeasurableSpaceLe ((l i).evalEqZero (ResidueGeometry.Loc.productSubmodules fun β => l' β i)) Prod.fst
      ((measureInProof_4 (z i)).prod (productUniformMeasure.map fun ω β => V β i ω))
    rwa [Measure.map_fst_prod, measure_univ, one_smul] at this
  refine ⟨locIff_2.2 ⟨l, hz, h₁⟩,
    fIdentity_5 (IsBigO.add h h₁) (fun _ => valueNonneg_27 _ _) (Eventually.of_forall fun i => ?_)⟩
  refine (addBound_17 _ ((measureInProof_4 (z i)).prod (productUniformMeasure.map fun ω β => V β i ω)) _).trans (add_le_add le_rfl ?_)
  rw [absSubCommMeasureEq (productUniformMeasure.map (Z i))]
  simpa using prodLeAdd (measureInProof_4 (z i)) (productUniformMeasure.map (Z i)) (productUniformMeasure.map fun ω β => V β i ω) (productUniformMeasure.map fun ω β => V β i ω)

section Index
variable {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]

theorem measureBound_3 {Z : MixedSampleSpace → ℤ} {V : MixedSampleSpace → β} (l : Loc Z) (l' : Loc V) (z : ℝ) (f : β → ℤ) (N : ℝ) :
    fderivEqAdd (productUniformMeasure.map fun ω => (Z ω + f (V ω), V ω)) ((measureInProof_4 z).prod (productUniformMeasure.map V)) ≤
      fderivEqAdd (productUniformMeasure.map fun ω => (Z ω, V ω)) ((measureInProof_4 z).prod (productUniformMeasure.map V)) +
        (2 * |N| / Real.exp z + productUniformMeasure.real {ω | N < |(f (V ω) : ℝ)|}) := by
  refine (addBound_17 _ _ _).trans (add_le_add
    (discreteMeasurableSpaceLe (l.evalEqZero l') (fun c => (c.1 + f c.2, c.2)) ((measureInProof_4 z).prod (productUniformMeasure.map V))) ?_)
  refine (prodLeReal (measureInProof_4 z) (measureInProof_4 z) (productUniformMeasure.map V) (fun v x => x + f v) {v | N < |(f v : ℝ)|}
    (ε := 2 * |N| / Real.exp z) (by positivity) fun v hvImpl => ?_).trans ?_
  · refine (measureLeExp_2 z (f v)).trans ?_
    have hN : |(f v : ℝ)| ≤ |N| := (not_lt.1 hvImpl).trans (le_abs_self _)
    gcongr
  · rw [map_measureReal_apply (measurableInProof l') MeasurableSet.of_discrete]
    rfl

theorem prodBound_5 {α γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [Countable γ] {Z : MixedSampleSpace → α} {V : MixedSampleSpace → β} (l : Loc Z) (l' : Loc V)
    (p : Measure α) [IsProbabilityMeasure p] (p' : Measure γ) [IsProbabilityMeasure p'] (f : α → γ) :
    fderivEqAdd (productUniformMeasure.map fun ω => (f (Z ω), V ω)) (p'.prod (productUniformMeasure.map V)) ≤
      fderivEqAdd (productUniformMeasure.map fun ω => (Z ω, V ω)) (p.prod (productUniformMeasure.map V)) + fderivEqAdd (p.map f) p' := by
  refine (addBound_17 _ _ _).trans (add_le_add (discreteMeasurableSpaceLe (l.evalEqZero l') (Prod.map f id) (p.prod (productUniformMeasure.map V))) ?_)
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using prodLeAdd (p.map f) p' (productUniformMeasure.map V) (productUniformMeasure.map V)

theorem prodLeMeasure {W X : MixedSampleSpace → ℤ} {V : MixedSampleSpace → β} (liftInProof : Loc W) (l : Loc X) (l' : Loc V) (x : ℝ) {Q : ℕ}
    (hQ : 1 ≤ Q) (hi : IndepFun W (fun ω => (X ω, V ω)) productUniformMeasure) :
    fderivEqAdd (productUniformMeasure.map fun ω => ((W ω / (Q : ℤ), X ω % (Q : ℤ)), V ω)) ((measureInProof_10 x Q).prod (productUniformMeasure.map V)) ≤
      (fderivEqAdd (productUniformMeasure.map W) (measureInProof_4 x) + 2 * Q / Real.exp x) +
        (fderivEqAdd (productUniformMeasure.map fun ω => (X ω, V ω)) ((measureInProof_4 x).prod (productUniformMeasure.map V)) + 2 * Q / Real.exp x) := by
  have := isProbabilityMeasureMeasure (u := Q) (by exact_mod_cast hQ)
  have hLocEqLift : Loc fun ω => W ω / (Q : ℤ) := liftInProof.comp (· / (Q : ℤ))
  have hLocIdentity_30 : Loc fun ω => (X ω % (Q : ℤ), V ω) := (l.comp (· % (Q : ℤ))).evalEqZero l'
  have hi' : IndepFun (fun ω => W ω / (Q : ℤ)) (fun ω => (X ω % (Q : ℤ), V ω)) productUniformMeasure :=
    hi.comp (φ := (· / (Q : ℤ))) (ψ := Prod.map (· % (Q : ℤ)) id) Measurable.of_discrete Measurable.of_discrete
  have h₁ := discreteMeasurableSpaceLe (hLocEqLift.evalEqZero hLocIdentity_30) MeasurableEquiv.prodAssoc.symm
    ((measureInProof_4 (x - Real.log Q)).prod ((measureInProof_6 Q).prod (productUniformMeasure.map V)))
  rw [← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map, Measure.prodAssoc_prod] at h₁
  refine le_trans h₁ ?_
  rw [show productUniformMeasure.map (ResidueGeometry.pairVariables _ _) = _ from hi'.map_prod_eq_prod_map_map (measurableInProof hLocEqLift).aemeasurable
    (measurableInProof hLocIdentity_30).aemeasurable]
  refine (prodLeAdd _ _ _ _).trans (add_le_add ?_ ?_)
  · exact (addBound_17 _ _ _).trans (add_le_add (discreteMeasurableSpaceLe liftInProof (· / (Q : ℤ)) _) (measureLeExp_6 x hQ))
  · exact (prodBound_5 l l' _ _ (· % (Q : ℤ))).trans (add_le_add le_rfl (measureLeExp x hQ))
end Index

theorem optionFinCases_2 {X Y : submoduleProjectiveVarieties} {x y} (hX : R.MeasureUniformOnCondition X x) (hY : R.MeasureUniformOnCondition Y y) (h : R.ProdRealCondition X fun _ : Unit => Y) :
    R.LocMeasureCondition_2 ![X, Y] ![x, y] := by
  have := (LocMeasureCondition_2.option hY hX h).comp ⟨![none, some ()], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

end ArithmeticProofFramework.Ultralimits.IndexOfDiscreteTheory
