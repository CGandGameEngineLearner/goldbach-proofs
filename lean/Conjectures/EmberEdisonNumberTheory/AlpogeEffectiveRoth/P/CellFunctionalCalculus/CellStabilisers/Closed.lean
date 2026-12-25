module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellStabilisers.CellStab

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.IciIciInterIioTheory
variable {K : Type} [Field K] {X : Type} [gMemIdeal : MeasurableSpace X]

structure ClosedImpl (P : (X → K) → Prop) : Prop where
  one : P 1
  add : ∀ f g, MeasurableSetRangeCountableCellData f → MeasurableSetRangeCountableCellData g → P f → P g → P (f + g)
  mul : ∀ f g, MeasurableSetRangeCountableCellData f → MeasurableSetRangeCountableCellData g → P f → P g → P (f * g)
  smul : ∀ (c : K) f, MeasurableSetRangeCountableCellData f → P f → P (c • f)
  lim : ∀ f (g : ℕ → X → K), MeasurableSetRangeCountableCellData f → (∀ n, MeasurableSetRangeCountableCellData (g n)) → (∀ n, P (g n)) →
    (∀ x, ∀ᶠ n in atTop, g n x = f x) → P f

namespace ClosedImpl
variable {P : (X → K) → Prop} (h : ClosedImpl P) {E F : Set X}
include h

theorem aevalIff : P 0 := by
  simpa using h.smul 0 1 (.const 1) h.one

theorem injectiveNotMemRange (hE : MeasurableSet E) (pE : P (E.indicator 1)) : P (Eᶜ.indicator 1) := by
  have hs := MeasurableSetRangeCountableCellData.indicatorInProof (K := K) hE
  convert h.add 1 _ (.const 1) (hs.map ((-1 : K) • ·)) h.one (h.smul _ _ hs pE) using 1
  simp [Set.indicator_compl, sub_eq_add_neg]; rfl

theorem aevalIdentity_24 (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1))
    (morGt_2 : P (F.indicator 1)) :
    P ((E ∩ F).indicator 1) := by
  rw [Set.inter_indicator_one]
  exact h.mul _ _ (.indicatorInProof hE) (.indicatorInProof hF) pE morGt_2

theorem mvPolynomialNeAeval_2 (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1))
    (morGt_2 : P (F.indicator 1)) :
    P ((E ∪ F).indicator 1) := by
  rw [← compl_compl (E ∪ F), Set.compl_union]
  exact h.injectiveNotMemRange (hE.compl.inter hF.compl)
    (h.aevalIdentity_24 hE.compl hF.compl (h.injectiveNotMemRange hE pE)
      (h.injectiveNotMemRange hF morGt_2))

theorem indicatorInProof_2 {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n))
    (pE : ∀ n, P ((E n).indicator 1)) :
    P ((⋃ n, E n).indicator 1) := by
  have key n : MeasurableSet (Set.accumulate E n) ∧ P ((Set.accumulate E n).indicator 1) := by
    induction n with
    | zero => simpa [Set.accumulate_zero_nat] using ⟨hE 0, pE 0⟩
    | succ n ih => simpa using ⟨ih.1.union (hE _), h.mvPolynomialNeAeval_2 ih.1 (hE _) ih.2 (pE _)⟩
  refine h.lim _ _ (.indicatorInProof (.iUnion hE)) (fun n => .indicatorInProof (key n).1) (fun n => (key n).2)
    fun x => ?_
  by_cases hx : x ∈ ⋃ n, E n
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    filter_upwards [eventually_ge_atTop k] with n hn
    simp [hx, Set.mem_accumulate.2 ⟨k, hn, hk⟩]
  · exact .of_forall fun n => by simp_all

theorem indicatorInProof {𝒢 : Set (Set X)} (gen : gMemIdeal = .generateFrom 𝒢)
    (basic : ∀ E ∈ 𝒢, P (E.indicator 1))
    (hE : MeasurableSet E) : P (E.indicator 1) :=
  MeasurableSpace.generateFrom_induction (p := fun t _ => P (t.indicator 1)) 𝒢
    (fun t ht _ => basic t ht) (by simp; exact h.aevalIff) (fun t ht => h.injectiveNotMemRange (gen.ge _ ht))
    (fun s hs => h.indicatorInProof_2 fun n => gen.ge _ (hs n)) E (gen.le _ hE)

theorem adjoinIntegralClosure (ind : ∀ E, MeasurableSet E → P (E.indicator 1)) {f : X → K} (hf : MeasurableSetRangeCountableCellData f)
    (s : Finset K) :
    P fun x => (s : Set K).indicator id (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact h.aevalIff
  | insert c s hc ih =>
    have hE := hf.measurableGtENNReal c
    convert h.add _ _ ((MeasurableSetRangeCountableCellData.indicatorInProof hE).map (c • ·)) (hf.map _)
      (h.smul c _ (.indicatorInProof hE) (ind _ hE)) ih using 1
    ext x
    by_cases hx : f x = c <;> simp [Set.indicator_apply, hx, hc]

theorem all {𝒢 : Set (Set X)} (gen : gMemIdeal = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1))
    {f : X → K} (hf : MeasurableSetRangeCountableCellData f) : P f := by
  classical
  obtain ⟨c, hc⟩ := (hf.logLeFinrank.insert 0).exists_eq_range (Set.insert_nonempty _ _)
  refine h.lim f (fun n x => ((Finset.range n).image c : Set K).indicator id (f x)) hf
    (fun n => hf.map _) (fun n => h.adjoinIntegralClosure (fun _ => h.indicatorInProof gen basic) hf _) fun x => ?_
  obtain ⟨k, hk⟩ : f x ∈ Set.range c := hc ▸ Set.mem_insert_of_mem _ (Set.mem_range_self x)
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Set.indicator_of_mem
    (Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hn, hk⟩)) _
end ClosedImpl

theorem ClosedImpl.allBorelSpace {P : (ℝ → K) → Prop} (h : ClosedImpl P) {D : Set ℝ} (hD : Dense D)
    (basic : ∀ a ∈ D, P ((Set.Ici a).indicator 1)) {f : ℝ → K} (hf : MeasurableSetRangeCountableCellData f) : P f := by
  refine h.all (BorelSpace.measurable_eq.trans hD.borel_eq_generateFrom_Ico_mem) ?_ hf
  rintro _ ⟨a, ha, b, hb, -, rfl⟩
  rw [← Set.Ici_inter_Iio, ← Set.compl_Ici]
  exact h.aevalIdentity_24 measurableSet_Ici measurableSet_Ici.compl (basic a ha)
    (h.injectiveNotMemRange measurableSet_Ici (basic b hb))

theorem tendstoGtAtTop_27 {M : FiniteMassSubmoduleSystem.{0} K} (C : MeasurableSpaceMeasureFinCellData X (M.Sub Unit)) {f : X → K} {g : ℕ → X → K}
    (hf : MeasurableSetRangeCountableCellData f)
    (hg : ∀ n, MeasurableSetRangeCountableCellData (g n)) (lim : ∀ x, ∀ᶠ n in atTop, g n x = f x) :
    Tendsto (fun n => FiniteMassSubmoduleSystem.finrankLeMinpoly (addIdentity_57 C (g n) - addIdentity_57 C f)) atTop (𝓝 0) := by
  simp only [subEqReal (hg _) hf, measureReal_def]
  have := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) atTop C.ν
    (fun n => ((hg n).map₂ hf (· ≠ ·)).measurableGtENNReal True) fun x => (lim x).mono fun n hn => by simp [hn]
  simpa [Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (by simpa using this)

end ArithmeticProofFramework.PrimePowerModules.IciIciInterIioTheory
