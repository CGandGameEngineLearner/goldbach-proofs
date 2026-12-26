import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open MeasureTheory Conjectures.Bsd.RadcomMegaC07C08

theorem Conjectures.Bsd.ClosureLabelAtomDiracApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (x : α) {s : Set α}, x ∈ s → MeasurableSet s → L.event {x} * L.event s = L.event {x} ∧ L.law {x} ≤ L.law s ∧ ((L.law Set.univ)⁻¹ • L.law) {x} ≤ ((L.law Set.univ)⁻¹ • L.law) s ∧ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event {x}) ≤ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (x : α) {s : Set α}, x ∉ s → MeasurableSet s → L.event {x} * L.event s = 0 ∧ L.event ({x} ∪ s) = L.event {x} + L.event s ∧ L.law ({x} ∪ s) = L.law {x} + L.law s ∧ ((L.law Set.univ)⁻¹ • L.law) ({x} ∪ s) = ((L.law Set.univ)⁻¹ • L.law) {x} + ((L.law Set.univ)⁻¹ • L.law) s) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (x y : α), x ≠ y → L.event {x} * L.event {y} = 0 ∧ L.event ({x, y} : Set α) = L.event {x} + L.event {y} ∧ L.law ({x, y} : Set α) = L.law {x} + L.law {y} ∧ ((L.law Set.univ)⁻¹ • L.law) ({x, y} : Set α) = ((L.law Set.univ)⁻¹ • L.law) {x} + ((L.law Set.univ)⁻¹ • L.law) {y}) ∧ (∀ (x y : α), (Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).event {y} = @ite R (x = y) (Classical.propDecidable _) 1 0 ∧ (Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law {y} = @ite ENNReal (x = y) (Classical.propDecidable _) (ENNReal.ofReal (Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R))) 0) ∧ (∀ [Nontrivial R] (x y : α), (((Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law Set.univ)⁻¹ • (Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law) {y} = @ite ENNReal (x = y) (Classical.propDecidable _) 1 0 ∧ (((Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law Set.univ)⁻¹ • (Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law) {x} = 1) ∧ (∀ [Nontrivial R] (x : α) {s : Set α}, MeasurableSet s → (((Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law Set.univ)⁻¹ • (Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law) s = @ite ENNReal (x ∈ s) (Classical.propDecidable _) 1 0 ∧ (Filter.Eventually (fun y => y ∈ s) (MeasureTheory.ae (((Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law Set.univ)⁻¹ • (Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law)) ↔ x ∈ s)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (x : α), L.event {x} = 0 ↔ L.law {x} = 0 ∧ (((L.law Set.univ)⁻¹ • L.law) {x} = 0 ↔ L.event {x} = 0)) ∧ (∀ [Nontrivial R] (x y : α), Conjectures.Bsd.RadcomMegaC07C08.Label.const R x = Conjectures.Bsd.RadcomMegaC07C08.Label.const R y ↔ x = y) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β}, Measurable f → ∀ (x : α), (L.map f).event {f x} = L.event (f ⁻¹' {f x}) ∧ L.event {x} * (L.map f).event {f x} = L.event {x} ∧ L.law {x} ≤ (L.map f).law {f x}) ∧ (∀ (x : α) (y : β) {s : Set α} {t : Set β}, MeasurableSet s → MeasurableSet t → ((Conjectures.Bsd.RadcomMegaC07C08.Label.const R (x, y)).fst).event s = @ite R (x ∈ s) (Classical.propDecidable _) 1 0 ∧ ((Conjectures.Bsd.RadcomMegaC07C08.Label.const R (x, y)).snd).event t = @ite R (y ∈ t) (Classical.propDecidable _) 1 0 ∧ (Conjectures.Bsd.RadcomMegaC07C08.Label.const R (x, y)).event (s ×ˢ t) = @ite R (x ∈ s ∧ y ∈ t) (Classical.propDecidable _) 1 0) ∧ (∀ [Fintype α] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α), L.law Set.univ = ∑ x, L.law {x} ∧ ((L.law Set.univ)⁻¹ • L.law) Set.univ = ∑ x, ((L.law Set.univ)⁻¹ • L.law) {x}) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (x : α) {s : Set α}, MeasurableSet s → L.event (s ∩ {x}) = L.event s * L.event {x} ∧ L.law (s ∩ {x}) ≤ L.law {x} ∧ (x ∉ s → L.event (s ∩ {x}) = 0 ∧ L.law (s ∩ {x}) = 0)))) := by
  classical
  intro R _ _ α β _ _ _ _
  let Q (L : Label R α) := (L.law Set.univ)⁻¹ • L.law
  have event {γ : Type} [MeasurableSpace γ] (x : γ) {s : Set γ} (hs : MeasurableSet s) :
      (Label.const R x).event s = if x ∈ s then 1 else 0 := by
    simp [Label.const,Label.ofEvent,hs]
  have law (x : α) {s : Set α} (hs : MeasurableSet s) :
      (Label.const R x).law s = if x ∈ s then ENNReal.ofReal (rr (1 : R)) else 0 := by
    rw [Label.law_apply _ hs,event x hs]
    split <;> simp [rr]
  have dirac [Nontrivial R] (x : α) : Q (Label.const R x) = Measure.dirac x := by
    have pos : ENNReal.ofReal (rr (1:R)) ≠ 0 := (ENNReal.ofReal_pos.mpr (dist_pos.mpr one_ne_zero)).ne'
    ext s hs
    unfold Q
    rw [smul_apply,smul_eq_mul,law x MeasurableSet.univ,law x hs,Measure.dirac_apply' _ hs]
    by_cases h : x ∈ s <;> simp [h, ENNReal.inv_mul_cancel pos ENNReal.ofReal_ne_top]
  have both (L : Label R α) (x : α) {s : Set α} (h : x ∈ s) (hs : MeasurableSet s) :
      L.event {x} * L.event s = L.event {x} ∧ L.law {x} ≤ L.law s ∧
      Q L {x} ≤ Q L s ∧ rr (L.event {x}) ≤ rr (L.event s) := by
    have sub := Set.singleton_subset_iff.mpr h
    have m : L.law {x} ≤ L.law s := measure_mono sub
    rw [←L.event_inter (measurableSet_singleton x) hs, Set.inter_eq_self_of_subset_left sub]
    refine ⟨rfl,m,measure_mono sub,?_⟩
    rw [L.law_apply (measurableSet_singleton _),L.law_apply hs] at m
    exact (ENNReal.ofReal_le_ofReal_iff (rr_nonneg _)).mp m
  have sep (L : Label R α) (x : α) {s : Set α} (h : x ∉ s) (hs : MeasurableSet s) :
      L.event {x} * L.event s = 0 ∧ L.event ({x} ∪ s) = L.event {x} + L.event s ∧
      L.law ({x} ∪ s) = L.law {x} + L.law s ∧ Q L ({x} ∪ s) = Q L {x} + Q L s := by
    have d : Disjoint ({x} : Set α) s := by simpa
    have sx := measurableSet_singleton x
    have z : L.event {x} * L.event s = 0 := by
      rw [← L.event_inter sx hs,Set.disjoint_iff_inter_eq_empty.mp d,L.event_empty]
    refine ⟨z,?_,measure_union d hs,measure_union d hs⟩
    have e := L.event_inter sx.compl hs.compl
    rw [← Set.compl_union, L.event_compl (sx.union hs), L.event_compl sx,
      L.event_compl hs, sub_mul,one_mul,mul_sub,mul_one,z,sub_zero] at e
    exact sub_right_injective (e.trans (by abel))
  have map {γ δ : Type} [MeasurableSpace γ] [MeasurableSpace δ] (L : Label R γ)
      {f : γ → δ} (hf : Measurable f) {s : Set δ} (hs : MeasurableSet s) :
      (L.map f).event s = L.event (f ⁻¹' s) := by
    simp [Label.map,hf,Label.mapMeasurable,Label.ofEvent,hs]
  refine ⟨@both,@sep,?_,?_,?_,?_,?_,?_,?_,?_,fun {_} _ => by simp only [sum_measure_singleton,Finset.coe_univ,and_self],?_⟩
  · intro L x y h
    simpa only [Set.singleton_union] using sep L x (show x ∉ ({y} : Set α) by simpa) (measurableSet_singleton y)
  · intro x y
    simp only [event x (measurableSet_singleton _),law x (measurableSet_singleton _),Set.mem_singleton_iff,and_self]
  · intro _ x y
    change Q (Label.const R x) {y} = _ ∧ Q (Label.const R x) {x} = _
    rw [dirac]
    simp [Measure.dirac_apply', Set.indicator]
  · intro _ x s hs
    change Q (Label.const R x) s = _ ∧ ((∀ᵐ y ∂Q (Label.const R x), y ∈ s) ↔ x ∈ s)
    rw [dirac]
    simp [Measure.dirac_apply' _ hs,Set.indicator]
  · intro L x
    have fin : L.law Set.univ ≠ ⊤ := by rw [L.law_apply MeasurableSet.univ];exact ENNReal.ofReal_ne_top
    rw [smul_apply,smul_eq_mul,L.law_apply (measurableSet_singleton x),mul_eq_zero]
    simp [fin, ENNReal.ofReal_eq_zero,rr]
  · intro _ x y
    refine ⟨fun h => ?_,fun h => congrArg _ h⟩
    have eq := congrArg (fun L : Label R α => L.event {x}) h
    simp only [event _ (measurableSet_singleton _),Set.mem_singleton_iff] at eq
    by_contra v
    simp [Ne.symm v] at eq
  · intro L f hf x
    have e := map L hf (measurableSet_singleton (f x))
    have h := both L x (show x ∈ f ⁻¹' {f x} from rfl) (hf (measurableSet_singleton _))
    rw [e,Label.law_apply _ (measurableSet_singleton (f x)),e,← L.law_apply (hf (measurableSet_singleton _))]
    exact ⟨rfl,h.1,h.2.1⟩
  · intro x y s t hs ht
    rw [Label.fst,Label.snd,map _ measurable_fst hs,map _ measurable_snd ht,
      event _ (measurable_fst hs),event _ (measurable_snd ht),event _ (hs.prod ht)]
    simp
  · intro L x s hs
    refine ⟨L.event_inter hs (measurableSet_singleton _),measure_mono Set.inter_subset_right,fun h => ?_⟩
    have e : s ∩ {x} = (∅ : Set α) := by ext u; simp; aesop
    rw [e,L.event_empty,measure_empty]
    trivial
