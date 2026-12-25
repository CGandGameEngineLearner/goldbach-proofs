import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open MeasureTheory Conjectures.Bsd.RadcomMegaC07C08

theorem Conjectures.Bsd.ClosureLabelEventAeLawApiV2 : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [MeasurableSpace α] [MeasurableSpace β], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → (L.event s * L.event t = L.event s ↔ L.law (s \ t) = 0)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → (L.event s = L.event t ↔ Filter.Eventually (fun x => x ∈ s ↔ x ∈ t) (MeasureTheory.ae L.law))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → (L.event s = 1 ↔ Filter.Eventually (fun x => x ∈ s) (MeasureTheory.ae L.law))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f g : α → β}, Measurable f → Measurable g → Filter.Eventually (fun x => f x = g x) (MeasureTheory.ae L.law) → L.map f = L.map g) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β}, Measurable f → ∀ {p : β → Prop}, MeasurableSet {y | p y} → (Filter.Eventually p (MeasureTheory.ae (L.map f).law) ↔ Filter.Eventually (fun x => p (f x)) (MeasureTheory.ae L.law))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Set α), Filter.Eventually (fun x => x ∈ s) (MeasureTheory.ae L.law) ↔ L.law sᶜ = 0) ∧ (∀ {ι : Type} [Countable ι] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : ι → Set α), (∀ i, L.law (s i) = 0) → L.law (⋃ i, s i) = 0) ∧ (∀ {ι : Type} (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : ι → Set α) (i : ι), L.law (⋂ i, s i) ≤ L.law (s i)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : ℕ → Set α), Monotone s → L.law (⋃ n, s n) = ⨆ n, L.law (s n)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : ℕ → Set α), Antitone s → (∀ n, MeasurableSet (s n)) → L.law (⋂ n, s n) = ⨅ n, L.law (s n)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → Filter.Eventually (fun x => x ∈ s → x ∈ t) (MeasureTheory.ae L.law) → L.law s ≤ L.law t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β} {t : Set β}, Measurable f → MeasurableSet t → ((L.map f).event t = 1 ↔ Filter.Eventually (fun x => f x ∈ t) (MeasureTheory.ae L.law))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → Disjoint s t → Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (s ∪ t)) = Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s) + Conjectures.Bsd.RadcomMegaC07C08.rr (L.event t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, s ⊆ t → MeasurableSet s → MeasurableSet t → Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s) ≤ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s) + Conjectures.Bsd.RadcomMegaC07C08.rr (L.event sᶜ) = Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R)))) := by
  classical
  intro R _ _ α β _ _
  have sub (L : Label R α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      L.event s * L.event t = L.event s ↔ L.law (s \ t) = 0 := by
    rw [L.law_apply (hs.diff ht),Set.diff_eq,L.event_inter hs ht.compl,
      L.event_compl ht,mul_sub,mul_one,ENNReal.ofReal_eq_zero,rr,dist_le_zero,sub_eq_zero,eq_comm]
  have same (L : Label R α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      L.event s = L.event t ↔ ∀ᵐ x ∂L.law, x ∈ s ↔ x ∈ t := by
    have id : L.event s * L.event s = L.event s := by rw [←L.event_inter hs hs,Set.inter_self]
    have rev : L.event t * L.event s = L.event s * L.event t := by
      rw [←L.event_inter ht hs,←L.event_inter hs ht,Set.inter_comm]
    have e : (∀ᵐ x ∂L.law, x ∈ s ↔ x ∈ t) ↔ s =ᵐ[L.law] t :=
      Iff.rfl
    rw [e,ae_eq_set,←sub L hs ht,←sub L ht hs,rev]
    exact ⟨fun h => by rw [←h];exact ⟨id,id⟩,fun h => h.1.symm.trans h.2⟩
  have full (L : Label R α) {s : Set α} (hs : MeasurableSet s) :
      L.event s = 1 ↔ ∀ᵐ x ∂L.law, x ∈ s := by
    simpa [L.event_univ] using same L hs MeasurableSet.univ
  have mapped (L : Label R α) {f : α → β} (hf : Measurable f) {t : Set β}
      (ht : MeasurableSet t) : (L.map f).event t = L.event (f ⁻¹' t) := by
    simp [Label.map,hf,Label.mapMeasurable,Label.ofEvent,ht]
  have val (L : Label R α) {s : Set α} (hs : MeasurableSet s) :
      (L.law s).toReal = rr (L.event s) := by
    rw [L.law_apply hs,ENNReal.toReal_ofReal (rr_nonneg _)]
  have plus (L : Label R α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
      (hd : Disjoint s t) : rr (L.event (s ∪ t)) = rr (L.event s) + rr (L.event t) := by
    rw [←val L (hs.union ht),←val L hs,←val L ht,measure_union hd ht,ENNReal.toReal_add]
    · rw [L.law_apply hs];exact ENNReal.ofReal_ne_top
    · rw [L.law_apply ht];exact ENNReal.ofReal_ne_top
  refine ⟨@sub,@same,@full,?_,?_,fun L s => ae_iff,fun {_} _ L s => measure_iUnion_null,
    fun {_} L s i => measure_mono (Set.iInter_subset _ _),
    fun L s h => h.measure_iUnion,?_,fun L _ _ _ _ h => measure_mono_ae h,
    fun L _ _ hf ht => by rw [mapped L hf ht,full L (hf ht)];rfl,
    @plus,?_,?_⟩
  · intro L f g hf hg eq
    apply Label.ext
    intro t ht
    rw [mapped L hf ht,mapped L hg ht,same L (hf ht) (hg ht)]
    exact eq.mono fun x hx => by simp [hx]
  · intro L f hf p hp
    rw [Label.map,dif_pos hf]
    exact ae_map_iff hf.aemeasurable hp
  · intro L s h m
    apply h.measure_iInter (fun i => (m i).nullMeasurableSet)
    exact ⟨0,by rw [L.law_apply (m 0)];exact ENNReal.ofReal_ne_top⟩
  · intro L s t st hs ht
    rw [←val L hs,←val L ht]
    exact ENNReal.toReal_mono (by rw [L.law_apply ht];exact ENNReal.ofReal_ne_top) (measure_mono st)
  intro L s hs
  rw [←plus L hs hs.compl disjoint_compl_right,Set.union_compl_self,L.event_univ]
