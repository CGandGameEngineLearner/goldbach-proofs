import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open MeasureTheory Conjectures.Bsd.RadcomMegaC07C08

theorem Conjectures.Bsd.ClosureLabelProbCountableApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Set α) {t : Set α}, MeasurableSet t → ((L.law Set.univ)⁻¹ • L.law) (s ∪ t) + ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) = ((L.law Set.univ)⁻¹ • L.law) s + ((L.law Set.univ)⁻¹ • L.law) t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → ((L.law Set.univ)⁻¹ • L.law) (s \ t) + ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) = ((L.law Set.univ)⁻¹ • L.law) s) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → ((L.law Set.univ)⁻¹ • L.law) sᶜ = 1 - ((L.law Set.univ)⁻¹ • L.law) s) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, s ⊆ t → MeasurableSet s → ((L.law Set.univ)⁻¹ • L.law) (t \ s) = ((L.law Set.univ)⁻¹ • L.law) t - ((L.law Set.univ)⁻¹ • L.law) s) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s t : Set α), ((L.law Set.univ)⁻¹ • L.law) (s ∪ t) ≤ ((L.law Set.univ)⁻¹ • L.law) s + ((L.law Set.univ)⁻¹ • L.law) t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s t : Set α), ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) ≤ ((L.law Set.univ)⁻¹ • L.law) s ∧ ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) ≤ ((L.law Set.univ)⁻¹ • L.law) t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {ι : Type} [Countable ι] (s : ι → Set α), Pairwise (fun i j => Disjoint (s i) (s j)) → (∀ i, MeasurableSet (s i)) → ((L.law Set.univ)⁻¹ • L.law) (⋃ i, s i) = ∑' i, ((L.law Set.univ)⁻¹ • L.law) (s i)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {ι : Type} [Countable ι] (s : ι → Set α), ((L.law Set.univ)⁻¹ • L.law) (⋃ i, s i) ≤ ∑' i, ((L.law Set.univ)⁻¹ • L.law) (s i)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β} {s : Set β}, Measurable f → MeasurableSet s → (((Conjectures.Bsd.RadcomMegaC07C08.Label.map L f).law Set.univ)⁻¹ • (Conjectures.Bsd.RadcomMegaC07C08.Label.map L f).law) s = ((L.law Set.univ)⁻¹ • L.law) (f ⁻¹' s)) ∧ (∀ (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × β)) {s : Set α} {t : Set β}, MeasurableSet s → MeasurableSet t → ((J.fst.law Set.univ)⁻¹ • J.fst.law) s = ((J.law Set.univ)⁻¹ • J.law) (Prod.fst ⁻¹' s) ∧ ((J.snd.law Set.univ)⁻¹ • J.snd.law) t = ((J.law Set.univ)⁻¹ • J.law) (Prod.snd ⁻¹' t)) ∧ (∀ [Nontrivial R] [Fintype α] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α), ∑ i, ((L.law Set.univ)⁻¹ • L.law) {i} = 1) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Set α), (((L.law Set.univ)⁻¹ • L.law) s = 0 ↔ L.law s = 0)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Set α) {t : Set α}, MeasurableSet t → (((L.law Set.univ)⁻¹ • L.law) (s ∪ t)).toReal + (((L.law Set.univ)⁻¹ • L.law) (s ∩ t)).toReal = (((L.law Set.univ)⁻¹ • L.law) s).toReal + (((L.law Set.univ)⁻¹ • L.law) t).toReal) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → (((L.law Set.univ)⁻¹ • L.law) s).toReal + (((L.law Set.univ)⁻¹ • L.law) sᶜ).toReal = 1) ∧ (∀ [DecidableEq α] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {a : α} {s : Finset α}, a ∉ s → ((L.law Set.univ)⁻¹ • L.law) ↑(insert a s) = ((L.law Set.univ)⁻¹ • L.law) {a} + ((L.law Set.univ)⁻¹ • L.law) ↑s) ∧ (∀ [DecidableEq α] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {a : α} {s : Finset α}, a ∈ s → ((L.law Set.univ)⁻¹ • L.law) ↑s = ((L.law Set.univ)⁻¹ • L.law) {a} + ((L.law Set.univ)⁻¹ • L.law) ↑(s.erase a)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Set α), (s ∈ MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law) ↔ L.law sᶜ = 0)))) := by
  intro R _ _ α β _ _ _
  have mass {γ : Type} [MeasurableSpace γ] (L : Label R γ) :
      L.law Set.univ = ENNReal.ofReal (rr (1:R)) := by
    rw [L.law_apply MeasurableSet.univ,L.event_univ]
  have fin (L : Label R α) : L.law Set.univ ≠ ⊤ := by rw [mass];exact ENNReal.ofReal_ne_top
  have pos [Nontrivial R] : ENNReal.ofReal (rr (1:R)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (dist_pos.mpr one_ne_zero)).ne'
  have prob [Nontrivial R] (L : Label R α) :
      ((L.law Set.univ)⁻¹ • L.law) Set.univ = 1 := by
    rw [smul_apply,smul_eq_mul,mass,ENNReal.inv_mul_cancel pos ENNReal.ofReal_ne_top]
  have upper (L : Label R α) (s : Set α) : ((L.law Set.univ)⁻¹ • L.law) s ≤ 1 := by
    apply (measure_mono (Set.subset_univ s)).trans
    rw [smul_apply,smul_eq_mul]
    by_cases z : L.law Set.univ = 0
    · simp [z]
    exact (ENNReal.inv_mul_cancel z (fin L)).le
  have finite (L : Label R α) (s : Set α) : ((L.law Set.univ)⁻¹ • L.law) s ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (upper L s)
  have null (L : Label R α) (s : Set α) : ((L.law Set.univ)⁻¹ • L.law) s = 0 ↔ L.law s = 0 := by
    rw [smul_apply,smul_eq_mul,mul_eq_zero]
    simp [fin]
  have image {γ δ : Type} [MeasurableSpace γ] [MeasurableSpace δ] (L : Label R γ)
      {f : γ → δ} {s : Set δ} (h : Measurable f) (hs : MeasurableSet s) :
      (((L.map f).law Set.univ)⁻¹ • (L.map f).law) s =
        ((L.law Set.univ)⁻¹ • L.law) (f ⁻¹' s) := by
    rw [smul_apply,smul_apply,mass,mass,Label.map,dite_eq_left h]
    rw [show (L.mapMeasurable f h).law = L.law.map f from rfl,Measure.map_apply h hs]
  have ins [DecidableEq α] (L : Label R α) {a : α} {s : Finset α} (h : a ∉ s) :
      ((L.law Set.univ)⁻¹ • L.law) ↑(insert a s) =
      ((L.law Set.univ)⁻¹ • L.law) {a}+((L.law Set.univ)⁻¹ • L.law) ↑s := by
    rw [Finset.coe_insert,←Set.singleton_union,measure_union (by simpa) (s.measurableSet)]
  refine ⟨fun _ s _ h => measure_union_add_inter s h,fun _ _ _ _ h => measure_sdiff_add_inter _ h,
    ?_,fun L _ _ h m => measure_sdiff h m.nullMeasurableSet (finite L _),fun _ _ _ => measure_union_le _ _,
    fun _ _ _ => ⟨measure_mono Set.inter_subset_left,measure_mono Set.inter_subset_right⟩,
    fun _ _ _ _ h m => measure_iUnion h m,fun _ _ _ s => measure_iUnion_le s,
    fun L _ _ => image L,fun J _ _ h m => ⟨image J measurable_fst h,image J measurable_snd m⟩,
    ?_,null,?_,?_,fun {_} => ins,?_,fun L s => by rw [mem_ae_iff,null]⟩
  · intro _ L s h
    rw [measure_compl h (finite L s),prob]
  · intro _ _ L
    rw [sum_measure_singleton,Finset.coe_univ,prob]
  · intro L s t h
    rw [←ENNReal.toReal_add (finite L _) (finite L _),measure_union_add_inter s h,
      ENNReal.toReal_add (finite L _) (finite L _)]
  · intro _ L s h
    rw [←ENNReal.toReal_add (finite L _) (finite L _),measure_add_measure_compl h,prob,ENNReal.toReal_one]
  intro _ L a s h
  simpa [Finset.insert_erase h] using ins L (Finset.notMem_erase a s)
