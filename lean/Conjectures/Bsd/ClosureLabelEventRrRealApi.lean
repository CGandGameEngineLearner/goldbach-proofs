import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open scoped Classical

namespace E14AuxC
open Conjectures.Bsd.RadcomMegaC07C08

variable {R : Type*} [Ring R] [MetricSpace R] {α : Type*}
  [MeasurableSpace α]

private theorem rr_nonneg' (x : R) : 0 ≤ rr x := dist_nonneg

private theorem law_univ' (L : Label R α) :
    L.law Set.univ = ENNReal.ofReal (rr (1 : R)) := by
  rw [L.law_apply MeasurableSet.univ, L.event_univ]

private theorem law_finite' (L : Label R α) :
    MeasureTheory.IsFiniteMeasure L.law :=
  ⟨by rw [law_univ']; exact ENNReal.ofReal_lt_top⟩

private theorem law_ne_top' (L : Label R α) (s : Set α) : L.law s ≠ ⊤ :=
  ne_top_of_le_ne_top (law_finite' L).measure_univ_lt_top.ne
    (MeasureTheory.measure_mono (Set.subset_univ s))

private theorem law_mono' (L : Label R α) {s t : Set α} (h : s ⊆ t) :
    L.law s ≤ L.law t :=
  MeasureTheory.measure_mono h

private theorem law_compl_add' (L : Label R α) {s : Set α}
    (hs : MeasurableSet s) : L.law s + L.law sᶜ = L.law Set.univ :=
  MeasureTheory.measure_add_measure_compl hs

private theorem law_union_disjoint' (L : Label R α) {s t : Set α}
    (hd : Disjoint s t) (ht : MeasurableSet t) :
    L.law (s ∪ t) = L.law s + L.law t :=
  MeasureTheory.measure_union hd ht

private theorem law_union_add_inter' (L : Label R α) {t : Set α}
    (s : Set α) (ht : MeasurableSet t) :
    L.law (s ∪ t) + L.law (s ∩ t) = L.law s + L.law t :=
  MeasureTheory.measure_union_add_inter (μ := L.law) s ht

private theorem law_sdiff_add_inter' (L : Label R α) {s t : Set α}
    (_hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.law (s \ t) + L.law (s ∩ t) = L.law s := by
  have hd : Disjoint (s \ t) (s ∩ t) := by
    rw [Set.disjoint_left]
    rintro x ⟨-, hxt⟩ ⟨-, hxt2⟩
    exact hxt hxt2
  rw [← MeasureTheory.measure_union hd (_hs.inter ht),
    Set.sdiff_union_inter]

section
variable [MeasurableSingletonClass α]

private theorem law_finset' (L : Label R α) (s : Finset α) :
    L.law (s : Set α) = ∑ i ∈ s, L.law {i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.coe_insert, ← Set.singleton_union,
      MeasureTheory.measure_union (by rw [Set.disjoint_singleton_left]; exact hi) s.measurableSet,
      Finset.sum_insert hi, ih]

end

private theorem law_fintype_univ' [Fintype α] [MeasurableSingletonClass α] (L : Label R α) :
    L.law Set.univ = ∑ i, L.law {i} := by
  rw [← Finset.coe_univ, law_finset']

private theorem law_toReal_add_compl' (L : Label R α) {s : Set α}
    (hs : MeasurableSet s) :
    (L.law s).toReal + (L.law sᶜ).toReal = rr (1 : R) := by
  rw [← ENNReal.toReal_add (law_ne_top' L s) (law_ne_top' L sᶜ),
    law_compl_add' L hs, law_univ', ENNReal.toReal_ofReal (rr_nonneg' 1)]

private theorem law_null_of_subset' (L : Label R α) {s t : Set α}
    (h : s ⊆ t) (ht : L.law t = 0) : L.law s = 0 :=
  MeasureTheory.measure_mono_null h ht


private theorem law_real' (L : Label R α) {s : Set α}
    (hs : MeasurableSet s) : (L.law s).toReal = rr (L.event s) := by
  rw [L.law_apply hs]
  exact ENNReal.toReal_ofReal (rr_nonneg' _)

private theorem law_map' {β' : Type*} [MeasurableSpace β'] (L : Label R α)
    {f : α → β'} (hf : Measurable f) :
    (L.map f).law = MeasureTheory.Measure.map f L.law := by
  unfold Label.map
  rw [dif_pos hf]
  rfl

private theorem event_const' (x : α) {s : Set α} (hs : MeasurableSet s) :
    (Label.const R x).event s = if x ∈ s then 1 else 0 := by
  unfold Label.const Label.ofEvent
  simp only []
  exact if_pos hs

private theorem law_iUnion' {ι : Type*} [Countable ι] (L : Label R α)
    (s : ι → Set α) (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (hm : ∀ i, MeasurableSet (s i)) :
    L.law (⋃ i, s i) = ∑' i, L.law (s i) :=
  MeasureTheory.measure_iUnion hd hm

private theorem law_iUnion_le' {ι : Type*} [Countable ι] (L : Label R α)
    (s : ι → Set α) : L.law (⋃ i, s i) ≤ ∑' i, L.law (s i) :=
  MeasureTheory.measure_iUnion_le s

private theorem law_compl_sub' (L : Label R α) {s : Set α}
    (hs : MeasurableSet s) : L.law sᶜ = L.law Set.univ - L.law s :=
  MeasureTheory.measure_compl hs (law_ne_top' L s)

private theorem law_diff_sub' (L : Label R α) {s t : Set α}
    (hst : s ⊆ t) (hs : MeasurableSet s) :
    L.law (t \ s) = L.law t - L.law s :=
  MeasureTheory.measure_sdiff hst hs.nullMeasurableSet (law_ne_top' L s)

private theorem law_union_le' (L : Label R α) (s t : Set α) :
    L.law (s ∪ t) ≤ L.law s + L.law t :=
  MeasureTheory.measure_union_le s t

private theorem law_inter_le' (L : Label R α) (s t : Set α) :
    L.law (s ∩ t) ≤ L.law s ∧ L.law (s ∩ t) ≤ L.law t :=
  ⟨law_mono' L Set.inter_subset_left, law_mono' L Set.inter_subset_right⟩

private theorem law_toReal_mono' (L : Label R α) {s t : Set α}
    (h : s ⊆ t) : (L.law s).toReal ≤ (L.law t).toReal :=
  ENNReal.toReal_mono (law_ne_top' L t) (law_mono' L h)

private theorem law_toReal_union_add_inter' (L : Label R α) {t : Set α}
    (s : Set α) (ht : MeasurableSet t) :
    (L.law (s ∪ t)).toReal + (L.law (s ∩ t)).toReal =
      (L.law s).toReal + (L.law t).toReal := by
  rw [← ENNReal.toReal_add (law_ne_top' L _) (law_ne_top' L _),
    ← ENNReal.toReal_add (law_ne_top' L s) (law_ne_top' L t),
    law_union_add_inter' L s ht]

private theorem law_map_apply' {β' : Type*} [MeasurableSpace β']
    (L : Label R α) {f : α → β'} (hf : Measurable f) {s : Set β'}
    (hs : MeasurableSet s) : (L.map f).law s = L.law (f ⁻¹' s) := by
  rw [law_map' L hf, MeasureTheory.Measure.map_apply hf hs]

private theorem law_fst_snd_apply' {β' : Type*} [MeasurableSpace β']
    (J : Label R (α × β')) {s : Set α} {t : Set β'}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    J.fst.law s = J.law (Prod.fst ⁻¹' s) ∧
    J.snd.law t = J.law (Prod.snd ⁻¹' t) :=
  ⟨law_map_apply' J measurable_fst hs, law_map_apply' J measurable_snd ht⟩

private theorem const_law_apply' (x : α) {s : Set α}
    (hs : MeasurableSet s) :
    (Label.const R x).law s =
      if x ∈ s then ENNReal.ofReal (rr (1 : R)) else 0 := by
  have h0 : rr (0 : R) = 0 := dist_eq_zero.mpr rfl
  rw [(Label.const R x).law_apply hs, event_const' x hs]
  by_cases hx : x ∈ s <;> simp [hx, h0]

private theorem rr_event_le' (L : Label R α) {s : Set α}
    (hs : MeasurableSet s) : rr (L.event s) ≤ rr (1 : R) := by
  have h := law_toReal_mono' L (Set.subset_univ s)
  rwa [law_real' L hs, law_univ', ENNReal.toReal_ofReal (rr_nonneg' 1)] at h

private theorem law_empty' (L : Label R α) : L.law ∅ = 0 :=
  MeasureTheory.measure_empty



private theorem rr_one_pos' [Nontrivial R] : 0 < rr (1 : R) :=
  dist_pos.mpr one_ne_zero

private theorem law_univ_pos' [Nontrivial R] (L : Label R α) :
    0 < L.law Set.univ := by
  rw [law_univ']
  exact ENNReal.ofReal_pos.mpr rr_one_pos'

private theorem prob_apply' (L : Label R α) (s : Set α) :
    ((L.law Set.univ)⁻¹ • L.law) s = L.law s / L.law Set.univ := by
  rw [MeasureTheory.Measure.smul_apply, smul_eq_mul, mul_comm,
    div_eq_mul_inv]

private theorem prob_univ' [Nontrivial R] (L : Label R α) :
    ((L.law Set.univ)⁻¹ • L.law) Set.univ = 1 := by
  rw [prob_apply']
  exact ENNReal.div_self (law_univ_pos' L).ne' (law_ne_top' L _)

private theorem prob_isProbability' [Nontrivial R] (L : Label R α) :
    MeasureTheory.IsProbabilityMeasure ((L.law Set.univ)⁻¹ • L.law) :=
  ⟨prob_univ' L⟩

private theorem prob_real' (L : Label R α) (s : Set α) :
    (((L.law Set.univ)⁻¹ • L.law) s).toReal = (L.law s).toReal / rr (1 : R) := by
  rw [prob_apply', ENNReal.toReal_div, law_univ',
    ENNReal.toReal_ofReal (rr_nonneg' 1)]

private theorem smul_prob' (L : Label R α) :
    L.law Set.univ • ((L.law Set.univ)⁻¹ • L.law) = L.law := by
  by_cases h : L.law Set.univ = 0
  · have hlaw : L.law = 0 :=
      MeasureTheory.Measure.measure_univ_eq_zero.mp h
    rw [h, hlaw, zero_smul]
  · rw [smul_smul, ENNReal.mul_inv_cancel h (law_ne_top' L _),
      one_smul]

private theorem ae_prob' (L : Label R α) : MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law) = (MeasureTheory.ae L.law) := by
  ext s
  rw [MeasureTheory.mem_ae_iff, MeasureTheory.mem_ae_iff,
    MeasureTheory.Measure.smul_apply, smul_eq_mul, mul_eq_zero,
    ENNReal.inv_eq_zero, or_iff_right (law_ne_top' L _)]

private theorem prob_map' {β' : Type*} [MeasurableSpace β'] (L : Label R α)
    {f : α → β'} (hf : Measurable f) :
    (((L.map f).law Set.univ)⁻¹ • (L.map f).law) =
      MeasureTheory.Measure.map f ((L.law Set.univ)⁻¹ • L.law) := by
  have huniv : (L.map f).law Set.univ = L.law Set.univ := by
    rw [law_map_apply' L hf MeasurableSet.univ, Set.preimage_univ]
  rw [huniv, law_map' L hf,
    MeasureTheory.Measure.map_smul _ hf.aemeasurable]

private theorem prob_mono' (L : Label R α) {s t : Set α} (h : s ⊆ t) :
    ((L.law Set.univ)⁻¹ • L.law) s ≤ ((L.law Set.univ)⁻¹ • L.law) t :=
  MeasureTheory.measure_mono h

private theorem prob_compl_add' (L : Label R α) {s : Set α}
    (hs : MeasurableSet s) : ((L.law Set.univ)⁻¹ • L.law) s + ((L.law Set.univ)⁻¹ • L.law) sᶜ = ((L.law Set.univ)⁻¹ • L.law) Set.univ :=
  MeasureTheory.measure_add_measure_compl hs

private theorem prob_union_disjoint' (L : Label R α) {s t : Set α}
    (hd : Disjoint s t) (ht : MeasurableSet t) :
    ((L.law Set.univ)⁻¹ • L.law) (s ∪ t) = ((L.law Set.univ)⁻¹ • L.law) s + ((L.law Set.univ)⁻¹ • L.law) t :=
  MeasureTheory.measure_union hd ht

section
variable [MeasurableSingletonClass α]

private theorem prob_finset' (L : Label R α) (s : Finset α) :
    ((L.law Set.univ)⁻¹ • L.law) (s : Set α) =
      ∑ i ∈ s, ((L.law Set.univ)⁻¹ • L.law) {i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.coe_insert, ← Set.singleton_union,
      MeasureTheory.measure_union (by rw [Set.disjoint_singleton_left]; exact hi) s.measurableSet,
      Finset.sum_insert hi, ih]

private theorem prob_const_apply' [Nontrivial R] (x : α) {s : Set α}
    (hs : MeasurableSet s) :
    (((Label.const R x).law Set.univ)⁻¹ • (Label.const R x).law) s =
      @ite ENNReal (x ∈ s) (Classical.propDecidable _) 1 0 := by
  rw [prob_apply', const_law_apply' x hs, law_univ']
  by_cases hx : x ∈ s <;> simp only [hx, if_true, if_false]
  · exact ENNReal.div_self
      (ENNReal.ofReal_pos.mpr rr_one_pos').ne' ENNReal.ofReal_lt_top.ne
  · simp

end

private theorem prob_ne_top' (L : Label R α) (s : Set α) :
    ((L.law Set.univ)⁻¹ • L.law) s ≠ ⊤ := by
  rw [MeasureTheory.Measure.smul_apply, smul_eq_mul]
  by_cases h : L.law Set.univ = 0
  · have hs : L.law s = 0 :=
      law_null_of_subset' L (Set.subset_univ s) h
    rw [hs]; simp
  · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr h) (law_ne_top' L s)

private theorem prob_le_one' [Nontrivial R] (L : Label R α) (s : Set α) :
    ((L.law Set.univ)⁻¹ • L.law) s ≤ 1 := by
  rw [← prob_univ' L]
  exact MeasureTheory.measure_mono (Set.subset_univ s)

private theorem prob_empty' (L : Label R α) : ((L.law Set.univ)⁻¹ • L.law) ∅ = 0 :=
  MeasureTheory.measure_empty



private theorem rr_event_union_add_inter' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    rr (L.event (s ∪ t)) + rr (L.event (s ∩ t)) =
      rr (L.event s) + rr (L.event t) := by
  rw [← law_real' L (hs.union ht), ← law_real' L (hs.inter ht),
    ← law_real' L hs, ← law_real' L ht,
    ← ENNReal.toReal_add (law_ne_top' L _) (law_ne_top' L _),
    ← ENNReal.toReal_add (law_ne_top' L s) (law_ne_top' L t),
    law_union_add_inter' L s ht]

private theorem rr_event_sdiff_add_inter' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    rr (L.event (s \ t)) + rr (L.event (s ∩ t)) = rr (L.event s) := by
  rw [← law_real' L (hs.diff ht), ← law_real' L (hs.inter ht),
    ← law_real' L hs,
    ← ENNReal.toReal_add (law_ne_top' L _) (law_ne_top' L _),
    law_sdiff_add_inter' L hs ht]

private theorem rr_event_compl_sub' (L : Label R α) {s : Set α}
    (hs : MeasurableSet s) :
    rr (L.event sᶜ) = rr (1 : R) - rr (L.event s) := by
  have h := law_toReal_add_compl' L hs
  rw [law_real' L hs, law_real' L hs.compl] at h
  linarith

private theorem rr_event_union_le' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    rr (L.event (s ∪ t)) ≤ rr (L.event s) + rr (L.event t) := by
  rw [← law_real' L (hs.union ht), ← law_real' L hs, ← law_real' L ht,
    ← ENNReal.toReal_add (law_ne_top' L s) (law_ne_top' L t)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨law_ne_top' L s, law_ne_top' L t⟩)
    (law_union_le' L s t)

private theorem rr_event_inter_le' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    rr (L.event (s ∩ t)) ≤ rr (L.event s) ∧
    rr (L.event (s ∩ t)) ≤ rr (L.event t) := by
  constructor
  · have h : (L.law (s ∩ t)).toReal ≤ (L.law s).toReal :=
      law_toReal_mono' L Set.inter_subset_left
    rwa [law_real' L (hs.inter ht), law_real' L hs] at h
  · have h : (L.law (s ∩ t)).toReal ≤ (L.law t).toReal :=
      law_toReal_mono' L Set.inter_subset_right
    rwa [law_real' L (hs.inter ht), law_real' L ht] at h

private theorem rr_event_mono' (L : Label R α) {s t : Set α}
    (hst : s ⊆ t) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    rr (L.event s) ≤ rr (L.event t) := by
  have h := law_toReal_mono' L hst
  rwa [law_real' L hs, law_real' L ht] at h

private theorem rr_event_empty_univ' (L : Label R α) :
    rr (L.event ∅) = 0 ∧ rr (L.event Set.univ) = rr (1 : R) := by
  have h0 : rr (0 : R) = 0 := dist_eq_zero.mpr rfl
  exact ⟨by rw [L.event_empty]; exact h0, by rw [L.event_univ]⟩

private theorem rr_event_union_disjoint' (L : Label R α) {s t : Set α}
    (hd : Disjoint s t) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    rr (L.event (s ∪ t)) = rr (L.event s) + rr (L.event t) := by
  rw [← law_real' L (hs.union ht), ← law_real' L hs, ← law_real' L ht,
    ← ENNReal.toReal_add (law_ne_top' L s) (law_ne_top' L t),
    law_union_disjoint' L hd ht]

section
variable [MeasurableSingletonClass α]

private theorem rr_event_finset' (L : Label R α) (s : Finset α) :
    rr (L.event ↑s) = ∑ i ∈ s, rr (L.event {i}) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, (rr_event_empty_univ' L).1, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.coe_insert, ← Set.singleton_union,
      rr_event_union_disjoint' L
        (by rw [Set.disjoint_singleton_left]; exact ha)
        (measurableSet_singleton a) s.measurableSet,
      ih, Finset.sum_insert ha]

private theorem rr_event_fintype_sum' [Fintype α] (L : Label R α) :
    ∑ i, rr (L.event {i}) = rr (1 : R) := by
  rw [← rr_event_finset' L Finset.univ, Finset.coe_univ,
    (rr_event_empty_univ' L).2]

private theorem rr_event_insert' (L : Label R α) {a : α} {s : Finset α}
    (ha : a ∉ s) :
    rr (L.event ↑(insert a s)) = rr (L.event {a}) + rr (L.event ↑s) := by
  rw [rr_event_finset', Finset.sum_insert ha, rr_event_finset']

private theorem rr_event_erase' (L : Label R α) {a : α} {s : Finset α}
    (ha : a ∈ s) :
    rr (L.event ↑s) = rr (L.event {a}) + rr (L.event ↑(s.erase a)) := by
  have h := rr_event_insert' L (Finset.notMem_erase a s)
  rwa [Finset.insert_erase ha] at h

end

private theorem rr_event_const' (x : α) {s : Set α} (hs : MeasurableSet s) :
    rr ((Label.const R x).event s) =
      @ite ℝ (x ∈ s) (Classical.propDecidable _) (rr (1 : R)) 0 := by
  have h0 : rr (0 : R) = 0 := dist_eq_zero.mpr rfl
  rw [event_const' x hs]
  by_cases hx : x ∈ s <;> simp [hx, h0]

private theorem rr_event_map' {β' : Type*} [MeasurableSpace β']
    (L : Label R α) {f : α → β'} (hf : Measurable f) {s : Set β'}
    (hs : MeasurableSet s) :
    rr ((L.map f).event s) = rr (L.event (f ⁻¹' s)) := by
  rw [← law_real' (L.map f) hs, ← law_real' L (hf hs),
    law_map_apply' L hf hs]

private theorem rr_event_fst_snd' {β' : Type*} [MeasurableSpace β']
    (J : Label R (α × β')) {s : Set α} {t : Set β'}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    rr (J.fst.event s) = rr (J.event (Prod.fst ⁻¹' s)) ∧
    rr (J.snd.event t) = rr (J.event (Prod.snd ⁻¹' t)) :=
  ⟨rr_event_map' J measurable_fst hs, rr_event_map' J measurable_snd ht⟩

private theorem prob_toReal_rr_event' (L : Label R α) {s : Set α}
    (hs : MeasurableSet s) :
    (((L.law Set.univ)⁻¹ • L.law) s).toReal =
      rr (L.event s) / rr (1 : R) := by
  rw [prob_real' L s, law_real' L hs]

private theorem rr_event_nonneg_eq_zero' (L : Label R α) (s : Set α) :
    0 ≤ rr (L.event s) ∧ (rr (L.event s) = 0 ↔ L.event s = 0) :=
  ⟨rr_nonneg' _, dist_eq_zero⟩


end E14AuxC

theorem Conjectures.Bsd.ClosureLabelEventRrRealApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (s ∪ t)) + Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (s ∩ t)) = Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s) + Conjectures.Bsd.RadcomMegaC07C08.rr (L.event t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (s \ t)) + Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (s ∩ t)) = Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr (L.event sᶜ) = Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R) - Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (s ∪ t)) ≤ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s) + Conjectures.Bsd.RadcomMegaC07C08.rr (L.event t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (s ∩ t)) ≤ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s) ∧ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (s ∩ t)) ≤ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, s ⊆ t → MeasurableSet s → MeasurableSet t → Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s) ≤ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α), Conjectures.Bsd.RadcomMegaC07C08.rr (L.event ∅) = 0 ∧ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event Set.univ) = Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, Disjoint s t → MeasurableSet s → MeasurableSet t → Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (s ∪ t)) = Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s) + Conjectures.Bsd.RadcomMegaC07C08.rr (L.event t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Finset α), Conjectures.Bsd.RadcomMegaC07C08.rr (L.event ↑s) = ∑ i ∈ s, Conjectures.Bsd.RadcomMegaC07C08.rr (L.event {i})) ∧ (∀ [Fintype α] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α), ∑ i, Conjectures.Bsd.RadcomMegaC07C08.rr (L.event {i}) = Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R)) ∧ (∀ (x : α) {s : Set α}, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr ((Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).event s) = @ite ℝ (x ∈ s) (Classical.propDecidable _) (Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R)) 0) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β} {s : Set β}, Measurable f → MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.rr ((Conjectures.Bsd.RadcomMegaC07C08.Label.map L f).event s) = Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (f ⁻¹' s))) ∧ (∀ (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × β)) {s : Set α} {t : Set β}, MeasurableSet s → MeasurableSet t → Conjectures.Bsd.RadcomMegaC07C08.rr (J.fst.event s) = Conjectures.Bsd.RadcomMegaC07C08.rr (J.event (Prod.fst ⁻¹' s)) ∧ Conjectures.Bsd.RadcomMegaC07C08.rr (J.snd.event t) = Conjectures.Bsd.RadcomMegaC07C08.rr (J.event (Prod.snd ⁻¹' t))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → (((L.law Set.univ)⁻¹ • L.law) s).toReal = Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s) / Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R)))) := by
  intro R _ _ α β _ _ _
  refine ⟨(by intro L s t hs ht; exact E14AuxC.rr_event_union_add_inter' L hs ht),
    (by intro L s t hs ht; exact E14AuxC.rr_event_sdiff_add_inter' L hs ht),
    (by intro L s hs; exact E14AuxC.rr_event_compl_sub' L hs),
    (by intro L s t hs ht; exact E14AuxC.rr_event_union_le' L hs ht),
    (by intro L s t hs ht; exact E14AuxC.rr_event_inter_le' L hs ht),
    (by intro L s t hst hs ht; exact E14AuxC.rr_event_mono' L hst hs ht),
    (by intro L; exact E14AuxC.rr_event_empty_univ' L),
    (by intro L s t hd hs ht; exact E14AuxC.rr_event_union_disjoint' L hd hs ht),
    (by intro L s; exact E14AuxC.rr_event_finset' L s),
    (by intro _ L; exact E14AuxC.rr_event_fintype_sum' L),
    (by intro x s hs; exact E14AuxC.rr_event_const' x hs),
    (by intro L f s hf hs; exact E14AuxC.rr_event_map' L hf hs),
    (by intro J s t hs ht; exact E14AuxC.rr_event_fst_snd' J hs ht),
    (by intro L s hs; exact E14AuxC.prob_toReal_rr_event' L hs)⟩
