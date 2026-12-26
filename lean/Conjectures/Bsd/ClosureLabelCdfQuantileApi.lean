import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open scoped Classical

namespace E24AuxD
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



private theorem prob_iUnion_mono' (L : Label R α) (s : ℕ → Set α)
    (hm : Monotone s) :
    ((L.law Set.univ)⁻¹ • L.law) (⋃ n, s n) =
      ⨆ n, ((L.law Set.univ)⁻¹ • L.law) (s n) :=
  hm.measure_iUnion

private theorem prob_iInter_antitone' (L : Label R α) (s : ℕ → Set α)
    (hm : Antitone s) (hmeas : ∀ n, MeasurableSet (s n)) :
    ((L.law Set.univ)⁻¹ • L.law) (⋂ n, s n) =
      ⨅ n, ((L.law Set.univ)⁻¹ • L.law) (s n) :=
  hm.measure_iInter (fun n => (hmeas n).nullMeasurableSet)
    ⟨0, prob_ne_top' L (s 0)⟩

private theorem prob_iInter_le_le_iUnion' {ι : Type*} (L : Label R α)
    (s : ι → Set α) (i : ι) :
    ((L.law Set.univ)⁻¹ • L.law) (⋂ i, s i) ≤
        ((L.law Set.univ)⁻¹ • L.law) (s i) ∧
      ((L.law Set.univ)⁻¹ • L.law) (s i) ≤
        ((L.law Set.univ)⁻¹ • L.law) (⋃ i, s i) :=
  ⟨MeasureTheory.measure_mono (Set.iInter_subset s i),
   MeasureTheory.measure_mono (Set.subset_iUnion s i)⟩

private theorem prob_iUnion_null' {ι : Type*} [Countable ι]
    (L : Label R α) (s : ι → Set α)
    (h : ∀ i, ((L.law Set.univ)⁻¹ • L.law) (s i) = 0) :
    ((L.law Set.univ)⁻¹ • L.law) (⋃ i, s i) = 0 :=
  MeasureTheory.measure_iUnion_null h

private theorem ae_prob_inter' (L : Label R α) (s t : Set α) :
    (Filter.Eventually (fun x => x ∈ s ∩ t)
        (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law)) ↔
      Filter.Eventually (fun x => x ∈ s)
          (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law)) ∧
        Filter.Eventually (fun x => x ∈ t)
          (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law))) := by
  constructor
  · intro h
    exact ⟨h.mono (fun x hx => hx.1), h.mono (fun x hx => hx.2)⟩
  · intro h
    exact (h.1.and h.2).mono (fun x hx => hx)

private theorem ae_prob_union_of_left' (L : Label R α) (s t : Set α)
    (h : Filter.Eventually (fun x => x ∈ s)
      (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law))) :
    Filter.Eventually (fun x => x ∈ s ∪ t)
      (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law)) :=
  h.mono (fun x hx => Or.inl hx)

private theorem ae_prob_iInter' (L : Label R α) (s : ℕ → Set α)
    (h : ∀ n, Filter.Eventually (fun x => x ∈ s n)
      (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law))) :
    Filter.Eventually (fun x => x ∈ ⋂ n, s n)
      (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law)) := by
  have hnull : ∀ n, ((L.law Set.univ)⁻¹ • L.law) (s n)ᶜ = 0 :=
    fun n => MeasureTheory.mem_ae_iff.mp (h n)
  rw [Filter.Eventually, Set.setOf_mem_eq, MeasureTheory.mem_ae_iff,
    Set.compl_iInter]
  exact MeasureTheory.measure_iUnion_null hnull

private theorem ae_const_prob' [Nontrivial R] [MeasurableSingletonClass α] (x : α) {s : Set α}
    (hs : MeasurableSet s) :
    (Filter.Eventually (fun y => y ∈ s)
        (MeasureTheory.ae
          (((Label.const R x).law Set.univ)⁻¹ • (Label.const R x).law)) ↔
      x ∈ s) := by
  have hcompl : (((Label.const R x).law Set.univ)⁻¹ •
      (Label.const R x).law) sᶜ =
      @ite ENNReal (x ∈ sᶜ) (Classical.propDecidable _) 1 0 :=
    prob_const_apply' x hs.compl
  constructor
  · intro h
    by_contra hx
    have hmem : s ∈ MeasureTheory.ae
        (((Label.const R x).law Set.univ)⁻¹ • (Label.const R x).law) := h
    rw [MeasureTheory.mem_ae_iff, hcompl] at hmem
    have hx' : x ∈ sᶜ := hx
    rw [if_pos hx'] at hmem
    exact one_ne_zero hmem
  · intro hx
    have hmem : (((Label.const R x).law Set.univ)⁻¹ •
        (Label.const R x).law) sᶜ = 0 := by
      rw [hcompl, if_neg (by simpa using hx)]
    exact MeasureTheory.mem_ae_iff.mpr hmem

private theorem ae_prob_map' {β' : Type*} [MeasurableSpace β']
    (L : Label R α) {f : α → β'} (hf : Measurable f)
    {p : β' → Prop} (hp : MeasurableSet {y | p y}) :
    (Filter.Eventually p
        (MeasureTheory.ae
          (((L.map f).law Set.univ)⁻¹ • (L.map f).law)) ↔
      Filter.Eventually (fun x => p (f x))
        (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law))) := by
  rw [prob_map' L hf]
  exact MeasureTheory.ae_map_iff hf.aemeasurable hp

private theorem ae_prob_fst_snd' {β' : Type*} [MeasurableSpace β']
    (J : Label R (α × β')) {s : Set α} {t : Set β'}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (Filter.Eventually (fun x => x ∈ s)
        (MeasureTheory.ae ((J.fst.law Set.univ)⁻¹ • J.fst.law)) ↔
      Filter.Eventually (fun p => p.1 ∈ s)
        (MeasureTheory.ae ((J.law Set.univ)⁻¹ • J.law))) ∧
    (Filter.Eventually (fun y => y ∈ t)
        (MeasureTheory.ae ((J.snd.law Set.univ)⁻¹ • J.snd.law)) ↔
      Filter.Eventually (fun p => p.2 ∈ t)
        (MeasureTheory.ae ((J.law Set.univ)⁻¹ • J.law))) :=
  ⟨ae_prob_map' J measurable_fst hs, ae_prob_map' J measurable_snd ht⟩

private theorem law_eq_zero_iff_event' (L : Label R α) {s : Set α}
    (hs : MeasurableSet s) : (L.law s = 0 ↔ L.event s = 0) := by
  rw [L.law_apply hs]
  constructor
  · intro h
    have hrr : rr (L.event s) = 0 := by
      by_contra hne
      exact (ENNReal.ofReal_pos.mpr
        (lt_of_le_of_ne (rr_nonneg' _) (Ne.symm hne))).ne' h
    exact dist_eq_zero.mp hrr
  · intro h
    have h0 : rr (0 : R) = 0 := dist_eq_zero.mpr rfl
    rw [h, h0, ENNReal.ofReal_zero]

private theorem prob_eq_zero_iff_law' (L : Label R α) (s : Set α) :
    (((L.law Set.univ)⁻¹ • L.law) s = 0 ↔ L.law s = 0) := by
  constructor
  · intro h
    by_cases hu : L.law Set.univ = 0
    · exact law_null_of_subset' L (Set.subset_univ s) hu
    · rw [MeasureTheory.Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h
      cases h with
      | inl h => exact absurd (ENNReal.inv_eq_zero.mp h) (law_ne_top' L _)
      | inr h => exact h
  · intro h
    rw [MeasureTheory.Measure.smul_apply, smul_eq_mul, h, mul_zero]

private theorem event_eq_one_iff_ae_prob' (L : Label R α) {s : Set α}
    (hs : MeasurableSet s) :
    (L.event s = 1 ↔ Filter.Eventually (fun x => x ∈ s)
      (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law))) := by
  have h1 : (L.event s = 1 ↔ L.law sᶜ = 0) := by
    rw [law_eq_zero_iff_event' L hs.compl, L.event_compl hs]
    constructor
    · intro h; rw [h, sub_self]
    · intro h; exact (sub_eq_zero.mp h).symm
  rw [h1]
  constructor
  · intro h
    exact MeasureTheory.mem_ae_iff.mpr
      ((prob_eq_zero_iff_law' L sᶜ).mpr h)
  · intro h
    have hmem : s ∈ MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law) := h
    rw [MeasureTheory.mem_ae_iff] at hmem
    exact (prob_eq_zero_iff_law' L sᶜ).mp hmem

private theorem prob_eq_one_iff_event' [Nontrivial R] (L : Label R α)
    {s : Set α} (hs : MeasurableSet s) :
    (((L.law Set.univ)⁻¹ • L.law) s = 1 ↔ L.event s = 1) := by
  have hsum := prob_compl_add' L hs
  rw [prob_univ' L] at hsum
  constructor
  · intro h
    have hc : ((L.law Set.univ)⁻¹ • L.law) sᶜ = 0 := by
      rw [MeasureTheory.measure_compl hs (prob_ne_top' L s),
        prob_univ' L, h, tsub_self]
    exact (event_eq_one_iff_ae_prob' L hs).mpr
      (MeasureTheory.mem_ae_iff.mpr hc)
  · intro h
    have hc : ((L.law Set.univ)⁻¹ • L.law) sᶜ = 0 := by
      have hmem : s ∈ MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law) :=
        (event_eq_one_iff_ae_prob' L hs).mp h
      rwa [MeasureTheory.mem_ae_iff] at hmem
    rw [hc, add_zero] at hsum
    exact hsum

private theorem prob_eq_zero_iff_event' (L : Label R α) {s : Set α}
    (hs : MeasurableSet s) :
    (((L.law Set.univ)⁻¹ • L.law) s = 0 ↔ L.event s = 0) := by
  rw [prob_eq_zero_iff_law', law_eq_zero_iff_event' L hs]

private theorem ae_prob_compl_iff' (L : Label R α) (s : Set α) :
    (Filter.Eventually (fun x => x ∈ sᶜ)
        (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law)) ↔
      L.law s = 0) := by
  constructor
  · intro h
    have hmem : sᶜ ∈ MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law) := h
    rw [MeasureTheory.mem_ae_iff, compl_compl] at hmem
    exact (prob_eq_zero_iff_law' L s).mp hmem
  · intro h
    have hmem : ((L.law Set.univ)⁻¹ • L.law) (sᶜ)ᶜ = 0 := by
      rw [compl_compl]
      exact (prob_eq_zero_iff_law' L s).mpr h
    exact MeasureTheory.mem_ae_iff.mpr hmem



private theorem event_map'' {β' : Type*} [MeasurableSpace β']
    (L : Label R α) {f : α → β'} (hf : Measurable f)
    {s : Set β'} (hs : MeasurableSet s) :
    (L.map f).event s = L.event (f ⁻¹' s) := by
  unfold Label.map Label.mapMeasurable Label.ofEvent
  rw [dif_pos hf]
  simp only []
  exact if_pos hs

private theorem prob_map_apply'' {β' : Type*} [MeasurableSpace β']
    (L : Label R α) {f : α → β'} (hf : Measurable f)
    {s : Set β'} (hs : MeasurableSet s) :
    (((L.map f).law Set.univ)⁻¹ • (L.map f).law) s =
      ((L.law Set.univ)⁻¹ • L.law) (f ⁻¹' s) := by
  rw [prob_map' L hf, MeasureTheory.Measure.map_apply hf hs]

private theorem prob_map_boolean' {β' : Type*} [MeasurableSpace β']
    (L : Label R α) {f : α → β'} (hf : Measurable f)
    {s t : Set β'} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (((L.map f).law Set.univ)⁻¹ • (L.map f).law) (s ∩ t) =
        ((L.law Set.univ)⁻¹ • L.law) (f ⁻¹' s ∩ f ⁻¹' t) ∧
      (((L.map f).law Set.univ)⁻¹ • (L.map f).law) (s ∪ t) =
        ((L.law Set.univ)⁻¹ • L.law) (f ⁻¹' s ∪ f ⁻¹' t) ∧
      (((L.map f).law Set.univ)⁻¹ • (L.map f).law) (s \ t) =
        ((L.law Set.univ)⁻¹ • L.law) (f ⁻¹' s \ f ⁻¹' t) ∧
      (((L.map f).law Set.univ)⁻¹ • (L.map f).law)
          ((s \ t) ∪ (t \ s)) =
        ((L.law Set.univ)⁻¹ • L.law)
          ((f ⁻¹' s \ f ⁻¹' t) ∪ (f ⁻¹' t \ f ⁻¹' s)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [prob_map_apply'' L hf (hs.inter ht), Set.preimage_inter]
  · rw [prob_map_apply'' L hf (hs.union ht), Set.preimage_union]
  · rw [prob_map_apply'' L hf (hs.diff ht), Set.preimage_diff]
  · rw [prob_map_apply'' L hf ((hs.diff ht).union (ht.diff hs)),
      Set.preimage_union, Set.preimage_diff, Set.preimage_diff]

private theorem map_compl_boolean' {β' : Type*} [MeasurableSpace β']
    (L : Label R α) {f : α → β'} (hf : Measurable f)
    {s : Set β'} (hs : MeasurableSet s) :
    (((L.map f).law Set.univ)⁻¹ • (L.map f).law) sᶜ =
        ((L.law Set.univ)⁻¹ • L.law) (f ⁻¹' s)ᶜ ∧
      (L.map f).event sᶜ = L.event (f ⁻¹' s)ᶜ ∧
      (L.map f).law sᶜ = L.law (f ⁻¹' s)ᶜ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [prob_map_apply'' L hf hs.compl, Set.preimage_compl]
  · rw [event_map'' L hf hs.compl, Set.preimage_compl]
  · rw [law_map_apply' L hf hs.compl, Set.preimage_compl]

private theorem event_map_boolean' {β' : Type*} [MeasurableSpace β']
    (L : Label R α) {f : α → β'} (hf : Measurable f)
    {s t : Set β'} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (L.map f).event (s ∩ t) = L.event (f ⁻¹' s ∩ f ⁻¹' t) ∧
      (L.map f).event (s ∪ t) = L.event (f ⁻¹' s ∪ f ⁻¹' t) ∧
      (L.map f).event (s \ t) = L.event (f ⁻¹' s \ f ⁻¹' t) ∧
      (L.map f).event ((s \ t) ∪ (t \ s)) =
        L.event ((f ⁻¹' s \ f ⁻¹' t) ∪ (f ⁻¹' t \ f ⁻¹' s)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [event_map'' L hf (hs.inter ht), Set.preimage_inter]
  · rw [event_map'' L hf (hs.union ht), Set.preimage_union]
  · rw [event_map'' L hf (hs.diff ht), Set.preimage_diff]
  · rw [event_map'' L hf ((hs.diff ht).union (ht.diff hs)),
      Set.preimage_union, Set.preimage_diff, Set.preimage_diff]


private theorem measure_mono_ae_gen (μ : MeasureTheory.Measure α)
    (s t : Set α)
    (h : Filter.Eventually (fun x => x ∈ s → x ∈ t)
      (MeasureTheory.ae μ)) :
    μ s ≤ μ t := by
  have hnull : μ (s \ t) = 0 := by
    have hmem : (s \ t)ᶜ ∈ MeasureTheory.ae μ :=
      h.mono (fun x hx hxt => hxt.2 (hx hxt.1))
    rwa [MeasureTheory.mem_ae_iff, compl_compl] at hmem
  have hsub : s ⊆ t ∪ (s \ t) := by
    intro x hx
    by_cases hxt : x ∈ t
    · exact Or.inl hxt
    · exact Or.inr ⟨hx, hxt⟩
  calc μ s ≤ μ (t ∪ (s \ t)) := MeasureTheory.measure_mono hsub
    _ ≤ μ t + μ (s \ t) := MeasureTheory.measure_union_le t (s \ t)
    _ = μ t := by rw [hnull, add_zero]

private theorem measure_congr_ae_gen (μ : MeasureTheory.Measure α)
    (s t : Set α)
    (h : Filter.Eventually (fun x => x ∈ s ↔ x ∈ t)
      (MeasureTheory.ae μ)) :
    μ s = μ t :=
  le_antisymm
    (measure_mono_ae_gen μ s t
      (h.mono (fun x hx hxs => hx.mp hxs)))
    (measure_mono_ae_gen μ t s
      (h.mono (fun x hx hxt => hx.mpr hxt)))

private theorem prob_mono_ae' (L : Label R α) (s t : Set α)
    (h : Filter.Eventually (fun x => x ∈ s → x ∈ t)
      (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law))) :
    ((L.law Set.univ)⁻¹ • L.law) s ≤
      ((L.law Set.univ)⁻¹ • L.law) t :=
  measure_mono_ae_gen _ s t h

private theorem prob_law_congr_ae' (L : Label R α) (s t : Set α) :
    (Filter.Eventually (fun x => x ∈ s ↔ x ∈ t)
        (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law)) →
      ((L.law Set.univ)⁻¹ • L.law) s =
        ((L.law Set.univ)⁻¹ • L.law) t) ∧
    (Filter.Eventually (fun x => x ∈ s ↔ x ∈ t)
        (MeasureTheory.ae L.law) → L.law s = L.law t) :=
  ⟨fun h => measure_congr_ae_gen _ s t h,
   fun h => measure_congr_ae_gen _ s t h⟩

private theorem ae_prob_inter_union' (L : Label R α) (s t : Set α)
    (h : Filter.Eventually (fun x => x ∈ s)
      (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law))) :
    ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) =
        ((L.law Set.univ)⁻¹ • L.law) t ∧
      ((L.law Set.univ)⁻¹ • L.law) (s ∪ t) =
        ((L.law Set.univ)⁻¹ • L.law) Set.univ :=
  ⟨measure_congr_ae_gen _ (s ∩ t) t
     (h.mono (fun x hx => ⟨fun hxt => hxt.2, fun hxt => ⟨hx, hxt⟩⟩)),
   measure_congr_ae_gen _ (s ∪ t) Set.univ
     (h.mono (fun x hx => ⟨fun _ => Set.mem_univ x,
       fun _ => Or.inl hx⟩))⟩

private theorem ae_prob_compl_union_inter' (L : Label R α)
    (s t : Set α)
    (h : Filter.Eventually (fun x => x ∈ sᶜ)
      (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law))) :
    ((L.law Set.univ)⁻¹ • L.law) (s ∪ t) =
        ((L.law Set.univ)⁻¹ • L.law) t ∧
      ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) = 0 := by
  refine ⟨measure_congr_ae_gen _ (s ∪ t) t ?_, ?_⟩
  · exact h.mono (fun x hx => ⟨fun hxt => hxt.elim
      (fun hxs => absurd hxs hx) id, fun hxt => Or.inr hxt⟩)
  · have hs0 : ((L.law Set.univ)⁻¹ • L.law) s = 0 := by
      have hmem : sᶜ ∈ MeasureTheory.ae
          ((L.law Set.univ)⁻¹ • L.law) := h
      rwa [MeasureTheory.mem_ae_iff, compl_compl] at hmem
    exact le_antisymm
      (le_trans (MeasureTheory.measure_mono Set.inter_subset_left)
        (le_of_eq hs0)) bot_le

private theorem event_one_zero_prob' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (_ht : MeasurableSet t) :
    (L.event s = 1 →
        ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) =
          ((L.law Set.univ)⁻¹ • L.law) t) ∧
    (L.event s = 0 →
        ((L.law Set.univ)⁻¹ • L.law) (s ∪ t) =
          ((L.law Set.univ)⁻¹ • L.law) t) := by
  constructor
  · intro h1
    exact (ae_prob_inter_union' L s t
      ((event_eq_one_iff_ae_prob' L hs).mp h1)).1
  · intro h0
    have h1 : L.event sᶜ = 1 := by
      rw [L.event_compl hs, h0, sub_zero]
    exact (ae_prob_compl_union_inter' L s t
      ((event_eq_one_iff_ae_prob' L hs.compl).mp h1)).1

private theorem ae_prob_and_or' (L : Label R α) (p q : α → Prop) :
    (Filter.Eventually (fun x => p x ∧ q x)
        (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law)) ↔
      Filter.Eventually p
          (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law)) ∧
        Filter.Eventually q
          (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law))) ∧
    (Filter.Eventually p
        (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law)) →
      Filter.Eventually (fun x => p x ∨ q x)
        (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law))) := by
  refine ⟨⟨fun h => ⟨h.mono (fun x hx => hx.1),
    h.mono (fun x hx => hx.2)⟩,
    fun h => (h.1.and h.2).mono (fun x hx => hx)⟩,
    fun h => h.mono (fun x hx => Or.inl hx)⟩

private theorem ae_const_prob_eq' [Nontrivial R]
    [MeasurableSingletonClass α] (x a : α) :
    (Filter.Eventually (fun y => y = a)
        (MeasureTheory.ae
          (((Label.const R x).law Set.univ)⁻¹ •
            (Label.const R x).law)) ↔ x = a) := by
  have h : (Filter.Eventually (fun y => y ∈ ({a} : Set α))
        (MeasureTheory.ae
          (((Label.const R x).law Set.univ)⁻¹ •
            (Label.const R x).law)) ↔ x ∈ ({a} : Set α)) :=
    ae_const_prob' x (measurableSet_singleton a)
  constructor
  · intro hev
    have hmem : x ∈ ({a} : Set α) := h.mp hev
    exact hmem
  · intro hxa
    apply h.mpr
    rw [hxa]
    exact rfl



private theorem event_empty'' (L : Label R α) : L.event ∅ = 0 := by
  simpa using L.event_compl MeasurableSet.univ

private theorem subset_mul'' (L : Label R α) {s t : Set α} (h : s ⊆ t)
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event s * L.event t = L.event s := by
  rw [← L.event_inter hs ht, Set.inter_eq_left.mpr h]

private theorem event_sdiff'' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s \ t) = L.event s - L.event s * L.event t := by
  rw [Set.diff_eq, L.event_inter hs ht.compl, L.event_compl ht,
    mul_sub, mul_one]

private theorem event_union_disjoint'' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hd : Disjoint s t) :
    L.event (s ∪ t) = L.event s + L.event t := by
  have hmul : L.event s * L.event t = 0 := by
    rw [← L.event_inter hs ht, hd.inter_eq, event_empty'']
  rw [← compl_compl (s ∪ t), Set.compl_union,
    L.event_compl (hs.compl.inter ht.compl),
    L.event_inter hs.compl ht.compl, L.event_compl hs,
    L.event_compl ht, sub_mul, one_mul, mul_sub, mul_one, hmul]
  abel

private theorem rr_add_disjoint'' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hd : Disjoint s t) :
    rr (L.event (s ∪ t)) = rr (L.event s) + rr (L.event t) := by
  rw [← law_real' L (hs.union ht), ← law_real' L hs,
    ← law_real' L ht, MeasureTheory.measure_union hd ht,
    ENNReal.toReal_add (law_ne_top' L s) (law_ne_top' L t)]


private theorem d_cdf_mono [Nontrivial R] (L : Label R α)
    {g : α → ℝ} (hg : Measurable g) {a b : ℝ} (hab : a ≤ b) :
    ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ a} ≤
        ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ b} ∧
      ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ b} ≤ 1 ∧
      (((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ b}).toReal ≤ 1 ∧
      ((L.law Set.univ)⁻¹ • L.law) {x | b < g x} =
        1 - ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ b} := by
  refine ⟨MeasureTheory.measure_mono fun x hx => le_trans hx hab,
    prob_le_one' L _, ?_, ?_⟩
  · have h := ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one' L {x | g x ≤ b})
    rwa [ENNReal.toReal_one] at h
  · have hcompl : {x | b < g x} = {x | g x ≤ b}ᶜ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    rw [hcompl, MeasureTheory.measure_compl
      (measurableSet_le hg measurable_const)
      (prob_ne_top' L _), prob_univ' L]

private theorem d_cdf_const [Nontrivial R] (L : Label R α)
    (c t : ℝ) :
    ((L.law Set.univ)⁻¹ • L.law) {x | (fun _ => c) x ≤ t} =
        (if c ≤ t then 1 else 0) ∧
      L.law {x | (fun _ => c) x ≤ t} =
        (if c ≤ t then ENNReal.ofReal (rr (1 : R)) else 0) := by
  by_cases h : c ≤ t
  · have hset : {x : α | (fun _ => c) x ≤ t} = Set.univ := by
      ext x; simp [h]
    refine ⟨?_, ?_⟩ <;> rw [hset, if_pos h]
    · exact prob_univ' L
    · exact law_univ' L
  · have hset : {x : α | (fun _ => c) x ≤ t} = ∅ := by
      ext x; simp [h]
    refine ⟨?_, ?_⟩ <;> rw [hset, if_neg h] <;> simp

private theorem d_cdf_shift (L : Label R α) (g : α → ℝ)
    (d t : ℝ) :
    ((L.law Set.univ)⁻¹ • L.law) {x | g x + d ≤ t} =
        ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t - d} ∧
      ((L.law Set.univ)⁻¹ • L.law) {x | -g x ≤ t} =
        ((L.law Set.univ)⁻¹ • L.law) {x | -t ≤ g x} ∧
      ∀ {c : ℝ}, 0 < c →
        ((L.law Set.univ)⁻¹ • L.law) {x | c * g x ≤ t} =
          ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t / c} := by
  refine ⟨?_, ?_, ?_⟩
  · congr 1
    ext x
    simp only [Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  · congr 1
    ext x
    simp only [Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  · intro c hc
    congr 1
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      exact (le_div_iff₀ hc).mpr (by linarith [h])
    · intro h
      have h2 : g x * c ≤ t := (le_div_iff₀ hc).mp h
      linarith [h2]

private theorem d_cdf_map {β' : Type*} [MeasurableSpace β']
    (L : Label R α) {φ : α → β'} {h : β' → ℝ}
    (hφ : Measurable φ) (hh : Measurable h) (t : ℝ) :
    (((L.map φ).law Set.univ)⁻¹ • (L.map φ).law)
        {y | h y ≤ t} =
      ((L.law Set.univ)⁻¹ • L.law) {x | h (φ x) ≤ t} := by
  rw [prob_map_apply'' L hφ
    (measurableSet_le hh measurable_const)]
  rfl

private theorem d_cdf_marginal {β' : Type*}
    [MeasurableSpace β'] (J : Label R (α × β'))
    {g : α → ℝ} {h : β' → ℝ} (hg : Measurable g)
    (hh : Measurable h) (t : ℝ) :
    ((J.fst.law Set.univ)⁻¹ • J.fst.law) {y | g y ≤ t} =
        ((J.law Set.univ)⁻¹ • J.law) {p | g p.1 ≤ t} ∧
      ((J.snd.law Set.univ)⁻¹ • J.snd.law) {y | h y ≤ t} =
        ((J.law Set.univ)⁻¹ • J.law) {p | h p.2 ≤ t} := by
  have hfst : J.fst = J.map Prod.fst := rfl
  have hsnd : J.snd = J.map Prod.snd := rfl
  rw [hfst, hsnd]
  exact ⟨d_cdf_map J measurable_fst hg t,
    d_cdf_map J measurable_snd hh t⟩

private theorem d_cdf_interval [Nontrivial R] (L : Label R α)
    {g : α → ℝ} (hg : Measurable g) {a b : ℝ} (hab : a ≤ b) :
    ((L.law Set.univ)⁻¹ • L.law) {x | a < g x ∧ g x ≤ b} =
        ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ b} -
          ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ a} ∧
      (((L.law Set.univ)⁻¹ • L.law)
          {x | a < g x ∧ g x ≤ b}).toReal =
        (((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ b}).toReal -
          (((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ a}).toReal ∧
      ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ b} =
        ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ a} +
          ((L.law Set.univ)⁻¹ • L.law)
            {x | a < g x ∧ g x ≤ b} := by
  have hdisj : Disjoint {x | g x ≤ a}
      {x | a < g x ∧ g x ≤ b} := by
    rw [Set.disjoint_left]
    rintro x hx ⟨hx2, -⟩
    exact not_lt.mpr hx hx2
  have hunion : {x | g x ≤ a} ∪ {x | a < g x ∧ g x ≤ b} =
      {x | g x ≤ b} := by
    ext x
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact le_trans h hab
      · exact h
    · intro h
      by_cases ha : g x ≤ a
      · exact Or.inl ha
      · exact Or.inr ⟨not_le.mp ha, h⟩
  have hsum : ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ b} =
      ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ a} +
        ((L.law Set.univ)⁻¹ • L.law)
          {x | a < g x ∧ g x ≤ b} := by
    rw [← hunion, MeasureTheory.measure_union hdisj
      ((measurableSet_lt measurable_const hg).inter
        (measurableSet_le hg measurable_const))]
  refine ⟨?_, ?_, hsum⟩
  · rw [hsum, ENNReal.add_sub_cancel_left (prob_ne_top' L _)]
  · have htr := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (prob_ne_top' L _) (prob_ne_top' L _)]
      at htr
    linarith
private theorem d_cdf_tendsto [Nontrivial R] (L : Label R α)
    {g : α → ℝ} (hg : Measurable g) :
    Filter.Tendsto
        (fun t => ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t})
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun t => ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t})
        Filter.atBot (nhds 0) := by
  have hmono : ∀ {a b : ℝ}, a ≤ b →
      ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ a} ≤
        ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ b} :=
    fun hab => MeasureTheory.measure_mono
      fun x hx => le_trans hx hab
  have hseq_top : Filter.Tendsto
      (fun n : ℕ => ((L.law Set.univ)⁻¹ • L.law)
        {x | g x ≤ (n : ℝ)}) Filter.atTop (nhds 1) := by
    have hunion : (⋃ n : ℕ, {x | g x ≤ (n : ℝ)}) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_setOf_eq,
        Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (g x)
      exact ⟨n, hn.le⟩
    have hmono_seq : Monotone
        (fun n : ℕ => {x | g x ≤ (n : ℝ)}) :=
      fun m n hmn x hx =>
        (le_trans hx (by exact_mod_cast hmn) : g x ≤ (n : ℝ))
    have hsup : (⨆ n : ℕ, ((L.law Set.univ)⁻¹ • L.law)
        {x | g x ≤ (n : ℝ)}) = 1 := by
      rw [← hmono_seq.measure_iUnion, hunion, prob_univ' L]
    have h := tendsto_atTop_ciSup
      (f := fun n : ℕ => ((L.law Set.univ)⁻¹ • L.law)
        {x | g x ≤ (n : ℝ)})
      (fun m n hmn => hmono (by exact_mod_cast hmn))
      ⟨1, by rintro _ ⟨n, rfl⟩; exact prob_le_one' L _⟩
    rwa [hsup] at h
  have hseq_bot : Filter.Tendsto
      (fun n : ℕ => ((L.law Set.univ)⁻¹ • L.law)
        {x | g x ≤ -(n : ℝ)}) Filter.atTop (nhds 0) := by
    have hinter : (⋂ n : ℕ, {x | g x ≤ -(n : ℝ)}) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_setOf_eq,
        Set.mem_empty_iff_false, iff_false]
      intro h
      obtain ⟨n, hn⟩ := exists_nat_gt (-g x)
      have hle := h n
      linarith
    have hanti_seq : Antitone
        (fun n : ℕ => {x | g x ≤ -(n : ℝ)}) := by
      intro m n hmn x hx
      show g x ≤ -(m : ℝ)
      have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      have hx' : g x ≤ -(n : ℝ) := hx
      linarith
    have hinf : (⨅ n : ℕ, ((L.law Set.univ)⁻¹ • L.law)
        {x | g x ≤ -(n : ℝ)}) = 0 := by
      rw [← hanti_seq.measure_iInter
        (fun n => (measurableSet_le hg
          measurable_const).nullMeasurableSet)
        ⟨0, prob_ne_top' L _⟩, hinter]
      simp
    have h := tendsto_atTop_ciInf
      (f := fun n : ℕ => ((L.law Set.univ)⁻¹ • L.law)
        {x | g x ≤ -(n : ℝ)})
      (fun m n hmn => hmono (by
        have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith))
      ⟨0, by rintro _ ⟨n, rfl⟩; exact bot_le⟩
    rwa [hinf] at h
  have hfloor : Filter.Tendsto (fun t : ℝ => ⌊t⌋₊)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.2 fun n =>
      (Filter.eventually_ge_atTop (n : ℝ)).mono
        fun t ht => Nat.le_floor ht
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun t : ℝ => ((L.law Set.univ)⁻¹ • L.law)
        {x | g x ≤ (⌊t⌋₊ : ℝ)})
      (h := fun _ : ℝ => (1 : ENNReal))
    · exact hseq_top.comp hfloor
    · exact tendsto_const_nhds
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)]
        with t ht
      exact hmono (Nat.floor_le ht)
    · exact Filter.Eventually.of_forall fun t => prob_le_one' L _
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℝ => (0 : ENNReal))
      (h := fun t : ℝ => ((L.law Set.univ)⁻¹ • L.law)
        {x | g x ≤ -(⌊-t⌋₊ : ℝ)})
    · exact tendsto_const_nhds
    · exact hseq_bot.comp
        (hfloor.comp Filter.tendsto_neg_atBot_atTop)
    · exact Filter.Eventually.of_forall fun t => bot_le
    · filter_upwards [Filter.eventually_le_atBot (0 : ℝ)]
        with t ht
      apply hmono
      have h1 : (⌊-t⌋₊ : ℝ) ≤ -t := Nat.floor_le (by linarith)
      linarith

private theorem d_cdf_quantile [Nontrivial R] (L : Label R α)
    {g : α → ℝ} (hg : Measurable g) {q : ENNReal} (hq : q < 1) :
    (∃ t, q ≤ ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t}) ∧
      (∀ {a b : ℝ}, a ≤ b →
        q ≤ ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ a} →
        q ≤ ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ b}) ∧
      (0 < q → ∃ t,
        ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t} < q) := by
  have htend := d_cdf_tendsto L hg
  refine ⟨?_, ?_, ?_⟩
  · have hev : ∀ᶠ t : ℝ in Filter.atTop,
        q < ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t} :=
      htend.1.eventually (Ioi_mem_nhds hq)
    obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp hev
    exact ⟨t, (ht t le_rfl).le⟩
  · intro a b hab hqa
    exact le_trans hqa (MeasureTheory.measure_mono
      fun x hx => le_trans hx hab)
  · intro hq0
    have hev : ∀ᶠ t : ℝ in Filter.atBot,
        ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t} < q :=
      htend.2.eventually (Iio_mem_nhds hq0)
    obtain ⟨t, ht⟩ := Filter.eventually_atBot.mp hev
    exact ⟨t, ht t le_rfl⟩

private theorem d_cdf_indicator [Nontrivial R] (L : Label R α)
    {s : Set α} (hs : MeasurableSet s) (t : ℝ) :
    (t < 0 → ((L.law Set.univ)⁻¹ • L.law)
        {x | Set.indicator s (fun _ => (1 : ℝ)) x ≤ t} = 0) ∧
      (0 ≤ t → t < 1 →
        ((L.law Set.univ)⁻¹ • L.law)
            {x | Set.indicator s (fun _ => (1 : ℝ)) x ≤ t} =
          ((L.law Set.univ)⁻¹ • L.law) sᶜ) ∧
      (1 ≤ t →
        ((L.law Set.univ)⁻¹ • L.law)
            {x | Set.indicator s (fun _ => (1 : ℝ)) x ≤ t} = 1) := by
  refine ⟨fun ht => ?_, ?_, ?_⟩
  · have hset0 : {x | Set.indicator s (fun _ => (1 : ℝ)) x ≤ t} =
      ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false,
        iff_false]
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        linarith
      · rw [Set.indicator_of_notMem hx]
        linarith
    rw [hset0]; simp
  · intro ht0 ht1
    have hset : {x | Set.indicator s (fun _ => (1 : ℝ)) x ≤ t} =
        sᶜ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        constructor
        · intro h; linarith
        · intro h; exact absurd hx h
      · rw [Set.indicator_of_notMem hx]
        exact ⟨fun _ => hx, fun _ => ht0⟩
    rw [hset]
  · intro ht1
    have hset : {x | Set.indicator s (fun _ => (1 : ℝ)) x ≤ t} =
        Set.univ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        exact ht1
      · rw [Set.indicator_of_notMem hx]
        linarith
    rw [hset, prob_univ' L]

private theorem d_cdf_max_min (L : Label R α) (g h : α → ℝ)
    (t : ℝ) :
    ((L.law Set.univ)⁻¹ • L.law) {x | max (g x) (h x) ≤ t} =
        ((L.law Set.univ)⁻¹ • L.law)
          ({x | g x ≤ t} ∩ {x | h x ≤ t}) ∧
      ((L.law Set.univ)⁻¹ • L.law) {x | min (g x) (h x) ≤ t} =
        ((L.law Set.univ)⁻¹ • L.law)
          ({x | g x ≤ t} ∪ {x | h x ≤ t}) ∧
      ((L.law Set.univ)⁻¹ • L.law) {x | max (g x) (h x) ≤ t} ≤
        ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t} ∧
      ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t} ≤
        ((L.law Set.univ)⁻¹ • L.law) {x | min (g x) (h x) ≤ t} := by
  have hmax : {x | max (g x) (h x) ≤ t} =
      {x | g x ≤ t} ∩ {x | h x ≤ t} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, max_le_iff]
  have hmin : {x | min (g x) (h x) ≤ t} =
      {x | g x ≤ t} ∪ {x | h x ≤ t} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union, min_le_iff]
  refine ⟨by rw [hmax], by rw [hmin], ?_, ?_⟩
  · rw [hmax]
    exact MeasureTheory.measure_mono Set.inter_subset_left
  · rw [hmin]
    exact MeasureTheory.measure_mono Set.subset_union_left

private theorem d_cdf_ae (L : Label R α) {g h : α → ℝ}
    (hae : ∀ᵐ x ∂((L.law Set.univ)⁻¹ • L.law), g x = h x)
    (t : ℝ) :
    ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t} =
        ((L.law Set.univ)⁻¹ • L.law) {x | h x ≤ t} ∧
      ∀ {t : ℝ}, (∀ x, g x ≤ h x) →
        ((L.law Set.univ)⁻¹ • L.law) {x | h x ≤ t} ≤
          ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t} := by
  constructor
  · apply MeasureTheory.measure_congr
    filter_upwards [hae] with x hx
    simp only [Set.mem_setOf_eq, hx]
  · intro t hle
    exact MeasureTheory.measure_mono fun x hx =>
      le_trans (hle x) hx

private theorem d_cdf_law (L : Label R α) {g : α → ℝ}
    (hg : Measurable g) (t : ℝ) :
    L.law {x | g x ≤ t} =
        L.law Set.univ *
          ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t} ∧
      ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t} =
        L.law {x | g x ≤ t} / L.law Set.univ ∧
      Filter.Tendsto
        (fun n : ℕ => ((L.law Set.univ)⁻¹ • L.law)
          {x | g x ≤ t + 1 / (n + 1 : ℝ)})
        Filter.atTop
        (nhds (((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t})) := by
  refine ⟨?_, prob_apply' L _, ?_⟩
  · rw [prob_apply']
    by_cases hu : L.law Set.univ = 0
    · have h0 : L.law {x | g x ≤ t} = 0 :=
        law_null_of_subset' L (Set.subset_univ _) hu
      rw [h0, hu]
      simp
    · rw [ENNReal.mul_div_cancel hu (law_ne_top' L _)]
  · have hanti : Antitone
        (fun n : ℕ => {x | g x ≤ t + 1 / (n + 1 : ℝ)}) := by
      intro m n hmn x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      apply le_trans hx
      have h1 : (0 : ℝ) < m + 1 := by positivity
      have h2 : (m : ℝ) + 1 ≤ n + 1 := by
        have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith
      have h3 : 1 / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) :=
        one_div_le_one_div_of_le h1 h2
      linarith
    have hinter : (⋂ n : ℕ, {x | g x ≤ t + 1 / (n + 1 : ℝ)}) =
        {x | g x ≤ t} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_setOf_eq]
      constructor
      · intro h
        apply le_of_forall_pos_le_add
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
        have hle := h n
        have hn1 : (0 : ℝ) < n + 1 := by positivity
        have hfrac : 1 / (n + 1 : ℝ) < ε := by
          rw [div_lt_iff₀ hn1]
          have h2 : 1 / ε < (n : ℝ) + 1 := by
            apply lt_trans hn
            have h01 : (0 : ℝ) ≤ 1 := zero_le_one
            linarith
          rw [div_lt_iff₀ hε] at h2
          linarith [h2]
        linarith [hle, hfrac]
      · intro h n
        have : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
        linarith
    have hinf : (⨅ n : ℕ, ((L.law Set.univ)⁻¹ • L.law)
        {x | g x ≤ t + 1 / (n + 1 : ℝ)}) =
        ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t} := by
      rw [← hanti.measure_iInter
        (fun n => (measurableSet_le hg
          measurable_const).nullMeasurableSet)
        ⟨0, prob_ne_top' L _⟩, hinter]
    have h := tendsto_atTop_ciInf
      (f := fun n : ℕ => ((L.law Set.univ)⁻¹ • L.law)
        {x | g x ≤ t + 1 / (n + 1 : ℝ)})
      (fun m n hmn => MeasureTheory.measure_mono
        (hanti hmn))
      ⟨0, by rintro _ ⟨n, rfl⟩; exact bot_le⟩
    rwa [hinf] at h


end E24AuxD

theorem Conjectures.Bsd.ClosureLabelCdfQuantileApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [MeasurableSpace α] [MeasurableSpace β], (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {g : α → ℝ}, Measurable g → ∀ {a b : ℝ}, a ≤ b → ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ a} ≤ ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ b} ∧ ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ b} ≤ 1 ∧ (((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ b}).toReal ≤ 1 ∧ ((L.law Set.univ)⁻¹ • L.law) {x | b < g x} = 1 - ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ b}) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (c t : ℝ), ((L.law Set.univ)⁻¹ • L.law) {x | (fun _ => c) x ≤ t} = (if c ≤ t then 1 else 0) ∧ L.law {x | (fun _ => c) x ≤ t} = (if c ≤ t then ENNReal.ofReal (Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R)) else 0)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (g : α → ℝ) (d t : ℝ), ((L.law Set.univ)⁻¹ • L.law) {x | g x + d ≤ t} = ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ (t - d)} ∧ ((L.law Set.univ)⁻¹ • L.law) {x | -g x ≤ t} = ((L.law Set.univ)⁻¹ • L.law) {x | -t ≤ g x} ∧ ∀ {c : ℝ}, 0 < c → ((L.law Set.univ)⁻¹ • L.law) {x | c * g x ≤ t} = ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ (t / c)}) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {φ : α → β} {h : β → ℝ}, Measurable φ → Measurable h → ∀ (t : ℝ), (((L.map φ).law Set.univ)⁻¹ • (L.map φ).law) {y | h y ≤ t} = ((L.law Set.univ)⁻¹ • L.law) {x | h (φ x) ≤ t}) ∧ (∀ (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × β) ) {g : α → ℝ} {h : β → ℝ}, Measurable g → Measurable h → ∀ (t : ℝ), ((J.fst.law Set.univ)⁻¹ • J.fst.law) {y | g y ≤ t} = ((J.law Set.univ)⁻¹ • J.law) {p | g p.1 ≤ t} ∧ ((J.snd.law Set.univ)⁻¹ • J.snd.law) {y | h y ≤ t} = ((J.law Set.univ)⁻¹ • J.law) {p | h p.2 ≤ t}) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {g : α → ℝ}, Measurable g → ∀ {a b : ℝ}, a ≤ b → ((L.law Set.univ)⁻¹ • L.law) {x | a < g x ∧ g x ≤ b} = ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ b} - ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ a} ∧ (((L.law Set.univ)⁻¹ • L.law) {x | a < g x ∧ g x ≤ b}).toReal = (((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ b}).toReal - (((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ a}).toReal ∧ ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ b} = ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ a} + ((L.law Set.univ)⁻¹ • L.law) {x | a < g x ∧ g x ≤ b}) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {g : α → ℝ}, Measurable g → Filter.Tendsto (fun t => ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t}) Filter.atTop (nhds 1) ∧ Filter.Tendsto (fun t => ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t}) Filter.atBot (nhds 0)) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {g : α → ℝ}, Measurable g → ∀ {q : ENNReal}, q < 1 → (∃ t, q ≤ ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t}) ∧ (∀ {a b : ℝ}, a ≤ b → q ≤ ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ a} → q ≤ ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ b}) ∧ (0 < q → ∃ t, ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t} < q)) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → ∀ (t : ℝ), (t < 0 → ((L.law Set.univ)⁻¹ • L.law) {x | Set.indicator s (fun _ => (1 : ℝ)) x ≤ t} = 0) ∧ (0 ≤ t → t < 1 → ((L.law Set.univ)⁻¹ • L.law) {x | Set.indicator s (fun _ => (1 : ℝ)) x ≤ t} = ((L.law Set.univ)⁻¹ • L.law) sᶜ) ∧ (1 ≤ t → ((L.law Set.univ)⁻¹ • L.law) {x | Set.indicator s (fun _ => (1 : ℝ)) x ≤ t} = 1)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (g h : α → ℝ) (t : ℝ), ((L.law Set.univ)⁻¹ • L.law) {x | max (g x) (h x) ≤ t} = ((L.law Set.univ)⁻¹ • L.law) ({x | g x ≤ t} ∩ {x | h x ≤ t}) ∧ ((L.law Set.univ)⁻¹ • L.law) {x | min (g x) (h x) ≤ t} = ((L.law Set.univ)⁻¹ • L.law) ({x | g x ≤ t} ∪ {x | h x ≤ t}) ∧ ((L.law Set.univ)⁻¹ • L.law) {x | max (g x) (h x) ≤ t} ≤ ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t} ∧ ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t} ≤ ((L.law Set.univ)⁻¹ • L.law) {x | min (g x) (h x) ≤ t}) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {g h : α → ℝ}, (∀ᵐ x ∂((L.law Set.univ)⁻¹ • L.law), g x = h x) → ∀ (t : ℝ), ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t} = ((L.law Set.univ)⁻¹ • L.law) {x | h x ≤ t} ∧ ∀ {t : ℝ}, (∀ x, g x ≤ h x) → ((L.law Set.univ)⁻¹ • L.law) {x | h x ≤ t} ≤ ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t}) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {g : α → ℝ}, Measurable g → ∀ (t : ℝ), L.law {x | g x ≤ t} = L.law Set.univ * ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t} ∧ ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t} = L.law {x | g x ≤ t} / L.law Set.univ ∧ Filter.Tendsto (fun n : ℕ => ((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t + 1 / (n + 1 : ℝ)}) Filter.atTop (nhds (((L.law Set.univ)⁻¹ • L.law) {x | g x ≤ t}))))) := by
  intro R _ _ α β _ _
  refine ⟨(by intro _ L g hg a b hab; exact E24AuxD.d_cdf_mono L hg hab),
    (by intro _ L c t; exact E24AuxD.d_cdf_const L c t),
    (by intro L g d t; exact E24AuxD.d_cdf_shift L g d t),
    (by intro L φ h hφ hh t; exact E24AuxD.d_cdf_map L hφ hh t),
    (by intro J g h hg hh t; exact E24AuxD.d_cdf_marginal J hg hh t),
    (by intro _ L g hg a b hab; exact E24AuxD.d_cdf_interval L hg hab),
    (by intro _ L g hg; exact E24AuxD.d_cdf_tendsto L hg),
    (by intro _ L g hg q hq; exact E24AuxD.d_cdf_quantile L hg hq),
    (by intro _ L s hs t; exact E24AuxD.d_cdf_indicator L hs t),
    (by intro L g h t; exact E24AuxD.d_cdf_max_min L g h t),
    (by intro L g h hae t; exact E24AuxD.d_cdf_ae L hae t),
    (by intro L g hg t; exact E24AuxD.d_cdf_law L hg t)⟩
