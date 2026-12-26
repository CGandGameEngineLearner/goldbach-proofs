import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open scoped Classical

namespace E22AuxB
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


private theorem b_mem (s : ℕ → Set α) (x : α) :
    (x ∈ ⋂ n, ⋃ i, s (n + i) ↔ ∀ n, ∃ i, x ∈ s (n + i)) := by
  simp only [Set.mem_iInter, Set.mem_iUnion]

private theorem b_bound (L : Label R α) (s : ℕ → Set α) (n : ℕ) :
    (⋂ n, ⋃ i, s (n + i)) ⊆ (⋃ i, s (n + i)) ∧
      L.law (⋂ n, ⋃ i, s (n + i)) ≤ ∑' i, L.law (s (n + i)) ∧
      ((L.law Set.univ)⁻¹ • L.law) (⋂ n, ⋃ i, s (n + i)) ≤
        ∑' i, ((L.law Set.univ)⁻¹ • L.law) (s (n + i)) := by
  have hsub : (⋂ m, ⋃ i, s (m + i)) ⊆ (⋃ i, s (n + i)) :=
    Set.iInter_subset _ n
  exact ⟨hsub,
    le_trans (MeasureTheory.measure_mono hsub)
      (MeasureTheory.measure_iUnion_le _),
    le_trans (MeasureTheory.measure_mono hsub)
      (MeasureTheory.measure_iUnion_le _)⟩

private theorem b_bc (L : Label R α) (s : ℕ → Set α)
    (hm : ∀ i, MeasurableSet (s i))
    (hsum : (∑' i, L.law (s i)) ≠ ⊤) :
    L.law (⋂ n, ⋃ i, s (n + i)) = 0 := by
  have htail : Filter.Tendsto
      (fun n => ∑' i, L.law (s (i + n))) Filter.atTop
      (nhds 0) :=
    ENNReal.tendsto_sum_nat_add (fun i => L.law (s i)) hsum
  have hle : ∀ n, L.law (⋂ m, ⋃ i, s (m + i)) ≤
      ∑' i, L.law (s (i + n)) := by
    intro n
    have h := (b_bound L s n).2.1
    have heq : (∑' i, L.law (s (n + i))) =
        ∑' i, L.law (s (i + n)) := by
      congr 1
      funext i
      rw [add_comm]
    rw [heq] at h
    exact h
  by_contra hne
  have hpos : 0 < L.law (⋂ m, ⋃ i, s (m + i)) :=
    lt_of_le_of_ne zero_le (Ne.symm hne)
  have hev := htail.eventually
    (gt_mem_nhds hpos)
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp hev
  exact not_lt_of_ge (hle n) (hn n le_rfl)

private theorem b_bc_prob (L : Label R α) (s : ℕ → Set α)
    (hm : ∀ i, MeasurableSet (s i))
    (hsum : (∑' i, ((L.law Set.univ)⁻¹ • L.law) (s i)) ≠ ⊤) :
    ((L.law Set.univ)⁻¹ • L.law) (⋂ n, ⋃ i, s (n + i)) = 0 ∧
      Filter.Eventually (fun x => ∃ N, ∀ i, N ≤ i → x ∉ s i)
        (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law)) := by
  have hprob0 : ((L.law Set.univ)⁻¹ • L.law)
      (⋂ n, ⋃ i, s (n + i)) = 0 := by
    have htail : Filter.Tendsto
        (fun n => ∑' i, ((L.law Set.univ)⁻¹ • L.law)
          (s (i + n))) Filter.atTop (nhds 0) :=
      ENNReal.tendsto_sum_nat_add (fun i => ((L.law Set.univ)⁻¹ • L.law) (s i)) hsum
    have hle : ∀ n, ((L.law Set.univ)⁻¹ • L.law)
        (⋂ m, ⋃ i, s (m + i)) ≤
        ∑' i, ((L.law Set.univ)⁻¹ • L.law) (s (i + n)) := by
      intro n
      have h := (b_bound L s n).2.2
      have heq : (∑' i, ((L.law Set.univ)⁻¹ • L.law)
            (s (n + i))) =
          ∑' i, ((L.law Set.univ)⁻¹ • L.law) (s (i + n)) := by
        congr 1
        funext i
        rw [add_comm]
      rw [heq] at h
      exact h
    by_contra hne
    have hpos : 0 < ((L.law Set.univ)⁻¹ • L.law)
        (⋂ m, ⋃ i, s (m + i)) :=
      lt_of_le_of_ne zero_le (Ne.symm hne)
    have hev := htail.eventually (gt_mem_nhds hpos)
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp hev
    exact not_lt_of_ge (hle n) (hn n le_rfl)
  refine ⟨hprob0, ?_⟩
  refine MeasureTheory.mem_ae_iff.mpr ?_
  have hset : {x | ∃ N, ∀ i, N ≤ i → x ∉ s i}ᶜ =
      ⋂ n, ⋃ i, s (n + i) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
    rw [b_mem s x]
    constructor
    · intro h n
      by_contra hcon
      push_neg at hcon
      exact h ⟨n, fun i hi => by
        obtain ⟨j, hj⟩ : ∃ j, i = n + j :=
          ⟨i - n, by omega⟩
        rw [hj]
        exact hcon j⟩
    · intro h ⟨N, hN⟩
      obtain ⟨i, hi⟩ := h N
      exact hN (N + i) (by omega) hi
  rw [hset]
  exact hprob0

private theorem b_monotone (s : ℕ → Set α) (hm : Monotone s) :
    (⋂ n, ⋃ i, s (n + i)) = ⋃ i, s i := by
  ext x
  rw [b_mem s x]
  simp only [Set.mem_iUnion]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h 0
    exact ⟨i, by simpa using hi⟩
  · rintro ⟨i, hi⟩ n
    exact ⟨i, hm (by omega : i ≤ n + i) hi⟩

private theorem b_antitone (s : ℕ → Set α) (hm : Antitone s) :
    (⋂ n, ⋃ i, s (n + i)) = ⋂ i, s i := by
  ext x
  rw [b_mem s x]
  simp only [Set.mem_iInter]
  constructor
  · intro h i
    obtain ⟨j, hj⟩ := h i
    exact hm (by omega : i ≤ i + j) hj
  · intro h n
    exact ⟨0, by simpa using h n⟩

private theorem b_const (t : Set α) :
    (⋂ n, ⋃ i, (fun _ : ℕ => t) (n + i)) = t ∧
      (⋂ n, ⋃ i, (fun _ : ℕ => (∅ : Set α)) (n + i)) = ∅ ∧
      (⋂ n, ⋃ i, (fun _ : ℕ => (Set.univ : Set α)) (n + i)) =
        Set.univ := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rw [b_mem (fun _ : ℕ => t) x]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := h 0
      exact hi
    · intro hx n
      exact ⟨0, hx⟩
  · ext x
    rw [b_mem (fun _ : ℕ => (∅ : Set α)) x]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := h 0
      exact hi
    · intro hx
      exact absurd hx (Set.notMem_empty x)
  · ext x
    rw [b_mem (fun _ : ℕ => (Set.univ : Set α)) x]
    constructor
    · intro _
      exact Set.mem_univ x
    · intro _ n
      exact ⟨0, Set.mem_univ x⟩

private theorem b_eventually (s : ℕ → Set α)
    (h : ∃ N, ∀ i, N ≤ i → s i = ∅) :
    (⋂ n, ⋃ i, s (n + i)) = ∅ ∧
      ∀ t : Set α, (∃ N, ∀ i, N ≤ i → s i = t) →
        (⋂ n, ⋃ i, s (n + i)) = t := by
  obtain ⟨N, hN⟩ := h
  constructor
  · ext x
    rw [b_mem s x]
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨i, hi⟩ := hx N
    rw [hN (N + i) (by omega)] at hi
    exact hi
  · intro t ⟨M, hM⟩
    ext x
    rw [b_mem s x]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hx M
      rw [hM (M + i) (by omega)] at hi
      exact hi
    · intro hx n
      exact ⟨M, by rw [hM (n + M) (by omega)]; exact hx⟩

private theorem b_mono_union (s t : ℕ → Set α)
    (hsub : ∀ i, s i ⊆ t i) :
    (⋂ n, ⋃ i, s (n + i)) ⊆ (⋂ n, ⋃ i, t (n + i)) ∧
      (⋂ n, ⋃ i, (fun i => s i ∪ t i) (n + i)) =
        (⋂ n, ⋃ i, s (n + i)) ∪ (⋂ n, ⋃ i, t (n + i)) ∧
      (⋂ n, ⋃ i, (fun i => s i ∩ t i) (n + i)) ⊆
        (⋂ n, ⋃ i, s (n + i)) ∩ (⋂ n, ⋃ i, t (n + i)) := by
  refine ⟨fun x hx => by
    rw [b_mem s x] at hx
    rw [b_mem t x]
    intro n
    obtain ⟨i, hi⟩ := hx n
    exact ⟨i, hsub (n + i) hi⟩, ?_, ?_⟩
  · ext x
    rw [b_mem (fun i => s i ∪ t i) x]
    simp only [Set.mem_union]
    rw [b_mem s x, b_mem t x]
    constructor
    · intro h
      by_contra hcon
      push_neg at hcon
      obtain ⟨N₁, hN₁⟩ := hcon.1
      obtain ⟨N₂, hN₂⟩ := hcon.2
      obtain ⟨i, hi⟩ := h (max N₁ N₂)
      have hi' : x ∈ s (max N₁ N₂ + i) ∨
          x ∈ t (max N₁ N₂ + i) := hi
      rcases hi' with hs | ht
      · have hidx : max N₁ N₂ + i = N₁ + (max N₁ N₂ - N₁ + i) := by
          omega
        rw [hidx] at hs
        exact hN₁ _ hs
      · have hidx : max N₁ N₂ + i = N₂ + (max N₁ N₂ - N₂ + i) := by
          omega
        rw [hidx] at ht
        exact hN₂ _ ht
    · rintro (h | h) n
      · obtain ⟨i, hi⟩ := h n
        exact ⟨i, Or.inl hi⟩
      · obtain ⟨i, hi⟩ := h n
        exact ⟨i, Or.inr hi⟩
  · intro x hx
    rw [b_mem (fun i => s i ∩ t i) x] at hx
    constructor
    · rw [b_mem s x]
      intro n
      obtain ⟨i, hi⟩ := hx n
      exact ⟨i, hi.1⟩
    · rw [b_mem t x]
      intro n
      obtain ⟨i, hi⟩ := hx n
      exact ⟨i, hi.2⟩

private theorem b_preimage {β' : Type*} [MeasurableSpace β']
    (L : Label R α) {φ : α → β'} (t : ℕ → Set β')
    (hφ : Measurable φ) (hm : ∀ i, MeasurableSet (t i)) :
    φ ⁻¹' (⋂ n, ⋃ i, t (n + i)) =
        ⋂ n, ⋃ i, (fun i => φ ⁻¹' t i) (n + i) ∧
      MeasurableSet (⋂ n, ⋃ i, t (n + i)) ∧
      ((∑' i, (L.map φ).law (t i)) ≠ ⊤ →
        L.law (⋂ n, ⋃ i, (fun i => φ ⁻¹' t i) (n + i)) = 0) := by
  have hpre : φ ⁻¹' (⋂ n, ⋃ i, t (n + i)) =
      ⋂ n, ⋃ i, (fun i => φ ⁻¹' t i) (n + i) := by
    ext x
    simp only [Set.mem_preimage]
    rw [b_mem t (φ x), b_mem (fun i => φ ⁻¹' t i) x]
    constructor <;> intro h n <;>
      obtain ⟨i, hi⟩ := h n <;> exact ⟨i, hi⟩
  refine ⟨hpre, MeasurableSet.iInter fun n =>
    MeasurableSet.iUnion fun i => hm (n + i), fun hsum => ?_⟩
  have hsum' : (∑' i, L.law (φ ⁻¹' t i)) ≠ ⊤ := by
    have heq : (∑' i, L.law (φ ⁻¹' t i)) =
        ∑' i, (L.map φ).law (t i) := by
      congr 1
      funext i
      rw [law_map_apply' L hφ (hm i)]
    rw [heq]
    exact hsum
  exact b_bc L (fun i => φ ⁻¹' t i)
    (fun i => hφ (hm i)) hsum'

private theorem b_cylinder (s : ℕ → Set α) {β' : Type*}
    [MeasurableSpace β'] (t : ℕ → Set β') :
    (Prod.fst : α × β' → α) ⁻¹' (⋂ n, ⋃ i, s (n + i)) =
        ⋂ n, ⋃ i, (fun i => (Prod.fst : α × β' → α) ⁻¹' s i)
          (n + i) ∧
      (Prod.snd : α × β' → β') ⁻¹' (⋂ n, ⋃ i, t (n + i)) =
        ⋂ n, ⋃ i, (fun i => (Prod.snd : α × β' → β') ⁻¹' t i)
          (n + i) := by
  constructor
  · ext x
    simp only [Set.mem_preimage]
    rw [b_mem s x.1, b_mem (fun i =>
      (Prod.fst : α × β' → α) ⁻¹' s i) x]
    constructor <;> intro h n <;>
      obtain ⟨i, hi⟩ := h n <;> exact ⟨i, hi⟩
  · ext x
    simp only [Set.mem_preimage]
    rw [b_mem t x.2, b_mem (fun i =>
      (Prod.snd : α × β' → β') ⁻¹' t i) x]
    constructor <;> intro h n <;>
      obtain ⟨i, hi⟩ := h n <;> exact ⟨i, hi⟩

private theorem b_null_compl (L : Label R α) (s : ℕ → Set α)
    (h0 : ∀ i, L.law (s i) = 0) :
    L.law (⋂ n, ⋃ i, s (n + i)) = 0 ∧
      ((L.law Set.univ)⁻¹ • L.law) (⋂ n, ⋃ i, s (n + i)) = 0 ∧
      (⋂ n, ⋃ i, s (n + i))ᶜ = ⋃ n, ⋂ i, (s (n + i))ᶜ := by
  have hsub : (⋂ n, ⋃ i, s (n + i)) ⊆ ⋃ i, s (0 + i) :=
    Set.iInter_subset _ 0
  have hunion : L.law (⋃ i, s (0 + i)) = 0 :=
    MeasureTheory.measure_iUnion_null fun i => by
      simpa using h0 i
  have hlaw : L.law (⋂ n, ⋃ i, s (n + i)) = 0 :=
    MeasureTheory.measure_mono_null hsub hunion
  refine ⟨hlaw, (prob_eq_zero_iff_law' L _).mpr hlaw, ?_⟩
  ext x
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_iInter]
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    exact h hcon
  · rintro ⟨n, hn⟩ h
    obtain ⟨i, hi⟩ := h n
    exact hn i hi

end E22AuxB

theorem Conjectures.Bsd.ClosureLabelBorelCantelliApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [MeasurableSpace α] [MeasurableSpace β], (∀ (s : ℕ → Set α) (x : α), (x ∈ (⋂ n, ⋃ i, s (n + i)) ↔ ∀ n, ∃ i, x ∈ s (n + i))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : ℕ → Set α) (n : ℕ), (⋂ n, ⋃ i, s (n + i)) ⊆ (⋃ i, s (n + i)) ∧ L.law (⋂ n, ⋃ i, s (n + i)) ≤ ∑' i, L.law (s (n + i)) ∧ ((L.law Set.univ)⁻¹ • L.law) (⋂ n, ⋃ i, s (n + i)) ≤ ∑' i, ((L.law Set.univ)⁻¹ • L.law) (s (n + i))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : ℕ → Set α), (∀ i, MeasurableSet (s i)) → (∑' i, L.law (s i)) ≠ ⊤ → L.law (⋂ n, ⋃ i, s (n + i)) = 0) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : ℕ → Set α), (∀ i, MeasurableSet (s i)) → (∑' i, ((L.law Set.univ)⁻¹ • L.law) (s i)) ≠ ⊤ → ((L.law Set.univ)⁻¹ • L.law) (⋂ n, ⋃ i, s (n + i)) = 0 ∧ Filter.Eventually (fun x => ∃ N, ∀ i, N ≤ i → x ∉ s i) (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law))) ∧ (∀ (s : ℕ → Set α), Monotone s → (⋂ n, ⋃ i, s (n + i)) = ⋃ i, s i) ∧ (∀ (s : ℕ → Set α), Antitone s → (⋂ n, ⋃ i, s (n + i)) = ⋂ i, s i) ∧ (∀ (t : Set α), (⋂ n, ⋃ i, (fun _ : ℕ => t) (n + i)) = t ∧ (⋂ n, ⋃ i, (fun _ : ℕ => (∅ : Set α)) (n + i)) = ∅ ∧ (⋂ n, ⋃ i, (fun _ : ℕ => (Set.univ : Set α)) (n + i)) = Set.univ) ∧ (∀ (s : ℕ → Set α), (∃ N, ∀ i, N ≤ i → s i = ∅) → (⋂ n, ⋃ i, s (n + i)) = ∅ ∧ ∀ (t : Set α), (∃ N, ∀ i, N ≤ i → s i = t) → (⋂ n, ⋃ i, s (n + i)) = t) ∧ (∀ (s t : ℕ → Set α), (∀ i, s i ⊆ t i) → (⋂ n, ⋃ i, s (n + i)) ⊆ (⋂ n, ⋃ i, t (n + i)) ∧ (⋂ n, ⋃ i, (fun i => s i ∪ t i) (n + i)) = (⋂ n, ⋃ i, s (n + i)) ∪ (⋂ n, ⋃ i, t (n + i)) ∧ (⋂ n, ⋃ i, (fun i => s i ∩ t i) (n + i)) ⊆ (⋂ n, ⋃ i, s (n + i)) ∩ (⋂ n, ⋃ i, t (n + i))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {φ : α → β} (t : ℕ → Set β), Measurable φ → (∀ i, MeasurableSet (t i)) → φ ⁻¹' (⋂ n, ⋃ i, t (n + i)) = (⋂ n, ⋃ i, (fun i => φ ⁻¹' t i) (n + i)) ∧ MeasurableSet (⋂ n, ⋃ i, t (n + i)) ∧ ((∑' i, (L.map φ).law (t i)) ≠ ⊤ → L.law (⋂ n, ⋃ i, (fun i => φ ⁻¹' t i) (n + i)) = 0)) ∧ (∀ (s : ℕ → Set α) (t : ℕ → Set β), (Prod.fst : α × β → α) ⁻¹' (⋂ n, ⋃ i, s (n + i)) = (⋂ n, ⋃ i, (fun i => (Prod.fst : α × β → α) ⁻¹' s i) (n + i)) ∧ (Prod.snd : α × β → β) ⁻¹' (⋂ n, ⋃ i, t (n + i)) = (⋂ n, ⋃ i, (fun i => (Prod.snd : α × β → β) ⁻¹' t i) (n + i))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : ℕ → Set α), (∀ i, L.law (s i) = 0) → L.law (⋂ n, ⋃ i, s (n + i)) = 0 ∧ ((L.law Set.univ)⁻¹ • L.law) (⋂ n, ⋃ i, s (n + i)) = 0 ∧ ((⋂ n, ⋃ i, s (n + i)))ᶜ = ⋃ n, ⋂ i, (s (n + i))ᶜ))) := by
  intro R _ _ α β _ _
  refine ⟨(by intro s x; exact E22AuxB.b_mem s x),
    (by intro L s n; exact E22AuxB.b_bound L s n),
    (by intro L s hm hsum; exact E22AuxB.b_bc L s hm hsum),
    (by intro L s hm hsum; exact E22AuxB.b_bc_prob L s hm hsum),
    (by intro s hm; exact E22AuxB.b_monotone s hm),
    (by intro s hm; exact E22AuxB.b_antitone s hm),
    (by intro t; exact E22AuxB.b_const t),
    (by intro s h; exact E22AuxB.b_eventually s h),
    (by intro s t hsub; exact E22AuxB.b_mono_union s t hsub),
    (by intro L φ t hφ hm; exact E22AuxB.b_preimage L t hφ hm),
    (by intro s t; exact E22AuxB.b_cylinder s t),
    (by intro L s h0; exact E22AuxB.b_null_compl L s h0)⟩
