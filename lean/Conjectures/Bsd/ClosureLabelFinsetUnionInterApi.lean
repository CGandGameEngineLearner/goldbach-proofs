import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open scoped Classical

namespace E20AuxA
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



private theorem meas_biUnion_finset {ι : Type*} [DecidableEq ι] (s : ι → Set α)
    (F : Finset ι) (hm : ∀ i ∈ F, MeasurableSet (s i)) :
    MeasurableSet (⋃ i ∈ F, s i) :=
  MeasurableSet.biUnion F.countable_toSet hm

private theorem meas_biInter_finset {ι : Type*} [DecidableEq ι] (s : ι → Set α)
    (F : Finset ι) (hm : ∀ i ∈ F, MeasurableSet (s i)) :
    MeasurableSet (⋂ i ∈ F, s i) :=
  MeasurableSet.biInter F.countable_toSet hm

private theorem biUnion_insert' {ι α' : Type*} [DecidableEq ι]
    (s : ι → Set α') (a : ι) (F : Finset ι) :
    (⋃ i ∈ insert a F, s i) = s a ∪ ⋃ i ∈ F, s i := by
  ext x
  simp only [Set.mem_iUnion, exists_prop, Finset.mem_insert,
    Set.mem_union]
  constructor
  · rintro ⟨i, rfl | hi, hx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨i, hi, hx⟩
  · rintro (hx | ⟨i, hi, hx⟩)
    · exact ⟨a, Or.inl rfl, hx⟩
    · exact ⟨i, Or.inr hi, hx⟩

private theorem biInter_insert' {ι α' : Type*} [DecidableEq ι]
    (s : ι → Set α') (a : ι) (F : Finset ι) :
    (⋂ i ∈ insert a F, s i) = s a ∩ ⋂ i ∈ F, s i := by
  ext x
  simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨h a (Or.inl rfl), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨ha, hF⟩ i (rfl | hi)
    · exact ha
    · exact hF i hi

private theorem biUnion_empty' {ι α' : Type*} (s : ι → Set α') :
    (⋃ i ∈ (∅ : Finset ι), s i) = ∅ := by
  ext x
  simp

private theorem biInter_empty' {ι α' : Type*} (s : ι → Set α') :
    (⋂ i ∈ (∅ : Finset ι), s i) = Set.univ := by
  ext x
  simp

private theorem biUnion_singleton' {ι α' : Type*} (s : ι → Set α')
    (i : ι) : (⋃ j ∈ ({i} : Finset ι), s j) = s i := by
  ext x
  simp only [Set.mem_iUnion, exists_prop, Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl, hx⟩
    exact hx
  · intro hx
    exact ⟨i, rfl, hx⟩

private theorem biInter_singleton' {ι α' : Type*} (s : ι → Set α')
    (i : ι) : (⋂ j ∈ ({i} : Finset ι), s j) = s i := by
  ext x
  simp only [Set.mem_iInter, Finset.mem_singleton]
  constructor
  · intro h
    exact h i rfl
  · intro hx j hj
    rw [hj]
    exact hx

private theorem compl_biUnion' {ι α' : Type*} (s : ι → Set α')
    (F : Finset ι) :
    (⋃ i ∈ F, s i)ᶜ = ⋂ i ∈ F, (s i)ᶜ := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop,
    Set.mem_iInter]
  constructor
  · intro h i hi hxi
    exact h ⟨i, hi, hxi⟩
  · intro h ⟨i, hi, hxi⟩
    exact h i hi hxi

private theorem compl_biInter' {ι α' : Type*} (s : ι → Set α')
    (F : Finset ι) :
    (⋂ i ∈ F, s i)ᶜ = ⋃ i ∈ F, (s i)ᶜ := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_iInter, Set.mem_iUnion,
    exists_prop]
  constructor
  · intro h
    by_contra hcon
    apply h
    intro i hi
    by_contra hxi
    exact hcon ⟨i, hi, hxi⟩
  · rintro ⟨i, hi, hxi⟩ h
    exact hxi (h i hi)

private theorem d_disjoint_sum {ι : Type*} [DecidableEq ι] (L : Label R α)
    (s : ι → Set α) (F : Finset ι)
    (hm : ∀ i ∈ F, MeasurableSet (s i))
    (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (s i) (s j)) :
    L.event (⋃ i ∈ F, s i) = ∑ i ∈ F, L.event (s i) ∧
      L.law (⋃ i ∈ F, s i) = ∑ i ∈ F, L.law (s i) ∧
      ((L.law Set.univ)⁻¹ • L.law) (⋃ i ∈ F, s i) =
        ∑ i ∈ F, ((L.law Set.univ)⁻¹ • L.law) (s i) := by
  induction F using Finset.induction with
  | empty =>
    simp [biUnion_empty' s, event_empty'' L, law_empty' L, prob_empty' L]
  | insert a F ha ih =>
    have hmF : ∀ i ∈ F, MeasurableSet (s i) :=
      fun i hi => hm i (Finset.mem_insert_of_mem hi)
    have hdF : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (s i) (s j) :=
      fun i hi j hj hij => hd i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij
    have ih' := ih hmF hdF
    have hma : MeasurableSet (s a) := hm a (Finset.mem_insert_self a F)
    have hdisj : Disjoint (s a) (⋃ i ∈ F, s i) := by
      rw [Set.disjoint_left]
      rintro x hx hx2
      simp only [Set.mem_iUnion, exists_prop] at hx2
      obtain ⟨i, hiF, hxi⟩ := hx2
      have hai : a ≠ i := fun h => ha (h ▸ hiF)
      exact Set.disjoint_left.mp
        (hd a (Finset.mem_insert_self a F) i
          (Finset.mem_insert_of_mem hiF) hai) hx hxi
    rw [biUnion_insert' s a F, Finset.sum_insert ha,
      Finset.sum_insert ha, Finset.sum_insert ha,
      event_union_disjoint'' L hma (meas_biUnion_finset s F hmF) hdisj,
      MeasureTheory.measure_union hdisj (meas_biUnion_finset s F hmF),
      MeasureTheory.measure_union hdisj (meas_biUnion_finset s F hmF),
      ih'.1, ih'.2.1, ih'.2.2]
    exact ⟨rfl, rfl, rfl⟩

private theorem d_union_bound {ι : Type*} [DecidableEq ι] (L : Label R α)
    (s : ι → Set α) (F : Finset ι)
    (hm : ∀ i ∈ F, MeasurableSet (s i)) :
    L.law (⋃ i ∈ F, s i) ≤ ∑ i ∈ F, L.law (s i) ∧
      ((L.law Set.univ)⁻¹ • L.law) (⋃ i ∈ F, s i) ≤
        ∑ i ∈ F, ((L.law Set.univ)⁻¹ • L.law) (s i) ∧
      rr (L.event (⋃ i ∈ F, s i)) ≤ ∑ i ∈ F, rr (L.event (s i)) := by
  induction F using Finset.induction with
  | empty =>
    simp [biUnion_empty' s, event_empty'' L, show rr (0 : R) = 0 from dist_eq_zero.mpr rfl]
  | insert a F ha ih =>
    have hmF : ∀ i ∈ F, MeasurableSet (s i) :=
      fun i hi => hm i (Finset.mem_insert_of_mem hi)
    have ih' := ih hmF
    have hma : MeasurableSet (s a) := hm a (Finset.mem_insert_self a F)
    rw [biUnion_insert' s a F, Finset.sum_insert ha,
      Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨le_trans (MeasureTheory.measure_union_le _ _)
        (add_le_add le_rfl ih'.1),
      le_trans (MeasureTheory.measure_union_le _ _)
        (add_le_add le_rfl ih'.2.1), ?_⟩
    have hrr : rr (L.event (s a ∪ ⋃ i ∈ F, s i)) ≤
        rr (L.event (s a)) + rr (L.event (⋃ i ∈ F, s i)) := by
      have hle : L.law (s a ∪ ⋃ i ∈ F, s i) ≤
          L.law (s a) + L.law (⋃ i ∈ F, s i) :=
        MeasureTheory.measure_union_le _ _
      have h := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨law_ne_top' L _, law_ne_top' L _⟩) hle
      rw [ENNReal.toReal_add (law_ne_top' L _) (law_ne_top' L _),
        law_real' L (hma.union (meas_biUnion_finset s F hmF)),
        law_real' L hma,
        law_real' L (meas_biUnion_finset s F hmF)] at h
      exact h
    exact le_trans hrr (add_le_add le_rfl ih'.2.2)

private theorem d_biInter_bounds {ι : Type*} [DecidableEq ι] (L : Label R α)
    (s : ι → Set α) (F : Finset ι)
    (hm : ∀ i ∈ F, MeasurableSet (s i)) (i : ι) (hi : i ∈ F) :
    L.law (⋂ j ∈ F, s j) ≤ L.law (s i) ∧
      ((L.law Set.univ)⁻¹ • L.law) (⋂ j ∈ F, s j) ≤
        ((L.law Set.univ)⁻¹ • L.law) (s i) ∧
      L.event (⋂ j ∈ F, s j) * L.event (s i) =
        L.event (⋂ j ∈ F, s j) := by
  have hsub : (⋂ j ∈ F, s j) ⊆ s i := Set.biInter_subset_of_mem hi
  exact ⟨MeasureTheory.measure_mono hsub,
    MeasureTheory.measure_mono hsub,
    subset_mul'' L hsub (meas_biInter_finset s F hm) (hm i hi)⟩

private theorem d_biUnion_bounds {ι : Type*} [DecidableEq ι] (L : Label R α)
    (s : ι → Set α) (F : Finset ι)
    (hm : ∀ i ∈ F, MeasurableSet (s i)) (i : ι) (hi : i ∈ F) :
    L.law (s i) ≤ L.law (⋃ j ∈ F, s j) ∧
      ((L.law Set.univ)⁻¹ • L.law) (s i) ≤
        ((L.law Set.univ)⁻¹ • L.law) (⋃ j ∈ F, s j) ∧
      rr (L.event (s i)) ≤ rr (L.event (⋃ j ∈ F, s j)) := by
  have hsub : s i ⊆ ⋃ j ∈ F, s j := Set.subset_biUnion_of_mem hi
  refine ⟨MeasureTheory.measure_mono hsub,
    MeasureTheory.measure_mono hsub, ?_⟩
  have h := law_toReal_mono' L hsub
  rwa [law_real' L (hm i hi),
    law_real' L (meas_biUnion_finset s F hm)] at h

private theorem d_empty_singleton {ι : Type*} [DecidableEq ι] (L : Label R α)
    (s : ι → Set α) (i : ι) :
    L.event (⋃ j ∈ (∅ : Finset ι), s j) = 0 ∧
      L.law (⋃ j ∈ (∅ : Finset ι), s j) = 0 ∧
      L.event (⋃ j ∈ ({i} : Finset ι), s j) = L.event (s i) ∧
      L.law (⋂ j ∈ ({i} : Finset ι), s j) = L.law (s i) := by
  simp [biUnion_empty' s, biUnion_singleton' s i, biInter_singleton' s i, event_empty'' L, law_empty' L]

private theorem d_insert_add {ι : Type*} [DecidableEq ι] (L : Label R α)
    (s : ι → Set α) (F : Finset ι) (a : ι) (_ha : a ∉ F)
    (hma : MeasurableSet (s a))
    (hm : ∀ i ∈ F, MeasurableSet (s i))
    (hdisj : Disjoint (s a) (⋃ i ∈ F, s i)) :
    L.event (⋃ i ∈ insert a F, s i) =
        L.event (s a) + L.event (⋃ i ∈ F, s i) ∧
      L.law (⋃ i ∈ insert a F, s i) =
        L.law (s a) + L.law (⋃ i ∈ F, s i) := by
  rw [biUnion_insert' s a F,
    event_union_disjoint'' L hma (meas_biUnion_finset s F hm) hdisj,
    MeasureTheory.measure_union hdisj (meas_biUnion_finset s F hm)]
  exact ⟨rfl, rfl⟩

private theorem d_compl {ι : Type*} [DecidableEq ι] (L : Label R α)
    (s : ι → Set α) (F : Finset ι)
    (hm : ∀ i ∈ F, MeasurableSet (s i)) :
    L.event (⋃ i ∈ F, s i)ᶜ = L.event (⋂ i ∈ F, (s i)ᶜ) ∧
      L.law (⋃ i ∈ F, s i) + L.law (⋃ i ∈ F, s i)ᶜ =
        L.law Set.univ ∧
      L.event (⋂ i ∈ F, s i)ᶜ = L.event (⋃ i ∈ F, (s i)ᶜ) := by
  refine ⟨by rw [compl_biUnion' s F], law_compl_add' L
    (meas_biUnion_finset s F hm), by rw [compl_biInter' s F]⟩

private theorem d_mono_family {ι : Type*} [DecidableEq ι] (L : Label R α)
    (s t : ι → Set α) (F : Finset ι)
    (h : ∀ i ∈ F, s i ⊆ t i) :
    (⋃ i ∈ F, s i) ⊆ (⋃ i ∈ F, t i) ∧
      L.law (⋃ i ∈ F, s i) ≤ L.law (⋃ i ∈ F, t i) ∧
      (⋂ i ∈ F, s i) ⊆ (⋂ i ∈ F, t i) ∧
      L.law (⋂ i ∈ F, s i) ≤ L.law (⋂ i ∈ F, t i) := by
  have hu : (⋃ i ∈ F, s i) ⊆ (⋃ i ∈ F, t i) := by
    intro x hx
    simp only [Set.mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨i, hi, hxi⟩ := hx
    exact ⟨i, hi, h i hi hxi⟩
  have hi : (⋂ i ∈ F, s i) ⊆ (⋂ i ∈ F, t i) := by
    intro x hx
    simp only [Set.mem_iInter] at hx ⊢
    intro i hi
    exact h i hi (hx i hi)
  exact ⟨hu, MeasureTheory.measure_mono hu, hi,
    MeasureTheory.measure_mono hi⟩

private theorem d_map_biUnion {β' ι : Type*} [MeasurableSpace β']
    (L : Label R α) {f : α → β'} (hf : Measurable f)
    (t : ι → Set β') (F : Finset ι)
    (hm : ∀ i ∈ F, MeasurableSet (t i)) :
    (L.map f).event (⋃ i ∈ F, t i) =
        L.event (⋃ i ∈ F, f ⁻¹' (t i)) ∧
      (L.map f).law (⋃ i ∈ F, t i) =
        L.law (⋃ i ∈ F, f ⁻¹' (t i)) ∧
      (((L.map f).law Set.univ)⁻¹ • (L.map f).law) (⋃ i ∈ F, t i) =
        ((L.law Set.univ)⁻¹ • L.law) (⋃ i ∈ F, f ⁻¹' (t i)) := by
  have hmeas : MeasurableSet (⋃ i ∈ F, t i) :=
    MeasurableSet.biUnion F.countable_toSet hm
  have hpre : f ⁻¹' (⋃ i ∈ F, t i) = ⋃ i ∈ F, f ⁻¹' (t i) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
  rw [event_map'' L hf hmeas, hpre, law_map_apply' L hf hmeas, hpre,
    prob_map_apply'' L hf hmeas, hpre]
  exact ⟨rfl, rfl, rfl⟩

private theorem d_rectangle_sum {β' ι : Type*} [MeasurableSpace β']
    (J : Label R (α × β')) (s : ι → Set α) (F : Finset ι)
    {t : Set β'} (ht : MeasurableSet t)
    (hm : ∀ i ∈ F, MeasurableSet (s i))
    (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (s i) (s j)) :
    J.event ((⋃ i ∈ F, s i) ×ˢ t) =
        ∑ i ∈ F, J.event ((s i) ×ˢ t) ∧
      J.law ((⋃ i ∈ F, s i) ×ˢ t) =
        ∑ i ∈ F, J.law ((s i) ×ˢ t) := by
  have hset : (⋃ i ∈ F, s i) ×ˢ t = ⋃ i ∈ F, (s i) ×ˢ t := by
    ext p
    simp only [Set.mem_prod, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨i, hi, hpi⟩, hpt⟩
      exact ⟨i, hi, hpi, hpt⟩
    · rintro ⟨i, hi, hpi, hpt⟩
      exact ⟨⟨i, hi, hpi⟩, hpt⟩
  have hm' : ∀ i ∈ F, MeasurableSet ((s i) ×ˢ t) :=
    fun i hi => (hm i hi).prod ht
  have hd' : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      Disjoint ((s i) ×ˢ t) ((s j) ×ˢ t) := by
    intro i hi j hj hij
    rw [Set.disjoint_left]
    rintro p ⟨hpi, -⟩ ⟨hpj, -⟩
    exact Set.disjoint_left.mp (hd i hi j hj hij) hpi hpj
  have h := d_disjoint_sum J (fun i => (s i) ×ˢ t) F hm' hd'
  rw [hset]
  exact ⟨h.1, h.2.1⟩

private theorem d_all_zero {ι : Type*} [DecidableEq ι] (L : Label R α)
    (s : ι → Set α) (F : Finset ι)
    (hm : ∀ i ∈ F, MeasurableSet (s i))
    (h0 : ∀ i ∈ F, L.event (s i) = 0) :
    L.event (⋃ i ∈ F, s i) = 0 ∧ L.law (⋃ i ∈ F, s i) = 0 := by
  have hbound := (d_union_bound L s F hm).1
  have hsum : ∑ i ∈ F, L.law (s i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact (law_eq_zero_iff_event' L (hm i hi)).mpr (h0 i hi)
  rw [hsum] at hbound
  have hlaw : L.law (⋃ i ∈ F, s i) = 0 :=
    le_antisymm hbound bot_le
  exact ⟨(law_eq_zero_iff_event' L
    (meas_biUnion_finset s F hm)).mp hlaw, hlaw⟩

private theorem d_exists_one [Nontrivial R] {ι : Type*} [DecidableEq ι]
    (L : Label R α) (s : ι → Set α) (F : Finset ι)
    (hm : ∀ i ∈ F, MeasurableSet (s i))
    (h1 : ∃ i ∈ F, L.event (s i) = 1) :
    L.event (⋃ i ∈ F, s i) = 1 ∧
      ((L.law Set.univ)⁻¹ • L.law) (⋃ i ∈ F, s i) = 1 := by
  obtain ⟨i, hi, hiev⟩ := h1
  have hprob_i : ((L.law Set.univ)⁻¹ • L.law) (s i) = 1 :=
    (prob_eq_one_iff_event' L (hm i hi)).mpr hiev
  have hle : ((L.law Set.univ)⁻¹ • L.law) (s i) ≤
      ((L.law Set.univ)⁻¹ • L.law) (⋃ j ∈ F, s j) :=
    (d_biUnion_bounds L s F hm i hi).2.1
  have hprob : ((L.law Set.univ)⁻¹ • L.law) (⋃ j ∈ F, s j) = 1 :=
    le_antisymm (prob_le_one' L _) (hprob_i ▸ hle)
  exact ⟨(prob_eq_one_iff_event' L
    (meas_biUnion_finset s F hm)).mp hprob, hprob⟩

private theorem d_rr_sum {ι : Type*} [DecidableEq ι] (L : Label R α)
    (s : ι → Set α) (F : Finset ι)
    (hm : ∀ i ∈ F, MeasurableSet (s i))
    (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (s i) (s j)) :
    rr (L.event (⋃ i ∈ F, s i)) = ∑ i ∈ F, rr (L.event (s i)) := by
  have h := (d_disjoint_sum L s F hm hd).2.1
  rw [← law_real' L (meas_biUnion_finset s F hm), h,
    ENNReal.toReal_sum (fun i _ => law_ne_top' L (s i))]
  exact Finset.sum_congr rfl fun i hi => law_real' L (hm i hi)


end E20AuxA

theorem Conjectures.Bsd.ClosureLabelFinsetUnionInterApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β ι : Type} [MeasurableSpace α] [MeasurableSpace β] [DecidableEq ι], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : ι → Set α) (F : Finset ι), (∀ i ∈ F, MeasurableSet (s i)) → (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (s i) (s j)) → L.event (⋃ i ∈ F, s i) = ∑ i ∈ F, L.event (s i) ∧ L.law (⋃ i ∈ F, s i) = ∑ i ∈ F, L.law (s i) ∧ ((L.law Set.univ)⁻¹ • L.law) (⋃ i ∈ F, s i) = ∑ i ∈ F, ((L.law Set.univ)⁻¹ • L.law) (s i)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : ι → Set α) (F : Finset ι), (∀ i ∈ F, MeasurableSet (s i)) → L.law (⋃ i ∈ F, s i) ≤ ∑ i ∈ F, L.law (s i) ∧ ((L.law Set.univ)⁻¹ • L.law) (⋃ i ∈ F, s i) ≤ ∑ i ∈ F, ((L.law Set.univ)⁻¹ • L.law) (s i) ∧ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (⋃ i ∈ F, s i)) ≤ ∑ i ∈ F, Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (s i))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : ι → Set α) (F : Finset ι), (∀ i ∈ F, MeasurableSet (s i)) → ∀ i ∈ F, L.law (⋂ j ∈ F, s j) ≤ L.law (s i) ∧ ((L.law Set.univ)⁻¹ • L.law) (⋂ j ∈ F, s j) ≤ ((L.law Set.univ)⁻¹ • L.law) (s i) ∧ L.event (⋂ j ∈ F, s j) * L.event (s i) = L.event (⋂ j ∈ F, s j)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : ι → Set α) (F : Finset ι), (∀ i ∈ F, MeasurableSet (s i)) → ∀ i ∈ F, L.law (s i) ≤ L.law (⋃ j ∈ F, s j) ∧ ((L.law Set.univ)⁻¹ • L.law) (s i) ≤ ((L.law Set.univ)⁻¹ • L.law) (⋃ j ∈ F, s j) ∧ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (s i)) ≤ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (⋃ j ∈ F, s j))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : ι → Set α) (i : ι), L.event (⋃ j ∈ (∅ : Finset ι), s j) = 0 ∧ L.law (⋃ j ∈ (∅ : Finset ι), s j) = 0 ∧ L.event (⋃ j ∈ ({i} : Finset ι), s j) = L.event (s i) ∧ L.law (⋂ j ∈ ({i} : Finset ι), s j) = L.law (s i)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : ι → Set α) (F : Finset ι) (a : ι), a ∉ F → MeasurableSet (s a) → (∀ i ∈ F, MeasurableSet (s i)) → Disjoint (s a) (⋃ i ∈ F, s i) → L.event (⋃ i ∈ insert a F, s i) = L.event (s a) + L.event (⋃ i ∈ F, s i) ∧ L.law (⋃ i ∈ insert a F, s i) = L.law (s a) + L.law (⋃ i ∈ F, s i)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : ι → Set α) (F : Finset ι), (∀ i ∈ F, MeasurableSet (s i)) → L.event (⋃ i ∈ F, s i)ᶜ = L.event (⋂ i ∈ F, (s i)ᶜ) ∧ L.law (⋃ i ∈ F, s i) + L.law (⋃ i ∈ F, s i)ᶜ = L.law Set.univ ∧ L.event (⋂ i ∈ F, s i)ᶜ = L.event (⋃ i ∈ F, (s i)ᶜ)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s t : ι → Set α) (F : Finset ι), (∀ i ∈ F, s i ⊆ t i) → (⋃ i ∈ F, s i) ⊆ (⋃ i ∈ F, t i) ∧ L.law (⋃ i ∈ F, s i) ≤ L.law (⋃ i ∈ F, t i) ∧ (⋂ i ∈ F, s i) ⊆ (⋂ i ∈ F, t i) ∧ L.law (⋂ i ∈ F, s i) ≤ L.law (⋂ i ∈ F, t i)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β}, Measurable f → ∀ (t : ι → Set β) (F : Finset ι), (∀ i ∈ F, MeasurableSet (t i)) → (L.map f).event (⋃ i ∈ F, t i) = L.event (⋃ i ∈ F, f ⁻¹' (t i)) ∧ (L.map f).law (⋃ i ∈ F, t i) = L.law (⋃ i ∈ F, f ⁻¹' (t i)) ∧ (((L.map f).law Set.univ)⁻¹ • (L.map f).law) (⋃ i ∈ F, t i) = ((L.law Set.univ)⁻¹ • L.law) (⋃ i ∈ F, f ⁻¹' (t i))) ∧ (∀ (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × β)) (s : ι → Set α) (F : Finset ι) {t : Set β}, MeasurableSet t → (∀ i ∈ F, MeasurableSet (s i)) → (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (s i) (s j)) → J.event ((⋃ i ∈ F, s i) ×ˢ t) = ∑ i ∈ F, J.event ((s i) ×ˢ t) ∧ J.law ((⋃ i ∈ F, s i) ×ˢ t) = ∑ i ∈ F, J.law ((s i) ×ˢ t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : ι → Set α) (F : Finset ι), (∀ i ∈ F, MeasurableSet (s i)) → (∀ i ∈ F, L.event (s i) = 0) → L.event (⋃ i ∈ F, s i) = 0 ∧ L.law (⋃ i ∈ F, s i) = 0) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : ι → Set α) (F : Finset ι), (∀ i ∈ F, MeasurableSet (s i)) → (∃ i ∈ F, L.event (s i) = 1) → L.event (⋃ i ∈ F, s i) = 1 ∧ ((L.law Set.univ)⁻¹ • L.law) (⋃ i ∈ F, s i) = 1) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : ι → Set α) (F : Finset ι), (∀ i ∈ F, MeasurableSet (s i)) → (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (s i) (s j)) → Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (⋃ i ∈ F, s i)) = ∑ i ∈ F, Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (s i))))) := by
  intro R _ _ α β ι _ _ _
  refine ⟨(by intro L s F hm hd; exact E20AuxA.d_disjoint_sum L s F hm hd),
    (by intro L s F hm; exact E20AuxA.d_union_bound L s F hm),
    (by intro L s F hm i hi; exact E20AuxA.d_biInter_bounds L s F hm i hi),
    (by intro L s F hm i hi; exact E20AuxA.d_biUnion_bounds L s F hm i hi),
    (by intro L s i; exact E20AuxA.d_empty_singleton L s i),
    (by intro L s F a ha hma hm hdisj; exact E20AuxA.d_insert_add L s F a ha hma hm hdisj),
    (by intro L s F hm; exact E20AuxA.d_compl L s F hm),
    (by intro L s t F h; exact E20AuxA.d_mono_family L s t F h),
    (by intro L f hf t F hm; exact E20AuxA.d_map_biUnion L hf t F hm),
    (by intro J s F t ht hm hd; exact E20AuxA.d_rectangle_sum J s F ht hm hd),
    (by intro L s F hm h0; exact E20AuxA.d_all_zero L s F hm h0),
    (by intro _ L s F hm h1; exact E20AuxA.d_exists_one L s F hm h1),
    (by intro L s F hm hd; exact E20AuxA.d_rr_sum L s F hm hd)⟩
