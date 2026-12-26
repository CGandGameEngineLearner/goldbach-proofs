import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open scoped Classical

namespace E27AuxE
open Conjectures.Bsd.RadcomMegaC07C08

variable {R : Type*} [Ring R] [MetricSpace R] {α : Type*}
   [instα : MeasurableSpace α]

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
    simpa [hc] using hsum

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
    _ = μ t := by simp [hnull]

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


private theorem b_expect_const [Nontrivial R] (L : Label R α)
    (c : ℝ) :
    MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun _ => c) = c := by
  haveI := prob_isProbability' L
  rw [MeasureTheory.integral_const]
  change (((L.law Set.univ)⁻¹ • L.law) Set.univ).toReal • c = c
  rw [prob_univ' L, ENNReal.toReal_one, one_smul]

private theorem b_cov_symm (L : Label R α) (g h : α → ℝ) :
    MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) *
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h)) =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h) *
          (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g)) ∧
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g)) =
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) ^ 2) ∧
      0 ≤ MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply MeasureTheory.integral_congr_ae
    filter_upwards with x; ring
  · apply MeasureTheory.integral_congr_ae
    filter_upwards with x; ring
  · apply MeasureTheory.integral_nonneg
    intro x
    exact mul_self_nonneg _

private theorem b_cov_expand [Nontrivial R] (L : Label R α) {g h : α → ℝ}
    (hg : MeasureTheory.Integrable g ((L.law Set.univ)⁻¹ • L.law))
    (hh : MeasureTheory.Integrable h ((L.law Set.univ)⁻¹ • L.law))
    (hgh : MeasureTheory.Integrable (fun x => g x * h x)
      ((L.law Set.univ)⁻¹ • L.law))
    (hg2 : MeasureTheory.Integrable (fun x => g x ^ 2)
      ((L.law Set.univ)⁻¹ • L.law)) :
    MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) *
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h)) =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => g x * h x) -
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) g *
          MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) h ∧
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g)) =
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
            (fun x => g x ^ 2) -
          MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) g ^ 2 := by
  have hexp : ∀ (u v : α → ℝ),
      MeasureTheory.Integrable u ((L.law Set.univ)⁻¹ • L.law) →
      MeasureTheory.Integrable v ((L.law Set.univ)⁻¹ • L.law) →
      MeasureTheory.Integrable (fun x => u x * v x)
        ((L.law Set.univ)⁻¹ • L.law) →
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (u x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) u) *
            (v x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) v)) =
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
            (fun x => u x * v x) -
          MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) u *
            MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) v := by
    intro u v hu hv huv
    have hfun : (fun x => (u x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) u) *
          (v x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) v)) =
        fun x => u x * v x -
          MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) u * v x -
          (u x * MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) v -
            MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) u *
              MeasureTheory.integral
                ((L.law Set.univ)⁻¹ • L.law) v) := by
      funext x; ring
    rw [hfun,
      MeasureTheory.integral_sub
        (f := fun x => u x * v x -
          MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) u * v x)
        (g := fun x => u x * MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) v -
          MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) u *
            MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) v)
        (huv.sub (hv.const_mul _))
        ((hu.mul_const _).sub (MeasureTheory.integrable_const _)),
      MeasureTheory.integral_sub
        (f := fun x => u x * v x)
        (g := fun x => MeasureTheory.integral
          ((L.law Set.univ)⁻¹ • L.law) u * v x)
        huv (hv.const_mul _),
      MeasureTheory.integral_sub
        (f := fun x => u x * MeasureTheory.integral
          ((L.law Set.univ)⁻¹ • L.law) v)
        (g := fun _ => MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) u *
          MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) v)
        (hu.mul_const _) (MeasureTheory.integrable_const _),
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_mul_const]
    rw [b_expect_const]
    ring
  refine ⟨hexp g h hg hh hgh, ?_⟩
  have hgg : MeasureTheory.Integrable (fun x => g x * g x)
      ((L.law Set.univ)⁻¹ • L.law) := by
    have := hg2
    simpa [sq] using this
  rw [hexp g g hg hg hgg]
  congr 1
  · apply MeasureTheory.integral_congr_ae
    filter_upwards with x; ring
  · ring

private theorem b_cov_shift [Nontrivial R] (L : Label R α)
    {g h : α → ℝ}
    (hg : MeasureTheory.Integrable g ((L.law Set.univ)⁻¹ • L.law))
    (hh : MeasureTheory.Integrable h ((L.law Set.univ)⁻¹ • L.law))
    (d e : ℝ) :
    MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => ((g x + d) - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) (fun x => g x + d)) *
          ((h x + e) - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) (fun x => h x + e))) =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) *
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h)) ∧
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => g x + d) =
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) g + d := by
  have hg' : MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => g x + d) =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) g + d := by
    rw [MeasureTheory.integral_add hg (MeasureTheory.integrable_const d),
      b_expect_const]
  have hh' : MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => h x + e) =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) h + e := by
    rw [MeasureTheory.integral_add hh (MeasureTheory.integrable_const e),
      b_expect_const]
  refine ⟨?_, hg'⟩
  rw [hg', hh']
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x; ring

private theorem b_cov_scale (L : Label R α) {g h : α → ℝ}
    (hg : MeasureTheory.Integrable g ((L.law Set.univ)⁻¹ • L.law))
    (hh : MeasureTheory.Integrable h ((L.law Set.univ)⁻¹ • L.law))
    (c d : ℝ) :
    MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => ((c * g x) - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) (fun x => c * g x)) *
          ((d * h x) - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) (fun x => d * h x))) =
      c * d * MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) *
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h)) ∧
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => ((-g x) - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) (fun x => -g x)) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h)) =
        -MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h)) ∧
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            ((-h x) - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) (fun x => -h x))) =
        -MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h)) := by
  have hscale : ∀ (u : α → ℝ) (k : ℝ),
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => k * u x) =
        k * MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) u :=
    fun u k => MeasureTheory.integral_const_mul k u
  refine ⟨?_, ?_, ?_⟩
  · have h1 : MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => ((c * g x) - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) (fun x => c * g x)) *
            ((d * h x) - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) (fun x => d * h x))) =
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (c * d) * ((g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h))) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      rw [hscale g c, hscale h d]
      ring
    rw [h1, MeasureTheory.integral_const_mul]
  · have hneg : MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => -g x) =
        -MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) g :=
      MeasureTheory.integral_neg g
    have h1 : MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => ((-g x) - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) (fun x => -g x)) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h)) =
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => -((g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h))) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      rw [hneg]
      ring
    rw [h1, MeasureTheory.integral_neg]
  · have hneg : MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => -h x) =
        -MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) h :=
      MeasureTheory.integral_neg h
    have h1 : MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            ((-h x) - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) (fun x => -h x))) =
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => -((g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h))) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      rw [hneg]
      ring
    rw [h1, MeasureTheory.integral_neg]

private theorem b_cov_const [Nontrivial R] (L : Label R α)
    (g : α → ℝ) (c d : ℝ) :
    MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => (c - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) (fun _ => c)) *
          (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g)) = 0 ∧
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (c - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) (fun _ => c))) = 0 ∧
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (c - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) (fun _ => c)) *
            (d - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) (fun _ => d))) = 0 := by
  rw [b_expect_const, b_expect_const]
  simp

private theorem b_cov_add_left (L : Label R α)
    {g1 g2 h : α → ℝ}
    (hg1 : MeasureTheory.Integrable g1 ((L.law Set.univ)⁻¹ • L.law))
    (hg2 : MeasureTheory.Integrable g2 ((L.law Set.univ)⁻¹ • L.law))
    (h1 : MeasureTheory.Integrable
      (fun x => (g1 x - MeasureTheory.integral
          ((L.law Set.univ)⁻¹ • L.law) g1) *
        (h x - MeasureTheory.integral
          ((L.law Set.univ)⁻¹ • L.law) h))
      ((L.law Set.univ)⁻¹ • L.law))
    (h2 : MeasureTheory.Integrable
      (fun x => (g2 x - MeasureTheory.integral
          ((L.law Set.univ)⁻¹ • L.law) g2) *
        (h x - MeasureTheory.integral
          ((L.law Set.univ)⁻¹ • L.law) h))
      ((L.law Set.univ)⁻¹ • L.law)) :
    MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => ((g1 x + g2 x) - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) (fun x => g1 x + g2 x)) *
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h)) =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g1 x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g1) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h)) +
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g2 x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g2) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h)) := by
  rw [MeasureTheory.integral_add hg1 hg2,
    ← MeasureTheory.integral_add h1 h2]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x; ring

private theorem b_cov_add_right (L : Label R α)
    {g h1 h2 : α → ℝ}
    (hh1 : MeasureTheory.Integrable h1 ((L.law Set.univ)⁻¹ • L.law))
    (hh2 : MeasureTheory.Integrable h2 ((L.law Set.univ)⁻¹ • L.law))
    (hi1 : MeasureTheory.Integrable
      (fun x => (g x - MeasureTheory.integral
          ((L.law Set.univ)⁻¹ • L.law) g) *
        (h1 x - MeasureTheory.integral
          ((L.law Set.univ)⁻¹ • L.law) h1))
      ((L.law Set.univ)⁻¹ • L.law))
    (hi2 : MeasureTheory.Integrable
      (fun x => (g x - MeasureTheory.integral
          ((L.law Set.univ)⁻¹ • L.law) g) *
        (h2 x - MeasureTheory.integral
          ((L.law Set.univ)⁻¹ • L.law) h2))
      ((L.law Set.univ)⁻¹ • L.law)) :
    MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) *
          ((h1 x + h2 x) - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) (fun x => h1 x + h2 x))) =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (h1 x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h1)) +
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (h2 x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h2)) := by
  rw [MeasureTheory.integral_add hh1 hh2,
    ← MeasureTheory.integral_add hi1 hi2]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x; ring

private theorem b_cov_map {β' : Type*} [MeasurableSpace β']
    (L : Label R α) {φ : α → β'} {g h : β' → ℝ}
    (hφ : Measurable φ) (hg : Measurable g) (hh : Measurable h) :
    MeasureTheory.integral
        (((L.map φ).law Set.univ)⁻¹ • (L.map φ).law)
        (fun x => (g x - MeasureTheory.integral
            (((L.map φ).law Set.univ)⁻¹ • (L.map φ).law) g) *
          (h x - MeasureTheory.integral
            (((L.map φ).law Set.univ)⁻¹ • (L.map φ).law) h)) =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => (g (φ x) - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) (fun x => g (φ x))) *
          (h (φ x) - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) (fun x => h (φ x)))) ∧
      MeasureTheory.integral
          (((L.map φ).law Set.univ)⁻¹ • (L.map φ).law) g =
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => g (φ x)) := by
  have hEg : MeasureTheory.integral
        (((L.map φ).law Set.univ)⁻¹ • (L.map φ).law) g =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => g (φ x)) := by
    rw [prob_map' L hφ]
    exact MeasureTheory.integral_map hφ.aemeasurable
      hg.aestronglyMeasurable
  have hEh : MeasureTheory.integral
        (((L.map φ).law Set.univ)⁻¹ • (L.map φ).law) h =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => h (φ x)) := by
    rw [prob_map' L hφ]
    exact MeasureTheory.integral_map hφ.aemeasurable
      hh.aestronglyMeasurable
  refine ⟨?_, hEg⟩
  rw [hEg, hEh, prob_map' L hφ]
  exact MeasureTheory.integral_map hφ.aemeasurable
    ((hg.sub measurable_const).mul
      (hh.sub measurable_const)).aestronglyMeasurable

private theorem b_cov_marginal {β' : Type*} [MeasurableSpace β']
    (J : Label R (α × β')) {g1 g2 : α → ℝ} {h1 h2 : β' → ℝ}
    (hg1 : Measurable g1) (hg2 : Measurable g2)
    (hh1 : Measurable h1) (hh2 : Measurable h2) :
    MeasureTheory.integral ((J.fst.law Set.univ)⁻¹ • J.fst.law)
        (fun x => (g1 x - MeasureTheory.integral
            ((J.fst.law Set.univ)⁻¹ • J.fst.law) g1) *
          (g2 x - MeasureTheory.integral
            ((J.fst.law Set.univ)⁻¹ • J.fst.law) g2)) =
      MeasureTheory.integral ((J.law Set.univ)⁻¹ • J.law)
        (fun p => (g1 p.1 - MeasureTheory.integral
            ((J.fst.law Set.univ)⁻¹ • J.fst.law) g1) *
          (g2 p.1 - MeasureTheory.integral
            ((J.fst.law Set.univ)⁻¹ • J.fst.law) g2)) ∧
      MeasureTheory.integral ((J.snd.law Set.univ)⁻¹ • J.snd.law)
          (fun x => (h1 x - MeasureTheory.integral
              ((J.snd.law Set.univ)⁻¹ • J.snd.law) h1) *
            (h2 x - MeasureTheory.integral
              ((J.snd.law Set.univ)⁻¹ • J.snd.law) h2)) =
        MeasureTheory.integral ((J.law Set.univ)⁻¹ • J.law)
          (fun p => (h1 p.2 - MeasureTheory.integral
              ((J.snd.law Set.univ)⁻¹ • J.snd.law) h1) *
            (h2 p.2 - MeasureTheory.integral
              ((J.snd.law Set.univ)⁻¹ • J.snd.law) h2)) := by
  have hfst : J.fst = J.map Prod.fst := rfl
  have hsnd : J.snd = J.map Prod.snd := rfl
  constructor
  · have h := (b_cov_map J measurable_fst hg1 hg2).1
    have e1 := (b_cov_map J measurable_fst hg1 hg2).2
    have e2 := (b_cov_map J measurable_fst hg2 hg2).2
    rw [hfst]
    rw [h, e1, e2]
  · have h := (b_cov_map J measurable_snd hh1 hh2).1
    have e1 := (b_cov_map J measurable_snd hh1 hh2).2
    have e2 := (b_cov_map J measurable_snd hh2 hh2).2
    rw [hsnd]
    rw [h, e1, e2]

private theorem b_cov_bound (L : Label R α) {g h : α → ℝ}
    (hg2 : MeasureTheory.Integrable
      (fun x => (g x - MeasureTheory.integral
          ((L.law Set.univ)⁻¹ • L.law) g) ^ 2)
      ((L.law Set.univ)⁻¹ • L.law))
    (hh2 : MeasureTheory.Integrable
      (fun x => (h x - MeasureTheory.integral
          ((L.law Set.univ)⁻¹ • L.law) h) ^ 2)
      ((L.law Set.univ)⁻¹ • L.law))
    (hgh : MeasureTheory.Integrable
      (fun x => (g x - MeasureTheory.integral
          ((L.law Set.univ)⁻¹ • L.law) g) *
        (h x - MeasureTheory.integral
          ((L.law Set.univ)⁻¹ • L.law) h))
      ((L.law Set.univ)⁻¹ • L.law)) :
    MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) *
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h)) ≤
      (MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g)) +
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h))) / 2 ∧
      -((MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g)) +
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h))) / 2) ≤
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) *
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h)) := by
  have hvar_g : MeasureTheory.integral
        ((L.law Set.univ)⁻¹ • L.law)
        (fun x => (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) *
          (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g)) =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) ^ 2) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x; ring
  have hvar_h : MeasureTheory.integral
        ((L.law Set.univ)⁻¹ • L.law)
        (fun x => (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h) *
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h)) =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h) ^ 2) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x; ring
  have hminus : 0 ≤ MeasureTheory.integral
        ((L.law Set.univ)⁻¹ • L.law)
        (fun x => ((g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) -
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h)) ^ 2) :=
    MeasureTheory.integral_nonneg fun x => sq_nonneg _
  have hplus : 0 ≤ MeasureTheory.integral
        ((L.law Set.univ)⁻¹ • L.law)
        (fun x => ((g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) +
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h)) ^ 2) :=
    MeasureTheory.integral_nonneg fun x => sq_nonneg _
  have hexp_minus : MeasureTheory.integral
        ((L.law Set.univ)⁻¹ • L.law)
        (fun x => ((g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) -
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h)) ^ 2) =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) ^ 2) -
        2 * MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h)) +
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h) ^ 2) := by
    have hfun : (fun x => ((g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) -
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h)) ^ 2) =
        fun x => (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) ^ 2 -
          2 * ((g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h)) +
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h) ^ 2 := by
      funext x; ring
    rw [hfun, MeasureTheory.integral_add
        (f := fun x => (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) ^ 2 -
          2 * ((g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h)))
        (g := fun x => (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h) ^ 2)
        (hg2.sub (hgh.const_mul 2)) hh2,
      MeasureTheory.integral_sub
        (f := fun x => (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) ^ 2)
        (g := fun x => 2 * ((g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) *
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h)))
        hg2 (hgh.const_mul 2),
      MeasureTheory.integral_const_mul]
  have hexp_plus : MeasureTheory.integral
        ((L.law Set.univ)⁻¹ • L.law)
        (fun x => ((g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) +
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h)) ^ 2) =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) ^ 2) +
        2 * MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h)) +
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h) ^ 2) := by
    have hfun : (fun x => ((g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) +
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h)) ^ 2) =
        fun x => (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) ^ 2 +
          2 * ((g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h)) +
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h) ^ 2 := by
      funext x; ring
    rw [hfun, MeasureTheory.integral_add
        (f := fun x => (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) ^ 2 +
          2 * ((g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h)))
        (g := fun x => (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h) ^ 2)
        (hg2.add (hgh.const_mul 2)) hh2,
      MeasureTheory.integral_add
        (f := fun x => (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) ^ 2)
        (g := fun x => 2 * ((g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) *
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h)))
        hg2 (hgh.const_mul 2),
      MeasureTheory.integral_const_mul]
  rw [hvar_g, hvar_h]
  constructor <;> linarith [hminus, hplus, hexp_minus, hexp_plus]

private theorem b_var_sum [Nontrivial R] (L : Label R α) {g h : α → ℝ}
    (hg : MeasureTheory.Integrable g ((L.law Set.univ)⁻¹ • L.law))
    (hh : MeasureTheory.Integrable h ((L.law Set.univ)⁻¹ • L.law))
    (hgh : MeasureTheory.Integrable (fun x => g x * h x)
      ((L.law Set.univ)⁻¹ • L.law))
    (hg2 : MeasureTheory.Integrable (fun x => g x ^ 2)
      ((L.law Set.univ)⁻¹ • L.law))
    (hh2 : MeasureTheory.Integrable (fun x => h x ^ 2)
      ((L.law Set.univ)⁻¹ • L.law)) :
    MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => ((g x + h x) - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) (fun x => g x + h x)) *
          ((g x + h x) - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) (fun x => g x + h x))) =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g)) +
        2 * MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (g x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) g) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h)) +
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h) *
            (h x - MeasureTheory.integral
              ((L.law Set.univ)⁻¹ • L.law) h)) := by
  have hsum_int : MeasureTheory.Integrable (fun x => g x + h x)
      ((L.law Set.univ)⁻¹ • L.law) := hg.add hh
  have hprod_int : MeasureTheory.Integrable
      (fun x => (g x + h x) * (g x + h x))
      ((L.law Set.univ)⁻¹ • L.law) := by
    have hfun : (fun x => (g x + h x) * (g x + h x)) =
        fun x => g x ^ 2 + 2 * (g x * h x) + h x ^ 2 := by
      funext x; ring
    rw [hfun]
    exact (hg2.add (hgh.const_mul 2)).add hh2
  have hsq_int : MeasureTheory.Integrable
      (fun x => (g x + h x) ^ 2) ((L.law Set.univ)⁻¹ • L.law) := by
    have hfun : (fun x => (g x + h x) ^ 2) =
        fun x => g x ^ 2 + 2 * (g x * h x) + h x ^ 2 := by
      funext x; ring
    rw [hfun]
    exact (hg2.add (hgh.const_mul 2)).add hh2
  have e1 := (b_cov_expand L hsum_int hsum_int hprod_int hsq_int).2
  have hgg : MeasureTheory.Integrable (fun x => g x * g x)
      ((L.law Set.univ)⁻¹ • L.law) := by
    simpa [sq] using hg2
  have e2 := (b_cov_expand L hg hg hgg hg2).2
  have hhh : MeasureTheory.Integrable (fun x => h x * h x)
      ((L.law Set.univ)⁻¹ • L.law) := by
    simpa [sq] using hh2
  have e3 := (b_cov_expand L hh hh hhh hh2).2
  have e4 := (b_cov_expand L hg hh hgh hg2).1
  have hEs : MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => g x + h x) =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) g +
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) h :=
    MeasureTheory.integral_add hg hh
  have hsq : MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => (g x + h x) ^ 2) =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => g x ^ 2) +
        2 * MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => g x * h x) +
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
          (fun x => h x ^ 2) := by
    have hfun : (fun x => (g x + h x) ^ 2) =
        fun x => g x ^ 2 + 2 * (g x * h x) + h x ^ 2 := by
      funext x; ring
    rw [hfun, MeasureTheory.integral_add
        (f := fun x => g x ^ 2 + 2 * (g x * h x))
        (g := fun x => h x ^ 2)
        (hg2.add (hgh.const_mul 2)) hh2,
      MeasureTheory.integral_add
        (f := fun x => g x ^ 2) (g := fun x => 2 * (g x * h x))
        hg2 (hgh.const_mul 2),
      MeasureTheory.integral_const_mul]
  rw [e1, e2, e3, e4, hEs, hsq]
  ring

private theorem b_cov_ae [Nontrivial R] (L : Label R α)
    {g g' h h' : α → ℝ}
    (hg : ∀ᵐ x ∂((L.law Set.univ)⁻¹ • L.law), g x = g' x)
    (hh : ∀ᵐ x ∂((L.law Set.univ)⁻¹ • L.law), h x = h' x) :
    MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => (g x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g) *
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h)) =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
        (fun x => (g' x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) g') *
          (h' x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h')) ∧
      ∀ (c : ℝ), (∀ᵐ x ∂((L.law Set.univ)⁻¹ • L.law), g x = c) →
        MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law)
            (fun x => (g x - MeasureTheory.integral
                ((L.law Set.univ)⁻¹ • L.law) g) *
              (h x - MeasureTheory.integral
                ((L.law Set.univ)⁻¹ • L.law) h)) = 0 := by
  have hEg : MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) g =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) g' :=
    MeasureTheory.integral_congr_ae hg
  have hEh : MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) h =
      MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) h' :=
    MeasureTheory.integral_congr_ae hh
  constructor
  · rw [hEg, hEh]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hg, hh] with x hx hy
    rw [hx, hy]
  · intro c hc
    have hEgc : MeasureTheory.integral
          ((L.law Set.univ)⁻¹ • L.law) g = c := by
      rw [MeasureTheory.integral_congr_ae hc, b_expect_const]
    rw [hEgc]
    have : (fun x => (g x - c) *
          (h x - MeasureTheory.integral
            ((L.law Set.univ)⁻¹ • L.law) h)) =ᵐ[((L.law Set.univ)⁻¹ • L.law)]
        fun _ => (0 : ℝ) := by
      filter_upwards [hc] with x hx
      rw [hx]; simp
    rw [MeasureTheory.integral_congr_ae this]
    simp


private noncomputable abbrev probL (L : Label R α) :
    @MeasureTheory.Measure α instα :=
  ((L.law Set.univ)⁻¹ • L.law)

private theorem a_prob_finite (L : Label R α) :
    MeasureTheory.IsFiniteMeasure (probL L) :=
  ⟨lt_top_iff_ne_top.mpr (prob_ne_top' L Set.univ)⟩

private theorem a_trim_sigmaFinite {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) (μ : @MeasureTheory.Measure α m₀)
    [MeasureTheory.IsFiniteMeasure μ] :
    MeasureTheory.SigmaFinite (μ.trim hm) := by
  infer_instance

private theorem a_const_integral {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) (μ : @MeasureTheory.Measure α m₀)
    [MeasureTheory.IsProbabilityMeasure μ] :
    (∀ (c : ℝ), MeasureTheory.condExp m μ (fun _ => c) =
        (fun _ => c)) ∧
      ∀ {g : α → ℝ}, MeasureTheory.Integrable g μ →
        MeasureTheory.integral μ (MeasureTheory.condExp m μ g) =
          MeasureTheory.integral μ g := by
  haveI := a_trim_sigmaFinite hm μ
  refine ⟨fun c => MeasureTheory.condExp_const hm c, fun {g} _ => ?_⟩
  exact MeasureTheory.integral_condExp hm

private theorem a_add_sub {m m₀ : MeasurableSpace α}
    (μ : @MeasureTheory.Measure α m₀) {g h : α → ℝ}
    (hg : MeasureTheory.Integrable g μ)
    (hh : MeasureTheory.Integrable h μ) :
    (∀ᵐ x ∂μ, MeasureTheory.condExp m μ (fun x => g x + h x) x =
      MeasureTheory.condExp m μ g x +
        MeasureTheory.condExp m μ h x) ∧
      (∀ᵐ x ∂μ, MeasureTheory.condExp m μ (fun x => g x - h x) x =
        MeasureTheory.condExp m μ g x -
          MeasureTheory.condExp m μ h x) := by
  constructor
  · filter_upwards [MeasureTheory.condExp_add hg hh m] with x hx
    exact hx
  · filter_upwards [MeasureTheory.condExp_sub hg hh m] with x hx
    exact hx

private theorem a_smul_neg {m m₀ : MeasurableSpace α}
    (μ : @MeasureTheory.Measure α m₀) {g : α → ℝ} (c : ℝ) :
    (∀ᵐ x ∂μ, MeasureTheory.condExp m μ (fun x => c * g x) x =
      c * MeasureTheory.condExp m μ g x) ∧
      (∀ᵐ x ∂μ, MeasureTheory.condExp m μ (fun x => -g x) x =
        -MeasureTheory.condExp m μ g x) := by
  constructor
  · have hfun : (fun x => c * g x) = c • g := by
      funext x
      simp [smul_eq_mul]
    rw [hfun]
    have h := MeasureTheory.condExp_smul (μ := μ) c g m
    filter_upwards [h] with x hx
    simpa [smul_eq_mul] using hx
  · have hfun : (fun x => -g x) = -g := by
      funext x
      simp
    rw [hfun]
    have h := MeasureTheory.condExp_neg (μ := μ) g m
    filter_upwards [h] with x hx
    simpa using hx

private theorem a_mono {m m₀ : MeasurableSpace α}
    (μ : @MeasureTheory.Measure α m₀) {g h : α → ℝ} :
    ((∀ᵐ x ∂μ, 0 ≤ g x) →
      (∀ᵐ x ∂μ, 0 ≤ MeasureTheory.condExp m μ g x)) ∧
      (MeasureTheory.Integrable g μ →
        MeasureTheory.Integrable h μ →
        (∀ᵐ x ∂μ, g x ≤ h x) →
        (∀ᵐ x ∂μ, MeasureTheory.condExp m μ g x ≤
          MeasureTheory.condExp m μ h x)) := by
  refine ⟨fun hg => ?_, fun hg hh hgh => ?_⟩
  · exact MeasureTheory.condExp_nonneg hg
  · exact MeasureTheory.condExp_mono hg hh hgh

private theorem a_meas_integrable {m m₀ : MeasurableSpace α}
    (μ : @MeasureTheory.Measure α m₀) {g : α → ℝ} :
    @MeasureTheory.StronglyMeasurable α ℝ _ m (MeasureTheory.condExp m μ g) ∧
      (MeasureTheory.Integrable g μ →
        MeasureTheory.Integrable (MeasureTheory.condExp m μ g) μ) := by
  refine ⟨MeasureTheory.stronglyMeasurable_condExp, fun _ => ?_⟩
  exact MeasureTheory.integrable_condExp

private theorem a_congr_id {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) (μ : @MeasureTheory.Measure α m₀)
    [MeasureTheory.IsFiniteMeasure μ] {g h : α → ℝ} :
    ((∀ᵐ x ∂μ, g x = h x) →
      (∀ᵐ x ∂μ, MeasureTheory.condExp m μ g x =
        MeasureTheory.condExp m μ h x)) ∧
      (@MeasureTheory.StronglyMeasurable α ℝ _ m g →
        MeasureTheory.Integrable g μ →
        (∀ᵐ x ∂μ, MeasureTheory.condExp m μ g x = g x)) := by
  refine ⟨fun hgh => MeasureTheory.condExp_congr_ae hgh,
    fun hg hgi => ?_⟩
  haveI := a_trim_sigmaFinite hm μ
  have h := MeasureTheory.condExp_of_stronglyMeasurable hm hg hgi
  rw [h]
  exact Filter.Eventually.of_forall fun x => rfl

private theorem a_set_integral {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) (μ : @MeasureTheory.Measure α m₀)
    [MeasureTheory.IsProbabilityMeasure μ] {g : α → ℝ}
    (hg : MeasureTheory.Integrable g μ) {s : Set α}
    (hs : @MeasurableSet α m s) :
    MeasureTheory.integral (μ.restrict s)
        (MeasureTheory.condExp m μ g) =
      MeasureTheory.integral (μ.restrict s) g := by
  haveI := a_trim_sigmaFinite hm μ
  exact MeasureTheory.setIntegral_condExp hm hg hs

private theorem a_bot {m₀ : MeasurableSpace α}
    (μ : @MeasureTheory.Measure α m₀)
    [MeasureTheory.IsProbabilityMeasure μ] {g : α → ℝ} :
    ∀ᵐ x ∂μ, MeasureTheory.condExp ⊥ μ g x =
      MeasureTheory.integral μ g := by
  have h := MeasureTheory.condExp_bot (μ := μ) g
  rw [h]
  exact Filter.Eventually.of_forall fun x => rfl

private theorem a_pull_out {m m₀ : MeasurableSpace α}
    (μ : @MeasureTheory.Measure α m₀) {g h : α → ℝ}
    (hg : @MeasureTheory.StronglyMeasurable α ℝ _ m g)
    (hgh : MeasureTheory.Integrable (fun x => g x * h x) μ)
    (hh : MeasureTheory.Integrable h μ) :
    ∀ᵐ x ∂μ, MeasureTheory.condExp m μ (fun x => g x * h x) x =
      g x * MeasureTheory.condExp m μ h x := by
  have h := MeasureTheory.condExp_mul_of_stronglyMeasurable_left
    (μ := μ) (m := m) hg hgh hh
  filter_upwards [h] with x hx
  exact hx

private theorem a_tower {m m2 m₀ : MeasurableSpace α}
    (h1 : m ≤ m2) (h2 : m2 ≤ m₀) (μ : @MeasureTheory.Measure α m₀)
    [MeasureTheory.IsFiniteMeasure μ] {g : α → ℝ} :
    ∀ᵐ x ∂μ, MeasureTheory.condExp m μ
        (MeasureTheory.condExp m2 μ g) x =
      MeasureTheory.condExp m μ g x := by
  haveI := a_trim_sigmaFinite h2 μ
  have h := MeasureTheory.condExp_condExp_of_le
    (μ := μ) h1 h2 (f := g)
  filter_upwards [h] with x hx
  exact hx

private theorem int_add' {m₀ : MeasurableSpace α}
    (μ : @MeasureTheory.Measure α m₀) {f g : α → ℝ}
    (hf : MeasureTheory.Integrable f μ)
    (hg : MeasureTheory.Integrable g μ) :
    MeasureTheory.integral μ (f + g) =
      MeasureTheory.integral μ f + MeasureTheory.integral μ g :=
  MeasureTheory.integral_add hf hg

private theorem int_sub' {m₀ : MeasurableSpace α}
    (μ : @MeasureTheory.Measure α m₀) {f g : α → ℝ}
    (hf : MeasureTheory.Integrable f μ)
    (hg : MeasureTheory.Integrable g μ) :
    MeasureTheory.integral μ (f - g) =
      MeasureTheory.integral μ f - MeasureTheory.integral μ g :=
  MeasureTheory.integral_sub hf hg

private theorem ce_abs {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) (μ : @MeasureTheory.Measure α m₀)
    [MeasureTheory.IsFiniteMeasure μ] {g : α → ℝ}
    (hg : MeasureTheory.Integrable g μ) :
    (∀ᵐ x ∂μ, |MeasureTheory.condExp m μ g x| ≤
      MeasureTheory.condExp m μ (fun x => |g x|) x) ∧
      MeasureTheory.integral μ
          (fun x => |MeasureTheory.condExp m μ g x|) ≤
        MeasureTheory.integral μ (fun x => |g x|) := by
  have hgi : MeasureTheory.Integrable (fun x => |g x|) μ := by
    simpa using hg.abs
  have h1 : ∀ᵐ x ∂μ, MeasureTheory.condExp m μ g x ≤
      MeasureTheory.condExp m μ (fun x => |g x|) x :=
    MeasureTheory.condExp_mono hg hgi
      (Filter.Eventually.of_forall fun x => le_abs_self (g x))
  have h2 : ∀ᵐ x ∂μ, -MeasureTheory.condExp m μ g x ≤
      MeasureTheory.condExp m μ (fun x => |g x|) x := by
    have hneg : ∀ᵐ x ∂μ, MeasureTheory.condExp m μ (fun x => -g x) x ≤
        MeasureTheory.condExp m μ (fun x => |g x|) x :=
      MeasureTheory.condExp_mono hg.neg hgi
        (Filter.Eventually.of_forall fun x => neg_le_abs (g x))
    have hce : ∀ᵐ x ∂μ, MeasureTheory.condExp m μ (fun x => -g x) x =
        -MeasureTheory.condExp m μ g x :=
      (a_smul_neg μ (1 : ℝ)).2
    filter_upwards [hneg, hce] with x hx1 hx2
    rw [hx2] at hx1
    exact hx1
  have hbound : ∀ᵐ x ∂μ, |MeasureTheory.condExp m μ g x| ≤
      MeasureTheory.condExp m μ (fun x => |g x|) x := by
    filter_upwards [h1, h2] with x hx1 hx2
    exact abs_le.mpr ⟨by linarith, hx1⟩
  refine ⟨hbound, ?_⟩
  haveI := a_trim_sigmaFinite hm μ
  have hInt : MeasureTheory.integral μ
        (MeasureTheory.condExp m μ (fun x => |g x|)) =
      MeasureTheory.integral μ (fun x => |g x|) :=
    MeasureTheory.integral_condExp hm
  have hmono : MeasureTheory.integral μ
        (fun x => |MeasureTheory.condExp m μ g x|) ≤
      MeasureTheory.integral μ
        (MeasureTheory.condExp m μ (fun x => |g x|)) :=
    MeasureTheory.integral_mono_ae
      (by simpa using MeasureTheory.integrable_condExp.abs)
      MeasureTheory.integrable_condExp hbound
  rw [hInt] at hmono
  exact hmono

private theorem ce_condvar {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) (μ : @MeasureTheory.Measure α m₀)
    [MeasureTheory.IsFiniteMeasure μ] {g : α → ℝ}
    (hg : MeasureTheory.Integrable g μ)
    (hg2 : MeasureTheory.Integrable (fun x => g x ^ 2) μ)
    (hcg2 : MeasureTheory.Integrable
      (fun x => (MeasureTheory.condExp m μ g x) ^ 2) μ)
    (hprod : MeasureTheory.Integrable
      (fun x => MeasureTheory.condExp m μ g x * g x) μ) :
    (∀ᵐ x ∂μ, (MeasureTheory.condExp m μ g x) ^ 2 ≤
      MeasureTheory.condExp m μ (fun x => g x ^ 2) x) ∧
      (∀ᵐ x ∂μ, MeasureTheory.condExp m μ
          (fun x => (g x - MeasureTheory.condExp m μ g x) ^ 2) x =
        MeasureTheory.condExp m μ (fun x => g x ^ 2) x -
          (MeasureTheory.condExp m μ g x) ^ 2) ∧
      (∀ᵐ x ∂μ, 0 ≤ MeasureTheory.condExp m μ
          (fun x => (g x - MeasureTheory.condExp m μ g x) ^ 2) x) := by
  haveI := a_trim_sigmaFinite hm μ
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ MeasureTheory.condExp m μ
        (fun x => (g x - MeasureTheory.condExp m μ g x) ^ 2) x :=
    MeasureTheory.condExp_nonneg
      (Filter.Eventually.of_forall fun x => sq_nonneg _)
  have hfun : (fun x => (g x - MeasureTheory.condExp m μ g x) ^ 2) =
      fun x => (g x ^ 2 - 2 * (MeasureTheory.condExp m μ g x * g x)) +
        (MeasureTheory.condExp m μ g x) ^ 2 := by
    funext x; first | (simp only [Pi.add_apply, Pi.sub_apply]; ring) | ring
  have hid : ∀ᵐ x ∂μ, MeasureTheory.condExp m μ
        (fun x => (g x - MeasureTheory.condExp m μ g x) ^ 2) x =
      MeasureTheory.condExp m μ (fun x => g x ^ 2) x -
        (MeasureTheory.condExp m μ g x) ^ 2 := by
    rw [hfun]
    have hadd := MeasureTheory.condExp_add
      (μ := μ) (m := m)
      (hg2.sub (hprod.const_mul 2)) hcg2
    have hsub := MeasureTheory.condExp_sub
      (μ := μ) (m := m) hg2 (hprod.const_mul 2)
    have hpull : ∀ᵐ x ∂μ, MeasureTheory.condExp m μ
          (fun x => MeasureTheory.condExp m μ g x * g x) x =
        (MeasureTheory.condExp m μ g x) ^ 2 := by
      have h := MeasureTheory.condExp_mul_of_stronglyMeasurable_left
        (μ := μ) (m := m)
        MeasureTheory.stronglyMeasurable_condExp hprod hg
      have hfun2 : (fun x => MeasureTheory.condExp m μ g x * g x) =
          MeasureTheory.condExp m μ g * g :=
        funext fun x => rfl
      rw [hfun2]
      filter_upwards [h] with x hx
      simpa [Pi.mul_apply, sq] using hx
    have hsmul : ∀ᵐ x ∂μ, MeasureTheory.condExp m μ
          (fun x => 2 * (MeasureTheory.condExp m μ g x * g x)) x =
        2 * (MeasureTheory.condExp m μ g x) ^ 2 := by
      have h : ∀ᵐ x ∂μ, MeasureTheory.condExp m μ
            (fun x => 2 * (MeasureTheory.condExp m μ g x * g x)) x =
          2 * MeasureTheory.condExp m μ
            (fun x => MeasureTheory.condExp m μ g x * g x) x :=
        (a_smul_neg μ (2 : ℝ)).1
      filter_upwards [h, hpull] with x hx1 hx2
      rw [hx1, hx2]
    have hself : ∀ᵐ x ∂μ, MeasureTheory.condExp m μ
          (fun x => (MeasureTheory.condExp m μ g x) ^ 2) x =
        (MeasureTheory.condExp m μ g x) ^ 2 := by
      have hsm : @MeasureTheory.StronglyMeasurable α ℝ _ m
          (fun x => (MeasureTheory.condExp m μ g x) ^ 2) :=
        MeasureTheory.stronglyMeasurable_condExp.pow 2
      have h := MeasureTheory.condExp_of_stronglyMeasurable hm hsm hcg2
      rw [h]
      exact Filter.Eventually.of_forall fun x => rfl
    filter_upwards [hadd, hsub, hsmul, hself] with x hx1 hx2 hx3 hx4
    have e1 : MeasureTheory.condExp m μ
          (fun x => (g x ^ 2 -
            2 * (MeasureTheory.condExp m μ g x * g x)) +
            (MeasureTheory.condExp m μ g x) ^ 2) x =
        MeasureTheory.condExp m μ
            (fun x => g x ^ 2 -
              2 * (MeasureTheory.condExp m μ g x * g x)) x +
          MeasureTheory.condExp m μ
            (fun x => (MeasureTheory.condExp m μ g x) ^ 2) x := hx1
    have e2 : MeasureTheory.condExp m μ
          (fun x => g x ^ 2 -
            2 * (MeasureTheory.condExp m μ g x * g x)) x =
        MeasureTheory.condExp m μ (fun x => g x ^ 2) x -
          MeasureTheory.condExp m μ
            (fun x => 2 * (MeasureTheory.condExp m μ g x * g x)) x := hx2
    rw [e1, e2, hx3, hx4]
    ring
  refine ⟨?_, hid, hnonneg⟩
  filter_upwards [hid, hnonneg] with x hx1 hx2
  linarith

private theorem ce_resid {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) (μ : @MeasureTheory.Measure α m₀)
    [MeasureTheory.IsFiniteMeasure μ] {g : α → ℝ}
    (hg : MeasureTheory.Integrable g μ) :
    (∀ᵐ x ∂μ, MeasureTheory.condExp m μ
        (MeasureTheory.condExp m μ g) x =
      MeasureTheory.condExp m μ g x) ∧
      (∀ᵐ x ∂μ, MeasureTheory.condExp m μ
          (fun x => g x - MeasureTheory.condExp m μ g x) x = 0) ∧
      MeasureTheory.integral μ
          (fun x => g x - MeasureTheory.condExp m μ g x) = 0 := by
  haveI := a_trim_sigmaFinite hm μ
  have hid : ∀ᵐ x ∂μ, MeasureTheory.condExp m μ
        (MeasureTheory.condExp m μ g) x =
      MeasureTheory.condExp m μ g x := by
    have h := MeasureTheory.condExp_of_stronglyMeasurable (μ := μ)
      (f := MeasureTheory.condExp m μ g) hm
      MeasureTheory.stronglyMeasurable_condExp
      MeasureTheory.integrable_condExp
    rw [h]
    exact Filter.Eventually.of_forall fun x => rfl
  have hsub := MeasureTheory.condExp_sub (μ := μ) (m := m)
    (f := g) (g := MeasureTheory.condExp m μ g)
    hg MeasureTheory.integrable_condExp
  refine ⟨hid, ?_, ?_⟩
  · have hfun2 : (fun x => g x - MeasureTheory.condExp m μ g x) =
        g - MeasureTheory.condExp m μ g :=
      funext fun x => rfl
    rw [hfun2]
    filter_upwards [hsub, hid] with x hx1 hx2
    rw [hx1]
    simp only [Pi.sub_apply]
    rw [hx2, sub_self]
  · have hIntCE : MeasureTheory.Integrable
        (MeasureTheory.condExp m μ g) μ :=
      MeasureTheory.integrable_condExp
    rw [MeasureTheory.integral_sub hg hIntCE,
      MeasureTheory.integral_condExp hm, sub_self]

private theorem ce_pull_integral_zero {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) (μ : @MeasureTheory.Measure α m₀)
    [MeasureTheory.IsFiniteMeasure μ] {h d : α → ℝ}
    (hh : @MeasureTheory.StronglyMeasurable α ℝ _ m h)
    (hprod : MeasureTheory.Integrable (fun x => h x * d x) μ)
    (hd : MeasureTheory.Integrable d μ)
    (hce : ∀ᵐ x ∂μ, MeasureTheory.condExp m μ d x = 0) :
    MeasureTheory.integral μ (fun x => h x * d x) = 0 := by
  haveI := a_trim_sigmaFinite hm μ
  have hpull : ∀ᵐ x ∂μ, MeasureTheory.condExp m μ
        (fun x => h x * d x) x = 0 := by
    have hpull0 := MeasureTheory.condExp_mul_of_stronglyMeasurable_left
      (μ := μ) (m := m) hh hprod hd
    have hfun2 : (fun x => h x * d x) = h * d :=
      funext fun x => rfl
    rw [hfun2]
    filter_upwards [hpull0, hce] with x hx1 hx2
    simpa [Pi.mul_apply, hx2] using hx1
  have hInt : MeasureTheory.integral μ
        (MeasureTheory.condExp m μ (fun x => h x * d x)) =
      MeasureTheory.integral μ (fun x => h x * d x) :=
    MeasureTheory.integral_condExp hm
  have hzero : MeasureTheory.integral μ
        (MeasureTheory.condExp m μ (fun x => h x * d x)) = 0 := by
    rw [MeasureTheory.integral_congr_ae hpull]
    simp
  rw [hInt] at hzero
  exact hzero

private theorem e_ce_diff {m1 m2 m₀ : MeasurableSpace α}
    (h12 : m1 ≤ m2) (h20 : m2 ≤ m₀)
    (μ : @MeasureTheory.Measure α m₀)
    [MeasureTheory.IsFiniteMeasure μ] {g : α → ℝ}
    (hg : MeasureTheory.Integrable g μ) :
    (∀ᵐ x ∂μ, MeasureTheory.condExp m1 μ
        (fun x => MeasureTheory.condExp m2 μ g x -
          MeasureTheory.condExp m1 μ g x) x = 0) ∧
      (∀ᵐ x ∂μ, MeasureTheory.condExp m2 μ
          (fun x => g x - MeasureTheory.condExp m2 μ g x) x = 0) := by
  have h10 : m1 ≤ m₀ := le_trans h12 h20
  have htower : ∀ᵐ x ∂μ, MeasureTheory.condExp m1 μ
        (MeasureTheory.condExp m2 μ g) x =
      MeasureTheory.condExp m1 μ g x :=
    a_tower h12 h20 μ
  have hsub1 : ∀ᵐ x ∂μ, MeasureTheory.condExp m1 μ
        (fun x => MeasureTheory.condExp m2 μ g x -
          MeasureTheory.condExp m1 μ g x) x =
      MeasureTheory.condExp m1 μ (MeasureTheory.condExp m2 μ g) x -
        MeasureTheory.condExp m1 μ (MeasureTheory.condExp m1 μ g) x :=
    MeasureTheory.condExp_sub (μ := μ) (m := m1)
      MeasureTheory.integrable_condExp MeasureTheory.integrable_condExp
  have hid1 : ∀ᵐ x ∂μ, MeasureTheory.condExp m1 μ
        (MeasureTheory.condExp m1 μ g) x =
      MeasureTheory.condExp m1 μ g x := (ce_resid h10 μ hg).1
  constructor
  · filter_upwards [hsub1, htower, hid1] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, sub_self]
  · exact (ce_resid h20 μ hg).2.1

private theorem e_expect_diff {m1 m2 m₀ : MeasurableSpace α}
    (h12 : m1 ≤ m2) (h20 : m2 ≤ m₀)
    (μ : @MeasureTheory.Measure α m₀)
    [MeasureTheory.IsFiniteMeasure μ] {g : α → ℝ}
    (hg : MeasureTheory.Integrable g μ) :
    MeasureTheory.integral μ
        (fun x => MeasureTheory.condExp m2 μ g x -
          MeasureTheory.condExp m1 μ g x) = 0 ∧
      MeasureTheory.integral μ
          (fun x => g x - MeasureTheory.condExp m2 μ g x) = 0 := by
  have h10 : m1 ≤ m₀ := le_trans h12 h20
  haveI := a_trim_sigmaFinite h10 μ
  have hE1 : MeasureTheory.integral μ
        (MeasureTheory.condExp m1 μ g) =
      MeasureTheory.integral μ g :=
    MeasureTheory.integral_condExp h10
  haveI := a_trim_sigmaFinite h20 μ
  have hE2 : MeasureTheory.integral μ
        (MeasureTheory.condExp m2 μ g) =
      MeasureTheory.integral μ g :=
    MeasureTheory.integral_condExp h20
  constructor
  · rw [MeasureTheory.integral_sub MeasureTheory.integrable_condExp
      MeasureTheory.integrable_condExp, hE2, hE1, sub_self]
  · exact (ce_resid h20 μ hg).2.2

private theorem e_orth {m1 m2 m₀ : MeasurableSpace α}
    (h12 : m1 ≤ m2) (h20 : m2 ≤ m₀)
    (μ : @MeasureTheory.Measure α m₀)
    [MeasureTheory.IsFiniteMeasure μ] {g : α → ℝ}
    (hg : MeasureTheory.Integrable g μ)
    (hprod : MeasureTheory.Integrable
      (fun x => (MeasureTheory.condExp m2 μ g x -
          MeasureTheory.condExp m1 μ g x) *
        (g x - MeasureTheory.condExp m2 μ g x)) μ) :
    MeasureTheory.integral μ
        (fun x => (MeasureTheory.condExp m2 μ g x -
            MeasureTheory.condExp m1 μ g x) *
          (g x - MeasureTheory.condExp m2 μ g x)) = 0 := by
  have hsm : @MeasureTheory.StronglyMeasurable α ℝ _ m2
      (fun x => MeasureTheory.condExp m2 μ g x -
        MeasureTheory.condExp m1 μ g x) := by
    apply MeasureTheory.StronglyMeasurable.sub
      MeasureTheory.stronglyMeasurable_condExp
    exact MeasureTheory.stronglyMeasurable_condExp.mono h12
  have hd : MeasureTheory.Integrable
      (fun x => g x - MeasureTheory.condExp m2 μ g x) μ :=
    hg.sub MeasureTheory.integrable_condExp
  have hce : ∀ᵐ x ∂μ, MeasureTheory.condExp m2 μ
        (fun x => g x - MeasureTheory.condExp m2 μ g x) x = 0 :=
    (e_ce_diff h12 h20 μ hg).2
  exact ce_pull_integral_zero h20 μ hsm hprod hd hce

private theorem e_pythag {m1 m2 m₀ : MeasurableSpace α}
    (h12 : m1 ≤ m2) (h20 : m2 ≤ m₀)
    (μ : @MeasureTheory.Measure α m₀)
    [MeasureTheory.IsFiniteMeasure μ] {g : α → ℝ}
    (hg : MeasureTheory.Integrable g μ)
    (hc12 : MeasureTheory.Integrable
      (fun x => (MeasureTheory.condExp m1 μ g x) ^ 2) μ)
    (hc22 : MeasureTheory.Integrable
      (fun x => (MeasureTheory.condExp m2 μ g x) ^ 2) μ)
    (hg2 : MeasureTheory.Integrable (fun x => g x ^ 2) μ)
    (hd12 : MeasureTheory.Integrable
      (fun x => (MeasureTheory.condExp m2 μ g x -
        MeasureTheory.condExp m1 μ g x) ^ 2) μ)
    (hd22 : MeasureTheory.Integrable
      (fun x => (g x - MeasureTheory.condExp m2 μ g x) ^ 2) μ)
    (hcross1 : MeasureTheory.Integrable
      (fun x => MeasureTheory.condExp m1 μ g x *
        (MeasureTheory.condExp m2 μ g x -
          MeasureTheory.condExp m1 μ g x)) μ)
    (hcross2 : MeasureTheory.Integrable
      (fun x => MeasureTheory.condExp m2 μ g x *
        (g x - MeasureTheory.condExp m2 μ g x)) μ) :
    MeasureTheory.integral μ
        (fun x => (MeasureTheory.condExp m2 μ g x) ^ 2) =
      MeasureTheory.integral μ
          (fun x => (MeasureTheory.condExp m1 μ g x) ^ 2) +
        MeasureTheory.integral μ
          (fun x => (MeasureTheory.condExp m2 μ g x -
            MeasureTheory.condExp m1 μ g x) ^ 2) ∧
      MeasureTheory.integral μ (fun x => g x ^ 2) =
        MeasureTheory.integral μ
            (fun x => (MeasureTheory.condExp m2 μ g x) ^ 2) +
          MeasureTheory.integral μ
            (fun x => (g x - MeasureTheory.condExp m2 μ g x) ^ 2) := by
  have h10 : m1 ≤ m₀ := le_trans h12 h20
  have hce1 : ∀ᵐ x ∂μ, MeasureTheory.condExp m1 μ
        (fun x => MeasureTheory.condExp m2 μ g x -
          MeasureTheory.condExp m1 μ g x) x = 0 :=
    (e_ce_diff h12 h20 μ hg).1
  have hce2 : ∀ᵐ x ∂μ, MeasureTheory.condExp m2 μ
        (fun x => g x - MeasureTheory.condExp m2 μ g x) x = 0 :=
    (e_ce_diff h12 h20 μ hg).2
  have hcross1z : MeasureTheory.integral μ
        (fun x => MeasureTheory.condExp m1 μ g x *
          (MeasureTheory.condExp m2 μ g x -
            MeasureTheory.condExp m1 μ g x)) = 0 :=
    ce_pull_integral_zero h10 μ
      MeasureTheory.stronglyMeasurable_condExp hcross1
      (MeasureTheory.integrable_condExp.sub
        MeasureTheory.integrable_condExp) hce1
  have hcross2z : MeasureTheory.integral μ
        (fun x => MeasureTheory.condExp m2 μ g x *
          (g x - MeasureTheory.condExp m2 μ g x)) = 0 :=
    ce_pull_integral_zero h20 μ
      MeasureTheory.stronglyMeasurable_condExp hcross2
      (hg.sub MeasureTheory.integrable_condExp) hce2
  constructor
  · have hfun : (fun x => (MeasureTheory.condExp m2 μ g x) ^ 2) =
        ((fun x => (MeasureTheory.condExp m1 μ g x) ^ 2) +
          (fun x => 2 * (MeasureTheory.condExp m1 μ g x *
            (MeasureTheory.condExp m2 μ g x -
              MeasureTheory.condExp m1 μ g x)))) +
          (fun x => (MeasureTheory.condExp m2 μ g x -
            MeasureTheory.condExp m1 μ g x) ^ 2) := by
      funext x; first | (simp only [Pi.add_apply, Pi.sub_apply]; ring) | ring
    rw [hfun, int_add' μ
        (hc12.add (hcross1.const_mul 2)) hd12,
      int_add' μ hc12 (hcross1.const_mul 2),
      MeasureTheory.integral_const_mul, hcross1z]
    simp
  · have hfun : (fun x => g x ^ 2) =
        ((fun x => (MeasureTheory.condExp m2 μ g x) ^ 2) +
          (fun x => 2 * (MeasureTheory.condExp m2 μ g x *
            (g x - MeasureTheory.condExp m2 μ g x)))) +
          (fun x => (g x - MeasureTheory.condExp m2 μ g x) ^ 2) := by
      funext x; first | (simp only [Pi.add_apply, Pi.sub_apply]; ring) | ring
    rw [hfun, int_add' μ
        (hc22.add (hcross2.const_mul 2)) hd22,
      int_add' μ hc22 (hcross2.const_mul 2),
      MeasureTheory.integral_const_mul, hcross2z]
    simp

end E27AuxE

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelMartingaleDiffApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (m1 : {m1 : MeasurableSpace α // m1 ≤ instα}) (m2 : {m2 : MeasurableSpace α // m2 ≤ instα}), m1.1 ≤ m2.1 → ∀ {g : α → ℝ}, MeasureTheory.Integrable g ((L.law Set.univ)⁻¹ • L.law) → (∀ᵐ x ∂((L.law Set.univ)⁻¹ • L.law), (MeasureTheory.condExp m1.1 ((L.law Set.univ)⁻¹ • L.law) (fun x => (MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) g) x - (MeasureTheory.condExp m1.1 ((L.law Set.univ)⁻¹ • L.law) g) x)) x = 0) ∧ (∀ᵐ x ∂((L.law Set.univ)⁻¹ • L.law), (MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) (fun x => g x - (MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) g) x)) x = 0)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (m1 : {m1 : MeasurableSpace α // m1 ≤ instα}) (m2 : {m2 : MeasurableSpace α // m2 ≤ instα}), m1.1 ≤ m2.1 → ∀ {g : α → ℝ}, MeasureTheory.Integrable g ((L.law Set.univ)⁻¹ • L.law) → (MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => (MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) g) x - (MeasureTheory.condExp m1.1 ((L.law Set.univ)⁻¹ • L.law) g) x)) = 0 ∧ (MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => g x - (MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) g) x)) = 0) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (m1 : {m1 : MeasurableSpace α // m1 ≤ instα}) (m2 : {m2 : MeasurableSpace α // m2 ≤ instα}), m1.1 ≤ m2.1 → ∀ {g : α → ℝ}, MeasureTheory.Integrable g ((L.law Set.univ)⁻¹ • L.law) → MeasureTheory.Integrable (fun x => ((MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) g) x - (MeasureTheory.condExp m1.1 ((L.law Set.univ)⁻¹ • L.law) g) x) * (g x - (MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) g) x)) ((L.law Set.univ)⁻¹ • L.law) → (MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => ((MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) g) x - (MeasureTheory.condExp m1.1 ((L.law Set.univ)⁻¹ • L.law) g) x) * (g x - (MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) g) x))) = 0) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (m1 : {m1 : MeasurableSpace α // m1 ≤ instα}) (m2 : {m2 : MeasurableSpace α // m2 ≤ instα}), m1.1 ≤ m2.1 → ∀ {g : α → ℝ}, MeasureTheory.Integrable g ((L.law Set.univ)⁻¹ • L.law) → MeasureTheory.Integrable (fun x => ((MeasureTheory.condExp m1.1 ((L.law Set.univ)⁻¹ • L.law) g) x) ^ 2) ((L.law Set.univ)⁻¹ • L.law) → MeasureTheory.Integrable (fun x => ((MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) g) x) ^ 2) ((L.law Set.univ)⁻¹ • L.law) → MeasureTheory.Integrable (fun x => g x ^ 2) ((L.law Set.univ)⁻¹ • L.law) → MeasureTheory.Integrable (fun x => ((MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) g) x - (MeasureTheory.condExp m1.1 ((L.law Set.univ)⁻¹ • L.law) g) x) ^ 2) ((L.law Set.univ)⁻¹ • L.law) → MeasureTheory.Integrable (fun x => (g x - (MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) g) x) ^ 2) ((L.law Set.univ)⁻¹ • L.law) → MeasureTheory.Integrable (fun x => (MeasureTheory.condExp m1.1 ((L.law Set.univ)⁻¹ • L.law) g) x * ((MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) g) x - (MeasureTheory.condExp m1.1 ((L.law Set.univ)⁻¹ • L.law) g) x)) ((L.law Set.univ)⁻¹ • L.law) → MeasureTheory.Integrable (fun x => (MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) g) x * (g x - (MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) g) x)) ((L.law Set.univ)⁻¹ • L.law) → (MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => ((MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) g) x) ^ 2)) = (MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => ((MeasureTheory.condExp m1.1 ((L.law Set.univ)⁻¹ • L.law) g) x) ^ 2)) + (MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => ((MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) g) x - (MeasureTheory.condExp m1.1 ((L.law Set.univ)⁻¹ • L.law) g) x) ^ 2)) ∧ (MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => g x ^ 2)) = (MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => ((MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) g) x) ^ 2)) + (MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => (g x - (MeasureTheory.condExp m2.1 ((L.law Set.univ)⁻¹ • L.law) g) x) ^ 2))))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L m1 m2 h12 g hg
    haveI := E27AuxE.a_prob_finite L
    exact E27AuxE.e_ce_diff h12 m2.2 (E27AuxE.probL L) hg
  · intro L m1 m2 h12 g hg
    haveI := E27AuxE.a_prob_finite L
    exact E27AuxE.e_expect_diff h12 m2.2 (E27AuxE.probL L) hg
  · intro L m1 m2 h12 g hg hprod
    haveI := E27AuxE.a_prob_finite L
    exact E27AuxE.e_orth h12 m2.2 (E27AuxE.probL L) hg hprod
  · intro L m1 m2 h12 g hg hc12 hc22 hg2 hd12 hd22 hcross1 hcross2
    haveI := E27AuxE.a_prob_finite L
    exact E27AuxE.e_pythag h12 m2.2 (E27AuxE.probL L) hg hc12 hc22 hg2
      hd12 hd22 hcross1 hcross2
