import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open scoped Classical

namespace E15AuxA
open Conjectures.Bsd.RadcomMegaC07C08

variable {R : Type*} [Ring R] [MetricSpace R] {α : Type*}
  [MeasurableSpace α] [MeasurableSingletonClass α]

private theorem event_empty' (L : Label R α) : L.event ∅ = 0 := by
  simpa using L.event_compl MeasurableSet.univ

private theorem event_idem' (L : Label R α) (s : Set α) :
    IsIdempotentElem (L.event s) := by
  show L.event s * L.event s = L.event s
  by_cases hs : MeasurableSet s
  · rw [← L.event_inter hs hs, Set.inter_self]
  · rw [L.event_nonmeas hs, mul_zero]

private theorem event_commute' (L : Label R α) (s t : Set α) :
    Commute (L.event s) (L.event t) := by
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · unfold Commute SemiconjBy
      rw [← L.event_inter hs ht, ← L.event_inter ht hs, Set.inter_comm]
    · rw [L.event_nonmeas ht]; exact Commute.zero_right _
  · rw [L.event_nonmeas hs]; exact Commute.zero_left _

private theorem event_union' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s ∪ t) = L.event s + L.event t - L.event s * L.event t := by
  rw [← compl_compl (s ∪ t), Set.compl_union,
    L.event_compl (hs.compl.inter ht.compl),
    L.event_inter hs.compl ht.compl, L.event_compl hs, L.event_compl ht,
    sub_mul, one_mul, mul_sub, mul_one]
  abel

private theorem event_ortho' (L : Label R α) {s t : Set α}
    (h : Disjoint s t) : L.event s * L.event t = 0 := by
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · rw [← L.event_inter hs ht, h.inter_eq, event_empty']
    · rw [L.event_nonmeas ht, mul_zero]
  · rw [L.event_nonmeas hs, zero_mul]

private theorem event_union_disjoint' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (h : Disjoint s t) :
    L.event (s ∪ t) = L.event s + L.event t := by
  rw [event_union' L hs ht, event_ortho' L h, sub_zero]

private theorem event_finset' (L : Label R α) (s : Finset α) :
    L.event s = ∑ i ∈ s, L.event {i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [event_empty']
  | insert i s hi ih =>
    rw [Finset.coe_insert, ← Set.singleton_union,
      event_union_disjoint' L (measurableSet_singleton i) s.measurableSet
        (by simpa [hi]),
      Finset.sum_insert hi, ih]

private theorem event_sdiff' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s \ t) = L.event s - L.event s * L.event t := by
  rw [Set.diff_eq, L.event_inter hs ht.compl, L.event_compl ht,
    mul_sub, mul_one]

private theorem event_symm' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event ((s \ t) ∪ (t \ s)) =
      L.event s + L.event t - 2 * (L.event s * L.event t) := by
  have hd : Disjoint (s \ t) (t \ s) := by
    rw [Set.disjoint_left]
    rintro x ⟨hxs, hxt⟩ ⟨hxt2, -⟩
    exact hxt hxt2
  rw [event_union_disjoint' L (hs.diff ht) (ht.diff hs) hd,
    event_sdiff' L hs ht, event_sdiff' L ht hs,
    (event_commute' L t s).eq, two_mul]
  abel

private theorem event_add_compl' (L : Label R α) {s : Set α}
    (hs : MeasurableSet s) : L.event s + L.event sᶜ = 1 := by
  rw [L.event_compl hs]; abel

private theorem compl_mul_event' (L : Label R α) (s : Set α) :
    (1 - L.event s) * L.event s = 0 := by
  rw [sub_mul, one_mul, event_idem' L s, sub_self]

private theorem subset_mul' (L : Label R α) {s t : Set α} (h : s ⊆ t)
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event s * L.event t = L.event s := by
  rw [← L.event_inter hs ht, Set.inter_eq_left.mpr h]

private theorem subset_mul_right' (L : Label R α) {s t : Set α} (h : s ⊆ t)
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event t * L.event s = L.event s := by
  rw [(event_commute' L t s).eq, subset_mul' L h hs ht]

private theorem event_eq_one_iff' (L : Label R α) {s : Set α}
    (hs : MeasurableSet s) : L.event s = 1 ↔ L.event sᶜ = 0 := by
  rw [L.event_compl hs]
  constructor
  · intro h; rw [h, sub_self]
  · intro h; exact (sub_eq_zero.mp h).symm

private theorem event_union_add_inter' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s ∪ t) + L.event (s ∩ t) = L.event s + L.event t := by
  rw [event_union' L hs ht, L.event_inter hs ht]; abel

private theorem event_sdiff_add_inter' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s \ t) + L.event (s ∩ t) = L.event s := by
  rw [event_sdiff' L hs ht, L.event_inter hs ht]; abel

private theorem event_union_eq_of_subset' (L : Label R α) {s t : Set α}
    (h : s ⊆ t) : L.event (s ∪ t) = L.event t := by
  rw [Set.union_eq_right.mpr h]

private theorem event_eq_zero_of_subset' (L : Label R α) {s t : Set α}
    (h : s ⊆ t) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h0 : L.event t = 0) : L.event s = 0 := by
  have := subset_mul' L h hs ht
  rw [h0, mul_zero] at this
  exact this.symm

private theorem event_pair' (L : Label R α) {a b : α} (h : a ≠ b) :
    L.event ({a, b} : Set α) = L.event {a} + L.event {b} := by
  rw [Set.insert_eq,
    event_union_disjoint' L (measurableSet_singleton a)
      (measurableSet_singleton b)
      (by rw [Set.disjoint_singleton_left]; simpa using h)]

private theorem rr_nonneg'' (x : R) : 0 ≤ rr x := dist_nonneg

private theorem law_univ'' (L : Label R α) :
    L.law Set.univ = ENNReal.ofReal (rr (1 : R)) := by
  rw [L.law_apply MeasurableSet.univ, L.event_univ]

private theorem law_ne_top'' (L : Label R α) (s : Set α) : L.law s ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (MeasureTheory.measure_mono (Set.subset_univ s))
  rw [law_univ'']
  exact ENNReal.ofReal_lt_top.ne

private theorem law_real'' (L : Label R α) {s : Set α}
    (hs : MeasurableSet s) : (L.law s).toReal = rr (L.event s) := by
  rw [L.law_apply hs]
  exact ENNReal.toReal_ofReal (rr_nonneg'' _)

private theorem law_union_add_inter'' (L : Label R α) {t : Set α}
    (s : Set α) (ht : MeasurableSet t) :
    L.law (s ∪ t) + L.law (s ∩ t) = L.law s + L.law t :=
  MeasureTheory.measure_union_add_inter (μ := L.law) s ht

private theorem law_sdiff_add_inter'' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.law (s \ t) + L.law (s ∩ t) = L.law s := by
  have hd : Disjoint (s \ t) (s ∩ t) := by
    rw [Set.disjoint_left]
    rintro x ⟨-, hxt⟩ ⟨-, hxt2⟩
    exact hxt hxt2
  rw [← MeasureTheory.measure_union hd (hs.inter ht), Set.sdiff_union_inter]

private theorem event_inter_union_distrib' (L : Label R α) {s t u : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : MeasurableSet u) :
    L.event (s ∩ (t ∪ u)) =
      L.event (s ∩ t) + L.event (s ∩ u) - L.event (s ∩ (t ∩ u)) := by
  have hset : (s ∩ t) ∩ (s ∩ u) = s ∩ (t ∩ u) := by
    ext x
    simp only [Set.mem_inter_iff]
    tauto
  rw [Set.inter_union_distrib_left,
    event_union' L (hs.inter ht) (hs.inter hu),
    ← L.event_inter (hs.inter ht) (hs.inter hu), hset]

private theorem event_union_inter_distrib' (L : Label R α) {s t u : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : MeasurableSet u) :
    L.event (s ∪ (t ∩ u)) = L.event (s ∪ t) * L.event (s ∪ u) := by
  rw [Set.union_inter_distrib_left,
    L.event_inter (hs.union ht) (hs.union hu)]

private theorem event_absorption' (L : Label R α) (s t : Set α) :
    L.event (s ∩ (s ∪ t)) = L.event s ∧
      L.event (s ∪ (s ∩ t)) = L.event s := by
  constructor <;> apply congrArg L.event <;> ext x <;>
    simp only [Set.mem_inter_iff, Set.mem_union] <;> tauto

private theorem event_compl_union_inter' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s ∪ t)ᶜ = (1 - L.event s) * (1 - L.event t) ∧
      L.event (s ∩ t)ᶜ = 1 - L.event s * L.event t := by
  constructor
  · rw [Set.compl_union, L.event_inter hs.compl ht.compl,
      L.event_compl hs, L.event_compl ht]
  · rw [L.event_compl (hs.inter ht), L.event_inter hs ht]

private theorem event_sdiff_union' (L : Label R α) {s t u : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : MeasurableSet u) :
    L.event (s \ (t ∪ u)) = L.event s - L.event (s ∩ (t ∪ u)) := by
  rw [event_sdiff' L hs (ht.union hu),
    ← L.event_inter hs (ht.union hu)]

private theorem event_sdiff_sdiff' (L : Label R α) (s t u : Set α) :
    L.event ((s \ t) \ u) = L.event (s \ (t ∪ u)) := by
  apply congrArg L.event
  ext x
  simp only [Set.mem_diff, Set.mem_union]
  tauto

private theorem law_triple_union_real' (L : Label R α) {s t u : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : MeasurableSet u) :
    (L.law (s ∪ t ∪ u)).toReal + (L.law (s ∩ t)).toReal +
        (L.law (s ∩ u)).toReal + (L.law (t ∩ u)).toReal =
      (L.law s).toReal + (L.law t).toReal + (L.law u).toReal +
        (L.law (s ∩ t ∩ u)).toReal := by
  have h1 := law_union_add_inter'' L (s ∪ t) hu
  have h2 := law_union_add_inter'' L s ht
  have hset1 : (s ∪ t) ∩ u = (s ∩ u) ∪ (t ∩ u) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union]
    tauto
  have hset2 : (s ∩ u) ∩ (t ∩ u) = s ∩ t ∩ u := by
    ext x
    simp only [Set.mem_inter_iff]
    tauto
  have h3 := law_union_add_inter'' L (s ∩ u) (ht.inter hu)
  rw [hset2] at h3
  have h1' : (L.law (s ∪ t ∪ u)).toReal + (L.law ((s ∪ t) ∩ u)).toReal =
      (L.law (s ∪ t)).toReal + (L.law u).toReal := by
    rw [← ENNReal.toReal_add (law_ne_top'' L _) (law_ne_top'' L _),
      ← ENNReal.toReal_add (law_ne_top'' L _) (law_ne_top'' L _), h1]
  have h2' : (L.law (s ∪ t)).toReal + (L.law (s ∩ t)).toReal =
      (L.law s).toReal + (L.law t).toReal := by
    rw [← ENNReal.toReal_add (law_ne_top'' L _) (law_ne_top'' L _),
      ← ENNReal.toReal_add (law_ne_top'' L _) (law_ne_top'' L _), h2]
  have h3' : (L.law ((s ∩ u) ∪ (t ∩ u))).toReal +
        (L.law (s ∩ t ∩ u)).toReal =
      (L.law (s ∩ u)).toReal + (L.law (t ∩ u)).toReal := by
    rw [← ENNReal.toReal_add (law_ne_top'' L _) (law_ne_top'' L _),
      ← ENNReal.toReal_add (law_ne_top'' L _) (law_ne_top'' L _), h3]
  rw [hset1] at h1'
  linarith

private theorem law_triple_union_le' (L : Label R α) (s t u : Set α) :
    L.law (s ∪ t ∪ u) ≤ L.law s + L.law t + L.law u :=
  le_trans (MeasureTheory.measure_union_le _ _)
    (add_le_add (MeasureTheory.measure_union_le s t) le_rfl)

private theorem event_triple_inter' (L : Label R α) {s t u : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : MeasurableSet u) :
    L.event (s ∩ t ∩ u) = L.event s * L.event t * L.event u := by
  rw [L.event_inter (hs.inter ht) hu, L.event_inter hs ht]

private theorem event_inter_sdiff' (L : Label R α) {s t u : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : MeasurableSet u) :
    L.event ((s ∩ t) \ u) =
      L.event s * L.event t - L.event s * L.event t * L.event u := by
  rw [event_sdiff' L (hs.inter ht) hu, L.event_inter hs ht]

private theorem event_compl_sdiff' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s \ t)ᶜ = 1 - L.event s + L.event s * L.event t := by
  rw [L.event_compl (hs.diff ht), event_sdiff' L hs ht]
  abel

private theorem law_sdiff_union_real' (L : Label R α) {s t u : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : MeasurableSet u) :
    (L.law (s \ (t ∪ u))).toReal =
      (L.law s).toReal - (L.law (s ∩ (t ∪ u))).toReal := by
  have h := law_sdiff_add_inter'' L hs (ht.union hu)
  have h' : (L.law (s \ (t ∪ u))).toReal +
        (L.law (s ∩ (t ∪ u))).toReal = (L.law s).toReal := by
    rw [← ENNReal.toReal_add (law_ne_top'' L _) (law_ne_top'' L _), h]
  linarith

private theorem rr_event_inter_union_le' (L : Label R α) {s t u : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : MeasurableSet u) :
    rr (L.event (s ∩ (t ∪ u))) ≤ rr (L.event s) := by
  rw [← law_real'' L (hs.inter (ht.union hu)), ← law_real'' L hs]
  exact ENNReal.toReal_mono (law_ne_top'' L s)
    (MeasureTheory.measure_mono Set.inter_subset_left)



private theorem law_mono'' (L : Label R α) {s t : Set α} (h : s ⊆ t) :
    L.law s ≤ L.law t :=
  MeasureTheory.measure_mono h

private theorem law_union_le'' (L : Label R α) (s t : Set α) :
    L.law (s ∪ t) ≤ L.law s + L.law t :=
  MeasureTheory.measure_union_le s t

private theorem prob_apply'' (L : Label R α) (s : Set α) :
    ((L.law Set.univ)⁻¹ • L.law) s = L.law s / L.law Set.univ := by
  rw [MeasureTheory.Measure.smul_apply, smul_eq_mul, mul_comm,
    div_eq_mul_inv]

private theorem prob_real'' (L : Label R α) (s : Set α) :
    (((L.law Set.univ)⁻¹ • L.law) s).toReal =
      (L.law s).toReal / rr (1 : R) := by
  rw [prob_apply'', ENNReal.toReal_div, law_univ'',
    ENNReal.toReal_ofReal (rr_nonneg'' 1)]

private theorem symm_subset_union (s t : Set α) :
    (s \ t) ∪ (t \ s) ⊆ s ∪ t := by
  intro x hx
  rcases hx with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

private theorem event_symm_alt' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event ((s \ t) ∪ (t \ s)) =
      L.event s * (1 - L.event t) + (1 - L.event s) * L.event t := by
  rw [event_symm' L hs ht]
  simp only [mul_sub, sub_mul, mul_one, one_mul, two_mul]
  abel

private theorem biInter_finset_insert {ι : Type*} (a : ι) (u : Finset ι)
    (t : ι → Set α) :
    (⋂ i ∈ insert a u, t i) = t a ∩ ⋂ i ∈ u, t i := by
  ext x
  simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff]
  constructor
  · intro hx
    exact ⟨hx a (Or.inl rfl), fun i hi => hx i (Or.inr hi)⟩
  · rintro ⟨hxa, hx⟩ i (rfl | hi)
    · exact hxa
    · exact hx i hi

private theorem biUnion_finset_insert {ι : Type*} (a : ι) (u : Finset ι)
    (t : ι → Set α) :
    (⋃ i ∈ insert a u, t i) = t a ∪ ⋃ i ∈ u, t i := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
  constructor
  · rintro ⟨i, rfl | hi, hxi⟩
    · exact Or.inl hxi
    · exact Or.inr ⟨i, hi, hxi⟩
  · rintro (hxa | ⟨i, hi, hxi⟩)
    · exact ⟨a, Or.inl rfl, hxa⟩
    · exact ⟨i, Or.inr hi, hxi⟩

private theorem measurable_biInter_finset {ι : Type*} (u : Finset ι)
    (t : ι → Set α) (hm : ∀ i ∈ u, MeasurableSet (t i)) :
    MeasurableSet (⋂ i ∈ u, t i) := by
  revert hm
  induction u using Finset.induction_on with
  | empty => intro _; simp
  | insert a u ha ih =>
    intro hm
    rw [biInter_finset_insert a u t]
    exact (hm a (Finset.mem_insert_self a u)).inter
      (ih (fun i hi => hm i (Finset.mem_insert_of_mem hi)))

private theorem measurable_biUnion_finset {ι : Type*} (u : Finset ι)
    (t : ι → Set α) (hm : ∀ i ∈ u, MeasurableSet (t i)) :
    MeasurableSet (⋃ i ∈ u, t i) := by
  revert hm
  induction u using Finset.induction_on with
  | empty => intro _; simp
  | insert a u ha ih =>
    intro hm
    rw [biUnion_finset_insert a u t]
    exact (hm a (Finset.mem_insert_self a u)).union
      (ih (fun i hi => hm i (Finset.mem_insert_of_mem hi)))

private theorem event_finset_inter' {R' : Type*} [CommRing R'] [MetricSpace R'] (L : Label R' α) {ι : Type*}
    (u : Finset ι) (t : ι → Set α) (hm : ∀ i ∈ u, MeasurableSet (t i)) :
    L.event (⋂ i ∈ u, t i) = ∏ i ∈ u, L.event (t i) := by
  revert hm
  induction u using Finset.induction_on with
  | empty => intro _; simp [L.event_univ]
  | insert a u ha ih =>
    intro hm
    rw [biInter_finset_insert a u t,
      L.event_inter (hm a (Finset.mem_insert_self a u))
        (measurable_biInter_finset u t
          (fun i hi => hm i (Finset.mem_insert_of_mem hi))),
      Finset.prod_insert ha,
      ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))]

private theorem event_finset_union' {R' : Type*} [CommRing R'] [MetricSpace R'] (L : Label R' α) {ι : Type*}
    (u : Finset ι) (t : ι → Set α) (hm : ∀ i ∈ u, MeasurableSet (t i)) :
    L.event (⋃ i ∈ u, t i) = 1 - ∏ i ∈ u, (1 - L.event (t i)) := by
  have hcompl : (⋃ i ∈ u, t i)ᶜ = ⋂ i ∈ u, (t i)ᶜ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_iInter,
      not_exists, not_and]
  rw [← compl_compl (⋃ i ∈ u, t i),
    L.event_compl (measurable_biUnion_finset u t hm).compl, hcompl,
    event_finset_inter' L u (fun i => (t i)ᶜ)
      (fun i hi => (hm i hi).compl)]
  congr 1
  exact Finset.prod_congr rfl (fun i hi => L.event_compl (hm i hi))

private theorem law_finset_union_le' (L : Label R α) {ι : Type*}
    (u : Finset ι) (t : ι → Set α) :
    L.law (⋃ i ∈ u, t i) ≤ ∑ i ∈ u, L.law (t i) := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [biUnion_finset_insert a u t, Finset.sum_insert ha]
    exact le_trans (MeasureTheory.measure_union_le _ _)
      (add_le_add le_rfl ih)

private theorem prob_finset_union_le' (L : Label R α) {ι : Type*}
    (u : Finset ι) (t : ι → Set α) :
    ((L.law Set.univ)⁻¹ • L.law) (⋃ i ∈ u, t i) ≤
      ∑ i ∈ u, ((L.law Set.univ)⁻¹ • L.law) (t i) := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [biUnion_finset_insert a u t, Finset.sum_insert ha]
    exact le_trans (MeasureTheory.measure_union_le _ _)
      (add_le_add le_rfl ih)

private theorem rr_finset_union_le' (L : Label R α) {ι : Type*}
    (u : Finset ι) (t : ι → Set α) (hm : ∀ i ∈ u, MeasurableSet (t i)) :
    rr (L.event (⋃ i ∈ u, t i)) ≤ ∑ i ∈ u, rr (L.event (t i)) := by
  have h2 : (L.law (⋃ i ∈ u, t i)).toReal ≤
      (∑ i ∈ u, L.law (t i)).toReal :=
    ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr (fun i _ => law_ne_top'' L (t i)))
      (law_finset_union_le' L u t)
  rw [ENNReal.toReal_sum (fun i _ => law_ne_top'' L (t i))] at h2
  have heq : (∑ i ∈ u, (L.law (t i)).toReal) =
      ∑ i ∈ u, rr (L.event (t i)) :=
    Finset.sum_congr rfl (fun i hi => law_real'' L (hm i hi))
  rw [heq] at h2
  rwa [law_real'' L (measurable_biUnion_finset u t hm)] at h2

private theorem law_sdiff_toReal' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (L.law (s \ t)).toReal =
      (L.law s).toReal - (L.law (s ∩ t)).toReal := by
  have h := law_sdiff_add_inter'' L hs ht
  have h2 : (L.law (s \ t)).toReal + (L.law (s ∩ t)).toReal =
      (L.law s).toReal := by
    rw [← ENNReal.toReal_add (law_ne_top'' L _) (law_ne_top'' L _), h]
  linarith

private theorem law_symm_toReal' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (L.law ((s \ t) ∪ (t \ s))).toReal =
      (L.law s).toReal + (L.law t).toReal -
        2 * (L.law (s ∩ t)).toReal := by
  have hd : Disjoint (s \ t) (t \ s) := by
    rw [Set.disjoint_left]
    rintro x ⟨-, hxt⟩ ⟨hxt2, -⟩
    exact hxt hxt2
  have hunion : L.law ((s \ t) ∪ (t \ s)) =
      L.law (s \ t) + L.law (t \ s) :=
    MeasureTheory.measure_union hd (ht.diff hs)
  have h2 := law_sdiff_toReal' L ht hs
  rw [Set.inter_comm t s] at h2
  rw [hunion, ENNReal.toReal_add (law_ne_top'' L _) (law_ne_top'' L _),
    law_sdiff_toReal' L hs ht, h2]
  ring

private theorem prob_symm_toReal' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (((L.law Set.univ)⁻¹ • L.law) ((s \ t) ∪ (t \ s))).toReal =
      (((L.law Set.univ)⁻¹ • L.law) s).toReal +
        (((L.law Set.univ)⁻¹ • L.law) t).toReal -
        2 * (((L.law Set.univ)⁻¹ • L.law) (s ∩ t)).toReal := by
  rw [prob_real'', prob_real'', prob_real'', prob_real'',
    law_symm_toReal' L hs ht]
  ring

private theorem law_symm_le' (L : Label R α) (s t : Set α) :
    L.law ((s \ t) ∪ (t \ s)) ≤ L.law s + L.law t :=
  le_trans (law_mono'' L (symm_subset_union s t)) (law_union_le'' L s t)

private theorem prob_symm_le' (L : Label R α) (s t : Set α) :
    ((L.law Set.univ)⁻¹ • L.law) ((s \ t) ∪ (t \ s)) ≤
      ((L.law Set.univ)⁻¹ • L.law) s + ((L.law Set.univ)⁻¹ • L.law) t :=
  le_trans (MeasureTheory.measure_mono (symm_subset_union s t))
    (MeasureTheory.measure_union_le s t)

private theorem rr_symm_le' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    rr (L.event ((s \ t) ∪ (t \ s))) ≤
      rr (L.event s) + rr (L.event t) := by
  have h2 : (L.law ((s \ t) ∪ (t \ s))).toReal ≤
      (L.law s).toReal + (L.law t).toReal := by
    rw [← ENNReal.toReal_add (law_ne_top'' L s) (law_ne_top'' L t)]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨law_ne_top'' L s, law_ne_top'' L t⟩)
      (law_symm_le' L s t)
  rwa [law_real'' L ((hs.diff ht).union (ht.diff hs)),
    law_real'' L hs, law_real'' L ht] at h2

private theorem disjoint_biUnion_finset {ι : Type*} {a : ι} {u : Finset ι}
    {t : ι → Set α} (ha : a ∉ u)
    (hd : ∀ i ∈ insert a u, ∀ j ∈ insert a u, i ≠ j → Disjoint (t i) (t j)) :
    Disjoint (t a) (⋃ i ∈ u, t i) := by
  rw [Set.disjoint_left]
  intro x hxa hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨i, hi, hxi⟩ := hx
  have hai : a ≠ i := fun h => ha (h.symm ▸ hi)
  exact (Set.disjoint_left.mp
    (hd a (Finset.mem_insert_self a u) i (Finset.mem_insert_of_mem hi)
      hai)) hxa hxi

private theorem event_finset_union_disjoint' (L : Label R α) {ι : Type*}
    (u : Finset ι) (t : ι → Set α) (hm : ∀ i ∈ u, MeasurableSet (t i))
    (hd : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → Disjoint (t i) (t j)) :
    L.event (⋃ i ∈ u, t i) = ∑ i ∈ u, L.event (t i) := by
  revert hm hd
  induction u using Finset.induction_on with
  | empty => intro _ _; simp [event_empty']
  | insert a u ha ih =>
    intro hm hd
    rw [biUnion_finset_insert a u t,
      event_union_disjoint' L (hm a (Finset.mem_insert_self a u))
        (measurable_biUnion_finset u t
          (fun i hi => hm i (Finset.mem_insert_of_mem hi)))
        (disjoint_biUnion_finset ha hd),
      Finset.sum_insert ha,
      ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij =>
          hd i (Finset.mem_insert_of_mem hi) j
            (Finset.mem_insert_of_mem hj) hij)]

private theorem law_finset_union_disjoint' (L : Label R α) {ι : Type*}
    (u : Finset ι) (t : ι → Set α) (hm : ∀ i ∈ u, MeasurableSet (t i))
    (hd : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → Disjoint (t i) (t j)) :
    L.law (⋃ i ∈ u, t i) = ∑ i ∈ u, L.law (t i) := by
  revert hm hd
  induction u using Finset.induction_on with
  | empty => intro _ _; simp
  | insert a u ha ih =>
    intro hm hd
    rw [biUnion_finset_insert a u t,
      MeasureTheory.measure_union (disjoint_biUnion_finset ha hd)
        (measurable_biUnion_finset u t
          (fun i hi => hm i (Finset.mem_insert_of_mem hi))),
      Finset.sum_insert ha,
      ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij =>
          hd i (Finset.mem_insert_of_mem hi) j
            (Finset.mem_insert_of_mem hj) hij)]

private theorem prob_finset_union_disjoint' (L : Label R α) {ι : Type*}
    (u : Finset ι) (t : ι → Set α) (hm : ∀ i ∈ u, MeasurableSet (t i))
    (hd : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → Disjoint (t i) (t j)) :
    ((L.law Set.univ)⁻¹ • L.law) (⋃ i ∈ u, t i) =
      ∑ i ∈ u, ((L.law Set.univ)⁻¹ • L.law) (t i) := by
  revert hm hd
  induction u using Finset.induction_on with
  | empty => intro _ _; simp
  | insert a u ha ih =>
    intro hm hd
    rw [biUnion_finset_insert a u t,
      MeasureTheory.measure_union (disjoint_biUnion_finset ha hd)
        (measurable_biUnion_finset u t
          (fun i hi => hm i (Finset.mem_insert_of_mem hi))),
      Finset.sum_insert ha,
      ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij =>
          hd i (Finset.mem_insert_of_mem hi) j
            (Finset.mem_insert_of_mem hj) hij)]


end E15AuxA

theorem Conjectures.Bsd.ClosureLabelSymmdiffFinsetApi : (((∀ {R : Type} [Ring R] [MetricSpace R] {α ι : Type} [MeasurableSpace α] [MeasurableSingletonClass α], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → L.event ((s \ t) ∪ (t \ s)) = L.event s + L.event t - 2 * (L.event s * L.event t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → L.event ((s \ t) ∪ (t \ s)) = L.event s * (1 - L.event t) + (1 - L.event s) * L.event t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (u : Finset ι) (t : ι → Set α), L.law (⋃ i ∈ u, t i) ≤ ∑ i ∈ u, L.law (t i)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (u : Finset ι) (t : ι → Set α), ((L.law Set.univ)⁻¹ • L.law) (⋃ i ∈ u, t i) ≤ ∑ i ∈ u, ((L.law Set.univ)⁻¹ • L.law) (t i)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (u : Finset ι) (t : ι → Set α), (∀ i ∈ u, MeasurableSet (t i)) → Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (⋃ i ∈ u, t i)) ≤ ∑ i ∈ u, Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (t i))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → (L.law ((s \ t) ∪ (t \ s))).toReal = (L.law s).toReal + (L.law t).toReal - 2 * (L.law (s ∩ t)).toReal) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → (((L.law Set.univ)⁻¹ • L.law) ((s \ t) ∪ (t \ s))).toReal = (((L.law Set.univ)⁻¹ • L.law) s).toReal + (((L.law Set.univ)⁻¹ • L.law) t).toReal - 2 * (((L.law Set.univ)⁻¹ • L.law) (s ∩ t)).toReal) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s t : Set α), L.law ((s \ t) ∪ (t \ s)) ≤ L.law s + L.law t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s t : Set α), ((L.law Set.univ)⁻¹ • L.law) ((s \ t) ∪ (t \ s)) ≤ ((L.law Set.univ)⁻¹ • L.law) s + ((L.law Set.univ)⁻¹ • L.law) t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → Conjectures.Bsd.RadcomMegaC07C08.rr (L.event ((s \ t) ∪ (t \ s))) ≤ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s) + Conjectures.Bsd.RadcomMegaC07C08.rr (L.event t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (u : Finset ι) (t : ι → Set α), (∀ i ∈ u, MeasurableSet (t i)) → (∀ i ∈ u, ∀ j ∈ u, i ≠ j → Disjoint (t i) (t j)) → L.event (⋃ i ∈ u, t i) = ∑ i ∈ u, L.event (t i)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (u : Finset ι) (t : ι → Set α), (∀ i ∈ u, MeasurableSet (t i)) → (∀ i ∈ u, ∀ j ∈ u, i ≠ j → Disjoint (t i) (t j)) → L.law (⋃ i ∈ u, t i) = ∑ i ∈ u, L.law (t i)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (u : Finset ι) (t : ι → Set α), (∀ i ∈ u, MeasurableSet (t i)) → (∀ i ∈ u, ∀ j ∈ u, i ≠ j → Disjoint (t i) (t j)) → ((L.law Set.univ)⁻¹ • L.law) (⋃ i ∈ u, t i) = ∑ i ∈ u, ((L.law Set.univ)⁻¹ • L.law) (t i))) ∧ (∀ {R : Type} [CommRing R] [MetricSpace R] {α ι : Type} [MeasurableSpace α] [MeasurableSingletonClass α], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (u : Finset ι) (t : ι → Set α), (∀ i ∈ u, MeasurableSet (t i)) → L.event (⋂ i ∈ u, t i) = ∏ i ∈ u, L.event (t i)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (u : Finset ι) (t : ι → Set α), (∀ i ∈ u, MeasurableSet (t i)) → L.event (⋃ i ∈ u, t i) = 1 - ∏ i ∈ u, (1 - L.event (t i)))))) := by
  refine ⟨?_, ?_⟩
  · intro R _ _ α ι _ _
    refine ⟨(by intro L s t hs ht; exact E15AuxA.event_symm' L hs ht),
      (by intro L s t hs ht; exact E15AuxA.event_symm_alt' L hs ht),
      (by intro L u t; exact E15AuxA.law_finset_union_le' L u t),
      (by intro L u t; exact E15AuxA.prob_finset_union_le' L u t),
      (by intro L u t hm; exact E15AuxA.rr_finset_union_le' L u t hm),
      (by intro L s t hs ht; exact E15AuxA.law_symm_toReal' L hs ht),
      (by intro L s t hs ht; exact E15AuxA.prob_symm_toReal' L hs ht),
      (by intro L s t; exact E15AuxA.law_symm_le' L s t),
      (by intro L s t; exact E15AuxA.prob_symm_le' L s t),
      (by intro L s t hs ht; exact E15AuxA.rr_symm_le' L hs ht),
      (by intro L u t hm hd; exact E15AuxA.event_finset_union_disjoint' L u t hm hd),
      (by intro L u t hm hd; exact E15AuxA.law_finset_union_disjoint' L u t hm hd),
      (by intro L u t hm hd; exact E15AuxA.prob_finset_union_disjoint' L u t hm hd)⟩
  · intro R _ _ α ι _ _
    refine ⟨(by intro L u t hm; exact E15AuxA.event_finset_inter' L u t hm),
      (by intro L u t hm; exact E15AuxA.event_finset_union' L u t hm)⟩
