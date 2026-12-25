import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open scoped Classical

namespace E13AuxD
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


end E13AuxD

theorem Conjectures.Bsd.ClosureLabelEventThreeSetApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t u : Set α}, MeasurableSet s → MeasurableSet t → MeasurableSet u → L.event (s ∩ (t ∪ u)) = L.event (s ∩ t) + L.event (s ∩ u) - L.event (s ∩ (t ∩ u))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t u : Set α}, MeasurableSet s → MeasurableSet t → MeasurableSet u → L.event (s ∪ (t ∩ u)) = L.event (s ∪ t) * L.event (s ∪ u)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s t : Set α), L.event (s ∩ (s ∪ t)) = L.event s ∧ L.event (s ∪ (s ∩ t)) = L.event s) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → L.event (s ∪ t)ᶜ = (1 - L.event s) * (1 - L.event t) ∧ L.event (s ∩ t)ᶜ = 1 - L.event s * L.event t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t u : Set α}, MeasurableSet s → MeasurableSet t → MeasurableSet u → L.event (s \ (t ∪ u)) = L.event s - L.event (s ∩ (t ∪ u))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s t u : Set α), L.event ((s \ t) \ u) = L.event (s \ (t ∪ u))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t u : Set α}, MeasurableSet s → MeasurableSet t → MeasurableSet u → (L.law (s ∪ t ∪ u)).toReal + (L.law (s ∩ t)).toReal + (L.law (s ∩ u)).toReal + (L.law (t ∩ u)).toReal = (L.law s).toReal + (L.law t).toReal + (L.law u).toReal + (L.law (s ∩ t ∩ u)).toReal) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s t u : Set α), L.law (s ∪ t ∪ u) ≤ L.law s + L.law t + L.law u) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t u : Set α}, MeasurableSet s → MeasurableSet t → MeasurableSet u → L.event (s ∩ t ∩ u) = L.event s * L.event t * L.event u) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t u : Set α}, MeasurableSet s → MeasurableSet t → MeasurableSet u → L.event ((s ∩ t) \ u) = L.event s * L.event t - L.event s * L.event t * L.event u) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → L.event (s \ t)ᶜ = 1 - L.event s + L.event s * L.event t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t u : Set α}, MeasurableSet s → MeasurableSet t → MeasurableSet u → (L.law (s \ (t ∪ u))).toReal = (L.law s).toReal - (L.law (s ∩ (t ∪ u))).toReal) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t u : Set α}, MeasurableSet s → MeasurableSet t → MeasurableSet u → Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (s ∩ (t ∪ u))) ≤ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s)))) := by
  intro R _ _ α _ _
  refine ⟨(by intro L s t u hs ht hu; exact E13AuxD.event_inter_union_distrib' L hs ht hu),
    (by intro L s t u hs ht hu; exact E13AuxD.event_union_inter_distrib' L hs ht hu),
    (by intro L s t; exact E13AuxD.event_absorption' L s t),
    (by intro L s t hs ht; exact E13AuxD.event_compl_union_inter' L hs ht),
    (by intro L s t u hs ht hu; exact E13AuxD.event_sdiff_union' L hs ht hu),
    (by intro L s t u; exact E13AuxD.event_sdiff_sdiff' L s t u),
    (by intro L s t u hs ht hu; exact E13AuxD.law_triple_union_real' L hs ht hu),
    (by intro L s t u; exact E13AuxD.law_triple_union_le' L s t u),
    (by intro L s t u hs ht hu; exact E13AuxD.event_triple_inter' L hs ht hu),
    (by intro L s t u hs ht hu; exact E13AuxD.event_inter_sdiff' L hs ht hu),
    (by intro L s t hs ht; exact E13AuxD.event_compl_sdiff' L hs ht),
    (by intro L s t u hs ht hu; exact E13AuxD.law_sdiff_union_real' L hs ht hu),
    (by intro L s t u hs ht hu; exact E13AuxD.rr_event_inter_union_le' L hs ht hu)⟩
