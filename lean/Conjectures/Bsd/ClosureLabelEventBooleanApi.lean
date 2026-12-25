import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open Conjectures.Bsd.RadcomMegaC07C08

theorem Conjectures.Bsd.ClosureLabelEventBooleanApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → L.event s + L.event sᶜ = 1) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Set α), (1 - L.event s) * L.event s = 0) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, s ⊆ t → MeasurableSet s → MeasurableSet t → L.event s * L.event t = L.event s) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, s ⊆ t → MeasurableSet s → MeasurableSet t → L.event t * L.event s = L.event s) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → (L.event s = 1 ↔ L.event sᶜ = 0)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → L.event (s ∪ t) + L.event (s ∩ t) = L.event s + L.event t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → L.event (s \ t) + L.event (s ∩ t) = L.event s) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, s ⊆ t → L.event (s ∪ t) = L.event t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, s ⊆ t → MeasurableSet s → MeasurableSet t → L.event t = 0 → L.event s = 0) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {a b : α}, a ≠ b → L.event ({a, b} : Set α) = L.event {a} + L.event {b}) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → (L.event s - L.event t) ^ 2 = L.event ((s \ t) ∪ (t \ s))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Set α) (n : ℕ), n ≠ 0 → (L.event s) ^ n = L.event s))) := by
  intro R _ _ α _ _
  have idem (L : Label R α) (s : Set α) : L.event s * L.event s = L.event s := by
    by_cases h : MeasurableSet s
    · rw [← L.event_inter h h,Set.inter_self]
    · rw [L.event_nonmeas h,mul_zero]
  have uni (L : Label R α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      L.event (s ∪ t) = L.event s + L.event t - L.event s * L.event t := by
    have e := L.event_inter hs.compl ht.compl
    rw [← Set.compl_union,L.event_compl (hs.union ht),L.event_compl hs,L.event_compl ht,
      sub_mul,one_mul,mul_sub,mul_one] at e
    exact sub_right_injective (e.trans (by abel))
  have sep (L : Label R α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
      (hd : Disjoint s t) : L.event (s ∪ t) = L.event s + L.event t := by
    rw [uni L hs ht,← L.event_inter hs ht,Set.disjoint_iff_inter_eq_empty.mp hd,L.event_empty,sub_zero]
  have diff (L : Label R α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      L.event (s \ t) = L.event s - L.event s * L.event t := by
    change L.event (s ∩ tᶜ) = _
    rw [L.event_inter hs ht.compl,L.event_compl ht,mul_sub,mul_one]
  have low (L : Label R α) {s t : Set α} (st : s ⊆ t) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      L.event s * L.event t = L.event s := by
    rw [← L.event_inter hs ht,Set.inter_eq_self_of_subset_left st]
  refine ⟨?_,?_,@low,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro L s h; rw [L.event_compl h]; abel
  · intro L s; rw [sub_mul,one_mul,idem,sub_self]
  · intro L s t st hs ht; rw [← L.event_inter ht hs,Set.inter_eq_self_of_subset_right st]
  · intro L s h; rw [L.event_compl h,sub_eq_zero,eq_comm]
  · intro L s t hs ht; rw [uni L hs ht,L.event_inter hs ht];abel
  · intro L s t hs ht; rw [diff L hs ht,L.event_inter hs ht];abel
  · intro L s t st; rw [Set.union_eq_self_of_subset_left st]
  · intro L s t st hs ht e; rw [← low L st hs ht,e,mul_zero]
  · intro L a b h
    rw [show ({a,b}:Set α) = {a} ∪ {b} by ext; simp [or_comm]]
    exact sep L (measurableSet_singleton a) (measurableSet_singleton b) (by simp [h])
  · intro L s t hs ht
    rw [sep L (hs.diff ht) (ht.diff hs) (by grind),diff L hs ht,diff L ht hs,sq,
        sub_mul,mul_sub,mul_sub,idem,idem]
    abel
  · intro L s n hn
    induction n with
    | zero => contradiction
    | succ n ih =>
      by_cases h : n = 0
      · simp [h]
      · rw [pow_succ,ih h,idem]
