import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.SeedC03.Sheet

namespace LabelSums
variable {R : Type*} [Ring R] [MetricSpace R] {α : Type} [MeasurableSpace α]

private lemma disj (L : Label R α) {s t : Set α} (h : Disjoint s t) :
    L.event s * L.event t = 0 := by
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · rw [← L.event_inter hs ht,Set.disjoint_iff_inter_eq_empty.mp h,L.event_empty]
    · rw [L.event_nonmeas ht,mul_zero]
  · rw [L.event_nonmeas hs,zero_mul]

private lemma join_event (L : Label R α) {s t : Set α} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (h : Disjoint s t) :
    L.event (s ∪ t) = L.event s + L.event t := by
  have e := L.event_inter hs.compl ht.compl
  rw [← Set.compl_union, L.event_compl (hs.union ht), L.event_compl hs,
    L.event_compl ht,sub_mul,one_mul,mul_sub,mul_one,disj L h,sub_zero] at e
  exact sub_right_injective (e.trans (by abel))

variable [MeasurableSingletonClass α]

private lemma atomic (L : Label R α) (s : Finset α) :
    L.event s = ∑ i ∈ s, L.event {i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.coe_insert,← Set.singleton_union, join_event L (measurableSet_singleton _)
      s.measurableSet (by simp [hi]),Finset.sum_insert hi, ih]

end LabelSums

open LabelSums

variable {R : Type*} [Ring R] [MetricSpace R] {α β γ : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

theorem pull (L : Label R α) (f : α → β) (s : Set β) :
    ∃ t : Set α, (L.map f).event s = L.event t := by
  by_cases hs : MeasurableSet s
  · unfold Label.map
    split <;> simp [Label.mapMeasurable, Label.ofEvent, hs] <;> exact ⟨_, rfl⟩
  · exact ⟨∅, by rw [Label.event_nonmeas _ hs, Label.event_empty]⟩

theorem Conjectures.Bsd.ClosureLabelPostEventAlgebraApi : ((∀ {R S : Type} [Ring R] [MetricSpace R] [Ring S] [MetricSpace S] {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Set α), L.event s = (RingHom.id R) (L.event s)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label R α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label S α} {f : R →+* S}, (∀ u, M.event u = f (L.event u)) → ∀ {s t : Set α}, MeasurableSet s → MeasurableSet t → M.event (s ∪ t) = f (L.event s) + f (L.event t) - f (L.event s) * f (L.event t)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label R α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label S α} {f : R →+* S}, (∀ u, M.event u = f (L.event u)) → ∀ {s t : Set α}, MeasurableSet s → MeasurableSet t → M.event (s \ t) = f (L.event s) - f (L.event s) * f (L.event t)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label R α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label S α} {f : R →+* S}, (∀ u, M.event u = f (L.event u)) → ∀ {s t : Set α}, MeasurableSet s → MeasurableSet t → M.event (s ∩ t) = f (L.event s) * f (L.event t)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label R α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label S α} {f : R →+* S}, (∀ u, M.event u = f (L.event u)) → ∀ {s : Set α}, MeasurableSet s → M.event sᶜ = 1 - f (L.event s)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label R α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label S α} {f : R →+* S}, (∀ u, M.event u = f (L.event u)) → ∀ {s t : Set α}, MeasurableSet s → MeasurableSet t → M.event ((s \ t) ∪ (t \ s)) = f (L.event s) + f (L.event t) - 2 * (f (L.event s) * f (L.event t))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label R α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label S α} {f : R →+* S}, (∀ u, M.event u = f (L.event u)) → ∀ (s : Finset α), M.event (s : Set α) = ∑ i ∈ s, f (L.event {i})) ∧ (∀ [Fintype α] {L : Conjectures.Bsd.RadcomMegaC07C08.Label R α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label S α} {f : R →+* S}, (∀ u, M.event u = f (L.event u)) → CompleteOrthogonalIdempotents (fun i => f (L.event {i}))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label R α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label S α} {f : R →+* S}, (∀ u, M.event u = f (L.event u)) → ∀ {s : Set α}, MeasurableSet s → (M.law s).toReal = Conjectures.Bsd.RadcomMegaC07C08.rr (f (L.event s))) ∧ (∀ {s : Set α} {L : Conjectures.Bsd.RadcomMegaC07C08.Label R ↥s} {M : Conjectures.Bsd.RadcomMegaC07C08.Label S ↥s} {f : R →+* S}, (∀ u, M.event u = f (L.event u)) → ∀ t, (M.map Subtype.val).event t = f ((L.map Subtype.val).event t)) ∧ (∀ {s : Set α} (M : Conjectures.Bsd.RadcomMegaC07C08.Label R ↥s) (t : Set α), MeasurableSet t → (M.map Subtype.val).event t = M.event (Subtype.val ⁻¹' t) ∧ (M.map Subtype.val).law = MeasureTheory.Measure.map Subtype.val M.law) ∧ (∀ {s t : Set α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label R ↥s} {K : Conjectures.Bsd.RadcomMegaC07C08.Label R ↥t}, (∀ u v, Commute (M.event u) (K.event v)) → ∀ u v, Commute ((M.map Subtype.val).event u) ((K.map Subtype.val).event v)))) := by
  intro R S _ _ _ _ α _ _
  have join (L : Label R α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      L.event (s ∪ t) = L.event s + L.event t - L.event s * L.event t := by
    have e := L.event_inter hs.compl ht.compl
    rw [← Set.compl_union,L.event_compl (hs.union ht),L.event_compl hs,L.event_compl ht,
      sub_mul,one_mul,mul_sub,mul_one] at e
    exact sub_right_injective (e.trans (by abel))
  have diff (L : Label R α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      L.event (s \ t) = L.event s - L.event s * L.event t := by
    change L.event (s ∩ tᶜ) = _
    rw [L.event_inter hs ht.compl,L.event_compl ht,mul_sub,mul_one]
  refine ⟨fun _ _ => rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro L M f a s t hs ht
    rw [a,join L hs ht,map_sub,map_add,map_mul]
  · intro L M f a s t hs ht
    rw [a,diff L hs ht,map_sub,map_mul]
  · intro L M f a s t hs ht
    rw [M.event_inter hs ht,a,a]
  · intro L M f a s hs
    rw [M.event_compl hs,a]
  · intro L M f a s t hs ht
    rw [a,join_event L (hs.diff ht) (ht.diff hs) (by grind),diff L hs ht,
      diff L ht hs,← L.event_inter ht hs,Set.inter_comm t s,L.event_inter hs ht]
    rw [map_add,map_sub,map_sub,map_mul,two_mul]
    abel
  · intro L M f a s
    rw [a,atomic,map_sum]
  · intro _ L M f a
    refine CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨?_,?_⟩
    · intro i j hij
      rw [← a,← a]
      exact disj M (by simp [hij])
    · simp_rw [← a]
      rw [← atomic,Finset.coe_univ,M.event_univ]
  · intro L M f a s hs
    rw [M.law_apply hs,ENNReal.toReal_ofReal (rr_nonneg _),a]
  · intro s L M f a t
    by_cases ht : MeasurableSet t
    · simp [Label.map,measurable_subtype_coe,Label.mapMeasurable,Label.ofEvent,ht,a]
    · rw [Label.event_nonmeas _ ht,Label.event_nonmeas _ ht,map_zero]
  · intro s M t ht
    simp [Label.map,measurable_subtype_coe,Label.mapMeasurable,Label.ofEvent,ht]
  · intro s t M K a u v
    obtain ⟨b,hb⟩ := pull M Subtype.val u
    obtain ⟨c,hc⟩ := pull K Subtype.val v
    rw [hb,hc]
    exact a b c
