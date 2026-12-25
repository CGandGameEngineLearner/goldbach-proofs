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

namespace EventRange

variable {C : Sheet} [C.Length] [C.Ranked] {X Y Z : C.Ob}
  {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
  {U V : C.Cut} {L : Label X.End α} {M : Label Y.End α} {N : Label Z.End α}
  {K : Label X.End β} {s t : Set α} {x : C.El} {f g : C.Arr}

abbrev Stable (L : Label X.End α) (U : C.Cut) :=
  U ≤ X.full ∧ ∀ t, (L.proj t).map U ≤ U

lemma typed (L : Label X.End α) (s) : (L.proj s).On X X := (L.event s).on

lemma inside (L : Label X.End α) (s) : (L.proj s).im ≤ X.full := by
  simpa only [(typed L s).tgt] using (L.proj s).im_le_full

lemma idem (L : Label X.End α) (s) : (L.proj s).comp (L.proj s) = L.proj s := by
  change (L.event s * L.event s).arr = _
  unfold Label.proj
  by_cases hs : MeasurableSet s
  · rw [← L.event_inter hs hs,Set.inter_self]
  · rw [L.event_nonmeas hs,mul_zero]

lemma commute (L : Label X.End α) (s t) :
    (L.proj s).comp (L.proj t) = (L.proj t).comp (L.proj s) := by
  change (L.event s * L.event t).arr = (L.event t * L.event s).arr
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · rw [← L.event_inter hs ht,← L.event_inter ht hs,Set.inter_comm]
    · rw [L.event_nonmeas ht,mul_zero,zero_mul]
  · rw [L.event_nonmeas hs,mul_zero,zero_mul]

lemma fixed (L : Label X.End α) (s) (x : C.El) :
    x ∈ (L.proj s).im ↔ (L.proj s) x = x := by
  constructor
  · intro h
    obtain ⟨y,_,rfl⟩ := Arr.mem_im.mp h
    exact Arr.congr_apply (idem L s) _
  · intro e
    exact e ▸ (L.proj s).apply_mem_im x

lemma compl_apply (hs : MeasurableSet s) (hx : x ∈ X.full) :
    (L.proj sᶜ) x = x - (L.proj s) x := by
  unfold Label.proj
  rw [L.event_compl hs,Ob.Hom.arr_sub,Arr.sub_apply (Ob.Hom.par _ _),
      Ob.Hom.arr_one,Ob.id_apply hx]

lemma image (L : Label X.End α) (t) : Stable L (L.proj t).im := by
  refine ⟨inside L _, fun s => ?_⟩
  rw [← Arr.im_comp, commute L s t, Arr.im_comp]
  exact Arr.map_le_im _ _

lemma restrict (h : Stable L U) (s) : (L.proj s).map U = U ⊓ (L.proj s).im := by
  apply le_antisymm (le_inf (h.2 _) (Arr.map_le_im _ _))
  apply Cut.le_def.mpr
  intro x hx
  obtain ⟨a,b⟩ := Cut.mem_inf.mp hx
  exact Arr.mem_map.mpr ⟨x,a,(fixed _ _ _).mp b⟩

lemma inter (L : Label X.End α) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (L.proj (s ∩ t)).im = (L.proj s).im ⊓ (L.proj t).im := by
  rw [inf_comm (L.proj s).im,← restrict (image L t) s,← Arr.im_comp]
  unfold Label.proj
  rw [L.event_inter hs ht, Ob.Hom.arr_mul]

lemma splitCut (h : Stable L U) (hs : MeasurableSet s) :
    U ⊓ (L.proj s).im ⊔ U ⊓ (L.proj sᶜ).im = U := by
  rw [← restrict h,← restrict h]
  apply le_antisymm (sup_le (h.2 _) (h.2 _))
  apply Cut.le_def.mpr
  intro x hx
  refine Cut.mem_sup.mpr ⟨_,Arr.mem_map_of_mem _ hx,_,Arr.mem_map_of_mem _ hx,?_⟩
  rw [compl_apply hs (Cut.le_def.mp h.1 hx),add_sub_cancel]

lemma rangeMono (L : Label X.End α) (h : s ⊆ t) (ht : MeasurableSet t) :
    (L.proj s).im ≤ (L.proj t).im := by
  by_cases hs : MeasurableSet s
  · have e := inter L hs ht
    rw [Set.inter_eq_self_of_subset_left h] at e
    exact inf_eq_left.mp e.symm
  · apply Cut.le_def.mpr
    intro x hx
    obtain ⟨y,_,rfl⟩ := Arr.mem_im.mp hx
    unfold Label.proj
    rw [L.event_nonmeas hs,Ob.Hom.arr_zero]
    exact Cut.zero_mem _

lemma rangeUnion (L : Label X.End α) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (L.proj (s ∪ t)).im = (L.proj s).im ⊔ (L.proj t).im := by
  apply le_antisymm _ (sup_le (rangeMono L Set.subset_union_left (hs.union ht))
    (rangeMono L Set.subset_union_right (hs.union ht)))
  rw [← splitCut (image L (s ∪ t)) hs,← inter L (hs.union ht) hs.compl]
  exact sup_le_sup inf_le_right (rangeMono L (by grind) ht)

end EventRange
open EventRange LabelSums

theorem Conjectures.Bsd.ClosureLabelEventDiffLawCutApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → L.event (s ∪ t) = L.event s + L.event t - L.event s * L.event t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → L.event (s \ t) = L.event s - L.event s * L.event t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → L.event ((s \ t) ∪ (t \ s)) = L.event s + L.event t - 2 * (L.event s * L.event t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → L.event s - L.event t = L.event (s \ t) - L.event (t \ s)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → (L.event s = 0 ↔ L.law s = 0)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → (L.law s).toReal = Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → (L.law (s \ t)).toReal = Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s - L.event s * L.event t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → Disjoint s t → (L.law (s ∪ t)).toReal = Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s + L.event t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Finset α), L.event ((s : Set α)ᶜ) = 1 - ∑ i ∈ s, L.event {i}) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Tensor] {X : C.Ob} (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α) {s t : Set α}, s ⊆ t → MeasurableSet t → (L.proj s).im ≤ (L.proj t).im) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Tensor] {X : C.Ob} (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α) {s t : Set α}, MeasurableSet s → MeasurableSet t → Disjoint s t → (L.proj (s ∪ t)).im = (L.proj s).im ⊔ (L.proj t).im) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Tensor] {X : C.Ob} (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α) {s t : Set α}, MeasurableSet s → MeasurableSet t → (L.proj (s ∪ t)).im = (L.proj s).im ⊔ (L.proj t).im) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Tensor] {X : C.Ob} (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α) {s t : Set α}, MeasurableSet s → MeasurableSet t → (L.proj (s \ t)).im = (L.proj s).im ⊓ (L.proj tᶜ).im))) := by
  intro R _ _ α _ _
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
  have ev (L : Label R α) {s : Set α} (h : MeasurableSet s) :
      (L.law s).toReal = rr (L.event s) := by
    rw [L.law_apply h,ENNReal.toReal_ofReal (rr_nonneg _)]
  refine ⟨@join,@diff,?_,?_,?_,@ev,?_,?_,?_,fun {_} _ _ _ {_} L _ _ => rangeMono L,
    fun {_} _ _ _ {_} L _ _ hs ht _ => rangeUnion L hs ht,
    fun {_} _ _ _ {_} L _ _ => rangeUnion L,?_⟩
  · intro L s t hs ht
    rw [join_event L (hs.diff ht) (ht.diff hs) (by grind),diff L hs ht,diff L ht hs,
        ← L.event_inter ht hs,Set.inter_comm t s,L.event_inter hs ht,two_mul]
    abel
  · intro L s t hs ht
    rw [diff L hs ht,diff L ht hs,← L.event_inter ht hs,Set.inter_comm t s,L.event_inter hs ht]
    abel
  · intro L s hs
    rw [L.law_apply hs,ENNReal.ofReal_eq_zero,rr,dist_le_zero]
  · intro L s t hs ht
    rw [ev L (hs.diff ht),diff L hs ht]
  · intro L s t hs ht hd
    rw [ev L (hs.union ht),join_event L hs ht hd]
  · intro L s
    rw [L.event_compl s.measurableSet,atomic]
  · intro C _ _ _ X L s t hs ht
    exact EventRange.inter L hs ht.compl
