import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open scoped Classical

namespace E12AuxC
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.SeedC03

variable {R S T : Type*} [Ring R] [MetricSpace R] [Ring S] [MetricSpace S]
  [Ring T] [MetricSpace T] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSingletonClass α]

private theorem event_empty' (L : Label R α) : L.event ∅ = 0 := by
  simpa using L.event_compl MeasurableSet.univ

omit [MeasurableSingletonClass α] in
private theorem event_map {R' : Type*} [Ring R'] [MetricSpace R']
    (L : Label R' α) {f : α → β} (hf : Measurable f)
    {s : Set β} (hs : MeasurableSet s) :
    (L.map f).event s = L.event (f ⁻¹' s) := by
  unfold Label.map Label.mapMeasurable Label.ofEvent
  rw [dif_pos hf]
  simp only []
  exact if_pos hs

private theorem event_const (x : α) {s : Set α} (hs : MeasurableSet s) :
    (Label.const R x).event s = if x ∈ s then 1 else 0 := by
  unfold Label.const Label.ofEvent
  simp only []
  exact if_pos hs

private theorem event_idem' (L : Label R α) (s : Set α) :
    IsIdempotentElem (L.event s) := by
  show L.event s * L.event s = L.event s
  by_cases hs : MeasurableSet s
  · rw [← L.event_inter hs hs, Set.inter_self]
  · rw [L.event_nonmeas hs, mul_zero]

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

private theorem completeOrthogonal' [Fintype α] (L : Label R α) :
    CompleteOrthogonalIdempotents (fun i => L.event {i}) where
  idem i := event_idem' L _
  ortho i j h := event_ortho' L (by simpa [h])
  complete := by
    rw [← event_finset', Finset.coe_univ, L.event_univ]

-- Expanded post relation: M is the postcomposition of L along f.
def Post' {R' S' α' : Type*} [Ring R'] [MetricSpace R'] [Ring S']
    [MetricSpace S'] [MeasurableSpace α'] (L : Label R' α') (M : Label S' α')
    (f : R' →+* S') : Prop :=
  ∀ s, M.event s = f (L.event s)

private theorem post_unique {L : Label R α} {M N : Label S α} {f : R →+* S}
    (hM : Post' L M f) (hN : Post' L N f) : M = N :=
  Label.ext fun s _ => (hM s).trans (hN s).symm

private theorem post_const' (x : α) (f : R →+* S) :
    Post' (Label.const R x) (Label.const S x) f := by
  intro s
  by_cases hs : MeasurableSet s
  · rw [event_const x hs, event_const x hs]
    split <;> simp
  · rw [(Label.const S x).event_nonmeas hs, (Label.const R x).event_nonmeas hs,
      map_zero]

private theorem post_comp {L : Label R α} {M : Label S α} {N : Label T α}
    {f : R →+* S} {g : S →+* T} (hM : Post' L M f) (hN : Post' M N g) :
    Post' L N (g.comp f) := by
  intro s
  rw [hN s, hM s]
  rfl

omit [MeasurableSingletonClass α] in
private theorem post_map' {L : Label R α} {M : Label S α} {f : R →+* S}
    (hM : Post' L M f) {g : α → β} (hg : Measurable g) :
    Post' (L.map g) (M.map g) f := by
  intro s
  by_cases hs : MeasurableSet s
  · rw [event_map M hg hs, event_map L hg hs, hM]
  · rw [(M.map g).event_nonmeas hs, (L.map g).event_nonmeas hs, map_zero]

omit [MeasurableSingletonClass α] in
private theorem post_fst_snd {J : Label R (α × β)} {M : Label S (α × β)}
    {f : R →+* S} (hM : Post' J M f) :
    Post' J.fst M.fst f ∧ Post' J.snd M.snd f := by
  unfold Label.fst Label.snd
  exact ⟨post_map' hM measurable_fst, post_map' hM measurable_snd⟩

private theorem commutes_post {L : Label R α} {K : Label R β}
    {M : Label S α} {N : Label S β} {f : R →+* S}
    (h : ∀ s t, Commute (L.event s) (K.event t))
    (hM : Post' L M f) (hN : Post' K N f) :
    ∀ s t, Commute (M.event s) (N.event t) := by
  intro s t
  rw [hM s, hN t]
  exact (h s t).map f

private theorem post_inj {L L' : Label R α} {M : Label S α} {f : R →+* S}
    (hinj : Function.Injective f) (hM : Post' L M f) (hM' : Post' L' M f) :
    L = L' :=
  Label.ext fun s _ => hinj ((hM s).symm.trans (hM' s))

private theorem rr_nonneg' (x : R) : 0 ≤ rr x := dist_nonneg

private theorem rr_eq_zero' {x : R} : rr x = 0 ↔ x = 0 := dist_eq_zero

private theorem event_eq_zero' (L : Label R α) {s : Set α}
    (hs : MeasurableSet s) : L.event s = 0 ↔ L.law s = 0 := by
  rw [L.law_apply hs, ENNReal.ofReal_eq_zero]
  constructor
  · intro h
    rw [h]
    have h0 : rr (0 : R) = 0 := dist_self 0
    rw [h0]
  · intro h
    exact rr_eq_zero'.mp (le_antisymm h (rr_nonneg' _))

private theorem law_post_ac {L : Label R α} {M : Label S α} {f : R →+* S}
    (hM : Post' L M f) :
    MeasureTheory.Measure.AbsolutelyContinuous M.law L.law := by
  refine MeasureTheory.Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [← event_eq_zero' M hs, hM s, (event_eq_zero' L hs).mpr h0, map_zero]

private theorem law_post_isometry {L : Label R α} {M : Label S α}
    {f : R →+* S} (hf : Isometry f) (hM : Post' L M f) : M.law = L.law := by
  refine MeasureTheory.Measure.ext fun s hs => ?_
  rw [M.law_apply hs, L.law_apply hs, hM s]
  congr 1
  show dist (f (L.event s)) 0 = dist (L.event s) 0
  rw [← map_zero f]
  exact hf.dist_eq _ _

section CutFinset
variable {C : Sheet} [C.Length] [C.Ranked] {X : C.Ob}

private theorem src_proj_all (L : Label X.End α) (s : Set α) :
    (L.proj s).src = X := (L.event s).on.src

private theorem tgt_proj_all (L : Label X.End α) (s : Set α) :
    (L.proj s).tgt = X := (L.event s).on.tgt

private theorem apply_mem_full (f : C.Arr) (x : C.El) :
    f.run x ∈ f.tgt.full :=
  C.tgt_rule f.good x

private theorem proj_idem_apply (L : Label X.End α) (s : Set α) (x : C.El) :
    (L.proj s).run ((L.proj s).run x) = (L.proj s).run x := by
  have h : Sheet.Arr.comp (L.proj s) (L.proj s) = L.proj s := by
    show ((L.event s) * (L.event s)).arr = (L.event s).arr
    rw [event_idem' L s]
  exact congrArg (fun f : C.Arr => f.run x) h

private theorem mem_cut {L : Label X.End α} {s : Set α} {x : C.El} :
    x ∈ (L.proj s).im ↔ (L.proj s).run x = x := by
  constructor
  · intro hx
    obtain ⟨y, _, rfl⟩ := Sheet.Arr.mem_im.mp hx
    exact proj_idem_apply L s y
  · intro h
    apply Sheet.Arr.mem_im.mpr
    refine ⟨x, ?_, h⟩
    rw [src_proj_all]
    have hmem := apply_mem_full (L.proj s) x
    rw [tgt_proj_all] at hmem
    rwa [h] at hmem

private theorem proj_mem (L : Label X.End α) (s : Set α) (x : C.El) :
    (L.proj s).run x ∈ (L.proj s).im :=
  Sheet.Arr.apply_mem_im _ x

private theorem cut_mono' (L : Label X.End α) {s t : Set α}
    (hst : s ⊆ t) (ht : MeasurableSet t) :
    (L.proj s).im ≤ (L.proj t).im := by
  intro x hx
  rw [mem_cut] at hx ⊢
  by_cases hs : MeasurableSet s
  · have hcomp : Sheet.Arr.comp (L.proj t) (L.proj s) = L.proj s := by
      show ((L.event t) * (L.event s)).arr = (L.event s).arr
      rw [← L.event_inter ht hs, Set.inter_eq_right.mpr hst]
    have h := congrArg (fun f : C.Arr => f.run x) hcomp
    change (L.proj t).run ((L.proj s).run x) = (L.proj s).run x at h
    rw [hx] at h
    exact h
  · have h0 : L.proj s = (0 : X.End).arr :=
      congrArg Sheet.Ob.Hom.arr (L.event_nonmeas hs)
    rw [h0] at hx
    have hx0 : x = 0 := by
      have : ((0 : X.End).arr).run x = 0 := rfl
      rw [this] at hx
      exact hx.symm
    rw [hx0]
    exact map_zero _

private theorem cut_union_disjoint' (L : Label X.End α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
    (L.proj (s ∪ t)).im = (L.proj s).im ⊔ (L.proj t).im := by
  apply le_antisymm
  · intro x hx
    rw [mem_cut] at hx
    have hsum : (L.proj s).run x + (L.proj t).run x = x := by
      have hev : L.proj (s ∪ t) = (L.event s + L.event t).arr :=
        congrArg Sheet.Ob.Hom.arr (event_union_disjoint' L hs ht hd)
      rw [hev] at hx
      have h2 : (L.proj s + L.proj t).run x = x := hx
      rw [Sheet.Arr.add_apply
        ((⟨src_proj_all L s, tgt_proj_all L s⟩ :
          Sheet.Arr.On (L.proj s) X X).par
          ⟨src_proj_all L t, tgt_proj_all L t⟩) x] at h2
      exact h2
    rw [← hsum]
    exact Sheet.Cut.add_mem_sup (proj_mem L s x) (proj_mem L t x)
  · exact sup_le (cut_mono' L Set.subset_union_left (hs.union ht))
      (cut_mono' L Set.subset_union_right (hs.union ht))

private theorem cut_finset' (L : Label X.End α) (s : Finset α) :
    (L.proj s).im = s.sup (fun i => (L.proj {i}).im) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, Finset.sup_empty]
    apply le_antisymm _ bot_le
    intro x hx
    rw [mem_cut] at hx
    have h0 : L.proj (∅ : Set α) = (0 : X.End).arr :=
      congrArg Sheet.Ob.Hom.arr (event_empty' L)
    rw [h0] at hx
    have : ((0 : X.End).arr).run x = 0 := rfl
    rw [this] at hx
    exact Sheet.Cut.mem_bot.mpr hx.symm
  | insert i s hi ih =>
    rw [Finset.coe_insert, ← Set.singleton_union,
      cut_union_disjoint' L (measurableSet_singleton i) s.measurableSet
        (by simpa [hi]),
      Finset.sup_insert, ih]

end CutFinset


private theorem law_univ'' (L : Label R α) :
    L.law Set.univ = ENNReal.ofReal (rr (1 : R)) := by
  rw [L.law_apply MeasurableSet.univ, L.event_univ]

private theorem law_finset'' (L : Label R α) (s : Finset α) :
    L.law (s : Set α) = ∑ i ∈ s, L.law {i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.coe_insert, ← Set.singleton_union,
      MeasureTheory.measure_union (by rw [Set.disjoint_singleton_left]; exact hi) s.measurableSet,
      Finset.sum_insert hi, ih]

private theorem event_union_add_inter'' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s ∪ t) + L.event (s ∩ t) = L.event s + L.event t := by
  rw [event_union' L hs ht, L.event_inter hs ht]; abel

private theorem event_sdiff'' (L : Label R α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s \ t) = L.event s - L.event s * L.event t := by
  rw [Set.diff_eq, L.event_inter hs ht.compl, L.event_compl ht,
    mul_sub, mul_one]

private theorem event_insert' [DecidableEq α] (L : Label R α) {a : α} {s : Finset α}
    (ha : a ∉ s) :
    L.event ↑(insert a s) = L.event {a} + L.event ↑s := by
  rw [Finset.coe_insert, ← Set.singleton_union,
    event_union_disjoint' L (measurableSet_singleton a) s.measurableSet
      (by simpa [ha])]

private theorem event_erase' [DecidableEq α] (L : Label R α) {a : α} {s : Finset α}
    (ha : a ∈ s) :
    L.event ↑s = L.event {a} + L.event ↑(s.erase a) := by
  calc L.event ↑s = L.event ↑(insert a (s.erase a)) := by
        rw [Finset.insert_erase ha]
    _ = L.event {a} + L.event ↑(s.erase a) :=
        event_insert' L (Finset.notMem_erase a s)

private theorem law_insert' [DecidableEq α] (L : Label R α) {a : α} {s : Finset α}
    (ha : a ∉ s) :
    L.law ↑(insert a s) = L.law {a} + L.law ↑s := by
  rw [law_finset'', Finset.sum_insert ha, ← law_finset'']

private theorem law_erase' [DecidableEq α] (L : Label R α) {a : α} {s : Finset α}
    (ha : a ∈ s) :
    L.law ↑s = L.law {a} + L.law ↑(s.erase a) := by
  calc L.law ↑s = L.law ↑(insert a (s.erase a)) := by
        rw [Finset.insert_erase ha]
    _ = L.law {a} + L.law ↑(s.erase a) :=
        law_insert' L (Finset.notMem_erase a s)

private theorem event_finset_union_add_inter' [DecidableEq α] (L : Label R α)
    (s t : Finset α) :
    L.event ↑(s ∪ t) + L.event ↑(s ∩ t) = L.event ↑s + L.event ↑t := by
  rw [Finset.coe_union, Finset.coe_inter]
  exact event_union_add_inter'' L s.measurableSet t.measurableSet

private theorem law_finset_union_add_inter' [DecidableEq α] (L : Label R α)
    (s t : Finset α) :
    L.law ↑(s ∪ t) + L.law ↑(s ∩ t) = L.law ↑s + L.law ↑t := by
  rw [Finset.coe_union, Finset.coe_inter]
  exact MeasureTheory.measure_union_add_inter (μ := L.law) _ t.measurableSet

private theorem event_finset_sdiff_add_inter' [DecidableEq α] (L : Label R α)
    (s t : Finset α) :
    L.event ↑(s \ t) + L.event ↑(s ∩ t) = L.event ↑s := by
  rw [Finset.coe_sdiff, Finset.coe_inter, event_sdiff'' L s.measurableSet
    t.measurableSet, L.event_inter s.measurableSet t.measurableSet]
  abel

private theorem sum_event_idem' (L : Label R α) (s : Finset α) :
    IsIdempotentElem (∑ i ∈ s, L.event {i}) := by
  rw [← event_finset' L s]
  exact event_idem' L _

private theorem sum_event_add_compl' [Fintype α] [DecidableEq α] (L : Label R α)
    (s : Finset α) :
    (∑ i ∈ s, L.event {i}) + (∑ i ∈ sᶜ, L.event {i}) = 1 := by
  rw [← event_finset' L s, ← event_finset' L sᶜ, Finset.coe_compl,
    L.event_compl s.measurableSet]
  abel

section CutInsert
variable {C : Sheet} [C.Length] [C.Ranked] {X : C.Ob}

private theorem cut_insert' [DecidableEq α] (L : Label X.End α) {a : α} {s : Finset α}
    (ha : a ∉ s) :
    (L.proj ↑(insert a s)).im = (L.proj {a}).im ⊔ (L.proj ↑s).im := by
  rw [Finset.coe_insert, ← Set.singleton_union,
    cut_union_disjoint' L (measurableSet_singleton a) s.measurableSet
      (by simpa [ha])]

private theorem cut_erase' [DecidableEq α] (L : Label X.End α) {a : α} {s : Finset α}
    (ha : a ∈ s) :
    (L.proj ↑s).im = (L.proj {a}).im ⊔ (L.proj ↑(s.erase a)).im := by
  calc (L.proj ↑s).im = (L.proj ↑(insert a (s.erase a))).im := by
        rw [Finset.insert_erase ha]
    _ = (L.proj {a}).im ⊔ (L.proj ↑(s.erase a)).im :=
        cut_insert' L (Finset.notMem_erase a s)

private theorem cut_pair' (L : Label X.End α) {a b : α} (h : a ≠ b) :
    (L.proj ({a, b} : Set α)).im = (L.proj {a}).im ⊔ (L.proj {b}).im := by
  rw [Set.insert_eq,
    cut_union_disjoint' L (measurableSet_singleton a)
      (measurableSet_singleton b)
      (by rw [Set.disjoint_singleton_left]; simpa using h)]

private theorem cut_singleton_le' (L : Label X.End α) {a : α}
    {s : Finset α} (ha : a ∈ s) :
    (L.proj {a}).im ≤ (L.proj ↑s).im :=
  cut_mono' L (by simpa using ha) s.measurableSet

end CutInsert


end E12AuxC

theorem Conjectures.Bsd.ClosureLabelFinsetInsertEraseApi : (((∀ {R : Type} [Ring R] [MetricSpace R] {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {a : α} {s : Finset α}, a ∉ s → L.event ↑(insert a s) = L.event {a} + L.event ↑s) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {a : α} {s : Finset α}, a ∈ s → L.event ↑s = L.event {a} + L.event ↑(s.erase a)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {a : α} {s : Finset α}, a ∉ s → L.law ↑(insert a s) = L.law {a} + L.law ↑s) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {a : α} {s : Finset α}, a ∈ s → L.law ↑s = L.law {a} + L.law ↑(s.erase a)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s t : Finset α), L.event ↑(s ∪ t) + L.event ↑(s ∩ t) = L.event ↑s + L.event ↑t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s t : Finset α), L.law ↑(s ∪ t) + L.law ↑(s ∩ t) = L.law ↑s + L.law ↑t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s t : Finset α), L.event ↑(s \ t) + L.event ↑(s ∩ t) = L.event ↑s) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Finset α), IsIdempotentElem (∑ i ∈ s, L.event {i})) ∧ (∀ [Fintype α] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Finset α), (∑ i ∈ s, L.event {i}) + (∑ i ∈ sᶜ, L.event {i}) = 1)) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] {X : C.Ob} {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α] (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α), (∀ {a : α} {s : Finset α}, a ∉ s → (L.proj ↑(insert a s)).im = (L.proj {a}).im ⊔ (L.proj ↑s).im) ∧ (∀ {a : α} {s : Finset α}, a ∈ s → (L.proj ↑s).im = (L.proj {a}).im ⊔ (L.proj ↑(s.erase a)).im) ∧ (∀ {a b : α}, a ≠ b → (L.proj ({a, b} : Set α)).im = (L.proj {a}).im ⊔ (L.proj {b}).im) ∧ (∀ {a : α} {s : Finset α}, a ∈ s → (L.proj {a}).im ≤ (L.proj ↑s).im)))) := by
  constructor
  · intro R _ _ α _ _ _
    refine ⟨(by intro L a s ha; exact E12AuxC.event_insert' L ha),
      (by intro L a s ha; exact E12AuxC.event_erase' L ha),
      (by intro L a s ha; exact E12AuxC.law_insert' L ha),
      (by intro L a s ha; exact E12AuxC.law_erase' L ha),
      (by intro L s t; exact E12AuxC.event_finset_union_add_inter' L s t),
      (by intro L s t; exact E12AuxC.law_finset_union_add_inter' L s t),
      (by intro L s t; exact E12AuxC.event_finset_sdiff_add_inter' L s t),
      (by intro L s; exact E12AuxC.sum_event_idem' L s),
      (by intro _ L s; exact E12AuxC.sum_event_add_compl' L s)⟩
  · intro C _ _ X α _ _ _ L
    refine ⟨(by intro a s ha; exact E12AuxC.cut_insert' L ha),
      (by intro a s ha; exact E12AuxC.cut_erase' L ha),
      (by intro a b h; exact E12AuxC.cut_pair' L h),
      (by intro a s ha; exact E12AuxC.cut_singleton_le' L ha)⟩
