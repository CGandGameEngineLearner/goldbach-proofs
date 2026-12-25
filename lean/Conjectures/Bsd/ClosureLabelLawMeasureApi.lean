import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open scoped Classical

namespace E11AuxA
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

end E11AuxA

theorem Conjectures.Bsd.ClosureLabelLawMeasureApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α), MeasureTheory.IsFiniteMeasure L.law) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Set α), L.law s ≠ ⊤) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α), L.law Set.univ = ENNReal.ofReal (Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, s ⊆ t → L.law s ≤ L.law t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → L.law s + L.law sᶜ = L.law Set.univ) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, Disjoint s t → MeasurableSet t → L.law (s ∪ t) = L.law s + L.law t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {t : Set α} (s : Set α), MeasurableSet t → L.law (s ∪ t) + L.law (s ∩ t) = L.law s + L.law t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → L.law (s \ t) + L.law (s ∩ t) = L.law s) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Finset α), L.law (s : Set α) = ∑ i ∈ s, L.law {i}) ∧ (∀ [Fintype α] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α), L.law Set.univ = ∑ i, L.law {i}) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → (L.law s).toReal + (L.law sᶜ).toReal = Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, s ⊆ t → L.law t = 0 → L.law s = 0))) := by
  intro R _ _ α _ _
  refine ⟨(by intro L; exact E11AuxA.law_finite' L),
    (by intro L s; exact E11AuxA.law_ne_top' L s),
    (by intro L; exact E11AuxA.law_univ' L),
    (by intro L s t h; exact E11AuxA.law_mono' L h),
    (by intro L s hs; exact E11AuxA.law_compl_add' L hs),
    (by intro L s t hd ht; exact E11AuxA.law_union_disjoint' L hd ht),
    (by intro L t s ht; exact E11AuxA.law_union_add_inter' L s ht),
    (by intro L s t hs ht; exact E11AuxA.law_sdiff_add_inter' L hs ht),
    (by intro L s; exact E11AuxA.law_finset' L s),
    (by intro _ L; exact E11AuxA.law_fintype_univ' L),
    (by intro L s hs; exact E11AuxA.law_toReal_add_compl' L hs),
    (by intro L s t h ht; exact E11AuxA.law_null_of_subset' L h ht)⟩
