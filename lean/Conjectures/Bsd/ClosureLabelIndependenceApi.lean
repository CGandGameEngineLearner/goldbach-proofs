import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

import Conjectures.Bsd.ClosureLabelIndicatorIntegralApi

open MeasureTheory Set Conjectures.Bsd.RadcomMegaC07C08 IndAux
open scoped Classical
namespace LabelSplit

variable {R α : Type} [Ring R] [MetricSpace R] [MeasurableSpace α]

lemma splitMass (L : Label R α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    prob L (s ∩ t) + prob L (s ∩ tᶜ) = prob L s := by
  rw [← measure_union (by rw [Set.disjoint_left]; intro x hx hy; exact hy.2 hx.2 :
    Disjoint (s ∩ t) (s ∩ tᶜ)) (hs.inter ht.compl)]
  congr 1
  ext x
  simp only [mem_union, mem_inter_iff, mem_compl_iff]
  tauto

lemma flipRight (L : Label R α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : prob L (s ∩ t) = prob L s * prob L t) :
    prob L (s ∩ tᶜ) = prob L s * prob L tᶜ := by
  by_cases hz : L.law univ = 0
  · have z : ∀ v, prob L v = 0 := by
      intro v
      have h0 : L.law v = 0 := le_bot_iff.mp ((measure_mono (subset_univ v)).trans hz.le)
      simp [prob, Measure.smul_apply, h0]
    rw [z, z s, zero_mul]
  apply (ENNReal.add_right_inj (probFin L (s ∩ t))).mp
  rw [splitMass L hs ht, h, ← mul_add, measure_add_measure_compl ht, mass L hz, mul_one]

lemma flipLeft (L : Label R α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : prob L (s ∩ t) = prob L s * prob L t) :
    prob L (sᶜ ∩ t) = prob L sᶜ * prob L t := by
  rw [inter_comm, mul_comm]
  apply flipRight L ht hs
  rw [inter_comm, mul_comm, h]

lemma probEvent (L : Label R α) {s : Set α} (hs : MeasurableSet s) :
    (prob L s).toReal = rr (L.event s) / rr (1 : R) := by
  rw [prob, Measure.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv,
    ENNReal.toReal_div, L.law_apply hs, L.law_apply MeasurableSet.univ,
    L.event_univ, ENNReal.toReal_ofReal (rr_nonneg _), ENNReal.toReal_ofReal (rr_nonneg _)]

end LabelSplit
open LabelSplit

theorem Conjectures.Bsd.ClosureLabelIndependenceApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [MeasurableSpace α] [MeasurableSpace β], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) = ((L.law Set.univ)⁻¹ • L.law) s * ((L.law Set.univ)⁻¹ • L.law) t → ((L.law Set.univ)⁻¹ • L.law) (s ∩ tᶜ) = ((L.law Set.univ)⁻¹ • L.law) s * ((L.law Set.univ)⁻¹ • L.law) tᶜ ∧ ((L.law Set.univ)⁻¹ • L.law) (sᶜ ∩ t) = ((L.law Set.univ)⁻¹ • L.law) sᶜ * ((L.law Set.univ)⁻¹ • L.law) t ∧ ((L.law Set.univ)⁻¹ • L.law) (sᶜ ∩ tᶜ) = ((L.law Set.univ)⁻¹ • L.law) sᶜ * ((L.law Set.univ)⁻¹ • L.law) tᶜ) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) = ((L.law Set.univ)⁻¹ • L.law) s * ((L.law Set.univ)⁻¹ • L.law) t → (((L.law Set.univ)⁻¹ • L.law) (s ∪ t)).toReal = (((L.law Set.univ)⁻¹ • L.law) s).toReal + (((L.law Set.univ)⁻¹ • L.law) t).toReal - (((L.law Set.univ)⁻¹ • L.law) s).toReal * (((L.law Set.univ)⁻¹ • L.law) t).toReal ∧ ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) + ((L.law Set.univ)⁻¹ • L.law) (s ∩ tᶜ) + ((L.law Set.univ)⁻¹ • L.law) (sᶜ ∩ t) + ((L.law Set.univ)⁻¹ • L.law) (sᶜ ∩ tᶜ) = 1) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) = ((L.law Set.univ)⁻¹ • L.law) s * ((L.law Set.univ)⁻¹ • L.law) t → ((L.law Set.univ)⁻¹ • L.law) t ≠ 0 → ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) / ((L.law Set.univ)⁻¹ • L.law) t = ((L.law Set.univ)⁻¹ • L.law) s ∧ (((L.law Set.univ)⁻¹ • L.law) (s ∩ t)).toReal / (((L.law Set.univ)⁻¹ • L.law) t).toReal = (((L.law Set.univ)⁻¹ • L.law) s).toReal) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Set α), ((L.law Set.univ)⁻¹ • L.law) (s ∩ s) = ((L.law Set.univ)⁻¹ • L.law) s * ((L.law Set.univ)⁻¹ • L.law) s ↔ ((L.law Set.univ)⁻¹ • L.law) s = 0 ∨ ((L.law Set.univ)⁻¹ • L.law) s = 1) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s t : Set α), ((L.law Set.univ)⁻¹ • L.law) (Set.univ ∩ t) = ((L.law Set.univ)⁻¹ • L.law) Set.univ * ((L.law Set.univ)⁻¹ • L.law) t ∧ ((L.law Set.univ)⁻¹ • L.law) (∅ ∩ t) = ((L.law Set.univ)⁻¹ • L.law) ∅ * ((L.law Set.univ)⁻¹ • L.law) t ∧ ((L.law Set.univ)⁻¹ • L.law) (s ∩ Set.univ) = ((L.law Set.univ)⁻¹ • L.law) s * ((L.law Set.univ)⁻¹ • L.law) Set.univ ∧ ((L.law Set.univ)⁻¹ • L.law) (s ∩ ∅) = ((L.law Set.univ)⁻¹ • L.law) s * ((L.law Set.univ)⁻¹ • L.law) ∅) ∧ (∀ [Nontrivial R] [MeasurableSingletonClass α] (x : α) {s t : Set α}, MeasurableSet s → MeasurableSet t → (((Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law Set.univ)⁻¹ • (Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law) (s ∩ t) = (((Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law Set.univ)⁻¹ • (Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law) s * (((Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law Set.univ)⁻¹ • (Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law) t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {φ : α → β} {s t : Set β}, Measurable φ → MeasurableSet s → MeasurableSet t → ((((L.map φ).law Set.univ)⁻¹ • (L.map φ).law) (s ∩ t) = (((L.map φ).law Set.univ)⁻¹ • (L.map φ).law) s * (((L.map φ).law Set.univ)⁻¹ • (L.map φ).law) t ↔ ((L.law Set.univ)⁻¹ • L.law) ((φ ⁻¹' s) ∩ (φ ⁻¹' t)) = ((L.law Set.univ)⁻¹ • L.law) (φ ⁻¹' s) * ((L.law Set.univ)⁻¹ • L.law) (φ ⁻¹' t))) ∧ (∀ (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × β) ) {s : Set α} {t : Set β}, MeasurableSet s → MeasurableSet t → (((J.law Set.univ)⁻¹ • J.law) ((Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' t)) = ((J.fst.law Set.univ)⁻¹ • J.fst.law) s * ((J.snd.law Set.univ)⁻¹ • J.snd.law) t ↔ ((J.law Set.univ)⁻¹ • J.law) (s ×ˢ t) = ((J.law Set.univ)⁻¹ • J.law) (Prod.fst ⁻¹' s) * ((J.law Set.univ)⁻¹ • J.law) (Prod.snd ⁻¹' t))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) = ((L.law Set.univ)⁻¹ • L.law) s * ((L.law Set.univ)⁻¹ • L.law) t → MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (Set.indicator s (fun _ => (1 : ℝ))) * MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (Set.indicator t (fun _ => (1 : ℝ))) = MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (Set.indicator (s ∩ t) (fun _ => (1 : ℝ))) ∧ MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => Set.indicator s (fun _ => (1 : ℝ)) x * Set.indicator t (fun _ => (1 : ℝ)) x) = MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (Set.indicator (s ∩ t) (fun _ => (1 : ℝ)))) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) = ((L.law Set.univ)⁻¹ • L.law) s * ((L.law Set.univ)⁻¹ • L.law) t → Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (s ∩ t)) = Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s) * Conjectures.Bsd.RadcomMegaC07C08.rr (L.event t) / Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R) ∧ (((L.law Set.univ)⁻¹ • L.law) s).toReal = Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s) / Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R)) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) = ((L.law Set.univ)⁻¹ • L.law) s * ((L.law Set.univ)⁻¹ • L.law) t → (Disjoint s t → ((L.law Set.univ)⁻¹ • L.law) s = 0 ∨ ((L.law Set.univ)⁻¹ • L.law) t = 0) ∧ (s ⊆ t → ((L.law Set.univ)⁻¹ • L.law) s = 0 ∨ ((L.law Set.univ)⁻¹ • L.law) t = 1)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t u : Set α}, MeasurableSet s → MeasurableSet t → MeasurableSet u → ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) = ((L.law Set.univ)⁻¹ • L.law) s * ((L.law Set.univ)⁻¹ • L.law) t → ((L.law Set.univ)⁻¹ • L.law) ((s ∩ t) ∩ u) = ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) * ((L.law Set.univ)⁻¹ • L.law) u → ((L.law Set.univ)⁻¹ • L.law) (s ∩ t ∩ u) = ((L.law Set.univ)⁻¹ • L.law) s * ((L.law Set.univ)⁻¹ • L.law) t * ((L.law Set.univ)⁻¹ • L.law) u ∧ ((L.law Set.univ)⁻¹ • L.law) (s ∩ t ∩ uᶜ) = ((L.law Set.univ)⁻¹ • L.law) s * ((L.law Set.univ)⁻¹ • L.law) t * ((L.law Set.univ)⁻¹ • L.law) uᶜ))) := by
  classical
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L s t hs ht h
    have hl := flipLeft L hs ht h
    exact ⟨flipRight L hs ht h, hl, flipRight L hs.compl ht hl⟩
  · intro _ L s t hs ht h
    constructor
    · have e := congrArg ENNReal.toReal (measure_union_add_inter (μ := prob L) s ht)
      rw [ENNReal.toReal_add (probFin L _) (probFin L _),
        ENNReal.toReal_add (probFin L _) (probFin L _), h, ENNReal.toReal_mul] at e
      exact eq_sub_of_add_eq e
    · rw [add_assoc (prob L (s ∩ t) + prob L (s ∩ tᶜ)), splitMass L hs ht,
        splitMass L hs.compl ht, measure_add_measure_compl hs, mass L (lawNZ L)]
  · intro L s t h ht
    rw [h, ENNReal.toReal_mul]
    constructor
    · rw [div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel ht (probFin L t), mul_one]
    · exact mul_div_cancel_right₀ _ (ENNReal.toReal_pos ht (probFin L t)).ne'
  · intro _ L s
    rw [inter_self]
    constructor
    · intro h
      by_cases z : prob L s = 0
      · exact Or.inl z
      exact Or.inr ((ENNReal.mul_left_inj z (probFin L s)).mp (h.symm.trans (one_mul _).symm))
    · rintro (h | h) <;> rw [h] <;> simp
  · intro _ L s t
    simp [mass L (lawNZ L)]
  · intro _ _ x s t hs ht
    have point : ∀ v : Set α, MeasurableSet v →
        prob (Label.const R x) v = if x ∈ v then 1 else 0 := by
      intro v hv
      have he : (Label.const R x).event v = if x ∈ v then 1 else 0 := by
        unfold Label.const Label.ofEvent
        simp only []
        exact if_pos hv
      by_cases hx : x ∈ v
      · rw [if_pos hx] at he
        have e : (Label.const R x).law v = (Label.const R x).law univ := by
          rw [Label.law_apply _ hv, Label.law_apply _ MeasurableSet.univ, Label.event_univ, he]
        rw [if_pos hx, prob, Measure.smul_apply, e, smul_eq_mul,
          ENNReal.inv_mul_cancel (lawNZ _) (lawFin _)]
      · rw [if_neg hx] at he
        rw [if_neg hx, prob, Measure.smul_apply, Label.law_apply _ hv, he]
        simp [rr]
    rw [point _ (hs.inter ht), point s hs, point t ht]
    by_cases a : x ∈ s <;> by_cases b : x ∈ t <;> simp [a,b]
  · intro L f s t hf hs ht
    rw [mapMass L hf (hs.inter ht), mapMass L hf hs, mapMass L hf ht, preimage_inter]
  · intro J s t hs ht
    have hfst : J.fst = J.map Prod.fst := rfl
    have hsnd : J.snd = J.map Prod.snd := rfl
    rw [hfst, hsnd, mapMass J measurable_fst hs, mapMass J measurable_snd ht]
    rfl
  · intro L s t hs ht h
    have he : (fun x => s.indicator (fun _ => (1 : ℝ)) x * t.indicator (fun _ => (1 : ℝ)) x) =
        (s ∩ t).indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : x ∈ s <;> by_cases hy : x ∈ t <;> simp [hx, hy]
    rw [he, oneInt _ hs, oneInt _ ht, oneInt _ (hs.inter ht), h, ENNReal.toReal_mul]
    exact ⟨rfl, rfl⟩
  · intro _ L s t hs ht h
    refine ⟨?_, probEvent L hs⟩
    have e := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_mul, probEvent L (hs.inter ht), probEvent L hs, probEvent L ht] at e
    have hn : rr (1 : R) ≠ 0 := (dist_pos.mpr (one_ne_zero : (1 : R) ≠ 0)).ne'
    field_simp [hn] at e ⊢
    linarith
  · intro _ L s t h
    constructor
    · intro d
      rw [Set.disjoint_iff_inter_eq_empty.mp d, measure_empty] at h
      exact mul_eq_zero.mp h.symm
    · intro d
      rw [Set.inter_eq_self_of_subset_left d] at h
      by_cases z : prob L s = 0
      · exact Or.inl z
      exact Or.inr ((ENNReal.mul_right_inj z (probFin L s)).mp (h.symm.trans (mul_one _).symm))
  · intro L s t u hs ht hu h k
    have e := flipRight L (hs.inter ht) hu k
    rw [h] at k e
    exact ⟨k,e⟩
