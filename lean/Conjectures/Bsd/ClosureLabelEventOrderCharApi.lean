import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1


open MeasureTheory Filter Set
open scoped ENNReal Topology
open Conjectures.Bsd.RadcomMegaC07C08

namespace Gb97Aux

private lemma rr_eq_zero_iff {R : Type*} [MetricSpace R] [Zero R] (x : R) :
    rr x = 0 ↔ x = 0 := by
  simp [rr]

private lemma event_mul_self {R α : Type*} [Ring R] [MetricSpace R] [MeasurableSpace α]
    (L : Label R α) {s : Set α} (hs : MeasurableSet s) :
    L.event s * L.event s = L.event s := by
  rw [← L.event_inter hs hs, inter_self]

private lemma event_sdiff_eq {R α : Type*} [Ring R] [MetricSpace R] [MeasurableSpace α]
    (L : Label R α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s \ t) = L.event s - L.event s * L.event t := by
  rw [sdiff_eq, L.event_inter hs ht.compl, L.event_compl ht, mul_sub, mul_one]

private lemma event_union_eq {R α : Type*} [Ring R] [MetricSpace R] [MeasurableSpace α]
    (L : Label R α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s ∪ t) = L.event s + L.event t - L.event s * L.event t := by
  rw [← compl_compl (s ∪ t), compl_union, L.event_compl (hs.compl.inter ht.compl),
    L.event_inter hs.compl ht.compl, L.event_compl hs, L.event_compl ht,
    sub_mul, one_mul, mul_sub, mul_one]
  abel

private lemma event_sdiff_zero_iff {R α : Type*} [Ring R] [MetricSpace R] [MeasurableSpace α]
    (L : Label R α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s \ t) = 0 ↔ L.event s * L.event t = L.event s := by
  rw [event_sdiff_eq L hs ht, sub_eq_zero, eq_comm]

private lemma law_zero_iff_event_zero {R α : Type*} [Ring R] [MetricSpace R] [MeasurableSpace α]
    (L : Label R α) {s : Set α} (hs : MeasurableSet s) :
    L.law s = 0 ↔ L.event s = 0 := by
  rw [L.law_apply hs, ENNReal.ofReal_eq_zero]
  constructor
  · intro h
    have h0 : rr (L.event s) = 0 := le_antisymm h (rr_nonneg _)
    exact (rr_eq_zero_iff (L.event s)).mp h0
  · intro h
    simp [h, rr]

private lemma sdiff_law_zero_iff {R α : Type*} [Ring R] [MetricSpace R] [MeasurableSpace α]
    (L : Label R α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.law (s \ t) = 0 ↔ L.event s * L.event t = L.event s := by
  rw [law_zero_iff_event_zero L (hs.diff ht), event_sdiff_zero_iff L hs ht]

private lemma union_event_eq_add_iff {R α : Type*} [Ring R] [MetricSpace R] [MeasurableSpace α]
    (L : Label R α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s ∪ t) = L.event s + L.event t ↔ L.event s * L.event t = 0 := by
  rw [event_union_eq L hs ht]
  constructor
  · intro h
    have h1 : L.event s + L.event t = L.event s + L.event t + L.event s * L.event t :=
      sub_eq_iff_eq_add.mp h
    have h2 : (L.event s + L.event t) + 0 =
        (L.event s + L.event t) + L.event s * L.event t := by
      rw [add_zero]
      exact h1
    exact (add_left_cancel h2).symm
  · intro h
    rw [h, sub_zero]

private lemma inter_law_zero_iff {R α : Type*} [Ring R] [MetricSpace R] [MeasurableSpace α]
    (L : Label R α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.law (s ∩ t) = 0 ↔ L.event s * L.event t = 0 := by
  rw [law_zero_iff_event_zero L (hs.inter ht), L.event_inter hs ht]

private lemma prob_apply' {R α : Type*} [Ring R] [MetricSpace R] [MeasurableSpace α]
    (L : Label R α) (s : Set α) :
    ((L.law Set.univ)⁻¹ • L.law) s = (L.law Set.univ)⁻¹ * L.law s := by
  rw [smul_apply, smul_eq_mul]

private lemma subset_closure {R α : Type*} [Ring R] [MetricSpace R] [MeasurableSpace α]
    (L : Label R α) {s t : Set α} (h : s ⊆ t) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event s * L.event t = L.event s ∧ L.event t * L.event s = L.event s ∧
      L.law s ≤ L.law t ∧
      ((L.law Set.univ)⁻¹ • L.law) s ≤ ((L.law Set.univ)⁻¹ • L.law) t ∧
      rr (L.event s) ≤ rr (L.event t) := by
  have hev1 : L.event s * L.event t = L.event s := by
    rw [← L.event_inter hs ht, inter_eq_left.mpr h]
  have hev2 : L.event t * L.event s = L.event s := by
    rw [← L.event_inter ht hs, inter_eq_right.mpr h]
  have hlaw : L.law s ≤ L.law t := measure_mono h
  have hprob : ((L.law Set.univ)⁻¹ • L.law) s ≤ ((L.law Set.univ)⁻¹ • L.law) t := by
    rw [prob_apply' L s, prob_apply' L t]
    exact mul_le_mul_right hlaw _
  have hrr : rr (L.event s) ≤ rr (L.event t) := by
    rw [L.law_apply hs, L.law_apply ht] at hlaw
    exact (ENNReal.ofReal_le_ofReal_iff (rr_nonneg _)).mp hlaw
  exact ⟨hev1, hev2, hlaw, hprob, hrr⟩

private lemma law_univ_ne_top {R α : Type*} [Ring R] [MetricSpace R] [MeasurableSpace α]
    (L : Label R α) : L.law Set.univ ≠ ⊤ := by
  rw [L.law_apply MeasurableSet.univ, L.event_univ]
  exact ENNReal.ofReal_ne_top

private lemma law_univ_ne_zero {R α : Type*} [Ring R] [MetricSpace R] [MeasurableSpace α]
    [Nontrivial R] (L : Label R α) : L.law Set.univ ≠ 0 := by
  rw [L.law_apply MeasurableSet.univ, L.event_univ]
  intro h
  have hle : rr (1 : R) ≤ 0 := ENNReal.ofReal_eq_zero.mp h
  have h0 : rr (1 : R) = 0 := le_antisymm hle (rr_nonneg _)
  exact one_ne_zero ((rr_eq_zero_iff (1 : R)).mp h0)

end Gb97Aux

theorem Conjectures.Bsd.ClosureLabelEventOrderCharApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, s ⊆ t → MeasurableSet s → MeasurableSet t → L.event s * L.event t = L.event s ∧ L.event t * L.event s = L.event s ∧ L.law s ≤ L.law t ∧ ((L.law Set.univ)⁻¹ • L.law) s ≤ ((L.law Set.univ)⁻¹ • L.law) t ∧ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s) ≤ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → ((L.event (s \ t) = 0) ↔ (L.event s * L.event t = L.event s)) ∧ ((L.law (s \ t) = 0) ↔ (L.event s * L.event t = L.event s))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → ((L.event (s ∪ t) = L.event s + L.event t) ↔ (L.event s * L.event t = 0)) ∧ ((L.law (s ∩ t) = 0) ↔ (L.event s * L.event t = 0))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, s ⊆ t → MeasurableSet s → MeasurableSet t → L.law s = L.law t → L.law (t \ s) = 0 ∧ ((L.law Set.univ)⁻¹ • L.law) (t \ s) = 0 ∧ L.event (t \ s) = 0 ∧ Filter.Eventually (fun x => x ∈ s ↔ x ∈ t) (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, s ⊆ t → MeasurableSet s → MeasurableSet t → L.event s = L.event t → L.event (t \ s) = 0 ∧ L.law (t \ s) = 0) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → Disjoint s t → L.event s * L.event t = 0 ∧ L.law (s ∩ t) = 0) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → L.event s * L.event t = 0 → Filter.Eventually (fun x => ¬ (x ∈ s ∧ x ∈ t)) (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law))) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → ((L.event s = 1) ↔ (L.law sᶜ = 0)) ∧ ((L.event s = 1) ↔ (((L.law Set.univ)⁻¹ • L.law) sᶜ = 0)) ∧ ((L.event s = 1) ↔ (((L.law Set.univ)⁻¹ • L.law) s = 1)) ∧ ((L.event s = 0) ↔ (L.law s = 0)) ∧ ((L.event s = 0) ↔ (((L.law Set.univ)⁻¹ • L.law) s = 0))) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s t : Set α), ((((L.law Set.univ)⁻¹ • L.law) s ≤ ((L.law Set.univ)⁻¹ • L.law) t) ↔ (L.law s ≤ L.law t)) ∧ ((((L.law Set.univ)⁻¹ • L.law) s = ((L.law Set.univ)⁻¹ • L.law) t) ↔ (L.law s = L.law t))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, s ⊆ t → MeasurableSet s → MeasurableSet t → L.event tᶜ * L.event sᶜ = L.event tᶜ ∧ L.law tᶜ ≤ L.law sᶜ ∧ ((L.law Set.univ)⁻¹ • L.law) tᶜ ≤ ((L.law Set.univ)⁻¹ • L.law) sᶜ ∧ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event tᶜ) ≤ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event sᶜ)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → L.law (s ∩ t) ≤ L.law (s ∪ t) ∧ ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) ≤ ((L.law Set.univ)⁻¹ • L.law) (s ∪ t) ∧ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (s ∩ t)) ≤ Conjectures.Bsd.RadcomMegaC07C08.rr (L.event (s ∪ t)) ∧ L.event (s ∩ t) * L.event (s ∪ t) = L.event (s ∩ t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → s ∪ t = Set.univ → L.event s + L.event t = 1 + L.event s * L.event t ∧ L.law s + L.law t = L.law Set.univ + L.law (s ∩ t) ∧ ((L.law Set.univ)⁻¹ • L.law) s + ((L.law Set.univ)⁻¹ • L.law) t = ((L.law Set.univ)⁻¹ • L.law) Set.univ + ((L.law Set.univ)⁻¹ • L.law) (s ∩ t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → s ∩ t = ∅ → L.event (s ∪ t) = L.event s + L.event t ∧ L.law (s ∪ t) = L.law s + L.law t ∧ ((L.law Set.univ)⁻¹ • L.law) (s ∪ t) = ((L.law Set.univ)⁻¹ • L.law) s + ((L.law Set.univ)⁻¹ • L.law) t))) := by
  intro R hRing hMet α hMeas hSing
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L s t hst hs ht
    exact Gb97Aux.subset_closure L hst hs ht
  · intro L s t hs ht
    exact ⟨Gb97Aux.event_sdiff_zero_iff L hs ht, Gb97Aux.sdiff_law_zero_iff L hs ht⟩
  · intro L s t hs ht
    exact ⟨Gb97Aux.union_event_eq_add_iff L hs ht, Gb97Aux.inter_law_zero_iff L hs ht⟩
  · intro L s t hst hs ht hlaw
    have hdisj : Disjoint s (t \ s) := disjoint_sdiff_right
    have hun : s ∪ (t \ s) = t := union_sdiff_cancel hst
    have hadd : L.law s + L.law (t \ s) = L.law t := by
      have h := measure_union' (μ := L.law) hdisj hs
      rw [hun] at h
      exact h.symm
    have hsum : L.law s + L.law (t \ s) = L.law s + 0 := by
      rw [add_zero]
      exact hadd.trans hlaw.symm
    have hfin : L.law s ≠ ⊤ := by
      rw [L.law_apply hs]
      exact ENNReal.ofReal_ne_top
    have hdiff_law : L.law (t \ s) = 0 := (ENNReal.add_right_inj hfin).mp hsum
    have hdiff_prob : ((L.law Set.univ)⁻¹ • L.law) (t \ s) = 0 := by
      rw [Gb97Aux.prob_apply' L (t \ s), hdiff_law, mul_zero]
    have hdiff_event : L.event (t \ s) = 0 :=
      (Gb97Aux.law_zero_iff_event_zero L (ht.diff hs)).mp hdiff_law
    have hleft : ((L.law Set.univ)⁻¹ • L.law) (s \ t) = 0 := by
      rw [sdiff_eq_empty.mpr hst, measure_empty]
    refine ⟨hdiff_law, hdiff_prob, hdiff_event, ?_⟩
    change s =ᵐ[((L.law Set.univ)⁻¹ • L.law)] t
    rw [ae_eq_set]
    exact ⟨hleft, hdiff_prob⟩
  · intro L s t hst hs ht hev
    have hmul : L.event t * L.event s = L.event t := by
      have h2 : L.event t * L.event s = L.event s :=
        (Gb97Aux.subset_closure L hst hs ht).2.1
      rw [h2, hev]
    have hdiff_event : L.event (t \ s) = 0 :=
      (Gb97Aux.event_sdiff_zero_iff L ht hs).mpr hmul
    have hdiff_law : L.law (t \ s) = 0 :=
      (Gb97Aux.law_zero_iff_event_zero L (ht.diff hs)).mpr hdiff_event
    exact ⟨hdiff_event, hdiff_law⟩
  · intro L s t hs ht hdisj
    constructor
    · rw [← L.event_inter hs ht, hdisj.inter_eq, L.event_empty]
    · rw [hdisj.inter_eq, measure_empty]
  · intro L s t hs ht hmul
    have hmu : L.law (s ∩ t) = 0 := (Gb97Aux.inter_law_zero_iff L hs ht).mpr hmul
    have hnu : ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) = 0 := by
      rw [Gb97Aux.prob_apply' L (s ∩ t), hmu, mul_zero]
    rw [MeasureTheory.ae_iff]
    have hset : {x : α | ¬ ¬ (x ∈ s ∧ x ∈ t)} = s ∩ t := by
      ext x
      simp
    rw [hset]
    exact hnu
  · intro hNontriv
    haveI : Nontrivial R := hNontriv
    intro L s hs
    have hmu_ne0 : L.law Set.univ ≠ 0 := Gb97Aux.law_univ_ne_zero L
    have hmu_netop : L.law Set.univ ≠ ⊤ := Gb97Aux.law_univ_ne_top L
    have hc_ne0 : (L.law Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hmu_netop
    have h1 : L.event s = 1 ↔ L.law sᶜ = 0 := by
      rw [Gb97Aux.law_zero_iff_event_zero L hs.compl]
      rw [L.event_compl hs, sub_eq_zero, eq_comm]
    have h2 : L.event s = 1 ↔ ((L.law Set.univ)⁻¹ • L.law) sᶜ = 0 := by
      rw [h1, Gb97Aux.prob_apply' L sᶜ]
      constructor
      · intro h
        rw [h, mul_zero]
      · intro h
        rcases mul_eq_zero.mp h with hc | hmu
        · exact absurd hc hc_ne0
        · exact hmu
    have hprob_univ : ((L.law Set.univ)⁻¹ • L.law) Set.univ = 1 := by
      rw [Gb97Aux.prob_apply' L Set.univ]
      exact ENNReal.inv_mul_cancel hmu_ne0 hmu_netop
    have hnu_add : ((L.law Set.univ)⁻¹ • L.law) s +
        ((L.law Set.univ)⁻¹ • L.law) sᶜ = 1 := by
      have h := measure_add_measure_compl (μ := ((L.law Set.univ)⁻¹ • L.law)) hs
      rwa [hprob_univ] at h
    have hcomp_iff : ((L.law Set.univ)⁻¹ • L.law) s = 1 ↔
        ((L.law Set.univ)⁻¹ • L.law) sᶜ = 0 := by
      constructor
      · intro h
        rw [h] at hnu_add
        have h1b : (1 : ℝ≥0∞) + ((L.law Set.univ)⁻¹ • L.law) sᶜ = 1 + 0 := by
          simpa using hnu_add
        exact (ENNReal.add_right_inj (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mp h1b
      · intro h
        rw [h, add_zero] at hnu_add
        exact hnu_add
    have h3 : L.event s = 1 ↔ ((L.law Set.univ)⁻¹ • L.law) s = 1 :=
      h2.trans hcomp_iff.symm
    have h4 : L.event s = 0 ↔ L.law s = 0 :=
      (Gb97Aux.law_zero_iff_event_zero L hs).symm
    have h5 : L.event s = 0 ↔ ((L.law Set.univ)⁻¹ • L.law) s = 0 := by
      rw [h4, Gb97Aux.prob_apply' L s]
      constructor
      · intro h
        rw [h, mul_zero]
      · intro h
        rcases mul_eq_zero.mp h with hc | hmu
        · exact absurd hc hc_ne0
        · exact hmu
    exact ⟨h1, h2, h3, h4, h5⟩
  · intro hNontriv
    haveI : Nontrivial R := hNontriv
    intro L s t
    have hmu_ne0 : L.law Set.univ ≠ 0 := Gb97Aux.law_univ_ne_zero L
    have hmu_netop : L.law Set.univ ≠ ⊤ := Gb97Aux.law_univ_ne_top L
    have hc_ne0 : (L.law Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hmu_netop
    have hc_netop : (L.law Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hmu_ne0
    constructor
    · rw [Gb97Aux.prob_apply' L s, Gb97Aux.prob_apply' L t]
      exact ENNReal.mul_le_mul_iff_right hc_ne0 hc_netop
    · rw [Gb97Aux.prob_apply' L s, Gb97Aux.prob_apply' L t]
      exact ENNReal.mul_right_inj hc_ne0 hc_netop
  · intro L s t hst hs ht
    have hcomp : tᶜ ⊆ sᶜ := compl_subset_compl.mpr hst
    have h := Gb97Aux.subset_closure L hcomp ht.compl hs.compl
    exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · intro L s t hs ht
    have hsub : s ∩ t ⊆ s ∪ t := fun x hx => Or.inl hx.1
    have h := Gb97Aux.subset_closure L hsub (hs.inter ht) (hs.union ht)
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2, h.1⟩
  · intro L s t hs ht huniv
    have hev : L.event s + L.event t = 1 + L.event s * L.event t := by
      have hu := Gb97Aux.event_union_eq L hs ht
      rw [huniv, L.event_univ] at hu
      have h1 : 1 + L.event s * L.event t = L.event s + L.event t := by
        rw [hu, sub_add_cancel]
      exact h1.symm
    have hlaw : L.law s + L.law t = L.law Set.univ + L.law (s ∩ t) := by
      have h := measure_union_add_inter (μ := L.law) s ht
      rw [huniv] at h
      exact h.symm
    have hprob : ((L.law Set.univ)⁻¹ • L.law) s + ((L.law Set.univ)⁻¹ • L.law) t =
        ((L.law Set.univ)⁻¹ • L.law) Set.univ +
          ((L.law Set.univ)⁻¹ • L.law) (s ∩ t) := by
      have h := measure_union_add_inter (μ := ((L.law Set.univ)⁻¹ • L.law)) s ht
      rw [huniv] at h
      exact h.symm
    exact ⟨hev, hlaw, hprob⟩
  · intro L s t hs ht hinter
    have hdisj : Disjoint s t := disjoint_iff_inter_eq_empty.mpr hinter
    have hev : L.event (s ∪ t) = L.event s + L.event t := by
      rw [Gb97Aux.event_union_eq L hs ht]
      have hprod : L.event s * L.event t = 0 := by
        rw [← L.event_inter hs ht, hinter, L.event_empty]
      rw [hprod, sub_zero]
    have hlaw : L.law (s ∪ t) = L.law s + L.law t :=
      measure_union' hdisj hs
    have hprob : ((L.law Set.univ)⁻¹ • L.law) (s ∪ t) =
        ((L.law Set.univ)⁻¹ • L.law) s + ((L.law Set.univ)⁻¹ • L.law) t :=
      measure_union' (μ := ((L.law Set.univ)⁻¹ • L.law)) hdisj hs
    exact ⟨hev, hlaw, hprob⟩
