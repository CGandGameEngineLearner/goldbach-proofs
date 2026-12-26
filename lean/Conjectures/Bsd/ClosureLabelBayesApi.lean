import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

namespace BayesApiAux

private lemma p1 {a b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    a / b = (a / c) * (c / b) := by
  field_simp

private lemma p2 {a b c d e : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hb : b ≠ 0) :
    (a / e) / (b / e) = ((a / c) / (b / d)) * (c / d) := by
  field_simp

private lemma p3 {R : Type} [Ring R] [MetricSpace R] {α β : Type}
    [instα : MeasurableSpace α] [MeasurableSpace β]
    (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (u : Finset β)
    (A : β → Set α) {t : Set α}
    (ht : MeasurableSet t) (hA : ∀ i ∈ u, MeasurableSet (A i))
    (hdisj : Set.PairwiseDisjoint (↑u) (fun i => t ∩ A i))
    (hunion : ⋃ i ∈ u, t ∩ A i = t)
    (hAi : ∀ i ∈ u, (L.law (A i)).toReal ≠ 0) :
    (L.law t).toReal = ∑ i ∈ u, ((L.law (t ∩ A i)).toReal / (L.law (A i)).toReal) * (L.law (A i)).toReal := by
  have hterm : ∀ i ∈ u,
      ((L.law (t ∩ A i)).toReal / (L.law (A i)).toReal) * (L.law (A i)).toReal
        = (L.law (t ∩ A i)).toReal := by
    intro i hi
    exact div_mul_cancel₀ _ (hAi i hi)
  rw [Finset.sum_congr rfl hterm]
  have hfinA : ∀ i ∈ u, L.law (A i) ≠ ⊤ := by
    intro i hi htop
    apply hAi i hi
    rw [htop]
    simp
  have hfin : ∀ i ∈ u, L.law (t ∩ A i) ≠ ⊤ := by
    intro i hi
    exact ne_top_of_le_ne_top (hfinA i hi) (MeasureTheory.measure_mono Set.inter_subset_right)
  have hm : ∀ i ∈ u, MeasurableSet (t ∩ A i) := fun i hi => ht.inter (hA i hi)
  have hmeas := MeasureTheory.measure_biUnion_finset (μ := L.law) hdisj hm
  rw [hunion] at hmeas
  have hto := congrArg ENNReal.toReal hmeas
  rw [ENNReal.toReal_sum hfin] at hto
  exact hto

private lemma p4 {R : Type} [Ring R] [MetricSpace R] {α β : Type}
    [instα : MeasurableSpace α] [MeasurableSpace β]
    (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (u : Finset β)
    (A : β → Set α) {t : Set α}
    (ht : MeasurableSet t) (hA : ∀ i ∈ u, MeasurableSet (A i))
    (hdisj : Set.PairwiseDisjoint (↑u) (fun i => t ∩ A i))
    (hunion : ⋃ i ∈ u, t ∩ A i = t)
    (htn : (L.law t).toReal ≠ 0) :
    ∑ i ∈ u, (L.law (t ∩ A i)).toReal / (L.law t).toReal = 1 := by
  have hm : ∀ i ∈ u, MeasurableSet (t ∩ A i) := fun i hi => ht.inter (hA i hi)
  have hmeas := MeasureTheory.measure_biUnion_finset (μ := L.law) hdisj hm
  rw [hunion] at hmeas
  have hlt : L.law t ≠ ⊤ := by
    intro h
    apply htn
    rw [h]
    simp
  have hfin : ∀ i ∈ u, L.law (t ∩ A i) ≠ ⊤ := by
    intro i hi
    exact ne_top_of_le_ne_top hlt (MeasureTheory.measure_mono Set.inter_subset_left)
  have hto : (L.law t).toReal = ∑ i ∈ u, (L.law (t ∩ A i)).toReal := by
    have h := congrArg ENNReal.toReal hmeas
    rwa [ENNReal.toReal_sum hfin] at h
  rw [← Finset.sum_div, ← hto, div_self htn]

end BayesApiAux

theorem Conjectures.Bsd.ClosureLabelBayesApi :
(∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, (L.law s).toReal ≠ 0 → (L.law t).toReal ≠ 0 → (L.law (s ∩ t)).toReal / (L.law t).toReal = ((L.law (t ∩ s)).toReal / (L.law s).toReal) * ((L.law s).toReal / (L.law t).toReal)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t e : Set α}, (L.law s).toReal ≠ 0 → (L.law t).toReal ≠ 0 → (L.law e).toReal ≠ 0 → (L.law (t ∩ e)).toReal ≠ 0 → ((L.law (s ∩ e)).toReal / (L.law e).toReal) / ((L.law (t ∩ e)).toReal / (L.law e).toReal) = (((L.law (e ∩ s)).toReal / (L.law s).toReal) / ((L.law (e ∩ t)).toReal / (L.law t).toReal)) * ((L.law s).toReal / (L.law t).toReal)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (u : Finset β) (A : β → Set α) {t : Set α}, MeasurableSet t → (∀ i ∈ u, MeasurableSet (A i)) → Set.PairwiseDisjoint (↑u) (fun i => t ∩ A i) → ⋃ i ∈ u, t ∩ A i = t → (∀ i ∈ u, (L.law (A i)).toReal ≠ 0) → (L.law t).toReal = ∑ i ∈ u, ((L.law (t ∩ A i)).toReal / (L.law (A i)).toReal) * (L.law (A i)).toReal) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (u : Finset β) (A : β → Set α) {t : Set α}, MeasurableSet t → (∀ i ∈ u, MeasurableSet (A i)) → Set.PairwiseDisjoint (↑u) (fun i => t ∩ A i) → ⋃ i ∈ u, t ∩ A i = t → (L.law t).toReal ≠ 0 → ∑ i ∈ u, (L.law (t ∩ A i)).toReal / (L.law t).toReal = 1)) := by
  intro R hRing hMet a b ha hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L s t hst hts
    simp only [Set.inter_comm t s]
    exact BayesApiAux.p1 hts hst
  · intro L s t e hs ht he hte
    simp only [Set.inter_comm e s, Set.inter_comm e t]
    exact BayesApiAux.p2 hs ht he hte
  · intro L u A t ht hA hdisj hunion hAi
    exact BayesApiAux.p3 L u A ht hA hdisj hunion hAi
  · intro L u A t ht hA hdisj hunion htn
    exact BayesApiAux.p4 L u A ht hA hdisj hunion htn
