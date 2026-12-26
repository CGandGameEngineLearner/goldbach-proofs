import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open MeasureTheory Conjectures.Bsd.RadcomMegaC07C08

private theorem totalLabel {R X : Type} [Ring R] [MetricSpace R] [MeasurableSpace X]
    (L : Label R X) : L.law Set.univ = ENNReal.ofReal (rr (1 : R)) := by
  rw [L.law_apply MeasurableSet.univ, L.event_univ]

local instance finiteLabelLaw {R X : Type} [Ring R] [MetricSpace R] [MeasurableSpace X]
    (L : Label R X) : IsFiniteMeasure L.law :=
  ⟨by rw [totalLabel]; exact ENNReal.ofReal_lt_top⟩

theorem Conjectures.Bsd.ClosureLabelProdMeasureMarginalApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [MeasurableSpace α] [MeasurableSpace β], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label R β) {s : Set α} {t : Set β}, MeasurableSet s → MeasurableSet t → (MeasureTheory.Measure.prod L.law M.law) (s ×ˢ t) = L.law s * M.law t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label R β), (MeasureTheory.Measure.prod L.law M.law) Set.univ = ENNReal.ofReal (Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R)) * ENNReal.ofReal (Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label R β), MeasureTheory.Measure.map Prod.fst (MeasureTheory.Measure.prod L.law M.law) = M.law Set.univ • L.law ∧ MeasureTheory.Measure.map Prod.snd (MeasureTheory.Measure.prod L.law M.law) = L.law Set.univ • M.law) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label R β) (s : Set α) (t : Set β), (MeasureTheory.Measure.map Prod.fst (MeasureTheory.Measure.prod L.law M.law)) s = M.law Set.univ * L.law s ∧ (MeasureTheory.Measure.map Prod.snd (MeasureTheory.Measure.prod L.law M.law)) t = L.law Set.univ * M.law t) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label R β) {s : Set α} {t : Set β}, MeasurableSet s → MeasurableSet t → (((MeasureTheory.Measure.prod L.law M.law) Set.univ)⁻¹ • (MeasureTheory.Measure.prod L.law M.law)) (s ×ˢ t) = ((L.law Set.univ)⁻¹ • L.law) s * ((M.law Set.univ)⁻¹ • M.law) t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label R β) {s : Set α} {t : Set β}, MeasurableSet s → MeasurableSet t → ∀ (c : ENNReal), MeasureTheory.lintegral (MeasureTheory.Measure.prod L.law M.law) (Set.indicator (s ×ˢ t) (fun _ => c)) = c * (L.law s * M.law t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label R β) (c : ℝ), MeasureTheory.integral (MeasureTheory.Measure.prod L.law M.law) (fun _ => c) = (Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R) * Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R)) • c) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label R β) {s u : Set α} {t v : Set β}, MeasurableSet s → MeasurableSet t → MeasurableSet u → MeasurableSet v → (MeasureTheory.Measure.restrict (MeasureTheory.Measure.prod L.law M.law) (s ×ˢ t)) (u ×ˢ v) = L.law (u ∩ s) * M.law (v ∩ t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label R β) {s u : Set α} {t v : Set β}, s ⊆ u → t ⊆ v → (MeasureTheory.Measure.prod L.law M.law) (s ×ˢ t) ≤ (MeasureTheory.Measure.prod L.law M.law) (u ×ˢ v) ∧ (MeasureTheory.Measure.prod L.law M.law) (∅ ×ˢ t) = 0 ∧ (MeasureTheory.Measure.prod L.law M.law) (s ×ˢ ∅) = 0) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label R β) {s : Set α}, MeasurableSet s → L.law sᶜ = 0 → Filter.Eventually (fun p => p.1 ∈ s) (MeasureTheory.ae (MeasureTheory.Measure.prod L.law M.law)) ∧ ∀ {t : Set β}, MeasurableSet t → M.law tᶜ = 0 → Filter.Eventually (fun p => p.2 ∈ t) (MeasureTheory.ae (MeasureTheory.Measure.prod L.law M.law))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label R β) {s : Set α} {t : Set β}, MeasurableSet s → MeasurableSet t → (MeasureTheory.Measure.prod L.law M.law) (s ×ˢ t) + (MeasureTheory.Measure.prod L.law M.law) (sᶜ ×ˢ t) = (MeasureTheory.Measure.prod L.law M.law) (Set.univ ×ˢ t)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label R β) {g : α → ENNReal}, Measurable g → MeasureTheory.lintegral (MeasureTheory.Measure.prod L.law M.law) (fun p => g p.1) = M.law Set.univ * MeasureTheory.lintegral L.law g ∧ ∀ {h : β → ENNReal}, Measurable h → MeasureTheory.lintegral (MeasureTheory.Measure.prod L.law M.law) (fun p => h p.2) = L.law Set.univ * MeasureTheory.lintegral M.law h))) := by
  intro R _ _ α β _ _
  have mass (L : Label R α) (M : Label R β) :
      (L.law.prod M.law) Set.univ = L.law Set.univ * M.law Set.univ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L M s t _ _
    exact Measure.prod_prod s t
  · intro L M
    rw [mass, totalLabel, totalLabel]
  · intro L M
    constructor <;> simp
  · intro L M s t
    simp only [Measure.map_fst_prod, Measure.map_snd_prod, Measure.smul_apply, smul_eq_mul,
      and_self]
    <;> simp
  · intro _ L M s t _ _
    simp only [Measure.smul_apply, smul_eq_mul, mass, Measure.prod_prod, totalLabel]
    rw [← pow_two, ENNReal.inv_pow, pow_two]
    ac_rfl
  · intro L M s t hs ht c
    rw [lintegral_indicator_const (hs.prod ht), Measure.prod_prod]
  · intro L M c
    have hn : 0 ≤ rr (1 : R) := dist_nonneg
    rw [integral_const, measureReal_def, mass, totalLabel, totalLabel,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hn]
  · intro L M s u t v hs ht hu hv
    rw [Measure.restrict_apply (hu.prod hv), Set.prod_inter_prod, Measure.prod_prod]
  · intro L M s u t v hs ht
    exact ⟨measure_mono (Set.prod_mono hs ht), by simp, by simp⟩
  · intro L M s hs hz
    constructor
    · rw [ae_iff]
      change (L.law.prod M.law) (Prod.fst ⁻¹' sᶜ) = 0
      rw [← Set.prod_univ, Measure.prod_prod, hz, zero_mul]
    · intro t ht ht0
      rw [ae_iff]
      change (L.law.prod M.law) (Prod.snd ⁻¹' tᶜ) = 0
      rw [← Set.univ_prod, Measure.prod_prod, ht0, mul_zero]
  · intro L M s t hs ht
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, ← add_mul,
      measure_add_measure_compl hs]
  · intro L M g hg
    constructor
    · rw [← lintegral_map hg measurable_fst, Measure.map_fst_prod, lintegral_smul_measure,
        smul_eq_mul]
    · intro h hh
      rw [← lintegral_map hh measurable_snd, Measure.map_snd_prod, lintegral_smul_measure,
        smul_eq_mul]
