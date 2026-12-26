import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open MeasureTheory Set Conjectures.Bsd.RadcomMegaC07C08

namespace IndAux

variable {R α β : Type} [Ring R] [MetricSpace R] [MeasurableSpace α] [MeasurableSpace β]

noncomputable abbrev prob (L : Label R α) : Measure α := (L.law univ)⁻¹ • L.law

lemma lawFin (L : Label R α) : L.law univ ≠ ⊤ := by
  rw [L.law_apply MeasurableSet.univ]
  exact ENNReal.ofReal_ne_top

lemma lawNZ [Nontrivial R] (L : Label R α) : L.law univ ≠ 0 := by
  rw [L.law_apply MeasurableSet.univ, L.event_univ]
  exact (ENNReal.ofReal_pos.mpr (dist_pos.mpr (one_ne_zero : (1 : R) ≠ 0))).ne'

lemma mass (L : Label R α) (hz : L.law univ ≠ 0) : prob L univ = 1 := by
  rw [prob, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hz (lawFin L)]

lemma probFin (L : Label R α) (s : Set α) : prob L s ≠ ⊤ := by
  have h : prob L univ ≤ 1 := by
    by_cases hz : L.law univ = 0
    · simp [prob, Measure.smul_apply, smul_eq_mul, hz]
    · exact (mass L hz).le
  exact ((measure_mono (subset_univ s)).trans_lt (h.trans_lt ENNReal.one_lt_top)).ne

lemma mapMass (L : Label R α) {f : α → β} (hf : Measurable f) {s : Set β}
    (hs : MeasurableSet s) : prob (L.map f) s = prob L (f ⁻¹' s) := by
  have hm : (L.map f).law = L.law.map f := by
    rw [Label.map, dif_pos hf] <;> rfl
  unfold prob
  rw [hm, Measure.smul_apply, Measure.smul_apply, Measure.map_apply hf hs,
    Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]

local instance (L : Label R α) : IsFiniteMeasure (prob L) :=
  ⟨lt_top_iff_ne_top.mpr (probFin L univ)⟩

lemma oneInt (μ : Measure α) {s : Set α} (hs : MeasurableSet s) :
    integral μ (fun x => s.indicator (fun _ => (1 : ℝ)) x) = (μ s).toReal :=
  integral_indicator_one hs

lemma intOK (L : Label R α) {s : Set α} (hs : MeasurableSet s) :
    Integrable (s.indicator (fun _ => (1 : ℝ))) (prob L) :=
  (integrable_const _).indicator hs

lemma evInt [Nontrivial R] (L : Label R α) {s : Set α} (hs : MeasurableSet s) :
    (L.event s = 1 → integral (prob L) (fun x => s.indicator (fun _ => (1 : ℝ)) x) = 1) ∧
    (L.event s = 0 → integral (prob L) (fun x => s.indicator (fun _ => (1 : ℝ)) x) = 0) := by
  rw [oneInt _ hs]
  constructor
  · intro he
    have eq : L.law s = L.law univ := by
      rw [L.law_apply hs, L.law_apply MeasurableSet.univ, L.event_univ, he]
    have eq' : prob L s = prob L univ := by
      rw [prob, Measure.smul_apply, Measure.smul_apply, eq]
    rw [eq', mass L (lawNZ L), ENNReal.toReal_one]
  · intro he
    rw [prob, Measure.smul_apply, L.law_apply hs, he]
    simp [rr]

end IndAux

open IndAux

theorem Conjectures.Bsd.ClosureLabelIndicatorIntegralApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [MeasurableSpace α] [MeasurableSpace β], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => Set.indicator s (fun _ => (1 : ℝ)) x) = (((L.law Set.univ)⁻¹ • L.law) s).toReal ∧ 0 ≤ MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => Set.indicator s (fun _ => (1 : ℝ)) x) ∧ MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => Set.indicator s (fun _ => (1 : ℝ)) x) ≤ (((L.law Set.univ)⁻¹ • L.law) Set.univ).toReal) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → MeasureTheory.integral L.law (fun x => Set.indicator s (fun _ => (1 : ℝ)) x) = (L.law s).toReal ∧ MeasureTheory.integral L.law (fun x => Set.indicator s (fun _ => (1 : ℝ)) x) = Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → ∀ (c : ℝ), MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => Set.indicator s (fun _ => c) x) = (((L.law Set.univ)⁻¹ • L.law) s).toReal • c ∧ MeasureTheory.integral L.law (fun x => Set.indicator s (fun _ => c) x) = Conjectures.Bsd.RadcomMegaC07C08.rr (L.event s) • c) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (c : ℝ), MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun _ => c) = c ∧ MeasureTheory.integral L.law (fun _ => c) = Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R) • c) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → Disjoint s t → MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => Set.indicator s (fun _ => (1 : ℝ)) x + Set.indicator t (fun _ => (1 : ℝ)) x) = (((L.law Set.univ)⁻¹ • L.law) s).toReal + (((L.law Set.univ)⁻¹ • L.law) t).toReal ∧ MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => Set.indicator (s ∪ t) (fun _ => (1 : ℝ)) x) = (((L.law Set.univ)⁻¹ • L.law) s).toReal + (((L.law Set.univ)⁻¹ • L.law) t).toReal) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => Set.indicator sᶜ (fun _ => (1 : ℝ)) x) = 1 - (((L.law Set.univ)⁻¹ • L.law) s).toReal ∧ MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => (1 : ℝ) - Set.indicator s (fun _ => (1 : ℝ)) x) = 1 - (((L.law Set.univ)⁻¹ • L.law) s).toReal) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => Set.indicator s (fun _ => (1 : ℝ)) x * Set.indicator t (fun _ => (1 : ℝ)) x) = (((L.law Set.univ)⁻¹ • L.law) (s ∩ t)).toReal ∧ MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => Set.indicator (s ∩ t) (fun _ => (1 : ℝ)) x) = (((L.law Set.univ)⁻¹ • L.law) (s ∩ t)).toReal) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => Set.indicator (s ∪ t) (fun _ => (1 : ℝ)) x) = (((L.law Set.univ)⁻¹ • L.law) s).toReal + (((L.law Set.univ)⁻¹ • L.law) t).toReal - (((L.law Set.univ)⁻¹ • L.law) (s ∩ t)).toReal) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {ι : Type} (s : ι → Set α), (∀ i, MeasurableSet (s i)) → ∀ (F : Finset ι), MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => ∑ i ∈ F, Set.indicator (s i) (fun _ => (1 : ℝ)) x) = ∑ i ∈ F, (((L.law Set.univ)⁻¹ • L.law) (s i)).toReal) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → (L.event s = 1 → MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => Set.indicator s (fun _ => (1 : ℝ)) x) = 1) ∧ (L.event s = 0 → MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => Set.indicator s (fun _ => (1 : ℝ)) x) = 0)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β}, Measurable f → ∀ {t : Set β}, MeasurableSet t → MeasureTheory.integral (((L.map f).law Set.univ)⁻¹ • (L.map f).law) (fun x => Set.indicator t (fun _ => (1 : ℝ)) x) = MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => Set.indicator (f ⁻¹' t) (fun _ => (1 : ℝ)) x) ∧ MeasureTheory.integral (L.map f).law (fun x => Set.indicator t (fun _ => (1 : ℝ)) x) = MeasureTheory.integral L.law (fun x => Set.indicator (f ⁻¹' t) (fun _ => (1 : ℝ)) x)) ∧ (∀ (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × β)) {s : Set α} {t : Set β}, MeasurableSet s → MeasurableSet t → MeasureTheory.integral ((J.fst.law Set.univ)⁻¹ • J.fst.law) (fun x => Set.indicator s (fun _ => (1 : ℝ)) x) = MeasureTheory.integral ((J.law Set.univ)⁻¹ • J.law) (fun x => Set.indicator (Prod.fst ⁻¹' s) (fun _ => (1 : ℝ)) x) ∧ MeasureTheory.integral ((J.snd.law Set.univ)⁻¹ • J.snd.law) (fun x => Set.indicator t (fun _ => (1 : ℝ)) x) = MeasureTheory.integral ((J.law Set.univ)⁻¹ • J.law) (fun x => Set.indicator (Prod.snd ⁻¹' t) (fun _ => (1 : ℝ)) x)) ∧ (∀ [Nontrivial R] (x : α) {s : Set α}, MeasurableSet s → MeasureTheory.integral (((Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law Set.univ)⁻¹ • (Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law) (fun x => Set.indicator s (fun _ => (1 : ℝ)) x) = @ite ℝ (x ∈ s) (Classical.propDecidable _) 1 0) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → ∀ (a b : ℝ), MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => a * Set.indicator s (fun _ => (1 : ℝ)) x + b * Set.indicator sᶜ (fun _ => (1 : ℝ)) x) = a * (((L.law Set.univ)⁻¹ • L.law) s).toReal + b * (((L.law Set.univ)⁻¹ • L.law) sᶜ).toReal) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → Filter.Eventually (fun x => x ∈ s ↔ x ∈ t) (MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law)) → MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => Set.indicator s (fun _ => (1 : ℝ)) x) = MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => Set.indicator t (fun _ => (1 : ℝ)) x)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, MeasurableSet s → MeasurableSet t → MeasureTheory.integral ((L.law Set.univ)⁻¹ • L.law) (fun x => Set.indicator s (fun y => Set.indicator t (fun _ => (1 : ℝ)) y) x) = (((L.law Set.univ)⁻¹ • L.law) (s ∩ t)).toReal))) := by
  classical
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L s hs
    rw [oneInt _ hs]
    exact ⟨rfl, ENNReal.toReal_nonneg, ENNReal.toReal_mono (probFin L univ)
      (measure_mono (subset_univ s))⟩
  · intro L s hs
    rw [oneInt _ hs, L.law_apply hs, ENNReal.toReal_ofReal (rr_nonneg _)]
    exact ⟨rfl, rfl⟩
  · intro L s hs c
    refine ⟨integral_indicator_const c hs, ?_⟩
    rw [integral_indicator_const c hs, Measure.real, L.law_apply hs,
      ENNReal.toReal_ofReal (rr_nonneg _)]
  · intro _ L c
    constructor
    · change integral (prob L) (fun _ => c) = c
      rw [integral_const, Measure.real, mass L (lawNZ L), ENNReal.toReal_one, one_smul]
    · rw [integral_const, Measure.real, L.law_apply MeasurableSet.univ,
        L.event_univ, ENNReal.toReal_ofReal (rr_nonneg _)]
  · intro L s t hs ht hd
    constructor
    · rw [integral_add (intOK L hs) (intOK L ht), oneInt _ hs, oneInt _ ht]
    · rw [oneInt _ (hs.union ht), measure_union hd ht,
        ENNReal.toReal_add (probFin L s) (probFin L t)]
  · intro _ L s hs
    have he : (prob L s).toReal + (prob L sᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (probFin L s) (probFin L sᶜ), measure_add_measure_compl hs,
        mass L (lawNZ L), ENNReal.toReal_one]
    have hc : (fun x => (1 : ℝ) - s.indicator (fun _ => (1 : ℝ)) x) =
        (sᶜ : Set α).indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [hc, oneInt _ hs.compl]
    exact ⟨eq_sub_of_add_eq (by rw [add_comm]; exact he),
      eq_sub_of_add_eq (by rw [add_comm]; exact he)⟩
  · intro L s t hs ht
    have he : (fun x => s.indicator (fun _ => (1 : ℝ)) x * t.indicator (fun _ => (1 : ℝ)) x) =
        (s ∩ t).indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : x ∈ s <;> by_cases hy : x ∈ t <;> simp [hx, hy]
    rw [he, oneInt _ (hs.inter ht)]
    exact ⟨rfl, rfl⟩
  · intro L s t hs ht
    rw [oneInt _ (hs.union ht), eq_sub_iff_add_eq,
      ← ENNReal.toReal_add (probFin L (s ∪ t)) (probFin L (s ∩ t)),
      measure_union_add_inter s ht, ENNReal.toReal_add (probFin L s) (probFin L t)]
  · intro L ι s hs F
    rw [integral_finsetSum F (f := fun i => (s i).indicator (fun _ => (1 : ℝ)))
      (fun i _ => intOK L (hs i))]
    exact Finset.sum_congr rfl fun i _ => oneInt _ (hs i)
  · intro _ L s hs
    exact evInt L hs
  · intro L f hf t ht
    have hm : (L.map f).law = L.law.map f := by
      rw [Label.map, dif_pos hf] <;> rfl
    simp only [oneInt _ ht, oneInt _ (hf ht)]
    exact ⟨congrArg ENNReal.toReal (mapMass L hf ht), by rw [hm, Measure.map_apply hf ht]⟩
  · intro J s t hs ht
    simp only [oneInt _ hs, oneInt _ ht, oneInt _ (measurable_fst hs : MeasurableSet
      ((Prod.fst : α × β → α) ⁻¹' s)), oneInt _ (measurable_snd ht : MeasurableSet
      ((Prod.snd : α × β → β) ⁻¹' t))]
    exact ⟨congrArg ENNReal.toReal (mapMass J measurable_fst hs),
      congrArg ENNReal.toReal (mapMass J measurable_snd ht)⟩
  · intro _ x s hs
    have he : (Label.const R x).event s = if x ∈ s then 1 else 0 := by
      simp [Label.const, Label.ofEvent, hs]
    by_cases hx : x ∈ s
    · rw [if_pos hx] at he ⊢
      exact (evInt (Label.const R x) hs).1 he
    · rw [if_neg hx] at he ⊢
      exact (evInt (Label.const R x) hs).2 he
  · intro L s hs a b
    rw [integral_add ((intOK L hs).const_mul a) ((intOK L hs.compl).const_mul b),
      integral_const_mul, integral_const_mul, oneInt _ hs, oneInt _ hs.compl]
  · intro L s t hs ht he
    apply integral_congr_ae
    filter_upwards [he] with x hx
    by_cases h : x ∈ s
    · simp [h, hx.mp h]
    · simp [h, mt hx.mpr h]
  · intro L s t hs ht
    have he : (fun x => s.indicator (fun y => t.indicator (fun _ => (1 : ℝ)) y) x) =
        (s ∩ t).indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : x ∈ s <;> by_cases hy : x ∈ t <;> simp [hx, hy]
    rw [he]
    exact oneInt _ (hs.inter ht)
