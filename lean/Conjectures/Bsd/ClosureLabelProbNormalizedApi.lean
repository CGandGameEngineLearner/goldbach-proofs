import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open MeasureTheory Conjectures.Bsd.RadcomMegaC07C08

theorem Conjectures.Bsd.ClosureLabelProbNormalizedApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Set α), ((L.law Set.univ)⁻¹ • L.law) s = L.law s / L.law Set.univ) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α), ((L.law Set.univ)⁻¹ • L.law) Set.univ = 1) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α), MeasureTheory.IsProbabilityMeasure ((L.law Set.univ)⁻¹ • L.law)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Set α), (((L.law Set.univ)⁻¹ • L.law) s).toReal = (L.law s).toReal / Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α), L.law Set.univ • ((L.law Set.univ)⁻¹ • L.law) = L.law) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α), MeasureTheory.ae ((L.law Set.univ)⁻¹ • L.law) = MeasureTheory.ae L.law) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β}, Measurable f → (((Conjectures.Bsd.RadcomMegaC07C08.Label.map L f).law Set.univ)⁻¹ • (Conjectures.Bsd.RadcomMegaC07C08.Label.map L f).law) = MeasureTheory.Measure.map f ((L.law Set.univ)⁻¹ • L.law)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, s ⊆ t → ((L.law Set.univ)⁻¹ • L.law) s ≤ ((L.law Set.univ)⁻¹ • L.law) t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s : Set α}, MeasurableSet s → ((L.law Set.univ)⁻¹ • L.law) s + ((L.law Set.univ)⁻¹ • L.law) sᶜ = ((L.law Set.univ)⁻¹ • L.law) Set.univ) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {s t : Set α}, Disjoint s t → MeasurableSet t → ((L.law Set.univ)⁻¹ • L.law) (s ∪ t) = ((L.law Set.univ)⁻¹ • L.law) s + ((L.law Set.univ)⁻¹ • L.law) t) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Finset α), ((L.law Set.univ)⁻¹ • L.law) ↑s = ∑ i ∈ s, ((L.law Set.univ)⁻¹ • L.law) {i}) ∧ (∀ [Nontrivial R] (x : α) {s : Set α}, MeasurableSet s → (((Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law Set.univ)⁻¹ • (Conjectures.Bsd.RadcomMegaC07C08.Label.const R x).law) s = @ite ENNReal (x ∈ s) (Classical.propDecidable _) 1 0) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Set α), ((L.law Set.univ)⁻¹ • L.law) s ≠ ⊤) ∧ (∀ [Nontrivial R] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (s : Set α), ((L.law Set.univ)⁻¹ • L.law) s ≤ 1) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α), ((L.law Set.univ)⁻¹ • L.law) ∅ = 0))) := by
  classical
  intro R _ _ α β _ _ _
  have mass {γ : Type} [MeasurableSpace γ] (L : Label R γ) :
      L.law Set.univ = ENNReal.ofReal (rr (1:R)) := by
    rw [L.law_apply MeasurableSet.univ,L.event_univ]
  have fin (L : Label R α) : L.law Set.univ ≠ ⊤ := by rw [mass];exact ENNReal.ofReal_ne_top
  have pos [Nontrivial R] : ENNReal.ofReal (rr (1:R)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (dist_pos.mpr one_ne_zero)).ne'
  have prob [Nontrivial R] (L : Label R α) :
      ((L.law Set.univ)⁻¹ • L.law) Set.univ = 1 := by
    rw [Measure.smul_apply,smul_eq_mul,mass,ENNReal.inv_mul_cancel pos ENNReal.ofReal_ne_top]
  have upper (L : Label R α) (s : Set α) : ((L.law Set.univ)⁻¹ • L.law) s ≤ 1 := by
    apply (measure_mono (Set.subset_univ s)).trans
    rw [Measure.smul_apply,smul_eq_mul]
    by_cases z : L.law Set.univ = 0
    · simp [z]
    exact (ENNReal.inv_mul_cancel z (fin L)).le
  have normed (L : Label R α) (s : Set α) :
      ((L.law Set.univ)⁻¹ • L.law) s = L.law s / L.law Set.univ := by
    rw [Measure.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  refine ⟨normed,@prob,fun {_} L => ⟨prob L⟩,?_,?_,?_,?_,
    fun _ _ _ h => measure_mono h,fun _ _ h => measure_add_measure_compl h,
    fun _ _ _ h m => measure_union h m,fun _ _ => sum_measure_singleton.symm,?_,
    fun L s => ne_top_of_le_ne_top ENNReal.one_ne_top (upper L s),fun {_} => upper,
    fun _ => measure_empty⟩
  · intro L s
    rw [normed,mass,ENNReal.toReal_div,ENNReal.toReal_ofReal (rr_nonneg _)]
  · intro L
    by_cases z : L.law Set.univ = 0
    · rw [Measure.measure_univ_eq_zero.mp z];simp
    rw [smul_smul,ENNReal.mul_inv_cancel z (fin L),one_smul]
  · intro L
    ext s
    rw [mem_ae_iff,mem_ae_iff,Measure.smul_apply,smul_eq_mul,mul_eq_zero]
    simp [fin]
  · intro L f h
    rw [mass,mass,Measure.map_smul _ h.aemeasurable,Label.map,dif_pos h]
    rfl
  intro _ x s hs
  rw [mass]
  change ((ENNReal.ofReal (rr (1:R)))⁻¹ •
    (ENNReal.ofReal (rr (1:R)) • Measure.dirac x)) s = _
  rw [smul_smul,ENNReal.inv_mul_cancel pos ENNReal.ofReal_ne_top,one_smul,Measure.dirac_apply' _ hs]
  by_cases h : x ∈ s <;> simp [h]
