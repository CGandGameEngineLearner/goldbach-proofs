import Mathlib

theorem Conjectures.LanglandsBridges.BridgeV1DiscardedCellCuspidalPeriods : (by
  classical
  exact
    ∀ (G H M I : Type) [Group G] [Group H] [MeasurableSpace M] [Countable I]
      (P : Subgroup G) (q : ↥P →* H) (c : ↥P →* ℂˣ)
      (F : G → H → ℂ) (B : Set M) (m : MeasureTheory.Measure M) (r : M → G)
      (Y T : I → Type) [∀ i, MeasurableSpace (Y i)] [∀ i, MeasurableSpace (T i)]
      (ν : ∀ i, MeasureTheory.Measure (Y i)) (κ : ∀ i, MeasureTheory.Measure (T i))
      [∀ i, MeasureTheory.IsProbabilityMeasure (ν i)] [∀ i, MeasureTheory.SigmaFinite (κ i)]
      (w : ∀ i, Y i → H) (π : ∀ i, Y i × T i → M) (a : ∀ i, T i → G)
      (p : ∀ i, Y i × T i → ↥P),
      MeasurableSet B →
      (∀ b : ↥P, ∀ g h, F (b.val * g) h = (c b : ℂ) * F g (h * q b)) →
      (∀ i g h, MeasureTheory.Integrable (fun y => F g (w i y * h)) (ν i) ∧
        (∫ y, F g (w i y * h) ∂(ν i)) = 0) →
      (∀ i, Measurable (π i)) →
      m.restrict B = MeasureTheory.Measure.sum
        (fun i => MeasureTheory.Measure.map (π i) ((ν i).prod (κ i))) →
      (∀ i, ∀ᵐ t ∂((ν i).prod (κ i)),
        r (π i t) = (p i t).val * a i t.2 ∧ q (p i t) = w i t.1 ∧ c (p i t) = 1) →
      ∀ g : G, MeasureTheory.Integrable (fun x => F (r x * g) 1) m →
      (∀ i, MeasureTheory.Integrable (fun t => F (r (π i t) * g) 1) ((ν i).prod (κ i)) ∧
        (∫ t, F (r (π i t) * g) 1 ∂((ν i).prod (κ i))) = 0) ∧
      (∫ x, B.indicator (fun t => F (r t * g) 1) x ∂m) = 0) := by
  classical
  intro G H M I _ _ _ _ P q c F B m r Y T _ _ ν κ _ _ w π a p hB ef van mp eq rel g hg
  let Z := fun x => F (r x * g) 1
  have h : MeasureTheory.Integrable Z (m.restrict B) := hg.restrict
  rw [eq] at h
  have hm := (MeasureTheory.integrable_sum_measure_iff.mp h).1
  have parts (i : I) : MeasureTheory.Integrable (fun t => F (r (π i t) * g) 1) ((ν i).prod (κ i)) ∧
      (∫ t, F (r (π i t) * g) 1 ∂((ν i).prod (κ i))) = 0 := by
    have hi : MeasureTheory.Integrable (fun t => F (r (π i t) * g) 1) ((ν i).prod (κ i)) :=
      (hm i).comp_measurable (mp i)
    have e : (fun t => F (r (π i t) * g) 1) =ᵐ[(ν i).prod (κ i)]
        fun t => F (a i t.2 * g) (w i t.1 * 1) := by
      filter_upwards [rel i] with t ht
      simp [ht.1,mul_assoc,ef,ht.2.1,ht.2.2]
    refine ⟨hi,?_⟩
    rw [MeasureTheory.integral_congr_ae e,MeasureTheory.integral_prod_symm _ (hi.congr e)]
    simp only [(show ∀ t, (∫ y, F (a i t * g) (w i y * 1) ∂ν i) = 0 from
      fun t => (van i _ _).2),MeasureTheory.integral_zero]
  refine ⟨parts,?_⟩
  rw [MeasureTheory.integral_indicator hB,eq,MeasureTheory.integral_sum_measure h]
  have hz (i : I) : (∫ x, Z x ∂MeasureTheory.Measure.map (π i) ((ν i).prod (κ i))) = 0 := by
    rw [MeasureTheory.integral_map (mp i).aemeasurable (hm i).aestronglyMeasurable]
    exact (parts i).2
  simp only [hz,tsum_zero]
