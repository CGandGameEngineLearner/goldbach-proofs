import Mathlib

open Pointwise in
theorem cp_dom {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    (Γ U : Subgroup N) (hΓ : IsClosed (Γ : Set N)) (hU : IsOpen (U : Set N))
    (hUc : IsCompact (U : Set N)) (hΓU : Γ ⊓ U = ⊥) (F : Finset N) :
    ∃ D : Set N, IsOpen D ∧ IsCompact D ∧
      (∀ f ∈ F, ∀ x, x * f⁻¹ ∈ U → ∃ γ ∈ Γ, γ * x ∈ D) ∧
      ∀ x ∈ D, ∀ y ∈ D, x * y⁻¹ ∈ Γ → x = y := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨∅, isOpen_empty, isCompact_empty, fun f hf => absurd hf (Finset.notMem_empty f),
      fun x hx => absurd hx (Set.notMem_empty x)⟩
  | @insert f F hf ih =>
    obtain ⟨D, h1, h2, h3, h4⟩ := ih
    let V : Set N := (Homeomorph.mulRight f⁻¹) ⁻¹' (U : Set N)
    have hVo : IsOpen V := hU.preimage (Homeomorph.mulRight f⁻¹).continuous
    have hVc : IsCompact V := (Homeomorph.mulRight f⁻¹).isCompact_preimage.2 hUc
    have hV : ∀ x, x ∈ V ↔ x * f⁻¹ ∈ U := fun x => Iff.rfl
    let E : Set N := (Γ : Set N) * D
    have hEo : IsOpen E := h1.mul_left
    have hEc : IsClosed E := hΓ.mul_right_of_isCompact h2
    have hE : ∀ x y, y ∈ D → x * y⁻¹ ∈ Γ → x ∈ E := fun x y hy h =>
      Set.mem_mul.2 ⟨x * y⁻¹, h, y, hy, inv_mul_cancel_right _ _⟩
    refine ⟨D ∪ (V \ E), h1.union (hVo.sdiff hEc), h2.union (hVc.diff hEo), ?_, ?_⟩
    · intro g hg x hx
      rcases Finset.mem_insert.1 hg with rfl | hg
      · by_cases hxE : x ∈ E
        · obtain ⟨γ, hγ, d, hd, rfl⟩ := Set.mem_mul.1 hxE
          exact ⟨γ⁻¹, Γ.inv_mem hγ, Or.inl (by rwa [inv_mul_cancel_left])⟩
        · exact ⟨1, Γ.one_mem, Or.inr (by rw [one_mul]; exact ⟨hx, hxE⟩)⟩
      · obtain ⟨γ, hγ, h⟩ := h3 g hg x hx
        exact ⟨γ, hγ, Or.inl h⟩
    · rintro x (hx | hx) y (hy | hy) h
      · exact h4 x hx y hy h
      · refine absurd (hE y x hx ?_) hy.2
        have := Γ.inv_mem h
        rwa [mul_inv_rev, inv_inv] at this
      · exact absurd (hE x y hy h) hx.2
      · have h5 : x * y⁻¹ ∈ U := by
          have := U.mul_mem ((hV x).1 hx.1) (U.inv_mem ((hV y).1 hy.1))
          have h6 : x * f⁻¹ * (y * f⁻¹)⁻¹ = x * y⁻¹ := by group
          rwa [h6] at this
        have h7 : x * y⁻¹ ∈ Γ ⊓ U := ⟨h, h5⟩
        rw [hΓU, Subgroup.mem_bot] at h7
        exact mul_inv_eq_one.1 h7

theorem Conjectures.LanglandsBridges.BridgeV1CompactOpenPeriodDomain : (by
  classical
  exact
    ∀ (N : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
      [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
      [MeasurableSpace N] [BorelSpace N]
      (Γ U : Subgroup N) (C : Set N)
      (m : MeasureTheory.Measure N) [MeasureTheory.Measure.IsHaarMeasure m]
      [MeasureTheory.Measure.IsMulRightInvariant m],
    IsClosed (Γ : Set N) → IsOpen (U : Set N) → IsCompact (U : Set N) →
    Γ ⊓ U = ⊥ → IsCompact C → (∀ x : N, ∃ γ ∈ Γ, ∃ c ∈ C, x = γ*c) →
    ∃ (D : Set N) (r : N → D) (μ : MeasureTheory.Measure D),
      IsOpen D ∧ IsCompact D ∧ Continuous r ∧
      (∀ t : D, r t.val = t) ∧
      (∀ x, x * (r x).val⁻¹ ∈ Γ) ∧
      (∀ x y, r x = r y ↔ x*y⁻¹ ∈ Γ) ∧
      MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ s : Set D, MeasurableSet s → μ s * m D = m (Subtype.val '' s)) ∧
      (∀ g : N, MeasureTheory.MeasurePreserving (fun t : D => r (t.val*g)) μ μ) ∧
      (∀ (e : MulAut N), Continuous e → Continuous e.symm →
        (∀ x, e x ∈ Γ ↔ x ∈ Γ) → ∀ g : N,
        MeasureTheory.MeasurePreserving (fun t : D => r (e t.val*g)) μ μ)) := by
  classical
  intro N _ _ _ _ _ _ _ _ Γ U C m _ _ hΓ hU hUc hΓU hC hcov
  obtain ⟨F, -, hF⟩ := hC.elim_nhds_subcover
    (fun x => (Homeomorph.mulRight x⁻¹) ⁻¹' (U : Set N)) (fun x _ =>
      (hU.preimage (Homeomorph.mulRight x⁻¹).continuous).mem_nhds (by
        show x * x⁻¹ ∈ U
        rw [mul_inv_cancel]
        exact U.one_mem))
  obtain ⟨D, hDo, hDc, hD1, hD2⟩ := cp_dom Γ U hΓ hU hUc hΓU F
  have hex : ∀ x, ∃ d : D, x * d.val⁻¹ ∈ Γ := by
    intro x
    obtain ⟨γ, hγ, c, hc, rfl⟩ := hcov x
    obtain ⟨f, hf, hcf⟩ := Set.mem_iUnion₂.1 (hF hc)
    obtain ⟨δ, hδ, h⟩ := hD1 f hf c hcf
    refine ⟨⟨δ * c, h⟩, ?_⟩
    have : γ * c * (δ * c)⁻¹ = γ * δ⁻¹ := by group
    show γ * c * (δ * c)⁻¹ ∈ Γ
    rw [this]
    exact Γ.mul_mem hγ (Γ.inv_mem hδ)
  choose r hr using hex
  have hru : ∀ x (d : D), x * d.val⁻¹ ∈ Γ → r x = d := by
    intro x d h
    apply Subtype.ext
    apply hD2 _ (r x).2 _ d.2
    have h1 := Γ.mul_mem (Γ.inv_mem (hr x)) h
    have h2 : (x * (r x).val⁻¹)⁻¹ * (x * d.val⁻¹) = (r x).val * d.val⁻¹ := by group
    rwa [h2] at h1
  have hrD : ∀ t : D, r t.val = t := fun t => hru _ _ (by rw [mul_inv_cancel]; exact Γ.one_mem)
  have hriff : ∀ x y, r x = r y ↔ x * y⁻¹ ∈ Γ := by
    intro x y
    constructor
    · intro h
      have h1 := Γ.mul_mem (hr x) (Γ.inv_mem (hr y))
      rw [h] at h1
      have h2 : x * (r y).val⁻¹ * (y * (r y).val⁻¹)⁻¹ = x * y⁻¹ := by group
      rwa [h2] at h1
    · intro h
      refine hru _ _ ?_
      have h1 := Γ.mul_mem h (hr y)
      have h2 : x * y⁻¹ * (y * (r y).val⁻¹) = x * (r y).val⁻¹ := by group
      rwa [h2] at h1
  have hrc : Continuous r := by
    refine continuous_def.2 fun V hV => ?_
    have h1 : IsOpen (Subtype.val '' V : Set N) := hDo.isOpenMap_subtype_val V hV
    have h2 : r ⁻¹' V = ⋃ γ : Γ, (Homeomorph.mulLeft γ.val) ⁻¹' (Subtype.val '' V) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro h
        refine ⟨⟨_, Γ.inv_mem (hr x)⟩, r x, h, ?_⟩
        show (r x).val = (x * (r x).val⁻¹)⁻¹ * x
        group
      · rintro ⟨γ, d, hd, h⟩
        have h3 : d.val = γ.val * x := h
        have h4 : r x = d := by
          refine hru _ _ ?_
          rw [h3]
          have h5 : x * (γ.val * x)⁻¹ = γ.val⁻¹ := by group
          rw [h5]
          exact Γ.inv_mem γ.2
        rwa [h4]
    rw [h2]
    exact isOpen_iUnion fun γ => h1.preimage (Homeomorph.mulLeft γ.val).continuous
  have hDne : D.Nonempty := ⟨_, (r 1).2⟩
  have hm0 : m D ≠ 0 := (hDo.measure_pos m hDne).ne'
  have hmt : m D ≠ ⊤ := hDc.measure_lt_top.ne
  have hDm : MeasurableSet D := hDo.measurableSet
  let μ : MeasureTheory.Measure D := (m D)⁻¹ • m.comap Subtype.val
  have hμ : ∀ s : Set D, MeasurableSet s → μ s = (m D)⁻¹ * m (Subtype.val '' s) := by
    intro s hs
    show (m D)⁻¹ * (m.comap Subtype.val) s = _
    rw [(MeasurableEmbedding.subtype_coe hDm).comap_apply]
  have hdisc : DiscreteTopology Γ := by
    apply discreteTopology_of_isOpen_singleton_one
    have h1 : ({1} : Set Γ) = Subtype.val ⁻¹' (U : Set N) := by
      ext γ
      constructor
      · rintro rfl
        exact U.one_mem
      · intro h
        have h2 : γ.val ∈ Γ ⊓ U := ⟨γ.2, h⟩
        rw [hΓU, Subgroup.mem_bot] at h2
        exact Subtype.ext h2
    rw [h1]
    exact hU.preimage continuous_subtype_val
  have hcount : Countable Γ := countable_of_Lindelof_of_discrete
  have hmain : ∀ (e : MulAut N), Continuous e → Continuous e.symm →
        (∀ x, e x ∈ Γ ↔ x ∈ Γ) → ∀ g : N,
        MeasureTheory.MeasurePreserving (fun t : D => r (e t.val*g)) μ μ := by
    intro e he hes heΓ g
    let ψ : N → N := fun x => e x * g
    have hψ : Continuous ψ := he.mul continuous_const
    have hψm : ∀ (γ x : N), ψ (γ * x) = e γ * ψ x := fun γ x => by
      show e (γ * x) * g = e γ * (e x * g)
      rw [map_mul, mul_assoc]
    have fd1 : MeasureTheory.IsFundamentalDomain Γ D m := by
      refine MeasureTheory.IsFundamentalDomain.mk' hDm.nullMeasurableSet fun x => ?_
      refine ⟨⟨_, Γ.inv_mem (hr x)⟩, ?_, ?_⟩
      · show (x * (r x).val⁻¹)⁻¹ * x ∈ D
        have : (x * (r x).val⁻¹)⁻¹ * x = (r x).val := by group
        rw [this]
        exact (r x).2
      · intro γ hγ
        have h1 : r x = ⟨γ.val * x, hγ⟩ := hru _ _ (by
          show x * (γ.val * x)⁻¹ ∈ Γ
          have h5 : x * (γ.val * x)⁻¹ = γ.val⁻¹ := by group
          rw [h5]
          exact Γ.inv_mem γ.2)
        apply Subtype.ext
        show γ.val = (x * (r x).val⁻¹)⁻¹
        rw [h1]
        show γ.val = (x * (γ.val * x)⁻¹)⁻¹
        group
    have fd2 : MeasureTheory.IsFundamentalDomain Γ (ψ ⁻¹' D) m := by
      refine MeasureTheory.IsFundamentalDomain.mk' (hψ.measurable hDm).nullMeasurableSet fun x => ?_
      have h0 : ∀ γ : N, γ ∈ Γ → (ψ (γ * x) ∈ D ↔ e γ = (r (ψ x)).val * (ψ x)⁻¹) := by
        intro γ hγ
        rw [hψm]
        constructor
        · intro h
          have h1 : r (ψ x) = ⟨e γ * ψ x, h⟩ := hru _ _ (by
            show ψ x * (e γ * ψ x)⁻¹ ∈ Γ
            have h5 : ψ x * (e γ * ψ x)⁻¹ = (e γ)⁻¹ := by group
            rw [h5]
            exact Γ.inv_mem ((heΓ γ).2 hγ))
          rw [h1]
          show e γ = e γ * ψ x * (ψ x)⁻¹
          group
        · intro h
          rw [h, inv_mul_cancel_right]
          exact (r (ψ x)).2
      have h1 : e.symm ((r (ψ x)).val * (ψ x)⁻¹) ∈ Γ := by
        rw [← heΓ, MulEquiv.apply_symm_apply]
        have := Γ.inv_mem (hr (ψ x))
        rwa [mul_inv_rev, inv_inv] at this
      refine ⟨⟨_, h1⟩, (h0 _ h1).2 (e.apply_symm_apply _), fun γ hγ => ?_⟩
      apply Subtype.ext
      apply e.injective
      rw [(h0 _ γ.2).1 hγ]
      exact (e.apply_symm_apply _).symm
    have hT : Continuous fun x => r (ψ x) := hrc.comp hψ
    have step : ∀ s : Set D, MeasurableSet s →
        m (Subtype.val '' ((fun t : D => r (ψ t.val)) ⁻¹' s)) = m (ψ ⁻¹' (Subtype.val '' s)) := by
      intro s hs
      have h1 := fd1.measure_set_eq fd2 (A := (fun x => r (ψ x)) ⁻¹' s) (hT.measurable hs) (by
        intro γ
        ext x
        show r (ψ (γ.val * x)) ∈ s ↔ r (ψ x) ∈ s
        rw [(hriff (ψ (γ.val * x)) (ψ x)).2 (by
          rw [hψm, mul_inv_cancel_right]
          exact (heΓ _).2 γ.2)])
      have h2 : (Subtype.val '' ((fun t : D => r (ψ t.val)) ⁻¹' s) : Set N) =
          (fun x => r (ψ x)) ⁻¹' s ∩ D := by
        ext x
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨ht, t.2⟩
        · rintro ⟨h, hx⟩
          exact ⟨⟨x, hx⟩, h, rfl⟩
      have h3 : ψ ⁻¹' (Subtype.val '' s) = (fun x => r (ψ x)) ⁻¹' s ∩ ψ ⁻¹' D := by
        ext x
        constructor
        · rintro ⟨t, ht, h⟩
          refine ⟨?_, ?_⟩
          · show r (ψ x) ∈ s
            rw [← h, hrD]
            exact ht
          · show ψ x ∈ D
            rw [← h]
            exact t.2
        · rintro ⟨h, hx⟩
          exact ⟨r (ψ x), h, congrArg Subtype.val (hrD ⟨ψ x, hx⟩)⟩
      rw [h2, h3, h1]
    obtain ⟨c, hc⟩ : ∃ c : ENNReal, ∀ A : Set N, MeasurableSet A → m (ψ ⁻¹' A) = c * m A := by
      have hh : (MeasureTheory.Measure.map e m).IsHaarMeasure := e.isHaarMeasure_map m he hes
      have hc := MeasureTheory.Measure.isMulLeftInvariant_eq_smul (MeasureTheory.Measure.map e m) m
      refine ⟨((MeasureTheory.Measure.haarScalarFactor (MeasureTheory.Measure.map e m) m : NNReal) : ENNReal), fun A hA => ?_⟩
      have h1 : ψ ⁻¹' A = e ⁻¹' ((fun x => x * g) ⁻¹' A) := rfl
      have h2 : MeasurableSet ((fun x => x * g) ⁻¹' A) := measurable_mul_const g hA
      rw [h1, ← MeasureTheory.Measure.map_apply he.measurable h2]
      refine (congrArg (fun ν : MeasureTheory.Measure N => ν ((fun x => x * g) ⁻¹' A)) hc).trans ?_
      show (MeasureTheory.Measure.haarScalarFactor (MeasureTheory.Measure.map e m) m • m) _ = _
      rw [MeasureTheory.Measure.smul_apply, MeasureTheory.measure_preimage_mul_right]
      rfl
    have hc1 : c = 1 := by
      have h1 := step Set.univ MeasurableSet.univ
      rw [Set.preimage_univ, Set.image_univ, Subtype.range_coe, hc _ hDm] at h1
      have h2 : c * m D = 1 * m D := by rw [one_mul]; exact h1.symm
      exact (ENNReal.mul_left_inj hm0 hmt).1 h2
    have hTm : Measurable fun t : D => r (e t.val * g) := (hT.comp continuous_subtype_val).measurable
    refine ⟨hTm, ?_⟩
    ext s hs
    rw [MeasureTheory.Measure.map_apply hTm hs, hμ _ (hTm hs), hμ _ hs]
    congr 1
    refine (step s hs).trans ?_
    rw [hc _ ((MeasurableEmbedding.subtype_coe hDm).measurableSet_image.2 hs), hc1, one_mul]
  refine ⟨D, r, μ, hDo, hDc, hrc, hrD, hr, hriff, ⟨?_⟩, ?_, ?_, hmain⟩
  · rw [hμ _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
    exact ENNReal.inv_mul_cancel hm0 hmt
  · intro s hs
    rw [hμ _ hs, mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hm0 hmt, one_mul]
  · intro g
    exact hmain 1 continuous_id continuous_id (fun x => Iff.rfl) g
