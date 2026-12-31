import Mathlib

theorem dq_dom {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Δ : Subgroup G) [DiscreteTopology Δ] [TopologicalSpace Y] (p : G → Y)
    (hpc : Continuous p) (hpo : IsOpenMap p) (hpΔ : ∀ x y, p x = p y ↔ x*y⁻¹ ∈ Δ) :
    ∃ D : Set G, MeasurableSet D ∧ (∀ x, ∃ f ∈ D, p f = p x) ∧ Set.InjOn p D := by
  classical
  obtain ⟨W, hW, hWΔ⟩ : ∃ W : Set G, IsOpen W ∧ Subtype.val ⁻¹' W = ({1} : Set Δ) :=
    isOpen_induced_iff.1 (isOpen_discrete ({1} : Set Δ))
  have h1W : (1 : G) ∈ W := by
    have : (1 : Δ) ∈ Subtype.val ⁻¹' W := by rw [hWΔ]; rfl
    exact this
  obtain ⟨U, hU, hUW⟩ := exists_nhds_split_inv (hW.mem_nhds h1W)
  obtain ⟨U', hU'U, hU'o, h1U'⟩ := mem_nhds_iff.1 hU
  let V : G → Set G := fun x => (fun y => y * x⁻¹) ⁻¹' U'
  have hVo : ∀ x, IsOpen (V x) := fun x => hU'o.preimage (continuous_mul_const x⁻¹)
  have hVi : ∀ x, Set.InjOn p (V x) := by
    intro x y hy z hz h
    have h2 : y * x⁻¹ / (z * x⁻¹) ∈ W := hUW _ (hU'U hy) _ (hU'U hz)
    have h3 : y * x⁻¹ / (z * x⁻¹) = y * z⁻¹ := by
      rw [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    rw [h3] at h2
    have h4 : (⟨y * z⁻¹, (hpΔ y z).1 h⟩ : Δ) ∈ Subtype.val ⁻¹' W := h2
    rw [hWΔ] at h4
    exact mul_inv_eq_one.1 (congrArg Subtype.val h4)
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds (f := V) (fun x =>
    (hVo x).mem_nhds (by show x * x⁻¹ ∈ U'; rw [mul_inv_cancel]; exact h1U'))
  have hsne : s.Nonempty := by
    have h2 : (1 : G) ∈ ⋃ x ∈ s, V x := by rw [hcov]; trivial
    obtain ⟨x, hx, -⟩ := Set.mem_iUnion₂.1 h2
    exact ⟨x, hx⟩
  obtain ⟨e, rfl⟩ := hs.exists_eq_range hsne
  have hcov' : ∀ x, ∃ n, x ∈ V (e n) := by
    intro x
    have h2 : x ∈ ⋃ x ∈ Set.range e, V x := by rw [hcov]; trivial
    obtain ⟨_, ⟨n, rfl⟩, h3⟩ := Set.mem_iUnion₂.1 h2
    exact ⟨n, h3⟩
  let D : Set G := ⋃ n, (V (e n) \ ⋃ j, ⋃ _ : j < n, p ⁻¹' (p '' V (e j)))
  have hD : ∀ x, x ∈ D ↔ ∃ n, x ∈ V (e n) ∧ ∀ j < n, p x ∉ p '' V (e j) := by
    intro x
    simp only [D, Set.mem_iUnion, Set.mem_sdiff, Set.mem_preimage, not_exists]
  refine ⟨D, ?_, ?_, ?_⟩
  · refine MeasurableSet.iUnion fun n => (hVo _).measurableSet.diff ?_
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      ((hpo _ (hVo _)).preimage hpc).measurableSet
  · intro x
    have hex : ∃ n, p x ∈ p '' V (e n) := by
      obtain ⟨n, hn⟩ := hcov' x
      exact ⟨n, x, hn, rfl⟩
    obtain ⟨f, hf, hfx⟩ := Nat.find_spec hex
    exact ⟨f, (hD f).2 ⟨_, hf, fun j hj => by rw [hfx]; exact Nat.find_min hex hj⟩, hfx⟩
  · intro x hx y hy h
    obtain ⟨n, hn, hn'⟩ := (hD x).1 hx
    obtain ⟨k, hk, hk'⟩ := (hD y).1 hy
    have h2 : n = k := by
      rcases lt_trichotomy n k with h3 | h3 | h3
      · exact absurd ⟨x, hn, h⟩ (hk' n h3)
      · exact h3
      · exact absurd ⟨y, hk, h.symm⟩ (hn' k h3)
    subst h2
    exact hVi _ hn hk h

theorem dq_fund {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (Δ : Subgroup G) (m : MeasureTheory.Measure G)
    (p : G → Y) (hpΔ : ∀ x y, p x = p y ↔ x*y⁻¹ ∈ Δ) (D : Set G) (hDm : MeasurableSet D)
    (hD1 : ∀ x, ∃ f ∈ D, p f = p x) (hD2 : Set.InjOn p D) :
    MeasureTheory.IsFundamentalDomain Δ D m := by
  refine MeasureTheory.IsFundamentalDomain.mk' hDm.nullMeasurableSet fun x => ?_
  obtain ⟨f, hf, hfx⟩ := hD1 x
  refine ⟨⟨f * x⁻¹, (hpΔ _ _).1 hfx⟩, ?_, fun γ hγ => ?_⟩
  · show f * x⁻¹ * x ∈ D
    rwa [inv_mul_cancel_right]
  · have h1 : p (γ.val * x) = p x := (hpΔ _ _).2 (by rw [mul_inv_cancel_right]; exact γ.2)
    have h2 : γ.val * x = f := hD2 hγ hf (h1.trans hfx.symm)
    apply Subtype.ext
    show γ.val = f * x⁻¹
    rw [← h2, mul_inv_cancel_right]

open Pointwise in
theorem dq_main {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Δ : Subgroup G) [DiscreteTopology Δ] (m : MeasureTheory.Measure G)
    [MeasureTheory.Measure.IsHaarMeasure m] [MeasureTheory.Measure.IsMulRightInvariant m]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] (p : G → Y)
    (hq : Topology.IsQuotientMap p) (hpo : IsOpenMap p) (hpΔ : ∀ x y, p x = p y ↔ x*y⁻¹ ∈ Δ)
    (R : G → Y → Y) (hR : ∀ g x, R g (p x) = p (x*g)) :
    ∃ μ : MeasureTheory.Measure Y,
      MeasureTheory.IsFiniteMeasureOnCompacts μ ∧
      MeasureTheory.Measure.IsOpenPosMeasure μ ∧
      (∀ g, MeasureTheory.MeasurePreserving (R g) μ μ) ∧
      (∀ U : Set G, IsOpen U → Set.InjOn p U → μ (p '' U) = m U) ∧
      (∀ C : Set G, IsCompact C → μ (p '' C) ≤ m C) := by
  classical
  have hpc := hq.continuous
  have hcount : Countable Δ := countable_of_Lindelof_of_discrete
  obtain ⟨D, hDm, hD1, hD2⟩ := dq_dom Δ p hpc hpo hpΔ
  have hF := dq_fund Δ m p hpΔ D hDm hD1 hD2
  let μ : MeasureTheory.Measure Y := MeasureTheory.Measure.map p (m.restrict D)
  have hμ : ∀ A : Set Y, MeasurableSet A → μ A = m (p ⁻¹' A ∩ D) := fun A hA => by
    show MeasureTheory.Measure.map p (m.restrict D) A = _
    rw [MeasureTheory.Measure.map_apply hpc.measurable hA,
      MeasureTheory.Measure.restrict_apply (hpc.measurable hA)]
  have hinv : ∀ (γ : Δ) x, p (γ.val * x) = p x := fun γ x =>
    (hpΔ _ _).2 (by rw [mul_inv_cancel_right]; exact γ.2)
  have himg : ∀ A : Set G, p ⁻¹' (p '' A) ∩ D = ⋃ γ : Δ, (γ • A ∩ D) := by
    intro A
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨y, hy, h⟩, hx⟩
      refine ⟨⟨x * y⁻¹, (hpΔ _ _).1 h.symm⟩, Set.mem_smul_set.2 ⟨y, hy, ?_⟩, hx⟩
      exact inv_mul_cancel_right _ _
    · rintro ⟨γ, h, hx⟩
      obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.1 h
      exact ⟨⟨y, hy, (hinv γ y).symm⟩, hx⟩
  have hC : ∀ C : Set G, IsCompact C → μ (p '' C) ≤ m C := by
    intro C hC
    rw [hμ _ (hC.image hpc).isClosed.measurableSet, himg, hF.measure_eq_tsum C]
    exact MeasureTheory.measure_iUnion_le _
  have hlf : MeasureTheory.IsLocallyFiniteMeasure μ := by
    refine ⟨fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hq.surjective y
    obtain ⟨C, hCc, hCx⟩ := exists_compact_mem_nhds x
    exact ⟨p '' C, hpo.image_mem_nhds hCx, (hC C hCc).trans_lt hCc.measure_lt_top⟩
  refine ⟨μ, inferInstance, ⟨fun U hU hUne h0 => ?_⟩, fun g => ?_, fun U hU hUi => ?_, hC⟩
  · rw [hμ _ hU.measurableSet] at h0
    have h1 : m (p ⁻¹' U) = 0 := by
      refine hF.measure_zero_of_invariant _ (fun γ => ?_) h0
      ext x
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      show p ((γ⁻¹ : Δ).val * x) ∈ U ↔ p x ∈ U
      rw [hinv]
    obtain ⟨y, hy⟩ := hUne
    obtain ⟨x, rfl⟩ := hq.surjective y
    exact ((hU.preimage hpc).measure_pos m ⟨x, hy⟩).ne' h1
  · have hRc : Continuous (R g) := by
      rw [hq.continuous_iff]
      have : R g ∘ p = fun x => p (x*g) := funext (hR g)
      rw [this]
      exact hpc.comp (continuous_mul_const g)
    refine ⟨hRc.measurable, ?_⟩
    ext A hA
    rw [MeasureTheory.Measure.map_apply hRc.measurable hA, hμ _ (hRc.measurable hA), hμ _ hA]
    have hF' := dq_fund Δ m p hpΔ ((fun x => x * g) ⁻¹' D) (measurable_mul_const g hDm)
      (by
        intro x
        obtain ⟨f, hf, h⟩ := hD1 (x*g)
        refine ⟨f * g⁻¹, ?_, ?_⟩
        · show f * g⁻¹ * g ∈ D
          rwa [inv_mul_cancel_right]
        · rw [hpΔ] at h ⊢
          have h2 : f * g⁻¹ * x⁻¹ = f * (x*g)⁻¹ := by group
          rwa [h2])
      (by
        intro x hx y hy h
        refine mul_right_cancel (hD2 hx hy ?_)
        rw [← hR, ← hR, h])
    have h1 := hF.measure_set_eq hF' (A := p ⁻¹' (R g ⁻¹' A))
      (hpc.measurable (hRc.measurable hA)) (by
        intro γ
        ext x
        show R g (p (γ.val * x)) ∈ A ↔ R g (p x) ∈ A
        rw [hinv])
    rw [h1]
    have h2 : p ⁻¹' (R g ⁻¹' A) ∩ (fun x => x * g) ⁻¹' D = (fun x => x * g) ⁻¹' (p ⁻¹' A ∩ D) := by
      ext x
      show R g (p x) ∈ A ∧ _ ↔ p (x*g) ∈ A ∧ _
      rw [hR]
      rfl
    rw [h2, MeasureTheory.measure_preimage_mul_right]
  · rw [hμ _ (hpo U hU).measurableSet, himg, hF.measure_eq_tsum U]
    refine MeasureTheory.measure_iUnion ?_ fun γ => ?_
    · intro γ δ hne
      refine Set.disjoint_left.2 ?_
      rintro x ⟨h1, -⟩ ⟨h2, -⟩
      obtain ⟨y, hy, hyx⟩ := Set.mem_smul_set.1 h1
      obtain ⟨z, hz, hzx⟩ := Set.mem_smul_set.1 h2
      have e1 : γ.val * y = x := hyx
      have e2 : δ.val * z = x := hzx
      have h3 : y = z := hUi hy hz (by rw [← hinv γ y, ← hinv δ z, e1, e2])
      subst h3
      exact hne (Subtype.ext (mul_right_cancel (e1.trans e2.symm)))
    · refine MeasurableSet.inter ?_ hDm
      exact (hU.smul γ).measurableSet

theorem Conjectures.LanglandsBridges.BridgeV2DiscreteQuotientVolume : (by
  classical
  exact
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (Δ : Subgroup G) [DiscreteTopology Δ]
      (m : MeasureTheory.Measure G) [MeasureTheory.Measure.IsHaarMeasure m]
      [MeasureTheory.Measure.IsMulRightInvariant m],
    letI : MeasurableSpace (G ⧸ Δ) := borel _
    let p := fun g : G => (↑(g⁻¹) : G ⧸ Δ)
    let R := fun g : G => fun y : G ⧸ Δ => g⁻¹ • y
    Topology.IsQuotientMap p ∧
    (∀ x y, p x = p y ↔ x*y⁻¹ ∈ Δ) ∧
    (∀ g x, R g (p x) = p (x*g)) ∧
    ∃ μ : MeasureTheory.Measure (G ⧸ Δ),
      MeasureTheory.IsFiniteMeasureOnCompacts μ ∧
      MeasureTheory.Measure.IsOpenPosMeasure μ ∧
      (∀ g, MeasureTheory.MeasurePreserving (R g) μ μ) ∧
      (∀ U : Set G, IsOpen U → Set.InjOn p U → μ (p '' U) = m U) ∧
      (∀ C : Set G, IsCompact C → μ (p '' C) ≤ m C)) := by
  classical
  intro G _ _ _ _ _ _ _ _ Δ _ m _ _ p R
  have hp1 : ∀ x y, p x = p y ↔ x*y⁻¹ ∈ Δ := by
    intro x y
    show ((x⁻¹ : G) : G ⧸ Δ) = ((y⁻¹ : G) : G ⧸ Δ) ↔ _
    rw [QuotientGroup.eq, inv_inv]
  have hp2 : ∀ g x, R g (p x) = p (x*g) := by
    intro g x
    show ((g⁻¹ * x⁻¹ : G) : G ⧸ Δ) = (((x*g)⁻¹ : G) : G ⧸ Δ)
    rw [mul_inv_rev]
  have hq : Topology.IsQuotientMap p :=
    Topology.IsQuotientMap.comp (g := (QuotientGroup.mk : G → G ⧸ Δ)) isQuotientMap_quot_mk (Homeomorph.inv G).isQuotientMap
  have ho : IsOpenMap p := QuotientGroup.isOpenMap_coe.comp (Homeomorph.inv G).isOpenMap
  have hcl : IsClosed (Δ : Set G) := Subgroup.isClosed_of_discrete
  refine ⟨hq, hp1, hp2, ?_⟩
  exact @dq_main G (G ⧸ Δ) _ _ _ _ _ _ _ Δ _ m _ _ _ inferInstance (borel _) (@BorelSpace.mk _ _ (borel _) rfl) p hq ho hp1 R hp2
