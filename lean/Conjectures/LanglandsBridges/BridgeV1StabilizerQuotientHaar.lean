import Mathlib

theorem Conjectures.LanglandsBridges.BridgeV1StabilizerQuotientHaar : (by
  classical
  exact
    ∀ (N H Y : Type) [Group N] [Group H]
      [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N] [LocallyCompactSpace N]
      [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
      [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
      [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
      [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
      [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
      (m : MeasureTheory.Measure N) [MeasureTheory.Measure.IsHaarMeasure m]
      (ν : MeasureTheory.Measure H) [MeasureTheory.Measure.IsHaarMeasure ν]
      (ι : H →* N) (s : Y → N) (C : H × Y ≃ₜ N),
      (∀ h y, C (h,y) = ι h * s y) →
      ∃! ξ : MeasureTheory.Measure Y,
        MeasureTheory.SigmaFinite ξ ∧ MeasureTheory.IsFiniteMeasureOnCompacts ξ ∧
        MeasureTheory.Measure.IsOpenPosMeasure ξ ∧
        MeasureTheory.MeasurePreserving C (ν.prod ξ) m ∧
        ∀ (A : Set H) (B : Set Y), MeasurableSet A → MeasurableSet B →
          m (C '' (A ×ˢ B)) = ν A * ξ B) := by
  classical
  intro N H Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m _ ν _ ι s C hC
  let μ₀ : MeasureTheory.Measure (H × Y) := m.map C.symm
  have hC_meas : Measurable C := C.continuous.measurable
  have hCs_meas : Measurable C.symm := C.symm.continuous.measurable
  have hμ₀_apply : ∀ (S : Set (H × Y)), MeasurableSet S → μ₀ S = m (C '' S) := by
    intro S hS
    rw [MeasureTheory.Measure.map_apply hCs_meas hS]
    congr 1
    ext n
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hn; exact ⟨C.symm n, hn, C.apply_symm_apply n⟩
    · rintro ⟨p, hp, rfl⟩; simpa using hp
  have hμ₀_fin : MeasureTheory.IsFiniteMeasureOnCompacts μ₀ := by
    refine ⟨fun K hK => ?_⟩
    rw [hμ₀_apply K hK.isClosed.measurableSet]
    exact (hK.image C.continuous).measure_lt_top
  have hμ₀_open : MeasureTheory.Measure.IsOpenPosMeasure μ₀ := by
    refine ⟨fun U hU hne => ?_⟩
    rw [hμ₀_apply U hU.measurableSet]
    have hopen : IsOpen (C '' U) := by
      have : C '' U = C.symm ⁻¹' U := by
        ext n; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨p, hp, hpn⟩ => by rwa [← hpn, C.symm_apply_apply],
               fun hn => ⟨C.symm n, hn, C.apply_symm_apply n⟩⟩
      rw [this]
      exact hU.preimage C.symm.continuous
    exact hopen.measure_ne_zero m (hne.image C)
  have hμ₀_inv : ∀ g : H, μ₀.map (fun p : H × Y => (g * p.1, p.2)) = μ₀ := by
    intro g
    have hmul_cont : Continuous (fun p : H × Y => (g * p.1, p.2)) := by fun_prop
    have hcomm : (fun p : H × Y => (g * p.1, p.2)) ∘ C.symm =
        C.symm ∘ (fun n : N => ι g * n) := by
      funext n
      apply C.injective
      change C (g * (C.symm n).1, (C.symm n).2) = C (C.symm (ι g * n))
      rw [hC, C.apply_symm_apply, map_mul, mul_assoc, ← hC, C.apply_symm_apply]
    calc μ₀.map (fun p : H × Y => (g * p.1, p.2))
        = m.map ((fun p : H × Y => (g * p.1, p.2)) ∘ C.symm) :=
          MeasureTheory.Measure.map_map hmul_cont.measurable hCs_meas
      _ = m.map (C.symm ∘ (fun n : N => ι g * n)) := by rw [hcomm]
      _ = (m.map (fun n : N => ι g * n)).map C.symm :=
          (MeasureTheory.Measure.map_map hCs_meas (continuous_const.mul continuous_id).measurable).symm
      _ = μ₀ := by rw [MeasureTheory.map_mul_left_eq_self m (ι g)]
  obtain ⟨K₀, hK₀_comp, hK₀_mem⟩ := exists_compact_mem_nhds (1 : H)
  have hK₀_meas : MeasurableSet K₀ := hK₀_comp.isClosed.measurableSet
  have hνK₀_pos : 0 < ν K₀ := by
    have hsub : interior K₀ ⊆ K₀ := interior_subset
    have hne : (interior K₀).Nonempty := ⟨1, mem_interior_iff_mem_nhds.mpr hK₀_mem⟩
    exact lt_of_lt_of_le (isOpen_interior.measure_pos ν hne) (MeasureTheory.measure_mono hsub)
  have hνK₀_lt : ν K₀ < ⊤ := hK₀_comp.measure_lt_top
  have hνK₀_ne0 : ν K₀ ≠ 0 := hνK₀_pos.ne'
  have hνK₀_netop : ν K₀ ≠ ⊤ := hνK₀_lt.ne
  let ξ : MeasureTheory.Measure Y :=
    (ν K₀)⁻¹ • (μ₀.restrict (K₀ ×ˢ Set.univ)).map Prod.snd
  have hξ_apply : ∀ (B : Set Y), MeasurableSet B → ξ B = (ν K₀)⁻¹ * μ₀ (K₀ ×ˢ B) := by
    intro B hB
    rw [MeasureTheory.Measure.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.map_apply measurable_snd hB,
      MeasureTheory.Measure.restrict_apply (hB.preimage measurable_snd)]
    congr 2
    ext ⟨h, y⟩
    simp [Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage, and_comm]
  have hξ_fin : MeasureTheory.IsFiniteMeasureOnCompacts ξ := by
    refine ⟨fun B hB => ?_⟩
    rw [hξ_apply B hB.isClosed.measurableSet]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hνK₀_pos) ((hK₀_comp.prod hB).measure_lt_top)
  haveI : MeasureTheory.IsFiniteMeasureOnCompacts ξ := hξ_fin
  have hξ_sf : MeasureTheory.SigmaFinite ξ := inferInstance
  have hξ_open : MeasureTheory.Measure.IsOpenPosMeasure ξ := by
    refine ⟨fun U hU hne => ?_⟩
    rw [hξ_apply U hU.measurableSet]
    have hinv_pos : 0 < (ν K₀)⁻¹ := ENNReal.inv_pos.mpr hνK₀_netop
    have hprod_open : IsOpen (interior K₀ ×ˢ U) := isOpen_interior.prod hU
    have hprod_ne : (interior K₀ ×ˢ U).Nonempty :=
      ⟨(1, hne.some), mem_interior_iff_mem_nhds.mpr hK₀_mem, hne.some_mem⟩
    have hpos : 0 < μ₀ (K₀ ×ˢ U) :=
      lt_of_lt_of_le (hprod_open.measure_pos μ₀ hprod_ne)
        (MeasureTheory.measure_mono (Set.prod_mono interior_subset Set.Subset.rfl))
    exact (ENNReal.mul_pos hinv_pos.ne' hpos.ne').ne'
  have hrect_cpt : ∀ (B : Set Y), MeasurableSet B → IsCompact (closure B) →
      ∀ (A : Set H), MeasurableSet A → IsCompact (closure A) →
        μ₀ (A ×ˢ B) = ν A * ξ B := by
    intro B hB hBc
    let lam : MeasureTheory.Measure H := (μ₀.restrict (Set.univ ×ˢ B)).map Prod.fst
    have hlam_apply : ∀ (A : Set H), MeasurableSet A → lam A = μ₀ (A ×ˢ B) := by
      intro A hA
      rw [MeasureTheory.Measure.map_apply measurable_fst hA,
        MeasureTheory.Measure.restrict_apply (hA.preimage measurable_fst)]
      congr 2
      ext ⟨h, y⟩
      simp [Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage]
    have hlam_fin : MeasureTheory.IsFiniteMeasureOnCompacts lam := by
      refine ⟨fun A hA => ?_⟩
      rw [hlam_apply A hA.isClosed.measurableSet]
      exact lt_of_le_of_lt (MeasureTheory.measure_mono (Set.prod_mono Set.Subset.rfl subset_closure))
        ((hA.prod hBc).measure_lt_top)
    have hlam_inv : MeasureTheory.Measure.IsMulLeftInvariant lam := by
      refine ⟨fun g => ?_⟩
      ext A hA
      rw [MeasureTheory.Measure.map_apply (measurable_const_mul g) hA,
        hlam_apply _ (hA.preimage (measurable_const_mul g)), hlam_apply A hA]
      have hpre : (fun p : H × Y => (g * p.1, p.2)) ⁻¹' (A ×ˢ B) =
          ((fun h : H => g * h) ⁻¹' A) ×ˢ B := by
        ext ⟨h, y⟩; simp [Set.mem_preimage, Set.mem_prod]
      rw [← hpre, ← MeasureTheory.Measure.map_apply (by fun_prop) (hA.prod hB), hμ₀_inv g]
    haveI : MeasureTheory.IsFiniteMeasureOnCompacts lam := hlam_fin
    haveI : MeasureTheory.Measure.IsMulLeftInvariant lam := hlam_inv
    have hscalar : (MeasureTheory.Measure.haarScalarFactor lam ν : ENNReal) = ξ B := by
      have hK₀_eq : lam K₀ = (MeasureTheory.Measure.haarScalarFactor lam ν : ENNReal) * ν K₀ := by
        simpa [ENNReal.smul_def, smul_eq_mul] using
          MeasureTheory.Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure lam ν
            (s := K₀) (by simpa [hK₀_comp.isClosed.closure_eq] using hK₀_comp)
      rw [hlam_apply K₀ hK₀_meas] at hK₀_eq
      have hξ_eq : ν K₀ * ξ B = μ₀ (K₀ ×ˢ B) := by
        rw [hξ_apply B hB, ← mul_assoc, ENNReal.mul_inv_cancel hνK₀_ne0 hνK₀_netop, one_mul]
      rw [← hξ_eq, mul_comm (ν K₀) (ξ B)] at hK₀_eq
      exact ((ENNReal.mul_left_inj hνK₀_ne0 hνK₀_netop).mp hK₀_eq).symm
    intro A hA hAc
    rw [← hlam_apply A hA]
    have hA_eq : lam A = (MeasureTheory.Measure.haarScalarFactor lam ν : ENNReal) * ν A := by
      simpa [ENNReal.smul_def, smul_eq_mul] using
        MeasureTheory.Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure lam ν
          (s := A) hAc
    rw [hA_eq, hscalar, mul_comm]
  have hrect_B : ∀ (B : Set Y), MeasurableSet B → IsCompact (closure B) →
      ∀ (A : Set H), MeasurableSet A → μ₀ (A ×ˢ B) = ν A * ξ B := by
    intro B hB hBc A hA
    let KH : CompactExhaustion H := CompactExhaustion.choice H
    have hA_eq : ⋃ n : ℕ, (A ∩ KH n) = A := by
      ext h; simp only [Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun ⟨_, ha, _⟩ => ha, fun ha => by
        have := KH.iUnion_eq
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (this ▸ Set.mem_univ h)
        exact ⟨n, ha, hn⟩⟩
    have hA_mono : Monotone (fun n : ℕ => A ∩ KH n) :=
      fun i j hij => Set.inter_subset_inter_right A (KH.subset hij)
    have hP_mono : Monotone (fun n : ℕ => (A ∩ KH n) ×ˢ B) :=
      fun i j hij => Set.prod_mono (hA_mono hij) Set.Subset.rfl
    have hP_eq : ⋃ n : ℕ, ((A ∩ KH n) ×ˢ B) = A ×ˢ B := by
      rw [← Set.iUnion_prod_const, hA_eq]
    rw [← hP_eq, hP_mono.measure_iUnion]
    have hstep : ∀ n : ℕ, μ₀ ((A ∩ KH n) ×ˢ B) = ν (A ∩ KH n) * ξ B := fun n =>
      hrect_cpt B hB hBc (A ∩ KH n) (hA.inter (KH.isCompact n).isClosed.measurableSet)
        ((KH.isCompact n).of_isClosed_subset isClosed_closure
          (closure_minimal Set.inter_subset_right (KH.isCompact n).isClosed))
    simp_rw [hstep]
    rw [← ENNReal.iSup_mul, ← hA_mono.measure_iUnion, hA_eq]
  have hrect : ∀ (A : Set H) (B : Set Y), MeasurableSet A → MeasurableSet B →
      μ₀ (A ×ˢ B) = ν A * ξ B := by
    intro A B hA hB
    let KY : CompactExhaustion Y := CompactExhaustion.choice Y
    have hB_eq : ⋃ n : ℕ, (B ∩ KY n) = B := by
      ext y; simp only [Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun ⟨_, hb, _⟩ => hb, fun hb => by
        have := KY.iUnion_eq
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (this ▸ Set.mem_univ y)
        exact ⟨n, hb, hn⟩⟩
    have hB_mono : Monotone (fun n : ℕ => B ∩ KY n) :=
      fun i j hij => Set.inter_subset_inter_right B (KY.subset hij)
    have hP_mono : Monotone (fun n : ℕ => A ×ˢ (B ∩ KY n)) :=
      fun i j hij => Set.prod_mono Set.Subset.rfl (hB_mono hij)
    have hP_eq : ⋃ n : ℕ, (A ×ˢ (B ∩ KY n)) = A ×ˢ B := by
      rw [← Set.prod_iUnion, hB_eq]
    rw [← hP_eq, hP_mono.measure_iUnion]
    have hstep : ∀ n : ℕ, μ₀ (A ×ˢ (B ∩ KY n)) = ν A * ξ (B ∩ KY n) := fun n =>
      hrect_B (B ∩ KY n) (hB.inter (KY.isCompact n).isClosed.measurableSet)
        ((KY.isCompact n).of_isClosed_subset isClosed_closure
          (closure_minimal Set.inter_subset_right (KY.isCompact n).isClosed)) A hA
    simp_rw [hstep]
    rw [← ENNReal.mul_iSup, ← hB_mono.measure_iUnion, hB_eq]
  have hprod : ν.prod ξ = μ₀ :=
    MeasureTheory.Measure.prod_eq fun A B hA hB => hrect A B hA hB
  have hmp : MeasureTheory.MeasurePreserving C (ν.prod ξ) m := by
    refine ⟨hC_meas, ?_⟩
    rw [hprod]
    calc μ₀.map C = m.map (C ∘ C.symm) := MeasureTheory.Measure.map_map hC_meas hCs_meas
      _ = m.map id := by congr 1; funext n; exact C.apply_symm_apply n
      _ = m := MeasureTheory.Measure.map_id
  have hrect_m : ∀ (A : Set H) (B : Set Y), MeasurableSet A → MeasurableSet B →
      m (C '' (A ×ˢ B)) = ν A * ξ B := fun A B hA hB => by
    rw [← hμ₀_apply (A ×ˢ B) (hA.prod hB), hrect A B hA hB]
  refine ⟨ξ, ⟨hξ_sf, hξ_fin, hξ_open, hmp, hrect_m⟩, ?_⟩
  rintro ξ' ⟨_, _, _, _, hrect'⟩
  ext B hB
  have heq : ν K₀ * ξ' B = ν K₀ * ξ B := by
    rw [← hrect' K₀ B hK₀_meas hB, hrect_m K₀ B hK₀_meas hB]
  exact (ENNReal.mul_right_inj hνK₀_ne0 hνK₀_netop).mp heq
