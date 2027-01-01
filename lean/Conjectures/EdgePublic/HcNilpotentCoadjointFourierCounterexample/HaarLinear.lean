import Mathlib

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators Matrix

namespace HcNilCoadj

abbrev Mat (F : Type) (a : ℕ) := Matrix (Fin a) (Fin a) F

section ModF

variable {F : Type} [NontriviallyNormedField F]
  [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]

omit [SecondCountableTopology F] in
lemma isAddLeftInvariant_map_mul (c : Fˣ) :
    (Measure.map (fun x : F => (c : F) * x) (Measure.addHaar : Measure F)).IsAddLeftInvariant := by
  refine ⟨fun a => ?_⟩
  have hmc : Measurable (fun x : F => (c : F) * x) := (continuous_const.mul continuous_id).measurable
  have hma : Measurable (fun x : F => a + x) := (continuous_const.add continuous_id).measurable
  have hma' : Measurable (fun x : F => (↑c⁻¹ : F) * a + x) := (continuous_const.add continuous_id).measurable
  rw [Measure.map_map hma hmc]
  have hcomp : ((fun x : F => a + x) ∘ fun x : F => (c : F) * x) =
      (fun x : F => (c : F) * x) ∘ (fun x : F => (↑c⁻¹ : F) * a + x) := by
    funext x
    simp only [Function.comp_apply, mul_add, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hcomp, ← Measure.map_map hmc hma', map_add_left_eq_self]

omit [SecondCountableTopology F] in
lemma isFiniteMeasureOnCompacts_map_mul (c : Fˣ) :
    IsFiniteMeasureOnCompacts (Measure.map (fun x : F => (c : F) * x) (Measure.addHaar : Measure F)) := by
  refine ⟨fun K hK => ?_⟩
  have hmc : Measurable (fun x : F => (c : F) * x) := (continuous_const.mul continuous_id).measurable
  rw [Measure.map_apply hmc hK.measurableSet]
  have hpre : (fun x : F => (c : F) * x) ⁻¹' K = (fun x : F => (↑c⁻¹ : F) * x) '' K := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hx; exact ⟨(c : F) * x, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  rw [hpre]
  exact (hK.image (continuous_const.mul continuous_id)).measure_lt_top

lemma sigmaFinite_map_mul (c : Fˣ) :
    SigmaFinite (Measure.map (fun x : F => (c : F) * x) (Measure.addHaar : Measure F)) := by
  have := isFiniteMeasureOnCompacts_map_mul c
  infer_instance

/-- Multiplicative Haar modulus of a unit `c : Fˣ` on `F`, defined as the Haar scaling factor of
multiplication by `c⁻¹`, so that `map (c * ·) addHaar = (modF c)⁻¹ • addHaar`. -/
noncomputable def modF (c : Fˣ) : ℝ≥0 :=
  haveI := isAddLeftInvariant_map_mul c⁻¹
  haveI := isFiniteMeasureOnCompacts_map_mul c⁻¹
  Measure.addHaarScalarFactor
    (Measure.map (fun x : F => (↑c⁻¹ : F) * x) (Measure.addHaar : Measure F))
    (Measure.addHaar : Measure F)

lemma map_mul_inv_addHaar (c : Fˣ) :
    Measure.map (fun x : F => (↑c⁻¹ : F) * x) (Measure.addHaar : Measure F) =
      (modF c : ℝ≥0∞) • (Measure.addHaar : Measure F) := by
  have := isAddLeftInvariant_map_mul c⁻¹
  have := isFiniteMeasureOnCompacts_map_mul c⁻¹
  have := sigmaFinite_map_mul c⁻¹
  have h := Measure.isAddLeftInvariant_eq_smul
    (Measure.map (fun x : F => (↑c⁻¹ : F) * x) (Measure.addHaar : Measure F))
    (Measure.addHaar : Measure F)
  ext s _
  have hs := congr_arg (fun μ : Measure F => μ s) h
  rw [hs, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
    ENNReal.smul_def, smul_eq_mul]
  rfl

lemma modF_ne_zero (c : Fˣ) : modF c ≠ 0 := by
  intro h0
  have hmap := map_mul_inv_addHaar c
  rw [h0, ENNReal.coe_zero, zero_smul] at hmap
  have hmc : Measurable (fun x : F => (↑c⁻¹ : F) * x) := (continuous_const.mul continuous_id).measurable
  have hopen : IsOpen ((fun x : F => (↑c⁻¹ : F) * x) ⁻¹' Metric.ball (0 : F) 1) :=
    Metric.isOpen_ball.preimage (continuous_const.mul continuous_id)
  have hne : ((fun x : F => (↑c⁻¹ : F) * x) ⁻¹' Metric.ball (0 : F) 1).Nonempty :=
    ⟨0, by simp [Metric.mem_ball_self zero_lt_one]⟩
  have hpos : 0 < (Measure.map (fun x : F => (↑c⁻¹ : F) * x) (Measure.addHaar : Measure F))
      (Metric.ball (0 : F) 1) := by
    rw [Measure.map_apply hmc Metric.isOpen_ball.measurableSet]
    exact hopen.measure_pos (Measure.addHaar : Measure F) hne
  rw [hmap] at hpos
  simp at hpos

lemma modF_pos (c : Fˣ) : 0 < modF c := pos_iff_ne_zero.mpr (modF_ne_zero c)

lemma modF_one : modF (1 : Fˣ) = 1 := by
  have hmap := map_mul_inv_addHaar (1 : Fˣ)
  simp only [inv_one, Units.val_one, one_mul, Measure.map_id'] at hmap
  have hpos : 0 < (Measure.addHaar : Measure F) (Metric.closedBall (0 : F) 1) :=
    lt_of_lt_of_le (Metric.isOpen_ball.measure_pos (Measure.addHaar : Measure F)
      ⟨0, Metric.mem_ball_self zero_lt_one⟩) (measure_mono Metric.ball_subset_closedBall)
  have hlt : (Measure.addHaar : Measure F) (Metric.closedBall (0 : F) 1) < ⊤ :=
    (isCompact_closedBall (0 : F) 1).measure_lt_top
  have heq := congr_arg (fun μ => μ (Metric.closedBall (0 : F) 1)) hmap
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at heq
  have hcoe : (modF (1 : Fˣ) : ℝ≥0∞) = 1 :=
    (ENNReal.mul_eq_right hpos.ne' hlt.ne).mp heq.symm
  exact_mod_cast hcoe

lemma modF_mul (c₁ c₂ : Fˣ) : modF (c₁ * c₂) = modF c₁ * modF c₂ := by
  have hm1 : Measurable (fun x : F => (↑c₁⁻¹ : F) * x) := (continuous_const.mul continuous_id).measurable
  have hm2 : Measurable (fun x : F => (↑c₂⁻¹ : F) * x) := (continuous_const.mul continuous_id).measurable
  have hcomp : (fun x : F => (↑(c₁ * c₂)⁻¹ : F) * x) =
      (fun x : F => (↑c₂⁻¹ : F) * x) ∘ (fun x : F => (↑c₁⁻¹ : F) * x) := by
    funext x
    simp only [Function.comp_apply, mul_inv_rev, Units.val_mul, mul_assoc]
  have h1 : Measure.map (fun x : F => (↑(c₁ * c₂)⁻¹ : F) * x) (Measure.addHaar : Measure F) =
      ((modF c₁ * modF c₂ : ℝ≥0) : ℝ≥0∞) • (Measure.addHaar : Measure F) := by
    rw [hcomp, ← Measure.map_map hm2 hm1, map_mul_inv_addHaar c₁, Measure.map_smul,
      map_mul_inv_addHaar c₂, smul_smul]
    · simp [ENNReal.coe_mul]
    · exact hm2.aemeasurable
  have heq := (map_mul_inv_addHaar (c₁ * c₂)).symm.trans h1
  have hpos : 0 < (Measure.addHaar : Measure F) (Metric.closedBall (0 : F) 1) :=
    lt_of_lt_of_le (Metric.isOpen_ball.measure_pos (Measure.addHaar : Measure F)
      ⟨0, Metric.mem_ball_self zero_lt_one⟩) (measure_mono Metric.ball_subset_closedBall)
  have hlt : (Measure.addHaar : Measure F) (Metric.closedBall (0 : F) 1) < ⊤ :=
    (isCompact_closedBall (0 : F) 1).measure_lt_top
  have hval := congr_arg (fun μ => μ (Metric.closedBall (0 : F) 1)) heq
  rw [FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hval
  have hcoe : (modF (c₁ * c₂) : ℝ≥0∞) = ((modF c₁ * modF c₂ : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.mul_left_inj hpos.ne' hlt.ne).mp hval
  exact_mod_cast hcoe

lemma modF_inv (c : Fˣ) : modF c⁻¹ = (modF c)⁻¹ := by
  have h := modF_mul c c⁻¹
  rw [mul_inv_cancel, modF_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma map_mul_addHaar (c : Fˣ) :
    Measure.map (fun x : F => (c : F) * x) (Measure.addHaar : Measure F) =
      (modF c : ℝ≥0∞)⁻¹ • (Measure.addHaar : Measure F) := by
  have h := map_mul_inv_addHaar c⁻¹
  rw [inv_inv, modF_inv, ENNReal.coe_inv (modF_ne_zero c)] at h
  exact h

lemma modF_eq_one_of_norm_eq_one (c : Fˣ) (hc : ‖(c : F)‖ = 1) : modF c = 1 := by
  have hmap := map_mul_inv_addHaar c
  have hpos : 0 < (Measure.addHaar : Measure F) (Metric.closedBall (0 : F) 1) :=
    lt_of_lt_of_le (Metric.isOpen_ball.measure_pos (Measure.addHaar : Measure F)
      ⟨0, Metric.mem_ball_self zero_lt_one⟩) (measure_mono Metric.ball_subset_closedBall)
  have hlt : (Measure.addHaar : Measure F) (Metric.closedBall (0 : F) 1) < ⊤ :=
    (isCompact_closedBall (0 : F) 1).measure_lt_top
  have hpre : (fun x : F => (↑c⁻¹ : F) * x) ⁻¹' Metric.closedBall (0 : F) 1 =
      Metric.closedBall (0 : F) 1 := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_mul]
    have hci : ‖(↑c⁻¹ : F)‖ = 1 := by
      have h1 : ‖(c : F) * (↑c⁻¹ : F)‖ = 1 := by simp
      rw [norm_mul, hc, one_mul] at h1
      exact h1
    rw [hci, one_mul]
  have hmc : Measurable (fun x : F => (↑c⁻¹ : F) * x) := (continuous_const.mul continuous_id).measurable
  have heq := congr_arg (fun μ => μ (Metric.closedBall (0 : F) 1)) hmap
  rw [Measure.map_apply hmc Metric.isClosed_closedBall.measurableSet, hpre,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at heq
  have hcoe : (modF c : ℝ≥0∞) = 1 :=
    (ENNReal.mul_eq_right hpos.ne' hlt.ne).mp heq.symm
  exact_mod_cast hcoe

omit [SecondCountableTopology F] in
lemma addHaar_singleton_zero : (Measure.addHaar : Measure F) ({0} : Set F) = 0 := by
  classical
  obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm F
  have hne : ∀ m n : ℕ, m ≠ n → (x ^ m : F) ≠ x ^ n := by
    intro m n hmn heq
    have hnorm : ‖x‖ ^ m = ‖x‖ ^ n := by simpa [norm_pow] using congr_arg norm heq
    exact hmn (StrictMono.injective (pow_right_strictMono₀ hx) hnorm)
  by_contra hpos
  have hsing : ∀ y : F, (Measure.addHaar : Measure F) ({y} : Set F) =
      (Measure.addHaar : Measure F) ({0} : Set F) := fun y => by
    have h2 : ({0} : Set F) = (fun z : F => y + z) ⁻¹' {y} := by ext z; simp
    have heq := measure_preimage_add (Measure.addHaar : Measure F) y ({y} : Set F)
    rw [← h2] at heq
    exact heq.symm
  have hsub : ∀ N : ℕ, ((Finset.range N).image (fun k => (x⁻¹) ^ k) : Set F) ⊆
      Metric.closedBall (0 : F) 1 := by
    intro N y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨k, _, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_pow, norm_inv]
    exact pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ hx.le)
  have hcard : ∀ N : ℕ, ((N : ℝ≥0∞) * (Measure.addHaar : Measure F) ({0} : Set F)) ≤
      (Measure.addHaar : Measure F) (Metric.closedBall (0 : F) 1) := by
    intro N
    let S : Finset F := (Finset.range N).image (fun k => (x⁻¹) ^ k)
    have hScard : S.card = N := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range N
      · intro m n heq
        by_contra hmn
        have h1 : x ^ m = x ^ n := by
          have := congr_arg Inv.inv heq
          simpa [inv_pow] using this
        exact hne m n hmn h1
    have hSunion : (S : Set F) = ⋃ y ∈ S, ({y} : Set F) := by ext y; simp
    calc (N : ℝ≥0∞) * (Measure.addHaar : Measure F) ({0} : Set F)
        = ∑ _ ∈ S, (Measure.addHaar : Measure F) ({0} : Set F) := by
            rw [Finset.sum_const, nsmul_eq_mul, hScard]
      _ = ∑ y ∈ S, (Measure.addHaar : Measure F) ({y} : Set F) :=
            Finset.sum_congr rfl fun y _ => (hsing y).symm
      _ = (Measure.addHaar : Measure F) (S : Set F) := by
          rw [hSunion, measure_biUnion_finset]
          · intro y _ z _ hyz; exact Set.disjoint_singleton.mpr hyz
          · intro y _; exact measurableSet_singleton y
      _ ≤ (Measure.addHaar : Measure F) (Metric.closedBall (0 : F) 1) := measure_mono (hsub N)
  have hlt : (Measure.addHaar : Measure F) (Metric.closedBall (0 : F) 1) < ⊤ :=
    (isCompact_closedBall (0 : F) 1).measure_lt_top
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hpos hlt.ne
  exact not_lt_of_ge (hcard N) hN

end ModF

section TriangularHaar

variable {F : Type} [NontriviallyNormedField F]
  [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]

lemma map_affine_shear_prod {Y : Type*} [MeasurableSpace Y]
    (μY : Measure Y) [SigmaFinite μY]
    (d : Fˣ) (g : Y → F) (hg : Measurable g) :
    Measure.map (fun p : F × Y => ((d : F) * p.1 + g p.2, p.2))
      ((Measure.addHaar : Measure F).prod μY) =
      (modF d : ℝ≥0∞)⁻¹ • ((Measure.addHaar : Measure F).prod μY) := by
  have hmap_meas : Measurable (fun p : F × Y => ((d : F) * p.1 + g p.2, p.2)) :=
    (((continuous_const.mul continuous_id).measurable.comp measurable_fst).add
      (hg.comp measurable_snd)).prodMk measurable_snd
  ext S hS
  rw [Measure.map_apply hmap_meas hS, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.prod_apply_symm (hmap_meas hS), Measure.prod_apply_symm hS,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast modF_ne_zero d))]
  refine lintegral_congr fun y => ?_
  have hSy : MeasurableSet ((fun x : F => (x, y)) ⁻¹' S) :=
    hS.preimage (measurable_id.prodMk measurable_const)
  have hslice : (fun x : F => (x, y)) ⁻¹' ((fun p : F × Y => ((d : F) * p.1 + g p.2, p.2)) ⁻¹' S) =
      (fun x : F => (d : F) * x) ⁻¹' ((fun x : F => x + g y) ⁻¹' ((fun x : F => (x, y)) ⁻¹' S)) := by
    ext x; rfl
  rw [hslice]
  have hmc : Measurable (fun x : F => (d : F) * x) := (continuous_const.mul continuous_id).measurable
  have hmg : Measurable (fun x : F => x + g y) := (continuous_id.add continuous_const).measurable
  have h1 := congr_arg (fun μ => μ ((fun x : F => x + g y) ⁻¹' ((fun x : F => (x, y)) ⁻¹' S)))
    (map_mul_addHaar d)
  rw [Measure.map_apply hmc (hmg hSy), FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
  rw [h1, measure_preimage_add_right]

lemma map_upperTri_pi {n : ℕ} (d : Fin n → Fˣ) (c : Fin n → Fin n → F) :
    Measure.map
      (fun v : Fin n → F => fun i =>
        (d i : F) * v i + ∑ j ∈ Finset.univ.filter (fun j => i < j), c i j * v j)
      (Measure.pi fun _ : Fin n => (Measure.addHaar : Measure F)) =
    (∏ i : Fin n, (modF (d i) : ℝ≥0∞)⁻¹) •
      (Measure.pi fun _ : Fin n => (Measure.addHaar : Measure F)) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    have hfun : (fun v : Fin 0 → F => fun i =>
        (d i : F) * v i + ∑ j ∈ Finset.empty.filter (fun j => i < j), c i j * v j) = id := by
      funext v i; exact Fin.elim0 i
    convert Measure.map_id using 2
  | succ m ih =>
    let μm : Measure (Fin m → F) := Measure.pi fun _ : Fin m => (Measure.addHaar : Measure F)
    let μs : Measure (Fin (m + 1) → F) := Measure.pi fun _ : Fin (m + 1) => (Measure.addHaar : Measure F)
    let e : (Fin (m + 1) → F) ≃ᵐ F × (Fin m → F) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => F) 0
    have he_mp : MeasurePreserving e μs ((Measure.addHaar : Measure F).prod μm) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (Measure.addHaar : Measure F)) 0
    have he_symm_mp : MeasurePreserving e.symm ((Measure.addHaar : Measure F).prod μm) μs := he_mp.symm
    let T' : (Fin m → F) → (Fin m → F) := fun y i =>
      (d i.succ : F) * y i + ∑ j ∈ Finset.univ.filter (fun j => i < j), c i.succ j.succ * y j
    let g : (Fin m → F) → F := fun y => ∑ j : Fin m, c 0 j.succ * y j
    let S1 : F × (Fin m → F) → F × (Fin m → F) := fun p => ((d 0 : F) * p.1 + g p.2, p.2)
    let S2 : F × (Fin m → F) → F × (Fin m → F) := fun p => (p.1, T' p.2)
    have hT'_meas : Measurable T' := by
      refine Measurable.of_eval fun i => ?_
      exact ((continuous_const.mul (continuous_apply i)).measurable).add
        (Finset.measurable_sum (Finset.univ.filter (fun j => i < j)) fun j _ =>
          (continuous_const.mul (continuous_apply j)).measurable)
    have hg_meas : Measurable g :=
      Finset.measurable_sum Finset.univ fun j _ => (continuous_const.mul (continuous_apply j)).measurable
    have hS1_meas : Measurable S1 :=
      (((continuous_const.mul continuous_id).measurable.comp measurable_fst).add
        (hg_meas.comp measurable_snd)).prodMk measurable_snd
    have hS2_meas : Measurable S2 := measurable_fst.prodMk (hT'_meas.comp measurable_snd)
    have hdecomp : (fun v : Fin (m + 1) → F => fun i =>
        (d i : F) * v i + ∑ j ∈ Finset.univ.filter (fun j => i < j), c i j * v j) =
        e.symm ∘ S2 ∘ S1 ∘ e := by
      funext v i
      simp only [Function.comp_apply, S1, S2, e]
      refine Fin.cases ?_ ?_ i
      · simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, g]
        congr 1
        symm
        refine Finset.sum_nbij (fun j : Fin m => j.succ) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos j⟩
        · intro j₁ _ j₂ _ h; exact Fin.succ_injective _ h
        · intro j hj
          have hpos : (0 : Fin (m + 1)) < j := (Finset.mem_filter.mp hj).2
          have hjne : j ≠ 0 := hpos.ne'
          exact ⟨j.pred hjne, Finset.mem_univ _, Fin.succ_pred j hjne⟩
        · intro j _; rfl
      · intro k
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, T']
        congr 1
        symm
        refine Finset.sum_nbij (fun j : Fin m => j.succ) ?_ ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ h; exact Fin.succ_injective _ h
        · intro j hj
          have hlt : k.succ < j := (Finset.mem_filter.mp hj).2
          have hjne : j ≠ 0 := by
            intro h0; rw [h0] at hlt; exact not_lt_of_ge (Fin.zero_le k.succ) hlt
          refine ⟨j.pred hjne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.succ_pred j hjne⟩
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred j hjne]
          exact hlt
        · intro j _; rfl
    have hS2_eq : Measure.map S2 ((Measure.addHaar : Measure F).prod μm) =
        (∏ i : Fin m, (modF (d i.succ) : ℝ≥0∞)⁻¹) • ((Measure.addHaar : Measure F).prod μm) := by
      have hprod : S2 = Prod.map id T' := rfl
      rw [hprod, ← Measure.map_prod_map (Measure.addHaar : Measure F) μm measurable_id hT'_meas,
        Measure.map_id, ih (fun i => d i.succ) (fun i j => c i.succ j.succ), Measure.prod_smul_right]
    rw [hdecomp, ← Measure.map_map e.symm.measurable (hS2_meas.comp (hS1_meas.comp e.measurable)),
      ← Measure.map_map hS2_meas (hS1_meas.comp e.measurable),
      ← Measure.map_map hS1_meas e.measurable, he_mp.map_eq,
      map_affine_shear_prod μm (d 0) g hg_meas,
      Measure.map_smul, hS2_eq, Measure.map_smul, Measure.map_smul,
      he_symm_mp.map_eq, smul_smul, Fin.prod_univ_succ]
    · exact e.symm.measurable.aemeasurable
    · exact e.symm.measurable.aemeasurable
    · exact hS2_meas.aemeasurable

lemma map_lowerTri_pi {n : ℕ} (d : Fin n → Fˣ) (c : Fin n → Fin n → F) :
    Measure.map
      (fun v : Fin n → F => fun i =>
        (d i : F) * v i + ∑ j ∈ Finset.univ.filter (fun j => j < i), c i j * v j)
      (Measure.pi fun _ : Fin n => (Measure.addHaar : Measure F)) =
    (∏ i : Fin n, (modF (d i) : ℝ≥0∞)⁻¹) •
      (Measure.pi fun _ : Fin n => (Measure.addHaar : Measure F)) := by
  let μ : Measure (Fin n → F) := Measure.pi fun _ : Fin n => (Measure.addHaar : Measure F)
  let r : (Fin n → F) ≃ᵐ (Fin n → F) := MeasurableEquiv.piCongrLeft (fun _ : Fin n => F) Fin.revPerm
  have hr : MeasurePreserving r μ μ :=
    measurePreserving_piCongrLeft (fun _ : Fin n => (Measure.addHaar : Measure F)) Fin.revPerm
  have hr_symm : MeasurePreserving r.symm μ μ := hr.symm
  let U : (Fin n → F) → (Fin n → F) := fun v i =>
    (d i.rev : F) * v i + ∑ j ∈ Finset.univ.filter (fun j => i < j), c i.rev j.rev * v j
  have hU_meas : Measurable U := by
    refine Measurable.of_eval fun i => ?_
    exact ((continuous_const.mul (continuous_apply i)).measurable).add
      (Finset.measurable_sum (Finset.univ.filter (fun j => i < j)) fun j _ =>
        (continuous_const.mul (continuous_apply j)).measurable)
  have hr_apply : ∀ (v : Fin n → F) (i : Fin n), r v i = v i.rev := fun v i => by
    change (Equiv.piCongrLeft (fun _ : Fin n => F) Fin.revPerm) v i = v i.rev
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin n => F) Fin.revPerm v i.rev
    simpa [Fin.rev_rev] using h
  have hrs_apply : ∀ (v : Fin n → F) (i : Fin n), r.symm v i = v i.rev := fun v i => by
    have h := congr_fun (r.apply_symm_apply v) i.rev
    rw [hr_apply, Fin.rev_rev] at h
    exact h
  have hcomp : (fun v : Fin n → F => fun i =>
      (d i : F) * v i + ∑ j ∈ Finset.univ.filter (fun j => j < i), c i j * v j) =
      r.symm ∘ U ∘ r := by
    funext v i
    simp only [Function.comp_apply, hrs_apply, U, hr_apply, Fin.rev_rev]
    congr 1
    refine Finset.sum_nbij Fin.rev ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact Fin.rev_injective h
    · intro j hj
      exact ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr (Finset.mem_filter.mp hj).2⟩, Fin.rev_rev j⟩
    · intro j _; simp [Fin.rev_rev]
  rw [hcomp, ← Measure.map_map r.symm.measurable (hU_meas.comp r.measurable),
    ← Measure.map_map hU_meas r.measurable, hr.map_eq,
    map_upperTri_pi (fun i => d i.rev) (fun i j => c i.rev j.rev),
    Measure.map_smul, hr_symm.map_eq]
  · congr 1
    exact Equiv.prod_comp Fin.revPerm (fun i => (modF (d i) : ℝ≥0∞)⁻¹)
  · exact r.symm.measurable.aemeasurable

lemma map_lowerTri_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin (Fintype.card ι) ≃ ι)
    (d : ι → Fˣ) (c : ι → ι → F) :
    Measure.map
      (fun v : ι → F => fun i =>
        (d i : F) * v i + ∑ j ∈ Finset.univ.filter (fun j => e.symm j < e.symm i), c i j * v j)
      (Measure.pi fun _ : ι => (Measure.addHaar : Measure F)) =
    (∏ i : ι, (modF (d i) : ℝ≥0∞)⁻¹) •
      (Measure.pi fun _ : ι => (Measure.addHaar : Measure F)) := by
  let μι : Measure (ι → F) := Measure.pi fun _ : ι => (Measure.addHaar : Measure F)
  let μf : Measure (Fin (Fintype.card ι) → F) := Measure.pi fun _ => (Measure.addHaar : Measure F)
  let E : (Fin (Fintype.card ι) → F) ≃ᵐ (ι → F) := MeasurableEquiv.piCongrLeft (fun _ => F) e
  have hE : MeasurePreserving E μf μι :=
    measurePreserving_piCongrLeft (fun _ => (Measure.addHaar : Measure F)) e
  have hEs : MeasurePreserving E.symm μι μf := hE.symm
  let L : (Fin (Fintype.card ι) → F) → (Fin (Fintype.card ι) → F) := fun v i =>
    (d (e i) : F) * v i + ∑ j ∈ Finset.univ.filter (fun j => j < i), c (e i) (e j) * v j
  have hL_meas : Measurable L := by
    refine Measurable.of_eval fun i => ?_
    exact ((continuous_const.mul (continuous_apply i)).measurable).add
      (Finset.measurable_sum (Finset.univ.filter (fun j => j < i)) fun j _ =>
        (continuous_const.mul (continuous_apply j)).measurable)
  have hE_apply : ∀ (v : Fin (Fintype.card ι) → F) (i : ι), E v i = v (e.symm i) := fun v i => by
    change (Equiv.piCongrLeft (fun _ => F) e) v i = v (e.symm i)
    have h := Equiv.piCongrLeft_apply_apply (fun _ => F) e v (e.symm i)
    simpa using h
  have hEs_apply : ∀ (v : ι → F) (k : Fin (Fintype.card ι)), E.symm v k = v (e k) := fun v k => by
    have h := congr_fun (E.apply_symm_apply v) (e k)
    rw [hE_apply, e.symm_apply_apply] at h
    exact h
  have hcomp : (fun v : ι → F => fun i =>
      (d i : F) * v i + ∑ j ∈ Finset.univ.filter (fun j => e.symm j < e.symm i), c i j * v j) =
      E ∘ L ∘ E.symm := by
    funext v i
    simp only [Function.comp_apply, hE_apply, L, hEs_apply, Equiv.apply_symm_apply]
    congr 1
    refine Finset.sum_nbij e.symm ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact e.symm.injective h
    · intro j hj
      exact ⟨e j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩,
        e.symm_apply_apply j⟩
    · intro j _; simp
  rw [hcomp, ← Measure.map_map E.measurable (hL_meas.comp E.symm.measurable),
    ← Measure.map_map hL_meas E.symm.measurable, hEs.map_eq,
    map_lowerTri_pi (fun i => d (e i)) (fun i j => c (e i) (e j)),
    Measure.map_smul, hE.map_eq]
  · congr 1
    exact Equiv.prod_comp e (fun i => (modF (d i) : ℝ≥0∞)⁻¹)
  · exact E.measurable.aemeasurable

lemma map_upperTri_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin (Fintype.card ι) ≃ ι)
    (d : ι → Fˣ) (c : ι → ι → F) :
    Measure.map
      (fun v : ι → F => fun i =>
        (d i : F) * v i + ∑ j ∈ Finset.univ.filter (fun j => e.symm i < e.symm j), c i j * v j)
      (Measure.pi fun _ : ι => (Measure.addHaar : Measure F)) =
    (∏ i : ι, (modF (d i) : ℝ≥0∞)⁻¹) •
      (Measure.pi fun _ : ι => (Measure.addHaar : Measure F)) := by
  let μι : Measure (ι → F) := Measure.pi fun _ : ι => (Measure.addHaar : Measure F)
  let μf : Measure (Fin (Fintype.card ι) → F) := Measure.pi fun _ => (Measure.addHaar : Measure F)
  let E : (Fin (Fintype.card ι) → F) ≃ᵐ (ι → F) := MeasurableEquiv.piCongrLeft (fun _ => F) e
  have hE : MeasurePreserving E μf μι :=
    measurePreserving_piCongrLeft (fun _ => (Measure.addHaar : Measure F)) e
  have hEs : MeasurePreserving E.symm μι μf := hE.symm
  let U : (Fin (Fintype.card ι) → F) → (Fin (Fintype.card ι) → F) := fun v i =>
    (d (e i) : F) * v i + ∑ j ∈ Finset.univ.filter (fun j => i < j), c (e i) (e j) * v j
  have hU_meas : Measurable U := by
    refine Measurable.of_eval fun i => ?_
    exact ((continuous_const.mul (continuous_apply i)).measurable).add
      (Finset.measurable_sum (Finset.univ.filter (fun j => i < j)) fun j _ =>
        (continuous_const.mul (continuous_apply j)).measurable)
  have hE_apply : ∀ (v : Fin (Fintype.card ι) → F) (i : ι), E v i = v (e.symm i) := fun v i => by
    change (Equiv.piCongrLeft (fun _ => F) e) v i = v (e.symm i)
    have h := Equiv.piCongrLeft_apply_apply (fun _ => F) e v (e.symm i)
    simpa using h
  have hEs_apply : ∀ (v : ι → F) (k : Fin (Fintype.card ι)), E.symm v k = v (e k) := fun v k => by
    have h := congr_fun (E.apply_symm_apply v) (e k)
    rw [hE_apply, e.symm_apply_apply] at h
    exact h
  have hcomp : (fun v : ι → F => fun i =>
      (d i : F) * v i + ∑ j ∈ Finset.univ.filter (fun j => e.symm i < e.symm j), c i j * v j) =
      E ∘ U ∘ E.symm := by
    funext v i
    simp only [Function.comp_apply, hE_apply, U, hEs_apply, Equiv.apply_symm_apply]
    congr 1
    refine Finset.sum_nbij e.symm ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact e.symm.injective h
    · intro j hj
      exact ⟨e j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩,
        e.symm_apply_apply j⟩
    · intro j _; simp
  rw [hcomp, ← Measure.map_map E.measurable (hU_meas.comp E.symm.measurable),
    ← Measure.map_map hU_meas E.symm.measurable, hEs.map_eq,
    map_upperTri_pi (fun i => d (e i)) (fun i j => c (e i) (e j)),
    Measure.map_smul, hE.map_eq]
  · congr 1
    exact Equiv.prod_comp e (fun i => (modF (d i) : ℝ≥0∞)⁻¹)
  · exact E.measurable.aemeasurable

end TriangularHaar

section Iwasawa

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]

omit [ProperSpace F] in
/-- Ultrametric sum bound: `‖∑ i ∈ s, f i‖ ≤ C` when each `‖f i‖ ≤ C` and `0 ≤ C`. -/
lemma norm_finset_sum_le_of_le {ι : Type*} (s : Finset ι) (f : ι → F) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := IsUltrametricDist.norm_add_le_max (f a) (∑ i ∈ s, f i)
    exact h1.trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

omit [ProperSpace F] in
lemma norm_matrix_mul_le_one {a : ℕ} {A B : Mat F a}
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) :
    ∀ i j, ‖(A * B) i j‖ ≤ 1 := by
  intro i j
  rw [Matrix.mul_apply]
  refine norm_finset_sum_le_of_le _ _ zero_le_one fun k _ => ?_
  rw [norm_mul]
  nlinarith [hA i k, hB k j, norm_nonneg (A i k), norm_nonneg (B k j)]

/-- Compact open maximal subgroup `GL_a(O_F)` inside `(Mat F a)ˣ`. -/
def Ksub (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] (a : ℕ) :
    Subgroup (Mat F a)ˣ where
  carrier := {g | (∀ i j, ‖(g : Mat F a) i j‖ ≤ 1) ∧
    (∀ i j, ‖(↑g⁻¹ : Mat F a) i j‖ ≤ 1)}
  mul_mem' := fun {g₁ g₂} h₁ h₂ => ⟨norm_matrix_mul_le_one h₁.1 h₂.1, by
    simpa [mul_inv_rev] using norm_matrix_mul_le_one h₂.2 h₁.2⟩
  one_mem' := ⟨fun i j => by
    by_cases h : i = j <;> simp [h],
    fun i j => by
    by_cases h : i = j <;> simp [h]⟩
  inv_mem' := fun {g} hg => ⟨hg.2, by simpa using hg.1⟩

/-- Upper triangular subgroup `B(F)` inside `(Mat F a)ˣ`. -/
def Bsub (F : Type) [Field F] (a : ℕ) : Subgroup (Mat F a)ˣ where
  carrier := {b | ∀ i j : Fin a, j < i → (b : Mat F a) i j = 0}
  mul_mem' := fun {b₁ b₂} h₁ h₂ i j hij => by
    simp only [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k < i
    · rw [h₁ i k hki, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le hij (le_of_not_gt hki)
      rw [h₂ k j hjk, mul_zero]
  one_mem' := fun i j hij => by
    simp [hij.ne']
  inv_mem' := fun {b} hb => by
    have hdiag_ne : ∀ r : Fin a, (b : Mat F a) r r ≠ 0 := by
      have hdm : Matrix.det (b : Mat F a) * Matrix.det (↑b⁻¹ : Mat F a) = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
      have hdet : Matrix.det (b : Mat F a) ≠ 0 := left_ne_zero_of_mul_eq_one hdm
      rw [Matrix.det_of_isUpperTriangular (fun r s hrs => hb r s hrs)] at hdet
      exact fun r => Finset.prod_ne_zero_iff.mp hdet r (Finset.mem_univ r)
    have hinv : ∀ n : ℕ, ∀ (hn : n < a) (i : Fin a), (⟨n, hn⟩ : Fin a) < i →
        (↑b⁻¹ : Mat F a) i ⟨n, hn⟩ = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn i hij
        let j : Fin a := ⟨n, hn⟩
        have hij' : j < i := hij
        have hmul := congr_fun (congr_fun b.inv_mul i) j
        simp only [Matrix.mul_apply, Matrix.one_apply, hij'.ne', ↓reduceIte] at hmul
        have hsum : ∑ k : Fin a, (↑b⁻¹ : Mat F a) i k * (b : Mat F a) k j =
            (↑b⁻¹ : Mat F a) i j * (b : Mat F a) j j := by
          rw [Finset.sum_eq_single j]
          · intro k _ hkj
            by_cases hlt : j < k
            · rw [hb k j hlt, mul_zero]
            · have hkj_lt : k < j := lt_of_le_of_ne (le_of_not_gt hlt) hkj
              rw [ih k.val hkj_lt k.isLt i (lt_trans hkj_lt hij'), zero_mul]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hsum] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right (hdiag_ne j)
    exact fun i j hij => hinv j.val j.isLt i hij

private lemma real_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

omit [ProperSpace F] in
lemma det_norm_le_one_of_entries {a : ℕ} {A : Mat F a}
    (hA : ∀ i j, ‖A i j‖ ≤ 1) : ‖Matrix.det A‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine norm_finset_sum_le_of_le _ _ zero_le_one fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, norm_mul]
  have hsign : ‖((Equiv.Perm.sign σ : ℤ) : F)‖ ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hprod : ‖∏ i : Fin a, A (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact real_prod_le_one Finset.univ (fun i => ‖A (σ i) i‖) (fun _ _ => norm_nonneg _)
      (fun i _ => hA (σ i) i)
  have hp0 : 0 ≤ ‖∏ i : Fin a, A (σ i) i‖ := norm_nonneg _
  have hs0 : 0 ≤ ‖((Equiv.Perm.sign σ : ℤ) : F)‖ := norm_nonneg _
  nlinarith

omit [ProperSpace F] in
lemma det_norm_eq_one_of_mem_Ksub {a : ℕ} {k : (Mat F a)ˣ}
    (hk : k ∈ Ksub F a) : ‖Matrix.det (k : Mat F a)‖ = 1 := by
  have h1 : ‖Matrix.det (k : Mat F a)‖ ≤ 1 := det_norm_le_one_of_entries hk.1
  have h2 : ‖Matrix.det (↑k⁻¹ : Mat F a)‖ ≤ 1 := det_norm_le_one_of_entries hk.2
  have hmul : ‖Matrix.det (k : Mat F a)‖ * ‖Matrix.det (↑k⁻¹ : Mat F a)‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, norm_one]
  have hge : 1 ≤ ‖Matrix.det (k : Mat F a)‖ := by
    nlinarith [norm_nonneg (Matrix.det (k : Mat F a)), norm_nonneg (Matrix.det (↑k⁻¹ : Mat F a))]
  exact le_antisymm h1 hge

lemma isCompact_Ksub (a : ℕ) : IsCompact (Ksub F a : Set (Mat F a)ˣ) := by
  let S : Set (Mat F a × (Mat F a)ᵐᵒᵖ) :=
    {p | (∀ i j, ‖p.1 i j‖ ≤ 1) ∧ (∀ i j, ‖(MulOpposite.unop p.2) i j‖ ≤ 1) ∧
      p.1 * MulOpposite.unop p.2 = 1 ∧ MulOpposite.unop p.2 * p.1 = 1}
  have hB : IsCompact {A : Mat F a | ∀ i j, ‖A i j‖ ≤ 1} := by
    let e : Mat F a ≃ₜ (Fin a × Fin a → F) :=
      { toFun := fun A ij => A ij.1 ij.2
        invFun := fun f i j => f (i, j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_pi fun ij => (continuous_apply ij.2).comp (continuous_apply ij.1)
        continuous_invFun := continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j) }
    have himg : {A : Mat F a | ∀ i j, ‖A i j‖ ≤ 1} =
        e.symm '' Set.univ.pi (fun _ : Fin a × Fin a => Metric.closedBall (0 : F) 1) := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies,
        Metric.mem_closedBall, dist_zero_right]
      constructor
      · intro h; exact ⟨e A, fun ij => h ij.1 ij.2, e.symm_apply_apply A⟩
      · rintro ⟨f, hf, rfl⟩ i j; exact hf (i, j)
    rw [himg]
    exact (isCompact_univ_pi fun _ => isCompact_closedBall (0 : F) 1).image e.symm.continuous
  have hS_closed : IsClosed S := by
    have hc1 : IsClosed {p : Mat F a × (Mat F a)ᵐᵒᵖ | ∀ i j, ‖p.1 i j‖ ≤ 1} := by
      have heq : {p : Mat F a × (Mat F a)ᵐᵒᵖ | ∀ i j, ‖p.1 i j‖ ≤ 1} =
          ⋂ i : Fin a, ⋂ j : Fin a, {p : Mat F a × (Mat F a)ᵐᵒᵖ | ‖p.1 i j‖ ≤ 1} := by ext p; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le (((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).norm) continuous_const
    have hc2 : IsClosed {p : Mat F a × (Mat F a)ᵐᵒᵖ | ∀ i j, ‖(MulOpposite.unop p.2) i j‖ ≤ 1} := by
      have heq : {p : Mat F a × (Mat F a)ᵐᵒᵖ | ∀ i j, ‖(MulOpposite.unop p.2) i j‖ ≤ 1} =
          ⋂ i : Fin a, ⋂ j : Fin a, {p : Mat F a × (Mat F a)ᵐᵒᵖ | ‖(MulOpposite.unop p.2) i j‖ ≤ 1} := by
        ext p; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le (((continuous_apply j).comp
          ((continuous_apply i).comp (MulOpposite.continuous_unop.comp continuous_snd))).norm) continuous_const
    have hc3 : IsClosed {p : Mat F a × (Mat F a)ᵐᵒᵖ | p.1 * MulOpposite.unop p.2 = 1} :=
      isClosed_eq (continuous_fst.mul (MulOpposite.continuous_unop.comp continuous_snd)) continuous_const
    have hc4 : IsClosed {p : Mat F a × (Mat F a)ᵐᵒᵖ | MulOpposite.unop p.2 * p.1 = 1} :=
      isClosed_eq ((MulOpposite.continuous_unop.comp continuous_snd).mul continuous_fst) continuous_const
    exact hc1.inter (hc2.inter (hc3.inter hc4))
  have hS_compact : IsCompact S :=
    (hB.prod (hB.image MulOpposite.continuous_op)).of_isClosed_subset hS_closed
      (fun p hp => ⟨hp.1, ⟨MulOpposite.unop p.2, hp.2.1, MulOpposite.op_unop p.2⟩⟩)
  have hS_eq : Units.embedProduct (Mat F a) '' (Ksub F a : Set (Mat F a)ˣ) = S := by
    ext p
    simp only [Set.mem_image, SetLike.mem_coe, Ksub, Subgroup.mem_mk, Set.mem_ofPred_eq,
      Units.embedProduct_apply, S]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨hg.1, hg.2, g.mul_inv, g.inv_mul⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨p.1, MulOpposite.unop p.2, h3, h4⟩, ⟨h1, h2⟩, ?_⟩
      ext <;> simp
  rw [Units.isInducing_embedProduct.isCompact_iff, hS_eq]
  exact hS_compact

omit [ProperSpace F] in
lemma isOpen_Ksub (a : ℕ) : IsOpen (Ksub F a : Set (Mat F a)ˣ) := by
  have hball_open : IsOpen {x : F | ‖x‖ ≤ 1} := by
    have heq : {x : F | ‖x‖ ≤ 1} = Metric.closedBall (0 : F) 1 := by
      ext x; simp [Metric.mem_closedBall, dist_zero_right]
    rw [heq]
    exact IsUltrametricDist.isOpen_closedBall (0 : F) one_ne_zero
  have hcont_val : Continuous (fun g : (Mat F a)ˣ => (g : Mat F a)) := Units.continuous_val
  have hcont_inv : Continuous (fun g : (Mat F a)ˣ => (↑g⁻¹ : Mat F a)) :=
    hcont_val.comp continuous_inv
  have ho1 : IsOpen {g : (Mat F a)ˣ | ∀ i j, ‖(g : Mat F a) i j‖ ≤ 1} := by
    have heq : {g : (Mat F a)ˣ | ∀ i j, ‖(g : Mat F a) i j‖ ≤ 1} =
        ⋂ i : Fin a, ⋂ j : Fin a, (fun g : (Mat F a)ˣ => (g : Mat F a) i j) ⁻¹' {x : F | ‖x‖ ≤ 1} := by
      ext g; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      hball_open.preimage ((continuous_apply j).comp ((continuous_apply i).comp hcont_val))
  have ho2 : IsOpen {g : (Mat F a)ˣ | ∀ i j, ‖(↑g⁻¹ : Mat F a) i j‖ ≤ 1} := by
    have heq : {g : (Mat F a)ˣ | ∀ i j, ‖(↑g⁻¹ : Mat F a) i j‖ ≤ 1} =
        ⋂ i : Fin a, ⋂ j : Fin a, (fun g : (Mat F a)ˣ => (↑g⁻¹ : Mat F a) i j) ⁻¹' {x : F | ‖x‖ ≤ 1} := by
      ext g; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      hball_open.preimage ((continuous_apply j).comp ((continuous_apply i).comp hcont_inv))
  exact ho1.inter ho2

omit [ProperSpace F] in
lemma iwasawa_exists {a : ℕ} (g : (Mat F a)ˣ) :
    ∃ k ∈ Ksub F a, ∃ b ∈ Bsub F a, g = k * b := by
  suffices h : ∀ c : ℕ, c ≤ a → ∃ k ∈ Ksub F a,
      ∀ i j : Fin a, j.val < c → j < i → (((k * g : (Mat F a)ˣ) : Mat F a) i j = 0) by
    obtain ⟨k, hk, htri⟩ := h a le_rfl
    refine ⟨k⁻¹, (Ksub F a).inv_mem hk, k * g, fun i j hij => htri i j j.isLt hij, ?_⟩
    simp
  intro c
  induction c with
  | zero =>
    intro _
    exact ⟨1, (Ksub F a).one_mem, fun _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ c ih =>
    intro hca
    obtain ⟨k, hk, hprev⟩ := ih (Nat.le_of_succ_le hca)
    let c0 : Fin a := ⟨c, hca⟩
    let A : Mat F a := ((k * g : (Mat F a)ˣ) : Mat F a)
    have hA_det : Matrix.det A ≠ 0 := by
      have hdm : Matrix.det ((k * g : (Mat F a)ˣ) : Mat F a) *
          Matrix.det ((↑(k * g)⁻¹ : Mat F a)) = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
      exact left_ne_zero_of_mul_eq_one hdm
    have hex_nz : ∃ i : Fin a, c0 ≤ i ∧ A i c0 ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero_block : ∀ i j : Fin a, j ≤ c0 → c0 ≤ i → A i j = 0 := by
        intro i j hj hi
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact hall i hi
        · exact hprev i j hlt (lt_of_lt_of_le hlt hi)
      have hdet0 : Matrix.det A = 0 := by
        rw [Matrix.det_apply]
        refine Finset.sum_eq_zero fun σ _ => ?_
        suffices hprod0 : ∏ j : Fin a, A (σ j) j = 0 by simp [hprod0]
        by_contra hnz
        have hlt : ∀ j : Fin a, j ≤ c0 → σ j < c0 := by
          intro j hj
          by_contra hge
          have hle : c0 ≤ σ j := le_of_not_gt hge
          have h0 : A (σ j) j = 0 := hzero_block (σ j) j hj hle
          exact hnz (Finset.prod_eq_zero (Finset.mem_univ j) h0)
        let S1 : Finset (Fin a) := Finset.univ.filter (fun j : Fin a => j ≤ c0)
        let S2 : Finset (Fin a) := Finset.univ.filter (fun i : Fin a => i < c0)
        have hmaps : Set.MapsTo σ S1 S2 := fun j hj =>
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt j (Finset.mem_filter.mp hj).2⟩)
        have hle_card : S1.card ≤ S2.card :=
          Finset.card_le_card_of_injOn σ hmaps (fun _ _ _ _ heq => σ.injective heq)
        have hstrict : S2.card < S1.card := Finset.card_lt_card (by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_, fun heq => ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hi).2⟩
          · have hc0_mem : c0 ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
            rw [← heq] at hc0_mem
            exact lt_irrefl c0 (Finset.mem_filter.mp hc0_mem).2)
        exact not_lt_of_ge hle_card hstrict
      exact hA_det hdet0
    let Sge : Finset (Fin a) := Finset.univ.filter (fun i : Fin a => c0 ≤ i)
    have hSge_ne : Sge.Nonempty := ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    obtain ⟨i0, hi0_mem, hi0_max⟩ := Sge.exists_max_image (fun i => ‖A i c0‖) hSge_ne
    have hi0_ge : c0 ≤ i0 := (Finset.mem_filter.mp hi0_mem).2
    have hAi0_nz : A i0 c0 ≠ 0 := by
      obtain ⟨i1, hi1_ge, hi1_nz⟩ := hex_nz
      have hpos : 0 < ‖A i1 c0‖ := norm_pos_iff.mpr hi1_nz
      have hle := hi0_max i1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1_ge⟩)
      exact norm_pos_iff.mp (lt_of_lt_of_le hpos hle)
    let sw : Equiv.Perm (Fin a) := Equiv.swap c0 i0
    let Pm : Mat F a := Matrix.of fun i j => if j = sw i then (1 : F) else 0
    have hPm_sq : Pm * Pm = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (sw i)]
      · simp only [Pm, Matrix.of_apply, ↓reduceIte, one_mul]
        have hsw : sw (sw i) = i := Equiv.swap_apply_self c0 i0 i
        rw [hsw]
        by_cases h : i = j <;> simp [h, eq_comm]
      · intro r _ hr; simp [Pm, hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    let P : (Mat F a)ˣ := ⟨Pm, Pm, hPm_sq, hPm_sq⟩
    have hP_K : P ∈ Ksub F a := by
      have hent : ∀ i j, ‖Pm i j‖ ≤ 1 := fun i j => by
        by_cases h : j = sw i <;> simp [Pm, h]
      exact ⟨hent, hent⟩
    let A1 : Mat F a := Pm * A
    have hA1_apply : ∀ i j, A1 i j = A (sw i) j := by
      intro i j
      change (Pm * A) i j = A (sw i) j
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (sw i)]
      · simp [Pm]
      · intro r _ hr; simp [Pm, hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hA1_prev : ∀ i j : Fin a, j.val < c → j < i → A1 i j = 0 := by
      intro i j hj hij
      rw [hA1_apply]
      apply hprev (sw i) j hj
      by_cases hi : i < c0
      · have hne1 : i ≠ c0 := hi.ne
        have hne2 : i ≠ i0 := (lt_of_lt_of_le hi hi0_ge).ne
        have : sw i = i := Equiv.swap_apply_of_ne_of_ne hne1 hne2
        rwa [this]
      · have hi_ge : c0 ≤ i := le_of_not_gt hi
        have hsw_ge : c0 ≤ sw i := by
          by_cases h1 : i = c0
          · rw [h1, Equiv.swap_apply_left]; exact hi0_ge
          · by_cases h2 : i = i0
            · rw [h2, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi_ge
        exact lt_of_lt_of_le (show j < c0 from hj) hsw_ge
    have hA1_piv : A1 c0 c0 = A i0 c0 := by
      rw [hA1_apply]; simp [sw]
    have hA1_piv_nz : A1 c0 c0 ≠ 0 := by rw [hA1_piv]; exact hAi0_nz
    have hratio_le : ∀ i : Fin a, c0 < i → ‖A1 i c0 / A1 c0 c0‖ ≤ 1 := by
      intro i hi
      rw [norm_div, div_le_one (norm_pos_iff.mpr hA1_piv_nz), hA1_piv, hA1_apply]
      have hsw_ge : c0 ≤ sw i := by
        by_cases h2 : i = i0
        · rw [h2, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hi.ne' h2]; exact le_of_lt hi
      exact hi0_max (sw i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsw_ge⟩)
    let r : Fin a → F := fun i => if c0 < i then A1 i c0 / A1 c0 c0 else 0
    let Em : Mat F a := Matrix.of fun i j => (if i = j then (1 : F) else 0) - if j = c0 then r i else 0
    let Emi : Mat F a := Matrix.of fun i j => (if i = j then (1 : F) else 0) + if j = c0 then r i else 0
    have hr_c0 : r c0 = 0 := by simp [r]
    let Rm : Mat F a := Matrix.of fun i j => if j = c0 then r i else 0
    have hEm_eq : Em = 1 - Rm := by
      ext i j; simp [Em, Rm, Matrix.one_apply]
    have hEmi_eq : Emi = 1 + Rm := by
      ext i j; simp [Emi, Rm, Matrix.one_apply]
    have hRm_sq : Rm * Rm = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l = c0
      · subst hl; simp [Rm, hr_c0]
      · simp [Rm, hl]
    have hEm_mul : Em * Emi = 1 := by
      rw [hEm_eq, hEmi_eq, sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hRm_sq]
      abel
    have hEmi_mul : Emi * Em = 1 := by
      rw [hEm_eq, hEmi_eq, add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hRm_sq]
      abel
    let E : (Mat F a)ˣ := ⟨Em, Emi, hEm_mul, hEmi_mul⟩
    have hr_norm : ∀ i, ‖r i‖ ≤ 1 := fun i => by
      by_cases hi : c0 < i
      · simp only [r, hi, ↓reduceIte]; exact hratio_le i hi
      · simp [r, hi]
    have hE_K : E ∈ Ksub F a := by
      constructor
      · intro i j
        change ‖(if i = j then (1 : F) else 0) - if j = c0 then r i else 0‖ ≤ 1
        rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · by_cases h : i = j <;> simp [h]
        · rw [norm_neg]; by_cases h : j = c0 <;> simp [h, hr_norm i]
      · intro i j
        change ‖(if i = j then (1 : F) else 0) + if j = c0 then r i else 0‖ ≤ 1
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · by_cases h : i = j <;> simp [h]
        · by_cases h : j = c0 <;> simp [h, hr_norm i]
    refine ⟨E * P * k, (Ksub F a).mul_mem ((Ksub F a).mul_mem hE_K hP_K) hk, ?_⟩
    intro i j hj hij
    have hmat : ((E * P * k * g : (Mat F a)ˣ) : Mat F a) = Em * A1 := by
      simp only [Units.val_mul, A1, A, E, P, mul_assoc]
    rw [hmat]
    have hEA1 : (Em * A1) i j = A1 i j - r i * A1 c0 j := by
      rw [Matrix.mul_apply]
      have hterm : ∀ l : Fin a,
          Em i l * A1 l j =
          (if i = l then A1 l j else 0) - (if l = c0 then r i * A1 l j else 0) := by
        intro l
        change ((if i = l then (1 : F) else 0) - if l = c0 then r i else 0) * A1 l j = _
        split_ifs <;> simp_all
      simp_rw [hterm, Finset.sum_sub_distrib]
      have s1 : ∑ l : Fin a, (if i = l then A1 l j else 0) = A1 i j := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      have s2 : ∑ l : Fin a, (if l = c0 then r i * A1 l j else 0) = r i * A1 c0 j := by
        rw [Finset.sum_eq_single c0]
        · simp
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [s1, s2]
    rw [hEA1]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
    · have h1 : A1 i j = 0 := hA1_prev i j hj_lt hij
      by_cases hi : c0 < i
      · have h2 : A1 c0 j = 0 := hA1_prev c0 j hj_lt (show j < c0 from hj_lt)
        rw [h1, h2, mul_zero, sub_zero]
      · simp [r, hi, h1]
    · have hj_c0 : j = c0 := Fin.ext hj_eq
      subst hj_c0
      simp only [r, hij, ↓reduceIte]
      rw [div_mul_cancel₀ _ hA1_piv_nz, sub_self]

end Iwasawa

end HcNilCoadj
