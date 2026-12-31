import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Pointwise

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea


/-!
Sphere geometry foundations on `S^d ⊂ ℝ^{d+1}` for `d ≥ 2`:
normalized surface measure, orthogonal invariance, exact slice and cap-area integrals,
uniform Riesz potential, packing/covering nets, stereographic projection,
and the ambient spherical divergence theorem.
-/

abbrev Amb (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))
abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)
noncomputable abbrev S (d : ℕ) := Metric.sphere (0 : Amb d) 1

noncomputable def toAmb (d : ℕ) : (Fin (d + 1) → ℝ) ≃ Amb d :=
  (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm

noncomputable def ofAmb (d : ℕ) : Amb d ≃ (Fin (d + 1) → ℝ) :=
  EuclideanSpace.equiv (Fin (d + 1)) ℝ

lemma toAmb_apply {d : ℕ} (x : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    (toAmb d x) i = x i := rfl

lemma ofAmb_apply {d : ℕ} (x : Amb d) (i : Fin (d + 1)) :
    ofAmb d x i = x i := rfl

lemma norm_sq_amb {d : ℕ} (x : Amb d) :
    ‖x‖ ^ 2 = ∑ i : Fin (d + 1), (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun i _ => sq_nonneg _

lemma norm_amb_eq_sqrt {d : ℕ} (x : Amb d) :
    ‖x‖ = Real.sqrt (∑ i : Fin (d + 1), (x i) ^ 2) := by
  rw [← norm_sq_amb, Real.sqrt_sq (norm_nonneg x)]

lemma mem_sphere_iff_sum_sq {d : ℕ} (x : Fin (d + 1) → ℝ) :
    toAmb d x ∈ S d ↔ ∑ i : Fin (d + 1), (x i) ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  constructor
  · intro h
    have h2 : ‖toAmb d x‖ ^ 2 = 1 := by rw [h]; norm_num
    simpa [norm_sq_amb, toAmb_apply] using h2
  · intro h
    rw [norm_amb_eq_sqrt]
    simp [toAmb_apply, h]

lemma norm_sub_toAmb {d : ℕ} (x y : Fin (d + 1) → ℝ) :
    ‖toAmb d x - toAmb d y‖ = Real.sqrt (∑ i : Fin (d + 1), (x i - y i) ^ 2) := by
  rw [norm_amb_eq_sqrt]
  rfl

lemma norm_sub_sq_on_sphere {d : ℕ} (x y : S d) :
    ‖(x : Amb d) - (y : Amb d)‖ ^ 2 = 2 * (1 - ⟪(x : Amb d), (y : Amb d)⟫) := by
  have hx : ‖(x : Amb d)‖ = 1 := by simpa [Metric.mem_sphere] using x.2
  have hy : ‖(y : Amb d)‖ = 1 := by simpa [Metric.mem_sphere] using y.2
  rw [norm_sub_sq_real, hx, hy]
  ring

lemma norm_sub_le_two_on_sphere {d : ℕ} (x y : S d) :
    ‖(x : Amb d) - (y : Amb d)‖ ≤ 2 := by
  have hx : ‖(x : Amb d)‖ = 1 := by simpa [Metric.mem_sphere] using x.2
  have hy : ‖(y : Amb d)‖ = 1 := by simpa [Metric.mem_sphere] using y.2
  calc ‖(x : Amb d) - (y : Amb d)‖ ≤ ‖(x : Amb d)‖ + ‖(y : Amb d)‖ := norm_sub_le _ _
    _ = 2 := by rw [hx, hy]; norm_num

/-! ### Surface measure and normalized spherical measure -/

noncomputable abbrev surfMeasure (d : ℕ) : Measure (S d) :=
  (volume : Measure (Amb d)).toSphere

noncomputable def sphereArea (d : ℕ) : ℝ :=
  (surfMeasure d).real Set.univ

lemma surfMeasure_univ_ne_zero (d : ℕ) : surfMeasure d Set.univ ≠ 0 := by
  intro h
  have hzero : surfMeasure d = 0 := Measure.measure_univ_eq_zero.mp h
  have hne : surfMeasure d ≠ 0 := Measure.toSphere_ne_zero volume
  exact hne hzero

lemma surfMeasure_univ_ne_top (d : ℕ) : surfMeasure d Set.univ ≠ ⊤ :=
  measure_ne_top (surfMeasure d) Set.univ

lemma sphereArea_pos (d : ℕ) : 0 < sphereArea d := by
  unfold sphereArea
  rw [Measure.real]
  exact ENNReal.toReal_pos (surfMeasure_univ_ne_zero d) (surfMeasure_univ_ne_top d)

lemma surfMeasure_univ_eq_ofReal (d : ℕ) :
    surfMeasure d Set.univ = ENNReal.ofReal (sphereArea d) := by
  unfold sphereArea
  rw [Measure.real, ENNReal.ofReal_toReal (surfMeasure_univ_ne_top d)]

noncomputable def sigma (d : ℕ) : Measure (S d) :=
  (surfMeasure d Set.univ)⁻¹ • surfMeasure d

instance instIsProbabilityMeasureSigma (d : ℕ) : IsProbabilityMeasure (sigma d) := by
  constructor
  rw [sigma, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (surfMeasure_univ_ne_zero d) (surfMeasure_univ_ne_top d)]

lemma sigma_apply (d : ℕ) (s : Set (S d)) :
    sigma d s = ENNReal.ofReal (sphereArea d)⁻¹ * surfMeasure d s := by
  rw [sigma, smul_apply, smul_eq_mul, surfMeasure_univ_eq_ofReal,
    ENNReal.ofReal_inv_of_pos (sphereArea_pos d)]

lemma integral_sigma {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : S d → F) :
    ∫ y : S d, f y ∂(sigma d) = (sphereArea d)⁻¹ • ∫ y : S d, f y ∂(surfMeasure d) := by
  rw [sigma, integral_smul_measure, ENNReal.toReal_inv]
  rfl

lemma lintegral_sigma {d : ℕ} (f : S d → ℝ≥0∞) :
    ∫⁻ y : S d, f y ∂(sigma d) = ENNReal.ofReal (sphereArea d)⁻¹ * ∫⁻ y : S d, f y ∂(surfMeasure d) := by
  rw [sigma, lintegral_smul_measure, smul_eq_mul, surfMeasure_univ_eq_ofReal,
    ENNReal.ofReal_inv_of_pos (sphereArea_pos d)]

lemma integrable_sigma_iff {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : S d → F} :
    Integrable f (sigma d) ↔ Integrable f (surfMeasure d) := by
  rw [sigma]
  have h1 : (surfMeasure d Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (surfMeasure_univ_ne_top d)
  have h2 : (surfMeasure d Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (surfMeasure_univ_ne_zero d)
  exact integrable_smul_measure h1 h2

/-! ### Orthogonal invariance and Householder transitivity -/

noncomputable def sphereEquivOfIsometry {d : ℕ} (U : Amb d ≃ₗᵢ[ℝ] Amb d) : S d ≃ S d where
  toFun y := ⟨U y.1, by
    rw [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_sphere] using y.2⟩
  invFun y := ⟨U.symm y.1, by
    rw [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_sphere] using y.2⟩
  left_inv y := Subtype.ext (U.symm_apply_apply y.1)
  right_inv y := Subtype.ext (U.apply_symm_apply y.1)

lemma continuous_sphereEquivOfIsometry {d : ℕ} (U : Amb d ≃ₗᵢ[ℝ] Amb d) :
    Continuous (sphereEquivOfIsometry U) :=
  (U.continuous.comp continuous_subtype_val).subtype_mk _

lemma measurable_sphereEquivOfIsometry {d : ℕ} (U : Amb d ≃ₗᵢ[ℝ] Amb d) :
    Measurable (sphereEquivOfIsometry U) :=
  (continuous_sphereEquivOfIsometry U).measurable

lemma measurePreserving_surfMeasure_of_isometry {d : ℕ} (U : Amb d ≃ₗᵢ[ℝ] Amb d) :
    MeasurePreserving (sphereEquivOfIsometry U) (surfMeasure d) (surfMeasure d) := by
  refine ⟨measurable_sphereEquivOfIsometry U, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_sphereEquivOfIsometry U) hs]
  have hpre : MeasurableSet (sphereEquivOfIsometry U ⁻¹' s) :=
    (measurable_sphereEquivOfIsometry U) hs
  rw [surfMeasure, Measure.toSphere_apply' volume hpre, Measure.toSphere_apply' volume hs]
  congr 1
  have himg : U ⁻¹' (Ioo (0 : ℝ) 1 • ((Subtype.val : S d → Amb d) '' s)) =
      Ioo (0 : ℝ) 1 • ((Subtype.val : S d → Amb d) '' (sphereEquivOfIsometry U ⁻¹' s)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_smul, Set.mem_image, sphereEquivOfIsometry]
    constructor
    · rintro ⟨t, ht, y, ⟨z, hz, rfl⟩, hxy⟩
      refine ⟨t, ht, U.symm z.1, ⟨⟨U.symm z.1, ?_⟩, ?_, rfl⟩, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map]
        simpa [Metric.mem_sphere] using z.2
      · simpa [Equiv.coe_fn_mk, U.apply_symm_apply] using hz
      · apply U.injective
        rw [map_smul, U.apply_symm_apply, hxy]
    · rintro ⟨t, ht, y, ⟨z, hz, rfl⟩, hxy⟩
      refine ⟨t, ht, U z.1, ⟨⟨U z.1, ?_⟩, hz, rfl⟩, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map]
        simpa [Metric.mem_sphere] using z.2
      · rw [← hxy, map_smul]
  rw [← himg]
  have hmpU : MeasurePreserving U.toHomeomorph.toMeasurableEquiv volume volume :=
    U.measurePreserving
  exact hmpU.measure_preimage_equiv (Ioo (0 : ℝ) 1 • ((Subtype.val : S d → Amb d) '' s))

lemma measurePreserving_sigma_of_isometry {d : ℕ} (U : Amb d ≃ₗᵢ[ℝ] Amb d) :
    MeasurePreserving (sphereEquivOfIsometry U) (sigma d) (sigma d) := by
  refine ⟨measurable_sphereEquivOfIsometry U, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_sphereEquivOfIsometry U) hs, sigma, smul_apply, smul_apply,
    (measurePreserving_surfMeasure_of_isometry U).measure_preimage hs.nullMeasurableSet]

noncomputable def householderMap {d : ℕ} (w : Amb d) : Amb d →ₗ[ℝ] Amb d where
  toFun x := x - ((2 / ‖w‖ ^ 2) * ⟪x, w⟫) • w
  map_add' x y := by
    rw [inner_add_left, mul_add, add_smul]
    abel
  map_smul' c x := by
    rw [inner_smul_left, RingHom.id_apply, smul_sub]
    simp only [RCLike.conj_to_real, mul_left_comm, smul_smul]

lemma householderMap_involutive {d : ℕ} {w : Amb d} (hw : w ≠ 0) (x : Amb d) :
    householderMap w (householderMap w x) = x := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  simp only [householderMap, LinearMap.coe_mk, AddHom.coe_mk,
    inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have h1 : 2 / ‖w‖ ^ 2 * (⟪x, w⟫ - 2 / ‖w‖ ^ 2 * ⟪x, w⟫ * ‖w‖ ^ 2) =
      -(2 / ‖w‖ ^ 2 * ⟪x, w⟫) := by field_simp [hw2]; ring
  rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]

lemma householderMap_norm {d : ℕ} {w : Amb d} (hw : w ≠ 0) (x : Amb d) :
    ‖householderMap w x‖ = ‖x‖ := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hsq : ‖householderMap w x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [householderMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hw2]
    ring
  nlinarith [norm_nonneg (householderMap w x), norm_nonneg x]

noncomputable def householder {d : ℕ} {w : Amb d} (hw : w ≠ 0) : Amb d ≃ₗᵢ[ℝ] Amb d where
  toFun := householderMap w
  invFun := householderMap w
  map_add' := (householderMap w).map_add
  map_smul' := (householderMap w).map_smul
  left_inv := householderMap_involutive hw
  right_inv := householderMap_involutive hw
  norm_map' := householderMap_norm hw

lemma exists_isometry_map_eq {d : ℕ} (z₁ z₂ : S d) :
    ∃ U : Amb d ≃ₗᵢ[ℝ] Amb d, U z₁.1 = z₂.1 := by
  by_cases h : z₁ = z₂
  · subst h
    exact ⟨LinearIsometryEquiv.refl ℝ (Amb d), rfl⟩
  · have hw : z₁.1 - z₂.1 ≠ 0 := sub_ne_zero.mpr (fun h' => h (Subtype.ext h'))
    refine ⟨householder hw, ?_⟩
    have hz1 : ‖z₁.1‖ = 1 := by simp [Metric.mem_sphere]
    have hz2 : ‖z₂.1‖ = 1 := by simp [Metric.mem_sphere]
    have hnw : ‖z₁.1 - z₂.1‖ ^ 2 = 2 * ⟪z₁.1, z₁.1 - z₂.1⟫ := by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hz1, hz2]
      ring
    have hw2 : ‖z₁.1 - z₂.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have hcoeff : 2 / ‖z₁.1 - z₂.1‖ ^ 2 * ⟪z₁.1, z₁.1 - z₂.1⟫ = 1 := by
      have : 2 / ‖z₁.1 - z₂.1‖ ^ 2 * ⟪z₁.1, z₁.1 - z₂.1⟫ =
          (2 * ⟪z₁.1, z₁.1 - z₂.1⟫) / ‖z₁.1 - z₂.1‖ ^ 2 := by ring
      rw [this, ← hnw, div_self hw2]
    change z₁.1 - (2 / ‖z₁.1 - z₂.1‖ ^ 2 * ⟪z₁.1, z₁.1 - z₂.1⟫) • (z₁.1 - z₂.1) = z₂.1
    rw [hcoeff, one_smul, sub_sub_cancel]

/-! ### Exact slice, radial, and cap-area integrals -/

noncomputable def northPole (d : ℕ) : S d :=
  ⟨EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩

noncomputable def splitAmb (d : ℕ) : Amb d ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Ed d) where
  toFun x := WithLp.toLp 2 (x 0, (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => x i.succ))
  invFun p := (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.cons p.ofLp.1 (fun i => p.ofLp.2 i))
  map_add' x y := by
    apply WithLp.ofLp_injective
    ext
    · rfl
    · rfl
  map_smul' c x := by
    apply WithLp.ofLp_injective
    ext
    · rfl
    · rfl
  left_inv x := by
    ext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl
  right_inv p := by
    apply WithLp.ofLp_injective
    ext
    · rfl
    · rfl
  norm_map' x := by
    have h1 : ‖WithLp.toLp 2 (x 0, (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => x i.succ))‖ ^ 2 =
        (x 0) ^ 2 + ∑ i : Fin d, (x i.succ) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖x 0‖ ^ 2 + ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => x i.succ)‖ ^ 2 =
        (x 0) ^ 2 + ∑ i : Fin d, (x i.succ) ^ 2
      rw [Real.norm_eq_abs, sq_abs]
      congr 1
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
    have h2 : ‖x‖ ^ 2 = (x 0) ^ 2 + ∑ i : Fin d, (x i.succ) ^ 2 := by
      rw [norm_sq_amb, Fin.sum_univ_succ]
    have hsq : ‖WithLp.toLp 2 (x 0, (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => x i.succ))‖ ^ 2 =
        ‖x‖ ^ 2 := h1.trans h2.symm
    change ‖WithLp.toLp 2 (x 0, (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => x i.succ))‖ = ‖x‖
    nlinarith [norm_nonneg x,
      norm_nonneg (WithLp.toLp 2 (x 0, (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => x i.succ)))]

noncomputable def splitAmbMeas (d : ℕ) : Amb d ≃ᵐ ℝ × Ed d :=
  (splitAmb d).toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (ℝ × Ed d)).symm

lemma measurePreserving_splitAmbMeas (d : ℕ) :
    MeasurePreserving (splitAmbMeas d) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (splitAmb d) volume volume := (splitAmb d).measurePreserving
  have h2 : MeasurePreserving (@WithLp.ofLp 2 (ℝ × Ed d)) volume (volume.prod volume) :=
    WithLp.volume_preserving_ofLp ℝ (Ed d)
  exact h2.comp h1

noncomputable def slicePt {d : ℕ} (θ : ℝ) (ω : Metric.sphere (0 : Ed d) 1) : S d :=
  ⟨(splitAmb d).symm (WithLp.toLp 2 (Real.cos θ, (Real.sin θ) • (ω : Ed d))), by
    rw [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map]
    have hω : ‖(ω : Ed d)‖ = 1 := by simp [Metric.mem_sphere]
    have hsq : ‖WithLp.toLp 2 (Real.cos θ, (Real.sin θ) • (ω : Ed d))‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖Real.cos θ‖ ^ 2 + ‖(Real.sin θ) • (ω : Ed d)‖ ^ 2 = 1
      rw [Real.norm_eq_abs, sq_abs, norm_smul, Real.norm_eq_abs, hω, mul_one, sq_abs]
      exact Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg (WithLp.toLp 2 (Real.cos θ, (Real.sin θ) • (ω : Ed d)))]⟩

lemma slicePt_zero_coord {d : ℕ} (θ : ℝ) (ω : Metric.sphere (0 : Ed d) 1) :
    (slicePt θ ω).1 0 = Real.cos θ := rfl

lemma slicePt_dist_northPole {d : ℕ} {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi)
    (ω : Metric.sphere (0 : Ed d) 1) :
    ‖(slicePt θ ω : Amb d) - (northPole d : Amb d)‖ = 2 * Real.sin (θ / 2) := by
  have hsin : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hsq : ‖(slicePt θ ω : Amb d) - (northPole d : Amb d)‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [norm_sub_sq_on_sphere]
    have hinn : ⟪(slicePt θ ω : Amb d), (northPole d : Amb d)⟫ = Real.cos θ := by
      rw [northPole, EuclideanSpace.inner_single_right, one_mul, slicePt_zero_coord]
      simp
    rw [hinn]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at this
      nlinarith [Real.cos_sq_add_sin_sq (θ / 2)]
    rw [hcos]
    ring
  nlinarith [norm_nonneg ((slicePt θ ω : Amb d) - (northPole d : Amb d))]

lemma polar2d_lintegral (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p in (Set.univ : Set ℝ) ×ˢ Ioi (0 : ℝ), g p ∂(volume.prod volume) =
      ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal q.1 * g (q.1 * Real.cos q.2, q.1 * Real.sin q.2) ∂(volume.prod volume) := by
  let f : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
  let s : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi
  have hs : MeasurableSet s := measurableSet_Ioi.prod measurableSet_Ioo
  let f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun q =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Real.cos q.2, Real.sin q.2) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-q.1 * Real.sin q.2, q.1 * Real.cos q.2)
  have hf' : ∀ q ∈ s, HasFDerivWithinAt f (f' q) s q := by
    intro q _
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 * Real.cos p.2)
        ((Real.cos q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-q.1 * Real.sin q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
      have ha : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
        hasFDerivAt_fst
      have hb : HasFDerivAt (fun p : ℝ × ℝ => Real.cos p.2)
          ((-Real.sin q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
        have h := (Real.hasDerivAt_cos q.2).comp_hasFDerivAt q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
        exact h.congr_fderiv (ContinuousLinearMap.ext fun p => by simp)
      refine (ha.mul hb).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
      simp
      ring
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.1 * Real.sin p.2)
        ((Real.sin q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (q.1 * Real.cos q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
      have ha : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
        hasFDerivAt_fst
      have hb : HasFDerivAt (fun p : ℝ × ℝ => Real.sin p.2)
          ((Real.cos q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
        have h := (Real.hasDerivAt_sin q.2).comp_hasFDerivAt q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
        exact h.congr_fderiv (ContinuousLinearMap.ext fun p => by simp)
      refine (ha.mul hb).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
      simp
      ring
    have hpair := h1.prodMk h2
    refine hpair.hasFDerivWithinAt.congr_fderiv ?_
    ext ⟨u, v⟩ <;> simp [f', mul_comm, mul_left_comm]
  have hdet : ∀ q ∈ s, |(f' q).det| = q.1 := by
    intro q hq
    have hval : (f' q).det = q.1 := by
      let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
        Module.Basis.ofEquivFun
          { toFun := fun p i => if i = 0 then p.1 else p.2
            invFun := fun v => (v 0, v 1)
            map_add' := fun p₁ p₂ => by ext i; fin_cases i <;> simp
            map_smul' := fun c p => by ext i; fin_cases i <;> simp
            left_inv := fun ⟨a, b⟩ => rfl
            right_inv := fun v => by ext i; fin_cases i <;> simp }
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
      have hmat : LinearMap.toMatrix b b (f' q : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
          !![Real.cos q.2, -q.1 * Real.sin q.2; Real.sin q.2, q.1 * Real.cos q.2] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [b, f', LinearMap.toMatrix_apply]
      rw [hmat, Matrix.det_fin_two_of]
      calc Real.cos q.2 * (q.1 * Real.cos q.2) - -q.1 * Real.sin q.2 * Real.sin q.2
          = q.1 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
        _ = q.1 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = q.1 := mul_one _
    rw [hval, abs_of_pos hq.1]
  have hinj : InjOn f s := by
    rintro ⟨r₁, θ₁⟩ h₁ ⟨r₂, θ₂⟩ h₂ heq
    have hx : r₁ * Real.cos θ₁ = r₂ * Real.cos θ₂ := congrArg Prod.fst heq
    have hy : r₁ * Real.sin θ₁ = r₂ * Real.sin θ₂ := congrArg Prod.snd heq
    have hr1 : 0 < r₁ := h₁.1
    have hr2 : 0 < r₂ := h₂.1
    have hr_sq : r₁ ^ 2 = r₂ ^ 2 := by
      have h1s : r₁ ^ 2 = (r₁ * Real.cos θ₁) ^ 2 + (r₁ * Real.sin θ₁) ^ 2 := by
        nlinarith [Real.cos_sq_add_sin_sq θ₁]
      have h2s : r₂ ^ 2 = (r₂ * Real.cos θ₂) ^ 2 + (r₂ * Real.sin θ₂) ^ 2 := by
        nlinarith [Real.cos_sq_add_sin_sq θ₂]
      rw [h1s, hx, hy, ← h2s]
    have hr : r₁ = r₂ := by nlinarith
    subst hr
    have hcos : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ hr1.ne' hx
    have hθ : θ₁ = θ₂ := Real.injOn_cos ⟨h₁.2.1.le, h₁.2.2.le⟩ ⟨h₂.2.1.le, h₂.2.2.le⟩ hcos
    exact Prod.ext rfl hθ
  have himg : f '' s = (Set.univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioi,
      Set.mem_Ioo, s, f]
    constructor
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ1, hθ2⟩, hxy⟩
      have hy : y = r * Real.sin θ := (congrArg Prod.snd hxy).symm
      rw [hy]
      exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ1 hθ2)
    · intro hy
      set r := Real.sqrt (x ^ 2 + y ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hxle : |x / r| ≤ 1 := by
        rw [abs_div, abs_of_pos hr, div_le_one hr]
        have : x ^ 2 ≤ r ^ 2 := by rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg y]
        nlinarith [abs_nonneg x, sq_abs x]
      have hxlt : |x / r| < 1 := by
        rw [abs_div, abs_of_pos hr, div_lt_one hr]
        have : x ^ 2 < r ^ 2 := by rw [Real.sq_sqrt (by positivity)]; nlinarith
        nlinarith [abs_nonneg x, sq_abs x]
      set θ := Real.arccos (x / r)
      have hθ1 : 0 < θ := Real.arccos_pos.mpr (abs_lt.mp hxlt).2
      have hθ2 : θ < Real.pi := Real.arccos_lt_pi.mpr (abs_lt.mp hxlt).1
      refine ⟨(r, θ), ⟨hr, hθ1, hθ2⟩, Prod.ext ?_ ?_⟩
      · rw [Real.cos_arccos (abs_le.mp hxle).1 (abs_le.mp hxle).2, mul_div_cancel₀ _ hr.ne']
      · rw [Real.sin_arccos]
        have hsin : r * Real.sqrt (1 - (x / r) ^ 2) = y := by
          have h1nn : 0 ≤ 1 - (x / r) ^ 2 := by
            have h1 : (x / r) ^ 2 ≤ 1 := by
              have := sq_abs (x / r)
              nlinarith [abs_nonneg (x / r), hxle]
            linarith
          have hsq : (r * Real.sqrt (1 - (x / r) ^ 2)) ^ 2 = y ^ 2 := by
            rw [mul_pow, Real.sq_sqrt h1nn, div_pow]
            have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
            have hmul : r ^ 2 * (1 - x ^ 2 / r ^ 2) = r ^ 2 - x ^ 2 := by
              field_simp [hr.ne']
            rw [hmul, hr2]
            ring
          have hnn : 0 ≤ r * Real.sqrt (1 - (x / r) ^ 2) := by positivity
          nlinarith
        exact hsin
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [← hvol, ← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hf' hinj g]
  refine setLIntegral_congr_fun hs (fun q hq => ?_)
  rw [hdet q hq]

lemma gaussian_radial_moment_pos (d : ℕ) :
    0 < ∫ r in Ioi (0 : ℝ), r ^ d * Real.exp (-r ^ 2) := by
  have hint : IntegrableOn (fun r : ℝ => r ^ d * Real.exp (-r ^ 2)) (Ioi 0) volume := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one (s := (d : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) d])
    refine h.congr_fun (fun r hr => ?_) measurableSet_Ioi
    simp [Real.rpow_natCast, mul_comm]
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun r : ℝ => r ^ d * Real.exp (-r ^ 2)) := by
      intro r hr
      simp only [Function.mem_support, ne_eq]
      exact (mul_pos (pow_pos hr d) (Real.exp_pos _)).ne'
    have hvol : volume (Ioi (0 : ℝ)) = ⊤ := Real.volume_Ioi
    have hpos : 0 < volume (Ioi (0 : ℝ)) := by rw [hvol]; exact ENNReal.zero_lt_top
    exact lt_of_lt_of_le hpos (measure_mono (Set.subset_inter hsub Subset.rfl))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg hr.le d) (Real.exp_pos _).le
  · exact hint

lemma gaussian_radial_moment_ne_top (d : ℕ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) ≠ ⊤ := by
  have hint : IntegrableOn (fun r : ℝ => r ^ d * Real.exp (-r ^ 2)) (Ioi 0) volume := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one (s := (d : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) d])
    refine h.congr_fun (fun r hr => ?_) measurableSet_Ioi
    simp [Real.rpow_natCast, mul_comm]
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · exact ENNReal.ofReal_ne_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg hr.le d) (Real.exp_pos _).le

lemma surfMeasure_slice_lintegral {d : ℕ} (hd : 1 ≤ d) {F : S d → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ y : S d, F y ∂(surfMeasure d) =
      ∫⁻ ω : Metric.sphere (0 : Ed d) 1,
        ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal ((Real.sin θ) ^ (d - 1)) * F (slicePt θ ω)
        ∂volume ∂((volume : Measure (Ed d)).toSphere) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : Nontrivial (Ed d) := inferInstance
  let M : ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2))
  have hM0 : M ≠ 0 := by
    have hint : IntegrableOn (fun r : ℝ => r ^ d * Real.exp (-r ^ 2)) (Ioi 0) volume := by
      have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one (s := (d : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) d])
      refine h.congr_fun (fun r hr => ?_) measurableSet_Ioi
      simp [Real.rpow_natCast, mul_comm]
    have hpos := gaussian_radial_moment_pos d
    have heq : M = ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r ^ d * Real.exp (-r ^ 2)) :=
      (ofReal_integral_eq_lintegral_ofReal hint (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact mul_nonneg (pow_nonneg hr.le d) (Real.exp_pos _).le)).symm
    rw [heq]
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have hMtop : M ≠ ⊤ := gaussian_radial_moment_ne_top d
  let unitDir : Amb d → S d := fun x =>
    if hx : x = 0 then northPole d else
      ⟨‖x‖⁻¹ • x, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  have hunitMeas : Measurable unitDir := by
    have hsub : Measurable (fun x : Amb d => (‖x‖⁻¹ • x : Amb d)) :=
      measurable_norm.inv.smul measurable_id
    intro s hs
    have hpre : unitDir ⁻¹' s =
        (({(0 : Amb d)} : Set (Amb d)) ∩ (fun _ => northPole d) ⁻¹' s) ∪
        (({(0 : Amb d)}ᶜ : Set (Amb d)) ∩ (fun x => ‖x‖⁻¹ • x) ⁻¹' (Subtype.val '' s)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff,
        Set.mem_compl_iff, Set.mem_image, unitDir]
      by_cases hx : x = 0
      · simp [hx]
      · simp only [hx, ↓reduceDIte, not_false_eq_true, false_and, false_or, true_and]
        constructor
        · intro h
          refine ⟨⟨‖x‖⁻¹ • x, ?_⟩, h, rfl⟩
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
        · rintro ⟨y, hy, heq⟩
          have hy_eq : y = ⟨‖x‖⁻¹ • x, by
              rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩ := Subtype.ext heq
          rwa [← hy_eq]
    rw [hpre]
    have hm1 : MeasurableSet (({(0 : Amb d)} : Set (Amb d)) ∩ (fun _ => northPole d) ⁻¹' s) :=
      (measurableSet_singleton 0).inter (measurable_const hs)
    have himg : MeasurableSet ((Subtype.val : S d → Amb d) '' s) :=
      (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image.mpr hs
    exact hm1.union ((measurableSet_singleton 0).compl.inter (hsub himg))
  let G : Amb d → ℝ≥0∞ := fun x =>
    if x = 0 then 0 else ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) * F (unitDir x)
  have hGmeas : Measurable G := by
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_norm.pow_const 2).neg)).mul (hF.comp hunitMeas)
  -- Way 1: polar coordinates on Amb d
  have hway1 : ∫⁻ x : Amb d, G x ∂volume = M * ∫⁻ y : S d, F y ∂(surfMeasure d) := by
    have h0 : ∫⁻ x : Amb d, G x ∂volume =
        ∫⁻ x : ({(0 : Amb d)}ᶜ : Set (Amb d)), G x.1 ∂(volume.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl G,
        restrict_compl_singleton]
    rw [h0]
    have hmp := (volume : Measure (Amb d)).measurePreserving_homeomorphUnitSphereProd
    have hdim : Module.finrank ℝ (Amb d) - 1 = d := by
      simp [Amb]
    rw [hdim] at hmp
    let G' : S d × Ioi (0 : ℝ) → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (Real.exp (-(p.2 : ℝ) ^ 2)) * F p.1
    have hcomp : ∀ x : ({(0 : Amb d)}ᶜ : Set (Amb d)),
        G x.1 = G' (homeomorphUnitSphereProd (Amb d) x) := by
      intro x
      have hx : x.1 ≠ 0 := x.2
      simp only [G, G', unitDir, hx, ↓reduceIte, ↓reduceDIte, homeomorphUnitSphereProd_apply_snd_coe]
      congr 2
      apply Subtype.ext
      simp [homeomorphUnitSphereProd]
    simp_rw [hcomp]
    rw [hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)]
    have hG'meas : Measurable G' := by
      have h1 : Measurable (fun p : S d × Ioi (0 : ℝ) =>
          ENNReal.ofReal (Real.exp (-(p.2 : ℝ) ^ 2))) := by fun_prop
      exact h1.mul (hF.comp measurable_fst)
    rw [lintegral_prod _ hG'meas.aemeasurable]
    have hinner : ∀ y : S d,
        ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(r : ℝ) ^ 2)) * F y
          ∂(Measure.volumeIoiPow d) = M * F y := by
      intro y
      rw [lintegral_mul_const _ (by fun_prop)]
      congr 1
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul
        (Measure.comap Subtype.val volume)
        (f := fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ d))
        (g := fun r : Ioi (0 : ℝ) => ENNReal.ofReal (Real.exp (-(r.1) ^ 2)))
        (by fun_prop) (by fun_prop)]
      simp only [Pi.mul_apply]
      rw [lintegral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => ENNReal.ofReal (r ^ d) * ENNReal.ofReal (Real.exp (-r ^ 2)))]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      rw [← ENNReal.ofReal_mul (pow_nonneg hr.le d)]
    dsimp only [G']
    simp_rw [hinner]
    rw [lintegral_const_mul _ hF]
  -- Way 2: Fubini on ℝ × Ed d, polar on Ed d, then 2D polar on ℝ × (0, ∞)
  have hway2 : ∫⁻ x : Amb d, G x ∂volume =
      M * ∫⁻ ω : Metric.sphere (0 : Ed d) 1,
        ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal ((Real.sin θ) ^ (d - 1)) * F (slicePt θ ω)
        ∂volume ∂((volume : Measure (Ed d)).toSphere) := by
    have hsplit : ∫⁻ x : Amb d, G x ∂volume =
        ∫⁻ p : ℝ × Ed d, G ((splitAmbMeas d).symm p) ∂(volume.prod volume) := by
      have hmp := measurePreserving_splitAmbMeas d
      have h1 := hmp.lintegral_comp_emb (splitAmbMeas d).measurableEmbedding
        (fun p => G ((splitAmbMeas d).symm p))
      simpa only [MeasurableEquiv.symm_apply_apply] using h1
    rw [hsplit]
    have hmeasP : Measurable (fun p : ℝ × Ed d => G ((splitAmbMeas d).symm p)) :=
      hGmeas.comp (splitAmbMeas d).symm.measurable
    rw [lintegral_prod _ hmeasP.aemeasurable]
    -- Apply polar coordinates on Ed d for each fixed x₀ : ℝ
    have hmpE := (volume : Measure (Ed d)).measurePreserving_homeomorphUnitSphereProd
    have hdimE : Module.finrank ℝ (Ed d) - 1 = d - 1 := by simp [Ed]
    rw [hdimE] at hmpE
    have hstep1 : ∀ x₀ : ℝ,
        ∫⁻ x' : Ed d, G ((splitAmbMeas d).symm (x₀, x')) ∂volume =
          ∫⁻ ω : Metric.sphere (0 : Ed d) 1,
            ∫⁻ ρ in Ioi (0 : ℝ),
              ENNReal.ofReal (ρ ^ (d - 1)) *
                G ((splitAmbMeas d).symm (x₀, ρ • (ω : Ed d)))
            ∂volume ∂((volume : Measure (Ed d)).toSphere) := by
      intro x₀
      conv_lhs =>
        rw [← restrict_compl_singleton (μ := (volume : Measure (Ed d))) 0,
          ← lintegral_subtype_comap (measurableSet_singleton _).compl]
      let Hx : Metric.sphere (0 : Ed d) 1 × Ioi (0 : ℝ) → ℝ≥0∞ := fun q =>
        G ((splitAmbMeas d).symm (x₀, (q.2 : ℝ) • (q.1 : Ed d)))
      have hcompE : ∀ u : ({(0 : Ed d)}ᶜ : Set (Ed d)),
          G ((splitAmbMeas d).symm (x₀, u.1)) = Hx (homeomorphUnitSphereProd (Ed d) u) := by
        intro u
        simp only [Hx, homeomorphUnitSphereProd_apply_snd_coe]
        congr 3
        have hu : u.1 ≠ 0 := u.2
        have hpos : ‖u.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu
        simp [homeomorphUnitSphereProd, smul_inv_smul₀ hpos]
      simp_rw [hcompE]
      rw [hmpE.lintegral_comp_emb (Homeomorph.measurableEmbedding _)]
      have hHxmeas : Measurable Hx := by
        refine hGmeas.comp ((splitAmbMeas d).symm.measurable.comp ?_)
        exact measurable_const.prodMk
          ((measurable_subtype_coe.comp measurable_snd).smul
            (measurable_subtype_coe.comp measurable_fst))
      rw [lintegral_prod _ hHxmeas.aemeasurable]
      refine lintegral_congr fun ω => ?_
      change ∫⁻ y : Ioi (0 : ℝ), Hx (ω, y) ∂(Measure.volumeIoiPow (d - 1)) = _
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul
        (Measure.comap Subtype.val volume)
        (f := fun ρ : Ioi (0 : ℝ) => ENNReal.ofReal (ρ.1 ^ (d - 1)))
        (g := fun ρ : Ioi (0 : ℝ) => Hx (ω, ρ))
        (by fun_prop) (hHxmeas.comp (measurable_const.prodMk measurable_id))]
      simp only [Pi.mul_apply, Hx]
      rw [lintegral_subtype_comap measurableSet_Ioi
        (fun ρ : ℝ => ENNReal.ofReal (ρ ^ (d - 1)) *
          G ((splitAmbMeas d).symm (x₀, ρ • (ω : Ed d))))]
    simp_rw [hstep1]
    -- Swap x₀ and ω by Tonelli
    have hmeasSwap : Measurable (fun p : ℝ × Metric.sphere (0 : Ed d) 1 =>
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
          G ((splitAmbMeas d).symm (p.1, ρ • (p.2 : Ed d))) ∂volume) := by
      refine Measurable.lintegral_prod_right ?_
      have hm1 : Measurable (fun q : (ℝ × Metric.sphere (0 : Ed d) 1) × ℝ =>
          ENNReal.ofReal (q.2 ^ (d - 1))) := by fun_prop
      have hm2 : Measurable (fun q : (ℝ × Metric.sphere (0 : Ed d) 1) × ℝ =>
          G ((splitAmbMeas d).symm (q.1.1, q.2 • (q.1.2 : Ed d)))) :=
        hGmeas.comp ((splitAmbMeas d).symm.measurable.comp
          ((measurable_fst.comp measurable_fst).prodMk
            (measurable_snd.smul (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)))))
      exact hm1.mul hm2
    rw [lintegral_lintegral_swap hmeasSwap.aemeasurable]
    -- For each fixed ω, combine x₀ ∈ ℝ and ρ ∈ Ioi 0 into 2D polar (r, θ)
    have hstep2 : ∀ ω : Metric.sphere (0 : Ed d) 1,
        ∫⁻ x₀ : ℝ, ∫⁻ ρ in Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (d - 1)) *
            G ((splitAmbMeas d).symm (x₀, ρ • (ω : Ed d))) ∂volume ∂volume =
        M * ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal ((Real.sin θ) ^ (d - 1)) * F (slicePt θ ω) ∂volume := by
      intro ω
      let gω : ℝ × ℝ → ℝ≥0∞ := fun p =>
        ENNReal.ofReal (p.2 ^ (d - 1)) * G ((splitAmbMeas d).symm (p.1, p.2 • (ω : Ed d)))
      have hgω : Measurable gω := by
        have hm1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ (d - 1))) := by fun_prop
        have hm2 : Measurable (fun p : ℝ × ℝ =>
            G ((splitAmbMeas d).symm (p.1, p.2 • (ω : Ed d)))) :=
          hGmeas.comp ((splitAmbMeas d).symm.measurable.comp
            (measurable_fst.prodMk (measurable_snd.smul measurable_const)))
        exact hm1.mul hm2
      have hprod : ∫⁻ x₀ : ℝ, ∫⁻ ρ in Ioi (0 : ℝ), gω (x₀, ρ) ∂volume ∂volume =
          ∫⁻ p in (Set.univ : Set ℝ) ×ˢ Ioi (0 : ℝ), gω p ∂(volume.prod volume) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hgω.aemeasurable]
      rw [hprod, polar2d_lintegral gω]
      rw [← Measure.prod_restrict, lintegral_prod]
      swap
      · refine ((ENNReal.measurable_ofReal.comp measurable_fst).mul
          (hgω.comp ((measurable_fst.mul (Real.measurable_cos.comp measurable_snd)).prodMk
            (measurable_fst.mul (Real.measurable_sin.comp measurable_snd))))).aemeasurable
      have hsimp : ∀ r : ℝ, 0 < r → ∀ θ : ℝ, θ ∈ Ioo (0 : ℝ) Real.pi →
          ENNReal.ofReal r * gω (r * Real.cos θ, r * Real.sin θ) =
            ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) *
              (ENNReal.ofReal ((Real.sin θ) ^ (d - 1)) * F (slicePt θ ω)) := by
        intro r hr θ hθ
        have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        have hω1 : ‖(ω : Ed d)‖ = 1 := by simp [Metric.mem_sphere]
        set pt := (splitAmbMeas d).symm (r * Real.cos θ, (r * Real.sin θ) • (ω : Ed d))
        have hpt_eq : pt = r • (slicePt θ ω : Amb d) := by
          change (splitAmb d).symm (WithLp.toLp 2 (r * Real.cos θ, (r * Real.sin θ) • (ω : Ed d))) =
            r • (splitAmb d).symm (WithLp.toLp 2 (Real.cos θ, (Real.sin θ) • (ω : Ed d)))
          rw [← map_smul]
          congr 1
          apply WithLp.ofLp_injective
          ext
          · simp [smul_eq_mul]
          · simp [smul_smul]
        have hnorm : ‖pt‖ = r := by
          rw [hpt_eq, norm_smul, Real.norm_of_nonneg hr.le,
            show ‖(slicePt θ ω : Amb d)‖ = 1 by simp [Metric.mem_sphere],
            mul_one]
        have hne : pt ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hnorm
          linarith
        have hunit : unitDir pt = slicePt θ ω := by
          simp only [unitDir, hne, ↓reduceDIte]
          apply Subtype.ext
          change ‖pt‖⁻¹ • pt = (slicePt θ ω).1
          rw [hnorm, hpt_eq, inv_smul_smul₀ hr.ne']
        have hGpt : G pt = ENNReal.ofReal (Real.exp (-r ^ 2)) * F (slicePt θ ω) := by
          simp only [G, hne, ↓reduceIte, hnorm, hunit]
        change ENNReal.ofReal r * (ENNReal.ofReal ((r * Real.sin θ) ^ (d - 1)) * G pt) = _
        rw [hGpt, mul_pow, ENNReal.ofReal_mul (pow_nonneg hr.le _),
          ENNReal.ofReal_mul (pow_nonneg hr.le _)]
        have hpow : ENNReal.ofReal r * ENNReal.ofReal (r ^ (d - 1)) = ENNReal.ofReal (r ^ d) := by
          rw [← ENNReal.ofReal_mul hr.le]
          congr 1
          have : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
          conv_rhs => rw [this, pow_succ]
          ring
        calc ENNReal.ofReal r * (ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal (Real.sin θ ^ (d - 1)) *
              (ENNReal.ofReal (Real.exp (-r ^ 2)) * F (slicePt θ ω)))
            = (ENNReal.ofReal r * ENNReal.ofReal (r ^ (d - 1))) *
              ENNReal.ofReal (Real.exp (-r ^ 2)) *
              (ENNReal.ofReal (Real.sin θ ^ (d - 1)) * F (slicePt θ ω)) := by ring
          _ = ENNReal.ofReal (r ^ d) * ENNReal.ofReal (Real.exp (-r ^ 2)) *
              (ENNReal.ofReal (Real.sin θ ^ (d - 1)) * F (slicePt θ ω)) := by rw [hpow]
      have hcongr : ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
            ENNReal.ofReal r * gω (r * Real.cos θ, r * Real.sin θ) ∂volume ∂volume =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) *
            (∫⁻ θ in Ioo (0 : ℝ) Real.pi,
              ENNReal.ofReal ((Real.sin θ) ^ (d - 1)) * F (slicePt θ ω) ∂volume) ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
        rw [← lintegral_const_mul]
        · refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => hsimp r hr θ hθ)
        · refine (ENNReal.measurable_ofReal.comp (Real.measurable_sin.pow_const _)).mul ?_
          refine hF.comp ?_
          refine Measurable.subtype_mk ?_
          exact (splitAmb d).symm.continuous.measurable.comp
            ((MeasurableEquiv.toLp 2 (ℝ × Ed d)).measurable.comp
              (Real.measurable_cos.prodMk (Real.measurable_sin.smul measurable_const)))
      rw [hcongr, lintegral_mul_const _ (by fun_prop)]
    simp_rw [hstep2]
    rw [lintegral_const_mul]
    refine Measurable.lintegral_prod_right ?_
    refine (ENNReal.measurable_ofReal.comp
      ((Real.measurable_sin.comp measurable_snd).pow_const _)).mul ?_
    refine hF.comp ?_
    refine Measurable.subtype_mk ?_
    exact (splitAmb d).symm.continuous.measurable.comp
      ((MeasurableEquiv.toLp 2 (ℝ × Ed d)).measurable.comp
        ((Real.measurable_cos.comp measurable_snd).prodMk
          ((Real.measurable_sin.comp measurable_snd).smul
            (measurable_subtype_coe.comp measurable_fst))))
  have heq : M * ∫⁻ y : S d, F y ∂(surfMeasure d) =
      M * ∫⁻ ω : Metric.sphere (0 : Ed d) 1,
        ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal ((Real.sin θ) ^ (d - 1)) * F (slicePt θ ω)
        ∂volume ∂((volume : Measure (Ed d)).toSphere) :=
    hway1.symm.trans hway2
  exact (ENNReal.mul_right_inj hM0 hMtop).mp heq

noncomputable def capWeight (d : ℕ) (t : ℝ) : ℝ :=
  t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)

noncomputable def capArea (d : ℕ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, capWeight d t

lemma capWeight_nonneg {d : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    0 ≤ capWeight d t := by
  unfold capWeight
  have h1 : 0 ≤ 1 - t ^ 2 / 4 := by nlinarith
  exact mul_nonneg (pow_nonneg ht0 _) (Real.rpow_nonneg h1 _)

lemma capWeight_pos {d : ℕ} {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2) :
    0 < capWeight d t := by
  unfold capWeight
  have h1 : 0 < 1 - t ^ 2 / 4 := by nlinarith
  exact mul_pos (pow_pos ht0 _) (Real.rpow_pos_of_pos h1 _)

lemma capWeight_continuousOn {d : ℕ} (hd : 2 ≤ d) :
    ContinuousOn (capWeight d) (Icc 0 2) := by
  unfold capWeight
  refine (continuous_pow (d - 1)).continuousOn.mul ?_
  have hexp : 0 ≤ ((d : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  refine ContinuousOn.rpow_const (by fun_prop) (fun t _ => Or.inr hexp)

lemma capWeight_intervalIntegrable {d : ℕ} (hd : 2 ≤ d) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 2) (hb : b ∈ Icc (0 : ℝ) 2) :
    IntervalIntegrable (capWeight d) volume a b := by
  refine (capWeight_continuousOn hd).mono ?_ |>.intervalIntegrable
  exact Set.uIcc_subset_Icc ha hb

lemma capArea_two_pos {d : ℕ} (hd : 2 ≤ d) : 0 < capArea d 2 := by
  unfold capArea
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioo (0 : ℝ) 2 ⊆ Function.support (capWeight d) ∩ Ioc 0 2 := by
      intro t ht
      exact ⟨(capWeight_pos ht.1 ht.2).ne', ht.1, ht.2.le⟩
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; norm_num) (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact capWeight_nonneg ht.1.le ht.2
  · exact (capWeight_intervalIntegrable hd ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩).1

lemma chord_subst_lintegral {d : ℕ} (hd : 2 ≤ d) (g : ℝ → ℝ≥0∞) :
    ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal ((Real.sin θ) ^ (d - 1)) * g (2 * Real.sin (θ / 2)) ∂volume =
    ∫⁻ t in Ioo (0 : ℝ) 2, ENNReal.ofReal (capWeight d t) * g t ∂volume := by
  let φ : ℝ → ℝ := fun θ => 2 * Real.sin (θ / 2)
  let φ' : ℝ → ℝ := fun θ => Real.cos (θ / 2)
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, HasDerivWithinAt φ (φ' θ) (Ioo 0 Real.pi) θ := by
    intro θ _
    have h1 : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun u : ℝ => Real.sin (u / 2)) (Real.cos (θ / 2) * (1 / 2)) θ :=
      HasDerivAt.comp (h₂ := Real.sin) (h := fun u : ℝ => u / 2) θ (Real.hasDerivAt_sin (θ / 2)) h1
    have h3 : HasDerivAt φ (2 * (Real.cos (θ / 2) * (1 / 2))) θ := h2.const_mul 2
    convert h3.hasDerivWithinAt using 1
    ring
  have hinj : InjOn φ (Ioo 0 Real.pi) := by
    intro θ₁ h₁ θ₂ h₂ heq
    have hsin : Real.sin (θ₁ / 2) = Real.sin (θ₂ / 2) := by linarith
    have hhalf := Real.injOn_sin
      ⟨by linarith [h₁.1, Real.pi_pos], by linarith [h₁.2]⟩
      ⟨by linarith [h₂.1, Real.pi_pos], by linarith [h₂.2]⟩ hsin
    linarith
  have himg : φ '' Ioo (0 : ℝ) Real.pi = Ioo (0 : ℝ) 2 := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
      have hpos : 0 < Real.sin (θ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hlt : Real.sin (θ / 2) < 1 := by
        have hcos : 0 < Real.cos (θ / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
        nlinarith [Real.cos_sq_add_sin_sq (θ / 2)]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨ht0, ht2⟩
      refine ⟨2 * Real.arcsin (t / 2), ⟨?_, ?_⟩, ?_⟩
      · have : 0 < Real.arcsin (t / 2) := Real.arcsin_pos.mpr (by linarith)
        linarith
      · have : Real.arcsin (t / 2) < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by linarith)
        linarith
      · rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
          Real.sin_arcsin (by linarith) (by linarith)]
        ring
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
  have hsin_h : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hcos_h : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hsin_eq : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rwa [h2] at this
  have hcos_sq : 1 - (2 * Real.sin (θ / 2)) ^ 2 / 4 = Real.cos (θ / 2) ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq (θ / 2)]
  have hwt : |φ' θ| * capWeight d (φ θ) = Real.sin θ ^ (d - 1) := by
    simp only [φ, φ', capWeight, abs_of_pos hcos_h, hcos_sq]
    rw [← Real.rpow_natCast (Real.cos (θ / 2)) 2, ← Real.rpow_mul hcos_h.le]
    have hexp : ((2 : ℕ) : ℝ) * (((d : ℝ) - 2) / 2) = (d : ℝ) - 2 := by
      push_cast; ring
    have hpow_c : Real.cos (θ / 2) * Real.cos (θ / 2) ^ ((d : ℝ) - 2) =
        Real.cos (θ / 2) ^ (d - 1) := by
      rw [← Real.rpow_one_add' hcos_h.le (by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith)]
      have hexp2 : 1 + ((d : ℝ) - 2) = ((d - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        ring
      rw [hexp2, Real.rpow_natCast]
    rw [hexp]
    calc Real.cos (θ / 2) * ((2 * Real.sin (θ / 2)) ^ (d - 1) * Real.cos (θ / 2) ^ ((d : ℝ) - 2))
        = (2 * Real.sin (θ / 2)) ^ (d - 1) * (Real.cos (θ / 2) * Real.cos (θ / 2) ^ ((d : ℝ) - 2)) := by ring
      _ = (2 * Real.sin (θ / 2)) ^ (d - 1) * Real.cos (θ / 2) ^ (d - 1) := by rw [hpow_c]
      _ = (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) ^ (d - 1) := (mul_pow _ _ _).symm
      _ = Real.sin θ ^ (d - 1) := by rw [hsin_eq]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), hwt]

lemma surfMeasure_radial_lintegral {d : ℕ} (hd : 2 ≤ d) (z : S d) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y : S d, f ‖(y : Amb d) - (z : Amb d)‖ ∂(surfMeasure d) =
      ((volume : Measure (Ed d)).toSphere Set.univ) *
        ∫⁻ t in Ioo (0 : ℝ) 2, ENNReal.ofReal (capWeight d t) * f t ∂volume := by
  obtain ⟨U, hU⟩ := exists_isometry_map_eq (northPole d) z
  have hmp := measurePreserving_surfMeasure_of_isometry U
  have hstep1 : ∫⁻ y : S d, f ‖(y : Amb d) - (z : Amb d)‖ ∂(surfMeasure d) =
      ∫⁻ y : S d, f ‖(y : Amb d) - (northPole d : Amb d)‖ ∂(surfMeasure d) := by
    let eU : S d ≃ᵐ S d :=
      Homeomorph.toMeasurableEquiv
        { toEquiv := sphereEquivOfIsometry U
          continuous_toFun := continuous_sphereEquivOfIsometry U
          continuous_invFun := continuous_sphereEquivOfIsometry U.symm }
    have h1 := hmp.lintegral_comp_emb eU.measurableEmbedding
      (fun y : S d => f ‖(y : Amb d) - (z : Amb d)‖)
    rw [← h1]
    refine lintegral_congr fun y => ?_
    change f ‖U y.1 - z.1‖ = f ‖y.1 - (northPole d).1‖
    rw [← hU, ← map_sub, LinearIsometryEquiv.norm_map]
  have hmeas_np : Measurable (fun y : S d => f ‖(y : Amb d) - (northPole d : Amb d)‖) :=
    hf.comp ((continuous_subtype_val.sub continuous_const).norm.measurable)
  rw [hstep1, surfMeasure_slice_lintegral (by omega : 1 ≤ d) hmeas_np]
  have hconst : ∀ ω : Metric.sphere (0 : Ed d) 1,
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal ((Real.sin θ) ^ (d - 1)) *
          f ‖(slicePt θ ω : Amb d) - (northPole d : Amb d)‖ ∂volume =
      ∫⁻ t in Ioo (0 : ℝ) 2, ENNReal.ofReal (capWeight d t) * f t ∂volume := by
    intro ω
    rw [← chord_subst_lintegral hd f]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
    rw [slicePt_dist_northPole ⟨hθ.1.le, hθ.2.le⟩ ω]
  simp_rw [hconst]
  rw [lintegral_const, mul_comm]

lemma sphereArea_eq_sub_mul_capArea {d : ℕ} (hd : 2 ≤ d) :
    surfMeasure d Set.univ =
      ((volume : Measure (Ed d)).toSphere Set.univ) * ENNReal.ofReal (capArea d 2) := by
  have h := surfMeasure_radial_lintegral hd (northPole d) (f := fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, mul_one] at h
  rw [h]
  congr 1
  unfold capArea
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    ofReal_integral_eq_lintegral_ofReal
      (capWeight_intervalIntegrable hd ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩).1
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact capWeight_nonneg ht.1.le ht.2),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

lemma sigma_radial_lintegral {d : ℕ} (hd : 2 ≤ d) (z : S d) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y : S d, f ‖(y : Amb d) - (z : Amb d)‖ ∂(sigma d) =
      ENNReal.ofReal (capArea d 2)⁻¹ *
        ∫⁻ t in Ioo (0 : ℝ) 2, ENNReal.ofReal (capWeight d t) * f t ∂volume := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  haveI : Nontrivial (Ed d) := inferInstance
  have hsub0 : (volume : Measure (Ed d)).toSphere Set.univ ≠ 0 := by
    intro h0
    exact (Measure.toSphere_ne_zero (volume : Measure (Ed d))) (Measure.measure_univ_eq_zero.mp h0)
  have hsubtop : (volume : Measure (Ed d)).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
  have hcap0 : ENNReal.ofReal (capArea d 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (capArea_two_pos hd)).ne'
  rw [sigma, lintegral_smul_measure, smul_eq_mul, surfMeasure_radial_lintegral hd z hf,
    sphereArea_eq_sub_mul_capArea hd, ENNReal.mul_inv (Or.inl hsub0) (Or.inl hsubtop),
    ENNReal.ofReal_inv_of_pos (capArea_two_pos hd)]
  rw [mul_comm ((volume : Measure (Ed d)).toSphere Set.univ)⁻¹, mul_assoc,
    ← mul_assoc ((volume : Measure (Ed d)).toSphere Set.univ)⁻¹,
    ENNReal.inv_mul_cancel hsub0 hsubtop, one_mul]

lemma sigma_closedBall_eq_capArea {d : ℕ} (hd : 2 ≤ d) (z : S d) {r : ℝ}
    (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    sigma d {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ r} =
      ENNReal.ofReal (capArea d r / capArea d 2) := by
  let f : ℝ → ℝ≥0∞ := Set.indicator (Iic r) (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator measurableSet_Iic
  have hind : ∀ y : S d,
      Set.indicator {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ r} (1 : S d → ℝ≥0∞) y =
        f ‖(y : Amb d) - (z : Amb d)‖ := by
    intro y
    by_cases h : ‖(y : Amb d) - (z : Amb d)‖ ≤ r <;> simp [f, h]
  have hmset : MeasurableSet {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ r} :=
    measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
  rw [← lintegral_indicator_one hmset]
  simp_rw [hind]
  rw [sigma_radial_lintegral hd z hf]
  have hcut : ∫⁻ t in Ioo (0 : ℝ) 2, ENNReal.ofReal (capWeight d t) * f t ∂volume =
      ENNReal.ofReal (capArea d r) := by
    have heq : ∀ t ∈ Ioo (0 : ℝ) 2,
        ENNReal.ofReal (capWeight d t) * f t =
          Set.indicator (Ioc (0 : ℝ) r) (fun u => ENNReal.ofReal (capWeight d u)) t := by
      intro t ht
      dsimp only [f]
      by_cases htr : t ≤ r
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr htr),
          Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht.1, htr⟩), mul_one]
      · rw [Set.indicator_of_notMem (show t ∉ Iic r from htr),
          Set.indicator_of_notMem (show t ∉ Ioc 0 r from fun h => htr h.2), mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo heq, lintegral_indicator measurableSet_Ioc]
    have hinter : Ioc (0 : ℝ) r ∩ Ioo (0 : ℝ) 2 = Ioo (0 : ℝ) r ∪ (if r < 2 then ({r} ∩ Ioo 0 2) else ∅) := by
      ext t
      by_cases hlt : r < 2
      · simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_union, hlt, ↓reduceIte,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩
          rcases lt_or_eq_of_le h2 with h2' | rfl
          · exact Or.inl ⟨h1, h2'⟩
          · exact Or.inr ⟨rfl, h1, h3⟩
        · rintro (⟨h1, h2⟩ | ⟨rfl, h1, h3⟩)
          · exact ⟨⟨h1, h2.le⟩, h1, lt_trans h2 hlt⟩
          · exact ⟨⟨h1, le_rfl⟩, h1, h3⟩
      · have hr_eq : r = 2 := le_antisymm hr2 (not_lt.mp hlt)
        subst hr_eq
        simp only [hlt, ↓reduceIte, Set.union_empty, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
        constructor
        · rintro ⟨⟨h1, _⟩, _, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le⟩, h1, h2⟩
    have hae : (Ioc (0 : ℝ) r ∩ Ioo (0 : ℝ) 2 : Set ℝ) =ᵐ[volume] Ioc (0 : ℝ) r := by
      have h1 : (Ioo (0 : ℝ) r : Set ℝ) =ᵐ[volume] Ioc (0 : ℝ) r := Ioo_ae_eq_Ioc
      have h2 : (Ioc (0 : ℝ) r ∩ Ioo (0 : ℝ) 2 : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) r := by
        rw [hinter]
        by_cases hlt : r < 2
        · simp only [hlt, ↓reduceIte]
          exact union_ae_eq_left_of_ae_eq_empty
            (ae_eq_empty.mpr (measure_mono_null Set.inter_subset_left (measure_singleton r)))
        · simp [hlt]
      exact h2.trans h1
    rw [Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_congr_set hae]
    unfold capArea
    rw [intervalIntegral.integral_of_le hr0,
      ofReal_integral_eq_lintegral_ofReal
        (capWeight_intervalIntegrable hd ⟨le_rfl, by norm_num⟩ ⟨hr0, hr2⟩).1
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact capWeight_nonneg ht.1.le (ht.2.trans hr2))]
  rw [hcut, ← ENNReal.ofReal_mul (inv_nonneg.mpr (capArea_two_pos hd).le), div_eq_inv_mul]

lemma sigma_ball_eq_capArea {d : ℕ} (hd : 2 ≤ d) (z : S d) {r : ℝ}
    (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    sigma d {y : S d | ‖(y : Amb d) - (z : Amb d)‖ < r} =
      ENNReal.ofReal (capArea d r / capArea d 2) := by
  let f : ℝ → ℝ≥0∞ := Set.indicator (Iio r) (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator measurableSet_Iio
  have hind : ∀ y : S d,
      Set.indicator {y : S d | ‖(y : Amb d) - (z : Amb d)‖ < r} (1 : S d → ℝ≥0∞) y =
        f ‖(y : Amb d) - (z : Amb d)‖ := by
    intro y
    by_cases h : ‖(y : Amb d) - (z : Amb d)‖ < r <;> simp [f, h]
  have hmset : MeasurableSet {y : S d | ‖(y : Amb d) - (z : Amb d)‖ < r} :=
    measurableSet_lt (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
  rw [← lintegral_indicator_one hmset]
  simp_rw [hind]
  rw [sigma_radial_lintegral hd z hf]
  have hcut : ∫⁻ t in Ioo (0 : ℝ) 2, ENNReal.ofReal (capWeight d t) * f t ∂volume =
      ENNReal.ofReal (capArea d r) := by
    have heq : ∀ t ∈ Ioo (0 : ℝ) 2,
        ENNReal.ofReal (capWeight d t) * f t =
          Set.indicator (Ioo (0 : ℝ) r) (fun u => ENNReal.ofReal (capWeight d u)) t := by
      intro t ht
      dsimp only [f]
      by_cases htr : t < r
      · rw [Set.indicator_of_mem (Set.mem_Iio.mpr htr),
          Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨ht.1, htr⟩), mul_one]
      · rw [Set.indicator_of_notMem (show t ∉ Iio r from htr),
          Set.indicator_of_notMem (show t ∉ Ioo 0 r from fun h => htr h.2), mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo heq, lintegral_indicator measurableSet_Ioo]
    have hinter : Ioo (0 : ℝ) r ∩ Ioo (0 : ℝ) 2 = Ioo (0 : ℝ) r := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioo]
      exact ⟨fun h => h.1, fun h => ⟨h, h.1, lt_of_lt_of_le h.2 hr2⟩⟩
    rw [Measure.restrict_restrict measurableSet_Ioo, hinter,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    unfold capArea
    rw [intervalIntegral.integral_of_le hr0,
      ofReal_integral_eq_lintegral_ofReal
        (capWeight_intervalIntegrable hd ⟨le_rfl, by norm_num⟩ ⟨hr0, hr2⟩).1
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact capWeight_nonneg ht.1.le (ht.2.trans hr2))]
  rw [hcut, ← ENNReal.ofReal_mul (inv_nonneg.mpr (capArea_two_pos hd).le), div_eq_inv_mul]

lemma sigma_sphere_shell_eq_zero {d : ℕ} (hd : 2 ≤ d) (z : S d) (r : ℝ) :
    sigma d {y : S d | ‖(y : Amb d) - (z : Amb d)‖ = r} = 0 := by
  by_cases hr0 : r < 0
  · have hemp : {y : S d | ‖(y : Amb d) - (z : Amb d)‖ = r} = ∅ := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      linarith [norm_nonneg ((y : Amb d) - (z : Amb d))]
    rw [hemp, measure_empty]
  push_neg at hr0
  by_cases hr2 : 2 < r
  · have hemp : {y : S d | ‖(y : Amb d) - (z : Amb d)‖ = r} = ∅ := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      linarith [norm_sub_le_two_on_sphere y z]
    rw [hemp, measure_empty]
  push_neg at hr2
  have hdiff : {y : S d | ‖(y : Amb d) - (z : Amb d)‖ = r} =
      {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ r} \
        {y : S d | ‖(y : Amb d) - (z : Amb d)‖ < r} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_diff, not_lt]
    exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
  have hsub : {y : S d | ‖(y : Amb d) - (z : Amb d)‖ < r} ⊆
      {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ r} := fun _ h => le_of_lt (Set.mem_ofPred_eq.mp h)
  have hm : MeasurableSet {y : S d | ‖(y : Amb d) - (z : Amb d)‖ < r} :=
    measurableSet_lt (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
  rw [hdiff, measure_sdiff hsub hm.nullMeasurableSet (measure_ne_top _ _),
    sigma_closedBall_eq_capArea hd z hr0 hr2, sigma_ball_eq_capArea hd z hr0 hr2, tsub_self]

lemma sigma_radial_integral {d : ℕ} (hd : 2 ≤ d) (z : S d) {f : ℝ → ℝ}
    (hf : Measurable f) (hf_nn : ∀ t ∈ Ioo (0 : ℝ) 2, 0 ≤ f t)
    (hint : IntegrableOn (fun t => capWeight d t * f t) (Ioo 0 2) volume) :
    Integrable (fun y : S d => f ‖(y : Amb d) - (z : Amb d)‖) (sigma d) ∧
    ∫ y : S d, f ‖(y : Amb d) - (z : Amb d)‖ ∂(sigma d) =
      (capArea d 2)⁻¹ * ∫ t in Ioo (0 : ℝ) 2, capWeight d t * f t := by
  have hmeas_y : Measurable (fun y : S d => f ‖(y : Amb d) - (z : Amb d)‖) :=
    hf.comp ((continuous_subtype_val.sub continuous_const).norm.measurable)
  have hae_nn : ∀ᵐ (y : S d) ∂(sigma d), 0 ≤ f ‖(y : Amb d) - (z : Amb d)‖ := by
    let Z0 : Set ↑(S d) := {y : S d | ‖(y : Amb d) - (z : Amb d)‖ = 0}
    let Z2 : Set ↑(S d) := {y : S d | ‖(y : Amb d) - (z : Amb d)‖ = 2}
    have h0 : sigma d Z0 = 0 := sigma_sphere_shell_eq_zero hd z 0
    have h2 : sigma d Z2 = 0 := sigma_sphere_shell_eq_zero hd z 2
    have hun : sigma d (Z0 ∪ Z2) = 0 := measure_union_null h0 h2
    filter_upwards [compl_mem_ae_iff.mpr hun] with y hy
    simp only [Z0, Z2, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hy
    refine hf_nn _ ⟨lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy.1),
      lt_of_le_of_ne (norm_sub_le_two_on_sphere y z) hy.2⟩
  have hlint : ∫⁻ y : S d, ENNReal.ofReal (f ‖(y : Amb d) - (z : Amb d)‖) ∂(sigma d) =
      ENNReal.ofReal ((capArea d 2)⁻¹ * ∫ t in Ioo (0 : ℝ) 2, capWeight d t * f t) := by
    have hrad := sigma_radial_lintegral hd z (f := fun t => ENNReal.ofReal (f t))
      (ENNReal.measurable_ofReal.comp hf)
    rw [hrad]
    have h1 : ∫⁻ t in Ioo (0 : ℝ) 2, ENNReal.ofReal (capWeight d t) * ENNReal.ofReal (f t) ∂volume =
        ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 2, capWeight d t * f t) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint]
      · refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
        rw [ENNReal.ofReal_mul (capWeight_nonneg ht.1.le ht.2.le)]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact mul_nonneg (capWeight_nonneg ht.1.le ht.2.le) (hf_nn t ht)
    rw [h1, ← ENNReal.ofReal_mul (inv_nonneg.mpr (capArea_two_pos hd).le)]
  have hint_y : Integrable (fun y : S d => f ‖(y : Amb d) - (z : Amb d)‖) (sigma d) := by
    refine ⟨hmeas_y.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hae_nn, hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_y, ?_⟩
  have hnn_int : 0 ≤ (capArea d 2)⁻¹ * ∫ t in Ioo (0 : ℝ) 2, capWeight d t * f t := by
    refine mul_nonneg (inv_nonneg.mpr (capArea_two_pos hd).le) ?_
    refine setIntegral_nonneg measurableSet_Ioo fun t ht =>
      mul_nonneg (capWeight_nonneg ht.1.le ht.2.le) (hf_nn t ht)
  have h1 := ofReal_integral_eq_lintegral_ofReal hint_y hae_nn
  rw [hlint] at h1
  have hnn_lhs : 0 ≤ ∫ y : S d, f ‖(y : Amb d) - (z : Amb d)‖ ∂(sigma d) :=
    integral_nonneg_of_ae hae_nn
  exact (ENNReal.ofReal_eq_ofReal_iff hnn_lhs hnn_int).mp h1

/-! ### Cap area upper/lower bounds and annulus bounds -/

lemma capArea_bounds {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ 2 →
        c₁ * r ^ d ≤ capArea d r / capArea d 2 ∧
        capArea d r / capArea d 2 ≤ c₂ * r ^ d := by
  have hA : 0 < capArea d 2 := capArea_two_pos hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hexp : 0 ≤ ((d : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hub_pt : ∀ t ∈ Icc (0 : ℝ) 2, capWeight d t ≤ t ^ (d - 1) := by
    intro t ht
    unfold capWeight
    have ht2 : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
    have h1 : 1 - t ^ 2 / 4 ≤ 1 := by nlinarith [sq_nonneg t]
    have h0 : 0 ≤ 1 - t ^ 2 / 4 := by linarith
    have hrp : (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤ 1 :=
      Real.rpow_le_one h0 h1 hexp
    nlinarith [pow_nonneg ht.1 (d - 1)]
  have hlb_pt : ∀ t ∈ Icc (0 : ℝ) 1, (3 / 4 : ℝ) ^ (((d : ℝ) - 2) / 2) * t ^ (d - 1) ≤ capWeight d t := by
    intro t ht
    unfold capWeight
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have h1 : (3 / 4 : ℝ) ≤ 1 - t ^ 2 / 4 := by linarith
    have hrp : (3 / 4 : ℝ) ^ (((d : ℝ) - 2) / 2) ≤ (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) :=
      Real.rpow_le_rpow (by norm_num) h1 hexp
    nlinarith [pow_nonneg ht.1 (d - 1)]
  have hpow_int : ∀ r : ℝ, 0 ≤ r → ∫ t in (0 : ℝ)..r, t ^ (d - 1) = r ^ d / (d : ℝ) := by
    intro r _
    rw [integral_pow]
    have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel (by omega : 1 ≤ d)
    rw [hd1, zero_pow (by omega : d ≠ 0), sub_zero, ← Nat.cast_add_one, hd1]
  set c_low := min ((3 / 4 : ℝ) ^ (((d : ℝ) - 2) / 2) / ((d : ℝ) * capArea d 2))
    (capArea d 1 / (capArea d 2 * (2 : ℝ) ^ d))
  have hcap1 : 0 < capArea d 1 := by
    unfold capArea
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (capWeight d) ∩ Ioc 0 1 := fun t ht =>
        ⟨(capWeight_pos ht.1 (by linarith [ht.2])).ne', ht.1, ht.2.le⟩
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; norm_num) (measure_mono hsub)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact capWeight_nonneg ht.1.le (by linarith [ht.2])
    · exact (capWeight_intervalIntegrable hd ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩).1
  refine ⟨c_low, ((d : ℝ) * capArea d 2)⁻¹, ?_, ?_, ?_⟩
  · exact lt_min (by positivity) (by positivity)
  · positivity
  · intro r hr0 hr2
    constructor
    · by_cases hr1 : r ≤ 1
      · have hle : (3 / 4 : ℝ) ^ (((d : ℝ) - 2) / 2) * (r ^ d / (d : ℝ)) ≤ capArea d r := by
          rw [← hpow_int r hr0, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hr0
            (((continuous_pow (d - 1)).intervalIntegrable 0 r).const_mul _)
            (capWeight_intervalIntegrable hd ⟨le_rfl, by norm_num⟩ ⟨hr0, hr2⟩)
            (fun t ht => hlb_pt t ⟨ht.1, ht.2.trans hr1⟩)
        have h1 : (3 / 4 : ℝ) ^ (((d : ℝ) - 2) / 2) / ((d : ℝ) * capArea d 2) * r ^ d ≤
            capArea d r / capArea d 2 := by
          rw [le_div_iff₀ hA]
          have heq : (3 / 4 : ℝ) ^ (((d : ℝ) - 2) / 2) / ((d : ℝ) * capArea d 2) * r ^ d * capArea d 2 =
              (3 / 4 : ℝ) ^ (((d : ℝ) - 2) / 2) * (r ^ d / (d : ℝ)) := by
            field_simp [hA.ne', hd_pos.ne']
          rw [heq]
          exact hle
        exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hr0 d)) h1
      · push Not at hr1
        have hmono : capArea d 1 ≤ capArea d r := by
          unfold capArea
          have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
          have h12 : (1 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
          have hr12 : r ∈ Icc (0 : ℝ) 2 := ⟨hr0, hr2⟩
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (capWeight_intervalIntegrable hd h01 h12)
            (capWeight_intervalIntegrable hd h12 hr12)]
          have hnn : 0 ≤ ∫ t in (1 : ℝ)..r, capWeight d t :=
            intervalIntegral.integral_nonneg hr1.le fun t ht =>
              capWeight_nonneg (by linarith [ht.1]) (ht.2.trans hr2)
          linarith
        have hpow : r ^ d ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ hr0 hr2 d
        have h1 : capArea d 1 / (capArea d 2 * (2 : ℝ) ^ d) * r ^ d ≤
            capArea d r / capArea d 2 := by
          calc capArea d 1 / (capArea d 2 * (2 : ℝ) ^ d) * r ^ d
              ≤ capArea d 1 / (capArea d 2 * (2 : ℝ) ^ d) * (2 : ℝ) ^ d := by
                exact mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = capArea d 1 / capArea d 2 := by field_simp [hA.ne']
            _ ≤ capArea d r / capArea d 2 := div_le_div_of_nonneg_right hmono hA.le
        exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hr0 d)) h1
    · have hle : capArea d r ≤ r ^ d / (d : ℝ) := by
        rw [← hpow_int r hr0]
        refine intervalIntegral.integral_mono_on hr0
          (capWeight_intervalIntegrable hd ⟨le_rfl, by norm_num⟩ ⟨hr0, hr2⟩)
          ((continuous_pow (d - 1)).intervalIntegrable 0 r)
          (fun t ht => hub_pt t ⟨ht.1, ht.2.trans hr2⟩)
      calc capArea d r / capArea d 2
          ≤ (r ^ d / (d : ℝ)) / capArea d 2 := div_le_div_of_nonneg_right hle hA.le
        _ = ((d : ℝ) * capArea d 2)⁻¹ * r ^ d := by field_simp [hA.ne', hd_pos.ne']

lemma capArea_sub_le {d : ℕ} (hd : 2 ≤ d) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ 2) :
    (capArea d r₂ - capArea d r₁) / capArea d 2 ≤
      (capArea d 2)⁻¹ * r₂ ^ (d - 1) * (r₂ - r₁) := by
  have hA : 0 < capArea d 2 := capArea_two_pos hd
  have hexp : 0 ≤ ((d : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hdiff : capArea d r₂ - capArea d r₁ = ∫ t in r₁..r₂, capWeight d t := by
    unfold capArea
    have := intervalIntegral.integral_add_adjacent_intervals
      (capWeight_intervalIntegrable hd ⟨le_rfl, by norm_num⟩ ⟨hr₁, h12.trans hr₂⟩)
      (capWeight_intervalIntegrable hd ⟨hr₁, h12.trans hr₂⟩ ⟨hr₁.trans h12, hr₂⟩)
    linarith
  rw [hdiff]
  have hle : ∫ t in r₁..r₂, capWeight d t ≤ ∫ _ in r₁..r₂, r₂ ^ (d - 1) := by
    refine intervalIntegral.integral_mono_on h12
      (capWeight_intervalIntegrable hd ⟨hr₁, h12.trans hr₂⟩ ⟨hr₁.trans h12, hr₂⟩)
      intervalIntegrable_const (fun t ht => ?_)
    unfold capWeight
    have ht0 : 0 ≤ t := hr₁.trans ht.1
    have ht2 : t ≤ 2 := ht.2.trans hr₂
    have hrp : (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤ 1 :=
      Real.rpow_le_one (by nlinarith) (by nlinarith) hexp
    calc t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)
        ≤ t ^ (d - 1) * 1 := mul_le_mul_of_nonneg_left hrp (pow_nonneg ht0 _)
      _ = t ^ (d - 1) := mul_one _
      _ ≤ r₂ ^ (d - 1) := pow_le_pow_left₀ ht0 ht.2 (d - 1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  calc (∫ t in r₁..r₂, capWeight d t) / capArea d 2
      ≤ ((r₂ - r₁) * r₂ ^ (d - 1)) / capArea d 2 := div_le_div_of_nonneg_right hle hA.le
    _ = (capArea d 2)⁻¹ * r₂ ^ (d - 1) * (r₂ - r₁) := by ring

/-! ### Uniform Riesz potential on S^d -/

noncomputable def uniformPotential (d : ℕ) (s : ℝ) : ℝ :=
  (capArea d 2)⁻¹ * ∫ t in Ioo (0 : ℝ) 2, capWeight d t * t ^ (-s)

lemma integrableOn_capWeight_mul_rpow {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : s < (d : ℝ)) :
    IntegrableOn (fun t : ℝ => capWeight d t * t ^ (-s)) (Ioo 0 2) volume := by
  have hexp : 0 ≤ ((d : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hpow : IntegrableOn (fun t : ℝ => t ^ ((d : ℝ) - 1 - s)) (Ioo 0 2) volume :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < (d : ℝ) - 1 - s)).1).congr_set_ae
      Ioo_ae_eq_Ioc
  refine hpow.mono' ?_ ?_
  · exact ((capWeight_continuousOn hd).mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo |>.mul
      ((ContinuousOn.rpow_const (continuousOn_id (s := Ioo (0 : ℝ) 2))
        (fun t ht => Or.inl ht.1.ne')).aestronglyMeasurable measurableSet_Ioo)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (capWeight_nonneg ht.1.le ht.2.le)
      (Real.rpow_nonneg ht.1.le _))]
    unfold capWeight
    have hrp : (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤ 1 :=
      Real.rpow_le_one (by nlinarith [ht.1, ht.2]) (by nlinarith [sq_nonneg t]) hexp
    have hpow_ge : 0 ≤ t ^ (d - 1) := pow_nonneg ht.1.le _
    have hrs_ge : 0 ≤ t ^ (-s) := Real.rpow_nonneg ht.1.le _
    calc t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) * t ^ (-s)
        ≤ t ^ (d - 1) * 1 * t ^ (-s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp hpow_ge) hrs_ge
      _ = t ^ ((d - 1 : ℕ) : ℝ) * t ^ (-s) := by rw [mul_one, Real.rpow_natCast]
      _ = t ^ (((d - 1 : ℕ) : ℝ) + (-s)) := (Real.rpow_add ht.1 _ _).symm
      _ = t ^ ((d : ℝ) - 1 - s) := by
          congr 1
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          ring

lemma uniformPotential_pos {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : s < (d : ℝ)) :
    0 < uniformPotential d s := by
  unfold uniformPotential
  refine mul_pos (inv_pos.mpr (capArea_two_pos hd)) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioo (0 : ℝ) 2 ⊆
        Function.support (fun t : ℝ => capWeight d t * t ^ (-s)) ∩ Ioo 0 2 := fun t ht =>
      ⟨(mul_pos (capWeight_pos ht.1 ht.2) (Real.rpow_pos_of_pos ht.1 _)).ne', ht⟩
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; norm_num) (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (capWeight_nonneg ht.1.le ht.2.le) (Real.rpow_nonneg ht.1.le _)
  · exact integrableOn_capWeight_mul_rpow hd hs

lemma integral_riesz_sigma {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : s < (d : ℝ)) (z : S d) :
    Integrable (fun y : S d => ‖(y : Amb d) - (z : Amb d)‖ ^ (-s)) (sigma d) ∧
    ∫ y : S d, ‖(y : Amb d) - (z : Amb d)‖ ^ (-s) ∂(sigma d) = uniformPotential d s := by
  have h := sigma_radial_integral hd z (f := fun t => t ^ (-s))
    (measurable_id.pow_const (-s))
    (fun t ht => Real.rpow_nonneg ht.1.le _)
    (integrableOn_capWeight_mul_rpow hd hs)
  exact h

lemma integral_riesz_cap_le {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : s < (d : ℝ))
    (z : S d) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    ∫ y in {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ r},
      ‖(y : Amb d) - (z : Amb d)‖ ^ (-s) ∂(sigma d) ≤
    ((d : ℝ) - s)⁻¹ * (capArea d 2)⁻¹ * r ^ ((d : ℝ) - s) := by
  let f : ℝ → ℝ := Set.indicator (Iic r) (fun t => t ^ (-s))
  have hf : Measurable f := (measurable_id.pow_const (-s)).indicator measurableSet_Iic
  have hf_nn : ∀ t ∈ Ioo (0 : ℝ) 2, 0 ≤ f t := by
    intro t ht
    by_cases h : t ≤ r
    · simp [f, h, Real.rpow_nonneg ht.1.le]
    · simp [f, h]
  have hint : IntegrableOn (fun t => capWeight d t * f t) (Ioo 0 2) volume := by
    refine (integrableOn_capWeight_mul_rpow hd hs).mono' ?_ ?_
    · exact ((capWeight_continuousOn hd).mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo |>.mul hf.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (capWeight_nonneg ht.1.le ht.2.le) (hf_nn t ht))]
      by_cases h : t ≤ r
      · simp [f, h]
      · simp [f, h]
        exact mul_nonneg (capWeight_nonneg ht.1.le ht.2.le) (Real.rpow_nonneg ht.1.le _)
  have hrad := (sigma_radial_integral hd z hf hf_nn hint).2
  have hmset : MeasurableSet {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ r} :=
    measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
  rw [← integral_indicator hmset]
  have hind_eq : ∀ y : S d,
      Set.indicator {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ r}
        (fun y : S d => ‖(y : Amb d) - (z : Amb d)‖ ^ (-s)) y =
      f ‖(y : Amb d) - (z : Amb d)‖ := by
    intro y
    by_cases h : ‖(y : Amb d) - (z : Amb d)‖ ≤ r <;> simp [f, h]
  simp_rw [hind_eq]
  rw [hrad]
  have hA : 0 < capArea d 2 := capArea_two_pos hd
  have hds : 0 < (d : ℝ) - s := by linarith
  have hexp : 0 ≤ ((d : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hbound : ∫ t in Ioo (0 : ℝ) 2, capWeight d t * f t ≤
      ((d : ℝ) - s)⁻¹ * r ^ ((d : ℝ) - s) := by
    have hint_r : IntegrableOn (fun t : ℝ => Set.indicator (Ioc 0 r)
        (fun u => u ^ ((d : ℝ) - 1 - s)) t) (Ioo 0 2) volume := by
      have hpow : IntegrableOn (fun t : ℝ => t ^ ((d : ℝ) - 1 - s)) (Ioo 0 2) volume :=
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).1).congr_set_ae Ioo_ae_eq_Ioc
      refine hpow.mono' ((measurable_id.pow_const _).indicator measurableSet_Ioc).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases h : t ≤ r
      · simp [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht.1, h⟩),
          Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      · simp [Set.indicator_of_notMem (show t ∉ Ioc 0 r from fun hc => h hc.2),
          Real.rpow_nonneg ht.1.le]
    have hpt : ∀ t ∈ Ioo (0 : ℝ) 2,
        capWeight d t * f t ≤ Set.indicator (Ioc 0 r) (fun u => u ^ ((d : ℝ) - 1 - s)) t := by
      intro t ht
      by_cases h : t ≤ r
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht.1, h⟩)]
        simp only [f, Set.indicator_of_mem (Set.mem_Iic.mpr h)]
        unfold capWeight
        have hrp : (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤ 1 :=
          Real.rpow_le_one (by nlinarith [ht.1, ht.2]) (by nlinarith [sq_nonneg t]) hexp
        have hpow_ge : 0 ≤ t ^ (d - 1) := pow_nonneg ht.1.le _
        have hrs_ge : 0 ≤ t ^ (-s) := Real.rpow_nonneg ht.1.le _
        calc t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) * t ^ (-s)
            ≤ t ^ (d - 1) * 1 * t ^ (-s) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp hpow_ge) hrs_ge
          _ = t ^ ((d - 1 : ℕ) : ℝ) * t ^ (-s) := by rw [mul_one, Real.rpow_natCast]
          _ = t ^ (((d - 1 : ℕ) : ℝ) + (-s)) := (Real.rpow_add ht.1 _ _).symm
          _ = t ^ ((d : ℝ) - 1 - s) := by
              congr 1; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
      · simp [f, Set.indicator_of_notMem (show t ∉ Iic r from h),
          Set.indicator_of_notMem (show t ∉ Ioc 0 r from fun hc => h hc.2)]
    calc ∫ t in Ioo (0 : ℝ) 2, capWeight d t * f t
        ≤ ∫ t in Ioo (0 : ℝ) 2,
            Set.indicator (Ioc 0 r) (fun u => u ^ ((d : ℝ) - 1 - s)) t :=
          setIntegral_mono_on hint hint_r measurableSet_Ioo hpt
      _ = ∫ t in Ioc (0 : ℝ) r ∩ Ioo (0 : ℝ) 2, t ^ ((d : ℝ) - 1 - s) := by
          rw [setIntegral_indicator measurableSet_Ioc, Set.inter_comm]
      _ = ∫ t in Ioc (0 : ℝ) r, t ^ ((d : ℝ) - 1 - s) := by
          have hae : (Ioc (0 : ℝ) r ∩ Ioo (0 : ℝ) 2 : Set ℝ) =ᵐ[volume] Ioc (0 : ℝ) r := by
            have hsub1 : (Ioc (0 : ℝ) r ∩ Ioo (0 : ℝ) 2) \ Ioc (0 : ℝ) r = ∅ :=
              Set.diff_eq_empty.mpr Set.inter_subset_left
            have hsub2 : Ioc (0 : ℝ) r \ (Ioc (0 : ℝ) r ∩ Ioo (0 : ℝ) 2) ⊆ {r} := by
              intro t ht
              simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo,
                not_and, not_lt] at ht
              have hle : 2 ≤ t := ht.2 ht.1 ht.1.1
              have h1 : t = r := le_antisymm ht.1.2 (le_trans hr2 hle)
              exact h1
            exact MeasureTheory.ae_eq_set.mpr
              ⟨by rw [hsub1]; exact measure_empty,
                measure_mono_null hsub2 (measure_singleton r)⟩
          exact setIntegral_congr_set hae
      _ = ∫ t in (0 : ℝ)..r, t ^ ((d : ℝ) - 1 - s) := (intervalIntegral.integral_of_le hr0).symm
      _ = (r ^ ((d : ℝ) - 1 - s + 1) - (0 : ℝ) ^ ((d : ℝ) - 1 - s + 1)) / ((d : ℝ) - 1 - s + 1) :=
          integral_rpow (Or.inl (by linarith))
      _ = ((d : ℝ) - s)⁻¹ * r ^ ((d : ℝ) - s) := by
          have he : (d : ℝ) - 1 - s + 1 = (d : ℝ) - s := by ring
          rw [he, Real.zero_rpow hds.ne', sub_zero, div_eq_inv_mul]
  calc (capArea d 2)⁻¹ * ∫ t in Ioo (0 : ℝ) 2, capWeight d t * f t
      ≤ (capArea d 2)⁻¹ * (((d : ℝ) - s)⁻¹ * r ^ ((d : ℝ) - s)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hA.le)
    _ = ((d : ℝ) - s)⁻¹ * (capArea d 2)⁻¹ * r ^ ((d : ℝ) - s) := by ring

/-! ### Packing, covering nets, and annulus nets on S^d -/

lemma packing_card_le_ball {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (z : S d) (r R' : ℝ) (A : Finset (S d)),
        0 < r → r ≤ 2 → r ≤ R' →
        (∀ a ∈ A, ‖(a : Amb d) - (z : Amb d)‖ ≤ R') →
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r ≤ ‖(a : Amb d) - (b : Amb d)‖) →
        (A.card : ℝ) ≤ C * (R' / r) ^ d := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hcap⟩ := capArea_bounds hd
  refine ⟨c₂ / c₁ * (4 : ℝ) ^ d, by positivity, ?_⟩
  intro z r R' A hr0 hr2 hrR hA hsep
  let B : S d → Set (S d) := fun a => {y : S d | ‖(y : Amb d) - (a : Amb d)‖ < r / 2}
  have hdisj : Set.PairwiseDisjoint (A : Set (S d)) B := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro y hya hyb
    have htri : ‖(a : Amb d) - (b : Amb d)‖ ≤
        ‖(a : Amb d) - (y : Amb d)‖ + ‖(y : Amb d) - (b : Amb d)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev (a : Amb d) (y : Amb d)] at htri
    have hsepab := hsep a ha b hb hab
    simp only [B, Set.mem_setOf_eq] at hya hyb
    linarith
  have hmB : ∀ a ∈ A, MeasurableSet (B a) := fun a _ =>
    measurableSet_lt (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
  have hsub : (⋃ a ∈ A, B a) ⊆ {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ min 2 (R' + r / 2)} := by
    intro y hy
    simp only [Set.mem_iUnion, exists_prop] at hy
    obtain ⟨a, ha, hya⟩ := hy
    simp only [Set.mem_setOf_eq, le_min_iff]
    refine ⟨norm_sub_le_two_on_sphere y z, ?_⟩
    have htri : ‖(y : Amb d) - (z : Amb d)‖ ≤
        ‖(y : Amb d) - (a : Amb d)‖ + ‖(a : Amb d) - (z : Amb d)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    simp only [B, Set.mem_setOf_eq] at hya
    linarith [hA a ha]
  have hsum : ∑ a ∈ A, sigma d (B a) ≤
      sigma d {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ min 2 (R' + r / 2)} := by
    rw [← measure_biUnion_finset hdisj hmB]
    exact measure_mono hsub
  have hlow : ∀ a ∈ A, ENNReal.ofReal (c₁ * (r / 2) ^ d) ≤ sigma d (B a) := by
    intro a _
    rw [sigma_ball_eq_capArea hd a (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (hcap (r / 2) (by linarith) (by linarith)).1
  have hup : sigma d {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ min 2 (R' + r / 2)} ≤
      ENNReal.ofReal (c₂ * (2 * R') ^ d) := by
    have hmin_nn : 0 ≤ min 2 (R' + r / 2) := le_min (by norm_num) (by linarith)
    rw [sigma_closedBall_eq_capArea hd z hmin_nn (min_le_left _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc capArea d (min 2 (R' + r / 2)) / capArea d 2
        ≤ c₂ * (min 2 (R' + r / 2)) ^ d :=
          (hcap _ hmin_nn (min_le_left _ _)).2
      _ ≤ c₂ * (2 * R') ^ d := by
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hmin_nn (le_trans (min_le_right _ _) (by linarith)) d) hc₂.le
  have htot : ENNReal.ofReal ((A.card : ℝ) * (c₁ * (r / 2) ^ d)) ≤
      ENNReal.ofReal (c₂ * (2 * R') ^ d) := by
    calc ENNReal.ofReal ((A.card : ℝ) * (c₁ * (r / 2) ^ d))
        = ∑ _a ∈ A, ENNReal.ofReal (c₁ * (r / 2) ^ d) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ∑ a ∈ A, sigma d (B a) := Finset.sum_le_sum hlow
      _ ≤ ENNReal.ofReal (c₂ * (2 * R') ^ d) := hsum.trans hup
  have hR'pos : 0 < R' := lt_of_lt_of_le hr0 hrR
  have hreal : (A.card : ℝ) * (c₁ * (r / 2) ^ d) ≤ c₂ * (2 * R') ^ d :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot
  have hpos : 0 < c₁ * (r / 2) ^ d := by positivity
  rw [← le_div_iff₀ hpos] at hreal
  calc (A.card : ℝ) ≤ (c₂ * (2 * R') ^ d) / (c₁ * (r / 2) ^ d) := hreal
    _ = c₂ / c₁ * (4 : ℝ) ^ d * (R' / r) ^ d := by
        rw [mul_pow, div_pow, div_pow]
        field_simp [hc₁.ne', hr0.ne']
        have h4 : (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by rw [← mul_pow]; norm_num
        rw [h4]
        ring

lemma packing_card_le_annulus {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (z : S d) (r r₁ r₂ : ℝ) (A : Finset (S d)),
        0 < r → r ≤ 2 → 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 2 → r ≤ r₂ → r₂ - r₁ ≤ 4 * r →
        (∀ a ∈ A, r₁ ≤ ‖(a : Amb d) - (z : Amb d)‖ ∧ ‖(a : Amb d) - (z : Amb d)‖ ≤ r₂) →
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r ≤ ‖(a : Amb d) - (b : Amb d)‖) →
        (A.card : ℝ) ≤ C * (r₂ / r) ^ (d - 1) := by
  obtain ⟨c₁, _, hc₁, _, hcap⟩ := capArea_bounds hd
  have hcapA : 0 < capArea d 2 := capArea_two_pos hd
  refine ⟨(capArea d 2)⁻¹ / c₁ * (2 : ℝ) ^ d * (2 : ℝ) ^ (d - 1) * 5, by positivity, ?_⟩
  intro z r r₁ r₂ A hr0 hr2 hr10 h12 hr22 hrr2 hthick hA hsep
  let B : S d → Set (S d) := fun a => {y : S d | ‖(y : Amb d) - (a : Amb d)‖ < r / 2}
  have hdisj : Set.PairwiseDisjoint (A : Set (S d)) B := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro y hya hyb
    have htri := norm_sub_le_norm_sub_add_norm_sub (a : Amb d) (y : Amb d) (b : Amb d)
    rw [norm_sub_rev (a : Amb d) (y : Amb d)] at htri
    simp only [B, Set.mem_ofPred_eq] at hya hyb
    linarith [hsep a ha b hb hab]
  have hmB : ∀ a ∈ A, MeasurableSet (B a) := fun a _ =>
    measurableSet_lt (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
  set lo := max (0 : ℝ) (r₁ - r / 2)
  set hi := min (2 : ℝ) (r₂ + r / 2)
  have hlo0 : 0 ≤ lo := le_max_left _ _
  have hhi2 : hi ≤ 2 := min_le_left _ _
  have hlohi : lo ≤ hi := by
    refine max_le (le_min (by norm_num) (by linarith)) (le_min (by linarith) (by linarith))
  have hsub : (⋃ a ∈ A, B a) ⊆
      {y : S d | lo ≤ ‖(y : Amb d) - (z : Amb d)‖ ∧ ‖(y : Amb d) - (z : Amb d)‖ ≤ hi} := by
    intro y hy
    simp only [Set.mem_iUnion, exists_prop] at hy
    obtain ⟨a, ha, hya⟩ := hy
    simp only [B, Set.mem_ofPred_eq] at hya
    have ⟨ha1, ha2⟩ := hA a ha
    have htri1 := norm_sub_le_norm_sub_add_norm_sub (y : Amb d) (a : Amb d) (z : Amb d)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub (a : Amb d) (y : Amb d) (z : Amb d)
    rw [norm_sub_rev (a : Amb d) (y : Amb d)] at htri2
    exact ⟨max_le (norm_nonneg _) (by linarith), le_min (norm_sub_le_two_on_sphere y z) (by linarith)⟩
  have hmeas_ann : sigma d {y : S d | lo ≤ ‖(y : Amb d) - (z : Amb d)‖ ∧
      ‖(y : Amb d) - (z : Amb d)‖ ≤ hi} =
      ENNReal.ofReal ((capArea d hi - capArea d lo) / capArea d 2) := by
    have hdiff : {y : S d | lo ≤ ‖(y : Amb d) - (z : Amb d)‖ ∧ ‖(y : Amb d) - (z : Amb d)‖ ≤ hi} =
        {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ hi} \
          {y : S d | ‖(y : Amb d) - (z : Amb d)‖ < lo} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]; tauto
    have hsub' : {y : S d | ‖(y : Amb d) - (z : Amb d)‖ < lo} ⊆
        {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ hi} := fun _ h => le_trans (le_of_lt h) hlohi
    have hm' : MeasurableSet {y : S d | ‖(y : Amb d) - (z : Amb d)‖ < lo} :=
      measurableSet_lt (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
    have hlo_nn : 0 ≤ capArea d lo / capArea d 2 :=
      div_nonneg (intervalIntegral.integral_nonneg hlo0 fun t ht =>
        capWeight_nonneg ht.1 (ht.2.trans (hlohi.trans hhi2))) hcapA.le
    rw [hdiff, measure_sdiff hsub' hm'.nullMeasurableSet (measure_ne_top _ _),
      sigma_closedBall_eq_capArea hd z (hlo0.trans hlohi) hhi2,
      sigma_ball_eq_capArea hd z hlo0 (hlohi.trans hhi2),
      ← ENNReal.ofReal_sub _ hlo_nn, sub_div]
  have hsum : ∑ a ∈ A, sigma d (B a) ≤
      ENNReal.ofReal ((capArea d hi - capArea d lo) / capArea d 2) := by
    rw [← hmeas_ann, ← measure_biUnion_finset hdisj hmB]
    exact measure_mono hsub
  have hlow : ∀ a ∈ A, ENNReal.ofReal (c₁ * (r / 2) ^ d) ≤ sigma d (B a) := by
    intro a _
    rw [sigma_ball_eq_capArea hd a (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (hcap (r / 2) (by linarith) (by linarith)).1
  have htot : (A.card : ℝ) * (c₁ * (r / 2) ^ d) ≤ (capArea d hi - capArea d lo) / capArea d 2 := by
    have hle : ENNReal.ofReal ((A.card : ℝ) * (c₁ * (r / 2) ^ d)) ≤
        ENNReal.ofReal ((capArea d hi - capArea d lo) / capArea d 2) := by
      calc ENNReal.ofReal ((A.card : ℝ) * (c₁ * (r / 2) ^ d))
          = ∑ _a ∈ A, ENNReal.ofReal (c₁ * (r / 2) ^ d) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
        _ ≤ ∑ a ∈ A, sigma d (B a) := Finset.sum_le_sum hlow
        _ ≤ _ := hsum
    have hnn : 0 ≤ (capArea d hi - capArea d lo) / capArea d 2 := by
      refine div_nonneg ?_ hcapA.le
      unfold capArea
      have := intervalIntegral.integral_add_adjacent_intervals
        (capWeight_intervalIntegrable hd ⟨le_rfl, by norm_num⟩ ⟨hlo0, hlohi.trans hhi2⟩)
        (capWeight_intervalIntegrable hd ⟨hlo0, hlohi.trans hhi2⟩ ⟨hlo0.trans hlohi, hhi2⟩)
      have hnn2 : 0 ≤ ∫ t in lo..hi, capWeight d t :=
        intervalIntegral.integral_nonneg hlohi fun t ht =>
          capWeight_nonneg (hlo0.trans ht.1) (ht.2.trans hhi2)
      linarith
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hle
  have hcapsub := capArea_sub_le hd hlo0 hlohi hhi2
  have hhi_le : hi ≤ 2 * r₂ := le_trans (min_le_right _ _) (by linarith)
  have hdiff_le : hi - lo ≤ 5 * r := by
    have h1 : hi ≤ r₂ + r / 2 := min_le_right _ _
    have h2 : r₁ - r / 2 ≤ lo := le_max_right _ _
    linarith
  have hpos : 0 < c₁ * (r / 2) ^ d := by positivity
  have hhi0 : 0 ≤ hi := hlo0.trans hlohi
  have hr20 : 0 ≤ r₂ := hr10.trans h12
  have hreal : (A.card : ℝ) * (c₁ * (r / 2) ^ d) ≤
      (capArea d 2)⁻¹ * (2 * r₂) ^ (d - 1) * (5 * r) := by
    calc (A.card : ℝ) * (c₁ * (r / 2) ^ d)
        ≤ (capArea d 2)⁻¹ * hi ^ (d - 1) * (hi - lo) := htot.trans hcapsub
      _ ≤ (capArea d 2)⁻¹ * (2 * r₂) ^ (d - 1) * (5 * r) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hhi0 hhi_le _)
            (inv_nonneg.mpr hcapA.le)) hdiff_le (sub_nonneg.mpr hlohi) (by positivity)
  rw [← le_div_iff₀ hpos] at hreal
  calc (A.card : ℝ)
      ≤ ((capArea d 2)⁻¹ * (2 * r₂) ^ (d - 1) * (5 * r)) / (c₁ * (r / 2) ^ d) := hreal
    _ = (capArea d 2)⁻¹ / c₁ * (2 : ℝ) ^ d * (2 : ℝ) ^ (d - 1) * 5 * (r₂ / r) ^ (d - 1) := by
        rw [mul_pow, div_pow, div_pow]
        have hrd : r ^ d = r ^ (d - 1) * r := by
          have : d = (d - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ d)).symm
          conv_lhs => rw [this, pow_succ]
        rw [hrd]
        field_simp [hc₁.ne', hr0.ne', hcapA.ne']

lemma exists_maximal_net {d : ℕ} (hd : 2 ≤ d) (E : Set (S d)) {r : ℝ}
    (hr0 : 0 < r) (hr2 : r ≤ 2) :
    ∃ A : Finset (S d),
      (∀ a ∈ A, a ∈ E) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r ≤ ‖(a : Amb d) - (b : Amb d)‖) ∧
      (∀ x ∈ E, ∃ a ∈ A, ‖(x : Amb d) - (a : Amb d)‖ < r) := by
  classical
  obtain ⟨C, hC, hpack⟩ := packing_card_le_ball hd
  set M : ℕ := Nat.ceil (C * (2 / r) ^ d) + 1
  have hbound : ∀ A : Finset (S d),
      (∀ a ∈ A, a ∈ E) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r ≤ ‖(a : Amb d) - (b : Amb d)‖) →
      A.card ≤ M := by
    intro A _ hsep
    have h1 := hpack (northPole d) r 2 A hr0 hr2 hr2
      (fun a _ => norm_sub_le_two_on_sphere a (northPole d)) hsep
    exact le_trans (Nat.le_ceil _ |> fun hc => by
      exact_mod_cast le_trans h1 hc) (Nat.le_succ _)
  -- Pick a separated finset of maximal cardinality ≤ M
  let P : ℕ → Prop := fun n => ∃ A : Finset (S d), A.card = n ∧
    (∀ a ∈ A, a ∈ E) ∧
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r ≤ ‖(a : Amb d) - (b : Amb d)‖)
  have hP0 : P 0 := ⟨∅, rfl, by simp, by simp⟩
  have hPub : ∀ n, P n → n ≤ M := fun n ⟨A, hcard, hE, hsep⟩ => hcard ▸ hbound A hE hsep
  let S_n : Finset ℕ := (Finset.range (M + 1)).filter (fun n => P n)
  have hSne : S_n.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ M), hP0⟩⟩
  set nmax := S_n.max' hSne
  have hnmax_mem : nmax ∈ S_n := Finset.max'_mem S_n hSne
  obtain ⟨A, hAcard, hAE, hAsep⟩ := (Finset.mem_filter.mp hnmax_mem).2
  refine ⟨A, hAE, hAsep, ?_⟩
  intro x hxE
  by_contra hcov
  push_neg at hcov
  have hxnot : x ∉ A := by
    intro hxA
    have := hcov x hxA
    simp only [sub_self, norm_zero] at this
    linarith
  have hsep' : ∀ a ∈ insert x A, ∀ b ∈ insert x A, a ≠ b →
      r ≤ ‖(a : Amb d) - (b : Amb d)‖ := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hab
    · exact hcov b hb'
    · rw [norm_sub_rev]; exact hcov a ha'
    · exact hAsep a ha' b hb' hab
  have hE' : ∀ a ∈ insert x A, a ∈ E := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hxE
    · exact hAE a ha'
  have hPsucc : P (nmax + 1) := ⟨insert x A, by rw [Finset.card_insert_of_notMem hxnot, hAcard], hE', hsep'⟩
  have hleM : nmax + 1 ≤ M := hPub _ hPsucc
  have hmem' : nmax + 1 ∈ S_n :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hleM), hPsucc⟩
  have hcontra := Finset.le_max' S_n (nmax + 1) hmem'
  omega


end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
