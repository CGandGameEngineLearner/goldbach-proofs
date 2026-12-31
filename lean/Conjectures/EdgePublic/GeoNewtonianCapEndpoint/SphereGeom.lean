import Mathlib

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

abbrev Sphere (d : ℕ) := Metric.sphere (0 : E d) 1

def toE {d : ℕ} (x : Fin (d + 1) → ℝ) : E d :=
  (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm x

def fromE {d : ℕ} (x : E d) : Fin (d + 1) → ℝ :=
  WithLp.equiv 2 (Fin (d + 1) → ℝ) x

lemma toE_apply {d : ℕ} (x : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    (toE x).ofLp i = x i := rfl

lemma norm_toE_sq {d : ℕ} (x : Fin (d + 1) → ℝ) :
    ‖toE x‖ ^ 2 = ∑ i : Fin (d + 1), (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

lemma norm_toE_eq_one_iff {d : ℕ} (x : Fin (d + 1) → ℝ) :
    ‖toE x‖ = 1 ↔ ∑ i : Fin (d + 1), (x i) ^ 2 = 1 := by
  rw [← norm_toE_sq]
  constructor
  · intro h; rw [h, one_pow]
  · intro h
    have hnn : 0 ≤ ‖toE x‖ := norm_nonneg _
    nlinarith

lemma dist_toE_eq_chord {d : ℕ} (x y : Fin (d + 1) → ℝ) :
    ‖toE x - toE y‖ = Real.sqrt (∑ i : Fin (d + 1), (x i - y i) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (toE x - toE y))]
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

lemma norm_sphere_val {d : ℕ} (y : Sphere d) : ‖y.1‖ = 1 := by
  simpa only [Sphere, Metric.mem_sphere, dist_zero_right] using y.2

lemma inner_self_sphere {d : ℕ} (y : Sphere d) : inner ℝ y.1 y.1 = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_sphere_val, one_pow]

lemma norm_sub_sq_sphere {d : ℕ} (x y : Sphere d) :
    ‖x.1 - y.1‖ ^ 2 = 2 - 2 * inner ℝ x.1 y.1 := by
  rw [norm_sub_sq_real, norm_sphere_val, norm_sphere_val]
  ring

lemma inner_sphere_eq_sub_sq {d : ℕ} (x y : Sphere d) :
    inner ℝ x.1 y.1 = 1 - ‖x.1 - y.1‖ ^ 2 / 2 := by
  linarith [norm_sub_sq_sphere x y]

/-- Normalized surface probability measure on the unit sphere `S^d` in `E d`. -/
def σ (d : ℕ) : Measure (Sphere d) :=
  ((volume : Measure (E d)).toSphere Set.univ)⁻¹ • (volume : Measure (E d)).toSphere

lemma toSphere_univ_ne_zero (d : ℕ) : (volume : Measure (E d)).toSphere Set.univ ≠ 0 := by
  have : Nontrivial (E d) := by
    refine ⟨⟨EuclideanSpace.single 0 1, 0, ?_⟩⟩
    intro h
    have := congrArg (fun v : E d => v.ofLp 0) h
    simp at this
  rw [Measure.toSphere_apply_univ]
  refine mul_ne_zero ?_ ?_
  · simp
  · exact (Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr zero_lt_one))

lemma toSphere_univ_ne_top (d : ℕ) : (volume : Measure (E d)).toSphere Set.univ ≠ ⊤ :=
  measure_ne_top _ _

instance instIsProbabilityMeasureσ (d : ℕ) : IsProbabilityMeasure (σ d) where
  measure_univ := by
    simp only [σ, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (toSphere_univ_ne_zero d) (toSphere_univ_ne_top d)

/-- Restrict a linear isometry equivalence of `E d` to `Sphere d`. -/
def restrictSphere {d : ℕ} (U : E d ≃ₗᵢ[ℝ] E d) : Sphere d ≃ₜ Sphere d where
  toFun y := ⟨U y.1, by simp [Sphere]⟩
  invFun y := ⟨U.symm y.1, by simp [Sphere]⟩
  left_inv y := Subtype.ext (U.symm_apply_apply y.1)
  right_inv y := Subtype.ext (U.apply_symm_apply y.1)
  continuous_toFun := (U.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (U.symm.continuous.comp continuous_subtype_val).subtype_mk _

lemma measurePreserving_restrictSphere_toSphere {d : ℕ} (U : E d ≃ₗᵢ[ℝ] E d) :
    MeasurePreserving (restrictSphere U)
      ((volume : Measure (E d)).toSphere) ((volume : Measure (E d)).toSphere) := by
  have hUvol : MeasurePreserving U (volume : Measure (E d)) (volume : Measure (E d)) :=
    U.measurePreserving
  refine ⟨(restrictSphere U).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (restrictSphere U).continuous.measurable hs]
  have hpre : MeasurableSet (restrictSphere U ⁻¹' s) :=
    (restrictSphere U).continuous.measurable hs
  rw [Measure.toSphere_apply' _ hpre, Measure.toSphere_apply' _ hs]
  congr 1
  have himg : U ⁻¹' (Ioo (0 : ℝ) 1 • ((Subtype.val : Sphere d → E d) '' s)) =
      Ioo (0 : ℝ) 1 • ((Subtype.val : Sphere d → E d) '' (restrictSphere U ⁻¹' s)) := by
    ext x
    simp only [mem_preimage]
    constructor
    · rintro ⟨r, hr, y, ⟨y', hy's, rfl⟩, hry⟩
      refine ⟨r, hr, (restrictSphere U.symm y').1, ⟨restrictSphere U.symm y', ?_, rfl⟩, ?_⟩
      · change restrictSphere U (restrictSphere U.symm y') ∈ s
        have hEq : restrictSphere U (restrictSphere U.symm y') = y' := by
          apply Subtype.ext
          exact U.apply_symm_apply y'.1
        rwa [hEq]
      · change r • U.symm y'.1 = x
        exact U.injective (by rw [map_smul, U.apply_symm_apply]; exact hry)
    · rintro ⟨r, hr, y, ⟨y', hy's, rfl⟩, rfl⟩
      refine ⟨r, hr, (restrictSphere U y').1, ⟨restrictSphere U y', hy's, rfl⟩, ?_⟩
      change r • U y'.1 = U (r • y'.1)
      rw [map_smul]
  rw [← himg, hUvol.measure_preimage_emb U.toHomeomorph.measurableEmbedding]

lemma measurePreserving_restrictSphere {d : ℕ} (U : E d ≃ₗᵢ[ℝ] E d) :
    MeasurePreserving (restrictSphere U) (σ d) (σ d) := by
  have h := measurePreserving_restrictSphere_toSphere U
  refine ⟨h.measurable, ?_⟩
  rw [σ, Measure.map_smul, h.map_eq]
  exact h.measurable.aemeasurable

/-- Householder reflection mapping any unit vector `x` to any unit vector `y`. -/
lemma exists_isometry_map {d : ℕ} (x y : Sphere d) :
    ∃ U : E d ≃ₗᵢ[ℝ] E d, U x.1 = y.1 := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨LinearIsometryEquiv.refl ℝ (E d), rfl⟩
  · let v : E d := x.1 - y.1
    have hv : v ≠ 0 := sub_ne_zero.mpr (fun h => hxy (Subtype.ext h))
    have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    let f : E d →ₗ[ℝ] E d :=
      LinearMap.id - (2 / ‖v‖ ^ 2) • (LinearMap.smulRight (innerSL ℝ v).toLinearMap v)
    have hf_apply : ∀ z : E d, f z = z - (2 * inner ℝ v z / ‖v‖ ^ 2) • v := by
      intro z
      simp only [f, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
        LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_smul]
      congr 1
      ring
    have hf_norm : ∀ z : E d, ‖f z‖ = ‖z‖ := by
      intro z
      have hsq : ‖f z‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [hf_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm z v]
        have hvsq : ‖v‖ ^ 2 = ‖v‖ ^ 2 := rfl
        field_simp [hv2]
        ring
      have h1 : 0 ≤ ‖f z‖ := norm_nonneg _
      have h2 : 0 ≤ ‖z‖ := norm_nonneg _
      nlinarith
    have hf_invol : ∀ z : E d, f (f z) = z := by
      intro z
      rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hc : 2 * (inner ℝ v z - 2 * inner ℝ v z / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
          -(2 * inner ℝ v z / ‖v‖ ^ 2) := by
        field_simp [hv2]
        ring
      rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
    let e : E d ≃ₗ[ℝ] E d := LinearEquiv.ofLinearMap f f
      (LinearMap.ext hf_invol) (LinearMap.ext hf_invol)
    let U : E d ≃ₗᵢ[ℝ] E d := { e with norm_map' := hf_norm }
    refine ⟨U, ?_⟩
    change f x.1 = y.1
    rw [hf_apply]
    have hinner : 2 * inner ℝ v x.1 = ‖v‖ ^ 2 := by
      dsimp [v]
      rw [inner_sub_left, inner_self_sphere x, norm_sub_sq_real,
        norm_sphere_val x, norm_sphere_val y, real_inner_comm y.1 x.1]
      ring
    rw [hinner, div_self hv2, one_smul]
    simp [v]

/-- First coordinate unit vector on `Sphere d`. -/
def e0 (d : ℕ) : Sphere d :=
  ⟨EuclideanSpace.single 0 1, by
    simp [Sphere]⟩

lemma inner_e0_eq {d : ℕ} (y : E d) : inner ℝ y (e0 d).1 = y.ofLp 0 := by
  change inner ℝ y (EuclideanSpace.single 0 (1 : ℝ)) = y.ofLp 0
  simp [EuclideanSpace.inner_single_right]

/-- Measure-preserving splitting of `E d` into `ℝ × EuclideanSpace ℝ (Fin d)`. -/
def splitME (d : ℕ) : E d ≃ᵐ ℝ × EuclideanSpace ℝ (Fin d) :=
  ((MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ))))

lemma measurePreserving_splitME (d : ℕ) :
    MeasurePreserving (splitME d) (volume : Measure (E d))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm
      (volume : Measure (E d)) (volume : Measure (Fin (d + 1) → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0)
      (volume : Measure (Fin (d + 1) → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ))
      (volume : Measure (Fin d → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have h4 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    (MeasurePreserving.id volume).prod h3
  exact (h4.comp h2).comp h1

lemma splitME_fst {d : ℕ} (x : E d) : (splitME d x).1 = x.ofLp 0 := by
  rfl

lemma splitME_norm_sq {d : ℕ} (x : E d) :
    ‖x‖ ^ 2 = (splitME d x).1 ^ 2 + ‖(splitME d x).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

/-- Gaussian radial moment `∫₀^∞ r^d e^{-r^2} dr` as an `ℝ≥0∞` value. -/
def gaussMoment (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2))

lemma gaussMoment_pos (d : ℕ) : 0 < gaussMoment d := by
  unfold gaussMoment
  have hsub : Ioo (1 : ℝ) 2 ⊆ Ioi 0 := fun x hx => lt_trans zero_lt_one hx.1
  have hle : ∫⁻ r in Ioo (1 : ℝ) 2, ENNReal.ofReal (Real.exp (-4)) ≤
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) := by
    refine le_trans (setLIntegral_mono' measurableSet_Ioo fun r hr => ?_)
      (lintegral_mono_set hsub)
    refine ENNReal.ofReal_le_ofReal ?_
    have hr1 : 1 ≤ r ^ d := one_le_pow₀ hr.1.le
    have hexp : Real.exp (-4) ≤ Real.exp (-r ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [hr.1, hr.2]
    calc Real.exp (-4) = 1 * Real.exp (-4) := (one_mul _).symm
      _ ≤ r ^ d * Real.exp (-r ^ 2) := mul_le_mul hr1 hexp (Real.exp_pos _).le (by positivity)
  have hpos : 0 < ∫⁻ r in Ioo (1 : ℝ) 2, ENNReal.ofReal (Real.exp (-4)) := by
    rw [setLIntegral_const, Real.volume_Ioo]
    refine ENNReal.mul_pos ?_ ?_
    · exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    · exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  exact lt_of_lt_of_le hpos hle

lemma gaussMoment_ne_top (d : ℕ) : gaussMoment d ≠ ⊤ := by
  unfold gaussMoment
  have hdom : ∀ r ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) ≤
      ENNReal.ofReal ((d.factorial : ℝ) * Real.exp (1 - r)) := by
    intro r hr
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : r ^ d ≤ (d.factorial : ℝ) * Real.exp r := by
      have := Real.pow_div_factorial_le_exp r hr.le d
      have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
      rwa [div_le_iff₀ hfac, mul_comm] at this
    have hexp : Real.exp r * Real.exp (-r ^ 2) ≤ Real.exp (1 - r) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [sq_nonneg (r - 1)]
    calc r ^ d * Real.exp (-r ^ 2)
        ≤ ((d.factorial : ℝ) * Real.exp r) * Real.exp (-r ^ 2) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = (d.factorial : ℝ) * (Real.exp r * Real.exp (-r ^ 2)) := mul_assoc _ _ _
      _ ≤ (d.factorial : ℝ) * Real.exp (1 - r) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  refine ne_of_lt (lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi hdom) ?_)
  have hint : IntegrableOn (fun r : ℝ => (d.factorial : ℝ) * Real.exp (1 - r)) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun r : ℝ => Real.exp (-r)) (Ioi 0) volume := by
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
    have h2 : IntegrableOn (fun r : ℝ => ((d.factorial : ℝ) * Real.exp 1) * Real.exp (-r)) (Ioi 0) volume :=
      h1.const_mul _
    refine h2.congr_fun (fun r _ => ?_) measurableSet_Ioi
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  have hlt := hint.2
  refine lt_of_le_of_lt ?_ hlt
  refine setLIntegral_mono' measurableSet_Ioi fun r _ => ?_
  rw [Real.eNorm_eq_ofReal (by positivity)]

lemma lintegral_real_scale {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ r : ℝ, f (c * r) = ENNReal.ofReal c⁻¹ * ∫⁻ s : ℝ, f s := by
  have hderiv : ∀ r ∈ (univ : Set ℝ), HasDerivWithinAt (fun x : ℝ => c * x) c univ r :=
    fun r _ => (by simpa using (hasDerivAt_id r).const_mul c :
      HasDerivAt (fun x : ℝ => c * x) c r).hasDerivWithinAt
  have himg : (fun x : ℝ => c * x) '' univ = univ := by
    ext s
    simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨c⁻¹ * s, by field_simp [hc.ne']⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hderiv
    (mul_right_injective₀ hc.ne').injOn f
  rw [himg, Measure.restrict_univ, abs_of_pos hc,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  calc ∫⁻ r : ℝ, f (c * r)
      = ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * ∫⁻ r : ℝ, f (c * r)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
          inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal c⁻¹ * ∫⁻ s : ℝ, f s := by rw [← h]

lemma lintegral_Ioi_scale {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ), f (c * r) = ENNReal.ofReal c⁻¹ * ∫⁻ s in Ioi (0 : ℝ), f s := by
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => c * x) c (Ioi 0) r :=
    fun r _ => (by simpa using (hasDerivAt_id r).const_mul c :
      HasDerivAt (fun x : ℝ => c * x) c r).hasDerivWithinAt
  have himg : (fun x : ℝ => c * x) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext s
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact mul_pos hc hr
    · intro hs; exact ⟨c⁻¹ * s, mul_pos (inv_pos.mpr hc) hs, by field_simp [hc.ne']⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv
    (mul_right_injective₀ hc.ne').injOn f
  rw [himg, abs_of_pos hc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  calc ∫⁻ r in Ioi (0 : ℝ), f (c * r)
      = ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * ∫⁻ r in Ioi (0 : ℝ), f (c * r)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
          inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal c⁻¹ * ∫⁻ s in Ioi (0 : ℝ), f s := by rw [← h]

private lemma lintegral_polar_ball_gauss {d : ℕ} (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x : E d, g (x.ofLp 0 / ‖x‖) * ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) ∂volume =
      (∫⁻ y : Sphere d, g (y.1.ofLp 0) ∂(volume : Measure (E d)).toSphere) * gaussMoment d := by
  have hmp := (volume : Measure (E d)).measurePreserving_homeomorphUnitSphereProd
  have h0 : ∫⁻ x : E d, g (x.ofLp 0 / ‖x‖) * ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) ∂volume =
      ∫⁻ x : ({(0 : E d)}ᶜ : Set (E d)),
        g (x.1.ofLp 0 / ‖x.1‖) * ENNReal.ofReal (Real.exp (-‖x.1‖ ^ 2)) ∂(volume.comap Subtype.val) := by
    conv_lhs => rw [← restrict_compl_singleton (μ := (volume : Measure (E d))) (a := (0 : E d))]
    exact (lintegral_subtype_comap (measurableSet_singleton (0 : E d)).compl
      (fun x : E d => g (x.ofLp 0 / ‖x‖) * ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)))).symm
  rw [h0]
  let H : Sphere d × Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun p => g (p.1.1.ofLp 0) * ENNReal.ofReal (Real.exp (-p.2.1 ^ 2))
  have hHmeas : Measurable H := by
    have h1 : Measurable (fun p : Sphere d × Ioi (0 : ℝ) => p.1.1.ofLp 0) :=
      (EuclideanSpace.proj (0 : Fin (d + 1))).continuous.measurable.comp
        (continuous_subtype_val.measurable.comp measurable_fst)
    have h2 : Measurable (fun p : Sphere d × Ioi (0 : ℝ) => p.2.1) :=
      continuous_subtype_val.measurable.comp measurable_snd
    exact (hg.comp h1).mul (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp ((h2.pow_const 2).neg)))
  have hcomp : ∀ x : ({(0 : E d)}ᶜ : Set (E d)),
      H (homeomorphUnitSphereProd (E d) x) =
      g (x.1.ofLp 0 / ‖x.1‖) * ENNReal.ofReal (Real.exp (-‖x.1‖ ^ 2)) := by
    intro x
    simp only [H, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    congr 2
    rw [PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
  simp_rw [← hcomp]
  rw [hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _) H]
  rw [lintegral_prod H hHmeas.aemeasurable]
  have hdim : Module.finrank ℝ (E d) - 1 = d := by
    rw [finrank_euclideanSpace_fin]
    omega
  rw [hdim]
  have hinner : ∀ y : Sphere d,
      ∫⁻ r : Ioi (0 : ℝ), H (y, r) ∂Measure.volumeIoiPow d = g (y.1.ofLp 0) * gaussMoment d := by
    intro y
    simp only [H]
    have hmeas_exp : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (Real.exp (-r.1 ^ 2))) := by
      fun_prop
    rw [lintegral_const_mul _ hmeas_exp]
    congr 1
    have hmeas_pow : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ d)) := by
      fun_prop
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul₀
      hmeas_pow.aemeasurable hmeas_exp.aemeasurable]
    simp only [Pi.mul_apply]
    rw [lintegral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => ENNReal.ofReal (r ^ d) * ENNReal.ofReal (Real.exp (-r ^ 2)))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.out.le d)]
  simp_rw [hinner]
  have hmeas_g : Measurable (fun y : Sphere d => g (y.1.ofLp 0)) :=
    hg.comp ((EuclideanSpace.proj (0 : Fin (d + 1))).continuous.measurable.comp
      continuous_subtype_val.measurable)
  rw [lintegral_mul_const _ hmeas_g]

lemma lintegral_real_to_Ioo (g : ℝ → ℝ≥0∞) (d : ℕ) :
    ∫⁻ t : ℝ, g (t / Real.sqrt (1 + t ^ 2)) *
        ENNReal.ofReal ((1 + t ^ 2) ^ (-((d : ℝ) + 1) / 2)) =
      ∫⁻ u in Ioo (-1 : ℝ) 1, g u * ENNReal.ofReal ((1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) := by
  let φ : ℝ → ℝ := fun t => t / Real.sqrt (1 + t ^ 2)
  have h1pos : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t => by positivity
  have hsqpos : ∀ t : ℝ, 0 < Real.sqrt (1 + t ^ 2) := fun t => Real.sqrt_pos.mpr (h1pos t)
  have hderiv : ∀ t : ℝ, HasDerivAt φ ((1 + t ^ 2) ^ (-(3 : ℝ) / 2)) t := by
    intro t
    have hbase : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
    have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2))
        (2 * t / (2 * Real.sqrt (1 + t ^ 2))) t :=
      hbase.sqrt (h1pos t).ne'
    have hdiv : HasDerivAt φ
        ((1 * Real.sqrt (1 + t ^ 2) - t * (2 * t / (2 * Real.sqrt (1 + t ^ 2)))) /
          Real.sqrt (1 + t ^ 2) ^ 2) t :=
      (hasDerivAt_id t).div hsqrt (hsqpos t).ne'
    convert hdiv using 1
    have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (h1pos t).le
    have hrpow : (1 + t ^ 2) ^ (-(3 : ℝ) / 2) = (1 + t ^ 2)⁻¹ * (Real.sqrt (1 + t ^ 2))⁻¹ := by
      rw [show (-(3 : ℝ) / 2) = -(1 : ℝ) + -(1 / 2 : ℝ) by norm_num,
        Real.rpow_add (h1pos t), Real.rpow_neg_one, Real.rpow_neg (h1pos t).le,
        ← Real.sqrt_eq_rpow]
    rw [hrpow, hsq]
    field_simp [(h1pos t).ne', (hsqpos t).ne']
    nlinarith [hsq]
  have hstrict : StrictMono φ := by
    refine strictMono_of_deriv_pos fun t => ?_
    rw [(hderiv t).deriv]
    exact Real.rpow_pos_of_pos (h1pos t) _
  have himg : φ '' univ = Ioo (-1 : ℝ) 1 := by
    ext u
    simp only [mem_image, mem_univ, true_and, mem_Ioo]
    constructor
    · rintro ⟨t, rfl⟩
      have hlt : |t| < Real.sqrt (1 + t ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
      rw [abs_lt] at hlt
      exact ⟨by rw [lt_div_iff₀ (hsqpos t)]; linarith, by rw [div_lt_iff₀ (hsqpos t)]; linarith⟩
    · intro ⟨hu1, hu2⟩
      have hpos : 0 < 1 - u ^ 2 := by nlinarith
      let t := u / Real.sqrt (1 - u ^ 2)
      refine ⟨t, ?_⟩
      dsimp [φ, t]
      have hsq : 1 + (u / Real.sqrt (1 - u ^ 2)) ^ 2 = (1 - u ^ 2)⁻¹ := by
        rw [div_pow, Real.sq_sqrt hpos.le]
        field_simp [hpos.ne']
        ring
      rw [hsq, Real.sqrt_inv]
      field_simp [(Real.sqrt_pos.mpr hpos).ne']
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun t _ => (hderiv t).hasDerivWithinAt) hstrict.injective.injOn
    (fun u => g u * ENNReal.ofReal ((1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)))
  rw [himg, Measure.restrict_univ] at hsub
  rw [hsub]
  refine lintegral_congr fun t => ?_
  have hdpos : 0 < (1 + t ^ 2) ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos (h1pos t) _
  rw [abs_of_pos hdpos]
  have h1u : 1 - (φ t) ^ 2 = (1 + t ^ 2)⁻¹ := by
    dsimp [φ]
    rw [div_pow, Real.sq_sqrt (h1pos t).le]
    field_simp [(h1pos t).ne']
    ring
  rw [h1u, Real.inv_rpow (h1pos t).le, ← Real.rpow_neg (h1pos t).le]
  rw [mul_left_comm, ← ENNReal.ofReal_mul hdpos.le, ← Real.rpow_add (h1pos t)]
  congr 3
  ring

lemma lintegral_zonal_e0 {d : ℕ} (hd : 2 ≤ d) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y : Sphere d, g (y.1.ofLp 0) ∂(volume : Measure (E d)).toSphere =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ *
        ∫⁻ u in Ioo (-1 : ℝ) 1, g u * ENNReal.ofReal ((1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) := by
  have hlhs := lintegral_polar_ball_gauss (d := d) g hg
  have hsplit := measurePreserving_splitME d
  let F : E d → ℝ≥0∞ := fun x => g (x.ofLp 0 / ‖x‖) * ENNReal.ofReal (Real.exp (-‖x‖ ^ 2))
  let F' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun p =>
    g (p.1 / Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2)) * ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + ‖p.2‖ ^ 2)))
  have hFF' : ∀ x : E d, F x = F' (splitME d x) := by
    intro x
    dsimp [F, F']
    rw [← splitME_norm_sq x, splitME_fst, Real.sqrt_sq (norm_nonneg x)]
  have hF'meas : Measurable F' := by
    have hm1 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p.1 ^ 2 + ‖p.2‖ ^ 2) :=
      (measurable_fst.pow_const 2).add (continuous_norm.measurable.comp measurable_snd |>.pow_const 2)
    exact (hg.comp (measurable_fst.div (Real.continuous_sqrt.measurable.comp hm1))).mul
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hm1.neg))
  have hrhs1 : ∫⁻ x : E d, F x ∂volume = ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin d), F' p ∂(volume.prod volume) := by
    simp_rw [hFF']
    exact hsplit.lintegral_comp_emb (splitME d).measurableEmbedding F'
  rw [lintegral_prod F' hF'meas.aemeasurable] at hrhs1
  have hpolar_inner : ∀ t0 : ℝ,
      ∫⁻ x' : EuclideanSpace ℝ (Fin d), F' (t0, x') ∂volume =
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ *
        ∫⁻ ρ in Ioi (0 : ℝ), g (t0 / Real.sqrt (t0 ^ 2 + ρ ^ 2)) *
          ENNReal.ofReal (ρ ^ (d - 1) * Real.exp (-(t0 ^ 2 + ρ ^ 2))) := by
    intro t0
    have hmp' := (volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_homeomorphUnitSphereProd
    have h0 : ∫⁻ x' : EuclideanSpace ℝ (Fin d), F' (t0, x') ∂volume =
        ∫⁻ x' : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _),
          F' (t0, x'.1) ∂(volume.comap Subtype.val) := by
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
      conv_lhs =>
        rw [← restrict_compl_singleton (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (a := 0)]
      exact (lintegral_subtype_comap (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl
        (fun x' => F' (t0, x'))).symm
    rw [h0]
    let H' : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) → ℝ≥0∞ :=
      fun q => g (t0 / Real.sqrt (t0 ^ 2 + q.2.1 ^ 2)) *
        ENNReal.ofReal (Real.exp (-(t0 ^ 2 + q.2.1 ^ 2)))
    have hH'meas : Measurable H' := by
      have hm : Measurable (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) => q.2.1) :=
        continuous_subtype_val.measurable.comp measurable_snd
      have hsq := (hm.pow_const 2).const_add (t0 ^ 2)
      exact (hg.comp (measurable_const.div (Real.continuous_sqrt.measurable.comp hsq))).mul
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hsq.neg))
    have hcomp' : ∀ x' : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _),
        H' (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) x') = F' (t0, x'.1) := by
      intro x'
      simp [H', F', homeomorphUnitSphereProd_apply_snd_coe]
    simp_rw [← hcomp']
    rw [hmp'.lintegral_comp_emb (Homeomorph.measurableEmbedding _) H']
    rw [lintegral_prod H' hH'meas.aemeasurable]
    have hdim' : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by
      rw [finrank_euclideanSpace_fin]
    rw [hdim']
    have hconst : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∫⁻ r : Ioi (0 : ℝ), H' (y, r) ∂Measure.volumeIoiPow (d - 1) =
        ∫⁻ ρ in Ioi (0 : ℝ), g (t0 / Real.sqrt (t0 ^ 2 + ρ ^ 2)) *
          ENNReal.ofReal (ρ ^ (d - 1) * Real.exp (-(t0 ^ 2 + ρ ^ 2))) := by
      intro y
      have hmpow : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (d - 1))) := by
        fun_prop
      have hmH' : Measurable (fun r : Ioi (0 : ℝ) => H' (y, r)) :=
        hH'meas.comp (measurable_const.prodMk measurable_id)
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul₀
        hmpow.aemeasurable hmH'.aemeasurable]
      simp only [Pi.mul_apply, H']
      rw [lintegral_subtype_comap measurableSet_Ioi
        (fun ρ : ℝ => ENNReal.ofReal (ρ ^ (d - 1)) *
          (g (t0 / Real.sqrt (t0 ^ 2 + ρ ^ 2)) * ENNReal.ofReal (Real.exp (-(t0 ^ 2 + ρ ^ 2)))))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
      rw [mul_left_comm, ← ENNReal.ofReal_mul (pow_nonneg hρ.out.le (d - 1))]
    simp_rw [hconst]
    rw [lintegral_const, mul_comm]
  simp_rw [hpolar_inner] at hrhs1
  rw [lintegral_const_mul _ (by
    have h2 : Measurable (fun p : ℝ × ℝ =>
        g (p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) *
          ENNReal.ofReal (p.2 ^ (d - 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)))) := by
      have hsq : Measurable (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by fun_prop
      exact (hg.comp (measurable_fst.div (Real.continuous_sqrt.measurable.comp hsq))).mul
        (ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const (d - 1)).mul
          (Real.continuous_exp.measurable.comp hsq.neg)))
    exact Measurable.lintegral_prod_right' h2)] at hrhs1
  let K : ℝ × ℝ → ℝ≥0∞ := fun p =>
    g (p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) *
      ENNReal.ofReal (p.2 ^ (d - 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)))
  have hKmeas : Measurable K := by
    have hsq : Measurable (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by fun_prop
    exact (hg.comp (measurable_fst.div (Real.continuous_sqrt.measurable.comp hsq))).mul
      (ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const (d - 1)).mul
        (Real.continuous_exp.measurable.comp hsq.neg)))
  have hswap1 : ∫⁻ t0 : ℝ, ∫⁻ ρ in Ioi (0 : ℝ), K (t0, ρ) =
      ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ t0 : ℝ, K (t0, ρ) :=
    lintegral_lintegral_swap hKmeas.aemeasurable
  have hscale_t0 : ∀ ρ ∈ Ioi (0 : ℝ),
      ∫⁻ t0 : ℝ, K (t0, ρ) =
      ∫⁻ t : ℝ, g (t / Real.sqrt (1 + t ^ 2)) *
        ENNReal.ofReal (ρ ^ d * Real.exp (-(ρ ^ 2 * (1 + t ^ 2)))) := by
    intro ρ hρ
    have hρpos : 0 < ρ := hρ
    have hs := lintegral_real_scale hρpos (fun t0 => K (t0, ρ))
    have hs' : ∫⁻ t0 : ℝ, K (t0, ρ) = ENNReal.ofReal ρ * ∫⁻ t : ℝ, K (ρ * t, ρ) := by
      calc ∫⁻ t0 : ℝ, K (t0, ρ)
          = ENNReal.ofReal ρ * (ENNReal.ofReal ρ⁻¹ * ∫⁻ t0 : ℝ, K (t0, ρ)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hρpos.le, mul_inv_cancel₀ hρpos.ne',
              ENNReal.ofReal_one, one_mul]
        _ = ENNReal.ofReal ρ * ∫⁻ t : ℝ, K (ρ * t, ρ) := by rw [← hs]
    rw [hs', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t => ?_
    dsimp [K]
    have hsq : (ρ * t) ^ 2 + ρ ^ 2 = ρ ^ 2 * (1 + t ^ 2) := by ring
    have hratio : ρ * t / Real.sqrt ((ρ * t) ^ 2 + ρ ^ 2) = t / Real.sqrt (1 + t ^ 2) := by
      rw [hsq, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρpos.le]
      field_simp [hρpos.ne']
    rw [hratio, hsq, mul_left_comm, ← ENNReal.ofReal_mul hρpos.le]
    congr 2
    have hd1 : d = (d - 1) + 1 := by omega
    conv_rhs => rw [hd1, pow_succ]
    ring
  have hK2meas : Measurable (fun p : ℝ × ℝ =>
      g (p.2 / Real.sqrt (1 + p.2 ^ 2)) *
        ENNReal.ofReal (p.1 ^ d * Real.exp (-(p.1 ^ 2 * (1 + p.2 ^ 2))))) := by
    have h1 : Measurable (fun p : ℝ × ℝ => 1 + p.2 ^ 2) := by fun_prop
    exact (hg.comp (measurable_snd.div (Real.continuous_sqrt.measurable.comp h1))).mul
      (ENNReal.measurable_ofReal.comp ((measurable_fst.pow_const d).mul
        (Real.continuous_exp.measurable.comp (((measurable_fst.pow_const 2).mul h1).neg))))
  have hswap2 : ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ t : ℝ,
      g (t / Real.sqrt (1 + t ^ 2)) * ENNReal.ofReal (ρ ^ d * Real.exp (-(ρ ^ 2 * (1 + t ^ 2)))) =
      ∫⁻ t : ℝ, ∫⁻ ρ in Ioi (0 : ℝ),
      g (t / Real.sqrt (1 + t ^ 2)) * ENNReal.ofReal (ρ ^ d * Real.exp (-(ρ ^ 2 * (1 + t ^ 2)))) :=
    lintegral_lintegral_swap hK2meas.aemeasurable
  have hscale_ρ : ∀ t : ℝ,
      ∫⁻ ρ in Ioi (0 : ℝ), g (t / Real.sqrt (1 + t ^ 2)) *
        ENNReal.ofReal (ρ ^ d * Real.exp (-(ρ ^ 2 * (1 + t ^ 2)))) =
      g (t / Real.sqrt (1 + t ^ 2)) *
        ENNReal.ofReal ((1 + t ^ 2) ^ (-((d : ℝ) + 1) / 2)) * gaussMoment d := by
    intro t
    have h1pos : 0 < 1 + t ^ 2 := by positivity
    have hc : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr h1pos
    have hmρ : Measurable (fun ρ : ℝ => ENNReal.ofReal (ρ ^ d * Real.exp (-(ρ ^ 2 * (1 + t ^ 2))))) := by
      fun_prop
    rw [lintegral_const_mul _ hmρ]
    have hsub := lintegral_Ioi_scale hc (fun s => ENNReal.ofReal (s ^ d * Real.exp (-s ^ 2)))
    have hrew : ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ d * Real.exp (-(ρ ^ 2 * (1 + t ^ 2)))) =
        ENNReal.ofReal ((Real.sqrt (1 + t ^ 2)) ^ d)⁻¹ *
          ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ((Real.sqrt (1 + t ^ 2) * ρ) ^ d *
            Real.exp (-(Real.sqrt (1 + t ^ 2) * ρ) ^ 2)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hc.le d))]
      congr 1
      rw [mul_pow, mul_pow, Real.sq_sqrt h1pos.le]
      field_simp [(pow_pos hc d).ne']
    rw [hrew, hsub, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hc.le d))]
    congr 2
    rw [← mul_inv, ← pow_succ, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1pos.le,
      ← Real.rpow_neg h1pos.le]
    congr 1
    push_cast
    ring
  have hchain : (∫⁻ y : Sphere d, g (y.1.ofLp 0) ∂(volume : Measure (E d)).toSphere) * gaussMoment d =
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ *
        ∫⁻ u in Ioo (-1 : ℝ) 1, g u * ENNReal.ofReal ((1 - u ^ 2) ^ (((d : ℝ) - 2) / 2))) *
        gaussMoment d := by
    rw [← hlhs, hrhs1, hswap1, setLIntegral_congr_fun measurableSet_Ioi hscale_t0, hswap2]
    simp_rw [hscale_ρ]
    rw [lintegral_mul_const _ (by
      have h1 : Measurable (fun t : ℝ => 1 + t ^ 2) := by fun_prop
      exact (hg.comp (measurable_id.div (Real.continuous_sqrt.measurable.comp h1))).mul
        (ENNReal.measurable_ofReal.comp (h1.pow_const _)))]
    rw [lintegral_real_to_Ioo g d, mul_assoc]
  exact (ENNReal.mul_left_inj (gaussMoment_pos d).ne' (gaussMoment_ne_top d)).mp hchain

def zonalNorm (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ u in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - u ^ 2) ^ (((d : ℝ) - 2) / 2))

lemma zonalNorm_pos {d : ℕ} (hd : 2 ≤ d) : 0 < zonalNorm d := by
  unfold zonalNorm
  have hsub : Ioo (-(1 / 2) : ℝ) (1 / 2) ⊆ Ioo (-1) 1 := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hle : ∫⁻ u in Ioo (-(1 / 2) : ℝ) (1 / 2), ENNReal.ofReal ((3 / 4 : ℝ) ^ (((d : ℝ) - 2) / 2)) ≤
      zonalNorm d := by
    refine le_trans (setLIntegral_mono' measurableSet_Ioo fun u hu => ?_) (lintegral_mono_set hsub)
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by norm_num) ?_ (by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith))
    nlinarith [hu.1, hu.2]
  have hpos : 0 < ∫⁻ u in Ioo (-(1 / 2) : ℝ) (1 / 2), ENNReal.ofReal ((3 / 4 : ℝ) ^ (((d : ℝ) - 2) / 2)) := by
    rw [setLIntegral_const, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  exact lt_of_lt_of_le hpos hle

lemma zonalNorm_ne_top {d : ℕ} (hd : 2 ≤ d) : zonalNorm d ≠ ⊤ := by
  unfold zonalNorm
  have hle : zonalNorm d ≤ ∫⁻ _ in Ioo (-1 : ℝ) 1, (1 : ℝ≥0∞) := by
    refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_one (by nlinarith [hu.1, hu.2]) (by nlinarith [sq_nonneg u]) ?_)
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ne_of_lt (lt_of_le_of_lt hle ?_)
  rw [setLIntegral_const, one_mul, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

/-- Exact `lintegral` zonal integration formula on `S^d` for any center `z ∈ S^d`. -/
theorem lintegral_zonal_inner {d : ℕ} (hd : 2 ≤ d) (z : Sphere d)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y : Sphere d, g (inner ℝ y.1 z.1) ∂(σ d) =
      (zonalNorm d)⁻¹ * ∫⁻ u in Ioo (-1 : ℝ) 1, g u * ENNReal.ofReal ((1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) := by
  obtain ⟨U, hU⟩ := exists_isometry_map (e0 d) z
  have hrot : ∫⁻ y : Sphere d, g (inner ℝ y.1 z.1) ∂(σ d) =
      ∫⁻ y : Sphere d, g (y.1.ofLp 0) ∂(σ d) := by
    have hmp := measurePreserving_restrictSphere U
    have hrew := hmp.lintegral_comp_emb (restrictSphere U).measurableEmbedding
      (fun y : Sphere d => g (inner ℝ y.1 z.1))
    rw [← hrew]
    refine lintegral_congr fun y => ?_
    change g (inner ℝ (U y.1) z.1) = g (y.1.ofLp 0)
    rw [← hU, U.inner_map_map, inner_e0_eq]
  rw [hrot]
  simp only [σ, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_zonal_e0 hd g hg]
  have h1 := lintegral_zonal_e0 hd (fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul] at h1
  change (volume : Measure (E d)).toSphere Set.univ =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ * zonalNorm d at h1
  rw [h1, ENNReal.mul_inv (Or.inr (zonalNorm_ne_top hd)) (Or.inr (zonalNorm_pos hd).ne')]
  rw [mul_comm _ (zonalNorm d)⁻¹, mul_assoc, ← mul_assoc _ _ (∫⁻ _ in _, _),
    ENNReal.inv_mul_cancel
      (by have := toSphere_univ_ne_zero d; rw [h1] at this; exact left_ne_zero_of_mul this)
      (by exact measure_ne_top _ _),
    one_mul]

/-- Exact `lintegral` formula for functions of chord distance `‖y - z‖` on `S^d`. -/
def capA (d : ℕ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)

lemma capA_integrand_nonneg {d : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    0 ≤ t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) := by
  refine mul_nonneg (pow_nonneg ht0 _) (Real.rpow_nonneg ?_ _)
  nlinarith

lemma capA_integrand_continuousOn {d : ℕ} (hd : 2 ≤ d) :
    ContinuousOn (fun t : ℝ => t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) (Icc 0 2) := by
  have hge : 0 ≤ ((d : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine (continuous_pow (d - 1)).continuousOn.mul ?_
  intro t _
  exact ContinuousAt.continuousWithinAt
    (Real.continuousAt_rpow_const _ _ (Or.inr hge) |>.comp (by fun_prop))

lemma lintegral_chord_change {d : ℕ} (hd : 2 ≤ d) (h : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioo (-1 : ℝ) 1, h (Real.sqrt (2 - 2 * u)) *
        ENNReal.ofReal ((1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) =
      ∫⁻ t in Ioo (0 : ℝ) 2, h t *
        ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) := by
  let ψ : ℝ → ℝ := fun t => 1 - t ^ 2 / 2
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 2, HasDerivWithinAt ψ (-t) (Ioo 0 2) t := by
    intro t _
    have h1 : HasDerivAt ψ (-t) t := by
      have := ((hasDerivAt_pow 2 t).div_const 2).const_sub (1 : ℝ)
      convert this using 1
      ring
    exact h1.hasDerivWithinAt
  have hinj : InjOn ψ (Ioo (0 : ℝ) 2) := by
    intro a ha b hb hab
    dsimp [ψ] at hab
    have hsq : a ^ 2 = b ^ 2 := by linarith
    nlinarith [ha.1, hb.1]
  have himg : ψ '' Ioo (0 : ℝ) 2 = Ioo (-1 : ℝ) 1 := by
    ext u
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht0, ht2⟩, rfl⟩
      dsimp [ψ]
      constructor <;> nlinarith
    · intro ⟨hu1, hu2⟩
      refine ⟨Real.sqrt (2 - 2 * u), ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩, ?_⟩
      · rw [Real.sqrt_lt' (by norm_num)]; linarith
      · dsimp [ψ]; rw [Real.sq_sqrt (by linarith)]; ring
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj
    (fun u => h (Real.sqrt (2 - 2 * u)) * ENNReal.ofReal ((1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)))
  rw [himg] at hsub
  rw [hsub]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht0 : 0 < t := ht.1
  have ht2 : t < 2 := ht.2
  have habs : |-t| = t := by rw [abs_neg, abs_of_pos ht0]
  rw [habs]
  have hsqrt : Real.sqrt (2 - 2 * ψ t) = t := by
    dsimp [ψ]
    rw [show 2 - 2 * (1 - t ^ 2 / 2) = t ^ 2 by ring, Real.sqrt_sq ht0.le]
  have h1u : 1 - (ψ t) ^ 2 = t ^ 2 * (1 - t ^ 2 / 4) := by dsimp [ψ]; ring
  have hfac : 0 < 1 - t ^ 2 / 4 := by nlinarith
  have hd2 : (d : ℝ) - 2 = ((d - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd]
    norm_num
  rw [hsqrt, h1u, Real.mul_rpow (sq_nonneg t) hfac.le,
    ← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]
  have hexp : ((2 : ℕ) : ℝ) * (((d : ℝ) - 2) / 2) = ((d - 2 : ℕ) : ℝ) := by
    rw [← hd2]
    push_cast
    ring
  rw [hexp, Real.rpow_natCast, mul_left_comm, ← ENNReal.ofReal_mul ht0.le]
  congr 2
  have hpow : t * t ^ (d - 2) = t ^ (d - 1) := by
    rw [← pow_succ', show (d - 2) + 1 = d - 1 by omega]
  rw [← mul_assoc, hpow]

lemma zonalNorm_eq_capA {d : ℕ} (hd : 2 ≤ d) :
    zonalNorm d = ENNReal.ofReal (capA d 2) := by
  have h := lintegral_chord_change hd (fun _ => 1)
  simp only [one_mul] at h
  change zonalNorm d = ∫⁻ t in Ioo (0 : ℝ) 2,
    ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) at h
  rw [h, capA, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    ← ofReal_integral_eq_lintegral_ofReal, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  · exact ((capA_integrand_continuousOn hd).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact capA_integrand_nonneg ht.1.le ht.2.le

lemma capA_two_pos {d : ℕ} (hd : 2 ≤ d) : 0 < capA d 2 := by
  have h1 := zonalNorm_pos hd
  rw [zonalNorm_eq_capA hd] at h1
  exact ENNReal.ofReal_pos.mp h1

/-- Exact `lintegral` formula in terms of chord distance `‖y - z‖`. -/
theorem lintegral_zonal_dist {d : ℕ} (hd : 2 ≤ d) (z : Sphere d)
    (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ y : Sphere d, h ‖y.1 - z.1‖ ∂(σ d) =
      (ENNReal.ofReal (capA d 2))⁻¹ *
        ∫⁻ t in Ioo (0 : ℝ) 2, h t *
          ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) := by
  have hrew : ∀ y : Sphere d, h ‖y.1 - z.1‖ = h (Real.sqrt (2 - 2 * inner ℝ y.1 z.1)) := by
    intro y
    congr 1
    rw [← norm_sub_sq_sphere y z, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hrew]
  rw [lintegral_zonal_inner hd z (fun u => h (Real.sqrt (2 - 2 * u)))
    (hh.comp (Real.continuous_sqrt.measurable.comp (by fun_prop)))]
  rw [zonalNorm_eq_capA hd, lintegral_chord_change hd h]

/-- Exact spherical cap measure (closed cap) equals `capA d r / capA d 2`. -/
theorem σ_closedCap {d : ℕ} (hd : 2 ≤ d) (z : Sphere d) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    (σ d).real {y : Sphere d | ‖y.1 - z.1‖ ≤ r} = capA d r / capA d 2 := by
  have hmeas : MeasurableSet {y : Sphere d | ‖y.1 - z.1‖ ≤ r} :=
    isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const |>.measurableSet
  have hlin : (σ d) {y : Sphere d | ‖y.1 - z.1‖ ≤ r} =
      ∫⁻ y : Sphere d, (Iic r).indicator (fun _ => 1) ‖y.1 - z.1‖ ∂(σ d) := by
    rw [← lintegral_indicator_one hmeas]
    refine lintegral_congr fun y => ?_
    by_cases hy : ‖y.1 - z.1‖ ≤ r <;> simp [Set.indicator, hy]
  rw [Measure.real, hlin, lintegral_zonal_dist hd z _ (measurable_const.indicator measurableSet_Iic)]
  have hinter : ∫⁻ t in Ioo (0 : ℝ) 2, (Iic r).indicator (fun _ => (1 : ℝ≥0∞)) t *
      ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) =
      ENNReal.ofReal (capA d r) := by
    have hae : (Ioo (0 : ℝ) 2 ∩ Iic r : Set ℝ) =ᵐ[volume] Ioc 0 r := by
      refine ae_eq_set.2 ⟨?_, ?_⟩
      · have hdiff1 : (Ioo (0 : ℝ) 2 ∩ Iic r) \ Ioc 0 r = ∅ :=
          Set.sdiff_eq_empty.mpr fun t ⟨⟨h0, _⟩, htr⟩ => ⟨h0, htr⟩
        rw [hdiff1, measure_empty]
      · have hdiff2 : Ioc (0 : ℝ) r \ (Ioo 0 2 ∩ Iic r) ⊆ {r} := by
          intro t ⟨⟨h0, htr⟩, hnot⟩
          simp only [mem_singleton_iff]
          by_contra hne
          exact hnot ⟨⟨h0, lt_of_lt_of_le (lt_of_le_of_ne htr hne) hr2⟩, htr⟩
        exact measure_mono_null hdiff2 (measure_singleton r)
    have hind : ∀ t : ℝ, (Iic r).indicator (fun _ => (1 : ℝ≥0∞)) t *
        ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) =
        (Iic r).indicator (fun t => ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2))) t := by
      intro t
      by_cases ht : t ∈ Iic r <;> simp [Set.indicator, ht]
    simp_rw [hind]
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.inter_comm, Measure.restrict_congr_set hae, capA, intervalIntegral.integral_of_le hr0,
      ← ofReal_integral_eq_lintegral_ofReal]
    · exact ((capA_integrand_continuousOn hd).integrableOn_Icc).mono_set
        (fun t ht => ⟨ht.1.le, ht.2.trans hr2⟩)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact capA_integrand_nonneg ht.1.le (ht.2.trans hr2)
  rw [hinter, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (capA_two_pos hd).le,
    ENNReal.toReal_ofReal (by
      rw [capA, intervalIntegral.integral_of_le hr0]
      exact setIntegral_nonneg measurableSet_Ioc fun t ht =>
        capA_integrand_nonneg ht.1.le (ht.2.trans hr2)),
    div_eq_inv_mul]

/-- Exact spherical cap measure (open cap) equals `capA d r / capA d 2`. -/
theorem σ_openCap {d : ℕ} (hd : 2 ≤ d) (z : Sphere d) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    (σ d).real {y : Sphere d | ‖y.1 - z.1‖ < r} = capA d r / capA d 2 := by
  have hmeas : MeasurableSet {y : Sphere d | ‖y.1 - z.1‖ < r} :=
    isOpen_lt ((continuous_subtype_val.sub continuous_const).norm) continuous_const |>.measurableSet
  have hlin : (σ d) {y : Sphere d | ‖y.1 - z.1‖ < r} =
      ∫⁻ y : Sphere d, (Iio r).indicator (fun _ => 1) ‖y.1 - z.1‖ ∂(σ d) := by
    rw [← lintegral_indicator_one hmeas]
    refine lintegral_congr fun y => ?_
    by_cases hy : ‖y.1 - z.1‖ < r <;> simp [Set.indicator, hy]
  rw [Measure.real, hlin, lintegral_zonal_dist hd z _ (measurable_const.indicator measurableSet_Iio)]
  have hinter : ∫⁻ t in Ioo (0 : ℝ) 2, (Iio r).indicator (fun _ => (1 : ℝ≥0∞)) t *
      ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) =
      ENNReal.ofReal (capA d r) := by
    have hset : Ioo (0 : ℝ) 2 ∩ Iio r = Ioo 0 r := by
      ext t
      simp only [mem_inter_iff, mem_Ioo, mem_Iio]
      exact ⟨fun ⟨⟨h0, _⟩, hr⟩ => ⟨h0, hr⟩, fun ⟨h0, hr⟩ => ⟨⟨h0, lt_of_lt_of_le hr hr2⟩, hr⟩⟩
    have hind : ∀ t : ℝ, (Iio r).indicator (fun _ => (1 : ℝ≥0∞)) t *
        ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) =
        (Iio r).indicator (fun t => ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2))) t := by
      intro t
      by_cases ht : t ∈ Iio r <;> simp [Set.indicator, ht]
    simp_rw [hind]
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Set.inter_comm, hset, Measure.restrict_congr_set Ioo_ae_eq_Ioc, capA,
      intervalIntegral.integral_of_le hr0, ← ofReal_integral_eq_lintegral_ofReal]
    · exact ((capA_integrand_continuousOn hd).integrableOn_Icc).mono_set
        (fun t ht => ⟨ht.1.le, ht.2.trans hr2⟩)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact capA_integrand_nonneg ht.1.le (ht.2.trans hr2)
  rw [hinter, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (capA_two_pos hd).le,
    ENNReal.toReal_ofReal (by
      rw [capA, intervalIntegral.integral_of_le hr0]
      exact setIntegral_nonneg measurableSet_Ioc fun t ht =>
        capA_integrand_nonneg ht.1.le (ht.2.trans hr2)),
    div_eq_inv_mul]

/-- Two-sided volume bounds `c₁ r^d ≤ capA d r ≤ c₂ r^d` for `0 ≤ r ≤ 2`. -/
lemma capA_le_div {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    capA d r ≤ r ^ d / (d : ℝ) := by
  rw [capA, intervalIntegral.integral_of_le hr0]
  have h1 : (∫ t in Ioc 0 r, t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) ≤
      ∫ t in Ioc 0 r, t ^ (d - 1) := by
    refine setIntegral_mono_on
      (((capA_integrand_continuousOn hd).integrableOn_Icc).mono_set fun t ht => ⟨ht.1.le, ht.2.trans hr2⟩)
      ((continuous_pow (d - 1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      measurableSet_Ioc fun t ht => ?_
    have hfac : (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤ 1 := by
      refine Real.rpow_le_one (by nlinarith [ht.1, ht.2]) (by nlinarith [sq_nonneg t]) ?_
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    exact mul_le_of_le_one_right (pow_nonneg ht.1.le _) hfac
  refine h1.trans_eq ?_
  rw [← intervalIntegral.integral_of_le hr0, integral_pow]
  have hsub : d - 1 + 1 = d := by omega
  have hsubR : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    push_cast
    ring
  rw [hsub, hsubR, zero_pow (by omega), sub_zero]

lemma capA_ge_on_sqrt2 {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ Real.sqrt 2) :
    (1 / 2 : ℝ) ^ (((d : ℝ) - 2) / 2) / (d : ℝ) * r ^ d ≤ capA d r := by
  have hr2 : r ≤ 2 := hr.trans (by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num)
  rw [capA, intervalIntegral.integral_of_le hr0]
  have h1 : (∫ t in Ioc 0 r, (1 / 2 : ℝ) ^ (((d : ℝ) - 2) / 2) * t ^ (d - 1)) ≤
      ∫ t in Ioc 0 r, t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) := by
    refine setIntegral_mono_on
      (((continuous_const.mul (continuous_pow (d - 1))).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (((capA_integrand_continuousOn hd).integrableOn_Icc).mono_set fun t ht => ⟨ht.1.le, ht.2.trans hr2⟩)
      measurableSet_Ioc fun t ht => ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht.1.le _)
    refine Real.rpow_le_rpow (by norm_num) ?_ (by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith)
    have ht_sq : t ^ 2 ≤ 2 := by
      have hle := ht.2.trans hr
      have := mul_self_le_mul_self ht.1.le hle
      simpa [sq, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using this
    linarith
  refine le_trans ?_ h1
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hr0, integral_pow]
  have hsub : d - 1 + 1 = d := by omega
  have hsubR : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    push_cast
    ring
  rw [hsub, hsubR, zero_pow (by omega), sub_zero]
  exact le_of_eq (by ring)

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint
