import Mathlib

/- Rotation invariance and coordinates on the unit sphere. -/
noncomputable section
namespace LC
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
abbrev S (d : ℕ) := ↥(sphere (0 : E d) 1)
abbrev toE {d : ℕ} (x : Fin (d+1) → ℝ) : E d := WithLp.toLp 2 x
abbrev sigma (d : ℕ) : Measure (S d) := (volume : Measure (E d)).toSphere

lemma norm_toE_eq_sqrt {d : ℕ} (x : Fin (d+1) → ℝ) :
    ‖toE x‖ = Real.sqrt (∑ i, x i ^ 2) := by
  simp [EuclideanSpace.norm_eq, toE, Real.norm_eq_abs]

lemma norm_toE_eq_one_iff {d : ℕ} (x : Fin (d+1) → ℝ) :
    ‖toE x‖ = 1 ↔ ∑ i, x i ^ 2 = 1 := by
  rw [norm_toE_eq_sqrt, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num), one_pow]

def sphereIsoEquiv (T : E 2 ≃ₗᵢ[ℝ] E 2) : S 2 ≃ᵐ S 2 where
  toFun x := ⟨T x.val, mem_sphere_zero_iff_norm.mpr ((T.norm_map _).trans
    (mem_sphere_zero_iff_norm.mp x.property))⟩
  invFun x := ⟨T.symm x.val, mem_sphere_zero_iff_norm.mpr ((T.symm.norm_map _).trans
    (mem_sphere_zero_iff_norm.mp x.property))⟩
  left_inv _x := Subtype.ext (T.symm_apply_apply _)
  right_inv _x := Subtype.ext (T.apply_symm_apply _)
  measurable_toFun := (T.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (T.symm.continuous.measurable.comp measurable_subtype_coe).subtype_mk

lemma measurePreserving_sphereIsoEquiv_sigma (T : E 2 ≃ₗᵢ[ℝ] E 2) :
    MeasurePreserving (sphereIsoEquiv T) (sigma 2) (sigma 2) := by
  refine ⟨(sphereIsoEquiv T).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereIsoEquiv T).measurable hs,
    Measure.toSphere_apply' _ ((sphereIsoEquiv T).measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  have e : Ioo (0:ℝ) 1 • (Subtype.val '' (sphereIsoEquiv T ⁻¹' s)) =
      T ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨r,hr,T u.val,⟨sphereIsoEquiv T u,hu,rfl⟩,(T.map_smul r _).symm⟩
    · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,h⟩
      refine ⟨r,hr,T.symm u.val,⟨(sphereIsoEquiv T).symm u,?_,rfl⟩,?_⟩
      · simpa only [mem_preimage, MeasurableEquiv.apply_symm_apply] using hu
      · exact T.injective (by rw [map_smul, T.apply_symm_apply]; exact h)
  rw [e]
  exact T.measurePreserving.measure_preimage_emb T.toHomeomorph.measurableEmbedding _

/- Coordinates and rotation averaging adapted from the verified GeoCapCountVariance proof. -/
def dot (x y : S 2) : ℝ := inner ℝ x.val y.val

lemma dot_comm (x y : S 2) : dot x y = dot y x :=
  real_inner_comm _ _

lemma dot_cont (x : S 2) : Continuous (dot x) :=
  continuous_const.inner continuous_subtype_val

lemma dot_dist (x y : S 2) : dot x y = 1 - dist x y ^ 2 / 2 := by
  change inner ℝ x.val y.val = 1 - dist x.val y.val ^ 2 / 2
  rw [dist_eq_norm, norm_sub_sq_real, mem_sphere_zero_iff_norm.mp x.property,
    mem_sphere_zero_iff_norm.mp y.property]
  ring

lemma dot_range (x y : S 2) : dot x y ∈ Icc (-1:ℝ) 1 := by
  have h : dist x y ≤ 2 := by
    have ht := dist_triangle x.val (0:E 2) y.val
    rw [dist_zero_right,dist_zero_left,mem_sphere_zero_iff_norm.mp x.property,
      mem_sphere_zero_iff_norm.mp y.property] at ht
    exact ht.trans (by norm_num)
  rw [dot_dist]
  exact ⟨by nlinarith [dist_nonneg (x := x) (y := y)], by nlinarith [sq_nonneg (dist x y)]⟩

def north : S 2 := ⟨EuclideanSpace.single 2 1, by simp⟩

private def coordRaw (z t : ℝ) : E 2 :=
  toE ![Real.sqrt (1-z^2)*Real.cos t, Real.sqrt (1-z^2)*Real.sin t, z]

private theorem coord_sum (x : Fin (2 + 1) → ℝ) :
    (∑ i, (x i)^2) = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
  Fin.sum_univ_three (fun i : Fin 3 => (x i)^2)

private theorem coordRaw_mem (z t : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
    coordRaw z t ∈ Metric.sphere (0 : E 2) 1 := by
  rw [mem_sphere_zero_iff_norm, coordRaw, norm_toE_eq_one_iff]
  have h : 0 ≤ 1-z^2 := by nlinarith [hz.1, hz.2]
  rw [coord_sum]
  change (Real.sqrt (1 - z^2)*Real.cos t)^2 + (Real.sqrt (1 - z^2)*Real.sin t)^2 + z^2 = 1
  rw [mul_pow, mul_pow, Real.sq_sqrt h]
  linear_combination (1 - z ^ 2) * Real.sin_sq_add_cos_sq t

def point (z t : ℝ) : S 2 :=
  if hz : z ∈ Icc (-1 : ℝ) 1 then ⟨coordRaw z t, coordRaw_mem z t hz⟩ else north

theorem point_apply {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (t : ℝ) (i : Fin 3) :
    (point z t).1 i = if i.val = 0 then Real.sqrt (1-z^2)*Real.cos t
      else if i.val = 1 then Real.sqrt (1-z^2)*Real.sin t else z := by
  rw [point, dite_eq_left hz]
  fin_cases i <;> rfl

private def twist (t : ℝ) (x : E 2) : E 2 :=
  toE ![x 0 * Real.cos t - x 1 * Real.sin t, x 0 * Real.sin t + x 1 * Real.cos t, x 2]

theorem twist_norm (t : ℝ) (x : E 2) : ‖twist t x‖ = ‖x‖ := by
  change ‖twist t x‖ = ‖toE (d := 2) (WithLp.ofLp x)‖
  rw [twist, norm_toE_eq_sqrt, norm_toE_eq_sqrt]
  congr 1
  rw [coord_sum, coord_sum]
  change (x 0 * Real.cos t - x 1 * Real.sin t)^2 + (x 0 * Real.sin t + x 1 * Real.cos t)^2 +
    x 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq t

def twistIso (t : ℝ) : E 2 ≃ₗᵢ[ℝ] E 2 :=
  LinearIsometry.toLinearIsometryEquiv (R₁ := ℝ)
    { toFun := twist t
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp [twist, toE] <;> ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp [twist, toE] <;> ring
      norm_map' := twist_norm t } rfl

theorem twist_preserves (t : ℝ) :
    MeasurePreserving (sphereIsoEquiv (twistIso t)) (sigma 2) (sigma 2) :=
  measurePreserving_sphereIsoEquiv_sigma (twistIso t)

theorem measurable_twist : Measurable (fun x : S 2 × ℝ =>
    sphereIsoEquiv (twistIso x.2) x.1) := by
  have h : Continuous (fun x : S 2 × ℝ => twist x.2 x.1.1) := by
    unfold twist toE
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact h.measurable.subtype_mk

theorem twist_point (p : S 2) :
    ∃ θ : ℝ, ∀ t : ℝ, sphereIsoEquiv (twistIso t) p = point (p.1 2) (t + θ) := by
  have hs : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
    rw [← coord_sum (WithLp.ofLp p.1), ← norm_toE_eq_one_iff (d := 2)]
    exact mem_sphere_zero_iff_norm.mp p.2
  have hz : p.1 2 ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
  let c : ℂ := ⟨p.1 0, p.1 1⟩
  have hnorm : Real.sqrt (1 - p.1 2 ^ 2) = ‖c‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    dsimp [c]
    nlinarith
  have hc : ‖c‖ * Real.cos c.arg = p.1 0 := Complex.norm_mul_cos_arg c
  have hi : ‖c‖ * Real.sin c.arg = p.1 1 := Complex.norm_mul_sin_arg c
  refine ⟨c.arg, fun t => ?_⟩
  apply Subtype.ext
  change twist t p.1 = (point _ _).1
  apply PiLp.ext
  intro i
  rw [point_apply hz]
  fin_cases i
  · change p.1 0 * Real.cos t - p.1 1 * Real.sin t =
      Real.sqrt (1 - p.1 2 ^ 2) * Real.cos (t + c.arg)
    rw [hnorm, Real.cos_add]
    linear_combination -(Real.cos t)*hc + (Real.sin t)*hi
  · change p.1 0 * Real.sin t + p.1 1 * Real.cos t =
      Real.sqrt (1 - p.1 2 ^ 2) * Real.sin (t + c.arg)
    rw [hnorm, Real.sin_add]
    linear_combination -(Real.sin t)*hc - (Real.cos t)*hi
  · rfl

theorem dot_north (p : S 2) : dot north p = p.val 2 := by
  rw [dot_comm]
  simp [dot, north, EuclideanSpace.inner_single_right]

private theorem sphericalPeriod (f : S 2 → ℝ) (z : ℝ) :
    Function.Periodic (fun t => f (point z t)) (2 * Real.pi) := by
  intro t
  apply congrArg f
  by_cases hz : z ∈ Icc (-1 : ℝ) 1
  · apply Subtype.ext
    apply PiLp.ext
    intro i
    rw [point_apply hz, point_apply hz, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · simp [point, hz]

theorem twist_average (f : S 2 → ℝ) (p : S 2) :
    (∫ t in (0:ℝ)..(2*Real.pi), f (sphereIsoEquiv (twistIso t) p)) =
    (∫ t in (0:ℝ)..(2*Real.pi), f (point (dot north p) t)) := by
  obtain ⟨θ, h⟩ := twist_point p
  simp_rw [h, dot_north]
  rw [intervalIntegral.integral_comp_add_right (fun t => f (point (p.1 2) t)) θ]
  simpa only [zero_add, add_comm θ] using
    (sphericalPeriod f (p.1 2)).intervalIntegral_add_eq θ 0


abbrev Y := S 2
lemma dot_self (p : Y) : dot p p = 1 := by simp [dot_dist]
lemma transitive (x y : Y) : ∃ T : E 2 ≃ₗᵢ[ℝ] E 2, sphereIsoEquiv T x = y := by
  have h : ‖x.val‖ = ‖y.val‖ := by
    rw [mem_sphere_zero_iff_norm.mp x.property,mem_sphere_zero_iff_norm.mp y.property]
  exact ⟨(ℝ ∙ (x.val - y.val))ᗮ.reflection, Subtype.ext (Submodule.reflection_sub h)⟩

lemma polar (x : Y) : ∃ θ, x = point (dot north x) θ := by
  obtain ⟨θ,h⟩ := twist_point x
  refine ⟨θ, ?_⟩
  rw [dot_north, ← zero_add θ, ← h 0]
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · change x.val 0 = x.val 0 * Real.cos 0 - x.val 1 * Real.sin 0
    simp
  · change x.val 1 = x.val 0 * Real.sin 0 + x.val 1 * Real.cos 0
    simp
  · rfl

lemma dot_points {z w : ℝ} (hz : z ∈ Set.Icc (-1:ℝ) 1) (hw : w ∈ Set.Icc (-1:ℝ) 1)
    (a b : ℝ) : dot (point z a) (point w b) =
      z*w + Real.sqrt (1-z^2)*Real.sqrt (1-w^2)*Real.cos (b-a) := by
  rw [dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [point_apply hz, point_apply hw, Real.cos_sub]
  ring

variable {P : ℕ → ℝ → ℝ}

abbrev Raw := Fin 3 → ℝ
def plain (x : Y) : Raw := fun i => x.val i
lemma plain_dot (x y : Y) : (∑ i, plain x i * plain y i) = dot x y := by
  rw [dot_comm, dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp [plain]


def μ : Measure Y := ((sigma 2) univ)⁻¹ • sigma 2

instance : IsProbabilityMeasure μ where
  measure_univ := by
    have h : sigma 2 ≠ 0 := Measure.toSphere_ne_zero _
    rw [μ, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel
      (mt Measure.measure_univ_eq_zero.mp h) (measure_ne_top _ _)]

lemma invariant (T : E 2 ≃ₗᵢ[ℝ] E 2) : MeasurePreserving (sphereIsoEquiv T) μ μ :=
  (measurePreserving_sphereIsoEquiv_sigma T).smul_measure _

lemma ci {G : Type*} [NormedAddCommGroup G] {f : Y → G} (h : Continuous f) :
    Integrable f μ := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma oddMoment (u v : E 2) (h : inner ℝ u v = 0) (k : ℕ) :
    (∫ p : Y, inner ℝ u p.val ^ k * inner ℝ v p.val ∂μ) = 0 := by
  let T := (ℝ ∙ u).reflection
  have hu : T u = u := Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self u)
  have hv : T v = -v := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h)
  have he (p : Y) : inner ℝ u (sphereIsoEquiv T p).val ^ k *
      inner ℝ v (sphereIsoEquiv T p).val = -(inner ℝ u p.val ^ k * inner ℝ v p.val) := by
    have h₁ := T.inner_map_map u p.val
    have h₂ := T.inner_map_map v p.val
    rw [hu] at h₁
    rw [hv, inner_neg_left] at h₂
    change inner ℝ u (T p.val) ^ k * inner ℝ v (T p.val) = _
    rw [h₁, show inner ℝ v (T p.val) = -inner ℝ v p.val by linarith, mul_neg]
  have e := (invariant T).integral_comp' (fun p => inner ℝ u p.val ^ k * inner ℝ v p.val)
  simp_rw [he, integral_neg] at e
  linarith

def axis (i : Fin 3) : E 2 := EuclideanSpace.single i 1

lemma ax_inner (i : Fin 3) (p : E 2) : inner ℝ (axis i) p = p i := by
  simp [axis, EuclideanSpace.inner_single_left]

lemma perturb (i : Fin 3) (hi : i ≠ 2) (k : ℕ) (t : ℝ) :
    (∫ p : Y, (p.val 2 + t * p.val i)^k * (p.val i - t * p.val 2) ∂μ) = 0 := by
  have h : inner ℝ (axis 2 + t • axis i) (axis i - t • axis 2) = 0 := by
    rw [inner_add_left, real_inner_smul_left, ax_inner, ax_inner]
    simp [axis, hi, Ne.symm hi]
  have e := oddMoment _ _ h k
  simp_rw [inner_add_left, inner_sub_left, real_inner_smul_left, ax_inner] at e
  exact e

lemma coordC (i : Fin 3) : Continuous fun p : Y => p.val i := by fun_prop

lemma diffMoment (i : Fin 3) (hi : i ≠ 2) (k : ℕ) :
    (∫ p : Y, ((k:ℝ)+1) * p.val 2 ^ k * p.val i ^ 2 - p.val 2 ^ (k+2) ∂μ) = 0 := by
  let f (t : ℝ) (p : Y) := (p.val 2 + t * p.val i)^(k+1) * (p.val i - t * p.val 2)
  let g (t : ℝ) (p : Y) := ((k:ℝ)+1) * (p.val 2 + t * p.val i)^k * p.val i *
    (p.val i - t * p.val 2) - (p.val 2 + t * p.val i)^(k+1) * p.val 2
  have hd (p : Y) (t : ℝ) : HasDerivAt (fun r => f r p) (g t p) t := by
    have a := ((hasDerivAt_id' t).mul_const (p.val i)).const_add (p.val 2)
    have b := ((hasDerivAt_id' t).mul_const (p.val 2)).const_sub (p.val i)
    convert (a.pow (k+1)).mul b using 1
    simp [g]
    ring
  have cg : Continuous (Function.uncurry g) := by unfold g Function.uncurry; fun_prop
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1) |>.prod
    (isCompact_univ (X := Y))).exists_bound_of_continuousOn cg.continuousOn
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := f) (F' := g)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1))
    (.of_forall fun t => (show Continuous (f t) by unfold f; fun_prop).aestronglyMeasurable)
    (ci (by unfold f; fun_prop))
    (show Continuous (g 0) by unfold g; fun_prop).aestronglyMeasurable
    (.of_forall fun p t ht => hM (t,p) ⟨ht,mem_univ _⟩)
    (integrable_const M) (.of_forall fun p t _ => hd p t)).2
  have he : (fun t => ∫ p, f t p ∂μ) = (fun _ => 0) := funext (perturb i hi (k+1))
  rw [he] at H
  refine Eq.trans ?_ (H.unique (hasDerivAt_const _ _))
  apply integral_congr_ae
  exact .of_forall fun p => by simp [g]; ring

lemma moment_step (k : ℕ) :
    ((k:ℝ)+3) * (∫ p : Y, p.val 2 ^ (k+2) ∂μ) =
    ((k:ℝ)+1) * (∫ p : Y, p.val 2 ^ k ∂μ) := by
  let f (i : Fin 3) (p : Y) := ((k:ℝ)+1) * p.val 2 ^ k * p.val i ^ 2 - p.val 2 ^ (k+2)
  have hf (i) : Integrable (f i) μ := ci (by unfold f; fun_prop)
  have e (p : Y) : f 0 p + f 1 p =
      ((k:ℝ)+1) * p.val 2 ^ k - ((k:ℝ)+3) * p.val 2 ^ (k+2) := by
    have h : p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2 = 1 := by
      rw [← coord_sum (WithLp.ofLp p.val), ← norm_toE_eq_one_iff (d := 2)]
      exact mem_sphere_zero_iff_norm.mp p.2
    unfold f
    linear_combination ((k:ℝ)+1) * p.val 2 ^ k * h
  have H := integral_add (hf 0) (hf 1)
  simp_rw [e] at H
  rw [integral_sub (ci (by fun_prop)) (ci (by fun_prop)), integral_const_mul, integral_const_mul,
    show (∫ p, f 0 p ∂μ) = 0 from diffMoment 0 (by decide) k,
    show (∫ p, f 1 p ∂μ) = 0 from diffMoment 1 (by decide) k] at H
  linarith

lemma moment (k : ℕ) :
    (∫ p, dot north p ^ k ∂μ) = (∫ z in (-1:ℝ)..1, z^k)/2 := by
  simp_rw [dot_north, integral_pow]
  induction k using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    have e := oddMoment 0 (axis 2) (by simp) 0
    norm_num [ax_inner] at e ⊢
    exact e
  | more k ih _ =>
    apply mul_left_cancel₀ (by positivity : (k:ℝ)+3 ≠ 0)
    rw [moment_step, ih, show k + 2 + 1 = k + 1 + 2 by omega, pow_add (-1:ℝ) (k+1) 2]
    push_cast
    field_simp
    ring

lemma radial_poly (p : Polynomial ℝ) :
    (∫ y, p.eval (dot north y) ∂μ) = (∫ z in (-1:ℝ)..1, p.eval z)/2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add]
    rw [integral_add (ci (f := fun y => p.eval (dot north y)) (p.continuous.comp (dot_cont north))) (ci (f := fun y => q.eval (dot north y)) (q.continuous.comp (dot_cont north))),
      intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
        (q.continuous.intervalIntegrable _ _), hp, hq, add_div]
  | monomial n a =>
    simp_rw [Polynomial.eval_monomial, integral_const_mul, intervalIntegral.integral_const_mul,
      moment, mul_div_assoc]

lemma dot_iso (T : E 2 ≃ₗᵢ[ℝ] E 2) (x y : Y) :
    dot (sphereIsoEquiv T x) (sphereIsoEquiv T y) = dot x y :=
  T.inner_map_map _ _

lemma radial (x : Y) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1:ℝ) 1)) :
    (∫ y, f (dot x y) ∂μ) = (∫ z in (-1:ℝ)..1, f z)/2 := by
  obtain ⟨T,rfl⟩ := transitive north x
  rw [← (invariant T).integral_comp' (fun y => f (dot (sphereIsoEquiv T north) y))]
  simp_rw [dot_iso]
  have H : Continuous (fun y => f (dot north y)) :=
    hf.comp_continuous (dot_cont north) (dot_range _)
  have hF := hf.intervalIntegrable_of_Icc (μ := volume) (by norm_num : (-1:ℝ) ≤ 1)
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn _ _ f hf (ε/2) (by positivity)
  have a := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => p.eval (dot north y) -
    f (dot north y)) (C := ε/2) (.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact (hp _ (dot_range _ _)).le)
  rw [integral_sub (ci (f := fun y => p.eval (dot north y)) (p.continuous.comp (dot_cont north))) (ci H), Real.norm_eq_abs,
    radial_poly, probReal_univ] at a
  have b := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun z => p.eval z - f z) (a := (-1:ℝ)) (b := 1) (C := ε/2)
    (fun z hz => by
      rw [Real.norm_eq_abs]
      exact (hp _ (by rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
                      exact Ioc_subset_Icc_self hz)).le)
  rw [intervalIntegral.integral_sub (p.continuous.intervalIntegrable _ _) hF,
    Real.norm_eq_abs] at b
  norm_num at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith

lemma dot_map (x : Y) : μ.map (dot x) = ENNReal.ofReal (1/2) •
    (volume.restrict (Icc (-1:ℝ) 1)) := by
  let _ : IsFiniteMeasure (ENNReal.ofReal (1/2) • (volume.restrict (Icc (-1:ℝ) 1))) := by
    constructor
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hf : Continuous (fun z => f z) := f.continuous
  rw [integral_map (dot_cont x).measurable.aemeasurable hf.aestronglyMeasurable,
    radial _ hf.continuousOn, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc]
  ring

lemma band_eq (z : Y) (a b : ℝ) :
    μ.real {y | dot z y ∈ Icc a b} = max (min b 1 - max a (-1)) 0 / 2 := by
  change (μ (dot z ⁻¹' Icc a b)).toReal = _
  rw [← Measure.map_apply (dot_cont _).measurable measurableSet_Icc, dot_map, smul_apply,
    smul_eq_mul, Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc,
    Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal']
  ring

lemma band_measure (z : Y) {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    μ.real {y | dot z y ∈ Icc a b} = (b-a)/2 := by
  rw [band_eq, min_eq_left hb, max_eq_left ha, max_eq_left (sub_nonneg.mpr hab)]

lemma band_le (z : Y) (a b : ℝ) (hab : a ≤ b) :
    μ.real {y | dot z y ∈ Icc a b} ≤ (b-a)/2 := by
  rw [band_eq]
  gcongr
  exact max_le (sub_le_sub (min_le_left _ _) (le_max_left _ _)) (sub_nonneg.mpr hab)

lemma ball_eq (x : Y) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall x r = {y | dot x y ∈ Icc (1-r^2/2) 1} := by
  ext y
  rw [mem_closedBall, dist_comm, mem_ofPred_eq, mem_Icc, and_iff_left (dot_range _ _).2, dot_dist]
  constructor <;> intro h <;> nlinarith [dist_nonneg (x := x) (y := y)]

lemma ball_measure (x : Y) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2) :
    μ.real (Metric.closedBall x r) = r^2/4 := by
  rw [ball_eq _ hr, band_measure _ (by nlinarith) le_rfl (by nlinarith [sq_nonneg r])]
  ring

instance : NullSingletonClass μ where
  measure_singleton x := by
    have h := ball_measure x (le_refl 0) (by norm_num)
    rw [closedBall_zero, measureReal_def, zero_pow (by decide : 2 ≠ 0), zero_div,
      ENNReal.toReal_eq_zero_iff] at h
    exact h.resolve_right (measure_ne_top _ _)
open scoped ComplexConjugate

def amp {n : ℕ} (x : Fin n → Y) (y : Y) := ∏ i, dist y (x i)
def beta {n : ℕ} (x : Fin n → Y) := (∫ y, amp x y ^ 4 ∂μ) / (∫ y, amp x y ^ 2 ∂μ)^2
def Good (n : ℕ) (x : Fin n → Y) := ∀ y : Fin n → Y, beta x ≤ beta y
def BddM (f : Y → ℂ) := Measurable f ∧ ∃ M : ℝ, ∀ y, ‖f y‖ ≤ M
structure State (n : ℕ) (p : Y → ℂ) (K : Y → Y → ℂ) : Prop where
  bp : BddM p
  cp : Continuous fun x => ‖p x‖
  mkK : Measurable (Function.uncurry K)
  sym : ∀ x y, K y x = conj (K x y)
  nk : ∀ x y, ‖K x y‖ ^ 2 = ((n:ℝ)+1)^2 * ((1+dot x y)/2)^n
  rep : ∀ x, (∫ y, K x y * p y ∂μ) = p x
  first : ∀ x, (∫ y, K x y * p y * (‖p y‖ : ℂ)^2 ∂μ) = p x
  second : ∀ x, (∫ y, ‖K x y‖^2 ∂μ) ≤ 2 * ∫ y, ‖K x y‖^2 * ‖p y‖^2 ∂μ
def U {n : ℕ} (a : Fin n → ℝ) (c w : ℝ) := Real.log c + ∑ i, (1/2:ℝ)*Real.log (max ((1+w)*(1-a i)) ((1-w)*(1+a i)))

lemma amp_cont {n : ℕ} (x : Fin n → Y) : Continuous (amp x) := by
  unfold amp
  fun_prop

lemma point_meas : Measurable (Function.uncurry point) := by
  have h : Measurable (fun x : ℝ × ℝ => (point x.1 x.2).val) := by
    have e : (fun x : ℝ × ℝ => (point x.1 x.2).val) =
        (fun x => if x.1 ∈ Icc (-1:ℝ) 1 then coordRaw x.1 x.2 else north.val) := by
      ext x i
      by_cases hx : x.1 ∈ Icc (-1:ℝ) 1 <;> simp [point, hx]
    rw [e]
    apply Measurable.ite (measurableSet_Icc.preimage measurable_fst) _ measurable_const
    apply Continuous.measurable
    unfold coordRaw toE
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact h.subtype_mk

lemma polar_int {F : Y → ℝ} (hm : Measurable F) (hf : Integrable F μ) :
    (∫ y, F y ∂μ) = (∫ z in (-1:ℝ)..1, ∫ t in (0:ℝ)..(2*Real.pi), F (point z t))/(4*Real.pi) := by
  let J := Ioc (0:ℝ) (2*Real.pi)
  let G (p : Y) (t : ℝ) := F (sphereIsoEquiv (twistIso t) p)
  have hmG : Measurable (Function.uncurry G) := hm.comp measurable_twist
  have hG : Integrable (Function.uncurry G) (μ.prod (volume.restrict J)) := by
    apply (integrable_prod_iff' hmG.aestronglyMeasurable).mpr
    refine ⟨.of_forall fun t => ((invariant (twistIso t)).integrable_comp
      hf.aestronglyMeasurable).mpr hf, ?_⟩
    have e (t : ℝ) : (∫ p, ‖G p t‖ ∂μ) = ∫ p, ‖F p‖ ∂μ :=
      (invariant (twistIso t)).integral_comp' (fun p => ‖F p‖)
    simp only [Function.uncurry_apply_pair, e]
    exact integrable_const _
  let g (z : ℝ) := ∫ t in J, F (point z t)
  have mg : Measurable g := (hm.comp point_meas).stronglyMeasurable.integral_prod_right'.measurable
  have ep (p : Y) : (∫ t in J, G p t) = g (dot north p) := by
    simpa only [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
      using twist_average F p
  have et (t : ℝ) : (∫ p, G p t ∂μ) = ∫ p, F p ∂μ := (invariant (twistIso t)).integral_comp' _
  have e := integral_integral_swap hG
  simp_rw [ep, et] at e
  rw [← integral_map (dot_cont _).measurable.aemeasurable mg.aestronglyMeasurable, dot_map,
    integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, setIntegral_const, smul_eq_mul, show volume.real J = 2*Real.pi by
      simp [J, Real.volume_real_Ioc, Real.pi_pos.le]] at e
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  change _ = (∫ z in Ioc (-1:ℝ) 1, g z) / _
  apply (eq_div_iff (by positivity : 4*Real.pi ≠ 0)).mpr
  linarith

end LC
end

noncomputable section

namespace LC
open MeasureTheory Set Metric
open scoped ComplexConjugate Real

def lin (u v : ℂ × ℂ) : ℂ := u.1 * v.2 - u.2 * v.1

def hopf (u : ℂ × ℂ) : Raw :=
  ![2 * (u.1 * conj u.2).re, 2 * (u.1 * conj u.2).im, ‖u.1‖^2 - ‖u.2‖^2]

private def radius (x : Y) := Real.sqrt ((1 + x.val 2) / 2)

/-- The first spinor component is nonnegative real away from the south pole. -/
def lift (x : Y) : ℂ × ℂ :=
  if x.val 2 = -1 then (0,1)
  else ((radius x : ℂ), ((x.val 0 / (2 * radius x) : ℝ) : ℂ) -
    ((x.val 1 / (2 * radius x) : ℝ) : ℂ) * Complex.I)

lemma lift_meas : Measurable lift := by
  have hc (i : Fin 3) : Continuous (fun x : Y => x.val i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_subtype_val
  have hr : Continuous radius := by
    unfold radius
    exact ((continuous_const.add (hc 2)).div_const _).sqrt
  unfold lift
  refine Measurable.ite (measurableSet_eq_fun (hc 2).measurable measurable_const)
    measurable_const ?_
  have hm (i : Fin 3) : Measurable (fun x : Y => ((x.val i / (2 * radius x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((hc i).measurable.div
      (measurable_const.mul hr.measurable))
  exact (Complex.continuous_ofReal.measurable.comp hr.measurable).prodMk
    ((hm 0).sub ((hm 1).mul measurable_const))

private lemma unit_coord (x : Y) : x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 = 1 := by
  have he := plain_dot x x
  rw [Fin.sum_univ_three, dot_self] at he
  simpa only [plain, sq] using he

private lemma pair_eq (a b : ℝ) : (a:ℂ) - (b:ℂ) * Complex.I = ⟨a,-b⟩ := by
  apply Complex.ext <;> simp

private lemma lift_pair (x : Y) :
    ‖(lift x).1‖^2 + ‖(lift x).2‖^2 = 1 ∧ hopf (lift x) = plain x := by
  have h := unit_coord x
  by_cases hx : x.val 2 = -1
  · have hx0 : x.val 0 = 0 := by nlinarith [sq_nonneg (x.val 1)]
    have hx1 : x.val 1 = 0 := by nlinarith [sq_nonneg (x.val 0)]
    rw [lift, ite_eq_left hx]
    refine ⟨by simp, ?_⟩
    funext i
    fin_cases i <;> simp [hopf, plain, hx0, hx1, hx]
  have hz := (dot_range north x).1
  rw [dot_north] at hz
  have ht : 0 < (1 + x.val 2) / 2 := by
    have := lt_of_le_of_ne hz (Ne.symm hx)
    linarith
  have hr : 0 < radius x := Real.sqrt_pos.mpr ht
  have hs : radius x ^ 2 = (1 + x.val 2) / 2 := Real.sq_sqrt ht.le
  have hb : (x.val 0 / (2 * radius x))^2 + (x.val 1 / (2 * radius x))^2 =
      (1 - x.val 2) / 2 := by
    rw [div_pow, div_pow, ← add_div, div_eq_iff (by positivity : (2 * radius x)^2 ≠ 0),
      mul_pow, hs]
    linarith
  have h₁ : ‖(lift x).1‖^2 = (1 + x.val 2) / 2 := by
    rw [lift, ite_eq_right hx]
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hs
  have h₂ : ‖(lift x).2‖^2 = (1 - x.val 2) / 2 := by
    rw [lift, ite_eq_right hx, pair_eq]
    simp only [Complex.sq_norm, Complex.normSq_apply]
    linarith
  refine ⟨by rw [h₁, h₂]; ring, ?_⟩
  funext i
  fin_cases i
  · change 2 * ((lift x).1 * conj (lift x).2).re = x.val 0
    rw [lift, ite_eq_right hx, pair_eq]
    simp
    field_simp
  · change 2 * ((lift x).1 * conj (lift x).2).im = x.val 1
    rw [lift, ite_eq_right hx, pair_eq]
    simp
    field_simp
  · change ‖(lift x).1‖^2 - ‖(lift x).2‖^2 = x.val 2
    rw [h₁,h₂]
    ring

lemma unit_lift (x : Y) : ‖(lift x).1‖^2 + ‖(lift x).2‖^2 = 1 := (lift_pair x).1

lemma hopf_lift (x : Y) : hopf (lift x) = plain x := (lift_pair x).2

private lemma hopf_norm (v : ℂ × ℂ) (hv : ‖v.1‖^2 + ‖v.2‖^2 = 1) :
    ∑ i, hopf v i ^ 2 = 1 := by
  rw [Fin.sum_univ_three]
  change (2 * (v.1 * conj v.2).re)^2 + (2 * (v.1 * conj v.2).im)^2 +
    (‖v.1‖^2 - ‖v.2‖^2)^2 = 1
  calc
    _ = (‖v.1‖^2 + ‖v.2‖^2)^2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      ring
    _ = 1 := by rw [hv, one_pow]

private lemma hopf_lin (u v : ℂ × ℂ) :
    (∑ i, hopf u i * hopf v i) + 2 * ‖lin u v‖^2 =
      (‖u.1‖^2 + ‖u.2‖^2) * (‖v.1‖^2 + ‖v.2‖^2) := by
  rw [Fin.sum_univ_three]
  simp [hopf, lin, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma lin_aux (x y : Y) (v : ℂ × ℂ) (hv : ‖v.1‖^2 + ‖v.2‖^2 = 1)
    (he : hopf v = plain y) : ‖lin (lift x) v‖ = dist x y / 2 := by
  have h := hopf_lin (lift x) v
  rw [hopf_lift, he, plain_dot, unit_lift, hv, dot_dist] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  linarith

lemma lin_dist (x y : Y) : ‖lin (lift x) (lift y)‖ = dist x y / 2 :=
  lin_aux x y (lift y) (unit_lift y) (hopf_lift y)

lemma lin_exists (v : ℂ × ℂ) (hv : ‖v.1‖^2 + ‖v.2‖^2 = 1) :
    ∃ y : Y, ∀ x : Y, ‖lin (lift x) v‖ = dist x y / 2 := by
  have hm : toE (d := 2) (hopf v) ∈ Metric.sphere (0 : E 2) 1 :=
    mem_sphere_zero_iff_norm.mpr ((norm_toE_eq_one_iff _).mpr (hopf_norm v hv))
  exact ⟨⟨_, hm⟩, fun x => lin_aux x ⟨_, hm⟩ v hv rfl⟩

private lemma lin_sum (u v : ℂ × ℂ) :
    ‖u.1 * conj v.1 + u.2 * conj v.2‖^2 + ‖lin u v‖^2 =
      (‖u.1‖^2 + ‖u.2‖^2) * (‖v.1‖^2 + ‖v.2‖^2) := by
  simp only [lin, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im]
  ring

lemma dot_lift (x y : Y) :
    ‖(lift x).1 * conj (lift y).1 + (lift x).2 * conj (lift y).2‖ ^ 2 =
      (1 + dot x y)/2 := by
  have h := lin_sum (lift x) (lift y)
  rw [unit_lift, unit_lift, lin_dist] at h
  rw [dot_dist]
  linarith

end LC
end

noncomputable section
namespace LC
open MeasureTheory
open scoped ComplexConjugate

namespace Frame

variable {n : ℕ}
abbrev Ix (n : ℕ) := Fin (n+1)

def gram (f : Ix n → Y → ℂ) (i j : Ix n) := ∫ y, f i y * conj (f j y) ∂μ

lemma pair {f : Ix n → Y → ℂ} (h : ∀ i, BddM (f i)) (i j : Ix n) :
    Integrable (fun y => f i y * conj (f j y)) μ := by
  obtain ⟨a,A,ha⟩ := h i
  obtain ⟨b,B,hb⟩ := h j
  apply Integrable.of_bound (a.mul (continuous_star.measurable.comp b)).aestronglyMeasurable (A*B)
  exact .of_forall fun y => by
    change ‖f i y * conj (f j y)‖ ≤ _
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (ha _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (ha y))

lemma gram_conj (f : Ix n → Y → ℂ) (i j : Ix n) :
    conj (gram f i j) = gram f j i := by
  unfold gram
  rw [← integral_conj]
  simp_rw [map_mul, starRingEnd_self_apply, mul_comm (conj _)]

lemma trace {f : Ix n → Y → ℂ} (h : ∀ i, BddM (f i)) (K : Y → Y → ℂ)
    (hk : ∀ x y, K x y = ∑ i, f i x * conj (f i y))
    (hd : ∀ x, K x x = (n:ℂ)+1) : ∑ i, gram f i i = (n:ℂ)+1 := by
  unfold gram
  rw [← integral_finsetSum _ (fun i _ => pair h i i)]
  simp_rw [← hk, hd, integral_const, probReal_univ, one_smul]

lemma expand {f : Ix n → Y → ℂ} (K : Y → Y → ℂ)
    (hk : ∀ x y, K x y = ∑ i, f i x * conj (f i y)) (x y : Y) :
    K x y * K y x = ∑ i, ∑ j, f i x * conj (f j x) * (f j y * conj (f i y)) := by
  rw [hk, hk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma rows {f : Ix n → Y → ℂ} (h : ∀ i, BddM (f i)) (K : Y → Y → ℂ)
    (hk : ∀ x y, K x y = ∑ i, f i x * conj (f i y))
    (hs : ∀ x, (∫ y, K x y * K y x ∂μ) = (n:ℂ)+1) (x : Y) :
    ∑ i, ∑ j, f i x * conj (f j x) * gram f j i = (n:ℂ)+1 := by
  rw [← hs x]
  simp_rw [expand K hk, gram, ← integral_const_mul]
  have hint (i j : Ix n) := (pair h j i).const_mul (f i x * conj (f j x))
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ (fun j _ => hint i j)).symm

lemma trace_sq {f : Ix n → Y → ℂ} (h : ∀ i, BddM (f i)) (K : Y → Y → ℂ)
    (hk : ∀ x y, K x y = ∑ i, f i x * conj (f i y))
    (hs : ∀ x, (∫ y, K x y * K y x ∂μ) = (n:ℂ)+1) :
    ∑ i, ∑ j, gram f i j * gram f j i = (n:ℂ)+1 := by
  have e := congrArg (fun g : Y → ℂ => ∫ x, g x ∂μ) (funext (rows h K hk hs))
  have hint (i j : Ix n) := (pair h i j).mul_const (gram f j i)
  change (∫ x, ∑ i, ∑ j, f i x * conj (f j x) * gram f j i ∂μ) = (∫ _ : Y, (n:ℂ)+1 ∂μ) at e
  rw [integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))] at e
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  exact Finset.sum_congr rfl fun j _ => (integral_mul_const _ _).symm

lemma ortho {f : Ix n → Y → ℂ} (h : ∀ i, BddM (f i)) (K : Y → Y → ℂ)
    (hk : ∀ x y, K x y = ∑ i, f i x * conj (f i y))
    (hd : ∀ x, K x x = (n:ℂ)+1)
    (hs : ∀ x, (∫ y, K x y * K y x ∂μ) = (n:ℂ)+1) (i j : Ix n) :
    gram f i j = if i = j then 1 else 0 := by
  let d (a b : Ix n) : ℂ := gram f a b - if a = b then 1 else 0
  have eq (a b : Ix n) : d a b * conj (d a b) =
      gram f a b * gram f b a + if a = b then (1-2*gram f a a) else 0 := by
    by_cases e : a = b
    · subst b
      simp [d, gram_conj]
      ring
    simp [d, e, gram_conj]
  have total : ∑ a, ∑ b, d a b * conj (d a b) = 0 := by
    simp_rw [eq, Finset.sum_add_distrib]
    rw [trace_sq h K hk hs]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_sub_distrib,
      ← Finset.mul_sum, trace h K hk hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hn : ∑ a, ∑ b, ‖d a b‖^2 = 0 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      using total
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg
    (fun b _ => sq_nonneg ‖d a b‖))).mp hn i (Finset.mem_univ _)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg ‖d i b‖)).mp hh j
    (Finset.mem_univ _)
  exact sub_eq_zero.mp (show d i j = 0 from norm_eq_zero.mp (sq_eq_zero_iff.mp hj))

end Frame
end LC
end

noncomputable section
namespace LC
open MeasureTheory Set
open scoped ComplexConjugate

def wave {n : ℕ} (x : Fin n → Y) (y : Y) := ∏ i, lin (lift y) (lift (x i))
def ker (n : ℕ) (x y : Y) :=
  ((n:ℂ)+1) * ((lift x).1 * conj (lift y).1 + (lift x).2 * conj (lift y).2)^n

lemma wave_norm {n : ℕ} (x : Fin n → Y) (y : Y) : ‖wave x y‖ = amp x y / 2^n := by
  simp only [wave, norm_prod, lin_dist, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, amp]

lemma wave_bdd {n : ℕ} (x : Fin n → Y) : BddM (wave x) := by
  constructor
  · unfold wave lin
    exact Finset.measurable_prod _ fun i _ =>
      (lift_meas.fst.mul measurable_const).sub (lift_meas.snd.mul measurable_const)
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((amp_cont x).div_const ((2:ℝ)^n)).continuousOn
  refine ⟨M,fun y => ?_⟩
  rw [wave_norm]
  exact (le_abs_self _).trans (hM y (mem_univ y))

lemma ker_meas (n : ℕ) : Measurable (Function.uncurry (ker n)) := by
  unfold Function.uncurry ker
  have h : Measurable (fun a : Y × Y => lift a.1) := lift_meas.comp measurable_fst
  have k : Measurable (fun a : Y × Y => lift a.2) := lift_meas.comp measurable_snd
  exact measurable_const.mul (((h.fst.mul (continuous_star.measurable.comp k.fst)).add
    (h.snd.mul (continuous_star.measurable.comp k.snd))).pow_const n)

lemma ker_sym (n : ℕ) (x y : Y) : ker n y x = conj (ker n x y) := by
  simp [ker, mul_comm]

lemma ker_norm (n : ℕ) (x y : Y) : ‖ker n x y‖^2 = ((n:ℝ)+1)^2 * ((1+dot x y)/2)^n := by
  have e : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    exact_mod_cast Complex.norm_natCast (n+1)
  rw [ker, norm_mul, norm_pow, e, mul_pow, ← pow_mul, mul_comm n, pow_mul, dot_lift]

lemma ker_meas_x (n : ℕ) (x : Y) : Measurable (ker n x) := by
  have hpair : Measurable (fun y : Y => (x,y)) := measurable_const.prodMk measurable_id
  have h := (ker_meas n).comp hpair
  simp only [Function.comp_def, Function.uncurry_apply_pair] at h
  exact h

lemma ker_bound (n : ℕ) (x y : Y) : ‖ker n x y‖ ≤ (n:ℝ)+1 := by
  have h := dot_range x y
  have le : ((1+dot x y)/2)^n ≤ 1 :=
    pow_le_one₀ (by linarith only [h.1]) (by linarith only [h.2])
  have e := mul_le_of_le_one_right (sq_nonneg ((n:ℝ)+1)) le
  rw [← ker_norm] at e
  exact le_of_sq_le_sq e (by positivity)

lemma ker_bdd (n : ℕ) (x : Y) : BddM (ker n x) :=
  ⟨ker_meas_x n x, (n:ℝ)+1, ker_bound n x⟩

lemma ker_diag (n : ℕ) (x : Y) : ker n x x = (n:ℂ)+1 := by
  have e := congrArg Complex.ofReal (unit_lift x)
  simp only [Complex.ofReal_add, Complex.ofReal_one] at e
  simp only [ker, Complex.mul_conj, Complex.normSq_eq_norm_sq, e, one_pow, mul_one]

lemma ker_mass (n : ℕ) (x : Y) : (∫ y, ker n x y * ker n y x ∂μ) = (n:ℂ)+1 := by
  simp_rw [ker_sym n x, Complex.mul_conj, Complex.normSq_eq_norm_sq, ker_norm]
  rw [integral_complex_ofReal]
  suffices (∫ y, ((n:ℝ)+1)^2 * ((1+dot x y)/2)^n ∂μ) = (n:ℝ)+1 by
    rw [this]
    push_cast
    rfl
  let f := fun z : ℝ => ((n:ℝ)+1)^2 * ((1+z)/2)^n
  have hf : Continuous f := by unfold f; fun_prop
  change (∫ y, f (dot x y) ∂μ) = _
  rw [radial x hf.continuousOn]
  let F := fun z : ℝ => 2 * ((n:ℝ)+1) * ((1+z)/2)^(n+1)
  have hd (z : ℝ) (_ : z ∈ Set.uIcc (-1:ℝ) 1) : HasDerivAt F (f z) z := by
    have d := ((((hasDerivAt_id' z).const_add 1).div_const 2).pow (n+1)).const_mul
      (2 * ((n:ℝ)+1))
    unfold F f
    convert d using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf.intervalIntegrable _ _)]
  norm_num [F]

namespace Frame

variable {n : ℕ}

def scale (i : Ix n) : ℝ := Real.sqrt (((n:ℝ)+1)*Nat.choose n i.val)
def mon (i : Ix n) (y : Y) := (scale i : ℂ) * (lift y).1 ^ i.val * (lift y).2 ^ (n-i.val)

lemma scale_pos (i : Ix n) : 0 < scale i := by
  have : 0 < Nat.choose n i.val := Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
  unfold scale
  positivity

lemma mon_bdd (i : Ix n) : BddM (mon i) := by
  refine ⟨(measurable_const.mul (lift_meas.fst.pow_const _)).mul
    (lift_meas.snd.pow_const _), scale i, fun y => ?_⟩
  rw [mon, norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (scale_pos i)]
  have he := unit_lift y
  have ha : ‖(lift y).1‖ ≤ 1 := by nlinarith [sq_nonneg ‖(lift y).2‖]
  have hb : ‖(lift y).2‖ ≤ 1 := by nlinarith [sq_nonneg ‖(lift y).1‖]
  have hp := scale_pos i
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hb)).trans
    (mul_le_of_le_one_right hp.le (pow_le_one₀ (norm_nonneg _) ha))

lemma ker_expand (n : ℕ) (x y : Y) :
    ker n x y = ∑ i : Ix n, mon i x * conj (mon i y) := by
  rw [ker, add_pow, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (scale i : ℂ)^2 = ((n:ℂ)+1)*Nat.choose n i.val := by
    unfold scale
    exact_mod_cast Real.sq_sqrt (show 0 ≤ ((n:ℝ)+1)*Nat.choose n i.val by positivity)
  simp only [mon, map_mul, map_pow, Complex.conj_ofReal, mul_pow]
  linear_combination -((lift x).1^i.val * conj (lift y).1^i.val *
    (lift x).2^(n-i.val) * conj (lift y).2^(n-i.val)) * e

lemma mon_int (i : Ix n) (z : Y) : Integrable (fun y => ker n z y * mon i y) μ := by
  obtain ⟨a,A,ha⟩ := ker_bdd n z
  obtain ⟨b,B,hb⟩ := mon_bdd i
  refine Integrable.of_bound (a.mul b).aestronglyMeasurable (A*B) (.of_forall fun y => ?_)
  change ‖ker n z y * mon i y‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (ha _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (ha y))

lemma mon_rep (i : Ix n) (z : Y) : (∫ y, ker n z y * mon i y ∂μ) = mon i z := by
  have e (y : Y) : ker n z y * mon i y =
      ∑ j : Ix n, mon j z * (mon i y * conj (mon j y)) := by
    rw [ker_expand, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun j _ => (pair mon_bdd i j).const_mul (mon j z))]
  have o := ortho mon_bdd (ker n) (ker_expand n) (ker_diag n) (ker_mass n)
  unfold gram at o
  simp_rw [integral_const_mul, o]
  simp

end Frame

open LC.Frame

lemma wave_decomp {n : ℕ} (x : Fin n → Y) :
    ∃ (a : Finset (Fin n) → ℂ) (j : Finset (Fin n) → Ix n),
      ∀ y, wave x y = ∑ s, a s * mon (j s) y := by
  let j : Finset (Fin n) → Ix n := fun s => ⟨s.card, Nat.lt_succ_of_le
    (by simpa using Finset.card_le_univ s)⟩
  let a (s : Finset (Fin n)) := (∏ i ∈ s, (lift (x i)).2) *
    (∏ i ∈ sᶜ, -(lift (x i)).1) / (scale (j s) : ℂ)
  refine ⟨a,j,fun y => ?_⟩
  have e (i : Fin n) : lin (lift y) (lift (x i)) =
      (lift y).1 * (lift (x i)).2 + (lift y).2 * (-(lift (x i)).1) := by
    simp [lin, sub_eq_add_neg]
  simp_rw [wave, e, Fintype.prod_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : (scale (j s) : ℂ) ≠ 0 := by exact_mod_cast (scale_pos (j s)).ne'
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_compl, Fintype.card_fin,
    a, mon, show (j s).val = s.card from rfl]
  field_simp

lemma reproduce {n : ℕ} (x : Fin n → Y) (z : Y) :
    (∫ y, ker n z y * wave x y ∂μ) = wave x z := by
  obtain ⟨a,j,e⟩ := wave_decomp x
  have h (y : Y) : ker n z y * wave x y =
      ∑ s, a s * (ker n z y * mon (j s) y) := by
    rw [e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  simp_rw [h]
  rw [integral_finsetSum _ (fun s _ => (mon_int (j s) z).const_mul (a s))]
  simp_rw [integral_const_mul, mon_rep, e z]

end LC
end
