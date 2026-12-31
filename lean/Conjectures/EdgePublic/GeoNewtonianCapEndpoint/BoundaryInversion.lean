import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.MobiusHarnack

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint

/-! ### Exact boundary inversion operator `G_op` on `S^d` (no Fourier transform) -/

/-- Reflection of `ζ` across the line spanned by `y` (an orthogonal involution of `E d` fixing `y`). -/
def axisRefl {d : ℕ} (y : Sphere d) : E d ≃ₗᵢ[ℝ] E d :=
  let f : E d →ₗ[ℝ] E d :=
    (2 : ℝ) • LinearMap.smulRight (innerSL ℝ y.1).toLinearMap y.1 - LinearMap.id
  have hf_apply : ∀ z : E d, f z = (2 * inner ℝ y.1 z) • y.1 - z := fun z => by
    simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.id_apply, smul_smul]
  have hf_invol : ∀ z : E d, f (f z) = z := fun z => by
    rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, inner_self_sphere y]
    have : 2 * (2 * inner ℝ y.1 z * 1 - inner ℝ y.1 z) = 2 * inner ℝ y.1 z := by ring
    rw [this]; abel
  have hf_norm : ∀ z : E d, ‖f z‖ = ‖z‖ := fun z => by
    have hsq : ‖f z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [hf_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        norm_sphere_val y, inner_smul_left]
      simp only [conj_trivial]; ring
    nlinarith [norm_nonneg (f z), norm_nonneg z]
  let e : E d ≃ₗ[ℝ] E d :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := f.map_smul
      invFun := f
      left_inv := hf_invol
      right_inv := hf_invol }
  { e with norm_map' := hf_norm }

lemma axisRefl_apply {d : ℕ} (y : Sphere d) (z : E d) :
    axisRefl y z = (2 * inner ℝ y.1 z) • y.1 - z := by
  change ((2 : ℝ) • LinearMap.smulRight (innerSL ℝ y.1).toLinearMap y.1 - (LinearMap.id : E d →ₗ[ℝ] E d)) z = _
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.id_apply, smul_smul]

lemma axisRefl_self {d : ℕ} (y : Sphere d) : axisRefl y y.1 = y.1 := by
  rw [axisRefl_apply, inner_self_sphere y]; module

lemma axisRefl_invol {d : ℕ} (y : Sphere d) (z : E d) : axisRefl y (axisRefl y z) = z := by
  rw [axisRefl_apply, axisRefl_apply, inner_sub_right, inner_smul_right, inner_self_sphere y]
  have : (2 * (2 * inner ℝ y.1 z * 1 - inner ℝ y.1 z)) • y.1 -
      ((2 * inner ℝ y.1 z) • y.1 - z) = z := by module
  exact this

lemma axisRefl_inner_self {d : ℕ} (y : Sphere d) (z : E d) :
    inner ℝ (axisRefl y z) y.1 = inner ℝ z y.1 := by
  rw [axisRefl_apply, inner_sub_left, inner_smul_left, inner_self_sphere y, real_inner_comm y.1 z]
  simp only [conj_trivial]; ring

lemma axisRefl_dist_self {d : ℕ} (y : Sphere d) (z : E d) :
    ‖y.1 - axisRefl y z‖ = ‖y.1 - z‖ := by
  conv_lhs => rw [← axisRefl_self y, ← map_sub]
  exact (axisRefl y).norm_map _

lemma axisRefl_add_sub_two {d : ℕ} (y ζ : Sphere d) :
    (ζ.1 - y.1) + (axisRefl y ζ.1 - y.1) = -(‖y.1 - ζ.1‖ ^ 2) • y.1 := by
  rw [axisRefl_apply, norm_sub_sq_sphere y ζ]
  have h1 : (ζ.1 - y.1) + ((2 * inner ℝ y.1 ζ.1) • y.1 - ζ.1 - y.1) =
      (2 * inner ℝ y.1 ζ.1 - 2) • y.1 := by module
  rw [h1]; congr 1; ring

/-- Exact real-space boundary operator `G_op` on `S^d`. -/
def G_op (d : ℕ) (φ : E d → ℝ) (y : Sphere d) : ℝ :=
  φ y.1 + (2 / ((d : ℝ) - 1)) *
    ∫ ζ : Sphere d, (2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)) / ‖y.1 - ζ.1‖ ^ (d + 1) ∂(σ d)

/-- Poisson extension `P_r φ(y) = ∫_{S^d} P(r y, ζ) φ(ζ) dσ(ζ)`. -/
def poissonExt (d : ℕ) (φ : E d → ℝ) (r : ℝ) (y : Sphere d) : ℝ :=
  ∫ ζ : Sphere d, poissonK d (r • y.1) ζ.1 * φ ζ.1 ∂(σ d)

/-- Pointwise radial derivative of `r ↦ poissonK d (r • y) ζ`. -/
def poissonKDerivR (d : ℕ) (r : ℝ) (y ζ : Sphere d) : ℝ :=
  let D : ℝ := ‖r • y.1 - ζ.1‖ ^ 2
  (-2 * r * D - ((d : ℝ) + 1) * (1 - r ^ 2) * (r - inner ℝ y.1 ζ.1)) /
    D ^ (((d : ℝ) + 3) / 2)

lemma norm_sub_smul_sphere_sq {d : ℕ} (r : ℝ) (y ζ : Sphere d) :
    ‖r • y.1 - ζ.1‖ ^ 2 = (1 - r) ^ 2 + r * ‖y.1 - ζ.1‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_sphere y ζ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_sphere_val y, norm_sphere_val ζ, one_pow, mul_one, inner_smul_left]
  simp only [conj_trivial]; ring

lemma poissonK_symm_sphere {d : ℕ} (r : ℝ) (y ζ : Sphere d) :
    poissonK d (r • y.1) ζ.1 = poissonK d (r • ζ.1) y.1 := by
  unfold poissonK
  have hn1 : ‖r • y.1‖ = |r| := by rw [norm_smul, Real.norm_eq_abs, norm_sphere_val y, mul_one]
  have hn2 : ‖r • ζ.1‖ = |r| := by rw [norm_smul, Real.norm_eq_abs, norm_sphere_val ζ, mul_one]
  have hsq : ‖r • y.1 - ζ.1‖ ^ 2 = ‖r • ζ.1 - y.1‖ ^ 2 := by
    rw [norm_sub_smul_sphere_sq, norm_sub_smul_sphere_sq, norm_sub_rev]
  have hdist : ‖r • y.1 - ζ.1‖ = ‖r • ζ.1 - y.1‖ := by
    nlinarith [norm_nonneg (r • y.1 - ζ.1), norm_nonneg (r • ζ.1 - y.1)]
  rw [hn1, hn2, hdist]

lemma poissonKDerivR_symm {d : ℕ} (r : ℝ) (y ζ : Sphere d) :
    poissonKDerivR d r y ζ = poissonKDerivR d r ζ y := by
  unfold poissonKDerivR
  have h1 : inner ℝ y.1 ζ.1 = inner ℝ ζ.1 y.1 := real_inner_comm _ _
  have h2 : ‖r • y.1 - ζ.1‖ ^ 2 = ‖r • ζ.1 - y.1‖ ^ 2 := by
    rw [norm_sub_smul_sphere_sq, norm_sub_smul_sphere_sq, norm_sub_rev]
  rw [h1, h2]

private lemma norm_sub_smul_pos {d : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (_hr1 : r < 1) (y ζ : Sphere d) :
    1 - r ≤ ‖r • y.1 - ζ.1‖ := by
  have := norm_sub_norm_le ζ.1 (r • y.1)
  rw [norm_sphere_val ζ, norm_sub_rev, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0,
    norm_sphere_val y, mul_one] at this
  linarith

private lemma continuous_poissonK_pair {d : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun p : Sphere d × Sphere d => poissonK d (r • p.1.1) p.2.1) := by
  unfold poissonK
  refine (continuous_const.sub ((((continuous_subtype_val.comp continuous_fst).const_smul r).norm).pow 2)).div
    (((((continuous_subtype_val.comp continuous_fst).const_smul r).sub
      (continuous_subtype_val.comp continuous_snd)).norm).pow (d + 1)) fun p =>
    pow_ne_zero (d + 1) (ne_of_gt (show 0 < ‖r • p.1.1 - p.2.1‖ by linarith [norm_sub_smul_pos hr0 hr1 p.1 p.2]))

private lemma continuous_poissonKDerivR_pair {d : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun p : Sphere d × Sphere d => poissonKDerivR d r p.1 p.2) := by
  unfold poissonKDerivR
  have hDpos : ∀ p : Sphere d × Sphere d, 0 < ‖r • p.1.1 - p.2.1‖ ^ 2 := fun p =>
    sq_pos_of_pos (by linarith [norm_sub_smul_pos hr0 hr1 p.1 p.2])
  have hDcont : Continuous (fun p : Sphere d × Sphere d => ‖r • p.1.1 - p.2.1‖ ^ 2) :=
    ((((continuous_subtype_val.comp continuous_fst).const_smul r).sub
      (continuous_subtype_val.comp continuous_snd)).norm).pow 2
  refine Continuous.div ?_ (hDcont.rpow_const fun p => Or.inl (hDpos p).ne')
    (fun p => (Real.rpow_pos_of_pos (hDpos p) _).ne')
  exact (continuous_const.mul hDcont).sub
    (continuous_const.mul (continuous_const.sub
      ((continuous_subtype_val.comp continuous_fst).inner (continuous_subtype_val.comp continuous_snd))))

private lemma continuous_poissonKDerivR_right {d : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (y : Sphere d) :
    Continuous (fun ζ : Sphere d => poissonKDerivR d r y ζ) := by
  unfold poissonKDerivR
  have hDpos : ∀ ζ : Sphere d, 0 < ‖r • y.1 - ζ.1‖ ^ 2 := fun ζ =>
    sq_pos_of_pos (lt_of_lt_of_le (by linarith) (norm_sub_smul_pos hr0 hr1 y ζ))
  have hDcont : Continuous (fun ζ : Sphere d => ‖r • y.1 - ζ.1‖ ^ 2) :=
    ((continuous_const.sub continuous_subtype_val).norm).pow 2
  refine Continuous.div ?_ (hDcont.rpow_const fun ζ => Or.inl (hDpos ζ).ne')
    (fun ζ => (Real.rpow_pos_of_pos (hDpos ζ) _).ne')
  exact (continuous_const.mul hDcont).sub
    (continuous_const.mul (continuous_const.sub (continuous_const.inner continuous_subtype_val)))

private lemma measurable_poissonExt {d : ℕ} {φ : E d → ℝ} (hφ : Continuous φ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Measurable (poissonExt d φ r) :=
  (StronglyMeasurable.integral_prod_right'
    ((continuous_poissonK_pair hr0 hr1).mul (hφ.comp (continuous_subtype_val.comp continuous_snd))).stronglyMeasurable).measurable

private lemma measurable_poissonKDerivR_int {d : ℕ} {φ : E d → ℝ} (hφ : Continuous φ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Measurable (fun y : Sphere d => ∫ ζ : Sphere d, poissonKDerivR d r y ζ * φ ζ.1 ∂(σ d)) :=
  (StronglyMeasurable.integral_prod_right'
    ((continuous_poissonKDerivR_pair hr0 hr1).mul (hφ.comp (continuous_subtype_val.comp continuous_snd))).stronglyMeasurable).measurable

private lemma poissonKDerivR_unif_bound {d : ℕ} {t δ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 - δ) (hδ : 0 < δ)
    (y ζ : Sphere d) :
    |poissonKDerivR d t y ζ| ≤ (2 * 4 + ((d : ℝ) + 1) * 4) / (δ ^ 2) ^ (((d : ℝ) + 3) / 2) := by
  have hDge : δ ^ 2 ≤ ‖t • y.1 - ζ.1‖ ^ 2 := by
    rw [norm_sub_smul_sphere_sq]
    have h1 : δ ≤ 1 - t := by linarith
    nlinarith [sq_le_sq' (by linarith) h1, sq_nonneg ‖y.1 - ζ.1‖]
  have hDle : ‖t • y.1 - ζ.1‖ ^ 2 ≤ 4 := by
    have hle : ‖t • y.1 - ζ.1‖ ≤ 2 := by
      calc ‖t • y.1 - ζ.1‖ ≤ ‖t • y.1‖ + ‖ζ.1‖ := norm_sub_le _ _
        _ = t + 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, norm_sphere_val y, norm_sphere_val ζ, mul_one]
        _ ≤ 2 := by linarith
    nlinarith [norm_nonneg (t • y.1 - ζ.1)]
  have hDpos : 0 < ‖t • y.1 - ζ.1‖ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hδ) hDge
  have hcs : |inner ℝ y.1 ζ.1| ≤ 1 := by
    have := abs_real_inner_le_norm y.1 ζ.1; rwa [norm_sphere_val y, norm_sphere_val ζ, mul_one] at this
  unfold poissonKDerivR
  rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hDpos _)]
  refine div_le_div₀ (by positivity) ?_ (Real.rpow_pos_of_pos (sq_pos_of_pos hδ) _)
    (Real.rpow_le_rpow (sq_pos_of_pos hδ).le hDge (by positivity))
  have htri := abs_sub (-2 * t * ‖t • y.1 - ζ.1‖ ^ 2)
    (((d : ℝ) + 1) * (1 - t ^ 2) * (t - inner ℝ y.1 ζ.1))
  have h1 : |-2 * t * ‖t • y.1 - ζ.1‖ ^ 2| ≤ 2 * 4 := by
    rw [show -2 * t * ‖t • y.1 - ζ.1‖ ^ 2 = -(2 * t * ‖t • y.1 - ζ.1‖ ^ 2) by ring,
      abs_neg, abs_of_pos (by positivity)]; nlinarith
  have h2 : |((d : ℝ) + 1) * (1 - t ^ 2) * (t - inner ℝ y.1 ζ.1)| ≤ ((d : ℝ) + 1) * 4 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by nlinarith)]
    have hdiff : |t - inner ℝ y.1 ζ.1| ≤ 2 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hcs]
    have h1t : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    have h1t_nn : 0 ≤ 1 - t ^ 2 := by nlinarith
    have hmul : (1 - t ^ 2) * |t - inner ℝ y.1 ζ.1| ≤ 4 := by nlinarith [abs_nonneg (t - inner ℝ y.1 ζ.1)]
    have hd1 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul hd1
  linarith

private lemma poissonExt_abs_le {d : ℕ} (hd : 2 ≤ d) {φ : E d → ℝ} (hφ : Continuous φ)
    {Mφ : ℝ} (hMφ : ∀ ζ : Sphere d, |φ ζ.1| ≤ Mφ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (y : Sphere d) :
    |poissonExt d φ r y| ≤ Mφ := by
  have hrn : ‖r • y.1‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, norm_sphere_val y, mul_one]; exact hr1
  have hcontP : Continuous (fun ζ : Sphere d => poissonK d (r • y.1) ζ.1) :=
    continuous_poissonK_right hrn
  unfold poissonExt
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_integral_norm _) ?_
  have hle : ∫ ζ : Sphere d, ‖poissonK d (r • y.1) ζ.1 * φ ζ.1‖ ∂(σ d) ≤
      ∫ ζ : Sphere d, poissonK d (r • y.1) ζ.1 * Mφ ∂(σ d) := by
    refine integral_mono
      ((hcontP.mul (hφ.comp continuous_subtype_val)).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hcontP.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun ζ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hpnn : 0 ≤ poissonK d (r • y.1) ζ.1 := by
      unfold poissonK
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sphere_val y, one_pow, mul_one]
      exact div_nonneg (by nlinarith) (pow_nonneg (norm_nonneg _) _)
    rw [abs_of_nonneg hpnn]
    exact mul_le_mul_of_nonneg_left (hMφ ζ) hpnn
  refine le_trans hle ?_
  rw [integral_mul_const, poisson_integral_eq_one hd hrn, one_mul]

lemma hasDerivAt_poissonK_r {d : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (y ζ : Sphere d) :
    HasDerivAt (fun t : ℝ => poissonK d (t • y.1) ζ.1) (poissonKDerivR d r y ζ) r := by
  have hD_eq : ∀ t : ℝ, ‖t • y.1 - ζ.1‖ ^ 2 = t ^ 2 - 2 * t * inner ℝ y.1 ζ.1 + 1 := fun t => by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sphere_val y,
      norm_sphere_val ζ, one_pow, mul_one, inner_smul_left]; simp only [conj_trivial]; ring
  have hrew : (fun t : ℝ => poissonK d (t • y.1) ζ.1) =ᶠ[𝓝 r]
      fun t : ℝ => (1 - t ^ 2) * (t ^ 2 - 2 * t * inner ℝ y.1 ζ.1 + 1) ^ (-((d : ℝ) + 1) / 2) := by
    filter_upwards [Ioo_mem_nhds hr0 hr1] with t ht
    unfold poissonK
    have htpos : 0 < ‖t • y.1 - ζ.1‖ := lt_of_lt_of_le (by linarith [ht.2]) (norm_sub_smul_pos ht.1.le ht.2 y ζ)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sphere_val y, one_pow, mul_one,
      ← Real.rpow_natCast ‖t • y.1 - ζ.1‖ (d + 1), ← Real.sqrt_sq htpos.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (sq_nonneg _), hD_eq t, div_eq_mul_inv,
      ← Real.rpow_neg (by rw [← hD_eq t]; positivity)]
    congr 2; push_cast; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * r) r := by
    have h0 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(((2 : ℕ) : ℝ) * r ^ (2 - 1))) r :=
      (hasDerivAt_pow 2 r).const_sub (1 : ℝ)
    convert h0 using 1; ring
  have hDder : HasDerivAt (fun t : ℝ => t ^ 2 - 2 * t * inner ℝ y.1 ζ.1 + 1)
      (2 * (r - inner ℝ y.1 ζ.1)) r := by
    have h0 : HasDerivAt (fun t : ℝ => t ^ 2 - 2 * t * inner ℝ y.1 ζ.1 + 1)
        (((2 : ℕ) : ℝ) * r ^ (2 - 1) - 2 * 1 * inner ℝ y.1 ζ.1 + 0) r :=
      ((hasDerivAt_pow 2 r).sub (((hasDerivAt_id r).const_mul 2).mul_const (inner ℝ y.1 ζ.1))).add
        (hasDerivAt_const r 1)
    convert h0 using 1; ring
  have hDpos' : 0 < r ^ 2 - 2 * r * inner ℝ y.1 ζ.1 + 1 := by
    rw [← hD_eq r]; exact sq_pos_of_pos (lt_of_lt_of_le (by linarith) (norm_sub_smul_pos hr0.le hr1 y ζ))
  have h2 := hDder.rpow_const (Or.inl hDpos'.ne') (p := -((d : ℝ) + 1) / 2)
  have hprod := h1.mul h2
  convert hprod using 1
  dsimp [poissonKDerivR]
  rw [hD_eq r]
  have hexp1 : -((d : ℝ) + 1) / 2 - 1 = -(((d : ℝ) + 3) / 2) := by ring
  have hexp2 : -((d : ℝ) + 1) / 2 = 1 + -(((d : ℝ) + 3) / 2) := by ring
  rw [hexp1, Real.rpow_neg hDpos'.le, div_eq_mul_inv]
  conv_rhs => rw [hexp2, Real.rpow_add hDpos', Real.rpow_one, Real.rpow_neg hDpos'.le]
  ring

private lemma hasDerivAt_poissonExt {d : ℕ} {φ : E d → ℝ} (hφ : Continuous φ)
    {Mφ : ℝ} (hMφ : ∀ ζ : Sphere d, |φ ζ.1| ≤ Mφ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (y : Sphere d) :
    HasDerivAt (fun t : ℝ => poissonExt d φ t y)
      (∫ ζ : Sphere d, poissonKDerivR d r y ζ * φ ζ.1 ∂(σ d)) r := by
  let ε : ℝ := min (r / 2) ((1 - r) / 2)
  have hε : 0 < ε := lt_min (half_pos hr0) (half_pos (by linarith))
  let δ : ℝ := (1 - r) / 2
  have hδ : 0 < δ := half_pos (by linarith)
  let B : ℝ := (2 * 4 + ((d : ℝ) + 1) * 4) / (δ ^ 2) ^ (((d : ℝ) + 3) / 2) * Mφ
  have hMnn : 0 ≤ Mφ := le_trans (abs_nonneg _) (hMφ (e0 d))
  have hrn : ‖r • y.1‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, norm_sphere_val y, mul_one]; exact hr1
  have hcont_F : Continuous (fun ζ : Sphere d => poissonK d (r • y.1) ζ.1 * φ ζ.1) :=
    (continuous_poissonK_right hrn).mul (hφ.comp continuous_subtype_val)
  have hcont_F' : Continuous (fun ζ : Sphere d => poissonKDerivR d r y ζ * φ ζ.1) :=
    (continuous_poissonKDerivR_right hr0.le hr1 y).mul (hφ.comp continuous_subtype_val)
  unfold poissonExt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t (ζ : Sphere d) => poissonK d (t • y.1) ζ.1 * φ ζ.1)
    (F' := fun t (ζ : Sphere d) => poissonKDerivR d t y ζ * φ ζ.1)
    (Metric.ball_mem_nhds r hε)
    (by
      filter_upwards [Ioo_mem_nhds hr0 hr1] with t ht
      have htn : ‖t • y.1‖ < 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, norm_sphere_val y, mul_one]; exact ht.2
      exact ((continuous_poissonK_right htn).mul (hφ.comp continuous_subtype_val)).aestronglyMeasurable)
    (hcont_F.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hcont_F'.aestronglyMeasurable
    (Eventually.of_forall fun ζ t ht => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      have ht0 : 0 < t := by have : ε ≤ r / 2 := min_le_left _ _; linarith
      have ht1 : t ≤ 1 - δ := by have : ε ≤ (1 - r) / 2 := min_le_right _ _; dsimp [δ]; linarith
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (poissonKDerivR_unif_bound ht0 ht1 hδ y ζ) (hMφ ζ) (abs_nonneg _) (by positivity))
    (integrable_const B)
    (Eventually.of_forall fun ζ t ht => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      have ht0 : 0 < t := by have : ε ≤ r / 2 := min_le_left _ _; linarith
      have ht1 : t < 1 := by have : ε ≤ (1 - r) / 2 := min_le_right _ _; linarith
      exact (hasDerivAt_poissonK_r ht0 ht1 y ζ).mul_const (φ ζ.1))).2

private lemma integral_poissonKDerivR_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (y : Sphere d) :
    ∫ ζ : Sphere d, poissonKDerivR d r y ζ ∂(σ d) = 0 := by
  have h1 := hasDerivAt_poissonExt (φ := fun _ => (1 : ℝ)) (Mφ := 1) continuous_const
    (fun _ => by norm_num) hr0 hr1 y
  have hconst : (fun t : ℝ => poissonExt d (fun _ => (1 : ℝ)) t y) =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hr0 hr1] with t ht
    simp only [poissonExt, mul_one]
    refine poisson_integral_eq_one hd ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, norm_sphere_val y, mul_one]; exact ht.2
  have h0 : HasDerivAt (fun t : ℝ => poissonExt d (fun _ => (1 : ℝ)) t y) 0 r :=
    (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hconst
  simpa using h1.unique h0

lemma abs_mul_poissonKDerivR_le {d : ℕ} {r : ℝ} (hr12 : 1 / 2 ≤ r) (hr1 : r < 1)
    (y ζ : Sphere d) (hne : y ≠ ζ) :
    |r * poissonKDerivR d r y ζ| ≤
      (2 + 4 * ((d : ℝ) + 1)) * 2 ^ (((d : ℝ) + 1) / 2) / ‖y.1 - ζ.1‖ ^ (d + 1) := by
  let D : ℝ := ‖r • y.1 - ζ.1‖ ^ 2
  have hdist_pos : 0 < ‖y.1 - ζ.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne (Subtype.ext h)))
  have hD_eq : D = (1 - r) ^ 2 + r * ‖y.1 - ζ.1‖ ^ 2 := norm_sub_smul_sphere_sq r y ζ
  have hD_ge_dist : (1 / 2 : ℝ) * ‖y.1 - ζ.1‖ ^ 2 ≤ D := by
    rw [hD_eq]; nlinarith [sq_nonneg (1 - r), sq_nonneg ‖y.1 - ζ.1‖]
  have hD_ge_r : (1 - r) ^ 2 ≤ D := by rw [hD_eq]; nlinarith [sq_nonneg ‖y.1 - ζ.1‖]
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge_dist
  have hterm2 : |(1 - r ^ 2) * (r - inner ℝ y.1 ζ.1)| ≤ 4 * D := by
    have h1r : 1 - r ^ 2 = (1 + r) * (1 - r) := by ring
    have hru : r - inner ℝ y.1 ζ.1 = -(1 - r) + ‖y.1 - ζ.1‖ ^ 2 / 2 := by
      rw [norm_sub_sq_sphere y ζ]; ring
    have habs_ru : |r - inner ℝ y.1 ζ.1| ≤ (1 - r) + ‖y.1 - ζ.1‖ ^ 2 / 2 := by
      rw [hru]
      calc |-(1 - r) + ‖y.1 - ζ.1‖ ^ 2 / 2|
          ≤ |-(1 - r)| + |‖y.1 - ζ.1‖ ^ 2 / 2| := abs_add_le _ _
        _ = (1 - r) + ‖y.1 - ζ.1‖ ^ 2 / 2 := by
          rw [abs_neg, abs_of_pos (by linarith), abs_of_nonneg (by positivity)]
    rw [abs_mul, h1r, abs_of_pos (by nlinarith)]
    calc (1 + r) * (1 - r) * |r - inner ℝ y.1 ζ.1|
        ≤ 2 * (1 - r) * ((1 - r) + ‖y.1 - ζ.1‖ ^ 2 / 2) :=
          mul_le_mul (by nlinarith) habs_ru (abs_nonneg _) (by nlinarith)
      _ = 2 * (1 - r) ^ 2 + (1 - r) * ‖y.1 - ζ.1‖ ^ 2 := by ring
      _ ≤ 2 * D + 2 * D := by nlinarith [hD_ge_r, hD_ge_dist]
      _ = 4 * D := by ring
  have hnum : |r * (-2 * r * D - ((d : ℝ) + 1) * (1 - r ^ 2) * (r - inner ℝ y.1 ζ.1))| ≤
      (2 + 4 * ((d : ℝ) + 1)) * D := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < r)]
    have htri := abs_sub (-2 * r * D) (((d : ℝ) + 1) * (1 - r ^ 2) * (r - inner ℝ y.1 ζ.1))
    have h1 : |-2 * r * D| ≤ 2 * D := by
      rw [show -2 * r * D = -(2 * r * D) by ring, abs_neg, abs_of_pos (by positivity)]; nlinarith
    have h2 : |((d : ℝ) + 1) * (1 - r ^ 2) * (r - inner ℝ y.1 ζ.1)| ≤ 4 * ((d : ℝ) + 1) * D := by
      rw [mul_assoc, abs_mul, abs_of_pos (by positivity)]; nlinarith [hterm2]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hr1.le) (by linarith)
  dsimp [poissonKDerivR]
  rw [← mul_div_assoc, abs_div, abs_of_pos (Real.rpow_pos_of_pos hDpos _)]
  have hDsplit : D / D ^ (((d : ℝ) + 3) / 2) = D ^ (-((d : ℝ) + 1) / 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hDpos.le,
      ← Real.rpow_one_add' hDpos.le (by linarith [show (0 : ℝ) ≤ d by positivity])]
    congr 1; ring
  have hpow_le : D ^ (-((d : ℝ) + 1) / 2) ≤ ((1 / 2 : ℝ) * ‖y.1 - ζ.1‖ ^ 2) ^ (-((d : ℝ) + 1) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hD_ge_dist (by linarith [show (0 : ℝ) ≤ d by positivity])
  have hrhs_rew : ((1 / 2 : ℝ) * ‖y.1 - ζ.1‖ ^ 2) ^ (-((d : ℝ) + 1) / 2) =
      2 ^ (((d : ℝ) + 1) / 2) / ‖y.1 - ζ.1‖ ^ (d + 1) := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _), one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), neg_div, neg_neg,
      ← Real.rpow_natCast ‖y.1 - ζ.1‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    have hexp : ((2 : ℕ) : ℝ) * -(((d : ℝ) + 1) / 2) = -(((d + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [hexp, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv]
  calc |r * (-2 * r * D - ((d : ℝ) + 1) * (1 - r ^ 2) * (r - inner ℝ y.1 ζ.1))| / D ^ (((d : ℝ) + 3) / 2)
      ≤ ((2 + 4 * ((d : ℝ) + 1)) * D) / D ^ (((d : ℝ) + 3) / 2) :=
        div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hDpos _).le
    _ = (2 + 4 * ((d : ℝ) + 1)) * D ^ (-((d : ℝ) + 1) / 2) := by rw [mul_div_assoc, hDsplit]
    _ ≤ (2 + 4 * ((d : ℝ) + 1)) * (2 ^ (((d : ℝ) + 1) / 2) / ‖y.1 - ζ.1‖ ^ (d + 1)) := by
        rw [← hrhs_rew]; exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = (2 + 4 * ((d : ℝ) + 1)) * 2 ^ (((d : ℝ) + 1) / 2) / ‖y.1 - ζ.1‖ ^ (d + 1) := by ring

/-- Quantitative second-order Taylor bound for the symmetric second difference on `S^d`. -/
lemma symm_second_diff_le {d : ℕ} {φ : E d → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M1 M2 : ℝ} (hM1 : ∀ x ∈ Metric.closedBall (0 : E d) 2, ‖fderiv ℝ φ x‖ ≤ M1)
    (hM2 : ∀ x ∈ Metric.closedBall (0 : E d) 2, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ M2)
    (y ζ : Sphere d) :
    |2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)| ≤ (M1 + M2) * ‖y.1 - ζ.1‖ ^ 2 := by
  have htaylor : ∀ z : Sphere d,
      |φ z.1 - φ y.1 - fderiv ℝ φ y.1 (z.1 - y.1)| ≤ (M2 / 2) * ‖z.1 - y.1‖ ^ 2 := by
    intro z
    let γ : ℝ → E d := fun t => y.1 + t • (z.1 - y.1)
    have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall (0 : E d) 2 := fun t ht => by
      simp only [Metric.mem_closedBall, dist_zero_right]
      have hrew : y.1 + t • (z.1 - y.1) = (1 - t) • y.1 + t • z.1 := by module
      calc ‖y.1 + t • (z.1 - y.1)‖ ≤ ‖(1 - t) • y.1‖ + ‖t • z.1‖ := by rw [hrew]; exact norm_add_le _ _
        _ = (1 - t) * 1 + t * 1 := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1, norm_sphere_val y, norm_sphere_val z]
        _ ≤ 2 := by linarith
    have hder1 : ∀ t : ℝ, HasDerivAt (fun s => φ (γ s)) (fderiv ℝ φ (γ t) (z.1 - y.1)) t := fun t =>
      (hφ.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t
        (by
          have h0 : HasDerivAt (fun s : ℝ => y.1 + s • (z.1 - y.1)) ((1 : ℝ) • (z.1 - y.1)) t :=
            ((hasDerivAt_id t).smul_const (z.1 - y.1)).const_add y.1
          simpa only [one_smul] using h0)
    have hder1_cont : Continuous (fun t : ℝ => fderiv ℝ φ (γ t) (z.1 - y.1)) :=
      ((hφ.continuous_fderiv (by norm_num)).comp
        (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
    have hftc : φ z.1 - φ y.1 = ∫ t in (0 : ℝ)..1, fderiv ℝ φ (γ t) (z.1 - y.1) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder1 t)
        (hder1_cont.intervalIntegrable 0 1)
      simpa [γ] using h.symm
    have hsub : φ z.1 - φ y.1 - fderiv ℝ φ y.1 (z.1 - y.1) =
        ∫ t in (0 : ℝ)..1, (fderiv ℝ φ (γ t) (z.1 - y.1) - fderiv ℝ φ y.1 (z.1 - y.1)) := by
      rw [hftc, intervalIntegral.integral_sub (hder1_cont.intervalIntegrable 0 1) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hsub, ← Real.norm_eq_abs]
    refine le_trans (intervalIntegral.norm_integral_le_integral_norm zero_le_one) ?_
    have hle : ∫ t in (0 : ℝ)..1, ‖fderiv ℝ φ (γ t) (z.1 - y.1) - fderiv ℝ φ y.1 (z.1 - y.1)‖ ≤
        ∫ t in (0 : ℝ)..1, (M2 * ‖z.1 - y.1‖ ^ 2) * t := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hder1_cont.sub continuous_const).norm.intervalIntegrable 0 1)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun t ht => ?_
      have hmv := (convex_closedBall (0 : E d) 2).norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
        (fun x hx => by
          rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (fderiv ℝ φ), norm_iteratedFDeriv_fderiv]
          exact hM2 x hx)
        (hγ_ball 0 ⟨le_rfl, zero_le_one⟩) (hγ_ball t ht)
      have hdist : ‖γ t - γ 0‖ = t * ‖z.1 - y.1‖ := by simp [γ, norm_smul, abs_of_nonneg ht.1]
      have hlip : ‖fderiv ℝ φ (γ t) - fderiv ℝ φ y.1‖ ≤ M2 * (t * ‖z.1 - y.1‖) := by
        rw [← hdist]
        simpa only [γ, zero_smul, add_zero] using hmv
      calc ‖fderiv ℝ φ (γ t) (z.1 - y.1) - fderiv ℝ φ y.1 (z.1 - y.1)‖
          = ‖(fderiv ℝ φ (γ t) - fderiv ℝ φ y.1) (z.1 - y.1)‖ := rfl
        _ ≤ ‖fderiv ℝ φ (γ t) - fderiv ℝ φ y.1‖ * ‖z.1 - y.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M2 * (t * ‖z.1 - y.1‖)) * ‖z.1 - y.1‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ = (M2 * ‖z.1 - y.1‖ ^ 2) * t := by ring
    refine le_trans hle ?_
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num; exact le_of_eq (by ring)
  let ζ' : Sphere d := restrictSphere (axisRefl y) ζ
  have hlin : fderiv ℝ φ y.1 (ζ.1 - y.1) + fderiv ℝ φ y.1 (ζ'.1 - y.1) =
      -(‖y.1 - ζ.1‖ ^ 2) * fderiv ℝ φ y.1 y.1 := by
    rw [← map_add]
    change fderiv ℝ φ y.1 ((ζ.1 - y.1) + (axisRefl y ζ.1 - y.1)) = _
    rw [axisRefl_add_sub_two y ζ, map_smul, smul_eq_mul]
  have hM1y : |fderiv ℝ φ y.1 y.1| ≤ M1 := by
    have hyball : y.1 ∈ Metric.closedBall (0 : E d) 2 := by simp [Metric.mem_closedBall, norm_sphere_val y]
    calc |fderiv ℝ φ y.1 y.1| = ‖fderiv ℝ φ y.1 y.1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ φ y.1‖ * ‖y.1‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ φ y.1‖ := by rw [norm_sphere_val y, mul_one]
      _ ≤ M1 := hM1 y.1 hyball
  have hta := htaylor ζ; rw [norm_sub_rev ζ.1 y.1] at hta
  have htb := htaylor ζ'
  rw [show ‖ζ'.1 - y.1‖ = ‖y.1 - ζ.1‖ by rw [norm_sub_rev]; exact axisRefl_dist_self y ζ.1] at htb
  have hcomb : 2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1) =
      -(φ ζ.1 - φ y.1 - fderiv ℝ φ y.1 (ζ.1 - y.1)) -
      (φ ζ'.1 - φ y.1 - fderiv ℝ φ y.1 (ζ'.1 - y.1)) +
      ‖y.1 - ζ.1‖ ^ 2 * fderiv ℝ φ y.1 y.1 := by
    change 2 * φ y.1 - φ ζ.1 - φ ζ'.1 = _; linarith [hlin]
  rw [hcomb]
  have h1 := abs_add_le (-(φ ζ.1 - φ y.1 - fderiv ℝ φ y.1 (ζ.1 - y.1)) -
    (φ ζ'.1 - φ y.1 - fderiv ℝ φ y.1 (ζ'.1 - y.1))) (‖y.1 - ζ.1‖ ^ 2 * fderiv ℝ φ y.1 y.1)
  have h2 := abs_sub (-(φ ζ.1 - φ y.1 - fderiv ℝ φ y.1 (ζ.1 - y.1)))
    (φ ζ'.1 - φ y.1 - fderiv ℝ φ y.1 (ζ'.1 - y.1))
  rw [abs_neg] at h2
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖y.1 - ζ.1‖)] at h1
  nlinarith [sq_nonneg ‖y.1 - ζ.1‖]

lemma symm_second_diff_bound {d : ℕ} {φ : E d → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ∃ M > 0, ∀ y ζ : Sphere d, |2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)| ≤ M * ‖y.1 - ζ.1‖ ^ 2 := by
  have hcomp : IsCompact (Metric.closedBall (0 : E d) 2) := isCompact_closedBall 0 2
  have hne : (Metric.closedBall (0 : E d) 2).Nonempty := ⟨0, by simp⟩
  have hcont1 : Continuous (fun x : E d => ‖fderiv ℝ φ x‖) :=
    (hφ.continuous_fderiv (by norm_num)).norm
  have hcont2 : Continuous (fun x : E d => ‖iteratedFDeriv ℝ 2 φ x‖) :=
    (hφ.continuous_iteratedFDeriv (by norm_num)).norm
  obtain ⟨x1, _, hx1⟩ := hcomp.exists_isMaxOn hne hcont1.continuousOn
  obtain ⟨x2, _, hx2⟩ := hcomp.exists_isMaxOn hne hcont2.continuousOn
  refine ⟨‖fderiv ℝ φ x1‖ + ‖iteratedFDeriv ℝ 2 φ x2‖ + 1, by positivity, fun y ζ => ?_⟩
  have h := symm_second_diff_le hφ hx1 hx2 y ζ
  nlinarith [sq_nonneg ‖y.1 - ζ.1‖]

/-- Poisson approximate identity: `poissonExt d φ r w → φ w` as `r → 1⁻` for continuous `φ`. -/
lemma tendsto_poissonExt_one {d : ℕ} (hd : 2 ≤ d) {φ : E d → ℝ} (hφ : Continuous φ) (w : Sphere d) :
    Tendsto (fun r : ℝ => poissonExt d φ r w) (𝓝[<] 1) (nhds (φ w.1)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont_diff : Continuous (fun ζ : Sphere d => |φ ζ.1 - φ w.1|) :=
    ((hφ.comp continuous_subtype_val).sub continuous_const).abs
  obtain ⟨yM, _, hyM⟩ := (isCompact_univ : IsCompact (univ : Set (Sphere d))).exists_isMaxOn
    ⟨e0 d, mem_univ _⟩ hcont_diff.continuousOn
  let Mφ : ℝ := |φ yM.1 - φ w.1| + 1
  have hMφ_pos : 0 < Mφ := by positivity
  have hφ_bdd : ∀ ζ : Sphere d, |φ ζ.1 - φ w.1| ≤ Mφ := fun ζ => by
    have hle : |φ ζ.1 - φ w.1| ≤ |φ yM.1 - φ w.1| := hyM (mem_univ ζ)
    dsimp [Mφ]; linarith
  have hnhds : ∀ᶠ ζ in 𝓝 w.1, |φ ζ - φ w.1| < ε / 2 :=
    (hφ.sub continuous_const).abs.continuousAt.eventually
      (Iio_mem_nhds (by simpa using half_pos hε))
  rw [Metric.eventually_nhds_iff] at hnhds
  rcases hnhds with ⟨δ, hδpos, hδ⟩
  let r0 : ℝ := max (1 / 2) (1 - (ε * (δ / 2) ^ (d + 1)) / (4 * Mφ))
  have hr0_lt : r0 < 1 := max_lt (by norm_num) (by linarith [show 0 < (ε * (δ / 2) ^ (d + 1)) / (4 * Mφ) by positivity])
  filter_upwards [Ioo_mem_nhdsLT hr0_lt] with r hr
  have hr0_le : 1 / 2 ≤ r := le_trans (le_max_left _ _) hr.1.le
  have hr_norm : ‖r • w.1‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_sphere_val w, mul_one]; exact hr.2
  have hcontP : Continuous (fun ζ : Sphere d => poissonK d (r • w.1) ζ.1) :=
    continuous_poissonK_right hr_norm
  have h1 : φ w.1 = ∫ ζ : Sphere d, poissonK d (r • w.1) ζ.1 * φ w.1 ∂(σ d) := by
    rw [integral_mul_const, poisson_integral_eq_one hd hr_norm, one_mul]
  have hint_Pφ : Integrable (fun ζ : Sphere d => poissonK d (r • w.1) ζ.1 * φ ζ.1) (σ d) :=
    (hcontP.mul (hφ.comp continuous_subtype_val)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_Pw : Integrable (fun ζ : Sphere d => poissonK d (r • w.1) ζ.1 * φ w.1) (σ d) :=
    (hcontP.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Real.dist_eq, poissonExt, h1, ← integral_sub hint_Pφ hint_Pw]
  have hle : |∫ ζ : Sphere d, (poissonK d (r • w.1) ζ.1 * φ ζ.1 - poissonK d (r • w.1) ζ.1 * φ w.1) ∂(σ d)| ≤
      ∫ ζ : Sphere d, poissonK d (r • w.1) ζ.1 * |φ ζ.1 - φ w.1| ∂(σ d) := by
    rw [← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_integral_norm _) (le_of_eq (integral_congr_ae (Eventually.of_forall fun ζ => ?_)))
    dsimp only
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    have hpnn : 0 ≤ poissonK d (r • w.1) ζ.1 := by
      unfold poissonK; exact div_nonneg (by nlinarith [norm_nonneg (r • w.1)]) (pow_nonneg (norm_nonneg _) _)
    rw [abs_of_nonneg hpnn]
  have hpt : ∀ ζ : Sphere d, poissonK d (r • w.1) ζ.1 * |φ ζ.1 - φ w.1| ≤
      poissonK d (r • w.1) ζ.1 * (ε / 2) + (1 - r ^ 2) / (δ / 2) ^ (d + 1) * Mφ := by
    intro ζ
    have hpnn : 0 ≤ poissonK d (r • w.1) ζ.1 := by
      unfold poissonK; exact div_nonneg (by nlinarith [norm_nonneg (r • w.1)]) (pow_nonneg (norm_nonneg _) _)
    by_cases hnear : ‖ζ.1 - w.1‖ < δ
    · have hlt := hδ (by simpa [dist_eq_norm] using hnear)
      have hnonneg : 0 ≤ (1 - r ^ 2) / (δ / 2) ^ (d + 1) * Mφ := by
        have : 0 < 1 - r ^ 2 := by nlinarith [hr.2]
        positivity
      nlinarith [mul_le_mul_of_nonneg_left hlt.le hpnn]
    · have hfar : δ ≤ ‖ζ.1 - w.1‖ := le_of_not_gt hnear
      have hdist_ge : δ / 2 ≤ ‖r • w.1 - ζ.1‖ := by
        have hsq := norm_sub_smul_sphere_sq r w ζ
        have h1' : (δ / 2) ^ 2 ≤ ‖r • w.1 - ζ.1‖ ^ 2 := by
          rw [hsq, norm_sub_rev w.1 ζ.1]
          nlinarith [sq_nonneg (1 - r), sq_le_sq' (by linarith) hfar]
        nlinarith [norm_nonneg (r • w.1 - ζ.1)]
      have hp_le : poissonK d (r • w.1) ζ.1 ≤ (1 - r ^ 2) / (δ / 2) ^ (d + 1) := by
        unfold poissonK
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sphere_val w, one_pow, mul_one]
        exact div_le_div_of_nonneg_left (by nlinarith [hr.2]) (pow_pos (half_pos hδpos) _)
          (pow_le_pow_left₀ (half_pos hδpos).le hdist_ge _)
      have h1' := mul_le_mul hp_le (hφ_bdd ζ) (abs_nonneg _) (by
        have : 0 < 1 - r ^ 2 := by nlinarith [hr.2]
        positivity)
      linarith [mul_nonneg hpnn (half_pos hε).le]
  have hint_diff : Integrable (fun ζ : Sphere d => poissonK d (r • w.1) ζ.1 * |φ ζ.1 - φ w.1|) (σ d) :=
    (hcontP.mul hcont_diff).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_Pε : Integrable (fun ζ : Sphere d => poissonK d (r • w.1) ζ.1 * (ε / 2)) (σ d) :=
    (hcontP.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun ζ : Sphere d =>
      poissonK d (r • w.1) ζ.1 * (ε / 2) + (1 - r ^ 2) / (δ / 2) ^ (d + 1) * Mφ) (σ d) :=
    hint_Pε.add (integrable_const ((1 - r ^ 2) / (δ / 2) ^ (d + 1) * Mφ))
  have hint_le : ∫ ζ : Sphere d, poissonK d (r • w.1) ζ.1 * |φ ζ.1 - φ w.1| ∂(σ d) ≤
      ∫ ζ : Sphere d, (poissonK d (r • w.1) ζ.1 * (ε / 2) + (1 - r ^ 2) / (δ / 2) ^ (d + 1) * Mφ) ∂(σ d) :=
    integral_mono hint_diff hint_rhs hpt
  rw [integral_add hint_Pε (integrable_const _), integral_mul_const, poisson_integral_eq_one hd hr_norm, one_mul,
    integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hint_le
  have hsmall : (1 - r ^ 2) / (δ / 2) ^ (d + 1) * Mφ < ε / 2 := by
    have h1r : 1 - r < (ε * (δ / 2) ^ (d + 1)) / (4 * Mφ) := by
      have : 1 - (ε * (δ / 2) ^ (d + 1)) / (4 * Mφ) ≤ r0 := le_max_right _ _
      linarith [hr.1]
    have h1r2 : 1 - r ^ 2 < 2 * ((ε * (δ / 2) ^ (d + 1)) / (4 * Mφ)) := by
      have : 1 - r ^ 2 = (1 + r) * (1 - r) := by ring
      nlinarith [hr.2]
    have hden_pos : 0 < (δ / 2) ^ (d + 1) := pow_pos (half_pos hδpos) _
    have hcalc : 2 * ((ε * (δ / 2) ^ (d + 1)) / (4 * Mφ)) / (δ / 2) ^ (d + 1) * Mφ = ε / 2 := by
      field_simp [hden_pos.ne', hMφ_pos.ne']; ring
    linarith [mul_lt_mul_of_pos_right (div_lt_div_of_pos_right h1r2 hden_pos) hMφ_pos]
  linarith

/-- Exact boundary inversion identity on `S^d` (`d ≥ 2`): for any `φ ∈ C^2(E d)` and any
`N`-point configuration `x : Fin N → Sphere d`,
`∑ j, φ (x j) - N ∫ φ dσ = ∫ (U(y) - N) * G_op d φ y dσ(y)`. -/
theorem newton_boundary_inversion {d N : ℕ} (hd : 2 ≤ d)
    {φ : E d → ℝ} (hφ : ContDiff ℝ 2 φ) (x : Fin N → Sphere d) :
    (∑ j : Fin N, φ (x j).1) - (N : ℝ) * ∫ y : Sphere d, φ y.1 ∂(σ d) =
      ∫ y : Sphere d, ((∑ j : Fin N, ‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1))) - (N : ℝ)) *
        G_op d φ y ∂(σ d) := by
  obtain ⟨M2, hM2pos, hM2⟩ := symm_second_diff_bound hφ
  obtain ⟨yM, _, hyM⟩ := (isCompact_univ : IsCompact (univ : Set (Sphere d))).exists_isMaxOn
    ⟨e0 d, mem_univ _⟩ (hφ.continuous.comp continuous_subtype_val).abs.continuousOn
  let Mφ : ℝ := |φ yM.1| + 1
  have hφ_le : ∀ ζ : Sphere d, |φ ζ.1| ≤ Mφ := fun ζ => by
    have hle : |φ ζ.1| ≤ |φ yM.1| := hyM (mem_univ ζ)
    dsimp [Mφ]; linarith
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let Gr : ℝ → Sphere d → ℝ := fun r y =>
    poissonExt d φ r y + (2 / ((d : ℝ) - 1)) * r *
      ∫ ζ : Sphere d, poissonKDerivR d r y ζ * φ ζ.1 ∂(σ d)
  let C_G : ℝ := Mφ + (1 / ((d : ℝ) - 1)) * ((2 + 4 * ((d : ℝ) + 1)) * 2 ^ (((d : ℝ) + 1) / 2) * M2)
  have hGr_symm : ∀ r ∈ Ioo (1 / 2 : ℝ) 1, ∀ y : Sphere d,
      Gr r y = poissonExt d φ r y + (1 / ((d : ℝ) - 1)) *
        ∫ ζ : Sphere d, (r * poissonKDerivR d r y ζ) *
          (φ ζ.1 + φ (axisRefl y ζ.1) - 2 * φ y.1) ∂(σ d) := by
    intro r hr y
    have hcontK : Continuous (fun ζ : Sphere d => poissonKDerivR d r y ζ) :=
      continuous_poissonKDerivR_right (by linarith [hr.1]) hr.2 y
    have hint1 : Integrable (fun ζ : Sphere d => poissonKDerivR d r y ζ * φ ζ.1) (σ d) :=
      (hcontK.mul (hφ.continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun ζ : Sphere d => poissonKDerivR d r y ζ * φ y.1) (σ d) :=
      (hcontK.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint3 : Integrable (fun ζ : Sphere d => poissonKDerivR d r y ζ * φ (axisRefl y ζ.1)) (σ d) :=
      (hcontK.mul ((hφ.continuous.comp (axisRefl y).continuous).comp continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hrefl : ∫ ζ : Sphere d, poissonKDerivR d r y ζ * φ (axisRefl y ζ.1) ∂(σ d) =
        ∫ ζ : Sphere d, poissonKDerivR d r y ζ * φ ζ.1 ∂(σ d) := by
      rw [← (measurePreserving_restrictSphere (axisRefl y)).integral_comp (restrictSphere (axisRefl y)).measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      have hKeq : poissonKDerivR d r y (restrictSphere (axisRefl y) ζ) = poissonKDerivR d r y ζ := by
        unfold poissonKDerivR
        have h1 : inner ℝ y.1 (axisRefl y ζ.1) = inner ℝ y.1 ζ.1 := by
          rw [real_inner_comm, axisRefl_inner_self, real_inner_comm]
        have h2 : ‖r • y.1 - axisRefl y ζ.1‖ = ‖r • y.1 - ζ.1‖ := by
          have : r • y.1 - axisRefl y ζ.1 = axisRefl y (r • y.1 - ζ.1) := by
            rw [map_sub, map_smul, axisRefl_self]
          rw [this, (axisRefl y).norm_map]
        change (-2 * r * ‖r • y.1 - axisRefl y ζ.1‖ ^ 2 -
            ((d : ℝ) + 1) * (1 - r ^ 2) * (r - inner ℝ y.1 (axisRefl y ζ.1))) /
            (‖r • y.1 - axisRefl y ζ.1‖ ^ 2) ^ (((d : ℝ) + 3) / 2) = _
        rw [h1, h2]
      change poissonKDerivR d r y (restrictSphere (axisRefl y) ζ) * φ (axisRefl y (axisRefl y ζ.1)) = _
      rw [hKeq, axisRefl_invol]
    have hcomb : ∫ ζ : Sphere d, (r * poissonKDerivR d r y ζ) *
        (φ ζ.1 + φ (axisRefl y ζ.1) - 2 * φ y.1) ∂(σ d) =
        2 * r * ∫ ζ : Sphere d, poissonKDerivR d r y ζ * φ ζ.1 ∂(σ d) := by
      have hrew : ∀ ζ : Sphere d, (r * poissonKDerivR d r y ζ) * (φ ζ.1 + φ (axisRefl y ζ.1) - 2 * φ y.1) =
          r * (poissonKDerivR d r y ζ * φ ζ.1 + poissonKDerivR d r y ζ * φ (axisRefl y ζ.1) -
            2 * (poissonKDerivR d r y ζ * φ y.1)) := fun _ => by ring
      have hint13 : Integrable (fun ζ : Sphere d =>
          poissonKDerivR d r y ζ * φ ζ.1 + poissonKDerivR d r y ζ * φ (axisRefl y ζ.1)) (σ d) :=
        hint1.add hint3
      have hint2' : Integrable (fun ζ : Sphere d => 2 * (poissonKDerivR d r y ζ * φ y.1)) (σ d) :=
        hint2.const_mul 2
      simp_rw [hrew]
      rw [integral_const_mul, integral_sub hint13 hint2',
        integral_add hint1 hint3, integral_const_mul, hrefl, integral_mul_const,
        integral_poissonKDerivR_eq_zero hd (by linarith [hr.1]) hr.2 y, zero_mul, mul_zero, sub_zero]
      ring
    dsimp [Gr]; rw [hcomb]; ring
  have hGr_bdd : ∀ r ∈ Ioo (1 / 2 : ℝ) 1, ∀ y : Sphere d, |Gr r y| ≤ C_G := by
    intro r hr y
    rw [hGr_symm r hr y]
    refine le_trans (abs_add_le _ _) (add_le_add (poissonExt_abs_le hd hφ.continuous hφ_le (by linarith [hr.1]) hr.2 y) ?_)
    have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hd1_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hd1_pos.le)
    rw [← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hint_y := newton_shell_inner hd (x := y.1) (by rw [norm_sphere_val y])
    have hcontK : Continuous (fun ζ : Sphere d => poissonKDerivR d r y ζ) :=
      continuous_poissonKDerivR_right (by linarith [hr.1]) hr.2 y
    have hcont_int : Continuous (fun ζ : Sphere d => ‖(r * poissonKDerivR d r y ζ) *
        (φ ζ.1 + φ (axisRefl y ζ.1) - 2 * φ y.1)‖) :=
      ((continuous_const.mul hcontK).mul
        (((hφ.continuous.comp continuous_subtype_val).add
          ((hφ.continuous.comp (axisRefl y).continuous).comp continuous_subtype_val)).sub continuous_const)).norm
    have hle : ∫ ζ : Sphere d, ‖(r * poissonKDerivR d r y ζ) * (φ ζ.1 + φ (axisRefl y ζ.1) - 2 * φ y.1)‖ ∂(σ d) ≤
        ∫ ζ : Sphere d, ((2 + 4 * ((d : ℝ) + 1)) * 2 ^ (((d : ℝ) + 1) / 2) * M2) *
          ‖y.1 - ζ.1‖ ^ (-((d : ℝ) - 1)) ∂(σ d) := by
      refine integral_mono_ae (hcont_int.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hint_y.1.const_mul _) ?_
      have hne : ∀ᵐ ζ ∂(σ d), ζ ≠ y := by rw [ae_iff]; simpa using sigma_singleton_eq_zero hd y
      filter_upwards [hne] with ζ hζ
      rw [Real.norm_eq_abs, abs_mul,
        show φ ζ.1 + φ (axisRefl y ζ.1) - 2 * φ y.1 = -(2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)) by ring, abs_neg]
      have hpos : 0 < ‖y.1 - ζ.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hζ (Subtype.ext h.symm)))
      calc |r * poissonKDerivR d r y ζ| * |2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)|
          ≤ ((2 + 4 * ((d : ℝ) + 1)) * 2 ^ (((d : ℝ) + 1) / 2) / ‖y.1 - ζ.1‖ ^ (d + 1)) *
            (M2 * ‖y.1 - ζ.1‖ ^ 2) := mul_le_mul (abs_mul_poissonKDerivR_le hr.1.le hr.2 y ζ hζ.symm) (hM2 y ζ) (abs_nonneg _) (by positivity)
        _ = ((2 + 4 * ((d : ℝ) + 1)) * 2 ^ (((d : ℝ) + 1) / 2) * M2) *
            (‖y.1 - ζ.1‖ ^ 2 / ‖y.1 - ζ.1‖ ^ (d + 1)) := by ring
        _ = ((2 + 4 * ((d : ℝ) + 1)) * 2 ^ (((d : ℝ) + 1) / 2) * M2) * ‖y.1 - ζ.1‖ ^ (-((d : ℝ) - 1)) := by
            congr 1
            rw [← Real.rpow_natCast ‖y.1 - ζ.1‖ 2, ← Real.rpow_natCast ‖y.1 - ζ.1‖ (d + 1), ← Real.rpow_sub hpos]
            congr 1; push_cast; ring
    refine le_trans hle ?_
    rw [integral_const_mul, hint_y.2, mul_one]
  have hGr_meas : ∀ r ∈ Ioo (1 / 2 : ℝ) 1, Measurable (Gr r) := fun r hr =>
    (measurable_poissonExt hφ.continuous (by linarith [hr.1]) hr.2).add
      (measurable_const.mul (measurable_poissonKDerivR_int hφ.continuous (by linarith [hr.1]) hr.2))
  -- Single-point identity at fixed `r ∈ (1/2, 1)`
  have hsingle_r : ∀ r ∈ Ioo (1 / 2 : ℝ) 1, ∀ w : Sphere d,
      poissonExt d φ r w - ∫ ζ : Sphere d, φ ζ.1 ∂(σ d) =
        ∫ y : Sphere d, (‖y.1 - w.1‖ ^ (-((d : ℝ) - 1)) - 1) * Gr r y ∂(σ d) := by
    intro r hr w
    have hint_w : Integrable (fun y : Sphere d => ‖y.1 - w.1‖ ^ (-((d : ℝ) - 1))) (σ d) :=
      (newton_shell_inner hd (x := w.1) (by rw [norm_sphere_val w])).1.congr
        (Eventually.of_forall fun y => by dsimp only; rw [norm_sub_rev])
    have hfub : ∀ t ∈ Ioo (0 : ℝ) 1,
        ∫ ζ : Sphere d, ‖t • ζ.1 - w.1‖ ^ (-((d : ℝ) - 1)) * φ ζ.1 ∂(σ d) =
          ∫ y : Sphere d, ‖y.1 - w.1‖ ^ (-((d : ℝ) - 1)) * poissonExt d φ t y ∂(σ d) := by
      intro t ht
      have htn : ∀ ζ : Sphere d, ‖t • ζ.1‖ < 1 := fun ζ => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, norm_sphere_val ζ, mul_one]; exact ht.2
      have hrew_lhs : ∀ ζ : Sphere d, ‖t • ζ.1 - w.1‖ ^ (-((d : ℝ) - 1)) * φ ζ.1 =
          ∫ y : Sphere d, (poissonK d (t • y.1) ζ.1 * φ ζ.1) * ‖y.1 - w.1‖ ^ (-((d : ℝ) - 1)) ∂(σ d) := by
        intro ζ
        rw [← (poisson_newton_kernel hd (htn ζ) (by rw [norm_sphere_val w])).2, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [poissonK_symm_sphere t ζ y]; ring)
      simp_rw [hrew_lhs]
      have hcont_Kφ : Continuous (fun p : Sphere d × Sphere d => poissonK d (t • p.2.1) p.1.1 * φ p.1.1) :=
        ((continuous_poissonK_pair ht.1.le ht.2).comp (continuous_snd.prodMk continuous_fst)).mul
          (hφ.continuous.comp (continuous_subtype_val.comp continuous_fst))
      obtain ⟨pM, _, hpM⟩ := (isCompact_univ : IsCompact (univ : Set (Sphere d × Sphere d))).exists_isMaxOn
        ⟨(e0 d, e0 d), mem_univ _⟩ hcont_Kφ.abs.continuousOn
      have hint_prod : Integrable (fun p : Sphere d × Sphere d =>
          (poissonK d (t • p.2.1) p.1.1 * φ p.1.1) * ‖p.2.1 - w.1‖ ^ (-((d : ℝ) - 1))) ((σ d).prod (σ d)) := by
        refine ((integrable_const |poissonK d (t • pM.2.1) pM.1.1 * φ pM.1.1|).mul_prod hint_w).mono'
          (hcont_Kφ.measurable.mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        have hle : |poissonK d (t • p.2.1) p.1.1 * φ p.1.1| ≤ |poissonK d (t • pM.2.1) pM.1.1 * φ pM.1.1| :=
          hpM (mem_univ p)
        exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg _) _)
      rw [integral_integral_swap hint_prod]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp_rw [mul_comm _ (‖y.1 - w.1‖ ^ (-((d : ℝ) - 1)))]
      rw [integral_const_mul]; rfl
    let ε : ℝ := min (r / 2) ((1 - r) / 2)
    have hε : 0 < ε := lt_min (by linarith [hr.1]) (by linarith [hr.2])
    let δ : ℝ := (1 - r) / 2
    have hδ : 0 < δ := half_pos (by linarith [hr.2])
    have hder_lhs : HasDerivAt (fun t : ℝ => ∫ ζ : Sphere d, ‖t • ζ.1 - w.1‖ ^ (-((d : ℝ) - 1)) * φ ζ.1 ∂(σ d))
        (∫ ζ : Sphere d, (-((d : ℝ) - 1) * (r - inner ℝ ζ.1 w.1) *
          (‖r • ζ.1 - w.1‖ ^ 2) ^ (-((d : ℝ) + 1) / 2)) * φ ζ.1 ∂(σ d)) r := by
      let B1 : ℝ := ((d : ℝ) - 1) * 2 * (δ ^ 2) ^ (-((d : ℝ) + 1) / 2) * Mφ
      have hcont_r : Continuous (fun ζ : Sphere d => ‖r • ζ.1 - w.1‖ ^ (-((d : ℝ) - 1)) * φ ζ.1) :=
        (((continuous_subtype_val.const_smul r).sub continuous_const).norm.rpow_const fun ζ =>
          Or.inl (ne_of_gt (lt_of_lt_of_le (by linarith [hr.2])
            (norm_sub_smul_pos (by linarith [hr.1]) hr.2 ζ w)))).mul
          (hφ.continuous.comp continuous_subtype_val)
      have hDpos_r : ∀ ζ : Sphere d, 0 < ‖r • ζ.1 - w.1‖ ^ 2 := fun ζ =>
        sq_pos_of_pos (lt_of_lt_of_le (by linarith [hr.2]) (norm_sub_smul_pos (by linarith [hr.1]) hr.2 ζ w))
      have hcont_r' : Continuous (fun ζ : Sphere d =>
          (-((d : ℝ) - 1) * (r - inner ℝ ζ.1 w.1) * (‖r • ζ.1 - w.1‖ ^ 2) ^ (-((d : ℝ) + 1) / 2)) * φ ζ.1) :=
        (((continuous_const.mul (continuous_const.sub (continuous_subtype_val.inner continuous_const))).mul
          ((((continuous_subtype_val.const_smul r).sub continuous_const).norm.pow 2).rpow_const
            fun ζ => Or.inl (hDpos_r ζ).ne')).mul
          (hφ.continuous.comp continuous_subtype_val))
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun t (ζ : Sphere d) => ‖t • ζ.1 - w.1‖ ^ (-((d : ℝ) - 1)) * φ ζ.1)
        (F' := fun t (ζ : Sphere d) =>
          (-((d : ℝ) - 1) * (t - inner ℝ ζ.1 w.1) * (‖t • ζ.1 - w.1‖ ^ 2) ^ (-((d : ℝ) + 1) / 2)) * φ ζ.1)
        (Metric.ball_mem_nhds r hε)
        (by
          filter_upwards [Ioo_mem_nhds (by linarith [hr.1] : 0 < r) hr.2] with t ht
          have hct : Continuous (fun ζ : Sphere d => ‖t • ζ.1 - w.1‖ ^ (-((d : ℝ) - 1)) * φ ζ.1) :=
            (((continuous_subtype_val.const_smul t).sub continuous_const).norm.rpow_const fun ζ =>
              Or.inl (ne_of_gt (lt_of_lt_of_le (by linarith [ht.2]) (norm_sub_smul_pos ht.1.le ht.2 ζ w)))).mul
              (hφ.continuous.comp continuous_subtype_val)
          exact hct.aestronglyMeasurable)
        (hcont_r.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        hcont_r'.aestronglyMeasurable
        (Eventually.of_forall fun ζ t ht => by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
          have ht0 : 0 < t := by have : ε ≤ r / 2 := min_le_left _ _; linarith [hr.1]
          have ht1 : t ≤ 1 - δ := by have : ε ≤ (1 - r) / 2 := min_le_right _ _; dsimp [δ]; linarith
          have hDge : δ ^ 2 ≤ ‖t • ζ.1 - w.1‖ ^ 2 := by
            rw [norm_sub_smul_sphere_sq]; nlinarith [sq_le_sq' (by linarith) (show δ ≤ 1 - t by linarith), sq_nonneg ‖ζ.1 - w.1‖]
          have hDpos : 0 < ‖t • ζ.1 - w.1‖ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hδ) hDge
          have hcs : |inner ℝ ζ.1 w.1| ≤ 1 := by
            have := abs_real_inner_le_norm ζ.1 w.1; rwa [norm_sphere_val ζ, norm_sphere_val w, mul_one] at this
          have htu : |t - inner ℝ ζ.1 w.1| ≤ 2 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hcs]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
            abs_of_nonneg (by linarith), abs_of_pos (Real.rpow_pos_of_pos hDpos _)]
          have hpow : (‖t • ζ.1 - w.1‖ ^ 2) ^ (-((d : ℝ) + 1) / 2) ≤ (δ ^ 2) ^ (-((d : ℝ) + 1) / 2) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hδ) hDge (by linarith)
          have hd1_nn : 0 ≤ (d : ℝ) - 1 := by linarith
          have hδ_pow_nn : 0 ≤ (δ ^ 2) ^ (-((d : ℝ) + 1) / 2) := Real.rpow_nonneg (sq_nonneg δ) _
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left htu hd1_nn) hpow
            (Real.rpow_pos_of_pos hDpos _).le (by positivity))
            (hφ_le ζ) (abs_nonneg _) (by positivity))
        (integrable_const B1)
        (Eventually.of_forall fun ζ t ht => by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
          have ht0 : 0 < t := by have : ε ≤ r / 2 := min_le_left _ _; linarith [hr.1]
          have ht1 : t < 1 := by have : ε ≤ (1 - r) / 2 := min_le_right _ _; linarith [hr.2]
          have hD_eq : ∀ s : ℝ, ‖s • ζ.1 - w.1‖ ^ 2 = s ^ 2 - 2 * s * inner ℝ ζ.1 w.1 + 1 := fun s => by
            rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sphere_val ζ,
              norm_sphere_val w, one_pow, mul_one, inner_smul_left]; simp only [conj_trivial]; ring
          have hDpos : 0 < t ^ 2 - 2 * t * inner ℝ ζ.1 w.1 + 1 := by
            rw [← hD_eq t]; exact sq_pos_of_pos (lt_of_lt_of_le (by linarith) (norm_sub_smul_pos ht0.le ht1 ζ w))
          have hrew : (fun s : ℝ => ‖s • ζ.1 - w.1‖ ^ (-((d : ℝ) - 1)) * φ ζ.1) =ᶠ[𝓝 t]
              fun s : ℝ => (s ^ 2 - 2 * s * inner ℝ ζ.1 w.1 + 1) ^ (-((d : ℝ) - 1) / 2) * φ ζ.1 := by
            filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
            have hspos : 0 < ‖s • ζ.1 - w.1‖ := lt_of_lt_of_le (by linarith [hs.2]) (norm_sub_smul_pos hs.1.le hs.2 ζ w)
            rw [← Real.sqrt_sq hspos.le, hD_eq s, Real.sqrt_eq_rpow,
              ← Real.rpow_mul (by rw [← hD_eq s]; positivity)]
            congr 2; ring
          refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
          have hbase : HasDerivAt (fun s : ℝ => s ^ 2 - 2 * s * inner ℝ ζ.1 w.1 + 1)
              (2 * (t - inner ℝ ζ.1 w.1)) t := by
            have h0 : HasDerivAt (fun s : ℝ => s ^ 2 - 2 * s * inner ℝ ζ.1 w.1 + 1)
                (((2 : ℕ) : ℝ) * t ^ (2 - 1) - 2 * 1 * inner ℝ ζ.1 w.1 + 0) t :=
              ((hasDerivAt_pow 2 t).sub (((hasDerivAt_id t).const_mul 2).mul_const (inner ℝ ζ.1 w.1))).add
                (hasDerivAt_const t 1)
            convert h0 using 1; ring
          have hpow := (hbase.rpow_const (Or.inl hDpos.ne') (p := -((d : ℝ) - 1) / 2)).mul_const (φ ζ.1)
          convert hpow using 1
          rw [hD_eq t, show -((d : ℝ) - 1) / 2 - 1 = -((d : ℝ) + 1) / 2 by ring]; ring)).2
    have hder_rhs : HasDerivAt (fun t : ℝ => ∫ y : Sphere d, ‖y.1 - w.1‖ ^ (-((d : ℝ) - 1)) * poissonExt d φ t y ∂(σ d))
        (∫ y : Sphere d, ‖y.1 - w.1‖ ^ (-((d : ℝ) - 1)) *
          (∫ ζ : Sphere d, poissonKDerivR d r y ζ * φ ζ.1 ∂(σ d)) ∂(σ d)) r := by
      let B3 : ℝ := (2 * 4 + ((d : ℝ) + 1) * 4) / (δ ^ 2) ^ (((d : ℝ) + 3) / 2) * Mφ
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun t (y : Sphere d) => ‖y.1 - w.1‖ ^ (-((d : ℝ) - 1)) * poissonExt d φ t y)
        (F' := fun t (y : Sphere d) => ‖y.1 - w.1‖ ^ (-((d : ℝ) - 1)) *
          ∫ ζ : Sphere d, poissonKDerivR d t y ζ * φ ζ.1 ∂(σ d))
        (Metric.ball_mem_nhds r hε)
        (by
          filter_upwards [Ioo_mem_nhds (by linarith [hr.1] : 0 < r) hr.2] with t ht
          exact ((by fun_prop : Measurable (fun y : Sphere d => ‖y.1 - w.1‖ ^ (-((d : ℝ) - 1)))).mul
            (measurable_poissonExt hφ.continuous ht.1.le ht.2)).aestronglyMeasurable)
        ((hint_w.mul_const Mφ).mono'
          (((by fun_prop : Measurable (fun y : Sphere d => ‖y.1 - w.1‖ ^ (-((d : ℝ) - 1)))).mul
            (measurable_poissonExt hφ.continuous (by linarith [hr.1]) hr.2)).aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact mul_le_mul_of_nonneg_left (poissonExt_abs_le hd hφ.continuous hφ_le (by linarith [hr.1]) hr.2 y)
              (Real.rpow_nonneg (norm_nonneg _) _)))
        (((by fun_prop : Measurable (fun y : Sphere d => ‖y.1 - w.1‖ ^ (-((d : ℝ) - 1)))).mul
          (measurable_poissonKDerivR_int hφ.continuous (by linarith [hr.1]) hr.2)).aestronglyMeasurable)
        (Eventually.of_forall fun y t ht => by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
          have ht0 : 0 < t := by have : ε ≤ r / 2 := min_le_left _ _; linarith [hr.1]
          have ht1 : t ≤ 1 - δ := by have : ε ≤ (1 - r) / 2 := min_le_right _ _; dsimp [δ]; linarith
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _)
          rw [← Real.norm_eq_abs]
          have hle := norm_integral_le_of_norm_le_const (μ := σ d) (C := B3) (Eventually.of_forall fun ζ => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (poissonKDerivR_unif_bound ht0 ht1 hδ y ζ) (hφ_le ζ) (abs_nonneg _) (by positivity))
          simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using hle)
        (hint_w.mul_const B3)
        (Eventually.of_forall fun y t ht => by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
          have ht0 : 0 < t := by have : ε ≤ r / 2 := min_le_left _ _; linarith [hr.1]
          have ht1 : t < 1 := by have : ε ≤ (1 - r) / 2 := min_le_right _ _; linarith [hr.2]
          exact (hasDerivAt_poissonExt hφ.continuous hφ_le ht0 ht1 y).const_mul _)).2
    have hder_eq := (hder_lhs.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds (by linarith [hr.1] : 0 < r) hr.2] with t ht
      exact (hfub t ht).symm)).unique hder_rhs
    -- Combine: `poissonExt d φ r w = ∫ y, ‖y - w‖^(-(d-1)) * Gr r y`
    have hP_eq : poissonExt d φ r w = ∫ y : Sphere d, ‖y.1 - w.1‖ ^ (-((d : ℝ) - 1)) * Gr r y ∂(σ d) := by
      have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
      have hlhs_comb : poissonExt d φ r w =
          (∫ ζ : Sphere d, ‖r • ζ.1 - w.1‖ ^ (-((d : ℝ) - 1)) * φ ζ.1 ∂(σ d)) +
          (2 / ((d : ℝ) - 1)) * r *
            (∫ ζ : Sphere d, (-((d : ℝ) - 1) * (r - inner ℝ ζ.1 w.1) *
              (‖r • ζ.1 - w.1‖ ^ 2) ^ (-((d : ℝ) + 1) / 2)) * φ ζ.1 ∂(σ d)) := by
        rw [← integral_const_mul]
        have hintA : Integrable (fun ζ : Sphere d => ‖r • ζ.1 - w.1‖ ^ (-((d : ℝ) - 1)) * φ ζ.1) (σ d) :=
          ((((continuous_subtype_val.const_smul r).sub continuous_const).norm.rpow_const fun ζ =>
            Or.inl (ne_of_gt (lt_of_lt_of_le (by linarith [hr.2])
              (norm_sub_smul_pos (by linarith [hr.1]) hr.2 ζ w)))).mul
            (hφ.continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hDpos : ∀ ζ : Sphere d, 0 < ‖r • ζ.1 - w.1‖ ^ 2 := fun ζ =>
          sq_pos_of_pos (lt_of_lt_of_le (by linarith [hr.2]) (norm_sub_smul_pos (by linarith [hr.1]) hr.2 ζ w))
        have hcontB : Continuous (fun ζ : Sphere d =>
            (2 / ((d : ℝ) - 1)) * r *
              ((-((d : ℝ) - 1) * (r - inner ℝ ζ.1 w.1) *
                (‖r • ζ.1 - w.1‖ ^ 2) ^ (-((d : ℝ) + 1) / 2)) * φ ζ.1)) :=
          continuous_const.mul (((continuous_const.mul (continuous_const.sub
            (continuous_subtype_val.inner continuous_const))).mul
          ((((continuous_subtype_val.const_smul r).sub continuous_const).norm.pow 2).rpow_const
            fun ζ => Or.inl (hDpos ζ).ne')).mul
          (hφ.continuous.comp continuous_subtype_val))
        have hintB : Integrable (fun ζ : Sphere d =>
            (2 / ((d : ℝ) - 1)) * r *
              ((-((d : ℝ) - 1) * (r - inner ℝ ζ.1 w.1) *
                (‖r • ζ.1 - w.1‖ ^ 2) ^ (-((d : ℝ) + 1) / 2)) * φ ζ.1)) (σ d) :=
          hcontB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [← integral_add hintA hintB]
        unfold poissonExt
        refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
        dsimp only
        rw [poissonK_symm_sphere r w ζ]; unfold poissonK
        have hpos : 0 < ‖r • ζ.1 - w.1‖ :=
          lt_of_lt_of_le (by linarith [hr.2]) (norm_sub_smul_pos (by linarith [hr.1]) hr.2 ζ w)
        have hDsq : ‖r • ζ.1 - w.1‖ ^ 2 = r ^ 2 - 2 * r * inner ℝ ζ.1 w.1 + 1 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sphere_val ζ,
            norm_sphere_val w, one_pow, mul_one, inner_smul_left]; simp only [conj_trivial]; ring
        have hp1 : ‖r • ζ.1 - w.1‖ ^ (-((d : ℝ) - 1)) =
            (‖r • ζ.1 - w.1‖ ^ 2) * (‖r • ζ.1 - w.1‖ ^ 2) ^ (-((d : ℝ) + 1) / 2) := by
          rw [← Real.rpow_one_add' (sq_nonneg _) (by linarith),
            ← Real.rpow_natCast ‖r • ζ.1 - w.1‖ 2, ← Real.rpow_mul hpos.le]
          congr 1; push_cast; ring
        have hp2 : (‖r • ζ.1 - w.1‖ ^ (d + 1))⁻¹ = (‖r • ζ.1 - w.1‖ ^ 2) ^ (-((d : ℝ) + 1) / 2) := by
          rw [← Real.rpow_natCast ‖r • ζ.1 - w.1‖ 2, ← Real.rpow_mul hpos.le]
          have hexp : ((2 : ℕ) : ℝ) * (-((d : ℝ) + 1) / 2) = -(((d + 1 : ℕ) : ℝ)) := by push_cast; ring
          rw [hexp, Real.rpow_neg hpos.le, Real.rpow_natCast]
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sphere_val ζ, one_pow, mul_one, div_eq_mul_inv, hp2, hp1]
        field_simp [hd1_ne]; rw [hDsq]; ring
      rw [hlhs_comb, hfub r ⟨by linarith [hr.1], hr.2⟩, hder_eq, ← integral_const_mul]
      have hintR1 : Integrable (fun y : Sphere d => ‖y.1 - w.1‖ ^ (-((d : ℝ) - 1)) * poissonExt d φ r y) (σ d) :=
        (hint_w.mul_const Mφ).mono'
          (((by fun_prop : Measurable (fun y : Sphere d => ‖y.1 - w.1‖ ^ (-((d : ℝ) - 1)))).mul
            (measurable_poissonExt hφ.continuous (by linarith [hr.1]) hr.2)).aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact mul_le_mul_of_nonneg_left (poissonExt_abs_le hd hφ.continuous hφ_le (by linarith [hr.1]) hr.2 y)
              (Real.rpow_nonneg (norm_nonneg _) _))
      let B4 : ℝ := (2 * 4 + ((d : ℝ) + 1) * 4) / (δ ^ 2) ^ (((d : ℝ) + 3) / 2) * Mφ
      have hintR2 : Integrable (fun y : Sphere d => (2 / ((d : ℝ) - 1)) * r *
          (‖y.1 - w.1‖ ^ (-((d : ℝ) - 1)) * ∫ ζ : Sphere d, poissonKDerivR d r y ζ * φ ζ.1 ∂(σ d))) (σ d) :=
        ((hint_w.mul_const B4).const_mul |(2 / ((d : ℝ) - 1)) * r|).mono'
          ((measurable_const.mul ((by fun_prop : Measurable (fun y : Sphere d => ‖y.1 - w.1‖ ^ (-((d : ℝ) - 1)))).mul
            (measurable_poissonKDerivR_int hφ.continuous (by linarith [hr.1]) hr.2))).aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            rw [← Real.norm_eq_abs]
            have hle := norm_integral_le_of_norm_le_const (μ := σ d) (C := B4) (Eventually.of_forall fun ζ => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (poissonKDerivR_unif_bound (by linarith [hr.1]) (by dsimp [δ]; linarith [hr.2]) hδ y ζ)
                (hφ_le ζ) (abs_nonneg _) (by positivity))
            simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using hle)
      rw [← integral_add hintR1 hintR2]
      refine integral_congr_ae (Eventually.of_forall fun y => by dsimp [Gr]; ring)
    have hGr_avg : ∫ y : Sphere d, Gr r y ∂(σ d) = ∫ ζ : Sphere d, φ ζ.1 ∂(σ d) := by
      have hP_avg : ∫ y : Sphere d, poissonExt d φ r y ∂(σ d) = ∫ ζ : Sphere d, φ ζ.1 ∂(σ d) := by
        unfold poissonExt
        rw [integral_integral_swap (((continuous_poissonK_pair (by linarith [hr.1]) hr.2).mul
          (hφ.continuous.comp (continuous_subtype_val.comp continuous_snd))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
        refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
        simp_rw [poissonK_symm_sphere r _ ζ]
        have hrn : ‖r • ζ.1‖ < 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hr.1]), norm_sphere_val ζ, mul_one]; exact hr.2
        rw [integral_mul_const, poisson_integral_eq_one hd hrn, one_mul]
      have hK_avg : ∫ y : Sphere d, (∫ ζ : Sphere d, poissonKDerivR d r y ζ * φ ζ.1 ∂(σ d)) ∂(σ d) = 0 := by
        rw [integral_integral_swap (((continuous_poissonKDerivR_pair (by linarith [hr.1]) hr.2).mul
          (hφ.continuous.comp (continuous_subtype_val.comp continuous_snd))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
        have hzero : ∀ ζ : Sphere d, ∫ y : Sphere d, poissonKDerivR d r y ζ * φ ζ.1 ∂(σ d) = 0 := fun ζ => by
          simp_rw [poissonKDerivR_symm r _ ζ]
          rw [integral_mul_const, integral_poissonKDerivR_eq_zero hd (by linarith [hr.1]) hr.2 ζ, zero_mul]
        simp [hzero]
      have hintP : Integrable (fun y : Sphere d => poissonExt d φ r y) (σ d) :=
        (integrable_const Mφ).mono'
          (measurable_poissonExt hφ.continuous (by linarith [hr.1]) hr.2).aestronglyMeasurable
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs]; exact poissonExt_abs_le hd hφ.continuous hφ_le (by linarith [hr.1]) hr.2 y)
      let B4 : ℝ := (2 * 4 + ((d : ℝ) + 1) * 4) / (δ ^ 2) ^ (((d : ℝ) + 3) / 2) * Mφ
      have hintK : Integrable (fun y : Sphere d => (2 / ((d : ℝ) - 1)) * r *
          ∫ ζ : Sphere d, poissonKDerivR d r y ζ * φ ζ.1 ∂(σ d)) (σ d) :=
        (integrable_const (|(2 / ((d : ℝ) - 1)) * r| * B4)).mono'
          (measurable_const.mul (measurable_poissonKDerivR_int hφ.continuous (by linarith [hr.1]) hr.2)).aestronglyMeasurable
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [← Real.norm_eq_abs]
            have hle := norm_integral_le_of_norm_le_const (μ := σ d)
              (f := fun ζ : Sphere d => poissonKDerivR d r y ζ * φ ζ.1) (C := B4)
              (Eventually.of_forall fun ζ => by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul (poissonKDerivR_unif_bound (by linarith [hr.1]) (by dsimp [δ]; linarith [hr.2]) hδ y ζ)
                  (hφ_le ζ) (abs_nonneg _) (by positivity))
            simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using hle)
      dsimp [Gr]
      rw [integral_add hintP hintK, integral_const_mul, hP_avg, hK_avg, mul_zero, add_zero]
    have hint_Gr : Integrable (Gr r) (σ d) :=
      (integrable_const C_G).mono' (hGr_meas r hr).aestronglyMeasurable
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hGr_bdd r hr y)
    have hint_wGr : Integrable (fun y : Sphere d => ‖y.1 - w.1‖ ^ (-((d : ℝ) - 1)) * Gr r y) (σ d) :=
      (hint_w.mul_const C_G).mono' (hint_w.aestronglyMeasurable.mul hint_Gr.aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact mul_le_mul_of_nonneg_left (hGr_bdd r hr y) (Real.rpow_nonneg (norm_nonneg _) _))
    rw [hP_eq, ← hGr_avg, ← integral_sub hint_wGr hint_Gr]
    refine integral_congr_ae (Eventually.of_forall fun y => by ring)
  -- Take `rn n = 1 - (1/4)/(n+1) → 1⁻`
  let rn : ℕ → ℝ := fun n => 1 - (1 / 4 : ℝ) / ((n : ℝ) + 1)
  have hrn_mem : ∀ n, rn n ∈ Ioo (1 / 2 : ℝ) 1 := fun n => by
    dsimp [rn]
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have h1 : (1 / 4 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 4 := div_le_self (by norm_num) hn
    have h2 : 0 < (1 / 4 : ℝ) / ((n : ℝ) + 1) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hrn_tend : Tendsto rn atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => (hrn_mem n).2⟩
    have h0 : Tendsto (fun n : ℕ => (1 / 4 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [rn] using tendsto_const_nhds.sub h0
  have hGr_tend : ∀ y : Sphere d, Tendsto (fun n => Gr (rn n) y) atTop (nhds (G_op d φ y)) := by
    intro y
    have h1 : Tendsto (fun n => poissonExt d φ (rn n) y) atTop (nhds (φ y.1)) :=
      (tendsto_poissonExt_one hd hφ.continuous y).comp hrn_tend
    have h2 : Tendsto (fun n => (1 / ((d : ℝ) - 1)) *
        ∫ ζ : Sphere d, (rn n * poissonKDerivR d (rn n) y ζ) *
          (φ ζ.1 + φ (axisRefl y ζ.1) - 2 * φ y.1) ∂(σ d)) atTop
        (nhds ((2 / ((d : ℝ) - 1)) *
          ∫ ζ : Sphere d, (2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)) / ‖y.1 - ζ.1‖ ^ (d + 1) ∂(σ d))) := by
      have hrhs_rew : (2 / ((d : ℝ) - 1)) *
          ∫ ζ : Sphere d, (2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)) / ‖y.1 - ζ.1‖ ^ (d + 1) ∂(σ d) =
          (1 / ((d : ℝ) - 1)) *
            ∫ ζ : Sphere d, ((-2) / ‖y.1 - ζ.1‖ ^ (d + 1)) *
              (φ ζ.1 + φ (axisRefl y ζ.1) - 2 * φ y.1) ∂(σ d) := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ζ => by ring)
      rw [hrhs_rew]
      refine Tendsto.const_mul _ ?_
      have hint_y := (newton_shell_inner hd (x := y.1) (by rw [norm_sphere_val y])).1
      refine tendsto_integral_of_dominated_convergence
        (fun ζ => ((2 + 4 * ((d : ℝ) + 1)) * 2 ^ (((d : ℝ) + 1) / 2) * M2) * ‖y.1 - ζ.1‖ ^ (-((d : ℝ) - 1)))
        (fun n => ((continuous_const.mul
          (continuous_poissonKDerivR_right (by linarith [(hrn_mem n).1]) (hrn_mem n).2 y)).mul
          (((hφ.continuous.comp continuous_subtype_val).add
            ((hφ.continuous.comp (axisRefl y).continuous).comp continuous_subtype_val)).sub
            continuous_const)).aestronglyMeasurable)
        (hint_y.const_mul _) ?_ ?_
      · intro n
        have hne : ∀ᵐ ζ ∂(σ d), ζ ≠ y := by rw [ae_iff]; simpa using sigma_singleton_eq_zero hd y
        filter_upwards [hne] with ζ hζ
        rw [Real.norm_eq_abs, abs_mul,
          show φ ζ.1 + φ (axisRefl y ζ.1) - 2 * φ y.1 = -(2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)) by ring, abs_neg]
        have hpos : 0 < ‖y.1 - ζ.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hζ (Subtype.ext h.symm)))
        calc |rn n * poissonKDerivR d (rn n) y ζ| * |2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)|
            ≤ ((2 + 4 * ((d : ℝ) + 1)) * 2 ^ (((d : ℝ) + 1) / 2) / ‖y.1 - ζ.1‖ ^ (d + 1)) *
              (M2 * ‖y.1 - ζ.1‖ ^ 2) := mul_le_mul (abs_mul_poissonKDerivR_le (hrn_mem n).1.le (hrn_mem n).2 y ζ hζ.symm)
                (hM2 y ζ) (abs_nonneg _) (by positivity)
          _ = ((2 + 4 * ((d : ℝ) + 1)) * 2 ^ (((d : ℝ) + 1) / 2) * M2) *
              (‖y.1 - ζ.1‖ ^ 2 / ‖y.1 - ζ.1‖ ^ (d + 1)) := by ring
          _ = ((2 + 4 * ((d : ℝ) + 1)) * 2 ^ (((d : ℝ) + 1) / 2) * M2) * ‖y.1 - ζ.1‖ ^ (-((d : ℝ) - 1)) := by
              congr 1
              rw [← Real.rpow_natCast ‖y.1 - ζ.1‖ 2, ← Real.rpow_natCast ‖y.1 - ζ.1‖ (d + 1), ← Real.rpow_sub hpos]
              congr 1; push_cast; ring
      · have hne : ∀ᵐ ζ ∂(σ d), ζ ≠ y := by rw [ae_iff]; simpa using sigma_singleton_eq_zero hd y
        filter_upwards [hne] with ζ hζ
        have hpos : 0 < ‖y.1 - ζ.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hζ (Subtype.ext h.symm)))
        have hr1 : Tendsto rn atTop (nhds 1) := tendsto_nhds_of_tendsto_nhdsWithin hrn_tend
        have hDlim : Tendsto (fun n => ‖rn n • y.1 - ζ.1‖ ^ 2) atTop (nhds (‖y.1 - ζ.1‖ ^ 2)) := by
          simpa using (((hr1.smul_const y.1).sub tendsto_const_nhds).norm.pow 2)
        have hnum : Tendsto (fun n => rn n * (-2 * rn n * ‖rn n • y.1 - ζ.1‖ ^ 2 -
            ((d : ℝ) + 1) * (1 - rn n ^ 2) * (rn n - inner ℝ y.1 ζ.1))) atTop
            (nhds (1 * (-2 * 1 * ‖y.1 - ζ.1‖ ^ 2 -
              ((d : ℝ) + 1) * (1 - 1 ^ 2) * (1 - inner ℝ y.1 ζ.1)))) :=
          hr1.mul (((tendsto_const_nhds.mul hr1).mul hDlim).sub
            (((tendsto_const_nhds.mul (tendsto_const_nhds.sub (hr1.pow 2)))).mul
              (hr1.sub tendsto_const_nhds)))
        have hden : Tendsto (fun n => (‖rn n • y.1 - ζ.1‖ ^ 2) ^ (((d : ℝ) + 3) / 2)) atTop
            (nhds ((‖y.1 - ζ.1‖ ^ 2) ^ (((d : ℝ) + 3) / 2))) :=
          hDlim.rpow_const (Or.inl (sq_pos_of_pos hpos).ne')
        have hdiv := hnum.div hden (Real.rpow_pos_of_pos (sq_pos_of_pos hpos) _).ne'
        have hsimp : 1 * (-2 * 1 * ‖y.1 - ζ.1‖ ^ 2 - ((d : ℝ) + 1) * (1 - 1 ^ 2) * (1 - inner ℝ y.1 ζ.1)) /
            (‖y.1 - ζ.1‖ ^ 2) ^ (((d : ℝ) + 3) / 2) = (-2) / ‖y.1 - ζ.1‖ ^ (d + 1) := by
          have h1' : 1 * (-2 * 1 * ‖y.1 - ζ.1‖ ^ 2 - ((d : ℝ) + 1) * (1 - 1 ^ 2) * (1 - inner ℝ y.1 ζ.1)) =
              -2 * ‖y.1 - ζ.1‖ ^ 2 := by ring
          rw [h1', ← Real.rpow_natCast ‖y.1 - ζ.1‖ 2, ← Real.rpow_mul hpos.le, mul_div_assoc, ← Real.rpow_sub hpos]
          have hexp : ((2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) * (((d : ℝ) + 3) / 2) = -(((d + 1 : ℕ) : ℝ)) := by
            push_cast; ring
          rw [hexp, Real.rpow_neg hpos.le, Real.rpow_natCast, div_eq_mul_inv]
        rw [hsimp] at hdiv
        have hKlim : Tendsto (fun n => rn n * poissonKDerivR d (rn n) y ζ) atTop
            (nhds ((-2) / ‖y.1 - ζ.1‖ ^ (d + 1))) := by
          refine hdiv.congr fun n => ?_
          dsimp only [Pi.div_apply]
          unfold poissonKDerivR; ring
        exact hKlim.mul_const _
    have heq_n : ∀ n, Gr (rn n) y = poissonExt d φ (rn n) y + (1 / ((d : ℝ) - 1)) *
        ∫ ζ : Sphere d, (rn n * poissonKDerivR d (rn n) y ζ) *
          (φ ζ.1 + φ (axisRefl y ζ.1) - 2 * φ y.1) ∂(σ d) := fun n => hGr_symm (rn n) (hrn_mem n) y
    simp_rw [heq_n]
    exact h1.add h2
  let Udiff : Sphere d → ℝ := fun y => (∑ j : Fin N, ‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1))) - (N : ℝ)
  have hUdiff_int : Integrable Udiff (σ d) :=
    (integrable_finsetSum Finset.univ fun j _ =>
      (newton_shell_inner hd (x := (x j).1) (by rw [norm_sphere_val (x j)])).1.congr
        (Eventually.of_forall fun y => by rw [norm_sub_rev])).sub (integrable_const _)
  have hsum_n : ∀ n, (∑ j : Fin N, poissonExt d φ (rn n) (x j)) - (N : ℝ) * ∫ y : Sphere d, φ y.1 ∂(σ d) =
      ∫ y : Sphere d, Udiff y * Gr (rn n) y ∂(σ d) := by
    intro n
    have h1 : (∑ j : Fin N, poissonExt d φ (rn n) (x j)) - (N : ℝ) * ∫ y : Sphere d, φ y.1 ∂(σ d) =
        ∑ j : Fin N, (poissonExt d φ (rn n) (x j) - ∫ y : Sphere d, φ y.1 ∂(σ d)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h1]
    simp_rw [fun j => hsingle_r (rn n) (hrn_mem n) (x j)]
    have hint_j : ∀ j : Fin N, Integrable (fun y : Sphere d =>
        (‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1)) - 1) * Gr (rn n) y) (σ d) := fun j => by
      have hw : Integrable (fun y : Sphere d => ‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1)) - 1) (σ d) :=
        ((newton_shell_inner hd (x := (x j).1) (by rw [norm_sphere_val (x j)])).1.congr
          (Eventually.of_forall fun y => by rw [norm_sub_rev])).sub (integrable_const 1)
      refine (hw.norm.mul_const C_G).mono'
        (hw.aestronglyMeasurable.mul (hGr_meas (rn n) (hrn_mem n)).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hGr_bdd (rn n) (hrn_mem n) y) (norm_nonneg _))
    rw [← integral_finsetSum Finset.univ (fun j _ => hint_j j)]
    refine integral_congr_ae (Eventually.of_forall fun y => by
      dsimp only [Udiff]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one])
  have htend_lhs : Tendsto (fun n => (∑ j : Fin N, poissonExt d φ (rn n) (x j)) -
      (N : ℝ) * ∫ y : Sphere d, φ y.1 ∂(σ d)) atTop
      (nhds ((∑ j : Fin N, φ (x j).1) - (N : ℝ) * ∫ y : Sphere d, φ y.1 ∂(σ d))) :=
    (tendsto_finsetSum Finset.univ fun j _ =>
      (tendsto_poissonExt_one hd hφ.continuous (x j)).comp hrn_tend).sub tendsto_const_nhds
  have htend_rhs : Tendsto (fun n => ∫ y : Sphere d, Udiff y * Gr (rn n) y ∂(σ d)) atTop
      (nhds (∫ y : Sphere d, Udiff y * G_op d φ y ∂(σ d))) :=
    tendsto_integral_of_dominated_convergence (fun y => ‖Udiff y‖ * C_G)
      (fun n => hUdiff_int.aestronglyMeasurable.mul (hGr_meas (rn n) (hrn_mem n)).aestronglyMeasurable)
      (hUdiff_int.norm.mul_const C_G)
      (fun n => Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hGr_bdd (rn n) (hrn_mem n) y) (norm_nonneg _))
      (Eventually.of_forall fun y => tendsto_const_nhds.mul (hGr_tend y))
  simp_rw [hsum_n] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Away from the support of `φ`, `G_op d φ y = -(4 / (d - 1)) * ∫ φ(ζ) / ‖y - ζ‖^{d+1} dσ(ζ)`. -/
theorem G_op_eq_outside {d : ℕ} (_hd : 2 ≤ d) {φ : E d → ℝ} (hφ : Continuous φ)
    {y : Sphere d} {δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ ζ : Sphere d, ‖y.1 - ζ.1‖ < δ → φ ζ.1 = 0) :
    G_op d φ y = -(4 / ((d : ℝ) - 1)) * ∫ ζ : Sphere d, φ ζ.1 / ‖y.1 - ζ.1‖ ^ (d + 1) ∂(σ d) := by
  have hy0 : φ y.1 = 0 := hsupp y (by simpa using hδ)
  have hrefl : ∫ ζ : Sphere d, φ (axisRefl y ζ.1) / ‖y.1 - ζ.1‖ ^ (d + 1) ∂(σ d) =
      ∫ ζ : Sphere d, φ ζ.1 / ‖y.1 - ζ.1‖ ^ (d + 1) ∂(σ d) := by
    rw [← (measurePreserving_restrictSphere (axisRefl y)).integral_comp (restrictSphere (axisRefl y)).measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    change φ (axisRefl y (axisRefl y ζ.1)) / ‖y.1 - axisRefl y ζ.1‖ ^ (d + 1) = _
    rw [axisRefl_invol, axisRefl_dist_self]
  have hint1 : Integrable (fun ζ : Sphere d => φ ζ.1 / ‖y.1 - ζ.1‖ ^ (d + 1)) (σ d) := by
    obtain ⟨yM, _, hyM⟩ := (isCompact_univ : IsCompact (univ : Set (Sphere d))).exists_isMaxOn
      ⟨e0 d, mem_univ _⟩ (hφ.comp continuous_subtype_val).abs.continuousOn
    let Mφ : ℝ := |φ yM.1| + 1
    refine (integrable_const (Mφ / δ ^ (d + 1))).mono'
      ((hφ.measurable.comp continuous_subtype_val.measurable).div (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun ζ => ?_)
    by_cases hnear : ‖y.1 - ζ.1‖ < δ
    · rw [hsupp ζ hnear, zero_div, norm_zero]; positivity
    · have hfar : δ ≤ ‖y.1 - ζ.1‖ := le_of_not_gt hnear
      have hle : |φ ζ.1| ≤ |φ yM.1| := hyM (mem_univ ζ)
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact div_le_div₀ (by positivity) (by dsimp [Mφ]; linarith)
        (pow_pos hδ _) (pow_le_pow_left₀ hδ.le hfar _)
  have hint2 : Integrable (fun ζ : Sphere d => φ (axisRefl y ζ.1) / ‖y.1 - ζ.1‖ ^ (d + 1)) (σ d) := by
    have h := ((measurePreserving_restrictSphere (axisRefl y)).integrable_comp_emb
      (restrictSphere (axisRefl y)).measurableEmbedding).mpr hint1
    refine h.congr (Eventually.of_forall fun ζ => ?_)
    change φ (axisRefl y ζ.1) / ‖y.1 - axisRefl y ζ.1‖ ^ (d + 1) = _
    rw [axisRefl_dist_self]
  unfold G_op
  rw [hy0, zero_add]
  have hrew : ∀ ζ : Sphere d, (2 * 0 - φ ζ.1 - φ (axisRefl y ζ.1)) / ‖y.1 - ζ.1‖ ^ (d + 1) =
      -(φ ζ.1 / ‖y.1 - ζ.1‖ ^ (d + 1) + φ (axisRefl y ζ.1) / ‖y.1 - ζ.1‖ ^ (d + 1)) := fun _ => by ring
  simp_rw [hrew]
  rw [integral_neg, integral_add hint1 hint2, hrefl]
  ring

/-- Pointwise bound on `G_op` for an `r`-scale `C^2` test `φ`, giving coarse bound (12) immediately. -/
theorem G_op_near_bound {d : ℕ} (hd : 2 ≤ d) {φ : E d → ℝ} (hφ : ContDiff ℝ 2 φ)
    {r B : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hB : 0 ≤ B)
    (h0 : ∀ x : E d, |φ x| ≤ B)
    (h1 : ∀ x : E d, ‖fderiv ℝ φ x‖ ≤ B * r⁻¹)
    (h2 : ∀ x : E d, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ B * r ^ (-2 : ℝ)) :
    ∀ y : Sphere d, |G_op d φ y| ≤ (1 + 12 / (((d : ℝ) - 1) * capA d 2)) * B * r⁻¹ := by
  intro y
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr_le : r⁻¹ ≤ r ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast, sq,
      mul_inv, le_mul_iff_one_le_left (inv_pos.mpr hr)]
    exact (one_le_inv₀ hr).mpr hr1
  have h2diff : ∀ ζ : Sphere d,
      |2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)| ≤
        min (4 * B) (2 * B * r ^ (-2 : ℝ) * ‖y.1 - ζ.1‖ ^ 2) := fun ζ => by
    refine le_min ?_ ?_
    · have htri1 := abs_sub (2 * φ y.1 - φ ζ.1) (φ (axisRefl y ζ.1))
      have htri2 := abs_sub (2 * φ y.1) (φ ζ.1)
      rw [abs_mul (2 : ℝ) (φ y.1), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
      linarith [h0 y.1, h0 ζ.1, h0 (axisRefl y ζ.1)]
    · have h := symm_second_diff_le hφ (fun x _ => le_trans (h1 x) (mul_le_mul_of_nonneg_left hr_le hB))
        (fun x _ => h2 x) y ζ
      linarith [show (B * r ^ (-2 : ℝ) + B * r ^ (-2 : ℝ)) * ‖y.1 - ζ.1‖ ^ 2 =
        2 * B * r ^ (-2 : ℝ) * ‖y.1 - ζ.1‖ ^ 2 by ring]
  have hr2_nn : 0 ≤ r ^ (-2 : ℝ) := Real.rpow_nonneg hr.le _
  let g_dom : ℝ → ℝ := fun t => if t ≤ r then 2 * B * r ^ (-2 : ℝ) * t ^ (-((d : ℝ) - 1)) else 4 * B * t ^ (-((d : ℝ) + 1))
  have hlin_int : ∫⁻ ζ : Sphere d, ENNReal.ofReal (|(2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)) / ‖y.1 - ζ.1‖ ^ (d + 1)|) ∂(σ d) ≤
      ENNReal.ofReal ((6 / capA d 2) * B * r⁻¹) := by
    have hpt_le : ∀ᵐ ζ ∂(σ d),
        ENNReal.ofReal (|(2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)) / ‖y.1 - ζ.1‖ ^ (d + 1)|) ≤
        ENNReal.ofReal (g_dom ‖ζ.1 - y.1‖) := by
      filter_upwards [ae_dist_mem_Ioo hd y] with ζ hζ
      refine ENNReal.ofReal_le_ofReal ?_
      have htpos : 0 < ‖ζ.1 - y.1‖ := hζ.1
      rw [norm_sub_rev y.1 ζ.1, abs_div, abs_of_pos (pow_pos htpos (d + 1))]
      dsimp [g_dom]
      split_ifs with hle
      · have h2' := (le_min_iff.mp (h2diff ζ)).2; rw [norm_sub_rev y.1 ζ.1] at h2'
        calc |2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)| / ‖ζ.1 - y.1‖ ^ (d + 1)
            ≤ (2 * B * r ^ (-2 : ℝ) * ‖ζ.1 - y.1‖ ^ 2) / ‖ζ.1 - y.1‖ ^ (d + 1) :=
              div_le_div_of_nonneg_right h2' (pow_nonneg htpos.le _)
          _ = 2 * B * r ^ (-2 : ℝ) * ‖ζ.1 - y.1‖ ^ (-((d : ℝ) - 1)) := by
              rw [mul_div_assoc, ← Real.rpow_natCast ‖ζ.1 - y.1‖ 2, ← Real.rpow_natCast ‖ζ.1 - y.1‖ (d + 1),
                ← Real.rpow_sub htpos]; congr 2; push_cast; ring
      · calc |2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)| / ‖ζ.1 - y.1‖ ^ (d + 1)
            ≤ 4 * B / ‖ζ.1 - y.1‖ ^ (d + 1) :=
              div_le_div_of_nonneg_right (le_min_iff.mp (h2diff ζ)).1 (pow_nonneg htpos.le _)
          _ = 4 * B * ‖ζ.1 - y.1‖ ^ (-((d : ℝ) + 1)) := by
              rw [div_eq_mul_inv, ← Real.rpow_natCast ‖ζ.1 - y.1‖ (d + 1), ← Real.rpow_neg htpos.le]
              congr 2; push_cast; ring
    refine le_trans (lintegral_mono_ae hpt_le) ?_
    rw [lintegral_zonal_dist hd y (fun t => ENNReal.ofReal (g_dom t))
      (ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)))]
    have hdom_t : ∀ t ∈ Ioo (0 : ℝ) 2,
        ENNReal.ofReal (g_dom t) * ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) ≤
        (Iic r).indicator (fun _ => ENNReal.ofReal (2 * B * r ^ (-2 : ℝ))) t +
        (Ioi r).indicator (fun t => ENNReal.ofReal (4 * B * t ^ (-2 : ℝ))) t := by
      intro t ht
      have hw : (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤ 1 :=
        Real.rpow_le_one (by nlinarith [ht.1, ht.2]) (by nlinarith [sq_nonneg t]) (by linarith)
      have hg_nn : 0 ≤ g_dom t := by
        dsimp [g_dom]
        split_ifs
        · exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hB) hr2_nn) (Real.rpow_nonneg ht.1.le _)
        · exact mul_nonneg (mul_nonneg (by norm_num) hB) (Real.rpow_nonneg ht.1.le _)
      rw [← ENNReal.ofReal_mul hg_nn]
      by_cases htr : t ≤ r
      · simp only [Set.indicator, mem_Iic, htr, ↓reduceIte, mem_Ioi, not_lt.mpr htr, add_zero]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [g_dom]; simp only [htr, ↓reduceIte]
        have hcancel : t ^ (-((d : ℝ) - 1)) * t ^ (d - 1) = 1 := by
          rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht.1, Nat.cast_sub (by omega : 1 ≤ d)]; simp
        calc 2 * B * r ^ (-2 : ℝ) * t ^ (-((d : ℝ) - 1)) * (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2))
            = 2 * B * r ^ (-2 : ℝ) * (t ^ (-((d : ℝ) - 1)) * t ^ (d - 1)) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) := by ring
          _ ≤ 2 * B * r ^ (-2 : ℝ) := by
              rw [hcancel, mul_one]
              exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg zero_le_two hB) hr2_nn) hw
      · have hgt : r < t := lt_of_not_ge htr
        simp only [Set.indicator, mem_Iic, htr, ↓reduceIte, mem_Ioi, hgt, zero_add]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [g_dom]; simp only [htr, ↓reduceIte]
        have hcancel : t ^ (-((d : ℝ) + 1)) * t ^ (d - 1) = t ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht.1, Nat.cast_sub (by omega : 1 ≤ d)]
          congr 1; push_cast; ring
        calc 4 * B * t ^ (-((d : ℝ) + 1)) * (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2))
            = 4 * B * (t ^ (-((d : ℝ) + 1)) * t ^ (d - 1)) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) := by ring
          _ ≤ 4 * B * t ^ (-2 : ℝ) := by
              rw [hcancel]
              exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num) hB) (Real.rpow_nonneg ht.1.le _)) hw
    have hsplit_le : ∫⁻ t in Ioo (0 : ℝ) 2, ENNReal.ofReal (g_dom t) *
        ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) ≤
        ENNReal.ofReal (2 * B * r⁻¹) + ENNReal.ofReal (4 * B * r⁻¹) := by
      refine le_trans (setLIntegral_mono' measurableSet_Ioo hdom_t) ?_
      rw [lintegral_add_left (measurable_const.indicator measurableSet_Iic)]
      refine add_le_add ?_ ?_
      · rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, setLIntegral_const]
        have hvol : volume (Iic r ∩ Ioo (0 : ℝ) 2) ≤ ENNReal.ofReal r := by
          refine le_trans (measure_mono (fun t ⟨ht1, ht2⟩ => show t ∈ Ioc 0 r from ⟨ht2.1, ht1⟩)) ?_
          rw [Real.volume_Ioc, sub_zero]
        refine le_trans (mul_le_mul_right hvol _) ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two hB) hr2_nn)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast, sq]
        field_simp [hr.ne']
      · rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
        refine le_trans (lintegral_mono_set (fun t ⟨ht1, ht2⟩ => show t ∈ Ioc r 2 from ⟨ht1, ht2.2.le⟩)) ?_
        have hcont_t2 : ContinuousOn (fun t : ℝ => 4 * B * t ^ (-2 : ℝ)) (Icc r 2) :=
          continuousOn_const.mul (fun t ht => ContinuousAt.continuousWithinAt
            (Real.continuousAt_rpow_const t (-2 : ℝ) (Or.inl (lt_of_lt_of_le hr ht.1).ne')))
        have hint_t2 : IntegrableOn (fun t : ℝ => 4 * B * t ^ (-2 : ℝ)) (Ioc r 2) volume :=
          hcont_t2.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hint_t2 (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact mul_nonneg (mul_nonneg (by norm_num) hB) (Real.rpow_nonneg (lt_trans hr ht.1).le _))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← intervalIntegral.integral_of_le (by linarith : r ≤ 2), intervalIntegral.integral_const_mul]
        have hftc : ∫ t in r..2, t ^ (-2 : ℝ) = r⁻¹ - 2⁻¹ := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => -s⁻¹)
            (fun t ht => by
              rw [uIcc_of_le (by linarith : r ≤ 2)] at ht
              have htpos : 0 < t := lt_of_lt_of_le hr ht.1
              have h1 := (hasDerivAt_inv htpos.ne').neg
              convert h1 using 1
              rw [neg_neg, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg htpos.le, Real.rpow_natCast])
            (by
              have hcont : ContinuousOn (fun t : ℝ => t ^ (-2 : ℝ)) (uIcc r 2) := by
                rw [uIcc_of_le (by linarith : r ≤ 2)]
                exact fun t ht => ContinuousAt.continuousWithinAt
                  (Real.continuousAt_rpow_const t (-2 : ℝ) (Or.inl (lt_of_lt_of_le hr ht.1).ne'))
              exact hcont.intervalIntegrable)]
          ring
        rw [hftc]; nlinarith [show (0 : ℝ) ≤ 4 * B by positivity]
    refine le_trans (mul_le_mul_right hsplit_le _) ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_inv_of_pos (capA_two_pos hd),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (capA_two_pos hd).le)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hint_abs : Integrable (fun ζ : Sphere d => (2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)) / ‖y.1 - ζ.1‖ ^ (d + 1)) (σ d) := by
    have hm : Measurable (fun ζ : Sphere d => (2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)) / ‖y.1 - ζ.1‖ ^ (d + 1)) :=
      ((measurable_const.sub (hφ.continuous.measurable.comp continuous_subtype_val.measurable)).sub
        ((hφ.continuous.measurable.comp (axisRefl y).continuous.measurable).comp continuous_subtype_val.measurable)).div (by fun_prop)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ ζ : Sphere d, ‖(2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)) / ‖y.1 - ζ.1‖ ^ (d + 1)‖ₑ ∂(σ d) =
        ∫⁻ ζ : Sphere d, ENNReal.ofReal (|(2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)) / ‖y.1 - ζ.1‖ ^ (d + 1)|) ∂(σ d) :=
      lintegral_congr fun ζ => by rw [← Real.norm_eq_abs, ofReal_norm]
    rw [heq]; exact lt_of_le_of_lt hlin_int ENNReal.ofReal_lt_top
  have hint_le : |∫ ζ : Sphere d, (2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)) / ‖y.1 - ζ.1‖ ^ (d + 1) ∂(σ d)| ≤
      (6 / capA d 2) * B * r⁻¹ := by
    rw [← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have heq : ∫ ζ : Sphere d, ‖(2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)) / ‖y.1 - ζ.1‖ ^ (d + 1)‖ ∂(σ d) =
        (∫⁻ ζ : Sphere d, ENNReal.ofReal (|(2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)) / ‖y.1 - ζ.1‖ ^ (d + 1)|) ∂(σ d)).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _) hint_abs.norm.aestronglyMeasurable]
      simp only [Real.norm_eq_abs]
    rw [heq]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_int
    rwa [ENNReal.toReal_ofReal (by have := capA_two_pos hd; positivity)] at hto
  unfold G_op
  have h1r : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr1
  have hφy : |φ y.1| ≤ B * r⁻¹ := le_trans (h0 y.1) (le_mul_of_one_le_right hB h1r)
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  calc |φ y.1 + 2 / ((d : ℝ) - 1) * ∫ ζ : Sphere d, (2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)) / ‖y.1 - ζ.1‖ ^ (d + 1) ∂(σ d)|
      ≤ |φ y.1| + |2 / ((d : ℝ) - 1) * ∫ ζ : Sphere d, (2 * φ y.1 - φ ζ.1 - φ (axisRefl y ζ.1)) / ‖y.1 - ζ.1‖ ^ (d + 1) ∂(σ d)| :=
        abs_add_le _ _
    _ ≤ B * r⁻¹ + (2 / ((d : ℝ) - 1)) * ((6 / capA d 2) * B * r⁻¹) := by
        rw [abs_mul, abs_of_pos (div_pos two_pos hd1_pos)]
        linarith [mul_le_mul_of_nonneg_left hint_le (div_nonneg two_pos.le hd1_pos.le)]
    _ = (1 + 12 / (((d : ℝ) - 1) * capA d 2)) * B * r⁻¹ := by
        field_simp [hd1_pos.ne', (capA_two_pos hd).ne']; ring

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint
