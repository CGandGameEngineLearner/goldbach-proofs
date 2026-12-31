import Conjectures.EdgePublic.GeoCriticalQuadratureConstant.Legendre

/- Rotation invariance and coordinates on the unit sphere. -/
noncomputable section
namespace CQ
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

theorem twist_fubini (f : S 2 → ℝ) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ p, |f p| ≤ C) :
    (∫ p, (∫ t in (0:ℝ)..(2*Real.pi), f (sphereIsoEquiv (twistIso t) p)) ∂sigma 2) =
      (2*Real.pi) * ∫ p, f p ∂sigma 2 := by
  have hpos : (0:ℝ) ≤ 2*Real.pi := by positivity
  let F : S 2 → ℝ → ℝ := fun p t => f (sphereIsoEquiv (twistIso t) p)
  have hmeas : Measurable (Function.uncurry F) := hf.comp measurable_twist
  have hint : Integrable (Function.uncurry F)
      ((sigma 2).prod (volume.restrict (Ioc (0:ℝ) (2*Real.pi)))) := by
    obtain ⟨C,hC⟩ := hb
    apply Integrable.of_bound hmeas.aestronglyMeasurable C
    exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC _
  have heq (t : ℝ) : (∫ p, F p t ∂sigma 2) = ∫ p, f p ∂sigma 2 :=
    (twist_preserves t).integral_comp (sphereIsoEquiv (twistIso t)).measurableEmbedding f
  simp_rw [intervalIntegral.integral_of_le hpos]
  change (∫ p, ∫ t in Ioc (0:ℝ) (2*Real.pi), F p t ∂volume ∂sigma 2) = _
  rw [integral_integral_swap hint]
  simp_rw [heq]
  rw [← intervalIntegral.integral_of_le hpos, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]

end CQ
end

/- The addition formula gives a reproducing kernel with a positive normalization. -/
noncomputable section
namespace CQ
open MeasureTheory Set Metric Filter Topology Finset
open scoped RealInnerProductSpace

structure Leg (P : ℕ → ℝ → ℝ) : Prop where
  zero : ∀ t, P 0 t = 1
  one : ∀ t, P 1 t = t
  recu : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t =
    (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t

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

def Z (P : ℕ → ℝ → ℝ) (l : ℕ) (x y : Y) := P l (dot x y)

namespace Leg
variable (h : Leg P)
include h

lemma diag (l : ℕ) (x : Y) : Z P l x x = 1 := by
  rw [Z, dot_self, leg_one h.zero h.one h.recu]

lemma bound (l : ℕ) (x y : Y) : |Z P l x y| ≤ 1 :=
  leg_abs_le_one h.zero h.one h.recu l (dot_range x y)

lemma cont (l : ℕ) (x : Y) : Continuous (Z P l x) :=
  (leg_cont h.zero h.one h.recu l).comp (dot_cont x)

lemma average (l : ℕ) (x : Y) {w : ℝ} (hw : w ∈ Set.Icc (-1:ℝ) 1) :
    (∫ t in (0:ℝ)..(2*Real.pi), Z P l x (point w t)) =
      2 * Real.pi * (Z P l north x * P l w) := by
  obtain ⟨a,ha⟩ := polar x
  let z := dot north x
  have hz : z ∈ Set.Icc (-1:ℝ) 1 := dot_range north x
  let F := fun t => P l (z*w + Real.sqrt (1-z^2)*Real.sqrt (1-w^2)*Real.cos t)
  have he (t : ℝ) : Z P l x (point w t) = F (t + -a) := by
    unfold Z
    conv_lhs => rw [ha, dot_points hz hw]
    rfl
  have hp : Function.Periodic F (2*Real.pi) := fun t => by
    simp [F, Real.cos_add_two_pi]
  have hadd := leg_addition h.zero h.one h.recu l (Real.arccos z) (Real.arccos w)
  simp only [Real.cos_arccos hz.1 hz.2, Real.cos_arccos hw.1 hw.2, Real.sin_arccos] at hadd
  simp_rw [he]
  rw [intervalIntegral.integral_comp_add_right F (-a), zero_add, add_comm _ (-a),
    hp.intervalIntegral_add_eq (-a) 0, zero_add]
  change (1 / (2*Real.pi)) * (∫ t in (0:ℝ)..2*Real.pi, F t) = Z P l north x * P l w at hadd
  rw [← hadd]
  field_simp

lemma projectN (l m : ℕ) (x : Y) :
    (∫ p, Z P l x p * Z P m north p ∂sigma 2) =
      Z P l north x * ∫ p, Z P l north p * Z P m north p ∂sigma 2 := by
  have he := twist_fubini (fun p => Z P l x p * Z P m north p)
    ((h.cont l x).mul (h.cont m north)).measurable
    ⟨1,fun p => by rw [abs_mul]; exact (mul_le_mul (h.bound _ _ _) (h.bound _ _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)⟩
  have he' (p : Y) :
      (∫ t in (0:ℝ)..(2*Real.pi), Z P l x (point (dot north p) t) *
        Z P m north (point (dot north p) t)) =
      2*Real.pi * (Z P l north x * (Z P l north p * Z P m north p)) := by
    have e (t : ℝ) : Z P m north (point (dot north p) t) = Z P m north p := by
      unfold Z
      rw [dot_north (point _ _),point_apply (dot_range north p)]
      rfl
    simp_rw [e,intervalIntegral.integral_mul_const,h.average l x (dot_range north p)]
    unfold Z
    ring
  simp_rw [twist_average (fun p => Z P l x p * Z P m north p), he', integral_const_mul] at he
  exact mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0) he.symm

lemma project (l m : ℕ) (x y : Y) :
    (∫ p, Z P l x p * Z P m y p ∂sigma 2) =
      Z P l x y * ∫ p, Z P l north p * Z P m north p ∂sigma 2 := by
  obtain ⟨T,hy⟩ := transitive north y
  obtain ⟨v,hv⟩ := (sphereIsoEquiv T).surjective x
  have ht (k : ℕ) (a b : Y) : Z P k (sphereIsoEquiv T a) (sphereIsoEquiv T b) =
      Z P k a b := congrArg (P k) (T.inner_map_map a.val b.val)
  rw [← hv, ← hy, ← (measurePreserving_sphereIsoEquiv_sigma T).integral_comp
    (sphereIsoEquiv T).measurableEmbedding (fun p => Z P l (sphereIsoEquiv T v) p *
      Z P m (sphereIsoEquiv T north) p)]
  simp_rw [ht, h.projectN l m v]
  rw [Z, dot_comm north v]
  rfl

lemma norm_pos (l : ℕ) : 0 < ∫ p, Z P l north p * Z P l north p ∂sigma 2 := by
  have hc := (h.cont l north).mul (h.cont l north)
  exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (HasCompactSupport.of_compactSpace _)
    (fun x => mul_self_nonneg _) (by simp [h.diag l north] : Z P l north north * Z P l north north ≠ 0)

lemma mean_zero (l : ℕ) (hl : l ≠ 0) (x : Y) :
    (∫ p, Z P l x p ∂sigma 2) = 0 := by
  have e (y : Y) := h.project l 0 x y
  simp only [Z, h.zero, mul_one] at e
  have a := e x
  rw [dot_self, leg_one h.zero h.one h.recu, one_mul] at a
  by_contra hn
  have ee (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) : P l t = 1 := by
    obtain ⟨T,hT⟩ := transitive north x
    have b := e (sphereIsoEquiv T (point t 0))
    have d : dot x (sphereIsoEquiv T (point t 0)) = t := by
      rw [← hT, show dot (sphereIsoEquiv T north) (sphereIsoEquiv T (point t 0)) =
        dot north (point t 0) from T.inner_map_map _ _, dot_north, point_apply ht]
      rfl
    rw [d, ← a] at b
    exact mul_right_cancel₀ hn (b.symm.trans (one_mul _).symm)
  have ho := leg_orthog h.zero h.one h.recu l 0
  rw [ite_eq_right hl,intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    simp only [h.zero,ee t ht,one_mul]),intervalIntegral.integral_const] at ho
  norm_num at ho

end Leg

def quad {ι : Type} [Fintype ι] (K : Y → Y → ℝ) (x : ι → Y) (w : ι → ℝ) :=
  ∑ i, ∑ j, w i * w j * K (x i) (x j)

lemma Leg.psd (h : Leg P) (l : ℕ) {ι : Type} [Fintype ι] (x : ι → Y) (w : ι → ℝ) :
    0 ≤ quad (Z P l) x w := by
  apply nonneg_of_mul_nonneg_left _ (h.norm_pos l)
  unfold quad
  simp_rw [Finset.sum_mul, mul_assoc (w _ * w _), ← h.project l l, ← integral_const_mul]
  have hi (i j : ι) : Integrable (fun p => w i * w j * (Z P l (x i) p * Z P l (x j) p)) (sigma 2) :=
    (continuous_const.mul ((h.cont _ _).mul (h.cont _ _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have inner (i : ι) := integral_finsetSum Finset.univ (fun j _ => hi i j)
  simp_rw [← inner, ← integral_finsetSum Finset.univ
    (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply integral_nonneg
  intro p
  convert sq_nonneg (∑ i, w i * Z P l (x i) p) using 1
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end CQ
end

/- The power kernel controls how many sample points have close neighbors. -/
noncomputable section
namespace CQ
open MeasureTheory Set Metric Filter Topology Finset
open scoped RealInnerProductSpace

variable {P : ℕ → ℝ → ℝ}
def bump (k : ℕ) (x y : Y) := ((1 + dot x y) / 2) ^ k

lemma Leg.expand (h : Leg P) (k : ℕ) (x y : Y) :
    ((k:ℝ)+1) * bump k x y =
    ∑ l ∈ Finset.range (k+1), (2*(l:ℝ)+1)*legKernelH k l * Z P l x y := by
  let p := Polynomial.C ((k:ℝ)+1) * (Polynomial.C (1/2:ℝ) * (1 + Polynomial.X))^k
  have hd : p.natDegree ≤ k := by
    unfold p
    compute_degree!
  have he (t : ℝ) : p.eval t = ((k:ℝ)+1)*((1+t)/2)^k := by
    simp [p,div_eq_mul_inv,mul_comm (2:ℝ)⁻¹]
  obtain ⟨c,_,hc,hc'⟩ := leg_expansion_of_poly h.zero h.one h.recu k p hd
  rw [bump, ← he, hc]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hc', legKernelH_eq_int h.zero h.one h.recu]
  simp_rw [he,Z]
  ring

lemma quad_sum {ι : Type} [Fintype ι] (x : ι → Y) (w : ι → ℝ) (k : ℕ) (a : ℕ → ℝ) :
    quad (fun p q => ∑ l ∈ Finset.range (k+1), a l * Z P l p q) x w =
      ∑ l ∈ Finset.range (k+1), a l * quad (Z P l) x w := by
  unfold quad
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range (k+1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := Finset.range (k+1))]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

lemma Leg.expand_quad (h : Leg P) {ι : Type} [Fintype ι] (x : ι → Y) (w : ι → ℝ) (k : ℕ) :
    ((k:ℝ)+1) * quad (bump k) x w = (∑ i, w i)^2 +
      ∑ l ∈ Finset.range k, (2*(l:ℝ)+3)*legKernelH k (l+1) * quad (Z P (l+1)) x w := by
  have he := quad_sum (P := P) x w k (fun l => (2*(l:ℝ)+1)*legKernelH k l)
  simp_rw [← h.expand k] at he
  rw [Finset.sum_range_succ', add_comm (∑ l ∈ Finset.range k, _)] at he
  have h0 : quad (Z P 0) x w = (∑ i, w i)^2 := by
    simp only [quad,Z,h.zero,mul_one,sq, Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h0, (legKernelH_bounds k 0).2.2.1] at he
  simp only [Nat.cast_zero,mul_zero,zero_add,one_mul,Nat.cast_add,Nat.cast_one,
    show ∀ l : ℝ, 2*(l+1)+1 = 2*l+3 from fun l => by ring] at he
  rw [← he]
  simp only [quad,Finset.mul_sum,mul_left_comm]

def total {ι : Type} (K : Y → Y → ℝ) (x : ι → Y) (s : Finset ι) :=
  ∑ i ∈ s, ∑ j ∈ s, K (x i) (x j)

lemma total_quad {ι : Type} (K : Y → Y → ℝ) (x : ι → Y) (s : Finset ι) :
    total K x s = quad K (fun i : s => x i) (fun _ => 1) := by
  simp [quad,total]
  rw [← Finset.sum_attach s (fun i => ∑ j ∈ s, K (x i) (x j))]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_attach s (fun j => K (x i) (x j))).symm

lemma Leg.mass (h : Leg P) {ι : Type} (x : ι → Y) (s : Finset ι) (k : ℕ) :
    (s.card:ℝ)^2 ≤ ((k:ℝ)+1) * total (bump k) x s := by
  rw [total_quad,h.expand_quad]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one,
    le_add_iff_nonneg_right]
  exact Finset.sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (by positivity) (legKernelH_bounds _ _).1) (h.psd _ _ _)

def radius (k : ℕ) : ℝ := Real.log (2*((k:ℝ)+1)) / k

lemma radius_nn (k : ℕ) : 0 ≤ radius k :=
  div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])) (by positivity)

lemma bump_far {k : ℕ} (hk : 0 < k) {x y : Y}
    (hd : 4 * radius k < dist x y ^ 2) :
    bump k x y ≤ 1 / (2*((k:ℝ)+1)) := by
  have hb := (dot_range x y).1
  calc
    bump k x y ≤ (Real.exp (-radius k))^k := by
      apply pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ (1+dot x y)/2)
      rw [dot_dist]
      linarith [Real.add_one_le_exp (-radius k)]
    _ = _ := by
      rw [← Real.exp_nat_mul, radius, mul_neg, mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
        Real.exp_neg,Real.exp_log (by positivity),one_div]

lemma dense_group {P : ℕ → ℝ → ℝ} (h : Leg P) {ι : Type} (x : ι → Y) (s : Finset ι)
    {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hs : 2*(k+1)*m ≤ s.card) :
    ∃ t ⊆ s, t.card = m ∧ ∀ i ∈ t, ∀ j ∈ t, 1 - dot (x i) (x j) ≤ 8 * radius k := by
  classical
  let t := fun i => s.filter (fun j => dist (x i) (x j) ^ 2 ≤ 4 * radius k)
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) hs
  have hK : 0 < (k:ℝ)+1 := by positivity
  have hex : ∃ i ∈ s, m ≤ (t i).card := by
    by_contra! hn
    have hu : total (bump k) x s < ∑ _i ∈ s, (s.card:ℝ)/((k:ℝ)+1) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by exact_mod_cast hp)) ?_
      intro i hi
      calc
        _ ≤ ∑ j ∈ s, ((if dist (x i) (x j) ^ 2 ≤ 4 * radius k then (1:ℝ) else 0) +
              1 / (2*((k:ℝ)+1))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with ht
          · have hb := dot_range (x i) (x j)
            exact (pow_le_one₀ (by linarith [hb.1] : (0:ℝ) ≤ (1+dot (x i) (x j))/2)
              (by linarith [hb.2]) (n := k)).trans (le_add_of_nonneg_right (by positivity))
          · rw [zero_add]; exact bump_far hk (lt_of_not_ge ht)
        _ < _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
          have hlt : ((t i).card:ℝ) < m := by exact_mod_cast hn i hi
          have hle : 2*((k:ℝ)+1)*m ≤ s.card := by exact_mod_cast hs
          change ((t i).card:ℝ) + _ < _
          field_simp
          nlinarith [mul_lt_mul_of_pos_right hlt hK]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, lt_div_iff₀ hK] at hu
    nlinarith [h.mass x s k]
  obtain ⟨i,_,hi⟩ := hex
  obtain ⟨u,hu,he⟩ := Finset.exists_subset_card_eq hi
  refine ⟨u,hu.trans (Finset.filter_subset _ _),he,fun a ha b hb => ?_⟩
  have ha' := (Finset.mem_filter.mp (hu ha)).2
  have hb' := (Finset.mem_filter.mp (hu hb)).2
  have hl := dist_triangle_left (x a) (x b) (x i)
  rw [dot_dist]
  nlinarith [dist_nonneg (x := x a) (y := x b),sq_nonneg (dist (x i) (x a) - dist (x i) (x b))]

end CQ
end

/- Group the sample into equal blocks and retain one point per block.
   The auxiliary function f accounts for interactions with earlier choices. -/
noncomputable section
namespace CQ
open MeasureTheory Set Metric Filter Topology Finset
open scoped RealInnerProductSpace

variable {P : ℕ → ℝ → ℝ} {K : Y → Y → ℝ} {D B : ℝ}

lemma total_split (hsym : ∀ p q, K p q = K q p) {ι : Type} [DecidableEq ι]
    {s t : Finset ι} (ht : t ⊆ s) (x : ι → Y) :
    total K x s = total K x (s \ t) + total K x t +
      2 * ∑ i ∈ t, ∑ j ∈ s \ t, K (x i) (x j) := by
  unfold total
  rw [← Finset.sum_sdiff ht (f := fun i => ∑ j ∈ s, K (x i) (x j))]
  have eq (i : ι) : ∑ j ∈ s, K (x i) (x j) =
      ∑ j ∈ s \ t, K (x i) (x j) + ∑ j ∈ t, K (x i) (x j) := (Finset.sum_sdiff ht).symm
  simp_rw [eq, Finset.sum_add_distrib]
  have es : (∑ i ∈ s \ t, ∑ j ∈ t, K (x i) (x j)) =
      ∑ i ∈ t, ∑ j ∈ s \ t, K (x i) (x j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsym _ _
  rw [es]
  ring

lemma total_cons (hsym : ∀ p q, K p q = K q p) (hd : ∀ p, K p p = D) {n : ℕ}
    (y : Fin n → Y) (v : Y) :
    total K (Fin.cons v y : Fin (n+1) → Y) Finset.univ =
      D + total K y Finset.univ + 2 * ∑ j, K v (y j) := by
  simp only [total,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hd, Finset.sum_add_distrib]
  simp_rw [show ∀ i, K (y i) v = K v (y i) from fun i => hsym _ _]
  ring

lemma round_groups (h : Leg P) (hsym : ∀ p q, K p q = K q p) (hd : ∀ p, K p p = D)
    (hD : 0 ≤ D) (hB : 0 ≤ B) {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {ι : Type} (x : ι → Y)
    (hnn : ∀ s : Finset ι, 0 ≤ total K x s)
    (hnear : ∀ t : Finset ι, (∀ i ∈ t, ∀ j ∈ t, 1 - dot (x i) (x j) ≤ 8 * radius k) →
      (t.card:ℝ)^2 * (D-B) ≤ total K x t)
    (n : ℕ) (s : Finset ι) (hs : s.card = n*m) (f : Y → ℝ) :
    ∃ y : Fin n → Y, (m:ℝ)^2 * (total K y Finset.univ + ∑ i, f (y i)) ≤
      total K x s + m * (∑ i ∈ s, f (x i)) +
        (m:ℝ)^2 * ((n:ℝ)*B + (min n (2*(k+1)):ℕ)*D) := by
  classical
  induction n generalizing s f with
  | zero =>
    have : s = ∅ := Finset.card_eq_zero.mp (by simpa using hs)
    exact ⟨Fin.elim0,by simp [total,this]⟩
  | succ n ih =>
    let r := (min (n+1) (2*(k+1)) : ℕ)
    let u := (min n (2*(k+1)) : ℕ)
    have ht : ∃ t ⊆ s, t.card = m ∧
        (m:ℝ)^2 * (D-B-((r:ℝ)-u)*D) ≤ total K x t := by
      by_cases hb : 2*(k+1) ≤ n+1
      · obtain ⟨t,ht,he,hn⟩ := dense_group h x s hk hm (by rw [hs]; exact Nat.mul_le_mul_right m hb)
        have a := hnear t hn
        rw [he] at a
        have b : (u:ℝ) ≤ r := by exact_mod_cast (show u ≤ r by unfold u r; omega)
        exact ⟨t,ht,he,le_trans (mul_le_mul_of_nonneg_left
          (sub_le_self _ (mul_nonneg (sub_nonneg.mpr b) hD)) (sq_nonneg _)) a⟩
      · obtain ⟨t,ht,he⟩ := Finset.exists_subset_card_eq (show m ≤ s.card by rw [hs,Nat.succ_mul]; omega)
        refine ⟨t,ht,he,le_trans ?_ (hnn t)⟩
        have b : r = u+1 := by unfold r u; omega
        rw [b,Nat.cast_add,Nat.cast_one]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    obtain ⟨t,ht,he,hcost⟩ := ht
    let g := fun i => 2 * (∑ j ∈ s \ t, K (x i) (x j)) + m*f (x i)
    obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le (Finset.card_pos.mp (show 0 < t.card by omega))
      (f := fun i => (m:ℝ)*g i) (g := fun _ => ∑ j ∈ t, g j)
      (by rw [← Finset.mul_sum,Finset.sum_const,he,nsmul_eq_mul])
    dsimp [g] at hi
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hi
    obtain ⟨y,hy⟩ := ih (s \ t) (by rw [Finset.card_sdiff_of_subset ht, hs,he,Nat.succ_mul];omega)
      (fun v => f v + 2 * K (x i) v)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hy
    refine ⟨Fin.cons (x i) y,?_⟩
    rw [total_cons hsym hd, Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [total_split hsym ht, ← Finset.sum_sdiff ht (f := fun i => f (x i)), Nat.cast_succ]
    dsimp [r,u] at hcost
    linarith only [hy,hi,hcost]

lemma cheap_sample (hsym : ∀ p q, K p q = K q p) (hd : ∀ p, K p p = D)
    (hc : ∀ p, Continuous (K p)) (hmean : ∀ p, (∫ z, K p z ∂sigma 2) = 0)
    (n : ℕ) : ∃ y : Fin n → Y, total K y Finset.univ ≤ n * D := by
  induction n with
  | zero => exact ⟨Fin.elim0,by simp [total]⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    have hv : ∃ v, (∑ i, K (y i) v) ≤ 0 := by
      by_contra! hn
      have ht : Continuous (fun v => ∑ i, K (y i) v) := continuous_finsetSum _ fun i _ => hc _
      have hp := ht.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := sigma 2)
        (HasCompactSupport.of_compactSpace _) (fun v => (hn v).le) (hn north).ne'
      rw [integral_finsetSum _ (fun i _ => (hc (y i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))] at hp
      simp [hmean] at hp
    obtain ⟨v,hv⟩ := hv
    refine ⟨Fin.cons v y,?_⟩
    rw [total_cons hsym hd,Nat.cast_succ]
    simp_rw [show ∀ i, K v (y i) = K (y i) v from fun i => hsym _ _]
    linarith

lemma round_bound (h : Leg P) (hsym : ∀ p q, K p q = K q p) (hd : ∀ p, K p p = D)
    (hc : ∀ p, Continuous (K p)) (hmean : ∀ p, (∫ z, K p z ∂sigma 2) = 0)
    (hD : 0 ≤ D) (hB : 0 ≤ B) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hnn : ∀ (x : Fin (n*n) → Y) (s : Finset (Fin (n*n))), 0 ≤ total K x s)
    (hnear : ∀ (x : Fin (n*n) → Y) (t : Finset (Fin (n*n))),
      (∀ i ∈ t, ∀ j ∈ t, 1 - dot (x i) (x j) ≤ 8 * radius k) →
      (t.card:ℝ)^2 * (D-B) ≤ total K x t) :
    ∃ y : Fin n → Y, total K y Finset.univ ≤ (n:ℝ)*B + (2*(k:ℝ)+3)*D := by
  obtain ⟨x,hx⟩ := cheap_sample hsym hd hc hmean (n*n)
  obtain ⟨y,hy⟩ := round_groups h hsym hd hD hB hk hn x (hnn x) (hnear x) n Finset.univ
    (by simp) (fun _ => 0)
  simp only [Finset.sum_const_zero,add_zero,mul_zero] at hy
  rw [Nat.cast_mul] at hx
  have hm : ((min n (2*(k+1)) : ℕ):ℝ) ≤ 2*((k:ℝ)+1) := by exact_mod_cast min_le_right _ _
  refine ⟨y,le_of_mul_le_mul_left ?_ (by positivity : 0 < (n:ℝ)^2)⟩
  linarith only [hy,hx,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hD)
    (sq_nonneg (n:ℝ))]

end CQ
end

/- The derivative of tau bounds both the spectral tail and the discrete weights. -/
noncomputable section
namespace CQ
open MeasureTheory Set Metric Filter Topology Finset
open scoped RealInnerProductSpace

def tau (q x : ℝ) := Real.log x ^ (1-q) / (q-1)
def density (q x : ℝ) := Real.log x ^ (-q) / x

def coeff (q : ℝ) (l : ℕ) := if l < 2 then (1:ℝ) else density q ((l:ℝ)^2)
def wt (q : ℝ) (l : ℕ) := (2*(l:ℝ)+3)*coeff q (l+1)
def diagSum (q : ℝ) := ∑' l, wt q l

variable {q : ℝ}

lemma coeff_nn (q : ℝ) (l : ℕ) : 0 ≤ coeff q l := by
  unfold coeff density
  split_ifs with h
  · norm_num
  have hl : (2:ℝ) ≤ l := by exact_mod_cast (by omega : 2 ≤ l)
  have := Real.log_pos (show (1:ℝ) < (l:ℝ)^2 by nlinarith)
  positivity

lemma wt_nn (q : ℝ) (l : ℕ) : 0 ≤ wt q l :=
  mul_nonneg (by positivity) (coeff_nn _ _)

lemma tau_pos (hq : 1 < q) {x : ℝ} (hx : 1 < x) : 0 < tau q x :=
  div_pos (Real.rpow_pos_of_pos (Real.log_pos hx) _) (by linarith)

lemma tau_zero (hq : 1 < q) : Tendsto (tau q) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by linarith : 0 < q-1)).comp Real.tendsto_log_atTop
  unfold tau
  simpa [Function.comp_def] using h.div_const (q-1)

lemma tau_deriv (hq : 1 < q) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (tau q) (-density q x) x := by
  have hp := Real.log_pos hx
  have hx' : 0 < x := by linarith
  have he := (((Real.hasDerivAt_log hx'.ne').rpow_const (p := 1-q)
    (Or.inl hp.ne')).div_const (q-1))
  convert he using 1
  · rfl
  unfold density
  rw [show 1-q-1 = -q by ring]
  have : q-1 ≠ 0 := by linarith
  field_simp
  ring

lemma density_mono (hq : 1 < q) {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    density q y ≤ density q x := by
  have hx' : 0 < x := by linarith
  exact div_le_div₀ (Real.rpow_nonneg (Real.log_pos hx).le _) (Real.rpow_le_rpow_of_nonpos (Real.log_pos hx)
    (Real.log_le_log hx' hxy) (by linarith : -q ≤ 0)) hx' hxy

lemma tau_step (hq : 1 < q) {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    (y-x)*density q y ≤ tau q x - tau q y ∧
    tau q x - tau q y ≤ (y-x)*density q x := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (tau q) (fun z => -density q z) hxy
    (fun _ hz => (tau_deriv hq (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun _ hz => tau_deriv hq (hx.trans hz.1))
  rw [eq_div_iff (by linarith : y-x ≠ 0)] at he
  have h1 := mul_le_mul_of_nonneg_left (density_mono hq (hx.trans ht.1) ht.2.le) (sub_nonneg.mpr hxy.le)
  have h2 := mul_le_mul_of_nonneg_left (density_mono hq hx ht.1.le) (sub_nonneg.mpr hxy.le)
  constructor <;> linarith

lemma wt_step (hq : 1 < q) {A : ℝ} (hA : 1 < A) {l : ℕ} (hl : 2 ≤ l)
    (ha : 2 ≤ (A-1)*(l:ℝ)) :
    wt q l ≤ A * (tau q ((l:ℝ)^2) - tau q (((l:ℝ)+1)^2)) := by
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hp : 1 < (l:ℝ)^2 := by nlinarith
  have hs : (l:ℝ)^2 < ((l:ℝ)+1)^2 := by nlinarith
  have hh := Real.log_pos (hp.trans hs)
  rw [wt,coeff,ite_eq_right (by omega : ¬l+1 < 2),Nat.cast_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_step hq hp hs).1 (by linarith : 0 ≤ A))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by unfold density; positivity)

lemma tail_bound (hq : 1 < q) {A : ℝ} (hA : 1 < A) {L : ℕ} (hl : 2 ≤ L)
    (ha : 2 ≤ (A-1)*(L:ℝ)) :
    Summable (wt q) ∧ (∑' i, wt q (i+L)) ≤ A * tau q ((L:ℝ)^2) := by
  have h (n : ℕ) : ∑ i ∈ Finset.range n, wt q (i+L) ≤ A * tau q ((L:ℝ)^2) := by
    let f (i : ℕ) := A * tau q (((i+L:ℕ):ℝ)^2)
    have hn : (2:ℝ) ≤ ((n+L:ℕ):ℝ) := by exact_mod_cast (by omega : 2 ≤ n+L)
    calc
      _ ≤ ∑ i ∈ Finset.range n, (f i - f (i+1)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have ht := wt_step hq hA (show 2 ≤ i+L by omega)
          (ha.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_left L i)
            (by linarith)))
        simpa only [f,show i+1+L = i+L+1 by omega,Nat.cast_succ,mul_sub] using ht
      _ = f 0 - f n := Finset.sum_range_sub' f n
      _ ≤ _ := by
        have hp := tau_pos hq (show 1 < ((n+L:ℕ):ℝ)^2 by nlinarith)
        simpa only [f,zero_add] using sub_le_self (f 0) (show 0 ≤ f n from
          mul_nonneg (by linarith) hp.le)
  have hs := summable_of_sum_range_le (fun i => wt_nn q (i+L)) h
  exact ⟨(summable_nat_add_iff L).mp hs,
    le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall h)⟩

lemma wt_sum (hq : 1 < q) : Summable (wt q) :=
  (tail_bound hq (by norm_num : (1:ℝ) < 2) (le_refl 2) (by norm_num)).1

end CQ
end

/- Absolute summability allows the spectral and pointwise formulas to be interchanged. -/
noncomputable section
namespace CQ
open MeasureTheory Set Metric Filter Topology Finset
open scoped RealInnerProductSpace

variable {P : ℕ → ℝ → ℝ} {q : ℝ}

def full (P : ℕ → ℝ → ℝ) (q : ℝ) (x y : Y) := ∑' l, wt q l * Z P (l+1) x y
def energy (P : ℕ → ℝ → ℝ) (q : ℝ) {n : ℕ} (x : Fin n → Y) (w : Fin n → ℝ) :=
  ((∑ i, w i)-1)^2 + quad (full P q) x w

lemma full_bd (h : Leg P) (q : ℝ) (l : ℕ) (x y : Y) :
    ‖wt q l * Z P (l+1) x y‖ ≤ wt q l := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_nn _ _)]
  exact (mul_le_mul_of_nonneg_left (h.bound _ _ _) (wt_nn _ _)).trans_eq (mul_one _)

lemma full_cont (h : Leg P) (hq : 1 < q) (x : Y) : Continuous (full P q x) :=
  continuous_tsum (fun l => continuous_const.mul (h.cont (l+1) x)) (wt_sum hq)
    (fun l => full_bd h q l x)

lemma full_mean (h : Leg P) (hq : 1 < q) (x : Y) : (∫ z, full P q x z ∂sigma 2) = 0 := by
  have ht := hasSum_integral_of_dominated_convergence (μ := sigma 2)
    (F := fun l y => wt q l * Z P (l+1) x y)
    (bound := fun l _ => wt q l)
    (fun l => (continuous_const.mul (h.cont _ _)).aestronglyMeasurable)
    (fun l => ae_of_all _ (full_bd h q l x))
    (ae_of_all _ fun _ => wt_sum hq)
    (integrable_const _)
    (ae_of_all _ fun y => ((wt_sum hq).of_norm_bounded (fun l => full_bd h q l x y)).hasSum)
  simpa only [full,integral_const_mul,h.mean_zero _ (Nat.succ_ne_zero _),mul_zero,tsum_zero] using
    ht.tsum_eq.symm

lemma quad_has (h : Leg P) (hq : 1 < q) {ι : Type} [Fintype ι] (x : ι → Y) (w : ι → ℝ) :
    HasSum (fun l => wt q l * quad (Z P (l+1)) x w) (quad (full P q) x w) := by
  have hh (i j : ι) : HasSum (fun l => w i*w j * (wt q l * Z P (l+1) (x i) (x j)))
      (w i*w j * full P q (x i) (x j)) :=
    ((wt_sum hq).of_norm_bounded (fun l => full_bd h q l (x i) (x j))).hasSum.mul_left _
  simpa only [quad,Finset.mul_sum,mul_left_comm] using
    hasSum_sum (s := Finset.univ) (fun i _ => hasSum_sum (s := Finset.univ) (fun j _ => hh i j))

lemma quad_nn (h : Leg P) (hq : 1 < q) {ι : Type} [Fintype ι] (x : ι → Y) (w : ι → ℝ) :
    0 ≤ quad (full P q) x w := by
  rw [← (quad_has h hq x w).tsum_eq]
  exact tsum_nonneg fun l => mul_nonneg (wt_nn _ _) (h.psd _ _ _)

lemma diag_nn (q : ℝ) : 0 ≤ diagSum q := tsum_nonneg (wt_nn q)

lemma near_leg (h : Leg P) {k L l : ℕ} (hl : l < L)
    {x y : Y} (hd : 1 - dot x y ≤ 8 * radius k) :
    1 - (L:ℝ)^2 * (8 * radius k) ≤ Z P (l+1) x y := by
  have h1 := leg_one_sub_le h.zero h.one h.recu (l+1) (dot_range x y)
  have h2 : ((l+1:ℕ):ℝ) ≤ L := by exact_mod_cast hl
  have h3 : (1:ℝ) ≤ ((l+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos l
  have h4 : ((l+1:ℕ):ℝ)*(((l+1:ℕ):ℝ)+1)/2 ≤ (L:ℝ)^2 := by nlinarith
  have := h1.trans (mul_le_mul h4 hd (sub_nonneg.mpr (dot_range x y).2) (sq_nonneg _))
  unfold Z
  linarith

def allowance (q : ℝ) (k L : ℕ) :=
  (∑' i, wt q (i+L)) + diagSum q * ((L:ℝ)^2 * (8 * radius k))

lemma full_near (h : Leg P) (hq : 1 < q) {k L : ℕ}
    {ι : Type} (x : ι → Y) (s : Finset ι)
    (hh : ∀ i ∈ s, ∀ j ∈ s, 1 - dot (x i) (x j) ≤ 8 * radius k) :
    (s.card:ℝ)^2 * (diagSum q - allowance q k L) ≤ total (full P q) x s := by
  let R := (L:ℝ)^2 * (8 * radius k)
  have hr : 0 ≤ R := mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (radius_nn _))
  have ht : 0 ≤ ∑' i, wt q (i+L) := tsum_nonneg (fun _ => wt_nn _ _)
  have hs : ∑ i ∈ Finset.range L, wt q i + (∑' i, wt q (i+L)) = diagSum q :=
    (wt_sum hq).sum_add_tsum_nat_add L
  have he : diagSum q - allowance q k L ≤ (∑ i ∈ Finset.range L, wt q i) * (1-R) := by
    change diagSum q - ((∑' i, wt q (i+L)) + diagSum q * R) ≤ _
    nlinarith [mul_nonneg ht hr]
  rw [total_quad]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  refine le_trans ?_ ((quad_has h hq (fun i : s => x i) (fun _ => 1)).summable.sum_le_tsum
    (Finset.range L) (fun l _ => mul_nonneg (wt_nn _ _) (h.psd _ _ _)) |>.trans_eq
    (quad_has h hq _ _).tsum_eq)
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [mul_left_comm,← total_quad]
  refine mul_le_mul_of_nonneg_left ?_ (wt_nn _ _)
  have hu : (s.card:ℝ)^2 * (1-R) = ∑ _i ∈ s, ∑ _j ∈ s, (1-R) := by
    simp [sq, mul_assoc]
    ring
  rw [hu]
  exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
    near_leg h (Finset.mem_range.mp hl) (hh i hi j hj)

lemma full_upper (h : Leg P) (hq : 1 < q) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (L : ℕ) :
    ∃ y : Fin n → Y, energy P q y (fun _ => 1/(n:ℝ)) * n ≤
      allowance q k L + (2*(k:ℝ)+3)*diagSum q / n := by
  have hs (p r : Y) : full P q p r = full P q r p := by simp [full,Z,dot_comm p r]
  have hd (p : Y) : full P q p p = diagSum q := by simp [full,h.diag,diagSum]
  have hb : 0 ≤ allowance q k L := add_nonneg (tsum_nonneg fun _ => wt_nn _ _)
    (mul_nonneg (diag_nn _) (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (radius_nn _))))
  obtain ⟨y,hy⟩ := round_bound h hs hd (full_cont h hq) (full_mean h hq) (diag_nn q)
    hb hk hn (fun x s => by rw [total_quad];exact quad_nn h hq _ _) (full_near h hq)
  refine ⟨y,?_⟩
  have hn' : 0 < (n:ℝ) := by positivity
  have he : energy P q y (fun _ => 1/(n:ℝ)) =
      (1/(n:ℝ) * (1/(n:ℝ))) * total (full P q) y Finset.univ := by
    simp only [energy,quad,total, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one_div_cancel hn'.ne',sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,Finset.mul_sum]
  rw [he]
  field_simp
  linarith

end CQ
end

/- Choose the frequency and spatial cutoffs at separate powers of n. -/
noncomputable section
namespace CQ
open MeasureTheory Set Metric Filter Topology Finset
open scoped RealInnerProductSpace

variable {q : ℝ} {P : ℕ → ℝ → ℝ}

lemma tau_power {A x : ℝ} (hx : 1 < x) (hA : 0 < A) (q : ℝ) :
    tau q (x ^ A) = A ^ (1-q) * tau q x := by
  unfold tau
  rw [Real.log_rpow (by linarith : 0 < x),Real.mul_rpow hA.le (Real.log_pos hx).le,mul_div_assoc]

lemma tau_decr (hq : 1 < q) {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    tau q y ≤ tau q x :=
  div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (Real.log_pos hx)
    (Real.log_le_log (by linarith) hxy) (by linarith)) (by linarith)

lemma ceil_bd {a x : ℝ} (hx : 1 < x) (ha : 0 < a) :
    (⌈x ^ a⌉₊:ℝ) ≤ 2*x^a := by
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ x^a), Real.one_lt_rpow hx ha]

lemma scale_split {a b x : ℝ} (hx : 1 < x) (ha : 0 < a) (hb : 0 < b)
    (hb' : a + (1-b) = b) (hb1 : b < 1) (hlog : 1 ≤ Real.log x) (h6 : 6 ≤ x) :
    let L := ⌈x^(a/2)⌉₊
    let k := ⌈x^b⌉₊
    (L:ℝ)^2 * (8 * radius k) + (2*(k:ℝ)+3)/x ≤
      71 * Real.log x / x^(1-b) := by
  intro L k
  have hx' : 0 < x := by linarith
  have hk : x^b ≤ (k:ℝ) := Nat.le_ceil _
  have hx1 : 1 < x^b := Real.one_lt_rpow hx hb
  have hku : (k:ℝ) ≤ 2*x^b := ceil_bd hx hb
  have hk' : 0 < (k:ℝ) := by linarith
  have hxa : (L:ℝ)^2 ≤ 4*x^a := by
    have hl : (L:ℝ) ≤ 2*x^(a/2) := ceil_bd hx (by positivity)
    calc
      _ ≤ (2*x^(a/2))^2 := by gcongr
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hx'.le]
        norm_num
  have hlogk : Real.log (2*((k:ℝ)+1)) ≤ 2 * Real.log x := by
    rw [show 2 * Real.log x = Real.log (x^2) by simp [Real.log_pow]]
    have hxx := Real.rpow_le_rpow_of_exponent_le hx.le hb1.le
    rw [Real.rpow_one] at hxx
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hr : radius k ≤ 2 * Real.log x / x^b :=
    div_le_div₀ (by linarith) hlogk (by positivity) hk
  have hv : x^a * x^(1-b) = x^b := by rw [← Real.rpow_add hx',hb']
  have hw : x^b * x^(1-b) = x := by
    rw [← Real.rpow_add hx',show b+(1-b)=1 by ring,Real.rpow_one]
  calc
    _ ≤ 4*x^a*(8*(2*Real.log x/x^b)) + (7*Real.log x*x^b)/x := by
      refine add_le_add (mul_le_mul hxa (by gcongr) (mul_nonneg (by norm_num) (radius_nn _))
        (by positivity)) (div_le_div_of_nonneg_right ?_ hx'.le)
      nlinarith [mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ x^b)]
    _ = _ := by
      have hxB : 0 < x^b := by positivity
      have hxC : 0 < x^(1-b) := by positivity
      field_simp
      linear_combination 64 * x * hv + 7 * x^b * hw

lemma remainder_small (hq : 1 < q) {b : ℝ} (hb : b < 1) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, diagSum q * (71 * Real.log x / x^(1-b)) ≤ δ * tau q x := by
  have h := (isLittleO_log_rpow_rpow_atTop q (show 0 < 1-b by linarith)).tendsto_div_nhds_zero
  have ht := h.const_mul (diagSum q * 71 * (q-1))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hd), eventually_gt_atTop (1:ℝ)] with x hx hx1
  have hl := Real.log_pos hx1
  have hx' : 0 < x := by linarith
  apply (div_le_iff₀ (tau_pos hq hx1)).mp
  refine le_trans (le_of_eq ?_) hx.le
  dsimp only [tau]
  rw [show 1-q = -(q-1) by ring, Real.rpow_neg hl.le]
  have hr : Real.log x ^ q = Real.log x ^ (q-1) * Real.log x := by
    rw [← Real.rpow_add_one hl.ne',sub_add_cancel]
  rw [hr]
  have : 0 < q-1 := by linarith
  field_simp

def upperFactor (q A : ℝ) := A * (1/A)^(1-q) + (A-1)

lemma upper (h : Leg P) (hq : 1 < q) {A : ℝ} (hA : 1 < A) :
    ∀ᶠ n : ℕ in atTop, ∃ x : Fin n → Y, energy P q x (fun _ => 1/(n:ℝ)) * n ≤
      upperFactor q A * tau q n := by
  let a := 1/A
  let b := (1+a)/2
  have ha : 0 < a := by unfold a; exact one_div_pos.mpr (by linarith)
  have ha1 : a < 1 := (div_lt_one (by linarith : 0 < A)).mpr hA
  have hb : 0 < b := by unfold b; positivity
  have hb1 : b < 1 := by unfold b; linarith
  have hd : 0 < A-1 := by linarith
  have hT := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := (tendsto_rpow_atTop (show 0 < a/2 by positivity)).comp hT
  filter_upwards [hT.eventually (eventually_ge_atTop 6),
    (Real.tendsto_log_atTop.comp hT).eventually (eventually_ge_atTop 1),
    hL.eventually (eventually_ge_atTop 2), hL.eventually (eventually_ge_atTop (2/(A-1))),
    hT.eventually (remainder_small hq hb1 hd)] with n h6 hl h2 h3 he
  have hn' : (1:ℝ) < n := by linarith
  have hn : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  let L := ⌈(n:ℝ)^(a/2)⌉₊
  let k := ⌈(n:ℝ)^b⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hle : (n:ℝ)^(a/2) ≤ (L:ℝ) := Nat.le_ceil _
  have hL2 : 2 ≤ L := by exact_mod_cast (show (2:ℝ) ≤ L from le_trans h2 hle)
  have hL3 : 2 ≤ (A-1)*(L:ℝ) := by rw [mul_comm];exact (div_le_iff₀ hd).mp (le_trans h3 hle)
  obtain ⟨y,hy⟩ := full_upper h hq hk hn L
  have hsq : (n:ℝ)^a ≤ (L:ℝ)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hle 2)
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have ht := (tail_bound hq hA hL2 hL3).2.trans
    (mul_le_mul_of_nonneg_left (tau_decr hq (Real.one_lt_rpow hn' ha) hsq) (by linarith))
  rw [tau_power hn' ha] at ht
  have hc := mul_le_mul_of_nonneg_left (scale_split hn' ha hb (by unfold b;ring) hb1 hl h6) (diag_nn q)
  refine ⟨y,hy.trans ?_⟩
  unfold allowance upperFactor
  dsimp [L,k,a,b] at hc ht ⊢
  dsimp [a,b] at he
  linear_combination hc + he + ht

end CQ
end

/- The square of a Gram matrix entry is the kernel of twice the degree.
   Apply Cauchy?Schwarz to the diagonal of the weighted sum of rank one matrices. -/
noncomputable section
namespace CQ
open MeasureTheory Set Metric Filter Topology Finset
open scoped RealInnerProductSpace

open scoped MatrixOrder Matrix
variable {P : ℕ → ℝ → ℝ}

lemma gram_bump (h : Leg P) {n : ℕ} (x : Fin n → Y) (k : ℕ) :
    ∃ v : Fin n → Fin n → ℝ, ∀ i j, bump k (x i) (x j) = ∑ a, v i a * v j a := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => bump k (x i) (x j)
  have hM : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext i j
      simp [M,bump,dot_comm (x j) (x i)]
    · intro u
      have hp : 0 ≤ quad (bump k) x u := by
        apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (k:ℝ)+1)
        rw [h.expand_quad]
        exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ =>
          mul_nonneg (mul_nonneg (by positivity) (legKernelH_bounds _ _).1) (h.psd _ _ _))
      simpa only [star_trivial,quad,dotProduct,Matrix.mulVec,M,Matrix.of_apply,Finset.mul_sum,
        mul_assoc,mul_comm,mul_left_comm] using hp
  obtain ⟨V,hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  refine ⟨fun i a => V a i, fun i j => ?_⟩
  change M i j = _
  rw [hV]
  simp [Matrix.mul_apply]

lemma sum4_swap {n : ℕ} {f g : Fin n → Fin n → Fin n → Fin n → ℝ}
    (e : ∀ a b i j, f a b i j = g i j a b) :
    ∑ a, ∑ b, ∑ i, ∑ j, f a b i j = ∑ i, ∑ j, ∑ a, ∑ b, g i j a b := by
  have h1 (a) : ∑ b, ∑ i, ∑ j, f a b i j = ∑ i, ∑ b, ∑ j, f a b i j := Finset.sum_comm
  have h2 (a i) : ∑ b, ∑ j, f a b i j = ∑ j, ∑ b, g i j a b := by
    simp_rw [e]
    rw [Finset.sum_comm]
  simp_rw [h1,h2]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma trace_bound {n : ℕ} (v : Fin n → Fin n → ℝ) (w : Fin n → ℝ)
    (hv : ∀ i, ∑ a, v i a * v i a = 1) :
    (∑ i, w i)^2 ≤ (n:ℝ) * ∑ i, ∑ j, w i*w j * (∑ a, v i a * v j a)^2 := by
  let B := fun a b => ∑ i, w i * v i a * v i b
  have hd : ∑ a, B a a = ∑ i, w i := by
    unfold B
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, hv, mul_one]
  have hs : ∑ a, ∑ b, B a b ^ 2 = ∑ i, ∑ j, w i*w j * (∑ a, v i a * v j a)^2 := by
    simp only [B,sq,Finset.sum_mul,Finset.mul_sum]
    apply sum4_swap
    intros
    ring
  rw [← hd, ← hs]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ))
    (fun a => B a a)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := fun j => B i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    (by positivity))

lemma Leg.trace (h : Leg P) {n : ℕ} (x : Fin n → Y) (w : Fin n → ℝ) (m : ℕ) :
    (∑ i, w i)^2 ≤ (n:ℝ)*quad (bump (2*m)) x w := by
  obtain ⟨v,hv⟩ := gram_bump h x m
  have hd (i) : ∑ a, v i a * v i a = 1 := by
    rw [← hv]
    norm_num [bump,dot_self]
  have hh (i j) : bump (2*m) (x i) (x j) = (∑ a, v i a * v j a)^2 := by
    rw [← hv, bump, bump,Nat.mul_comm 2,pow_mul]
  simp_rw [quad,hh]
  exact trace_bound v w hd

end CQ
end

/- A weighted coefficient difference absorbs the change in logarithmic scale.
   Pair consecutive differences to use only even powers in the trace bound. -/
noncomputable section
namespace CQ
open MeasureTheory Set Metric Filter Topology Finset
open scoped RealInnerProductSpace

def eig (d : ℕ) : ℝ := (d:ℝ)*((d:ℝ)+1)
def barrier (e : ℝ) (k d : ℕ) :=
  legKernelH k d * (1+e + e * eig d / ((k:ℝ)+1))

lemma eig_nn (d : ℕ) : 0 ≤ eig d := by unfold eig; positivity

lemma h_step (k d : ℕ) :
    legKernelH k d = legKernelH (k+1) d *
      (1-eig d / (((k:ℝ)+1)*((k:ℝ)+2))) := by
  unfold legKernelH eig
  by_cases hd : d ≤ k
  · rw [ite_eq_left hd,ite_eq_left (by omega : d ≤ k+1),
      show k+1-d = k-d+1 by omega, show k+1+d+1 = k+d+1+1 by omega,
      Nat.factorial_succ (k+1),Nat.factorial_succ k,
      Nat.factorial_succ (k-d),Nat.factorial_succ (k+d+1)]
    push_cast [Nat.cast_sub hd]
    have hn : 0 < (k:ℝ) - d + 1 := by linarith [show (d:ℝ) ≤ k by exact_mod_cast hd]
    have h1 : (0:ℝ) < (k-d).factorial := by positivity
    have h2 : (0:ℝ) < (k+d+1).factorial := by positivity
    field_simp
    ring
  · rw [ite_eq_right hd]
    by_cases h : d = k+1
    · subst d
      rw [Nat.cast_succ,show (k:ℝ)+1+1 = (k:ℝ)+2 by ring,div_self (by positivity),
        sub_self,mul_zero]
    · rw [ite_eq_right (by omega : ¬d ≤ k+1),zero_mul]

lemma h_mono (k d : ℕ) : legKernelH k d ≤ legKernelH (k+1) d := by
  rw [h_step k d]
  exact mul_le_of_le_one_right (legKernelH_bounds _ _).1
    (sub_le_self _ (div_nonneg (eig_nn _) (by positivity)))

lemma barrier_step (e : ℝ) (k d : ℕ) :
    barrier e (k+1) d - barrier e k d =
      legKernelH (k+1) d * (eig d * (1+e*eig d/((k:ℝ)+1))) /
        (((k:ℝ)+1)*((k:ℝ)+2)) := by
  unfold barrier
  rw [h_step k d, Nat.cast_succ,show (k:ℝ)+1+1 = (k:ℝ)+2 by ring]
  field_simp
  ring

lemma barrier_bd {e : ℝ} (he : 0 < e) (k d : ℕ) :
    0 ≤ barrier e k d ∧ barrier e k d ≤ 1+e := by
  have hd := eig_nn d
  constructor
  · exact mul_nonneg (legKernelH_bounds _ _).1 (by positivity)
  have hmo : Monotone (fun i => barrier e i d) := by
    apply monotone_nat_of_le_succ
    intro i
    apply sub_nonneg.mp
    rw [barrier_step]
    have := (legKernelH_bounds (i+1) d).1
    positivity
  have ht : Tendsto (fun i : ℕ => 1+e+e*eig d/((i:ℝ)+1)) atTop (𝓝 (1+e)) := by
    have ht' : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := 1+e)).add
      (tendsto_const_nhds (x := e*eig d) |>.div_atTop ht')
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop k] with i hi
  exact (hmo hi).trans (mul_le_of_le_one_left (by positivity) (legKernelH_bounds _ _).2.1)

def cutoff (q e : ℝ) := q * (1 + |Real.log e| / Real.log (1+e))

lemma log_comparison {q e x y : ℝ} (hq : 1 < q) (he : 0 < e) (hx : 1 < x)
    (hy : 1 < y) (hc : cutoff q e ≤ Real.log x) :
    Real.log x ^ (-q) ≤ Real.log y ^ (-q) * (1 + e*y/x) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hq0 : 0 < q := by linarith
  have hx1 := Real.log_pos hx
  have hy1 := Real.log_pos hy
  by_cases h : y ≤ x
  · exact (Real.rpow_le_rpow_of_nonpos hy1 (Real.log_le_log hy0 h)
      (by linarith : -q ≤ 0)).trans (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (by positivity)))
  let t := 1 + e*y/x
  have ht : 1+e ≤ t := by
    unfold t
    refine add_le_add le_rfl ?_
    exact (le_div_iff₀ hx0).mpr (by nlinarith)
  have ht' : 1 < t := by linarith
  have hle := Real.log_pos (show 1 < 1+e by linarith)
  have h1 : Real.log y - Real.log x ≤ Real.log t + |Real.log e| := by
    have ha := Real.log_le_log (by positivity : 0 < e*y/x) (show e*y/x ≤ t by unfold t;linarith)
    rw [Real.log_div (by positivity) hx0.ne', Real.log_mul he.ne' hy0.ne'] at ha
    linarith [neg_le_abs (Real.log e)]
  have h2 : q * (Real.log y - Real.log x) ≤ Real.log x * Real.log t := by
    have ha := Real.log_le_log (by positivity) ht
    have hb : |Real.log e| ≤ |Real.log e| / Real.log (1+e) * Real.log t :=
      (div_mul_cancel₀ _ hle.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left ha (div_nonneg (abs_nonneg _) hle.le))
    unfold cutoff at hc
    linarith only [mul_le_mul_of_nonneg_left h1 hq0.le,mul_le_mul_of_nonneg_left hb hq0.le,
      mul_le_mul_of_nonneg_right hc (Real.log_pos ht').le]
  have h3 := Real.log_le_sub_one_of_pos (div_pos hy1 hx1)
  rw [Real.log_div hy1.ne' hx1.ne'] at h3
  have h4 : q * (Real.log (Real.log y) - Real.log (Real.log x)) ≤ Real.log t := by
    apply le_of_mul_le_mul_right _ hx1
    rw [le_sub_iff_add_le, le_div_iff₀ hx1] at h3
    linarith only [mul_le_mul_of_nonneg_left h3 hq0.le,h2]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hx1, Real.log_rpow hy1]
  unfold t at h4
  linarith

lemma uniform_coeff {q e x : ℝ} (hq : 1 < q) (he : 0 < e) (hx : 1 < x)
    (hx' : 1 ≤ Real.log x) (hc : cutoff q e ≤ Real.log x) {d : ℕ} (hd : 0 < d) :
    Real.log x ^ (-q) ≤ coeff q d * (eig d * (1 + e*eig d/x)) := by
  have hx0 : 0 < x := by linarith
  have ha : (d:ℝ)^2 ≤ eig d := by unfold eig; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  unfold coeff
  split_ifs with hl
  · have hd' : d = 1 := by omega
    have hb := Real.rpow_le_rpow_of_nonpos zero_lt_one hx' (by linarith : -q ≤ 0)
    rw [Real.one_rpow] at hb
    refine hb.trans ?_
    have h1 : 1 ≤ eig d := by norm_num [hd',eig]
    exact one_le_mul_of_one_le_of_one_le le_rfl
      (one_le_mul_of_one_le_of_one_le h1 (le_add_of_nonneg_right (by positivity)))
  · have hd' : (2:ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
    have hh : 1 < (d:ℝ)^2 := by nlinarith
    have hl' := Real.log_pos hh
    refine (log_comparison hq he hx hh hc).trans ?_
    have hi : density q ((d:ℝ)^2) * (d:ℝ)^2 = Real.log ((d:ℝ)^2)^(-q) :=
      div_mul_cancel₀ _ (by positivity)
    rw [← hi, mul_assoc]
    have : 0 ≤ density q ((d:ℝ)^2) := by unfold density; positivity
    gcongr
    exact eig_nn _
variable {q e : ℝ}
def edge (m : ℕ) : ℝ := 2*(m:ℝ)+4
def delta (q : ℝ) (m : ℕ) := tau q (edge m) - tau q (edge (m+1))

lemma edge_gt (m : ℕ) : 1 < edge m := by unfold edge;linarith [Nat.cast_nonneg (α := ℝ) m]

lemma delta_est (hq : 1 < q) (m : ℕ) : 0 ≤ delta q m ∧ delta q m ≤ 2 * density q (edge m) := by
  have hx : edge m < edge (m+1) := by simp [edge]
  exact ⟨sub_nonneg.mpr (tau_decr hq (edge_gt _) hx.le),
    (tau_step hq (edge_gt _) hx).2.trans_eq
      (by rw [show edge (m+1)-edge m = 2 by simp [edge];ring])⟩

lemma small_step (hq : 1 < q) (he : 0 < e) {m d k : ℕ} (hd : 0 < d)
    (h1 : 1 ≤ Real.log (edge m)) (hc : cutoff q e ≤ Real.log (edge m))
    (hk : 2*m+2 ≤ k+1) (hk' : k ≤ 2*m+2) :
    density q (edge m) / (2*(m:ℝ)+3) * legKernelH (2*m+2) d ≤
    coeff q d * (barrier e (k+1) d - barrier e k d) := by
  have hx := edge_gt m
  have hx' : 0 < edge m := by linarith
  have hk1 : (k:ℝ)+1 ≤ 2*(m:ℝ)+3 := by
    have : (k:ℝ) ≤ 2*(m:ℝ)+2 := by exact_mod_cast hk'
    linarith
  have hk2 : (k:ℝ)+2 ≤ edge m := by unfold edge;linarith
  have hb : legKernelH (2*m+2) d ≤ legKernelH (k+1) d :=
    monotone_nat_of_le_succ (fun j => h_mono j d) hk
  have hb' := (legKernelH_bounds (k+1) d).1
  have hd' := eig_nn d
  have hd'' := coeff_nn q d
  have hp := Real.log_pos hx
  have hu := (uniform_coeff hq he hx h1 hc hd).trans
    (show coeff q d * (eig d * (1 + e*eig d/edge m)) ≤
      coeff q d * (eig d * (1 + e*eig d/((k:ℝ)+1))) from by gcongr;linarith)
  rw [barrier_step,density]
  calc
    _ = Real.log (edge m)^(-q)*legKernelH (2*m+2) d / ((2*(m:ℝ)+3)*edge m) := by field_simp
    _ ≤ (coeff q d * (eig d * (1 + e*eig d/((k:ℝ)+1)))) * legKernelH (k+1) d /
        (((k:ℝ)+1)*((k:ℝ)+2)) := by
      have hb0 := (legKernelH_bounds (2*m+2) d).1
      exact div_le_div₀ (by positivity) (mul_le_mul hu hb hb0 (by positivity))
        (by positivity) (mul_le_mul hk1 hk2 (by positivity) (by positivity))
    _ = _ := by ring

lemma pair_step (hq : 1 < q) (he : 0 < e) {m d : ℕ} (hd : 0 < d)
    (h1 : 1 ≤ Real.log (edge m)) (hc : cutoff q e ≤ Real.log (edge m)) :
    delta q m / (2*(m:ℝ)+3) * legKernelH (2*m+2) d ≤
      coeff q d * (barrier e (2*m+3) d - barrier e (2*m+1) d) := by
  have ha := small_step hq he hd h1 hc (k := 2*m+1) (by omega) (by omega)
  have hb := small_step hq he hd h1 hc (k := 2*m+2) (by omega) (by omega)
  have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (delta_est hq m).2
    (by positivity : 0 ≤ 2*(m:ℝ)+3)) (legKernelH_bounds (2*m+2) d).1
  linear_combination ha + hb + hh

end CQ
end

/- Sum the trace bounds over scales and use the constant mode to control total weight. -/
noncomputable section
namespace CQ
open MeasureTheory Set Metric Filter Topology Finset
open scoped RealInnerProductSpace

variable {q e : ℝ} {P : ℕ → ℝ → ℝ} {n : ℕ}

def pot (P : ℕ → ℝ → ℝ) (q e : ℝ) (x : Fin n → Y) (w : Fin n → ℝ)
    (M k : ℕ) := ∑ l ∈ Finset.range M, wt q l * quad (Z P (l+1)) x w * barrier e k (l+1)

lemma pot_bd (h : Leg P) (hq : 1 < q) (he : 0 < e) (x : Fin n → Y) (w : Fin n → ℝ)
    (M k : ℕ) :
    0 ≤ pot P q e x w M k ∧ pot P q e x w M k ≤ quad (full P q) x w * (1+e) := by
  have hp (l) := mul_nonneg (wt_nn q l) (h.psd (l+1) x w)
  constructor
  · exact Finset.sum_nonneg fun l _ => mul_nonneg (hp l) (barrier_bd he _ _).1
  have hb := (quad_has h hq x w).summable.sum_le_tsum (Finset.range M) (fun l _ => hp l)
  rw [(quad_has h hq x w).tsum_eq] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 1+e))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (barrier_bd he _ _).2 (hp l)

lemma pot_step (h : Leg P) (hq : 1 < q) (he : 0 < e) (x : Fin n → Y) (w : Fin n → ℝ)
    (m M : ℕ) (hm : 2*m+2 ≤ M)
    (h1 : 1 ≤ Real.log (edge m)) (hc : cutoff q e ≤ Real.log (edge m))
    (hn : (n:ℝ) ≤ e*(2*(m:ℝ)+3)) :
    (1-e) * (∑ i, w i)^2 * delta q m ≤
      (n:ℝ) * (pot P q e x w M (2*m+3) - pot P q e x w M (2*m+1)) := by
  let R := fun l : ℕ => (2*(l:ℝ)+3)*legKernelH (2*m+2) (l+1) * quad (Z P (l+1)) x w
  have hr (l : ℕ) : 0 ≤ R l :=
    mul_nonneg (mul_nonneg (by positivity) (legKernelH_bounds _ _).1) (h.psd _ _ _)
  have htr := h.trace x w (m+1)
  rw [Nat.mul_add,Nat.mul_one] at htr
  have hb := h.expand_quad x w (2*m+2)
  rw [show ((2*m+2:ℕ):ℝ)+1 = 2*(m:ℝ)+3 by push_cast;ring] at hb
  have hl : (1-e) * (∑ i, w i)^2 ≤ (n:ℝ) * (∑ l ∈ Finset.range M, R l) / (2*(m:ℝ)+3) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*(m:ℝ)+3)).mpr
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun l _ _ => hr l)
    dsimp [R] at hle ⊢
    linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg (∑ i, w i)),
      mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ 2*(m:ℝ)+3),
      congrArg (fun z => (n:ℝ)*z) hb, mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) n)]
  refine (mul_le_mul_of_nonneg_right hl (delta_est hq m).1).trans ?_
  rw [mul_div_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold pot
  rw [← Finset.sum_sub_distrib,Finset.sum_div,Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  have ht := mul_le_mul_of_nonneg_left (pair_step hq he (Nat.succ_pos l) h1 hc)
    (mul_nonneg (by positivity : 0 ≤ 2*(l:ℝ)+3) (h.psd (l+1) x w))
  unfold R wt
  linear_combination ht

lemma pot_total (h : Leg P) (hq : 1 < q) (he : 0 < e) (x : Fin n → Y) (w : Fin n → ℝ)
    (N : ℕ) (h1 : 1 ≤ Real.log (edge N)) (hc : cutoff q e ≤ Real.log (edge N))
    (hn : (n:ℝ) ≤ e*(2*(N:ℝ)+3)) :
    (1-e) * (∑ i, w i)^2 * tau q (edge N) ≤
      (n:ℝ) * (quad (full P q) x w * (1+e)) := by
  have aux (r M : ℕ) (hm : 2*(N+r)+1 ≤ M) :
      (1-e) * (∑ i, w i)^2 * (tau q (edge N) - tau q (edge (N+r))) ≤
        (n:ℝ) * pot P q e x w M (2*(N+r)+1) := by
    induction r with
    | zero =>
      simp only [Nat.add_zero,sub_self,mul_zero]
      exact mul_nonneg (by positivity) (pot_bd h hq he x w _ _).1
    | succ r ih =>
      have hle : (N:ℝ) ≤ ((N+r:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right N r
      have hlog : Real.log (edge N) ≤ Real.log (edge (N+r)) :=
        Real.log_le_log (by unfold edge; positivity) (by unfold edge;linarith)
      have hh := pot_step h hq he x w (N+r) M (by omega) (h1.trans hlog) (hc.trans hlog)
        (hn.trans (mul_le_mul_of_nonneg_left (by linarith) he.le))
      rw [show 2*(N+r.succ)+1 = 2*(N+r)+3 by omega, show N+r.succ = N+r+1 by omega]
      unfold delta at hh
      linarith only [hh,ih (by omega)]
  have ht : Tendsto (fun r : ℕ => edge (N+r)) atTop atTop :=
    tendsto_atTop_mono (f := fun r : ℕ => (r:ℝ)) (by
      intro r; unfold edge;push_cast;linarith [Nat.cast_nonneg (α := ℝ) N,Nat.cast_nonneg (α := ℝ) r])
      tendsto_natCast_atTop_atTop
  have hh := ((tendsto_const_nhds (x := tau q (edge N))).sub ((tau_zero hq).comp ht)).const_mul
    ((1-e) * (∑ i, w i)^2)
  rw [sub_zero] at hh
  exact le_of_tendsto hh (Eventually.of_forall fun r =>
    (aux r _ le_rfl).trans (mul_le_mul_of_nonneg_left (pot_bd h hq he x w _ _).2 (by positivity)))

end CQ
end

noncomputable section
namespace CQ
open MeasureTheory Set Metric Filter Topology Finset
open scoped RealInnerProductSpace

variable {q e : ℝ} {P : ℕ → ℝ → ℝ}

def lowerFactor (q e : ℝ) : ℝ := (1-e)^3 * (1+e)^(1-q) / (1+e)

lemma lower_single (h : Leg P) (hq : 1 < q) (he : 0 < e) (he1 : e < 1)
    {n : ℕ} (hn : 1 < (n:ℝ)) (N : ℕ) (h1 : 1 ≤ Real.log (edge N))
    (hc : cutoff q e ≤ Real.log (edge N)) (hn' : (n:ℝ) ≤ e*(2*(N:ℝ)+3))
    (hN : (n:ℝ) ≤ edge N) (hN' : edge N ≤ (n:ℝ)^(1+e)) (ht : tau q n ≤ e^2)
    (x : Fin n → Y) (w : Fin n → ℝ) :
    lowerFactor q e * tau q n ≤ energy P q x w * n := by
  have hp := tau_pos hq (edge_gt N)
  have hp' : 0 < 1-e := by linarith
  have hQ := quad_nn h hq x w
  have ha : (1-e)^3 * tau q (edge N) ≤ energy P q x w * n * (1+e) := by
    by_cases hw : 1-e ≤ ∑ i, w i
    · have hb := pot_total h hq he x w N h1 hc hn'
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp'.le hw 2) hp'.le) hp.le
      unfold energy
      linarith only [hb,hh,show 0 ≤ ((∑ i, w i)-1)^2 * n * (1+e) from by positivity]
    · have ht' := (tau_decr hq hn hN).trans ht
      have hh : e^2 ≤ ((∑ i, w i)-1)^2 := by nlinarith
      calc
        _ ≤ tau q (edge N) := mul_le_of_le_one_left hp.le (pow_le_one₀ hp'.le (by linarith))
        _ ≤ energy P q x w := ht'.trans (hh.trans (le_add_of_nonneg_right hQ))
        _ ≤ _ := (le_mul_of_one_le_right (show 0 ≤ energy P q x w from add_nonneg (sq_nonneg _) hQ) hn.le).trans (le_mul_of_one_le_right
            (mul_nonneg (add_nonneg (sq_nonneg _) hQ) (by positivity)) (by linarith))
  have hs := tau_decr hq (edge_gt N) hN'
  rw [tau_power hn (by positivity)] at hs
  rw [lowerFactor,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact (le_of_eq (mul_assoc _ _ _)).trans
    ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (1-e)^3)).trans ha)

lemma lower (h : Leg P) (hq : 1 < q) (he : 0 < e) (he1 : e < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : Fin n → Y) (w : Fin n → ℝ),
      lowerFactor q e * tau q n ≤ energy P q x w * n := by
  have hT := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hT
  filter_upwards [hT.eventually (eventually_gt_atTop 1),
    hlog.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop (cutoff q e)),
    ((tendsto_rpow_atTop he).comp hT).eventually (eventually_ge_atTop (2/e+6)),
    ((tau_zero hq).comp hT).eventually (gt_mem_nhds (by positivity : 0 < e^2))] with n hn h1 hc hp ht
  let N := ⌈(n:ℝ)/e⌉₊
  have hle : (n:ℝ)/e ≤ N := Nat.le_ceil _
  have hle' : (n:ℝ) ≤ N := le_trans (le_div_self (by positivity) he he1.le) hle
  have hN : (n:ℝ) ≤ edge N := by unfold edge;linarith [Nat.cast_nonneg (α := ℝ) N]
  have hln := Real.log_le_log (by linarith : 0 < (n:ℝ)) hN
  have hu : (N:ℝ) < (n:ℝ)/e + 1 := Nat.ceil_lt_add_one (by positivity)
  have hs : edge N ≤ (n:ℝ)^(1+e) := by
    rw [Real.rpow_add (by linarith : 0 < (n:ℝ)),Real.rpow_one]
    change 2/e+6 ≤ (n:ℝ)^e at hp
    apply le_trans _ (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
    unfold edge
    rw [mul_add,← mul_div_assoc, mul_comm (n:ℝ) 2,mul_div_assoc]
    linarith
  have hn' : (n:ℝ) ≤ e*(2*(N:ℝ)+3) := by
    nlinarith [(div_le_iff₀ he).mp hle,Nat.cast_nonneg (α := ℝ) N]
  exact lower_single h hq he he1 hn N (le_trans h1 hln) (le_trans hc hln) hn' hN hs ht.le

end CQ
end

/- Pass to the infimum, change the logarithmic normalization and return to coordinates. -/
noncomputable section
namespace CQ
open MeasureTheory Set Metric Filter Topology Finset
open scoped RealInnerProductSpace

variable {P : ℕ → ℝ → ℝ} {q : ℝ}

def vals (P : ℕ → ℝ → ℝ) (q : ℝ) (a : Bool) (n : ℕ) :=
  {v : ℝ | ∃ (x : Fin n → Y) (w : Fin n → ℝ),
    (a = true → ∀ i, w i = 1/(n:ℝ)) ∧ v = energy P q x w}

lemma vals_nonempty (P : ℕ → ℝ → ℝ) (q : ℝ) (a : Bool) (n : ℕ) :
    (vals P q a n).Nonempty :=
  ⟨_,fun _ => north,fun _ => 1/(n:ℝ),fun _ _ => rfl,rfl⟩

lemma vals_bdd (h : Leg P) (hq : 1 < q) (a : Bool) (n : ℕ) : BddBelow (vals P q a n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨x,w,_,rfl⟩
  exact add_nonneg (sq_nonneg _) (quad_nn h hq x w)

lemma ratio (h : Leg P) (hq : 1 < q) (a : Bool) :
    Tendsto (fun n : ℕ => sInf (vals P q a n) * n / tau q n) atTop (𝓝 1) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 1)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hc : ContinuousAt (lowerFactor q) 0 := by
      unfold lowerFactor
      fun_prop (disch := norm_num)
    have hL : Tendsto (lowerFactor q) (𝓝[>] 0) (𝓝 1) := by
      have hv : lowerFactor q 0 = 1 := by simp [lowerFactor]
      simpa only [ContinuousWithinAt,hv] using hc.continuousWithinAt (s := Set.Ioi 0)
    obtain ⟨e,he,he1,hb'⟩ := (eventually_mem_nhdsWithin.and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).and
      (hL.eventually (lt_mem_nhds hb)))).exists
    filter_upwards [ht,lower h hq he he1] with n hn hh
    have hn' : (0:ℝ) < n := by linarith
    exact hb'.trans_le ((le_div_iff₀ (tau_pos hq hn)).mpr ((div_le_iff₀ hn').mp
      (le_csInf (vals_nonempty P q a n) (by
        rintro _ ⟨x,w,_,rfl⟩
        exact (div_le_iff₀ hn').mpr (hh _ _)))))
  · intro b hb
    have hc : ContinuousAt (upperFactor q) 1 := by
      unfold upperFactor
      fun_prop (disch := norm_num)
    have hu : Tendsto (upperFactor q) (𝓝[>] 1) (𝓝 1) := by
      have hv : upperFactor q 1 = 1 := by simp [upperFactor]
      simpa only [ContinuousWithinAt,hv] using hc.continuousWithinAt (s := Set.Ioi 1)
    obtain ⟨A,hA,hb'⟩ := (eventually_mem_nhdsWithin.and (hu.eventually (gt_mem_nhds hb))).exists
    filter_upwards [ht,upper h hq hA] with n hn hh
    obtain ⟨x,hx⟩ := hh
    refine lt_of_le_of_lt ((div_le_iff₀ (tau_pos hq hn)).mpr ?_) hb'
    have he : energy P q x (fun _ => 1/(n:ℝ)) ∈ vals P q a n :=
      ⟨x,_,fun _ _ => rfl,rfl⟩
    exact (mul_le_mul_of_nonneg_right (csInf_le (vals_bdd h hq _ _) he)
      (Nat.cast_nonneg _)).trans hx

lemma scaled (h : Leg P) (hq : 1 < q) (a : Bool) :
    Tendsto (fun n : ℕ => sInf (vals P q a n)*(q-1)*(n:ℝ)*
      (Real.log ((n:ℝ)/(4*Real.pi)))^(q-1)) atTop (𝓝 1) := by
  have hT := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := Real.tendsto_log_atTop.comp hT
  have hd := (tendsto_const_nhds (x := Real.log (4*Real.pi))).div_atTop ht
  have hr : Tendsto (fun n : ℕ => Real.log ((n:ℝ)/(4*Real.pi)) / Real.log n) atTop (𝓝 1) := by
    have hl := (tendsto_const_nhds (x := (1:ℝ))).sub hd
    rw [sub_zero] at hl
    refine hl.congr' ?_
    filter_upwards [hT.eventually (eventually_gt_atTop 1)] with n hn
    have hn' : 0 < (n:ℝ) := by linarith
    simp only [Function.comp_apply,Real.log_div hn'.ne' (by positivity : 4*Real.pi ≠ 0),
      sub_div,div_self (Real.log_pos hn).ne']
  have hh := (ratio h hq a).mul (hr.rpow_const (p := q-1) (Or.inl one_ne_zero))
  rw [Real.one_rpow,mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [hT.eventually (eventually_gt_atTop 1),
    hT.eventually (eventually_gt_atTop (4*Real.pi))] with n hn hn'
  have hn1 := Real.log_pos hn
  have hn2 := Real.log_pos ((one_lt_div (by positivity : 0 < 4*Real.pi)).mpr hn')
  dsimp [tau]
  rw [Real.div_rpow hn2.le hn1.le, show 1-q = -(q-1) by ring, Real.rpow_neg hn1.le]
  have hp : 0 < q-1 := by linarith
  field_simp

abbrev Raw := Fin 3 → ℝ
def plain (x : Y) : Raw := fun i => x.val i
lemma plain_dot (x y : Y) : (∑ i, plain x i * plain y i) = dot x y := by
  rw [dot_comm, dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp [plain]

def rawVals (P : ℕ → ℝ → ℝ) (q : ℝ) (a : Bool) (n : ℕ) :=
  {v : ℝ | ∃ (x : Fin n → Raw) (w : Fin n → ℝ), (∀ i, (∑ j, x i j * x i j) = 1) ∧
    (a = true → ∀ i, w i = 1/(n:ℝ)) ∧
    v = coeff q 0*((∑ i, w i)-1)^2 +
      ∑' l, wt q l * (∑ i, ∑ j, w i*w j*P (l+1) (∑ r, x i r*x j r))}

lemma raw_eq (h : Leg P) (hq : 1 < q) (a : Bool) (n : ℕ) :
    rawVals P q a n = vals P q a n := by
  have he (x : Fin n → Y) (w : Fin n → ℝ) :
      energy P q x w = coeff q 0*((∑ i, w i)-1)^2 +
        ∑' l, wt q l * (∑ i, ∑ j, w i*w j*P (l+1) (∑ r, plain (x i) r*plain (x j) r)) := by
    simp only [energy,show coeff q 0 = 1 by simp [coeff], one_mul,plain_dot]
    rw [← (quad_has h hq x w).tsum_eq]
    rfl
  ext v
  constructor
  · rintro ⟨x,w,hx,hw,rfl⟩
    let y (i : Fin n) : Y := ⟨toE (d := 2) (x i), mem_sphere_zero_iff_norm.mpr
      ((norm_toE_eq_one_iff _).mpr (by simpa only [sq] using hx i))⟩
    exact ⟨y,w,hw,(he y w).symm⟩
  · rintro ⟨x,w,hw,rfl⟩
    exact ⟨fun i => plain (x i),w,fun i => (plain_dot _ _).trans (dot_self _),hw,he x w⟩

end CQ
end

theorem Conjectures.EdgePublic.GeoCriticalQuadratureConstant : (by
  classical
  exact (let X := Fin 3 → ℝ
let dot := fun x y : X => ∑ i, x i*y i
let sphere := fun x => dot x x = 1
let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
let good := fun (n : ℕ) (x : Fin n → X) => (∀ i, sphere (x i)) ∧ Function.Injective x
let kernel := fun s r : ℝ => if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
let cost := fun (s : ℝ) (n : ℕ) (x : Fin n → X) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else kernel s (chord (x i) (x j))
let opt := fun s n x => good n x ∧ ∀ y, good n y → cost s n x ≤ cost s n y

∀ P : ℕ → ℝ → ℝ, (∀ t, P 0 t = 1) → (∀ t, P 1 t = t) →
 (∀ (l : ℕ) t, ((l:ℝ)+2)*P (l+2) t = (2*(l:ℝ)+3)*t*P (l+1) t-((l:ℝ)+1)*P l t) →

let err := fun (c : ℕ → ℝ) (n : ℕ) (x : Fin n → X) (w : Fin n → ℝ) =>
 c 0*((∑ i, w i)-1)^2 +
 ∑' l : ℕ, (2*(l:ℝ)+3)*c (l+1)*(∑ i, ∑ j, w i*w j*P (l+1) (dot (x i) (x j)))

∀ q : ℝ, 1 < q →
 let c := fun l : ℕ => if l < 2 then (1:ℝ) else (Real.log ((l:ℝ)^2))^(-q)/(l:ℝ)^2
 let E := fun (a : Bool) (n : ℕ) => sInf {e : ℝ | ∃ (x : Fin n → X) (w : Fin n → ℝ),
  (∀ i, sphere (x i)) ∧ (a = true → ∀ i, w i = 1/(n:ℝ)) ∧ e = err c n x w}
 ∀ a, Filter.Tendsto (fun n : ℕ => E a n*(q-1)*(n:ℝ)*(Real.log ((n:ℝ)/(4*Real.pi)))^(q-1))
  Filter.atTop (nhds 1))) := by
  dsimp only
  intro P h0 h1 hr q hq a
  have h : CQ.Leg P := ⟨h0,h1,hr⟩
  have hs := CQ.scaled h hq a
  simp_rw [← CQ.raw_eq h hq] at hs
  exact hs
