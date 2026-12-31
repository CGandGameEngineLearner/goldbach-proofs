import Conjectures.EdgePublic.GeoSmoothToCapCount.Density

/-!
We use the rotation-invariant probability measure of
GeoLogarithmicCriticalCount.SphereMeasure and the localized smoothing
estimates of GeoSmoothToCapCount. We obtain a stronger uniform estimate
for the fourth order smoothing kernel, and then use positivity of the
spectral coefficients of covariance. On a dyadic shell the smoothed
estimate bounds the spectral mass. The resulting geometric series for
a sharp cap is summable on both sides of the microscopic scale.
-/

/- The invariant probability measure and the closed cap formula are from the
   verified GeoLogarithmicCriticalCount.SphereMeasure module. -/
noncomputable section
namespace GCV
open GeoLogCrit MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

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
  have h : dist x y ≤ 2 := sphere_dist_le_two x y
  rw [dot_dist]
  exact ⟨by nlinarith [dist_nonneg (x := x) (y := y)], by nlinarith [sq_nonneg (dist x y)]⟩

lemma area_two (r : ℝ) : Afunc 2 r = r ^ 2 / 2 := by
  have h : Adens 2 = fun t => t := by
    ext t
    norm_num [Adens]
  rw [Afunc, h, integral_id]
  ring

lemma map_dot (x : S 2) : Measure.map (dot x) (sigma 2) =
    ENNReal.ofReal (1 / 2 : ℝ) • (volume.restrict (Icc (-1:ℝ) 1)) := by
  apply Measure.ext_of_Ici
  intro t
  rw [Measure.map_apply (dot_cont x).measurable measurableSet_Ici,
    smul_apply, Measure.restrict_apply measurableSet_Ici, smul_eq_mul]
  let u := max (-1:ℝ) t
  have hint : Ici t ∩ Icc (-1:ℝ) 1 = Icc u 1 := by
    ext w
    simp only [mem_inter_iff,mem_Ici,mem_Icc,u,max_le_iff]
    tauto
  rw [hint]
  by_cases ht : 1 < t
  · have hem : dot x ⁻¹' Ici t = ∅ := by
      ext y
      change t ≤ dot x y ↔ False
      exact iff_false_intro (not_le.mpr ((dot_range x y).2.trans_lt ht))
    rw [hem, Icc_eq_empty_of_lt (ht.trans_le (le_max_right (-1:ℝ) t)),
      measure_empty, measure_empty, mul_zero]
  have hu : u ≤ 1 := max_le (by norm_num) (le_of_not_gt ht)
  have hlu : -1 ≤ u := le_max_left _ _
  let r := Real.sqrt (2 - 2*u)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = 2-2*u := Real.sq_sqrt (by linarith)
  have hle : r ≤ 2 := by nlinarith
  have hpre : dot x ⁻¹' Ici t = {y : S 2 | dist y.val x.val ≤ r} := by
    ext y
    have h0 : 0 ≤ dist y x := dist_nonneg
    change t ≤ dot x y ↔ dist y x ≤ r
    have ma : t ≤ dot x y ↔ u ≤ dot x y := by
      simp [u,max_le_iff,(dot_range x y).1]
    rw [ma, dot_comm, dot_dist]
    constructor <;> intro h <;> nlinarith
  rw [hpre, sigma_closedCap (by decide : 2 ≤ 2) x hr hle, area_two, area_two,
    hr2, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem integral_dot (x : S 2) (f : ℝ → ℝ) (hf : Measurable f)
    (_hb : ∃ C : ℝ, ∀ t ∈ Icc (-1:ℝ) 1, |f t| ≤ C) :
    (∫ y, f (dot x y) ∂sigma 2) = (∫ t in (-1:ℝ)..1, f t) / 2 := by
  rw [← integral_map (dot_cont x).measurable.aemeasurable hf.aestronglyMeasurable,
    map_dot, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),
    smul_eq_mul, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc]
  ring

end GCV
end

noncomputable section
namespace GCV
open GeoLogCrit MeasureTheory Set
open scoped ENNReal

def seg : Measure ℝ :=
  ENNReal.ofReal (1 / 2 : ℝ) • (volume.restrict (Icc (-1:ℝ) 1))

def mean (f : ℝ → ℝ) : ℝ := ∫ t, f t ∂seg

def fluct {n : ℕ} (x : Fin n → S 2) (f : ℝ → ℝ) (z : S 2) : ℝ :=
  (∑ i, f (dot (x i) z)) - (n : ℝ) * mean f

def energy {n : ℕ} (x : Fin n → S 2) (f : ℝ → ℝ) : ℝ :=
  ∫ z, (fluct x f z)^2 ∂sigma 2

def smoothK (t u : ℝ) : ℝ := ((1 + 2 * (1-u) / t^2)^4)⁻¹

def capK (u w : ℝ) : ℝ := if u ≤ w then 1 else 0

lemma mean_integral (f : ℝ → ℝ) :
    mean f = (∫ t in (-1:ℝ)..1, f t) / 2 := by
  rw [mean, seg, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),
    smul_eq_mul, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc]
  ring

lemma dot_mean (x : S 2) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ y, f (dot x y) ∂sigma 2) = mean f := by
  rw [← integral_map (dot_cont x).measurable.aemeasurable hf.aestronglyMeasurable,
    map_dot]
  rfl

instance instProbSeg : IsProbabilityMeasure seg := by
  rw [seg, ← map_dot (e0 2)]
  exact (Measure.isProbabilityMeasure_map_iff (dot_cont (e0 2)).measurable.aemeasurable).mpr inferInstance

end GCV
end

noncomputable section
namespace GCV
open GeoLogCrit MeasureTheory Set Polynomial
open scoped ENNReal RealInnerProductSpace

structure Good {X : Type} [MeasurableSpace X] (s : Set X) (f : X → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ C : ℝ, ∀ x ∈ s, |f x| ≤ C

abbrev Test := Good (Icc (-1 : ℝ) 1)
abbrev OnS := Good (univ : Set (S 2))

namespace Good
variable {X : Type} [MeasurableSpace X] {s : Set X} {f g : X → ℝ}

lemma mul (hf : Good s f) (hg : Good s g) : Good s (fun x => f x * g x) := by
  obtain ⟨A,ha⟩ := hf.bdd
  obtain ⟨B,hb⟩ := hg.bdd
  refine ⟨hf.meas.mul hg.meas, A * B, fun x hx => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha x hx) (hb x hx) (abs_nonneg _) ((abs_nonneg _).trans (ha x hx))

lemma add (hf : Good s f) (hg : Good s g) : Good s (fun x => f x + g x) := by
  obtain ⟨A,ha⟩ := hf.bdd
  obtain ⟨B,hb⟩ := hg.bdd
  exact ⟨hf.meas.add hg.meas, A + B, fun x hx =>
    (abs_add_le _ _).trans (add_le_add (ha x hx) (hb x hx))⟩

lemma sub (hf : Good s f) (hg : Good s g) : Good s (fun x => f x - g x) := by
  obtain ⟨A,ha⟩ := hf.bdd
  obtain ⟨B,hb⟩ := hg.bdd
  refine ⟨hf.meas.sub hg.meas, A + B, fun x hx => ?_⟩
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add (ha x hx) (by simpa using hb x hx))

lemma const (c : ℝ) : Good s (fun _ => c) :=
  ⟨measurable_const, |c|, fun _ _ => le_rfl⟩

lemma pow (hf : Good s f) (k : ℕ) : Good s (fun x => f x ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

lemma sum {ι : Type} (r : Finset ι) {a : ι → X → ℝ} (h : ∀ i ∈ r, Good s (a i)) :
    Good s (fun x => ∑ i ∈ r, a i x) := by
  classical
  induction r using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i r hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma integrable {μ : Measure X} [IsFiniteMeasure μ]
    (hf : Good s f) (hs : ∀ᵐ x ∂μ, x ∈ s) : Integrable f μ := by
  obtain ⟨A,ha⟩ := hf.bdd
  refine (integrable_const A).mono' hf.meas.aestronglyMeasurable ?_
  filter_upwards [hs] with x hx
  simpa only [Real.norm_eq_abs] using ha x hx

lemma compact {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {r : Set Y} (hr : IsCompact r) {g : Y → ℝ} (hg : Continuous g) : Good r g := by
  obtain ⟨A,hA⟩ := hr.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨hg.measurable, A, fun x hx => by simpa only [Real.norm_eq_abs] using hA x hx⟩

end Good

lemma seg_mem : ∀ᵐ u ∂seg, u ∈ Icc (-1:ℝ) 1 :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

namespace Good

lemma it {f : ℝ → ℝ} (hf : Test f) : Integrable f seg := hf.integrable seg_mem

lemma isph {f : S 2 → ℝ} (hf : OnS f) : Integrable f (sigma 2) :=
  hf.integrable (Filter.Eventually.of_forall fun _ => mem_univ _)

lemma atDot {f : ℝ → ℝ} (hf : Test f) (x : S 2) :
    OnS (fun z => f (dot x z)) := by
  obtain ⟨A,ha⟩ := hf.bdd
  exact ⟨hf.meas.comp (dot_cont x).measurable, A, fun y _ => ha _ (dot_range x y)⟩

lemma atFluct {f : ℝ → ℝ} (hf : Test f) {n : ℕ} (x : Fin n → S 2) :
    OnS (fluct x f) :=
  (Good.sum Finset.univ (a := fun i y => f (dot (x i) y))
    (fun i _ => hf.atDot (x i))).sub (Good.const _)

end Good

lemma test_poly (p : Polynomial ℝ) : Test (fun u => p.eval u) :=
  Good.compact isCompact_Icc p.continuous

lemma test_cap (u : ℝ) : Test (capK u) := by
  refine ⟨?_,1,fun v _ => ?_⟩
  · unfold capK
    exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
  · unfold capK
    split <;> norm_num

lemma test_smooth (t : ℝ) : Test (smoothK t) := by
  refine ⟨?_,1,fun u hu => ?_⟩
  · unfold smoothK
    fun_prop
  · have h : 1 ≤ 1 + 2*(1-u)/t^2 :=
      le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.2)) (sq_nonneg _))
    have hp := one_le_pow₀ h (n := 4)
    have hh : 0 < (1 + 2*(1-u)/t^2)^4 := by linarith
    rw [smoothK, abs_of_pos (inv_pos.mpr hh)]
    exact inv_le_one_of_one_le₀ hp

lemma mean_add {f g : ℝ → ℝ} (hf : Test f) (hg : Test g) :
    mean (fun u => f u + g u) = mean f + mean g :=
  integral_add hf.it hg.it

lemma mean_sub {f g : ℝ → ℝ} (hf : Test f) (hg : Test g) :
    mean (fun u => f u - g u) = mean f - mean g :=
  integral_sub hf.it hg.it

lemma mean_const_mul (c : ℝ) (f : ℝ → ℝ) :
    mean (fun u => c * f u) = c * mean f :=
  integral_const_mul _ _

lemma mean_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Test (f i)) :
    mean (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, mean (f i) :=
  integral_finsetSum s (fun i hi => (hf i hi).it)

lemma mean_nonneg {f : ℝ → ℝ} (hf : ∀ u ∈ Icc (-1:ℝ) 1, 0 ≤ f u) :
    0 ≤ mean f := by
  apply integral_nonneg_of_ae
  filter_upwards [seg_mem] with u hu
  exact hf u hu

end GCV
end

noncomputable section
namespace GCV
open GeoLogCrit MeasureTheory Set

/- The sphere, the normalization of its measure, and invariance under linear
   isometries are from GeoLogarithmicCriticalCount.SphereMeasure. -/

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
  if hz : z ∈ Icc (-1 : ℝ) 1 then ⟨coordRaw z t, coordRaw_mem z t hz⟩ else e0 2

theorem point_apply {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (t : ℝ) (i : Fin 3) :
    (point z t).1 i = if i.val = 0 then Real.sqrt (1-z^2)*Real.cos t
      else if i.val = 1 then Real.sqrt (1-z^2)*Real.sin t else z := by
  rw [point, dite_eq_left hz]
  fin_cases i <;> rfl

private def twist (t : ℝ) (x : E 2) : E 2 :=
  toE ![x 0 * Real.cos t - x 1 * Real.sin t, x 0 * Real.sin t + x 1 * Real.cos t, x 2]

private theorem twist_norm (t : ℝ) (x : E 2) : ‖twist t x‖ = ‖x‖ := by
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

theorem measurable_point : Measurable (Function.uncurry point) := by
  have hraw : Continuous (fun x : ℝ × ℝ => coordRaw x.1 x.2) := by
    unfold coordRaw toE
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hv : Measurable (fun x : ℝ × ℝ => (point x.1 x.2).1) := by
    have e : (fun x : ℝ × ℝ => (point x.1 x.2).1) = (fun x : ℝ × ℝ =>
        if x.1 ∈ Icc (-1 : ℝ) 1 then coordRaw x.1 x.2 else (e0 2).1) := by
      funext x
      by_cases h : x.1 ∈ Icc (-1 : ℝ) 1 <;> simp [point, h]
    rw [e]
    exact Measurable.ite (measurable_fst measurableSet_Icc) hraw.measurable measurable_const
  exact hv.subtype_mk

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

end GCV
end

noncomputable section
namespace GCV
open GeoLogCrit MeasureTheory Set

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

private theorem twist_average (f : S 2 → ℝ) (p : S 2) :
    (∫ t in (0:ℝ)..(2*Real.pi), f (sphereIsoEquiv (twistIso t) p)) =
    (∫ t in (0:ℝ)..(2*Real.pi), f (point (dot north p) t)) := by
  obtain ⟨θ, h⟩ := twist_point p
  simp_rw [h, dot_north]
  rw [intervalIntegral.integral_comp_add_right (fun t => f (point (p.1 2) t)) θ]
  simpa only [zero_add, add_comm θ] using
    (sphericalPeriod f (p.1 2)).intervalIntegral_add_eq θ 0

private theorem twist_fubini (f : S 2 → ℝ) (hf : Measurable f)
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

theorem avg_sigma (f : S 2 → ℝ) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ p, |f p| ≤ C) :
    ((∫ z in (-1:ℝ)..1, ∫ t in (0:ℝ)..(2*Real.pi), f (point z t))/(4*Real.pi)) =
      ∫ p, f p ∂sigma 2 := by
  let g : ℝ → ℝ := fun z => ∫ t in (0:ℝ)..(2*Real.pi), f (point z t)
  have hg : Measurable g := by
    have hu : Measurable (Function.uncurry (fun z t => f (point z t))) :=
      hf.comp measurable_point
    have hs := hu.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Ioc (0:ℝ) (2*Real.pi)))
    simpa only [g, intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
      using hs.measurable
  have bg : ∃ C : ℝ, ∀ t ∈ Icc (-1:ℝ) 1, |g t| ≤ C := by
    obtain ⟨C,hC⟩ := hb
    refine ⟨C * |2*Real.pi - 0|, fun z _ => ?_⟩
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    rw [Real.norm_eq_abs]
    exact hC _
  have he := twist_fubini f hf hb
  simp_rw [twist_average] at he
  change (∫ p, g (dot north p) ∂sigma 2) = _ at he
  rw [integral_dot north g hg bg] at he
  apply (div_eq_iff (by positivity : (4:ℝ)*Real.pi ≠ 0)).mpr
  change (∫ z in (-1:ℝ)..1, g z) = _
  linarith

end GCV
end

noncomputable section
namespace GCV
open GeoLogCrit MeasureTheory Set Polynomial

/- The angular average of an odd power vanishes by a half-turn.
   Keeping both even and odd moments removes all square roots from the recurrence. -/

private def zonWave (x : S 2) (t : ℝ) : ℝ :=
  x.1 0 * Real.cos t + x.1 1 * Real.sin t

private def zonArg (x : S 2) (z t : ℝ) : ℝ :=
  x.1 2 * z + Real.sqrt (1-z^2) * zonWave x t

private def zonMom (x : S 2) (n k : ℕ) (z : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..(2*Real.pi), (zonWave x t)^k * (zonArg x z t)^n

private theorem zonOdd (x : S 2) (k : ℕ) :
    (∫ t in (0:ℝ)..(2*Real.pi), (zonWave x t)^(2*k+1)) = 0 := by
  let F : ℝ → ℝ := fun t => (zonWave x t)^(2*k+1)
  have hper : Function.Periodic F (2*Real.pi) := by
    intro t
    simp [F, zonWave, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hneg : (fun t => F (t + Real.pi)) = fun t => -F t := by
    funext t
    have h : zonWave x (t + Real.pi) = -zonWave x t := by
      simp [zonWave, Real.sin_add_pi, Real.cos_add_pi]
      exact add_comm _ _
    unfold F
    rw [h, pow_succ, pow_succ, pow_mul, pow_mul, neg_sq, mul_neg]
  have hs : (∫ t in (0:ℝ)..(2*Real.pi), F (t + Real.pi)) =
      (∫ t in (0:ℝ)..(2*Real.pi), F t) := by
    rw [intervalIntegral.integral_comp_add_right F Real.pi]
    simpa only [zero_add, add_comm Real.pi] using hper.intervalIntegral_add_eq Real.pi 0
  rw [hneg, intervalIntegral.integral_neg] at hs
  change (∫ t in (0:ℝ)..(2*Real.pi), F t) = 0
  linarith

private theorem zonStep (x : S 2) (n k : ℕ) (z : ℝ) :
    zonMom x (n+1) k z = x.1 2 * z * zonMom x n k z +
      Real.sqrt (1-z^2) * zonMom x n (k+1) z := by
  have hfun :
      (fun t => (zonWave x t)^k * (zonArg x z t)^(n+1)) =
        fun t => x.1 2 * z * ((zonWave x t)^k * (zonArg x z t)^n) +
          Real.sqrt (1-z^2) * ((zonWave x t)^(k+1) * (zonArg x z t)^n) := by
    funext t
    unfold zonArg
    ring
  unfold zonMom
  rw [hfun, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  all_goals
    apply Continuous.intervalIntegrable
    unfold zonArg zonWave
    fun_prop

private theorem zon_deg (b : ℝ) (p : ℝ[X]) {n : ℕ} (hp : p.natDegree ≤ n) :
    (C b * X * p).natDegree ≤ n+1 := by
  exact natDegree_mul_le.trans (by
    have h : (C b * X).natDegree ≤ 1 := (natDegree_C_mul_le b X).trans natDegree_X_le
    omega)

private theorem zonReps (x : S 2) (n k : ℕ) :
    (∃ q : ℝ[X], q.natDegree ≤ n ∧ ∀ z ∈ Icc (-1:ℝ) 1, q.eval z = zonMom x n (2*k) z) ∧
    (∃ q : ℝ[X], q.natDegree ≤ n+1 ∧ ∀ z ∈ Icc (-1:ℝ) 1,
      q.eval z = Real.sqrt (1-z^2)*zonMom x n (2*k+1) z) := by
  induction n generalizing k with
  | zero =>
    constructor
    · refine ⟨C (∫ t in (0:ℝ)..(2*Real.pi), (zonWave x t)^(2*k)), by simp, ?_⟩
      intro z _
      simp [zonMom]
    · refine ⟨0, by simp, ?_⟩
      intro z _
      simp [zonMom, zonOdd]
  | succ n ih =>
    obtain ⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ := ih k
    obtain ⟨r,hr,er⟩ := (ih (k+1)).1
    constructor
    · refine ⟨C (x.1 2) * X * p + q, ?_, ?_⟩
      · exact (natDegree_add_le _ _).trans (max_le (zon_deg _ _ hp) hq)
      · intro z hz
        rw [eval_add, eval_mul, eval_mul, eval_C, eval_X, ep z hz, eq z hz, zonStep]
    · refine ⟨C (x.1 2) * X * q + (1-X^2)*r, ?_, ?_⟩
      · refine (natDegree_add_le _ _).trans (max_le (zon_deg _ _ hq) ?_)
        have h2 : (1-X^2 : ℝ[X]).natDegree ≤ 2 := by
          refine (natDegree_sub_le _ _).trans ?_
          simp
        exact natDegree_mul_le.trans (by omega)
      · intro z hz
        have hsq := Real.sq_sqrt (show 0 ≤ 1-z^2 by nlinarith [hz.1,hz.2])
        rw [eval_add, eval_mul, eval_mul, eval_C, eval_X, eval_mul, eval_sub, eval_one,
          eval_pow, eval_X, eq z hz, er z hz, zonStep, show 2*(k+1) = 2*k+1+1 by omega]
        linear_combination -(zonMom x n (2*k+1+1) z)*hsq

private theorem zonPoly (x : S 2) (p : ℝ[X]) :
    ∃ q : ℝ[X], q.natDegree ≤ p.natDegree ∧ ∀ z ∈ Icc (-1:ℝ) 1,
      q.eval z = ∫ t in (0:ℝ)..(2*Real.pi), p.eval (zonArg x z t) := by
  refine induction_with_natDegree_le (fun r : ℝ[X] => ∃ q : ℝ[X],
    q.natDegree ≤ p.natDegree ∧ ∀ z ∈ Icc (-1:ℝ) 1, q.eval z =
      ∫ t in (0:ℝ)..(2*Real.pi), r.eval (zonArg x z t)) p.natDegree ?_ ?_ ?_ p le_rfl
  · exact ⟨0, by simp, by simp⟩
  · intro n c _ h
    obtain ⟨q,hq,eq⟩ := (zonReps x n 0).1
    refine ⟨C c * q, (natDegree_C_mul_le c q).trans (hq.trans h), ?_⟩
    intro z hz
    simp only [eval_mul, eval_C, eval_pow, eval_X, eq z hz, zonMom, Nat.mul_zero,
      pow_zero, one_mul, intervalIntegral.integral_const_mul]
  · rintro p₁ p₂ _ _ ⟨q,hq,eq⟩ ⟨r,hr,er⟩
    refine ⟨q+r, (natDegree_add_le _ _).trans (max_le hq hr), ?_⟩
    intro z hz
    simp only [eval_add, eq z hz, er z hz]
    symm
    apply intervalIntegral.integral_add
    · exact (p₁.continuous.comp (show Continuous (zonArg x z) by
        unfold zonArg zonWave; fun_prop)).intervalIntegrable _ _
    · exact (p₂.continuous.comp (show Continuous (zonArg x z) by
        unfold zonArg zonWave; fun_prop)).intervalIntegrable _ _

private theorem zonPoint (x : S 2) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) (t : ℝ) :
    dot x (point z t) = zonArg x z t := by
  rw [dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  change (∑ i : Fin 3, (point z t).1 i * star (x.1 i)) = _
  rw [Fin.sum_univ_three, point_apply hz, point_apply hz, point_apply hz]
  norm_num [zonArg, zonWave]
  ring

private theorem zonNorth (x : S 2) (p : ℝ[X]) :
    ∃ q : ℝ[X], q.natDegree ≤ p.natDegree ∧ ∀ f : ℝ → ℝ, Measurable f →
    (∃ B : ℝ, ∀ t ∈ Icc (-1:ℝ) 1, |f t| ≤ B) →
    (∫ y, p.eval (dot x y) * f (dot north y) ∂sigma 2) = mean (fun u => q.eval u * f u) := by
  obtain ⟨q,hq,eq⟩ := zonPoly x p
  refine ⟨C ((2*Real.pi)⁻¹) * q, (natDegree_C_mul_le _ q).trans hq, ?_⟩
  rintro f hf ⟨B,hB⟩
  let F := fun y : S 2 => p.eval (dot x y) * f (dot north y)
  have hF : Measurable F :=
    (p.continuous.measurable.comp (dot_cont x).measurable).mul (hf.comp (dot_cont north).measurable)
  have bF : ∃ M : ℝ, ∀ y, |F y| ≤ M := by
    obtain ⟨L,hL⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
      p.continuous.continuousOn
    refine ⟨L*B, fun y => ?_⟩
    have hy : |p.eval (dot x y)| ≤ L := by
      rw [← Real.norm_eq_abs]
      exact hL _ (dot_range _ _)
    unfold F
    rw [abs_mul]
    exact mul_le_mul hy (hB _ (dot_range _ _)) (abs_nonneg _) ((abs_nonneg _).trans hy)
  have hI : (∫ z in (-1:ℝ)..1, ∫ t in (0:ℝ)..(2*Real.pi), F (point z t)) =
      ∫ z in (-1:ℝ)..1, q.eval z * f z := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
    have hn (t : ℝ) : dot north (point z t) = z := by
      rw [dot_north, point_apply hz]
      rfl
    simp only [F, hn, zonPoint x hz, eq z hz, intervalIntegral.integral_mul_const]
  rw [← avg_sigma F hF bF, hI, mean_integral]
  simp only [eval_mul, eval_C, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  field_simp
  ring

/- The Householder isometries and the invariance of sigma used here are from
   GeoLogarithmicCriticalCount.SphereMeasure. -/
theorem zonal (x v : S 2) (p : Polynomial ℝ) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ p.natDegree ∧ ∀ f : ℝ → ℝ, Measurable f →
    (∃ C : ℝ, ∀ t ∈ Icc (-1:ℝ) 1, |f t| ≤ C) →
    (∫ y, p.eval (dot x y) * f (dot v y) ∂sigma 2) = mean (fun u => q.eval u * f u) := by
  let T := (householderIso north).symm.trans (householderIso v)
  let U := sphereIsoEquiv T
  have hU : U north = v := by
    apply Subtype.ext
    change householderIso v ((householderIso north).symm north.1) = v.1
    have h : (householderIso north).symm north.1 = (e0 2).1 := by
      rw [← householderIso_apply_e0 north, LinearIsometryEquiv.symm_apply_apply]
    rw [h, householderIso_apply_e0]
  have hi (u y : S 2) : dot (U u) (U y) = dot u y := T.inner_map_map u.1 y.1
  obtain ⟨q,hq,eq⟩ := zonNorth (U.symm x) p
  refine ⟨q,hq,fun f hf bf => ?_⟩
  have h1 (y : S 2) : dot x (U y) = dot (U.symm x) y := by
    simpa only [U.apply_symm_apply] using hi (U.symm x) y
  have h2 (y : S 2) : dot v (U y) = dot north y := by
    simpa only [hU] using hi north y
  have hmp : MeasurePreserving U (sigma 2) (sigma 2) := measurePreserving_sphereIsoEquiv_sigma T
  rw [← hmp.integral_comp U.measurableEmbedding (fun y => p.eval (dot x y) * f (dot v y))]
  simp_rw [h1, h2]
  exact eq f hf bf

end GCV
end

namespace GCV
open Polynomial
noncomputable section

def P : ℕ → Polynomial ℝ
  | 0 => 1
  | k + 1 => X * P k + C ((k : ℝ) + 1)⁻¹ * ((X ^ 2 - 1) * derivative (P k))

theorem P_zero : P 0 = 1 := rfl

theorem P_one (k : ℕ) : (P k).eval 1 = 1 := by
  induction k with
  | zero => simp [P]
  | succ k ih => simp [P,ih]

def legWeight (n : ℕ) : ℝ := (n : ℝ) * (n + 1 : ℝ)
def legFlux (q : Polynomial ℝ) : Polynomial ℝ := (X ^ 2 - 1) * derivative q

private theorem P_raise (k : ℕ)
    (h : derivative (legFlux (P k)) = C (legWeight k) * P k) :
    derivative (P (k+1)) = C ((k : ℝ)+1) * P k + X * derivative (P k) := by
  rw [P, derivative_add, derivative_mul, derivative_X, derivative_C_mul,
    ← legFlux, h]
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_mul, eval_C, eval_one, eval_X, legWeight]
  have hn : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem P_ode (k : ℕ) : derivative (legFlux (P k)) = C (legWeight k) * P k := by
  induction k with
  | zero => simp [legFlux,P,legWeight]
  | succ k ih =>
    have hs : legFlux (P (k+1)) =
        C ((k : ℝ)+1) * ((X ^ 2 - 1) * P k) + X * legFlux (P k) := by
      unfold legFlux
      rw [P_raise k ih]
      ring
    rw [hs, derivative_add, derivative_C_mul, derivative_mul, derivative_sub,
      derivative_X_sq, derivative_one, derivative_mul (f := X), derivative_X, ih]
    apply Polynomial.funext
    intro x
    rw [P]
    simp only [legFlux, legWeight, eval_add, eval_mul, eval_C, eval_pow,
      eval_sub, eval_zero, eval_one, eval_X, Nat.cast_succ]
    have hn : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem P_derivative (k : ℕ) :
    derivative (P (k+1)) = C ((k : ℝ)+1) * P k + X * derivative (P k) :=
  P_raise k (P_ode k)

theorem legWeight_lt {n k : ℕ} (h : n < k) : legWeight n < legWeight k := by
  have hn : (n : ℝ) < k := by exact_mod_cast h
  unfold legWeight
  nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < (k : ℝ) + n + 1 by positivity)]

private theorem coeff_flux (q : Polynomial ℝ) (j : ℕ) :
    (derivative (legFlux q)).coeff j =
      legWeight j * q.coeff j - ((j:ℝ)+1)*((j:ℝ)+2)*q.coeff (j+2) := by
  rw [legFlux, sub_mul, one_mul, coeff_derivative, coeff_sub, pow_two, mul_assoc,
    coeff_X_mul, coeff_derivative]
  cases j with
  | zero => simp [legWeight]; ring
  | succ j =>
    rw [coeff_X_mul, coeff_derivative]
    simp only [legWeight, Nat.cast_succ]
    ring

theorem P_ne (k : ℕ) : P k ≠ 0 := by
  intro h
  have h1 := P_one k
  simp [h] at h1

theorem P_natDegree (k : ℕ) : (P k).natDegree = k := by
  let d := (P k).natDegree
  have e := coeff_flux (P k) d
  rw [P_ode, coeff_C_mul, coeff_eq_zero_of_natDegree_lt
    (show (P k).natDegree < d+2 by unfold d; omega), mul_zero, sub_zero] at e
  have hc : (P k).coeff d ≠ 0 := leadingCoeff_ne_zero.mpr (P_ne k)
  have eq := mul_right_cancel₀ hc e
  change d = k
  rcases lt_trichotomy d k with h|h|h
  · exact ((legWeight_lt h).ne eq.symm).elim
  · exact h
  · exact ((legWeight_lt h).ne eq).elim

private theorem flux_reduce (Q : Polynomial ℝ) (d : ℕ) (hd : Q.natDegree = d) :
    let R := derivative (legFlux Q) - C (legWeight d) * Q
    R = 0 ∨ R.natDegree < d := by
  intro R
  by_cases hR : R = 0
  · exact .inl hR
  right
  by_contra! hh
  have hzero : R.coeff R.natDegree = 0 := by
    conv_lhs => lhs; unfold R
    rw [coeff_sub, coeff_C_mul, coeff_flux, coeff_eq_zero_of_natDegree_lt
      (show Q.natDegree < R.natDegree + 2 by omega), mul_zero, sub_zero]
    rcases Nat.eq_or_lt_of_le hh with h|h
    · rw [h, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < R.natDegree by omega)]
      ring
  exact leadingCoeff_ne_zero.mpr hR hzero

private theorem flux_green (k d : ℕ) (Q : Polynomial ℝ) :
    let R := derivative (legFlux Q) - C (legWeight d) * Q
    (legWeight k - legWeight d) *
      (∫ x in (-1:ℝ)..1, (P k).eval x * Q.eval x) =
      ∫ x in (-1:ℝ)..1, (P k).eval x * R.eval x := by
  intro R
  let W := legFlux (P k) * Q - P k * legFlux Q
  have hw : derivative W = C (legWeight k - legWeight d) * (P k * Q) - P k * R := by
    unfold W R
    rw [derivative_sub, derivative_mul, derivative_mul (f := P k), P_ode, map_sub]
    unfold legFlux
    ring
  have hz : (∫ x in (-1:ℝ)..1, (derivative W).eval x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => W.eval x) (fun x _ => W.hasDerivAt x)
      ((derivative W).continuous.intervalIntegrable _ _)]
    simp [W,legFlux]
  rw [hw] at hz
  simp only [eval_sub,eval_mul,eval_C] at hz
  rw [intervalIntegral.integral_sub
    (f := fun x => (legWeight k - legWeight d) * ((P k).eval x * Q.eval x))
    (g := fun x => (P k).eval x * R.eval x)
    ((continuous_const.mul ((P k).continuous.mul Q.continuous)).intervalIntegrable _ _)
    (((P k).continuous.mul R.continuous).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hz
  exact sub_eq_zero.mp hz

theorem P_ortho (k : ℕ) (Q : Polynomial ℝ) (h : Q.natDegree < k) :
    (∫ x in (-1:ℝ)..1, (P k).eval x * Q.eval x) = 0 := by
  generalize hd : Q.natDegree = d at h ⊢
  induction d using Nat.strong_induction_on generalizing Q with
  | ind d ih =>
    let R := derivative (legFlux Q) - C (legWeight d) * Q
    have hz : (∫ x in (-1:ℝ)..1, (P k).eval x * R.eval x) = 0 := by
      rcases flux_reduce Q d hd with e|e
      · change R = 0 at e
        simp [e]
      · exact ih R.natDegree e R rfl (lt_trans e h)
    have he := flux_green k d Q
    change (legWeight k - legWeight d) *
      (∫ x in (-1:ℝ)..1, (P k).eval x * Q.eval x) = _ at he
    exact (mul_eq_zero.mp (he.trans hz)).resolve_left (sub_ne_zero.mpr (legWeight_lt h).ne')

end
end GCV

namespace GCV
open Polynomial
noncomputable section

theorem P_neg_one (k : ℕ) : (P k).eval (-1) = (-1 : ℝ) ^ k := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [P]
    simp [ih,pow_succ]

theorem P_ode_eval (k : ℕ) (x : ℝ) :
    (1 - x^2) * (derivative (derivative (P k))).eval x =
    2*x*(derivative (P k)).eval x - legWeight k * (P k).eval x := by
  have h := congrArg (fun q : Polynomial ℝ => q.eval x) (P_ode k)
  simp only [legFlux, derivative_mul, derivative_sub, derivative_X_sq, derivative_one,
    eval_add,eval_sub,eval_mul,eval_zero,eval_C,eval_X,eval_pow,eval_one] at h
  linarith

private def legE (k : ℕ) (x : ℝ) :=
  legWeight k * ((P k).eval x)^2 + (1-x^2) * ((derivative (P k)).eval x)^2

private theorem legE_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (legE k) (2*x*((derivative (P k)).eval x)^2) x := by
  have hp := (P k).hasDerivAt x
  have hd := (derivative (P k)).hasDerivAt x
  have hv := (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).pow 2)
  have he := ((hp.pow 2).const_mul (legWeight k)).add (hv.mul (hd.pow 2))
  have hr := congrArg (fun d : ℝ => (derivative (P k)).eval x * d) (P_ode_eval k x)
  convert he using 1 <;> first | rfl | (dsimp; linarith only [hr])

theorem leg_energy (k : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    legWeight k * ((P k).eval x)^2 + (1-x^2) * ((derivative (P k)).eval x)^2 ≤
      legWeight k := by
  change legE k x ≤ _
  have hdiff : Differentiable ℝ (legE k) := fun t => (legE_deriv k t).differentiableAt
  rcases le_total 0 x with hx0|hx0
  · have hmono : MonotoneOn (legE k) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) hdiff.continuous.continuousOn
        hdiff.differentiableOn
      intro y hy
      have hy0 : 0 ≤ y := interior_subset hy
      rw [(legE_deriv k y).deriv]
      positivity
    have hend : legE k 1 = legWeight k := by simp [legE,P_one]
    exact (hmono hx0 (show 1 ∈ Set.Ici (0:ℝ) by simp) hx.2).trans_eq hend
  · have hmono : AntitoneOn (legE k) (Set.Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _) hdiff.continuous.continuousOn
        hdiff.differentiableOn
      intro y hy
      have hy0 : y ≤ 0 := interior_subset hy
      rw [(legE_deriv k y).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hend : legE k (-1) = legWeight k := by
      have hm : ((-1:ℝ)^k)^2 = 1 := by
        rw [← pow_mul,Nat.mul_comm,pow_mul]
        norm_num
      simp [legE,P_neg_one,hm]
    exact (hmono (show (-1:ℝ) ∈ Set.Iic 0 by simp) hx0 hx.1).trans_eq hend

theorem legWeight_pos {k : ℕ} (h : 1 ≤ k) : 0 < legWeight k := by
  simpa [legWeight] using legWeight_lt (show 0 < k from h)

theorem P_abs (k : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    |(P k).eval x| ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simp [P]
  have hn : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  have hsq : ((P k).eval x)^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ (legWeight_pos hk)
    rw [mul_one]
    exact (le_add_of_nonneg_right (mul_nonneg hn (sq_nonneg _))).trans (leg_energy k x hx)
  rw [abs_le]
  constructor <;> nlinarith

theorem P_deriv_abs (k : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    |(derivative (P k)).eval x| ≤ legWeight k := by
  induction k with
  | zero => simp [P,legWeight]
  | succ k ih =>
    rw [P_derivative,eval_add,eval_mul,eval_mul,eval_C,eval_X]
    have hx' : |x| ≤ 1 := abs_le.mpr hx
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (k : ℝ)+1 by positivity)]
    have h := mul_le_mul_of_nonneg_left (P_abs k x hx)
      (show 0 ≤ (k : ℝ)+1 by positivity)
    have h' := mul_le_mul hx' ih (abs_nonneg _) zero_le_one
    unfold legWeight at h' ⊢
    push_cast
    linarith

theorem P_near (k : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |(P k).eval x - 1| ≤ 2*(k:ℝ)^2*(1-x) := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun y => (P k).eval y) (f' := fun y => (derivative (P k)).eval y)
    (C := legWeight k) (a := x) (b := 1)
    (fun y _ => ((P k).hasDerivAt y).hasDerivWithinAt)
    (fun y hy => by
      rw [Real.norm_eq_abs]
      exact P_deriv_abs k y ⟨by linarith [hy.1],hy.2.le⟩)
    1 (Set.right_mem_Icc.mpr hx')
  rw [Real.norm_eq_abs,P_one,abs_sub_comm] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hx')
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simp [legWeight]
  · have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    unfold legWeight
    nlinarith

end
end GCV

namespace GCV
open Polynomial
noncomputable section

private def legF (k : ℕ) : Polynomial ℝ :=
  4 * (1 - X^2)^2 * (derivative (P k))^2
    - 4 * X * (1-X^2) * derivative (P k) * P k
    + (4 * C (legWeight k) * (1-X^2) + 2) * (P k)^2

private theorem legF_id (k : ℕ) (x : ℝ) :
    (1-x^2) * (derivative (legF k)).eval x + x * (legF k).eval x =
      2*x*((P k).eval x)^2 := by
  simp only [legF, derivative_add, derivative_sub, derivative_mul,
    derivative_one, derivative_X, derivative_ofNat, derivative_C, derivative_sq,
    eval_zero,eval_one,eval_ofNat,eval_X,eval_C,eval_pow,eval_mul,eval_add,eval_sub]
  have hr := congrArg (fun r : ℝ =>
    (8 * (1-x^2)^2 * (derivative (P k)).eval x - 4*x*(1-x^2)*(P k).eval x) * r)
      (P_ode_eval k x)
  linarith only [hr]

private theorem legF_lower (k : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    2 * ((1-x^2) * (derivative (P k)).eval x)^2 ≤ (legF k).eval x := by
  have hm : 0 ≤ legWeight k := by unfold legWeight; positivity
  have hv : 0 ≤ 1-x^2 := by nlinarith
  simp only [legF,eval_add,eval_sub,eval_pow,eval_mul,eval_C,eval_X,eval_one,eval_ofNat]
  have h : 0 ≤ 2*((1-x^2) * (derivative (P k)).eval x - x*(P k).eval x)^2 +
      (4*legWeight k + 2)*(1-x^2)*((P k).eval x)^2 := by positivity
  linarith only [h]

private theorem legF_mono (k : ℕ) (u t : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) (ht : t < 1) :
    (legF k).eval u ^ 2 * (1-t^2) ≤ (legF k).eval t ^ 2 * (1-u^2) := by
  let g (x : ℝ) := (legF k).eval x ^ 2 / (1-x^2)
  have hg (x : ℝ) (hx : x ∈ Set.Icc u t) : HasDerivAt g
      (4*x*(legF k).eval x*((P k).eval x)^2 / (1-x^2)^2) x := by
    have h1 := hu.trans hx.1
    have h2 := hx.2.trans_lt ht
    have hv : 0 < 1-x^2 := by nlinarith
    have H := (((legF k).hasDerivAt x).pow 2).div
      ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).pow 2)) hv.ne'
    convert H using 1
    dsimp
    congr 1
    have hr := congrArg (fun q : ℝ => (legF k).eval x * q) (legF_id k x)
    linarith only [hr]
  have hm : MonotoneOn g (Set.Icc u t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hg x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hm : x ∈ Set.Icc u t := interior_subset hx
      have h1 := hu.trans hm.1
      have h2 := hm.2.trans_lt ht
      have hn : 0 ≤ (legF k).eval x :=
        (show 0 ≤ 2 * ((1-x^2) * (derivative (P k)).eval x)^2 by positivity).trans
          (legF_lower k x h1 h2.le)
      rw [(hg x hm).deriv]
      positivity
  have he := hm (Set.left_mem_Icc.mpr hut) (Set.right_mem_Icc.mpr hut) hut
  exact (div_le_div_iff₀ (show 0 < 1-u^2 by nlinarith)
    (show 0 < 1-t^2 by nlinarith)).mp he

private theorem legF_edge (k : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hs : legWeight k * (1-x^2) ≤ 2) : (legF k).eval x ≤ 18 := by
  have hmem : x ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith,hx'⟩
  have hv : 0 ≤ 1-x^2 := by nlinarith
  have he := leg_energy k x hmem
  have hp := P_abs k x hmem
  have hp2 : ((P k).eval x)^2 ≤ 1 := by nlinarith [(abs_le.mp hp).1, (abs_le.mp hp).2]
  have hL : ((1-x^2)*(derivative (P k)).eval x)^2 ≤ 2 := by
    have hm : 0 ≤ legWeight k := by unfold legWeight; positivity
    have hD := (le_add_of_nonneg_left
      (mul_nonneg hm (sq_nonneg ((P k).eval x)))).trans he
    have hh := mul_le_mul_of_nonneg_right hD hv
    linarith only [hh,hs]
  have hh := mul_le_mul_of_nonneg_right he hv
  have hm : (x*(P k).eval x)^2 ≤ 1 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hp2 (sq_nonneg x)).trans (by nlinarith)
  have hn : -2*(x*(P k).eval x)*((1-x^2)*(derivative (P k)).eval x) ≤ 3 := by
    nlinarith only [hm,hL,sq_nonneg (x*(P k).eval x + (1-x^2)*(derivative (P k)).eval x)]
  simp only [legF,eval_add,eval_sub,eval_pow,eval_mul,eval_C,eval_X,eval_one,eval_ofNat]
  linarith only [hp2,hh,hn,hs]

private theorem leg_flux_bound (k : ℕ) (hk : 1 ≤ k)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ((1-u^2)*(derivative (P k)).eval u)^4 ≤ 81 * legWeight k * (1-u^2) := by
  have hl := legWeight_pos hk
  have hl' : 1 ≤ legWeight k := by
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    unfold legWeight
    nlinarith
  let t := 1 - (legWeight k)⁻¹
  have ht : t < 1 := sub_lt_self 1 (inv_pos.mpr hl)
  have ht0 : 0 ≤ t := sub_nonneg.mpr (inv_le_one_of_one_le₀ hl')
  have hv : 0 ≤ 1-u^2 := by nlinarith
  have hid : legWeight k * (1-t^2) = 1 + t := by
    unfold t
    field_simp
    ring
  by_cases hut : u ≤ t
  · have hm := legF_mono k u t hu hut ht
    have h1 := legF_edge k t ht0 ht.le (by linarith)
    have h2 := legF_lower k t ht0 ht.le
    have h3 := legF_lower k u hu hu'
    have h4 : (legF k).eval t ^ 2 ≤ 324 := by
      nlinarith [sq_nonneg ((1-t^2)*(derivative (P k)).eval t)]
    have h5 : (legF k).eval u ^ 2 ≤ 324*legWeight k*(1-u^2) := by
      calc
        _ ≤ (legF k).eval u ^ 2 * (1 + t) := by
          exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
        _ = ((legF k).eval u ^ 2 * (1-t^2)) * legWeight k := by rw [← hid]; ring
        _ ≤ ((legF k).eval t ^ 2 * (1-u^2)) * legWeight k :=
          mul_le_mul_of_nonneg_right hm hl.le
        _ ≤ (324*(1-u^2))*legWeight k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hv) hl.le
        _ = _ := by ring
    have h6 := pow_le_pow_left₀ (show 0 ≤ 2*((1-u^2)*(derivative (P k)).eval u)^2
      by positivity) h3 2
    linarith only [h5,h6]
  · have hsmall : legWeight k*(1-u^2) ≤ 2 := by
      have hle : 1-u^2 ≤ 1-t^2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hle hl.le]
    have he := leg_energy k u ⟨by linarith,hu'⟩
    have hD := (le_add_of_nonneg_left
      (mul_nonneg hl.le (sq_nonneg ((P k).eval u)))).trans he
    have he' : ((1-u^2)*(derivative (P k)).eval u)^2 ≤ legWeight k*(1-u^2) := by
      linarith only [mul_le_mul_of_nonneg_right hD hv]
    have h0 := mul_nonneg hl.le hv
    have he'' := pow_le_pow_left₀ (sq_nonneg _) he' 2
    linarith only [he'',mul_le_mul_of_nonneg_right hsmall h0,h0]

theorem P_integral (k : ℕ) (u : ℝ) :
    legWeight k * (∫ x in u..1, (P k).eval x) =
      (1-u^2) * (derivative (P k)).eval u := by
  have he : (∫ x in u..1, (derivative (legFlux (P k))).eval x) =
      (legFlux (P k)).eval 1 - (legFlux (P k)).eval u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (legFlux (P k)).hasDerivAt x)
      ((derivative (legFlux (P k))).continuous.intervalIntegrable _ _)
  rw [P_ode] at he
  simp only [eval_mul,eval_C,intervalIntegral.integral_const_mul] at he
  rw [he]
  simp [legFlux]
  ring

theorem P_cap : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      (∫ x in u..1, (P k).eval x)^2 ≤ C * Real.sqrt (1-u) / (k:ℝ)^3 := by
  refine ⟨16,by norm_num,?_⟩
  intro k hk u hu hu'
  let I := ∫ x in u..1, (P k).eval x
  have h0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hl := legWeight_pos hk
  have hh := leg_flux_bound k hk u hu hu'
  rw [← P_integral] at hh
  have hi : legWeight k ^ 3 * I^4 ≤ 81 * (1-u^2) := by
    apply le_of_mul_le_mul_left _ hl
    dsimp only [I]
    linarith only [hh]
  have hle : ((k:ℝ)^2)^3 ≤ legWeight k ^ 3 := by
    apply pow_le_pow_left₀ (sq_nonneg _)
    unfold legWeight
    nlinarith
  have hs : (I^2 * (k:ℝ)^3)^2 ≤ (16 * Real.sqrt (1-u))^2 := by
    rw [mul_pow (16:ℝ), Real.sq_sqrt (sub_nonneg.mpr hu')]
    have hu2 : 1-u^2 ≤ 2*(1-u) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hle (show 0 ≤ I^4 by positivity), hi,
      hu2,hu']
  apply (le_div_iff₀ (by positivity : 0 < (k:ℝ)^3)).mpr
  exact le_of_sq_le_sq hs (by positivity)

end
end GCV

namespace GCV
open Polynomial MeasureTheory
noncomputable section

private def smoothY (t u : ℝ) := 1 + 2 * (1-u) / t^2
private def smoothPrimitive (t u : ℝ) := t^2 * (10 - 3*smoothY t u) / (48*(smoothY t u)^3)
private def smoothMinor (t u : ℝ) := (5 - smoothY t u) / 4 * smoothK t u

private theorem smoothY_pos (t u : ℝ) (hu : u ≤ 1) : 0 < smoothY t u := by
  have : 0 ≤ 1-u := sub_nonneg.mpr hu
  unfold smoothY
  positivity

private theorem smoothPrimitive_deriv (t u : ℝ) (ht : 0 < t) (hu : u ≤ 1) :
    HasDerivAt (smoothPrimitive t) (smoothMinor t u) u := by
  have hy := smoothY_pos t u hu
  have he : HasDerivAt (smoothY t) (-2/t^2) u := by
    have h := (hasDerivAt_const u (1:ℝ)).add
      ((((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id' u)).const_mul 2).div_const (t^2))
    convert h using 1 <;> first | rfl | ring
  have h := (((hasDerivAt_const u (10:ℝ)).sub
    (he.const_mul 3)).const_mul (t^2)).div ((he.pow 3).const_mul 48)
      (show 48*(smoothY t u)^3 ≠ 0 by positivity)
  convert h using 1
  · rfl
  change (5 - smoothY t u) / 4 * ((smoothY t u)^4)⁻¹ = _
  dsimp
  field_simp
  ring

private theorem P_lower (k : ℕ) (hk : 1 ≤ k) (u : ℝ) (hu : u ∈ Set.Icc (-1:ℝ) 1) :
    1 - 2*(k:ℝ)^2*(1-u) ≤ (P k).eval u := by
  rcases le_total 0 u with hu0|hu0
  · linarith [(abs_le.mp (P_near k u hu0 hu.2)).1]
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h1 : (1:ℝ) ≤ (k:ℝ)^2 := by nlinarith
    have h2 : (1:ℝ) ≤ 1-u := by linarith
    linarith [one_le_mul_of_one_le_of_one_le h1 h2,(abs_le.mp (P_abs k u hu)).1]

theorem P_smooth (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : 0 < t)
    (hkt : (k:ℝ)*t ≤ 1/2) :
    t^2/32 ≤ mean (fun u => (P k).eval u * smoothK t u) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht1 : t ≤ 1 := by nlinarith
  have hsq : 2*(k:ℝ)^2 ≤ 1/(2*t^2) := by
    rw [le_div_iff₀ (by positivity : 0 < 2*t^2)]
    nlinarith [sq_nonneg ((k:ℝ)*t), mul_self_le_mul_self
      (show 0 ≤ (k:ℝ)*t by positivity) hkt]
  have hab : (-1:ℝ) ≤ 1 := by norm_num
  have hy : Continuous (smoothY t) := by unfold smoothY; fun_prop
  have hs : ContinuousOn (smoothK t) (Set.Icc (-1:ℝ) 1) := by
    change ContinuousOn (fun u => ((smoothY t u)^4)⁻¹) _
    exact (hy.pow 4).continuousOn.inv₀ fun u hu => pow_ne_zero _ (smoothY_pos t u hu.2).ne'
  have hmi : IntervalIntegrable (smoothMinor t) volume (-1:ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    have hm : Continuous (fun u => (5 - smoothY t u) / 4) := by fun_prop
    exact hm.continuousOn.mul hs
  have hi : IntervalIntegrable (fun u => (P k).eval u * smoothK t u) volume (-1:ℝ) 1 :=
    ContinuousOn.intervalIntegrable_of_Icc hab ((P k).continuous.continuousOn.mul hs)
  have hcmp := intervalIntegral.integral_mono_on hab hmi hi (by
    intro u hu
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ smoothK t u by unfold smoothK; positivity)
    refine le_trans ?_ (P_lower k hk u hu)
    unfold smoothY
    have hh := mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr hu.2)
    rw [show (5-(1+2*(1-u)/t^2))/4 = 1 - 1/(2*t^2)*(1-u) by field_simp; ring]
    linarith only [hh])
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := smoothPrimitive t) (fun u hu => smoothPrimitive_deriv t u ht
      ((Set.uIcc_of_le hab ▸ hu : u ∈ Set.Icc (-1:ℝ) 1).2)) hmi
  have htop : smoothPrimitive t 1 = 7*t^2/48 := by
    simp [smoothPrimitive,smoothY]
    ring
  have hbottom : smoothPrimitive t (-1) ≤ 0 := by
    have h1 : 4 ≤ smoothY t (-1) := by
      unfold smoothY
      have h2 : 3 ≤ 2 * (1 - (-1:ℝ)) / t^2 := by
        rw [le_div_iff₀ (by positivity : 0 < t^2)]
        nlinarith
      linarith
    unfold smoothPrimitive
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))
      (by
        have : 0 < smoothY t (-1) := by linarith
        positivity)
  rw [mean_integral]
  linarith only [hf,htop,hbottom,hcmp,sq_nonneg t]

end
end GCV

namespace GCV

private noncomputable def bandTail (R x : ℝ) : ℝ :=
  if x ≤ R then 6 * R - 3 * (Real.sqrt R * Real.sqrt x) else 2 * (R^2 / x)

private theorem bandSmall (R x : ℝ) (hR : 0 ≤ R) (hx : x ≤ R) :
    Real.sqrt R * Real.sqrt x ≤ R := by
  have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) (Real.sqrt_nonneg R)
  rwa [← sq,Real.sq_sqrt hR] at h

private theorem bandTail_nonneg (R x : ℝ) (hR : 0 ≤ R) (hx : 0 < x) :
    0 ≤ bandTail R x := by
  unfold bandTail
  split
  · next h => linarith [bandSmall R x hR h]
  · positivity

private theorem bandTail_step (R x : ℝ) (hR : 0 ≤ R) (hx : 0 < x) :
    min (Real.sqrt R * Real.sqrt x) (R^2 / x) + bandTail R (2*x) ≤ bandTail R x := by
  unfold bandTail
  by_cases h : x ≤ R
  · rw [ite_eq_left h]
    refine le_trans (add_le_add_left (min_le_left _ _) _) ?_
    by_cases hh : 2*x ≤ R
    · rw [ite_eq_left hh,Real.sqrt_mul (show (0:ℝ) ≤ 2 by norm_num)]
      have he : 4 ≤ 3 * Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg (2:ℝ)]
      linarith only [mul_le_mul_of_nonneg_right he
        (show 0 ≤ Real.sqrt R * Real.sqrt x by positivity)]
    · rw [ite_eq_right hh]
      have he : R^2 / (2*x) ≤ R := by
        rw [div_le_iff₀ (by positivity : 0 < 2*x)]
        nlinarith
      linarith [bandSmall R x hR h]
  · rw [ite_eq_right h,ite_eq_right (show ¬ 2*x ≤ R by linarith)]
    refine le_trans (add_le_add_left (min_le_right _ _) _) ?_
    apply le_of_eq
    field_simp
    ring

theorem dyadic_sum (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (C R : ℝ) (hc : 0 ≤ C)
    (hr : 1 ≤ R) (hb : ∀ J : ℕ, 1 ≤ J →
      (∑ k ∈ Finset.Ico J (2*J), w k) ≤ C * min (Real.sqrt R * Real.sqrt (J:ℝ)) (R^2 / (J:ℝ)))
    (M : ℕ) : (∑ k ∈ Finset.Ico 1 (M+1), w k) ≤ 10 * C * R := by
  have hR : 0 ≤ R := by linarith
  have aux (J : ℕ) (hj : 1 ≤ J) :
      (∑ k ∈ Finset.Ico J (M+1), w k) ≤ C * bandTail R J := by
    generalize hd : M+1-J = d
    induction d using Nat.strong_induction_on generalizing J with
    | ind d ih =>
      have hj' : 0 < (J:ℝ) := by exact_mod_cast hj
      by_cases he : M+1 ≤ J
      · rw [Finset.Ico_eq_empty_of_le he,Finset.sum_empty]
        exact mul_nonneg hc (bandTail_nonneg R J hR hj')
      have hsub : Finset.Ico J (M+1) ⊆
          Finset.Ico J (2*J) ∪ Finset.Ico (2*J) (M+1) := by
        intro k hk
        simp only [Finset.mem_Ico,Finset.mem_union] at *
        omega
      have hdis : Disjoint (Finset.Ico J (2*J)) (Finset.Ico (2*J) (M+1)) := by
        apply Finset.disjoint_left.mpr
        intro k h₁ h₂
        exact (Finset.mem_Ico.mp h₁).2.not_ge (Finset.mem_Ico.mp h₂).1
      have hh := ih (M+1-2*J) (by omega) (2*J) (by omega) rfl
      apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hw k))
      rw [Finset.sum_union hdis]
      apply le_trans (add_le_add (hb J hj) hh)
      rw [← mul_add,Nat.cast_mul,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (bandTail_step R J hR hj') hc
  refine (aux 1 le_rfl).trans ?_
  rw [Nat.cast_one,bandTail,ite_eq_left hr]
  have he : 0 ≤ Real.sqrt R * Real.sqrt 1 := by positivity
  linarith only [mul_nonneg hc he, mul_nonneg hc hR]

end GCV

noncomputable section
namespace GCV
open GeoLogCrit MeasureTheory Set Polynomial

def φ (k : ℕ) (u : ℝ) := (P k).eval u
def cf (k : ℕ) (f : ℝ → ℝ) : ℝ := mean (fun u => φ k u * f u)
def len (k : ℕ) : ℝ := cf k (φ k)
def weight {n : ℕ} (x : Fin n → S 2) (k : ℕ) := energy x (φ k) / (len k)^2

lemma test_φ (k : ℕ) : Test (φ k) := test_poly (P k)

lemma len_pos (k : ℕ) : 0 < len k := by
  rw [len, cf, mean_integral]
  refine div_pos (intervalIntegral.integral_pos (by norm_num : (-1:ℝ) < 1)
    (((P k).continuous.mul (P k).continuous).continuousOn) ?_ ?_) (by norm_num)
  · exact fun u _ => mul_self_nonneg _
  · exact ⟨1, by norm_num, by simp [φ,P_one]⟩

lemma energy_nn {n : ℕ} (x : Fin n → S 2) (f : ℝ → ℝ) : 0 ≤ energy x f :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma weight_nn {n : ℕ} (x : Fin n → S 2) (k : ℕ) : 0 ≤ weight x k :=
  div_nonneg (energy_nn x _) (sq_nonneg _)

lemma cf_ortho (k : ℕ) (q : Polynomial ℝ) (h : q.natDegree < k) :
    cf k (fun u => q.eval u) = 0 := by
  rw [cf, mean_integral]
  exact (congrArg (fun u : ℝ => u / 2) (P_ortho k q h)).trans (zero_div _)

lemma mean_φ {k : ℕ} (hk : 1 ≤ k) : mean (φ k) = 0 := by
  simpa only [cf,eval_one,mul_one] using cf_ortho k 1 (by simpa using (show 0 < k by omega))

lemma cf_zero {k j : ℕ} (hj : j < k) : cf j (φ k) = 0 := by
  rw [cf]
  simp_rw [mul_comm (φ j _) (φ k _)]
  exact cf_ortho k (P j) (by rwa [P_natDegree])

lemma cf_sub {f g : ℝ → ℝ} (hf : Test f) (hg : Test g) (k : ℕ) (c : ℝ) :
    cf k (fun u => f u - c * g u) = cf k f - c * cf k g := by
  simp only [cf, mul_sub, mul_left_comm (φ k _) c]
  rw [mean_sub ((test_φ k).mul hf) ((Good.const c).mul ((test_φ k).mul hg)),
    mean_const_mul]

lemma poly_split {k : ℕ} (hk : 1 ≤ k) {q : Polynomial ℝ} (hq : q.natDegree ≤ k) :
    ∃ (c : ℝ) (r : Polynomial ℝ), r.natDegree < k ∧ q = r + C c * P k := by
  have hp : P k ≠ 0 := by
    intro he
    have hh := P_one k
    simp [he] at hh
  have hn : (P k).coeff k ≠ 0 := by
    simpa only [leadingCoeff, P_natDegree] using leadingCoeff_ne_zero.mpr hp
  let c := q.coeff k / (P k).coeff k
  refine ⟨c, q - C c * P k, ?_, (sub_add_cancel _ _).symm⟩
  suffices (q - C c * P k).natDegree ≤ k-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_sub, coeff_C_mul]
  by_cases e : j = k
  · rw [e, show c * (P k).coeff k = q.coeff k from div_mul_cancel₀ _ hn, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < j by omega),
      coeff_eq_zero_of_natDegree_lt (show (P k).natDegree < j by rw [P_natDegree]; omega)]
    ring

end GCV
end

noncomputable section
namespace GCV
open GeoLogCrit MeasureTheory Set Polynomial

lemma lower_moment (x v : S 2) (k : ℕ) (r : Polynomial ℝ) (hr : r.natDegree < k) :
    (∫ y, φ k (dot x y) * r.eval (dot v y) ∂sigma 2) = 0 := by
  obtain ⟨s,hs,H⟩ := zonal v x r
  specialize H (φ k) (test_φ k).meas (test_φ k).bdd
  simp_rw [mul_comm (φ k _) (r.eval _)]
  rw [H]
  simp_rw [mul_comm (s.eval _) (φ k _)]
  exact cf_ortho k s (hs.trans_lt hr)

lemma project_factor (x v : S 2) {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, ∀ f : ℝ → ℝ, Test f →
    (∫ y, φ k (dot x y) * f (dot v y) ∂sigma 2) = c * cf k f := by
  obtain ⟨q,hq,H⟩ := zonal x v (P k)
  rw [P_natDegree] at hq
  obtain ⟨c,r,hr,rfl⟩ := poly_split hk hq
  have he (f : ℝ → ℝ) (hf : Test f) :
      (∫ y, φ k (dot x y) * f (dot v y) ∂sigma 2) =
      mean (fun u => r.eval u * f u) + c * cf k f := by
    unfold φ
    rw [H f hf.meas hf.bdd]
    simp only [eval_add, eval_C, eval_mul, add_mul, mul_assoc]
    rw [mean_add ((test_poly r).mul hf) ((Good.const c).mul ((test_poly (P k)).mul hf)),
      mean_const_mul]
    rfl
  have hrr := he _ (test_poly r)
  rw [lower_moment x v k r hr, cf_ortho k r hr, mul_zero, add_zero] at hrr
  have h0 := (integral_eq_zero_iff_of_nonneg (fun t => mul_self_nonneg (r.eval t))
    ((test_poly r).mul (test_poly r)).it).mp hrr.symm
  refine ⟨c,fun f hf => ?_⟩
  rw [he f hf]
  suffices mean (fun u => r.eval u * f u) = 0 by rw [this,zero_add]
  rw [mean, ← integral_zero (μ := seg) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [h0] with t ht
  change r.eval t * r.eval t = 0 at ht
  rw [mul_self_eq_zero.mp ht,zero_mul]

lemma project_at (x v : S 2) {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ} (hf : Test f) :
    (∫ y, φ k (dot x y) * f (dot v y) ∂sigma 2) =
    cf k f / len k * (∫ y, φ k (dot x y) * φ k (dot v y) ∂sigma 2) := by
  obtain ⟨c,hc⟩ := project_factor x v hk
  rw [hc _ hf,hc _ (test_φ k), ← len]
  have hl := len_pos k
  field_simp

lemma fluctuate_phi {n : ℕ} (x : Fin n → S 2) {k : ℕ} (hk : 1 ≤ k) (z : S 2) :
    fluct x (φ k) z = ∑ i, φ k (dot (x i) z) := by
  rw [fluct,mean_φ hk,mul_zero,sub_zero]

lemma cov_sum {n : ℕ} (x : Fin n → S 2) {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ} (hf : Test f) :
    (∫ y, fluct x (φ k) y * fluct x f y ∂sigma 2) =
    ∑ i, ∑ j, ∫ y, φ k (dot (x i) y) * f (dot (x j) y) ∂sigma 2 := by
  have hi (i : Fin n) : OnS (fun y => φ k (dot (x i) y)) := (test_φ k).atDot (x i)
  have hj (j : Fin n) : OnS (fun y => f (dot (x j) y)) := hf.atDot (x j)
  simp_rw [fluctuate_phi x hk, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => ((hi i).mul (hf.atFluct x)).isph)]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [fluct,mul_sub,Finset.mul_sum]
  have h (j : Fin n) := (hi i).mul (hj j)
  have s := Good.sum Finset.univ
    (a := fun j y => φ k (dot (x i) y) * f (dot (x j) y)) (fun j _ => h j)
  rw [integral_sub s.isph ((hi i).mul (Good.const ((n:ℝ) * mean f))).isph,
    integral_mul_const, dot_mean (x i) _ (test_φ k).meas,
    mean_φ hk, zero_mul, sub_zero, integral_finsetSum _ (fun j _ => (h j).isph)]

lemma covariance {n : ℕ} (x : Fin n → S 2) {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ} (hf : Test f) :
    (∫ y, fluct x (φ k) y * fluct x f y ∂sigma 2) = cf k f / len k * energy x (φ k) := by
  rw [cov_sum x hk hf,energy]
  simp_rw [pow_two, cov_sum x hk (test_φ k), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    project_at (x i) (x j) hk hf

end GCV
end

noncomputable section
namespace GCV
open GeoLogCrit MeasureTheory Set Polynomial

lemma fluct_sub {n : ℕ} (x : Fin n → S 2) {f g : ℝ → ℝ} (hf : Test f) (hg : Test g)
    (c : ℝ) (z : S 2) :
    fluct x (fun t => f t - c * g t) z = fluct x f z - c * fluct x g z := by
  simp only [fluct, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [mean_sub hf ((Good.const c).mul hg), mean_const_mul]
  ring

lemma subtract_const {n : ℕ} (x : Fin n → S 2) {f : ℝ → ℝ} (hf : Test f) (c : ℝ) :
    energy x (fun t => f t - c) = energy x f := by
  have h (z : S 2) : fluct x (fun t => f t - c) z = fluct x f z := by
    rw [fluct,mean_sub hf (Good.const c),fluct, Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mean,integral_const,
      probReal_univ,one_smul]
    ring
  simp only [energy,h]

lemma square_energy {n : ℕ} (x : Fin n → S 2) {f : ℝ → ℝ} (hf : Test f)
    {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    energy x (fun t => f t - c * φ k t) + weight x k * (cf k f)^2 =
      energy x f + (c - cf k f / len k)^2 * energy x (φ k) := by
  have eq (z : S 2) :
      (fluct x (fun t => f t - c * φ k t) z)^2 =
      ((fluct x f z)^2 - (2*c) * (fluct x (φ k) z * fluct x f z)) +
        c^2 * (fluct x (φ k) z)^2 := by
    rw [fluct_sub x hf (test_φ k)]
    ring
  have ha := hf.atFluct x
  have hb := (test_φ k).atFluct x
  have i := ha.pow 2
  have j := (Good.const (2*c)).mul (hb.mul ha)
  have r := (Good.const (c^2)).mul (hb.pow 2)
  rw [energy]
  simp_rw [eq]
  rw [integral_add (i.sub j).isph r.isph,integral_sub i.isph j.isph,
    integral_const_mul,integral_const_mul,covariance x hk hf]
  simp only [weight,energy]
  have ht := len_pos k
  field_simp
  ring

lemma lower_unchanged {n : ℕ} (x : Fin n → S 2) {f : ℝ → ℝ} (hf : Test f)
    (k : ℕ) (c : ℝ) :
    (∑ j ∈ Finset.Ico 1 k, weight x j * (cf j (fun t => f t - c * φ k t))^2) =
    (∑ j ∈ Finset.Ico 1 k, weight x j * (cf j f)^2) := by
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [cf_sub hf (test_φ k),cf_zero (Finset.mem_Ico.mp hj).2,mul_zero,sub_zero]

lemma bess {n : ℕ} (x : Fin n → S 2) (f : ℝ → ℝ) (hf : Test f) (M : ℕ) :
    (∑ k ∈ Finset.Ico 1 (M+1), weight x k * (cf k f)^2) ≤ energy x f := by
  induction M generalizing f with
  | zero =>
    rw [zero_add, Finset.Ico_self, Finset.sum_empty]
    exact energy_nn x f
  | succ m ih =>
    have hk : 1 ≤ m + 1 := by omega
    let c := cf (m+1) f / len (m+1)
    let g := fun t => f t - c * φ (m+1) t
    have hg : Test g := hf.sub ((Good.const c).mul (test_φ (m+1)))
    have low := ih g hg
    unfold g at low
    rw [lower_unchanged x hf] at low
    rw [Finset.sum_Ico_succ_top hk]
    refine (add_le_add low (le_refl _)).trans ?_
    rw [square_energy x hf hk,show c - cf (m+1) f / len (m+1) = 0 from sub_self _]
    simp

lemma reverse_bess {n : ℕ} (x : Fin n → S 2) (f : ℝ → ℝ) (hf : Test f) (M : ℕ)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ M) :
    energy x f ≤ energy x (fun t => f t - p.eval t) +
      ∑ k ∈ Finset.Ico 1 (M+1), weight x k * (cf k f)^2 := by
  induction M generalizing f p with
  | zero =>
    rw [zero_add,Finset.Ico_self,Finset.sum_empty,add_zero,
      eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)]
    simp only [eval_C,subtract_const x hf,le_refl]
  | succ m ih =>
    have hk : 1 ≤ m+1 := by omega
    obtain ⟨c,r,hr,rfl⟩ := poly_split hk hp
    let g := fun t => f t - c * φ (m+1) t
    have hg : Test g := hf.sub ((Good.const c).mul (test_φ (m+1)))
    have hi := ih g hg r (by omega)
    unfold g at hi
    rw [lower_unchanged x hf] at hi
    have pe : (fun t => f t - c * φ (m+1) t - r.eval t) =
        (fun t => f t - (r + C c * P (m+1)).eval t) := by
      ext t
      rw [eval_add,eval_mul,eval_C,φ]
      ring
    rw [pe] at hi
    rw [Finset.sum_Ico_succ_top hk, ← add_assoc]
    refine le_trans ?_ (add_le_add hi (le_refl _))
    rw [square_energy x hf hk]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (energy_nn x _))

lemma energy_bound {n : ℕ} (x : Fin n → S 2) (f : ℝ → ℝ) (hf : Test f)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ p : Polynomial ℝ, energy x (fun t => f t - p.eval t) ≤ ε)
    (B : ℝ) (hs : ∀ M : ℕ,
      (∑ k ∈ Finset.Ico 1 (M+1), weight x k * (cf k f)^2) ≤ B) : energy x f ≤ B := by
  by_contra! he
  obtain ⟨p,hp⟩ := ha ((energy x f - B)/2) (by linarith)
  have h1 := reverse_bess x f hf p.natDegree p le_rfl
  have h2 := hs p.natDegree
  linarith

end GCV
end

/-!
This file works with the verified modules
Conjectures.EdgePublic.GeoSmoothToCapCount.Transport (Localized.far),
Conjectures.EdgePublic.GeoSmoothToCapCount.Growth (massMix, rescale),
Conjectures.EdgePublic.GeoSmoothToCapCount.Density (DiskAccuracy, diskOne),
Conjectures.EdgePublic.GeoSmoothToCapCount.Smoothing (diskControl),
Conjectures.EdgePublic.GeoSmoothToCapCount.Covering (terminal) and
Conjectures.EdgePublic.GeoSmoothToCapCount.Scales (makeParams).
We use the scale comparison method of Growth and Density with a smaller
logarithmic exponent, keeping the order of the disk kernel fixed at four.
-/

noncomputable section
namespace GCV
open GeoLogCrit CapScale CapSmooth MeasureTheory Filter

variable {N : ℕ} {x : Fin N → S 2} {B t m η : ℝ}

private lemma log_drift_four {a b : ℝ} (z w : S 2)
    (hB : 0 < B) (ha : 0 < a) (hb : B ≤ b) (hd : a ≤ b + dist z w) :
    Real.log a - Real.log b ≤ 10 * W (-((1:ℝ)/8)) B z w := by
  have hb' := hB.trans_le hb
  have hu := div_pos ha hb'
  let v := bracket (dist z w / B)
  have hv : 0 < v := bracket_pos _
  have hratio : a / b ≤ 2 * Real.sqrt v := by
    have hsq : dist z w / B ≤ Real.sqrt v :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
    have hone : 1 ≤ Real.sqrt v :=
      Real.one_le_sqrt.mpr (bracket_ge _)
    calc
      a / b ≤ (b + dist z w) / b := div_le_div_of_nonneg_right hd hb'.le
      _ = 1 + dist z w / b := by rw [add_div, div_self hb'.ne']
      _ ≤ 1 + dist z w / B :=
        by
          have hdiv : dist z w / b ≤ dist z w / B :=
            div_le_div_of_nonneg_left dist_nonneg hB hb
          linarith only [hdiv]
      _ ≤ 2 * Real.sqrt v := by linarith only [hsq, hone]
  have hroot := Real.rpow_le_rpow hu.le hratio (by norm_num : (0:ℝ) ≤ 1/4)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hv.le,
      show (1:ℝ)/2 * (1/4) = 1/8 by norm_num] at hroot
  have hpow : (2:ℝ)^((1:ℝ)/4) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1:ℝ)/4 ≤ 1)
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu ((1:ℝ)/4))
  rw [Real.log_rpow hu, Real.log_div ha.ne' hb'.ne'] at hlog
  have hv' := Real.rpow_pos_of_pos hv ((1:ℝ)/8)
  have hsmall := hroot.trans (mul_le_mul_of_nonneg_right hpow hv'.le)
  rw [W, weightR, neg_neg]
  change Real.log a - Real.log b ≤ 10 * v^((1:ℝ)/8)
  linarith only [hsmall, hlog, hv']

private lemma anchor_drift_four [NeZero N] (x : Fin N → S 2)
    (hB : 0 < B) (z w : S 2) :
    anchor x 0 B w ≤ anchor x 0 B z + 10 * W (-((1:ℝ)/8)) B z w := by
  let i := tagPt x 0 B w
  have h := anchorHigh (le_refl (0:ℝ)) B z (x := x) i
  have hu := log_drift_four z w hB
    (by positivity : 0 < B + dist z (x i))
    (le_add_of_nonneg_right (dist_nonneg (x := w) (y := x i)))
    (by linarith only [dist_triangle z w (x i)])
  change Hrow 0 x i - penalty 0 B (dist w (x i)) ≤ _
  simp only [penalty, ite_true] at h ⊢
  linarith only [h, hu]

private lemma log_localized_four [NeZero N] (par : Params 2 0 (growth 0) m 2)
    (st : Stage x 0 m η B) (hm : 10 ≤ η * countB 2 N B) :
    Localized m (1/8) B (η * countB 2 N B) (fieldF x 0 B) := by
  refine ⟨st.pos, st.small, le_rfl, by norm_num,
    by linarith [par.wide, par.hd'], by linarith only [hm],
    fieldInt par.hd par.hi x B, ?_, ?_⟩
  · intro z
    simpa only [levelB, radiusU, mul_zero, neg_zero, Real.rpow_zero, mul_one] using st.mass z
  · intro w z y
    have h₁ := anchor_drift_four x st.pos z w
    have h₂ := anchor_drift_four x st.pos w z
    rw [Wcomm _ _ w z] at h₂
    have h₃ := mul_le_mul_of_nonneg_right hm (Wpos (-((1:ℝ)/8)) B z w).le
    unfold fieldF
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂, h₃,
      le_abs_self (Utotal 0 x y - anchor x 0 B z),
      neg_le_abs (Utotal 0 x y - anchor x 0 B z)]

private lemma broad_mass_four {V : ℝ} {f : S 2 → S 2 → ℝ}
    (h : Localized m (1/8) B V f) (ht : B ≤ t) (z : S 2) :
    weightedMass 2 t (f z) z ≤
      t^2 * (extendC 2 2 m (1/8) * V * (t / B)^((1:ℝ)/4)) := by
  have hB := h.pos
  have ht₀ := hB.trans_le ht
  have hV := h.nn
  have hm := moment_pos h.dim m
  have h₀ := overlap_pos h.dim 2 m
  let K := (1 + moment 2 m) * B^2 * V * (t / B)^((1:ℝ)/4)
  have hK : 0 ≤ K := by unfold K; positivity
  have hpoint (v : S 2) :
      W 2 t v z * weightedMass m B (f z) v ≤ W (2-1/8) t v z * K := by
    have hu := rescale (by norm_num : (0:ℝ) ≤ 1/8) hB ht v z
    rw [show 2*((1:ℝ)/8) = 1/4 by norm_num] at hu
    have hb := (h.far z v).trans
      (mul_le_mul_of_nonneg_left hu
        (show 0 ≤ (1+moment 2 m) * B^2 * V by positivity))
    apply (mul_le_mul_of_nonneg_left hb (Wpos _ _ _ _).le).trans
    rw [sub_eq_add_neg, ← Wmul]
    unfold K
    exact le_of_eq (by ring)
  have hint :
      (∫ v, W 2 t v z * weightedMass m B (f z) v ∂sigma 2) ≤
        (∫ v, W (2-1/8) t v z * K ∂sigma 2) :=
    integral_mono_of_nonneg
      (Eventually.of_forall fun v => mul_nonneg (Wpos _ _ v z).le (weightedNN _ _ _ v))
      ((Wint _ _ _ _).mul_const K) (Eventually.of_forall hpoint)
  have hm₀ : 0 ≤ m := by linarith [h.decay]
  have step := massMix h.dim (by norm_num : (0:ℝ) ≤ 2) hm₀ hB h.small ht (h.int z) z
  have hi := Wupper h.dim (a := 2-1/8) (by norm_num) ht₀ z
  rw [integral_mul_const] at hint
  apply le_of_mul_le_mul_left _ (mul_pos h₀ (pow_pos hB 2))
  apply (step.trans (hint.trans (mul_le_mul_of_nonneg_right hi hK))).trans
  have hmul : overlap 2 2 m * extendC 2 2 m (1/8) =
      (1 + moment 2 m) * moment 2 (2 - 1/8) := by
    unfold extendC
    exact mul_div_cancel₀ _ h₀.ne'
  apply le_of_eq
  unfold K
  linear_combination -B^2 * t^2 * V * (t / B)^((1:ℝ)/4) * hmul

private lemma field_average_four [NeZero N] (par : Params 2 0 (growth 0) m 2)
    (st : Stage x 0 m η B) (hm : 10 ≤ η * countB 2 N B)
    (ht : B ≤ t) (ht' : t ≤ 2) (z : S 2) :
    A 0 t (fieldF x 0 B z) z ≤
      maxP 2 0 * extendC 2 2 m (1/8) * (η * countB 2 N B) * (t/B)^((1:ℝ)/4) := by
  have hp := st.pos.trans_le ht
  have hu := broad_mass_four (log_localized_four par st hm) ht z
  have hn := normalP_le par.hd par.hi hp ht'
  have hmax := maxP_pos par.hd par.hi
  rw [asWeighted 0 hp, sub_zero, Nat.cast_ofNat]
  apply (mul_le_mul (div_le_div_of_nonneg_right hn (sq_nonneg _)) hu
    (weightedNN _ _ _ _) (div_nonneg hmax.le (sq_nonneg _))).trans
  rw [← mul_assoc, div_mul_cancel₀ _ (pow_pos hp 2).ne']
  exact le_of_eq (by ring)

private lemma disk_accuracy_four [NeZero N] (par : Params 2 0 (growth 0) m 2)
    (st : Stage x 0 m η B) (hm : 10 ≤ η * countB 2 N B)
    {D M : ℝ} (hD : 0 < D) (hM : η * countB 2 N B ≤ M)
    (ctrl : ∀ (μ ν : Measure (S 2)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (c : ℝ), Adjusted μ ν 0 c → ∀ z r, 0 < r →
      |disk μ 4 r z - disk ν 4 r z| ≤ D * A 0 r (pressure μ ν 0 c) z) :
    DiskAccuracy x 4 B (1/4) (D * (maxP 2 0 * extendC 2 2 m (1/8)) * M) := by
  intro z t ht ht'
  let c := (N:ℝ) * meanK 2 0 - anchor x 0 B z
  have hn := (sizePos N).le
  have adj : Adjusted (particles x) (flat 2 N) 0 c := by
    refine ⟨fun _ => ?_, fun h => (h rfl).elim⟩
    rw [particlesReal, flatReal hn]
  have fq := fieldPressure hn
    (show anchor x 0 B z = (N:ℝ) * meanK 2 0 - c by unfold c; ring)
  have dr : disk (flat 2 N) 4 t z = (N:ℝ) * w0 2 4 t := by
    rw [← diskEq 4 t z, disk, flatInt hn]
    rfl
  have ht₀ := st.pos.trans_le ht
  have hctrl := ctrl (particles x) (flat 2 N) c adj z t ht₀
  rw [← fq, dr] at hctrl
  have hmul := mul_pos (maxP_pos par.hd par.hi) (extendC_pos par.hd 2 m (1/8))
  have hpow := (Real.rpow_pos_of_pos (div_pos ht₀ st.pos) ((1:ℝ)/4)).le
  have hall := (field_average_four par st hm ht ht' z).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hmul.le) hpow)
  apply (hctrl.trans (mul_le_mul_of_nonneg_left hall hD.le)).trans
  exact le_of_eq (by ring)

private lemma disk_four_le_total (μ : Measure (S 2)) [IsFiniteMeasure μ] (t : ℝ) (z : S 2) :
    disk μ 4 t z ≤ μ.real Set.univ := by
  have hc : Integrable (fun _ : S 2 => (1:ℝ)) μ := integrable_const _
  have hi := integral_mono (Wint μ 4 t z) hc
    (fun y => Wle (t := t) (by norm_num : (0:ℝ) ≤ 4) y z)
  simpa only [disk, integral_const, smul_eq_mul, mul_one] using hi

private lemma disk_small_n_four (x : Fin N → S 2) (t : ℝ) (z : S 2) :
    |disk (particles x) 4 t z - (N:ℝ) * w0 2 4 t| ≤ N := by
  have ha := disk_four_le_total (particles x) t z
  rw [particlesReal] at ha
  have hb : w0 2 4 t ≤ 1 := by
    simpa [w0] using disk_four_le_total (sigma 2) t (e0 2)
  have hn := (Nat.cast_nonneg (α := ℝ) N)
  have h₀ : 0 ≤ w0 2 4 t := diskNN _ _ _ _
  rw [abs_le]
  constructor
  · linarith only [diskNN (particles x) 4 t z, mul_le_mul_of_nonneg_left hb hn]
  · exact (sub_le_self _ (mul_nonneg hn h₀)).trans ha

private lemma disk_below_base_four [NeZero N] {M K : ℝ}
    (hB : 0 < B) (h₂ : B ≤ 2) (hM : countB 2 N B ≤ M)
    (hK : 0 < K) (h : DiskAccuracy x 4 B (1/4) K)
    (z : S 2) (ht : 0 < t) (hu : t ≤ B) :
    |disk (particles x) 4 t z - (N:ℝ) * w0 2 4 t| ≤ K + M * moment 2 4 := by
  have mono (μ : Measure (S 2)) [IsFiniteMeasure μ] :
      disk μ 4 t z ≤ disk μ 4 B z :=
    integral_mono (Wint μ 4 t z) (Wint μ 4 B z)
      (fun y => Wlarger (by norm_num : (0:ℝ) ≤ 4) ht hu y z)
  have hp := (mono (particles x)).trans (diskOne le_rfl (by norm_num) hB h₂ hM h z)
  have hw : (N:ℝ)*w0 2 4 t ≤ M * moment 2 4 := by
    rw [← diskEq 4 t z]
    calc
      _ ≤ (N:ℝ)*(moment 2 4 * B^2) :=
        mul_le_mul_of_nonneg_left
          ((mono (sigma 2)).trans (Wupper le_rfl (by norm_num) hB z)) (sizePos N).le
      _ = countB 2 N B * moment 2 4 := by unfold countB; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hM (moment_pos le_rfl 4).le
  have h₀ : 0 ≤ w0 2 4 t := diskNN _ _ _ _
  rw [abs_le]
  constructor
  · linarith only [hw, hK, diskNN (particles x) 4 t z]
  · exact (sub_le_self _ (mul_nonneg (sizePos N).le h₀)).trans hp

private lemma count_scale_four {N : ℕ} (hb : 0 < B) (h : 1 ≤ countB 2 N B)
    (ht : 0 < t) : t / B ≤ Real.sqrt (N:ℝ) * t := by
  have hu : 1 ≤ Real.sqrt (N:ℝ) * B := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hb.le)
    rw [one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact h
  apply (div_le_iff₀ hb).mpr
  calc
    t = 1 * t := (one_mul _).symm
    _ ≤ (Real.sqrt (N:ℝ) * B) * t := mul_le_mul_of_nonneg_right hu ht.le
    _ = _ := by ring

theorem disk_bound_four :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ x : Fin n → GeoLogCrit.S 2, Opt 0 x →
      ∀ (z : GeoLogCrit.S 2) (t : ℝ), 1 ≤ Real.sqrt (n:ℝ)*t → t ≤ 2 →
      |disk (particles x) 4 t z - (n:ℝ)*w0 2 4 t| ≤
        C*(Real.sqrt (n:ℝ)*t)^((1:ℝ)/4) := by
  obtain ⟨k, par⟩ := makeParams (le_refl 2) (by norm_num : (-1:ℝ) < 0) (by norm_num)
  obtain ⟨η, R, L, hη, hη₁, hR, hR₁, hL, ready⟩ := terminal par k rfl
  obtain ⟨D, hD, ctrl⟩ := diskControl 3 par.hd par.lo par.hi
  simp only [show indexP 0 3 = (4:ℝ) by norm_num [indexP], mul_zero, Real.rpow_zero, mul_one] at ctrl
  let m : ℝ := ((2^k : ℕ) : ℝ)
  let M := (2:ℝ)^2 * R
  let K := D * (maxP 2 0 * extendC 2 2 m (1/8)) * M
  have hM : 0 < M := mul_pos (by norm_num) (zero_lt_one.trans_le hR)
  have hK : 0 < K := mul_pos
    (mul_pos hD (mul_pos (maxP_pos par.hd par.hi) (extendC_pos par.hd _ _ _))) hM
  have htail := mul_pos hM (moment_pos par.hd 4)
  let C := max L (K + M * moment 2 4)
  have hC : 0 < C := (add_pos hK htail).trans_le (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro n hn x ho z t ht ht'
  have : NeZero n := ⟨by omega⟩
  have ht₀ : 0 < t := pos_of_mul_pos_right (zero_lt_one.trans_le ht) (Real.sqrt_nonneg _)
  have habs : C ≤ C * (Real.sqrt (n:ℝ)*t)^((1:ℝ)/4) :=
    le_mul_of_one_le_right hC.le (Real.one_le_rpow ht (by norm_num))
  by_cases hn₀ : L ≤ (n:ℝ)
  · have ho' : Opt (2*0) x := by simpa only [mul_zero] using ho
    obtain ⟨_, B, st, hb, hb'⟩ := ready hn₀ ho'
    have hs := hR₁.trans (mul_le_mul_of_nonneg_left hb hη.le)
    have hm : η * countB 2 n B ≤ M :=
      (mul_le_of_le_one_left (countPos 2 n st.pos).le hη₁).trans hb'
    have hk : DiskAccuracy x 4 B (1/4) K := disk_accuracy_four par st hs hD hm ctrl
    rcases le_total B t with h | h
    · apply (hk z t h ht').trans
      have hkc : K ≤ C :=
        (le_add_of_nonneg_right htail.le).trans (le_max_right _ _)
      exact mul_le_mul hkc
        (Real.rpow_le_rpow (div_pos ht₀ st.pos).le
          (count_scale_four st.pos (hR.trans hb) ht₀) (by norm_num))
        (Real.rpow_pos_of_pos (div_pos ht₀ st.pos) _).le hC.le
    · have hmicro := disk_below_base_four st.pos st.small hb' hK hk z ht₀ h
      exact hmicro.trans ((le_max_right _ _).trans habs)
  · exact (disk_small_n_four x t z).trans
      ((not_le.mp hn₀).le.trans ((le_max_left _ _).trans habs))

end GCV
end

/-!
Second moment of the fourth-order radial disk. We use the verified
Conjectures.EdgePublic.GeoSmoothToCapCount.Localization (Wupper, Wint),
Conjectures.EdgePublic.GeoSmoothToCapCount.Growth (Wlarger) and
Conjectures.EdgePublic.GeoSmoothToCapCount.Energy (particlesInt).
-/

noncomputable section
namespace GCV
open GeoLogCrit MeasureTheory Filter
open CapScale (Opt W Wle Wcomm Wint Wupper Wpos bracket weightR disk diskNN diskEq
  particles particlesInt w0 moment moment_pos)
open CapSmooth (Wlarger)

variable {n : ℕ}

private lemma smooth_second_pointwise {f : S 2 → ℝ} {r K : ℝ}
    (hr : 0 < r) (h : ∀ z, |f z| ≤ K * r^((1:ℝ)/4)) :
    (∫ z, (f z)^2 ∂sigma 2) ≤ K^2 * Real.sqrt r := by
  have hpt (z : S 2) : (f z)^2 ≤ K^2 * Real.sqrt r := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) (h z) 2
    rw [sq_abs, mul_pow, ← Real.rpow_mul_natCast hr.le,
      show ((1:ℝ)/4)*(↑(2:ℕ):ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow] at hs
    exact hs
  have hi := integral_mono_of_nonneg (μ := sigma 2)
    (Eventually.of_forall fun z => sq_nonneg (f z))
    (integrable_const (K^2 * Real.sqrt r)) (Eventually.of_forall hpt)
  simpa only [integral_const, probReal_univ, one_smul] using hi

private lemma smooth_second_density {f : S 2 → ℝ} {b K : ℝ}
    (hi : Integrable f (sigma 2)) (havg : (∫ z, f z ∂sigma 2) = b)
    (hr : ∀ z, 0 ≤ f z ∧ f z ≤ K) :
    (∫ z, (f z - b)^2 ∂sigma 2) ≤ K * b := by
  have hpt (z : S 2) : (f z - b)^2 ≤ (K - 2*b) * f z + b^2 := by
    nlinarith only [mul_nonneg (hr z).1 (sub_nonneg.mpr (hr z).2)]
  have hmul := hi.const_mul (K-2*b)
  have hc : Integrable (fun _ : S 2 => b^2) (sigma 2) := integrable_const _
  have hle := integral_mono_of_nonneg
    (Eventually.of_forall fun z => sq_nonneg (f z - b))
    (hmul.add hc) (Eventually.of_forall hpt)
  apply hle.trans
  change (∫ z, (K - 2*b)*f z + b^2 ∂sigma 2) ≤ K * b
  rw [integral_add hmul hc, integral_const_mul, havg, integral_const, probReal_univ, one_smul]
  nlinarith only [sq_nonneg b]

private lemma energy_radius_id (n : ℕ) (t : ℝ) :
    (Real.sqrt (n:ℝ) * t)^2 = (n:ℝ)*t^2 := by
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

private lemma energy_big_radius {r : ℝ} (hr : 1 ≤ r) : Real.sqrt r ≤ r^2 := by
  have hp := zero_le_one.trans hr
  have hd : r ≤ r^2 := by nlinarith only [mul_nonneg hp (sub_nonneg.mpr hr)]
  exact (Real.sqrt_le_iff.mpr ⟨hp, hd⟩).trans hd

private lemma energy_small_radius {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) : r^2 ≤ Real.sqrt r := by
  have hd : r^2 ≤ r := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hu)]
  exact hd.trans (Real.le_sqrt_of_sq_le hd)

private lemma smooth_kernel_value (t : ℝ) (x z : S 2) :
    smoothK t (dot x z) = W 4 t x z := by
  have hn : 2 * (1 - (1 - dist x z ^ 2 / 2)) = dist x z ^ 2 := by ring
  have hp (v : ℝ) : v^(4:ℝ) = v^4 := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast v 4
  rw [smoothK, dot_dist, hn, W, weightR, bracket, div_pow,
    Real.rpow_neg (by positivity), hp]

private lemma smooth_center (t : ℝ) : mean (smoothK t) = w0 2 4 t := by
  have hm : Measurable (smoothK t) := by unfold smoothK; fun_prop
  rw [← dot_mean (e0 2) _ hm, w0, disk]
  exact integral_congr_ae (Eventually.of_forall fun y =>
    (smooth_kernel_value _ _ _).trans (Wcomm _ _ _ _))

private lemma smooth_fluct_disk (x : Fin n → S 2) (t : ℝ) (z : S 2) :
    fluct x (smoothK t) z = disk (particles x) 4 t z - (n:ℝ) * w0 2 4 t := by
  rw [fluct, smooth_center, disk, particlesInt]
  simp_rw [smooth_kernel_value]

private lemma smooth_particle_average (x : Fin n → S 2) (t : ℝ) :
    Integrable (disk (particles x) 4 t) (sigma 2) ∧
      (∫ z, disk (particles x) 4 t z ∂sigma 2) = (n:ℝ) * w0 2 4 t := by
  have hf : disk (particles x) 4 t = fun z => ∑ i, W 4 t z (x i) := by
    funext z
    rw [disk, particlesInt]
    exact Finset.sum_congr rfl fun i _ => Wcomm _ _ _ _
  have hi (i : Fin n) (_ : i ∈ Finset.univ) := Wint (sigma 2) 4 t (x i)
  rw [hf]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  have hrow (i : Fin n) : (∫ z, W 4 t z (x i) ∂sigma 2) = w0 2 4 t := diskEq 4 t (x i)
  simp [hrow]

private lemma smooth_center_bound (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (n:ℝ) * w0 2 4 t ≤ moment 2 4 * (n * t^2) := by
  have he : w0 2 4 t ≤ moment 2 4 * t^2 := Wupper le_rfl (by norm_num) ht (e0 2)
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)).trans (le_of_eq (by ring))

private lemma smooth_base_mass {x : Fin n → S 2} {t K : ℝ}
    (ht : 0 < t) (hr : Real.sqrt (n:ℝ) * t < 1)
    (hn : 2 ≤ n)
    (hx : ∀ (z : S 2) (u : ℝ), 1 ≤ Real.sqrt (n:ℝ)*u → u ≤ 2 →
      |disk (particles x) 4 u z - (n:ℝ)*w0 2 4 u| ≤
        K*(Real.sqrt (n:ℝ)*u)^((1:ℝ)/4)) (z : S 2) :
    0 ≤ disk (particles x) 4 t z ∧ disk (particles x) 4 t z ≤ K + moment 2 4 := by
  let r := Real.sqrt (n:ℝ)
  have hr₁ : 1 ≤ r := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hr₀ := zero_lt_one.trans_le hr₁
  have htr : t ≤ 1/r := (le_div_iff₀ hr₀).mpr (by rw [mul_comm]; exact hr.le)
  have hu : 1/r ≤ 2 :=
    ((div_le_one hr₀).mpr hr₁).trans (by norm_num)
  have hu₀ := div_pos one_pos hr₀
  have hunit : Real.sqrt (n:ℝ) * (1/r) = 1 := mul_div_cancel₀ _ hr₀.ne'
  have he := hx z (1/r) hunit.ge hu
  rw [hunit, Real.one_rpow, mul_one] at he
  have hw := smooth_center_bound n hu₀
  rw [← energy_radius_id, hunit, one_pow, mul_one] at hw
  have hmo : disk (particles x) 4 t z ≤ disk (particles x) 4 (1/r) z :=
    integral_mono (Wint (particles x) 4 t z) (Wint (particles x) 4 (1/r) z)
      fun y => Wlarger (by norm_num : (0:ℝ) ≤ 4) ht htr y z
  exact ⟨diskNN _ _ _ _, hmo.trans (by linarith only [(abs_le.mp he).2, hw])⟩

theorem smooth_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ x : Fin n → GeoLogCrit.S 2, Opt 0 x →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        energy x (smoothK t) ≤
          C * min (Real.sqrt (Real.sqrt (n:ℝ) * t)) ((n:ℝ)*t^2) := by
  obtain ⟨K, hK, diskBound⟩ := disk_bound_four
  let M := moment 2 4
  have hM : 0 < M := moment_pos le_rfl 4
  let C := max (K^2) ((K+M)*M)
  refine ⟨C, (pow_pos hK 2).trans_le (le_max_left _ _), ?_⟩
  intro n hn x ho t ht ht'
  have hr : 0 < Real.sqrt (n:ℝ)*t :=
    mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))) ht
  rw [energy]
  rcases le_or_gt 1 (Real.sqrt (n:ℝ)*t) with hl | hs
  · have hle := energy_big_radius hl
    rw [energy_radius_id] at hle
    rw [min_eq_left hle]
    have hpt (z : S 2) : |fluct x (smoothK t) z| ≤ K*(Real.sqrt (n:ℝ)*t)^((1:ℝ)/4) := by
      rw [smooth_fluct_disk]
      exact diskBound n hn x ho z t hl (ht'.trans (by norm_num))
    exact (smooth_second_pointwise hr hpt).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · have hle := energy_small_radius hr.le hs.le
    rw [energy_radius_id] at hle
    rw [min_eq_right hle]
    simp_rw [smooth_fluct_disk]
    obtain ⟨hi,havg⟩ := smooth_particle_average x t
    have hm := smooth_base_mass ht hs hn (diskBound n hn x ho)
    apply (smooth_second_density hi havg hm).trans
    apply (mul_le_mul_of_nonneg_left (smooth_center_bound n ht) (add_pos hK hM).le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end GCV
end

noncomputable section
namespace GCV
open GeoLogCrit MeasureTheory Filter Topology Set

/-- Continuous ramps equal to one on the closed side of the cap. -/
private def capRamp (u : Icc (0:ℝ) 1) (k : ℕ) : C(↥(Icc (-1:ℝ) 1), ℝ) :=
  ⟨fun x => max 0 (min 1 (1 + (k:ℝ) * (x.val - u.val))), by fun_prop⟩

private lemma capRamp_eventually (u : Icc (0:ℝ) 1) (x : Icc (-1:ℝ) 1) :
    ∀ᶠ k : ℕ in atTop, capRamp u k x = capK u.val x.val := by
  by_cases h : u.val ≤ x.val
  · apply Eventually.of_forall
    intro k
    change max 0 (min 1 (1 + (k:ℝ) * (x.val - u.val))) = _
    rw [capK, ite_eq_left h, min_eq_left (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h))), max_eq_right zero_le_one]
  · have hp := sub_pos.mpr (not_le.mp h)
    have hu : ∀ᶠ k : ℕ in atTop, 1 / (u.val - x.val) ≤ (k:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [hu] with k hk
    have hv := (div_le_iff₀ hp).mp hk
    change max 0 (min 1 (1 + (k:ℝ) * (x.val - u.val))) = _
    rw [capK, ite_eq_right h]
    exact max_eq_left ((min_le_right _ _).trans (by linarith only [hv]))

private lemma cap_poly_sequence (u : Icc (0:ℝ) 1) :
    ∃ p : ℕ → Polynomial ℝ, ∀ t ∈ Icc (-1:ℝ) 1,
      (∀ k, |capK u.val t - (p k).eval t| ≤ 2) ∧
      Tendsto (fun k => capK u.val t - (p k).eval t) atTop (𝓝 0) := by
  choose p hp using fun k : ℕ => exists_polynomial_near_continuousMap (-1) 1
    (capRamp u k) (1/((k:ℝ)+1)) (by positivity)
  refine ⟨p, ?_⟩
  intro t ht
  let x : Icc (-1:ℝ) 1 := ⟨t,ht⟩
  have appro (k : ℕ) : |capRamp u k x - (p k).eval t| ≤ 1/((k:ℝ)+1) := by
    have h := (ContinuousMap.norm_coe_le_norm
      ((p k).toContinuousMapOn (Icc (-1:ℝ) 1) - capRamp u k) x).trans (hp k).le
    rw [abs_sub_comm, ← Real.norm_eq_abs]
    exact h
  constructor
  · intro k
    have happrox : |capRamp u k x - (p k).eval t| ≤ 1 :=
      (appro k).trans ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k]))
    have hl : 0 ≤ capRamp u k x := le_max_left _ _
    have hr : capRamp u k x ≤ 1 := by
      change max 0 (min 1 (1 + (k:ℝ) * (x.val - u.val))) ≤ 1
      exact max_le zero_le_one (min_le_left _ _)
    have hv : capK u.val t = 0 ∨ capK u.val t = 1 := by unfold capK; split <;> simp
    rcases hv with hv | hv <;> rw [hv, abs_le] <;>
      constructor <;> linarith only [hl, hr, (abs_le.mp happrox).1, (abs_le.mp happrox).2]
  · have hc : Tendsto (fun k => capRamp u k x - (p k).eval t) atTop (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [sub_zero, Real.norm_eq_abs]
      exact squeeze_zero (fun _ => abs_nonneg _) appro tendsto_one_div_add_atTop_nhds_zero_nat
    exact hc.congr' ((capRamp_eventually u x).mono fun k hk => by rw [hk])

private lemma energy_vanish {n : ℕ} (x : Fin n → S 2) (f : ℕ → ℝ → ℝ)
    (hf : ∀ k, Test (f k))
    (ha : ∀ t ∈ Icc (-1:ℝ) 1, (∀ k, |f k t| ≤ 2) ∧
      Tendsto (fun k => f k t) atTop (𝓝 0)) :
    Tendsto (fun k => energy x (f k)) atTop (𝓝 0) := by
  have hb (k : ℕ) : ∀ᵐ t ∂seg, ‖f k t‖ ≤ 2 := by
    filter_upwards [seg_mem] with t ht
    rw [Real.norm_eq_abs]
    exact (ha t ht).1 k
  have hm (k : ℕ) : |mean (f k)| ≤ 2 := by
    simpa only [mean, Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (hb k)
  have hzero : Tendsto (fun k => mean (f k)) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := seg) (F := f) (f := fun _ => 0)
      (fun _ => 2) (fun k => (hf k).meas.aestronglyMeasurable)
      (integrable_const _) hb (seg_mem.mono fun t ht => (ha t ht).2)
    simpa only [mean, integral_zero] using h
  have hfl (z : S 2) : Tendsto (fun k => (fluct x (f k) z)^2) atTop (𝓝 0) := by
    have hsum := tendsto_finsetSum (f := fun (i : Fin n) k => f k (dot (x i) z))
      (a := fun _ => (0:ℝ)) Finset.univ
      (fun i _ => (ha _ (dot_range (x i) z)).2)
    simpa only [fluct, Finset.sum_const_zero, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)]
      using (hsum.sub (hzero.const_mul (n:ℝ))).pow 2
  have hbound (k : ℕ) (z : S 2) : ‖(fluct x (f k) z)^2‖ ≤ (4*(n:ℝ))^2 := by
    have hsum : |∑ i, f k (dot (x i) z)| ≤ (n:ℝ)*2 := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      have hs := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ =>
        (ha _ (dot_range (x i) z)).1 k
      simpa using hs
    have hprod : |(n:ℝ)*mean (f k)| ≤ (n:ℝ)*2 := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hm k) (Nat.cast_nonneg n)
    rw [norm_pow, Real.norm_eq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [fluct]
    exact (abs_sub _ _).trans (by linarith only [hsum,hprod])
  have hz := tendsto_integral_of_dominated_convergence (μ := sigma 2)
    (F := fun k z => (fluct x (f k) z)^2) (f := fun _ => 0)
    (fun _ => (4*(n:ℝ))^2)
    (fun k => (((hf k).atFluct x).pow 2).meas.aestronglyMeasurable)
    (integrable_const _) (fun k => Eventually.of_forall (hbound k)) (Eventually.of_forall hfl)
  simpa only [energy, integral_zero] using hz

theorem cap_approx {n : ℕ} (x : Fin n → S 2) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ε : ℝ) (he : 0 < ε) :
    ∃ p : Polynomial ℝ, energy x (fun t => capK u t - p.eval t) ≤ ε := by
  obtain ⟨p, hp⟩ := cap_poly_sequence ⟨u, hu, hu'⟩
  have hz := energy_vanish x (fun k t => capK u t - (p k).eval t)
    (fun k => (test_cap u).sub (test_poly (p k))) hp
  obtain ⟨k, hk⟩ := (hz.eventually (gt_mem_nhds he)).exists
  exact ⟨p k, hk.le⟩

end GCV
end

namespace GCV
open GeoLogCrit

private theorem bandCoeff (J k : ℕ) (hj : 1 ≤ J) (hk : k ∈ Finset.Ico J (2*J)) :
    1 / (k:ℝ)^3 ≤ 262144 * (J:ℝ) * (cf k (smoothK (1 / (4 * (J:ℝ)))))^2 := by
  obtain ⟨hk₁,hk₂⟩ := Finset.mem_Ico.mp hk
  have hj' : 0 < (J:ℝ) := by exact_mod_cast hj
  have hk₁' : (J:ℝ) ≤ k := by exact_mod_cast hk₁
  have hk₂' : (k:ℝ) < 2 * (J:ℝ) := by exact_mod_cast hk₂
  let t : ℝ := 1 / (4 * (J:ℝ))
  have ht : 0 < t := by unfold t; positivity
  have hkt : (k:ℝ) * t ≤ 1/2 := by
    unfold t
    field_simp
    linarith
  have h : t^2/32 ≤ cf k (smoothK t) := P_smooth k (hj.trans hk₁) t ht hkt
  calc
    _ ≤ 1 / (J:ℝ)^3 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hj'.le hk₁' 3)
    _ = 262144 * (J:ℝ) * (t^2/32)^2 := by
      unfold t
      field_simp
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h 2) (by positivity)

private theorem bandScale (R J : ℝ) (hr : 0 ≤ R) (hj : 0 < J) :
    J * min (Real.sqrt (R * (1/(4*J)))) (R^2 * (1/(4*J))^2) ≤
      min (Real.sqrt R * Real.sqrt J) (R^2 / J) := by
  apply le_min
  · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hj.le).trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ R * (1/(4*J))),
      Real.sq_sqrt hr, Real.sq_sqrt hj.le]
    have hh : J^2 * (R * (1/(4*J))) = R*J / 4 := by field_simp
    rw [hh]
    linarith only [mul_nonneg hr hj.le]
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hj.le).trans ?_
    have hh : J * (R^2 * (1/(4*J))^2) = (R^2 / J) / 16 := by field_simp; norm_num
    rw [hh]
    linarith only [show 0 ≤ R^2 / J by positivity]

theorem band_total {n : ℕ} (hn : 2 ≤ n) (x : Fin n → S 2) (C : ℝ) (hc : 0 < C)
    (hs : ∀ t : ℝ, 0 < t → t ≤ 1 →
      energy x (smoothK t) ≤ C * min (Real.sqrt (Real.sqrt (n:ℝ) * t)) ((n:ℝ)*t^2))
    (hb : ∀ f : ℝ → ℝ, Test f → ∀ M : ℕ,
      (∑ k ∈ Finset.Ico 1 (M+1), weight x k * (cf k f)^2) ≤ energy x f)
    (M : ℕ) :
    (∑ k ∈ Finset.Ico 1 (M+1), weight x k / (k:ℝ)^3) ≤
      2621440 * C * Real.sqrt (n:ℝ) := by
  let R := Real.sqrt (n:ℝ)
  have hr : 1 ≤ R := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hR : R^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have hw (k : ℕ) : 0 ≤ weight x k / (k:ℝ)^3 :=
    div_nonneg (weight_nn x k) (by positivity)
  rw [show (2621440:ℝ) * C = 10 * (262144 * C) by ring]
  refine dyadic_sum _ hw _ _ (by positivity) hr ?_ M
  intro J hj
  have hj' : 1 ≤ (J:ℝ) := by exact_mod_cast hj
  have hjp : 0 < (J:ℝ) := by linarith
  let t := 1 / (4 * (J:ℝ))
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := by
    unfold t
    rw [div_le_iff₀ (by positivity : 0 < 4*(J:ℝ))]
    linarith
  have hsub : Finset.Ico J (2*J) ⊆ Finset.Ico 1 (2*J+1) := by
    intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  have hsc : (J:ℝ) * min (Real.sqrt (R * t)) ((n:ℝ)*t^2) ≤
      min (Real.sqrt R * Real.sqrt (J:ℝ)) (R^2 / (J:ℝ)) := by
    have h := bandScale R J (by linarith) hjp
    rw [hR] at h ⊢
    exact h
  calc
    _ ≤ 262144 * (J:ℝ) * ∑ k ∈ Finset.Ico J (2*J),
        weight x k * (cf k (smoothK t))^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have he := mul_le_mul_of_nonneg_left (bandCoeff J k hj hk) (weight_nn x k)
      simpa only [t,mul_one_div,mul_left_comm (weight x k) (262144 * (J:ℝ))] using he
    _ ≤ 262144 * (J:ℝ) * energy x (smoothK t) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (hb (smoothK t) (test_smooth t) (2*J))
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => mul_nonneg (weight_nn x k) (sq_nonneg _))
    _ ≤ 262144 * (J:ℝ) * (C * min (Real.sqrt (R * t)) ((n:ℝ)*t^2)) :=
      mul_le_mul_of_nonneg_left (hs t ht ht1) (by positivity)
    _ = (262144 * C) * ((J:ℝ) * min (Real.sqrt (R * t)) ((n:ℝ)*t^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsc (by positivity)

end GCV

namespace GCV
open GeoLogCrit MeasureTheory Set

theorem cf_cap (k : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    cf k (capK u) = (∫ z in u..1, (P k).eval z) / 2 := by
  have hid : (fun z => φ k z * capK u z) =
      (Ici u).indicator (fun z => (P k).eval z) := by
    funext z
    by_cases hz : u ≤ z <;> simp [φ,capK,Set.indicator,hz]
  have he : Icc (-1:ℝ) 1 ∩ Ici u = Icc u 1 := by
    ext z
    simp only [mem_inter_iff,mem_Icc,mem_Ici]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨by linarith [h.1],h.2⟩,h.1⟩⟩
  rw [cf,hid,mean_integral,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_of_le hu',← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc,setIntegral_indicator measurableSet_Ici,he]

theorem cap_band_sum {n : ℕ} (hn : 2 ≤ n) (x : Fin n → S 2) (C D : ℝ)
    (hc : 0 < C) (hd : 0 < D)
    (hs : ∀ t : ℝ, 0 < t → t ≤ 1 →
      energy x (smoothK t) ≤ C * min (Real.sqrt (Real.sqrt (n:ℝ) * t)) ((n:ℝ)*t^2))
    (hb : ∀ f : ℝ → ℝ, Test f → ∀ M : ℕ,
      (∑ k ∈ Finset.Ico 1 (M+1), weight x k * (cf k f)^2) ≤ energy x f)
    (hp : ∀ k : ℕ, 1 ≤ k → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      (∫ z in u..1, (P k).eval z)^2 ≤ D * Real.sqrt (1-u) / (k:ℝ)^3)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (M : ℕ) :
    (∑ k ∈ Finset.Ico 1 (M+1), weight x k * (cf k (capK u))^2) ≤
      655360 * C * D * Real.sqrt (n:ℝ) * Real.sqrt (1-u) := by
  calc
    _ ≤ D * Real.sqrt (1-u) / 4 *
        (∑ k ∈ Finset.Ico 1 (M+1), weight x k / (k:ℝ)^3) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      rw [cf_cap k u hu hu',div_pow]
      calc
        _ ≤ weight x k * ((D * Real.sqrt (1-u) / (k:ℝ)^3) / 2^2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (hp k (Finset.mem_Ico.mp hk).1 u hu hu') (by norm_num)) (weight_nn x k)
        _ = _ := by ring
    _ ≤ D * Real.sqrt (1-u) / 4 * (2621440 * C * Real.sqrt (n:ℝ)) :=
      mul_le_mul_of_nonneg_left (band_total hn x C hc hs hb M) (by positivity)
    _ = _ := by ring

end GCV

noncomputable section
namespace GCV
open GeoLogCrit MeasureTheory Set

/- CapScale.Opt, the pair energy and kernel come from GeoSmoothToCapCount.Contact.
   Coordinates and chordal distances use GeoLogarithmicCriticalCount.SphereMeasure. -/

private def plain (w : S 2) : Fin 3 → ℝ := fun i => w.1 i

private theorem plain_inj : Function.Injective plain := by
  intro w z h
  apply Subtype.ext
  apply PiLp.ext
  exact congrFun h

private theorem plain_dot (x y : S 2) :
    dot x y = ∑ i : Fin 3, plain y i * plain x i := by
  rw [dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  change (∑ i : Fin 3, plain y i * star (plain x i)) = _
  simp

private theorem plain_sphere (w : S 2) :
    (∑ i : Fin 3, plain w i * plain w i) = 1 := by
  rw [← plain_dot, dot_dist]
  simp

private theorem unit_cap_mean {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    mean (capK u) = (1 - u) / 2 := by
  have he : capK u = (Ici u).indicator (fun _ => (1:ℝ)) := rfl
  have hs : Ici u ∩ Icc (-1:ℝ) 1 = Icc u 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · exact fun h => ⟨h.1,by linarith [h.1],h.2⟩
  rw [mean_integral, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc, he, integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, hs, setIntegral_const,
    Real.volume_real_Icc_of_le h1, smul_eq_mul, mul_one]

theorem apply_cap
    (H : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ x : Fin n → GeoLogCrit.S 2,
      CapScale.Opt 0 x → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      energy x (capK u) ≤ C * Real.sqrt (1-u) * Real.sqrt (n:ℝ)) :
(by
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

let xyz := fun (z t : ℝ) (i : Fin 3) => if i.val = 0 then Real.sqrt (1-z^2)*Real.cos t
 else if i.val = 1 then Real.sqrt (1-z^2)*Real.sin t else z
let avg := fun f : X → ℝ => (∫ z in (-1:ℝ)..1, ∫ t in (0:ℝ)..(2*Real.pi), f (xyz z t))/(4*Real.pi)

∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ x, opt 0 n x →
 ∀ r : ℝ, r ≤ Real.pi/2 → 1 ≤ Real.sqrt (n:ℝ)*r →
 let f := fun z => ((Finset.univ.filter (fun i => Real.cos r ≤ dot z (x i))).card:ℝ)
 avg (fun z => (f z-(n:ℝ)*(1-Real.cos r)/2)^2) ≤ C*Real.sqrt (n:ℝ)*r)) := by
  classical
  intro X dot0 sphere0 chord good kernel cost opt xyz avg
  obtain ⟨C,hC,HC⟩ := H
  refine ⟨C,hC,?_⟩
  intro n hn x hx r hr1 hr2 f
  let y : Fin n → S 2 := fun i => ⟨toE (d := 2) (x i), by
    rw [mem_sphere_zero_iff_norm, norm_toE_eq_one_iff]
    simpa only [pow_two] using hx.1.1 i⟩
  have cost_eq (w : Fin n → S 2) :
      CapScale.energy 0 w = cost 0 n (fun i => plain (w i)) := by
    unfold CapScale.energy cost
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hd : dist (w i) (w j) = chord (plain (w i)) (plain (w j)) :=
      dist_toE_eq_chord (d := 2) (plain (w i)) (plain (w j))
    rw [CapScale.pair, hd]
    rfl
  have hy : CapScale.Opt 0 y := by
    refine ⟨fun _ i j e => hx.1.2 (congrArg plain e), fun w hw => ?_⟩
    rw [cost_eq, cost_eq]
    exact hx.2 _ ⟨fun i => plain_sphere (w i), plain_inj.comp (hw le_rfl)⟩
  have hr : 0 ≤ r := by
    by_contra! h
    have ht := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (n:ℝ)) h.le
    linarith
  have hu : 0 ≤ Real.cos r :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hr1⟩
  have hv := Real.cos_le_one r
  have he (w : S 2) : (fluct y (capK (Real.cos r)) w)^2 =
      (f (plain w) - (n:ℝ)*(1-Real.cos r)/2)^2 := by
    have hs : (∑ i, capK (Real.cos r) (dot (y i) w)) = f (plain w) := by
      simp only [capK, plain_dot, Finset.sum_boole]
      rfl
    rw [fluct, hs, unit_cap_mean hu hv]
    ring
  have hg := ((test_cap (Real.cos r)).atFluct y).pow 2
  obtain ⟨M,hM⟩ := hg.bdd
  have hmean : avg (fun z => (f z-(n:ℝ)*(1-Real.cos r)/2)^2) =
      energy y (capK (Real.cos r)) := by
    rw [energy, ← avg_sigma _ hg.meas ⟨M,fun w => hM w (mem_univ w)⟩]
    unfold avg
    apply congrArg (fun a : ℝ => a / (4*Real.pi))
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
    apply intervalIntegral.integral_congr
    intro t _
    have hpt : plain (point z t) = xyz z t := funext (point_apply hz t)
    simpa only [hpt] using (he (point z t)).symm
  rw [hmean]
  have hbound : Real.sqrt (1-Real.cos r) ≤ r := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hr, by nlinarith [Real.one_sub_sq_div_two_le_cos (x := r)]⟩
  refine (HC n hn y hy (Real.cos r) hu hv).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

end GCV
end

theorem Conjectures.EdgePublic.GeoCapCountVariance : (by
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

let xyz := fun (z t : ℝ) (i : Fin 3) => if i.val = 0 then Real.sqrt (1-z^2)*Real.cos t
 else if i.val = 1 then Real.sqrt (1-z^2)*Real.sin t else z
let avg := fun f : X → ℝ => (∫ z in (-1:ℝ)..1, ∫ t in (0:ℝ)..(2*Real.pi), f (xyz z t))/(4*Real.pi)

∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ x, opt 0 n x →
 ∀ r : ℝ, r ≤ Real.pi/2 → 1 ≤ Real.sqrt (n:ℝ)*r →
 let f := fun z => ((Finset.univ.filter (fun i => Real.cos r ≤ dot z (x i))).card:ℝ)
 avg (fun z => (f z-(n:ℝ)*(1-Real.cos r)/2)^2) ≤ C*Real.sqrt (n:ℝ)*r)) := by
  apply GCV.apply_cap
  obtain ⟨C,hC,hs⟩ := GCV.smooth_energy
  obtain ⟨D,hD,hp⟩ := GCV.P_cap
  refine ⟨655360 * C * D, by positivity, ?_⟩
  intro n hn x ho u hu hu'
  apply GCV.energy_bound x _ (GCV.test_cap u) (GCV.cap_approx x u hu hu')
  intro M
  rw [mul_right_comm (655360 * C * D)]
  exact GCV.cap_band_sum hn x C D hC hD (hs n hn x ho) (GCV.bess x) hp u hu hu' M
