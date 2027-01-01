import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Spinor

noncomputable section
namespace GLim.Heat
open MeasureTheory Set Filter Topology Metric
open scoped Real

def g (a t : ℝ) := Real.exp (-a * (1-t))
def lap (a t : ℝ) := (-2*a*t + a^2*(1-t^2)) * g a t
def flux (a t : ℝ) := (1-t^2)*a*g a t

lemma g_cont (a : ℝ) : Continuous (g a) := by unfold g; fun_prop
lemma lap_cont (a : ℝ) : Continuous (lap a) := by unfold lap g; fun_prop
lemma g_pos (a t : ℝ) : 0 < g a t := Real.exp_pos _

lemma g_deriv (a t : ℝ) : HasDerivAt (g a) (a*g a t) t := by
  have h := (((hasDerivAt_id' t).const_sub 1).const_mul (-a)).exp
  unfold g
  convert h using 1
  ring

lemma flux_deriv (a t : ℝ) : HasDerivAt (flux a) (lap a t) t := by
  have h := ((((hasDerivAt_id' t).pow 2).const_sub 1).mul_const a).mul (g_deriv a t)
  unfold flux lap
  convert h using 1
  norm_num
  ring

lemma lap_zero (a : ℝ) (w : Y) : (∫ y, lap a (dot w y) ∂μ) = 0 := by
  rw [radial w (lap_cont a).continuousOn, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => flux_deriv a t) ((lap_cont a).intervalIntegrable _ _)]
  norm_num [flux]

lemma g_mass {a : ℝ} (ha : 0 < a) (w : Y) :
    (∫ y, g a (dot w y) ∂μ) = (1-Real.exp (-2*a))/(2*a) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc (-1:ℝ) 1) => g_deriv a t)
    (((g_cont a).intervalIntegrable _ _).const_mul a)
  rw [intervalIntegral.integral_const_mul, show g a 1 = 1 by simp [g],
    show g a (-1) = Real.exp (-2*a) by unfold g; congr 1; ring] at h
  rw [radial w (g_cont a).continuousOn, ← h]
  field_simp

lemma lap_mass {a : ℝ} (ha : 0 < a) (w : Y) : (∫ y, |lap a (dot w y)| ∂μ) ≤ 2 := by
  have h1 : Integrable (fun y => lap a (dot w y)) μ := ci ((lap_cont a).comp (dot_cont w))
  have h2 : Integrable (fun y => 4*a * g a (dot w y)) μ :=
    (ci ((g_cont a).comp (dot_cont w))).const_mul (4*a)
  have he (y : Y) : |lap a (dot w y)| ≤ lap a (dot w y) + 4*a*g a (dot w y) := by
    have hr := dot_range w y
    have ht : 0 ≤ 1 - dot w y ^ 2 := by nlinarith [hr.1,hr.2]
    have hm : 0 ≤ -2*a*dot w y + a^2*(1-dot w y^2) + 2*a := by
      nlinarith [mul_nonneg (sq_nonneg a) ht, mul_nonneg ha.le (sub_nonneg.mpr hr.2)]
    refine abs_le.mpr ⟨?_, le_add_of_nonneg_right (mul_nonneg (by positivity) (g_pos _ _).le)⟩
    unfold lap
    linarith only [mul_nonneg hm (g_pos a (dot w y)).le]
  refine (integral_mono h1.abs (h1.add h2) he).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h1 h2, lap_zero, integral_const_mul, g_mass ha]
  field_simp
  linarith [Real.exp_pos (-(a*2))]

private def piece (a r s t : ℝ) :=
  Real.log ((1+s*t)*(1-s*r))*flux a t + (t-s)*g a t

private lemma piece_cont (a r : ℝ) {s : ℝ} (hs : s = -1 ∨ s = 1) :
    Continuous (piece a r s) := by
  by_cases h : 1-s*r = 0
  · unfold piece
    simp only [h, mul_zero, Real.log_zero, zero_mul, zero_add]
    unfold g
    fun_prop
  let u (t : ℝ) := (1+s*t)*(1-s*r)
  have hu : Continuous u := by unfold u; fun_prop
  have h₀ : Continuous fun t => u t * Real.log (u t) := Real.continuous_mul_log.comp hu
  have he : piece a r s = fun t =>
      u t * Real.log (u t) * ((1-s*t)/(1-s*r)*a*g a t) + (t-s)*g a t := by
    funext t
    unfold piece u flux
    field_simp
    rcases hs with rfl|rfl <;> ring
  rw [he]
  exact (h₀.mul (by unfold g; fun_prop)).add (by unfold g; fun_prop)

private lemma piece_deriv (a r : ℝ) {s : ℝ} (hs : s = -1 ∨ s = 1)
    (t : ℝ) (ht : (1+s*t)*(1-s*r) ≠ 0) :
    HasDerivAt (piece a r s)
      (Real.log ((1+s*t)*(1-s*r))*lap a t + g a t) t := by
  have hu := ((((hasDerivAt_id' t).const_mul s).const_add 1).mul_const (1-s*r)).log ht
  have h := (hu.mul (flux_deriv a t)).add (((hasDerivAt_id' t).sub_const s).mul (g_deriv a t))
  unfold piece
  convert h using 1
  have h1 := left_ne_zero_of_mul ht
  have h2 := right_ne_zero_of_mul ht
  unfold flux
  field_simp
  rcases hs with rfl|rfl <;> ring

private lemma piece_integral (a r : ℝ) {s : ℝ} (hs : s = -1 ∨ s = 1)
    {u v : ℝ} (hu : -1 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) (hr : r ∈ Icc (-1:ℝ) 1)
    (he : ∀ t ∈ Icc u v, q t r = (1+s*t)*(1-s*r)) :
    IntervalIntegrable (fun t => Real.log (q t r)*lap a t + g a t) volume u v ∧
    (∫ t in u..v, Real.log (q t r)*lap a t + g a t) = piece a r s v - piece a r s u := by
  have hh : AnalyticOnNhd ℝ (fun t => (1+s*t)*(1-s*r)) (uIcc u v) := by
    intro t _
    fun_prop
  have hi : IntervalIntegrable (fun t => Real.log (q t r)*lap a t + g a t) volume u v := by
    refine ((hh.meromorphicOn.intervalIntegrable_log.mul_continuousOn
      (lap_cont a).continuousOn).add ((g_cont a).intervalIntegrable _ _)).congr ?_
    intro t ht
    rw [uIoc_of_le huv] at ht
    simp only [Function.comp_apply, he t (Ioc_subset_Icc_self ht)]
  refine ⟨hi,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
    (piece_cont a r hs).continuousOn ?_ hi⟩
  intro t ht
  have hp := q_pos hr (show t ∈ Ioo (-1:ℝ) 1 from ⟨hu.trans_lt ht.1,ht.2.trans_le hv⟩)
  rw [he t (Ioo_subset_Icc_self ht)] at hp ⊢
  exact piece_deriv a r hs t hp.ne'

lemma green_interval (a : ℝ) {r : ℝ} (hr : r ∈ Icc (-1:ℝ) 1) :
    (∫ t in (-1:ℝ)..1, Real.log (q t r)*lap a t) =
      2*g a r - ∫ t in (-1:ℝ)..1, g a t := by
  obtain ⟨il,hl⟩ := piece_integral a r (Or.inl rfl : (-1:ℝ) = -1 ∨ (-1:ℝ) = 1)
    le_rfl hr.2 hr.1 hr (by
      intro t ht
      rw [q,max_eq_right (by linarith [ht.2])]
      ring)
  obtain ⟨ir,hr'⟩ := piece_integral a r (Or.inr rfl : (1:ℝ) = -1 ∨ (1:ℝ) = 1)
    hr.1 le_rfl hr.2 hr (by
      intro t ht
      rw [q,max_eq_left (by linarith [ht.1])]
      ring)
  have hi : IntervalIntegrable (fun t => Real.log (q t r)*lap a t) volume (-1:ℝ) 1 := by
    simpa only [Pi.sub_apply, Pi.add_apply, add_sub_cancel_right] using
      (il.trans ir).sub ((g_cont a).intervalIntegrable _ _)
  rw [eq_sub_iff_add_eq, ← intervalIntegral.integral_add hi ((g_cont a).intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals il ir, hl, hr']
  simp only [piece,flux, neg_one_mul, one_mul, mul_neg, neg_neg]
  ring

lemma lap_mul_int (a : ℝ) (w : Y) {f : Y → ℝ} (hf : Integrable f μ) :
    Integrable (fun y => f y * lap a (dot w y)) μ := by
  have h : Continuous (fun y => lap a (dot w y)) := (lap_cont a).comp (dot_cont w)
  obtain ⟨C,hC⟩ := (isCompact_univ.image h.norm).bddAbove
  exact hf.mul_bdd h.aestronglyMeasurable (.of_forall fun y => hC ⟨y,mem_univ _,rfl⟩)

lemma green_north (a : ℝ) (x : Y) :
    (∫ y, Real.log (dist y x) * lap a (dot north y) ∂μ) =
      (g a (dot north x) - (∫ y, g a (dot north y) ∂μ))/2 := by
  have hi := lap_mul_int a north (log_int x)
  have hm : Measurable (fun y : Y => Real.log (dist y x) * lap a (dot north y)) :=
    (by fun_prop : Measurable (fun y : Y => Real.log (dist y x))).mul
      ((lap_cont a).comp (dot_cont north)).measurable
  have h : (∫ t in (-1:ℝ)..1,
      ∫ θ in (0:ℝ)..2*π, Real.log (dist (point t θ) x) * lap a (dot north (point t θ))) =
      ∫ t in (-1:ℝ)..1, π * (Real.log (q t (dot north x))*lap a t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (1:ℝ)] with t ht1 ht
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    simp only [point_z (Ioc_subset_Icc_self ht),intervalIntegral.integral_mul_const,
      (circle_log x ⟨ht.1,lt_of_le_of_ne ht.2 ht1⟩).2,q]
    ring
  rw [polar_int hm hi, h, intervalIntegral.integral_const_mul, green_interval a (dot_range _ _),
    radial north (g_cont a).continuousOn]
  field_simp
  ring

lemma green_point (a : ℝ) (x w : Y) :
    (∫ y, Real.log (dist y x) * lap a (dot w y) ∂μ) =
      (g a (dot w x) - (∫ y, g a (dot w y) ∂μ))/2 := by
  obtain ⟨T,rfl⟩ := transitive north w
  obtain ⟨x,rfl⟩ := (sphereIsoEquiv T).surjective x
  rw [← (invariant T).integral_comp' (fun y =>
      Real.log (dist y (sphereIsoEquiv T x)) * lap a (dot (sphereIsoEquiv T north) y)),
    ← (invariant T).integral_comp' (fun y => g a (dot (sphereIsoEquiv T north) y))]
  simp_rw [dist_iso,dot_iso]
  exact green_north a x

theorem green (a : ℝ) {n : ℕ} (x : Fin n → Y) (w : Y) :
    (∫ y, Real.log (F x y) * lap a (dot w y) ∂μ) =
      ((∑ i, g a (dot w (x i))) - n * (∫ y, g a (dot w y) ∂μ)) / 2 := by
  have hi (i : Fin n) (_ : i ∈ Finset.univ) := lap_mul_int a w (log_int (x i))
  have he : (fun y => Real.log (F x y) * lap a (dot w y)) =ᵐ[μ]
      fun y => Real.log (A n) * lap a (dot w y) +
        ∑ i, Real.log (dist y (x i)) * lap a (dot w y) := by
    filter_upwards [away x] with y hy
    rw [log_F x y hy,add_mul,Finset.sum_mul]
  rw [integral_congr_ae he,
    integral_add (lap_mul_int a w (integrable_const _)) (integrable_finsetSum _ hi),
    integral_const_mul,lap_zero,integral_finsetSum _ hi]
  simp only [green_point, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,mul_zero,zero_add]

end GLim.Heat
end
