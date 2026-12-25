import Mathlib

private lemma log_div_atanh_ge (r : ℝ) (hr : 1 ≤ r) :
    let t := (r - 1) / (r + 1)
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log r := by
  intro t
  have hrp : 0 < r := by linarith
  have h1 : ∀ x ∈ Set.Icc (0 : ℝ) t,
      0 ≤ deriv (fun s : ℝ => Real.log ((1 + s) / (1 - s)) - 2 * (s + s ^ 3 / 3 + s ^ 5 / 5)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have ht1 : t < 1 := by
      rw [show t = (r - 1) / (r + 1) from rfl, div_lt_one (by linarith)]
      linarith
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have hd1 : HasDerivAt (fun s : ℝ => 1 + s) 1 x := (hasDerivAt_id x).const_add 1
    have hd2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hdiv : HasDerivAt (fun s : ℝ => (1 + s) / (1 - s)) (2 / (1 - x) ^ 2) x := by
      have hne : 1 - x ≠ 0 := by linarith
      convert hd1.div hd2 hne using 1
      field_simp
      ring
    have hlog : HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) (2 / (1 - x ^ 2)) x := by
      have hpos : (1 + x) / (1 - x) ≠ 0 := div_ne_zero (by linarith) (by linarith)
      convert hdiv.log hpos using 1
      have h1x : 1 - x ≠ 0 := by linarith
      have h1px : 1 + x ≠ 0 := by linarith
      have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith
      field_simp [h1x, h1px, h1x2]
      ring
    have hpoly : HasDerivAt (fun s : ℝ => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5)) (2 * (1 + x ^ 2 + x ^ 4)) x := by
      have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (x ^ 2) x := by
        convert ((hasDerivAt_pow 3 x).div_const (3 : ℝ)) using 1; ring
      have h5 : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (x ^ 4) x := by
        convert ((hasDerivAt_pow 5 x).div_const (5 : ℝ)) using 1; ring
      have hsum : HasDerivAt (fun s : ℝ => s + s ^ 3 / 3 + s ^ 5 / 5) (1 + x ^ 2 + x ^ 4) x := by
        have h1' : HasDerivAt (fun s : ℝ => s) 1 x := hasDerivAt_id x
        exact (h1'.add h3).add h5
      exact hsum.const_mul (2 : ℝ)
    have hsub : HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s)) - 2 * (s + s ^ 3 / 3 + s ^ 5 / 5))
        (2 / (1 - x ^ 2) - 2 * (1 + x ^ 2 + x ^ 4)) x := hlog.sub hpoly
    rw [hsub.deriv]
    have hden : 0 < 1 - x ^ 2 := by nlinarith
    have hval : 2 / (1 - x ^ 2) - 2 * (1 + x ^ 2 + x ^ 4) = 2 * x ^ 6 / (1 - x ^ 2) := by
      field_simp [hden.ne']
      ring
    rw [hval]
    exact div_nonneg (by positivity) hden.le
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t < 1 := by
    rw [show t = (r - 1) / (r + 1) from rfl, div_lt_one (by linarith)]
    linarith
  have hcont : ContinuousOn (fun s : ℝ => Real.log ((1 + s) / (1 - s)) - 2 * (s + s ^ 3 / 3 + s ^ 5 / 5)) (Set.Icc 0 t) := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have hpos : (1 + x) / (1 - x) ≠ 0 := div_ne_zero (by linarith [hx.1]) (by linarith)
    have h1x : 1 - x ≠ 0 := by linarith
    exact (((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) h1x).log hpos |>.sub
      (continuousAt_const.mul ((continuousAt_id.add ((continuousAt_id.pow 3).div_const 3)).add ((continuousAt_id.pow 5).div_const 5)))).continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun s : ℝ => Real.log ((1 + s) / (1 - s)) - 2 * (s + s ^ 3 / 3 + s ^ 5 / 5)) (interior (Set.Icc 0 t)) := by
    intro x hx
    rw [interior_Icc] at hx
    have hx1 : x < 1 := lt_trans hx.2 ht1
    have hpos : (1 + x) / (1 - x) ≠ 0 := div_ne_zero (by linarith [hx.1]) (by linarith)
    have h1x : 1 - x ≠ 0 := by linarith
    have hd : DifferentiableAt ℝ (fun s : ℝ => Real.log ((1 + s) / (1 - s)) - 2 * (s + s ^ 3 / 3 + s ^ 5 / 5)) x :=
      ((((differentiableAt_const 1).add differentiableAt_id).div ((differentiableAt_const 1).sub differentiableAt_id) h1x).log hpos).sub
        ((differentiableAt_const 2).mul ((differentiableAt_id.add ((differentiableAt_id.pow 3).div_const 3)).add ((differentiableAt_id.pow 5).div_const 5)))
    exact hd.differentiableWithinAt
  have hmono : MonotoneOn (fun s : ℝ => Real.log ((1 + s) / (1 - s)) - 2 * (s + s ^ 3 / 3 + s ^ 5 / 5)) (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont hdiff (fun x hx => h1 x (interior_subset hx))
  have hle := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  have hreq : (1 + t) / (1 - t) = r := by
    dsimp only [t]
    have hne : r + 1 ≠ 0 := by linarith
    field_simp
    ring
  dsimp only at hle
  rw [hreq] at hle
  norm_num [Real.log_one] at hle
  linarith

private lemma log_div_atanh_le (r : ℝ) (hr : 1 ≤ r) :
    let t := (r - 1) / (r + 1)
    Real.log r ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
  intro t
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t < 1 := by
    rw [show t = (r - 1) / (r + 1) from rfl, div_lt_one (by linarith)]
    linarith
  have h1t2 : 0 < 1 - t ^ 2 := by
    have : t * t < 1 := mul_lt_one_of_nonneg_of_lt_one_left ht0 ht1 ht1.le
    rw [sq]; linarith
  let f : ℝ → ℝ := fun s =>
    2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / (7 * (1 - t ^ 2))) - Real.log ((1 + s) / (1 - s))
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t, 0 ≤ deriv f x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have hd1 : HasDerivAt (fun s : ℝ => 1 + s) 1 x := (hasDerivAt_id x).const_add 1
    have hd2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hdiv : HasDerivAt (fun s : ℝ => (1 + s) / (1 - s)) (2 / (1 - x) ^ 2) x := by
      have hne : 1 - x ≠ 0 := by linarith
      convert hd1.div hd2 hne using 1
      field_simp
      ring
    have hlog : HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) (2 / (1 - x ^ 2)) x := by
      have hpos : (1 + x) / (1 - x) ≠ 0 := div_ne_zero (by linarith) (by linarith)
      convert hdiv.log hpos using 1
      have h1x : 1 - x ≠ 0 := by linarith
      have h1px : 1 + x ≠ 0 := by linarith
      have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith
      field_simp [h1x, h1px, h1x2]
      ring
    have hpoly : HasDerivAt (fun s : ℝ => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / (7 * (1 - t ^ 2))))
        (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6 / (1 - t ^ 2))) x := by
      have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (x ^ 2) x := by
        convert ((hasDerivAt_pow 3 x).div_const (3 : ℝ)) using 1; ring
      have h5 : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (x ^ 4) x := by
        convert ((hasDerivAt_pow 5 x).div_const (5 : ℝ)) using 1; ring
      have h7 : HasDerivAt (fun s : ℝ => s ^ 7 / (7 * (1 - t ^ 2))) (x ^ 6 / (1 - t ^ 2)) x := by
        have hne : 1 - t ^ 2 ≠ 0 := h1t2.ne'
        convert ((hasDerivAt_pow 7 x).div_const (7 * (1 - t ^ 2))) using 1
        push_cast; field_simp [hne]
      have h1' : HasDerivAt (fun s : ℝ => s) 1 x := hasDerivAt_id x
      exact (((h1'.add h3).add h5).add h7).const_mul (2 : ℝ)
    have hsub : HasDerivAt f
        (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6 / (1 - t ^ 2)) - 2 / (1 - x ^ 2)) x := hpoly.sub hlog
    rw [hsub.deriv]
    have h1x2 : 0 < 1 - x ^ 2 := by
      have : x * x < 1 := mul_lt_one_of_nonneg_of_lt_one_left hx0 hx1 hx1.le
      rw [sq]; linarith
    have hle2 : 1 - t ^ 2 ≤ 1 - x ^ 2 := by
      have : x ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith) hx.2
      linarith
    have hval : 2 * (1 + x ^ 2 + x ^ 4 + x ^ 6 / (1 - t ^ 2)) - 2 / (1 - x ^ 2) =
        2 * x ^ 6 / (1 - t ^ 2) - 2 * x ^ 6 / (1 - x ^ 2) := by
      field_simp [h1x2.ne', h1t2.ne']
      ring
    rw [hval]
    have hdivle : 2 * x ^ 6 / (1 - x ^ 2) ≤ 2 * x ^ 6 / (1 - t ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) h1t2 hle2
    linarith
  have hcont : ContinuousOn f (Set.Icc 0 t) := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have h1x : 1 - x ≠ 0 := by linarith
    have hpos : (1 + x) / (1 - x) ≠ 0 := div_ne_zero (by linarith [hx.1]) h1x
    have hc_poly : ContinuousAt (fun s : ℝ => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / (7 * (1 - t ^ 2)))) x := by
      fun_prop
    have hc_log : ContinuousAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) x :=
      ((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) h1x).log hpos
    exact (hc_poly.sub hc_log).continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 t)) := by
    intro x hx
    rw [interior_Icc] at hx
    have hx1 : x < 1 := lt_trans hx.2 ht1
    have h1x : 1 - x ≠ 0 := by linarith
    have hpos : (1 + x) / (1 - x) ≠ 0 := div_ne_zero (by linarith [hx.1]) h1x
    have hd_poly : DifferentiableAt ℝ (fun s : ℝ => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / (7 * (1 - t ^ 2)))) x := by
      fun_prop
    have hd_log : DifferentiableAt ℝ (fun s : ℝ => Real.log ((1 + s) / (1 - s))) x :=
      (((differentiableAt_const 1).add differentiableAt_id).div
        ((differentiableAt_const 1).sub differentiableAt_id) h1x).log hpos
    exact (hd_poly.sub hd_log).differentiableWithinAt
  have hmono : MonotoneOn f (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont hdiff (fun x hx => hderiv x (interior_subset hx))
  have hle := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  have hreq : (1 + t) / (1 - t) = r := by
    dsimp only [t]
    have hne : r + 1 ≠ 0 := by linarith
    field_simp
    ring
  dsimp only [f] at hle
  rw [hreq] at hle
  norm_num [Real.log_one] at hle
  linarith

private lemma log_eq_pow_two_add (r : ℝ) (k : ℕ) (hr : 0 < r) :
    Real.log r = (k : ℝ) * Real.log 2 + Real.log (r / 2 ^ k) := by
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  rw [Real.log_div hr.ne' h2k.ne', Real.log_pow]
  ring

private lemma log_le_of_k (r u : ℝ) (k : ℕ) (hr : 0 < r) (hs : 1 ≤ r / 2 ^ k)
    (hu : let t := (r / 2 ^ k - 1) / (r / 2 ^ k + 1)
          (k : ℝ) * (0.6931471808 : ℝ) +
          2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) ≤ u) :
    Real.log r ≤ u := by
  rw [log_eq_pow_two_add r k hr]
  have h2 : Real.log 2 ≤ (0.6931471808 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs' := log_div_atanh_le (r / 2 ^ k) hs
  have hmul : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (0.6931471808 : ℝ) := mul_le_mul_of_nonneg_left h2 hk
  dsimp only at hu hs'
  linarith

private lemma le_log_of_k (r l : ℝ) (k : ℕ) (hr : 0 < r) (hs : 1 ≤ r / 2 ^ k)
    (hl : let t := (r / 2 ^ k - 1) / (r / 2 ^ k + 1)
          l ≤ (k : ℝ) * (0.6931471803 : ℝ) + 2 * (t + t ^ 3 / 3 + t ^ 5 / 5)) :
    l ≤ Real.log r := by
  rw [log_eq_pow_two_add r k hr]
  have h2 : (0.6931471803 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs' := log_div_atanh_ge (r / 2 ^ k) hs
  have hmul : (k : ℝ) * (0.6931471803 : ℝ) ≤ (k : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left h2 hk
  dsimp only at hl hs'
  linarith

private lemma log_ratio_convex_on (a : ℝ) (ha : 0 < a) :
    ConvexOn ℝ (Set.Ico (0 : ℝ) (2 - a)) (fun u : ℝ => Real.log (a / (2 - a - u))) := by
  refine convexOn_of_deriv2_nonneg (convex_Ico 0 (2 - a)) ?_ ?_ ?_ ?_
  · intro x hx
    have hpos : 0 < 2 - a - x := by linarith [hx.2]
    exact ((continuousAt_const.div (continuousAt_const.sub continuousAt_id) hpos.ne').log
      (div_ne_zero ha.ne' hpos.ne')).continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have hpos : 0 < 2 - a - x := by linarith [hx.2]
    exact (((differentiableAt_const a).div ((differentiableAt_const (2 - a)).sub differentiableAt_id) hpos.ne').log
      (div_ne_zero ha.ne' hpos.ne')).differentiableWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have hd1 : ∀ y ∈ Set.Ioo (0 : ℝ) (2 - a),
        HasDerivAt (fun u : ℝ => Real.log (a / (2 - a - u))) (1 / (2 - a - y)) y := by
      intro y hy
      have hpos : 0 < 2 - a - y := by linarith [hy.2]
      have hd_den : HasDerivAt (fun u : ℝ => 2 - a - u) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub (2 - a)
      have hd_q : HasDerivAt (fun u : ℝ => a / (2 - a - u)) (a / (2 - a - y) ^ 2) y := by
        convert (hasDerivAt_const y a).div hd_den hpos.ne' using 1
        field_simp
        ring
      convert hd_q.log (div_ne_zero ha.ne' hpos.ne') using 1
      field_simp
    have hdeq : deriv (fun u : ℝ => Real.log (a / (2 - a - u))) =ᶠ[nhds x] (fun y : ℝ => 1 / (2 - a - y)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hd1 y hy).deriv
    have hpos : 0 < 2 - a - x := by linarith [hx.2]
    have hd2 : HasDerivAt (fun y : ℝ => 1 / (2 - a - y)) (1 / (2 - a - x) ^ 2) x := by
      have hd_den : HasDerivAt (fun y : ℝ => 2 - a - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (2 - a)
      convert (hasDerivAt_const x (1 : ℝ)).div hd_den hpos.ne' using 1
      field_simp
      ring
    exact (hd2.congr_of_eventuallyEq hdeq).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have hd1 : ∀ y ∈ Set.Ioo (0 : ℝ) (2 - a),
        HasDerivAt (fun u : ℝ => Real.log (a / (2 - a - u))) (1 / (2 - a - y)) y := by
      intro y hy
      have hpos : 0 < 2 - a - y := by linarith [hy.2]
      have hd_den : HasDerivAt (fun u : ℝ => 2 - a - u) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub (2 - a)
      have hd_q : HasDerivAt (fun u : ℝ => a / (2 - a - u)) (a / (2 - a - y) ^ 2) y := by
        convert (hasDerivAt_const y a).div hd_den hpos.ne' using 1
        field_simp
        ring
      convert hd_q.log (div_ne_zero ha.ne' hpos.ne') using 1
      field_simp
    have hdeq : deriv (fun u : ℝ => Real.log (a / (2 - a - u))) =ᶠ[nhds x] (fun y : ℝ => 1 / (2 - a - y)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hd1 y hy).deriv
    have hpos : 0 < 2 - a - x := by linarith [hx.2]
    have hd2 : HasDerivAt (fun y : ℝ => 1 / (2 - a - y)) (1 / (2 - a - x) ^ 2) x := by
      have hd_den : HasDerivAt (fun y : ℝ => 2 - a - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (2 - a)
      convert (hasDerivAt_const x (1 : ℝ)).div hd_den hpos.ne' using 1
      field_simp
      ring
    have hderiv2 : HasDerivAt (deriv (fun u : ℝ => Real.log (a / (2 - a - u)))) (1 / (2 - a - x) ^ 2) x :=
      hd2.congr_of_eventuallyEq hdeq
    rw [Function.iterate_succ_apply', Function.iterate_one, hderiv2.deriv]
    exact div_nonneg (by norm_num) (sq_nonneg _)

private lemma log_ratio_ge_tangent (a m u : ℝ) (ha : 0 < a) (hm : m < 2 - a) (hu : u < 2 - a) :
    Real.log (a / (2 - a - m)) + (u - m) / (2 - a - m) ≤ Real.log (a / (2 - a - u)) := by
  have h1 : 0 < 2 - a - m := by linarith
  have h2 : 0 < 2 - a - u := by linarith
  have hsub : (2 - a - u) / (2 - a - m) - 1 = -(u - m) / (2 - a - m) := by field_simp; ring
  have hneg : -(u - m) / (2 - a - m) = -((u - m) / (2 - a - m)) := neg_div _ _
  have hlog : Real.log ((2 - a - u) / (2 - a - m)) ≤ (2 - a - u) / (2 - a - m) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h2 h1)
  have hdiff : Real.log (a / (2 - a - u)) - Real.log (a / (2 - a - m)) =
      -Real.log ((2 - a - u) / (2 - a - m)) := by
    rw [← Real.log_div (div_ne_zero ha.ne' h2.ne') (div_ne_zero ha.ne' h1.ne')]
    have heq : a / (2 - a - u) / (a / (2 - a - m)) = ((2 - a - u) / (2 - a - m))⁻¹ := by
      field_simp
    rw [heq, Real.log_inv]
  linarith

private lemma integral_linear_div (c d x y : ℝ) (hx0 : 0 < x) (hxy : x ≤ y) (hy2 : y < 2) :
    intervalIntegral (fun u : ℝ => (c + d * u) / (u * (2 - u))) x y MeasureTheory.volume =
      (c / 2) * Real.log (y / x) - (-d - c / 2) * Real.log ((2 - x) / (2 - y)) := by
  let A : ℝ := c / 2
  let B : ℝ := -d - c / 2
  let F : ℝ → ℝ := fun u => A * Real.log u + B * Real.log (2 - u)
  have hderiv : ∀ u ∈ Set.uIcc x y, HasDerivAt F ((c + d * u) / (u * (2 - u))) u := by
    intro u hu
    rw [Set.uIcc_of_le hxy] at hu
    have hu0 : 0 < u := lt_of_lt_of_le hx0 hu.1
    have hu2 : 0 < 2 - u := by linarith [hu.2]
    have hd1 : HasDerivAt (fun s : ℝ => A * Real.log s) (A / u) u := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hu0.ne').const_mul A
    have hd2 : HasDerivAt (fun s : ℝ => B * Real.log (2 - s)) (-(B / (2 - u))) u := by
      have hs : HasDerivAt (fun s : ℝ => 2 - s) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub 2
      have hl : HasDerivAt (fun s : ℝ => Real.log (2 - s)) (-1 / (2 - u)) u := hs.log hu2.ne'
      convert hl.const_mul B using 1; ring
    convert hd1.add hd2 using 1
    dsimp only [A, B]
    field_simp [hu0.ne', hu2.ne']
    ring
  have hint : IntervalIntegrable (fun u : ℝ => (c + d * u) / (u * (2 - u))) MeasureTheory.volume x y := by
    refine ContinuousOn.intervalIntegrable ?_
    intro u hu
    rw [Set.uIcc_of_le hxy] at hu
    have hu0 : 0 < u := lt_of_lt_of_le hx0 hu.1
    have hu2 : 0 < 2 - u := by linarith [hu.2]
    exact ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))
      (mul_ne_zero hu0.ne' hu2.ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F, A, B]
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have h2x : 0 < 2 - x := by linarith
  have h2y : 0 < 2 - y := by linarith
  rw [Real.log_div hy0.ne' hx0.ne', Real.log_div h2x.ne' h2y.ne']
  ring

private lemma step_upper (a x y gx gy ly lz bound : ℝ)
    (ha : 0 < a) (hx0 : 0 < x) (hxy : x < y) (hy2 : y < 2 - a) (hya : y < 2)
    (hgx : Real.log (a / (2 - a - x)) ≤ gx)
    (hgy : Real.log (a / (2 - a - y)) ≤ gy)
    (hA : gx - ((gy - gx) / (y - x)) * x ≤ 0)
    (hB : -((gy - gx) / (y - x)) - (gx - ((gy - gx) / (y - x)) * x) / 2 ≤ 0)
    (hly : ly ≤ Real.log (y / x))
    (hlz : Real.log ((2 - x) / (2 - y)) ≤ lz)
    (hbd : ((gx - ((gy - gx) / (y - x)) * x) / 2) * ly -
           (-((gy - gx) / (y - x)) - (gx - ((gy - gx) / (y - x)) * x) / 2) * lz ≤ bound) :
    intervalIntegral (fun u : ℝ => Real.log (a / (2 - a - u)) / (u * (2 - u))) x y MeasureTheory.volume ≤ bound := by
  let d : ℝ := (gy - gx) / (y - x)
  let c : ℝ := gx - d * x
  have hconv := log_ratio_convex_on a ha
  have hle_int : intervalIntegral (fun u : ℝ => Real.log (a / (2 - a - u)) / (u * (2 - u))) x y MeasureTheory.volume ≤
      intervalIntegral (fun u : ℝ => (c + d * u) / (u * (2 - u))) x y MeasureTheory.volume := by
    refine intervalIntegral.integral_mono_on hxy.le ?_ ?_ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      intro u hu
      rw [Set.uIcc_of_le hxy.le] at hu
      have hu0 : 0 < u := lt_of_lt_of_le hx0 hu.1
      have hu2 : 0 < 2 - u := by linarith [hu.2]
      have hpos : 0 < 2 - a - u := by linarith [hu.2]
      exact (((continuousAt_const.div (continuousAt_const.sub continuousAt_id) hpos.ne').log
        (div_ne_zero ha.ne' hpos.ne')).div
        (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))
        (mul_ne_zero hu0.ne' hu2.ne')).continuousWithinAt
    · refine ContinuousOn.intervalIntegrable ?_
      intro u hu
      rw [Set.uIcc_of_le hxy.le] at hu
      have hu0 : 0 < u := lt_of_lt_of_le hx0 hu.1
      have hu2 : 0 < 2 - u := by linarith [hu.2]
      exact ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
        (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))
        (mul_ne_zero hu0.ne' hu2.ne')).continuousWithinAt
    · intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hx0 hu.1
      have hu2 : 0 < 2 - u := by linarith [hu.2]
      have hden : 0 < u * (2 - u) := mul_pos hu0 hu2
      have hnum : Real.log (a / (2 - a - u)) ≤ c + d * u := by
        let s : ℝ := (y - u) / (y - x)
        let t : ℝ := (u - x) / (y - x)
        have hyx : 0 < y - x := by linarith
        have hs0 : 0 ≤ s := div_nonneg (by linarith [hu.2]) hyx.le
        have ht0 : 0 ≤ t := div_nonneg (by linarith [hu.1]) hyx.le
        have hst : s + t = 1 := by dsimp only [s, t]; field_simp; ring
        have hcomb : s * x + t * y = u := by dsimp only [s, t]; field_simp; ring
        have hpt := hconv.2 ⟨hx0.le, lt_trans hxy hy2⟩ ⟨by linarith, hy2⟩ hs0 ht0 hst
        simp only [smul_eq_mul, hcomb] at hpt
        have hlin : s * gx + t * gy = c + d * u := by
          dsimp only [s, t, c, d]; field_simp; ring
        have h1 : s * Real.log (a / (2 - a - x)) ≤ s * gx := mul_le_mul_of_nonneg_left hgx hs0
        have h2 : t * Real.log (a / (2 - a - y)) ≤ t * gy := mul_le_mul_of_nonneg_left hgy ht0
        linarith
      exact div_le_div_of_nonneg_right hnum hden.le
  rw [integral_linear_div c d x y hx0 hxy.le hya] at hle_int
  have h1 : (c / 2) * Real.log (y / x) ≤ (c / 2) * ly :=
    mul_le_mul_of_nonpos_left hly (by linarith)
  have h2 : -(-d - c / 2) * Real.log ((2 - x) / (2 - y)) ≤ -(-d - c / 2) * lz := by
    have hnn : 0 ≤ -(-d - c / 2) := by linarith
    exact mul_le_mul_of_nonneg_left hlz hnn
  linarith

private lemma step_lower (a x y m gm ly lz bound : ℝ)
    (ha : 0 < a) (hx0 : 0 < x) (hxy : x < y) (hy2 : y < 2 - a) (hya : y < 2) (hm : m < 2 - a)
    (hgm : gm ≤ Real.log (a / (2 - a - m)))
    (hA : gm - (1 / (2 - a - m)) * m ≤ 0)
    (hB : -(1 / (2 - a - m)) - (gm - (1 / (2 - a - m)) * m) / 2 ≤ 0)
    (hly : Real.log (y / x) ≤ ly)
    (hlz : lz ≤ Real.log ((2 - x) / (2 - y)))
    (hbd : bound ≤ ((gm - (1 / (2 - a - m)) * m) / 2) * ly -
           (-(1 / (2 - a - m)) - (gm - (1 / (2 - a - m)) * m) / 2) * lz) :
    bound ≤ intervalIntegral (fun u : ℝ => Real.log (a / (2 - a - u)) / (u * (2 - u))) x y MeasureTheory.volume := by
  let d : ℝ := 1 / (2 - a - m)
  let c : ℝ := gm - d * m
  have hle_int : intervalIntegral (fun u : ℝ => (c + d * u) / (u * (2 - u))) x y MeasureTheory.volume ≤
      intervalIntegral (fun u : ℝ => Real.log (a / (2 - a - u)) / (u * (2 - u))) x y MeasureTheory.volume := by
    refine intervalIntegral.integral_mono_on hxy.le ?_ ?_ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      intro u hu
      rw [Set.uIcc_of_le hxy.le] at hu
      have hu0 : 0 < u := lt_of_lt_of_le hx0 hu.1
      have hu2 : 0 < 2 - u := by linarith [hu.2]
      exact ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
        (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))
        (mul_ne_zero hu0.ne' hu2.ne')).continuousWithinAt
    · refine ContinuousOn.intervalIntegrable ?_
      intro u hu
      rw [Set.uIcc_of_le hxy.le] at hu
      have hu0 : 0 < u := lt_of_lt_of_le hx0 hu.1
      have hu2 : 0 < 2 - u := by linarith [hu.2]
      have hpos : 0 < 2 - a - u := by linarith [hu.2]
      exact (((continuousAt_const.div (continuousAt_const.sub continuousAt_id) hpos.ne').log
        (div_ne_zero ha.ne' hpos.ne')).div
        (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))
        (mul_ne_zero hu0.ne' hu2.ne')).continuousWithinAt
    · intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hx0 hu.1
      have hu2 : 0 < 2 - u := by linarith [hu.2]
      have hden : 0 < u * (2 - u) := mul_pos hu0 hu2
      have hnum : c + d * u ≤ Real.log (a / (2 - a - u)) := by
        have ht := log_ratio_ge_tangent a m u ha hm (lt_of_le_of_lt hu.2 hy2)
        have hlin : c + d * u = gm + (u - m) / (2 - a - m) := by dsimp only [c, d]; ring
        linarith
      exact div_le_div_of_nonneg_right hnum hden.le
  rw [integral_linear_div c d x y hx0 hxy.le hya] at hle_int
  have h1 : (c / 2) * ly ≤ (c / 2) * Real.log (y / x) :=
    mul_le_mul_of_nonpos_left hly (by linarith)
  have h2 : -(-d - c / 2) * lz ≤ -(-d - c / 2) * Real.log ((2 - x) / (2 - y)) := by
    have hnn : 0 ≤ -(-d - c / 2) := by linarith
    exact mul_le_mul_of_nonneg_left hlz hnn
  linarith

private lemma int_add (f : ℝ → ℝ) (a b c : ℝ)
    (h1 : ContinuousOn f (Set.Icc a b)) (h2 : ContinuousOn f (Set.Icc b c))
    (hab : a ≤ b) (hbc : b ≤ c) :
    intervalIntegral f a b MeasureTheory.volume + intervalIntegral f b c MeasureTheory.volume =
    intervalIntegral f a c MeasureTheory.volume :=
  intervalIntegral.integral_add_adjacent_intervals
    ((Set.uIcc_of_le hab ▸ h1).intervalIntegrable)
    ((Set.uIcc_of_le hbc ▸ h2).intervalIntegrable)

private lemma log_ratio_cont (a x y : ℝ) (ha : 0 < a) (hx0 : 0 < x) (hy2 : y < 2 - a) (_hya : y < 2) :
    ContinuousOn (fun u : ℝ => Real.log (a / (2 - a - u)) / (u * (2 - u))) (Set.Icc x y) := by
  intro u hu
  have hu0 : 0 < u := lt_of_lt_of_le hx0 hu.1
  have hu2 : 0 < 2 - u := by linarith [hu.2]
  have hpos : 0 < 2 - a - u := by linarith [hu.2]
  exact (((continuousAt_const.div (continuousAt_const.sub continuousAt_id) hpos.ne').log
    (div_ne_zero ha.ne' hpos.ne')).div
    (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))
    (mul_ne_zero hu0.ne' hu2.ne')).continuousWithinAt

private lemma integral_I1_lt_one :
    (4 / 3 : ℝ) *
      intervalIntegral (fun u : ℝ => Real.log ((95 / 100 : ℝ) / ((105 / 100 : ℝ) - u)) / (u * (2 - u)))
        (1 / 10 : ℝ) (95 / 100 : ℝ) MeasureTheory.volume < 1 := by
  set f : ℝ → ℝ := fun u => Real.log ((95 / 100 : ℝ) / ((105 / 100 : ℝ) - u)) / (u * (2 - u))
  have ha : (0 : ℝ) < 95 / 100 := by norm_num
  have h2a : (2 : ℝ) - 95 / 100 = 105 / 100 := by norm_num
  have hU0 : Real.log ((95 / 100 : ℝ) / ((105 / 100 : ℝ) - 1 / 10)) ≤ 0 := by
    norm_num
  have hU1 : Real.log ((95 / 100 : ℝ) / ((105 / 100 : ℝ) - 41 / 240)) ≤ 39 / 500 :=
    log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num)
  have hU2 : Real.log ((95 / 100 : ℝ) / ((105 / 100 : ℝ) - 29 / 120)) ≤ 81 / 500 :=
    log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num)
  have hU3 : Real.log ((95 / 100 : ℝ) / ((105 / 100 : ℝ) - 5 / 16)) ≤ 127 / 500 :=
    log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num)
  have hU4 : Real.log ((95 / 100 : ℝ) / ((105 / 100 : ℝ) - 23 / 60)) ≤ 71 / 200 :=
    log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num)
  have hU5 : Real.log ((95 / 100 : ℝ) / ((105 / 100 : ℝ) - 109 / 240)) ≤ 467 / 1000 :=
    log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num)
  have hU6 : Real.log ((95 / 100 : ℝ) / ((105 / 100 : ℝ) - 21 / 40)) ≤ 297 / 500 :=
    log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num)
  have hU7 : Real.log ((95 / 100 : ℝ) / ((105 / 100 : ℝ) - 143 / 240)) ≤ 369 / 500 :=
    log_le_of_k _ _ 1 (by norm_num) (by norm_num) (by norm_num)
  have hU8 : Real.log ((95 / 100 : ℝ) / ((105 / 100 : ℝ) - 2 / 3)) ≤ 227 / 250 :=
    log_le_of_k _ _ 1 (by norm_num) (by norm_num) (by norm_num)
  have hU9 : Real.log ((95 / 100 : ℝ) / ((105 / 100 : ℝ) - 59 / 80)) ≤ 139 / 125 :=
    log_le_of_k _ _ 1 (by norm_num) (by norm_num) (by norm_num)
  have hU10 : Real.log ((95 / 100 : ℝ) / ((105 / 100 : ℝ) - 97 / 120)) ≤ 1369 / 1000 :=
    log_le_of_k _ _ 1 (by norm_num) (by norm_num) (by norm_num)
  have hU11 : Real.log ((95 / 100 : ℝ) / ((105 / 100 : ℝ) - 211 / 240)) ≤ 429 / 250 :=
    log_le_of_k _ _ 2 (by norm_num) (by norm_num) (by norm_num)
  have hU12 : Real.log ((95 / 100 : ℝ) / ((105 / 100 : ℝ) - 19 / 20)) ≤ 563 / 250 :=
    log_le_of_k _ _ 3 (by norm_num) (by norm_num) (by norm_num)
  have hs0 : intervalIntegral f (1 / 10) (41 / 240) MeasureTheory.volume ≤ 0.0103 := by
    have := step_upper (95 / 100) (1 / 10) (41 / 240) 0 (39 / 500) (2677 / 5000) (19 / 500) 0.0103
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [h2a] at hU0 ⊢) (by norm_num [h2a] at hU1 ⊢; exact hU1)
      (by norm_num) (by norm_num)
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs1 : intervalIntegral f (41 / 240) (29 / 120) MeasureTheory.volume ≤ 0.0228 := by
    have := step_upper (95 / 100) (41 / 240) (29 / 120) (39 / 500) (81 / 500) (867 / 2500) (79 / 2000) 0.0228
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hU1) (by simpa [h2a] using hU2)
      (by norm_num) (by norm_num)
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs2 : intervalIntegral f (29 / 120) (5 / 16) MeasureTheory.volume ≤ 0.0309 := by
    have := step_upper (95 / 100) (29 / 120) (5 / 16) (81 / 500) (127 / 500) (257 / 1000) (103 / 2500) 0.0309
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hU2) (by simpa [h2a] using hU3)
      (by norm_num) (by norm_num)
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs3 : intervalIntegral f (5 / 16) (23 / 60) MeasureTheory.volume ≤ 0.0375 := by
    have := step_upper (95 / 100) (5 / 16) (23 / 60) (127 / 500) (71 / 200) (2043 / 10000) (429 / 10000) 0.0375
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hU3) (by simpa [h2a] using hU4)
      (by norm_num) (by norm_num)
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs4 : intervalIntegral f (23 / 60) (109 / 240) MeasureTheory.volume ≤ 0.0441 := by
    have := step_upper (95 / 100) (23 / 60) (109 / 240) (71 / 200) (467 / 1000) (339 / 2000) (449 / 10000) 0.0441
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hU4) (by simpa [h2a] using hU5)
      (by norm_num) (by norm_num)
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs5 : intervalIntegral f (109 / 240) (21 / 40) MeasureTheory.volume ≤ 0.0510 := by
    have := step_upper (95 / 100) (109 / 240) (21 / 40) (467 / 1000) (297 / 500) (1449 / 10000) (47 / 1000) 0.0510
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hU5) (by simpa [h2a] using hU6)
      (by norm_num) (by norm_num)
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs6 : intervalIntegral f (21 / 40) (143 / 240) MeasureTheory.volume ≤ 0.0587 := by
    have := step_upper (95 / 100) (21 / 40) (143 / 240) (297 / 500) (369 / 500) (253 / 2000) (493 / 10000) 0.0587
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hU6) (by simpa [h2a] using hU7)
      (by norm_num) (by norm_num)
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs7 : intervalIntegral f (143 / 240) (2 / 3) MeasureTheory.volume ≤ 0.0676 := by
    have := step_upper (95 / 100) (143 / 240) (2 / 3) (369 / 500) (227 / 250) (1123 / 10000) (259 / 5000) 0.0676
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hU7) (by simpa [h2a] using hU8)
      (by norm_num) (by norm_num)
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs8 : intervalIntegral f (2 / 3) (59 / 80) MeasureTheory.volume ≤ 0.0786 := by
    have := step_upper (95 / 100) (2 / 3) (59 / 80) (227 / 250) (139 / 125) (1009 / 10000) (273 / 5000) 0.0786
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hU8) (by simpa [h2a] using hU9)
      (by norm_num) (by norm_num)
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs9 : intervalIntegral f (59 / 80) (97 / 120) MeasureTheory.volume ≤ 0.0929 := by
    have := step_upper (95 / 100) (59 / 80) (97 / 120) (139 / 125) (1369 / 1000) (917 / 10000) (289 / 5000) 0.0929
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hU9) (by simpa [h2a] using hU10)
      (by norm_num) (by norm_num)
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs10 : intervalIntegral f (97 / 120) (211 / 240) MeasureTheory.volume ≤ 0.1123 := by
    have := step_upper (95 / 100) (97 / 120) (211 / 240) (1369 / 1000) (429 / 250) (839 / 10000) (613 / 10000) 0.1123
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hU10) (by simpa [h2a] using hU11)
      (by norm_num) (by norm_num)
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs11 : intervalIntegral f (211 / 240) (19 / 20) MeasureTheory.volume ≤ 0.1419 := by
    have := step_upper (95 / 100) (211 / 240) (19 / 20) (429 / 250) (563 / 250) (387 / 5000) (653 / 10000) 0.1419
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hU11) (by simpa [h2a] using hU12)
      (by norm_num) (by norm_num)
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hcont : ∀ x y : ℝ, (1 / 10 : ℝ) ≤ x → y ≤ 19 / 20 → ContinuousOn f (Set.Icc x y) := by
    intro x y hx hy
    simpa [f, h2a] using log_ratio_cont (95 / 100) x y ha (by linarith) (by linarith) (by linarith)
  have hsum : intervalIntegral f (1 / 10) (95 / 100) MeasureTheory.volume =
      intervalIntegral f (1 / 10) (41 / 240) MeasureTheory.volume +
      intervalIntegral f (41 / 240) (29 / 120) MeasureTheory.volume +
      intervalIntegral f (29 / 120) (5 / 16) MeasureTheory.volume +
      intervalIntegral f (5 / 16) (23 / 60) MeasureTheory.volume +
      intervalIntegral f (23 / 60) (109 / 240) MeasureTheory.volume +
      intervalIntegral f (109 / 240) (21 / 40) MeasureTheory.volume +
      intervalIntegral f (21 / 40) (143 / 240) MeasureTheory.volume +
      intervalIntegral f (143 / 240) (2 / 3) MeasureTheory.volume +
      intervalIntegral f (2 / 3) (59 / 80) MeasureTheory.volume +
      intervalIntegral f (59 / 80) (97 / 120) MeasureTheory.volume +
      intervalIntegral f (97 / 120) (211 / 240) MeasureTheory.volume +
      intervalIntegral f (211 / 240) (19 / 20) MeasureTheory.volume := by
    have h95 : (95 / 100 : ℝ) = 19 / 20 := by norm_num
    rw [h95]
    rw [int_add f (1 / 10) (41 / 240) (29 / 120) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (1 / 10) (29 / 120) (5 / 16) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (1 / 10) (5 / 16) (23 / 60) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (1 / 10) (23 / 60) (109 / 240) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (1 / 10) (109 / 240) (21 / 40) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (1 / 10) (21 / 40) (143 / 240) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (1 / 10) (143 / 240) (2 / 3) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (1 / 10) (2 / 3) (59 / 80) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (1 / 10) (59 / 80) (97 / 120) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (1 / 10) (97 / 120) (211 / 240) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (1 / 10) (211 / 240) (19 / 20) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
  change (4 / 3 : ℝ) * intervalIntegral f (1 / 10) (95 / 100) MeasureTheory.volume < 1
  rw [hsum]
  linarith

private lemma one_lt_integral_I2 :
    1 < (4 / 3 : ℝ) *
      intervalIntegral (fun u : ℝ => Real.log ((952 / 1000 : ℝ) / ((1048 / 1000 : ℝ) - u)) / (u * (2 - u)))
        (96 / 1000 : ℝ) (952 / 1000 : ℝ) MeasureTheory.volume := by
  set f : ℝ → ℝ := fun u => Real.log ((952 / 1000 : ℝ) / ((1048 / 1000 : ℝ) - u)) / (u * (2 - u))
  have ha : (0 : ℝ) < 952 / 1000 := by norm_num
  have h2a : (2 : ℝ) - 952 / 1000 = 1048 / 1000 := by norm_num
  have hs0 : (0.0101 : ℝ) ≤ intervalIntegral f (96 / 1000) (1255 / 7500) MeasureTheory.volume := by
    have hm := le_log_of_k ((952 / 1000 : ℝ) / (1048 / 1000 - 79 / 600)) (19 / 500) 0 (by norm_num) (by norm_num) (by norm_num)
    have := step_lower (952 / 1000) (96 / 1000) (1255 / 7500) (79 / 600) (19 / 500) (5557 / 10000) (381 / 10000) 0.0101
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hm) (by norm_num) (by norm_num)
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs1 : (0.0230 : ℝ) ≤ intervalIntegral f (1255 / 7500) (1790 / 7500) MeasureTheory.volume := by
    have hm := le_log_of_k ((952 / 1000 : ℝ) / (1048 / 1000 - 203 / 1000)) (119 / 1000) 0 (by norm_num) (by norm_num) (by norm_num)
    have := step_lower (952 / 1000) (1255 / 7500) (1790 / 7500) (203 / 1000) (119 / 1000) (3551 / 10000) (397 / 10000) 0.0230
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hm) (by norm_num) (by norm_num)
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs2 : (0.0310 : ℝ) ≤ intervalIntegral f (1790 / 7500) (2325 / 7500) MeasureTheory.volume := by
    have hm := le_log_of_k ((952 / 1000 : ℝ) / (1048 / 1000 - 823 / 3000)) (207 / 1000) 0 (by norm_num) (by norm_num) (by norm_num)
    have := step_lower (952 / 1000) (1790 / 7500) (2325 / 7500) (823 / 3000) (207 / 1000) (327 / 1250) (413 / 10000) 0.0310
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hm) (by norm_num) (by norm_num)
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs3 : (0.0378 : ℝ) ≤ intervalIntegral f (2325 / 7500) (2860 / 7500) MeasureTheory.volume := by
    have hm := le_log_of_k ((952 / 1000 : ℝ) / (1048 / 1000 - 1037 / 3000)) (38 / 125) 0 (by norm_num) (by norm_num) (by norm_num)
    have := step_lower (952 / 1000) (2325 / 7500) (2860 / 7500) (1037 / 3000) (38 / 125) (259 / 1250) (431 / 10000) 0.0378
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hm) (by norm_num) (by norm_num)
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs4 : (0.0442 : ℝ) ≤ intervalIntegral f (2860 / 7500) (3395 / 7500) MeasureTheory.volume := by
    have hm := le_log_of_k ((952 / 1000 : ℝ) / (1048 / 1000 - 417 / 1000)) (411 / 1000) 0 (by norm_num) (by norm_num) (by norm_num)
    have := step_lower (952 / 1000) (2860 / 7500) (3395 / 7500) (417 / 1000) (411 / 1000) (343 / 2000) (9 / 200) 0.0442
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hm) (by norm_num) (by norm_num)
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs5 : (0.0511 : ℝ) ≤ intervalIntegral f (3395 / 7500) (3930 / 7500) MeasureTheory.volume := by
    have hm := le_log_of_k ((952 / 1000 : ℝ) / (1048 / 1000 - 293 / 600)) (531 / 1000) 0 (by norm_num) (by norm_num) (by norm_num)
    have := step_lower (952 / 1000) (3395 / 7500) (3930 / 7500) (293 / 600) (531 / 1000) (183 / 1250) (471 / 10000) 0.0511
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hm) (by norm_num) (by norm_num)
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs6 : (0.0589 : ℝ) ≤ intervalIntegral f (3930 / 7500) (4465 / 7500) MeasureTheory.volume := by
    have hm := le_log_of_k ((952 / 1000 : ℝ) / (1048 / 1000 - 1679 / 3000)) (667 / 1000) 0 (by norm_num) (by norm_num) (by norm_num)
    have := step_lower (952 / 1000) (3930 / 7500) (4465 / 7500) (1679 / 3000) (667 / 1000) (1277 / 10000) (99 / 2000) 0.0589
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hm) (by norm_num) (by norm_num)
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs7 : (0.0680 : ℝ) ≤ intervalIntegral f (4465 / 7500) (5000 / 7500) MeasureTheory.volume := by
    have hm := le_log_of_k ((952 / 1000 : ℝ) / (1048 / 1000 - 631 / 1000)) (33 / 40) 1 (by norm_num) (by norm_num) (by norm_num)
    have := step_lower (952 / 1000) (4465 / 7500) (5000 / 7500) (631 / 1000) (33 / 40) (283 / 2500) (521 / 10000) 0.0680
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hm) (by norm_num) (by norm_num)
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs8 : (0.0790 : ℝ) ≤ intervalIntegral f (5000 / 7500) (5535 / 7500) MeasureTheory.volume := by
    have hm := le_log_of_k ((952 / 1000 : ℝ) / (1048 / 1000 - 2107 / 3000)) (1013 / 1000) 1 (by norm_num) (by norm_num) (by norm_num)
    have := step_lower (952 / 1000) (5000 / 7500) (5535 / 7500) (2107 / 3000) (1013 / 1000) (1017 / 10000) (549 / 10000) 0.0790
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hm) (by norm_num) (by norm_num)
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs9 : (0.0932 : ℝ) ≤ intervalIntegral f (5535 / 7500) (6070 / 7500) MeasureTheory.volume := by
    have hm := le_log_of_k ((952 / 1000 : ℝ) / (1048 / 1000 - 2321 / 3000)) (311 / 250) 1 (by norm_num) (by norm_num) (by norm_num)
    have := step_lower (952 / 1000) (5535 / 7500) (6070 / 7500) (2321 / 3000) (311 / 250) (923 / 10000) (581 / 10000) 0.0932
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hm) (by norm_num) (by norm_num)
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs10 : (0.1125 : ℝ) ≤ intervalIntegral f (6070 / 7500) (6605 / 7500) MeasureTheory.volume := by
    have hm := le_log_of_k ((952 / 1000 : ℝ) / (1048 / 1000 - 169 / 200)) (309 / 200) 2 (by norm_num) (by norm_num) (by norm_num)
    have := step_lower (952 / 1000) (6070 / 7500) (6605 / 7500) (169 / 200) (309 / 200) (169 / 2000) (617 / 10000) 0.1125
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hm) (by norm_num) (by norm_num)
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hs11 : (0.1418 : ℝ) ≤ intervalIntegral f (6605 / 7500) (952 / 1000) MeasureTheory.volume := by
    have hm := le_log_of_k ((952 / 1000 : ℝ) / (1048 / 1000 - 2749 / 3000)) (989 / 500) 2 (by norm_num) (by norm_num) (by norm_num)
    have := step_lower (952 / 1000) (6605 / 7500) (952 / 1000) (2749 / 3000) (989 / 500) (779 / 10000) (329 / 5000) 0.1418
      ha (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [h2a] using hm) (by norm_num) (by norm_num)
      (log_le_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (le_log_of_k _ _ 0 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
    simpa [f, h2a] using this
  have hcont : ∀ x y : ℝ, (96 / 1000 : ℝ) ≤ x → y ≤ 952 / 1000 → ContinuousOn f (Set.Icc x y) := by
    intro x y hx hy
    simpa [f, h2a] using log_ratio_cont (952 / 1000) x y ha (by linarith) (by linarith) (by linarith)
  have hsum : intervalIntegral f (96 / 1000) (952 / 1000) MeasureTheory.volume =
      intervalIntegral f (96 / 1000) (1255 / 7500) MeasureTheory.volume +
      intervalIntegral f (1255 / 7500) (1790 / 7500) MeasureTheory.volume +
      intervalIntegral f (1790 / 7500) (2325 / 7500) MeasureTheory.volume +
      intervalIntegral f (2325 / 7500) (2860 / 7500) MeasureTheory.volume +
      intervalIntegral f (2860 / 7500) (3395 / 7500) MeasureTheory.volume +
      intervalIntegral f (3395 / 7500) (3930 / 7500) MeasureTheory.volume +
      intervalIntegral f (3930 / 7500) (4465 / 7500) MeasureTheory.volume +
      intervalIntegral f (4465 / 7500) (5000 / 7500) MeasureTheory.volume +
      intervalIntegral f (5000 / 7500) (5535 / 7500) MeasureTheory.volume +
      intervalIntegral f (5535 / 7500) (6070 / 7500) MeasureTheory.volume +
      intervalIntegral f (6070 / 7500) (6605 / 7500) MeasureTheory.volume +
      intervalIntegral f (6605 / 7500) (952 / 1000) MeasureTheory.volume := by
    rw [int_add f (96 / 1000) (1255 / 7500) (1790 / 7500) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (96 / 1000) (1790 / 7500) (2325 / 7500) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (96 / 1000) (2325 / 7500) (2860 / 7500) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (96 / 1000) (2860 / 7500) (3395 / 7500) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (96 / 1000) (3395 / 7500) (3930 / 7500) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (96 / 1000) (3930 / 7500) (4465 / 7500) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (96 / 1000) (4465 / 7500) (5000 / 7500) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (96 / 1000) (5000 / 7500) (5535 / 7500) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (96 / 1000) (5535 / 7500) (6070 / 7500) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (96 / 1000) (6070 / 7500) (6605 / 7500) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
    rw [int_add f (96 / 1000) (6605 / 7500) (952 / 1000) (hcont _ _ (by norm_num) (by norm_num)) (hcont _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)]
  change 1 < (4 / 3 : ℝ) * intervalIntegral f (96 / 1000) (952 / 1000) MeasureTheory.volume
  rw [hsum]
  linarith

theorem Conjectures.Goldbach.RoughHollowTriangleBarrierAndH21Optimality : (by
  classical
  exact
    (∀ (X a : ℝ) (lam : ℕ → ℝ),
      2 ≤ X → (2 / 3 : ℝ) < a → a < 1 → lam 1 = 1 →
      let A : ℝ := X ^ (a / 2)
      let B : ℝ := X ^ ((2 - a) / 2)
      (∀ m : ℕ, X ≤ (m : ℝ) →
        (¬ ∃ u v : ℕ, u * v = m ∧ A ≤ (u : ℝ) ∧ A ≤ (v : ℝ)) →
        ∑ d ∈ m.divisors.filter (fun d : ℕ => (d : ℝ) < A), lam d ≤
          if m.Prime then (1 : ℝ) else 0) →
      (∀ p q : ℕ, p.Prime → q.Prime → p < q →
        (p : ℝ) < A → B < (q : ℝ) → X ≤ ((p * q : ℕ) : ℝ) → lam p ≤ -1) ∧
      (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p < q → q < r →
        (r : ℝ) < A → B < ((p * q : ℕ) : ℝ) → X ≤ ((p * q * r : ℕ) : ℝ) →
        lam p ≤ -1 → lam q ≤ -1 → lam r ≤ -1 →
        (∑ d ∈ (p * q * r).divisors.filter (fun d : ℕ => (d : ℝ) < A), lam d =
          1 + lam p + lam q + lam r) ∧
        (∑ d ∈ (p * q * r).divisors.filter (fun d : ℕ => (d : ℝ) < A), lam d ≤ -2))) ∧
    ((4 / 3 : ℝ) *
        intervalIntegral (fun u : ℝ => Real.log ((95 / 100 : ℝ) / ((105 / 100 : ℝ) - u)) / (u * (2 - u)))
          (1 / 10 : ℝ) (95 / 100 : ℝ) MeasureTheory.volume < 1) ∧
    (1 < (4 / 3 : ℝ) *
        intervalIntegral (fun u : ℝ => Real.log ((952 / 1000 : ℝ) / ((1048 / 1000 : ℝ) - u)) / (u * (2 - u)))
          (96 / 1000 : ℝ) (952 / 1000 : ℝ) MeasureTheory.volume) ∧
    (∀ a : ℝ, (4 / 5 : ℝ) < a → a < 1 →
      ∃ t : Fin 5 → ℝ,
        (∀ i : Fin 5, 2 - 2 * a < t i ∧ t i < a) ∧
        (∑ i : Fin 5, t i) = 2 ∧
        (∀ S : Finset (Fin 5), S.Nonempty → S ≠ Finset.univ →
          (∑ i ∈ S, t i) < a ∨ 2 - a < (∑ i ∈ S, t i)) ∧
        (∀ j : Fin 5, (0 : ℕ) < j.val → 2 * t 0 + t j < 2 - a) ∧
        (∀ i j : Fin 5, (0 : ℕ) < i.val → i < j → 2 - a < 2 * t i + t j) ∧
        (∀ wGood wForb : ℝ,
          1 - 5 + 4 * wGood + 6 * wForb ≤ 0 → 2 * wGood + 3 * wForb ≤ 2))) := by
  classical
  refine ⟨?_, integral_I1_lt_one, one_lt_integral_I2, ?_⟩
  · intro X a lam hX ha1 ha2 hlam1 A B hS
    have hXpos : 0 < X := by linarith
    have hApos : 0 < A := Real.rpow_pos_of_pos hXpos _
    have hBpos : 0 < B := Real.rpow_pos_of_pos hXpos _
    have hAB : A * B = X := by
      dsimp only [A, B]
      rw [← Real.rpow_add hXpos]
      have he : a / 2 + (2 - a) / 2 = 1 := by ring
      rw [he, Real.rpow_one]
    have hAltB : A < B := by
      dsimp only [A, B]
      exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
    constructor
    · intro p q hp hq hpq hpA hBq hXpq
      have hunf : ¬ ∃ u v : ℕ, u * v = p * q ∧ A ≤ (u : ℝ) ∧ A ≤ (v : ℝ) := by
        rintro ⟨u, v, huv, huA, hvA⟩
        have hdu : u ∣ p * q := ⟨v, huv.symm⟩
        have hmem : u = 1 ∨ u = p ∨ u = q ∨ u = p * q := by
          rcases Nat.eq_zero_or_pos u with rfl | _hupos
          · simp [hp.ne_zero, hq.ne_zero] at huv
          · have hgcd : Nat.gcd u p = 1 ∨ Nat.gcd u p = p := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right u p)
            rcases hgcd with hg1 | hgp
            · have hv : u ∣ q := Nat.Coprime.dvd_of_dvd_mul_left hg1 hdu
              rcases (Nat.dvd_prime hq).mp hv with hu1 | huq
              · exact Or.inl hu1
              · exact Or.inr (Or.inr (Or.inl huq))
            · have hpu : p ∣ u := hgp ▸ Nat.gcd_dvd_left u p
              rcases hpu with ⟨k, huk⟩
              have hk : k ∣ q := (Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [huk, mul_assoc] using hdu)
              rcases (Nat.dvd_prime hq).mp hk with hk1 | hkq
              · exact Or.inr (Or.inl (by rw [huk, hk1, mul_one]))
              · exact Or.inr (Or.inr (Or.inr (by rw [huk, hkq])))
        rcases hmem with h1 | h1 | h1 | h1
        · subst h1
          have h1A : (1 : ℝ) < A := by
            dsimp only [A]
            exact Real.one_lt_rpow (by linarith) (by linarith)
          simp at huA; linarith
        · subst h1; linarith
        · subst h1
          have hvq : v = p := by
            have : u * v = u * p := by linarith
            exact Nat.eq_of_mul_eq_mul_left hq.pos this
          rw [hvq] at hvA; linarith
        · subst h1
          have hv1 : v = 1 := by
            have : p * q * v = p * q * 1 := by linarith
            exact Nat.eq_of_mul_eq_mul_left (mul_pos hp.pos hq.pos) this
          have h1A : (1 : ℝ) < A := by
            dsimp only [A]
            exact Real.one_lt_rpow (by linarith) (by linarith)
          rw [hv1] at hvA; simp at hvA; linarith
      have hnotp : ¬ (p * q).Prime := by
        intro hpr
        rcases (Nat.dvd_prime hpr).mp (dvd_mul_right p q) with h | h
        · exact hp.ne_one h
        · have : q = 1 := by
            have : p * 1 = p * q := by linarith
            exact (Nat.eq_of_mul_eq_mul_left hp.pos this).symm
          exact hq.ne_one this
      have hfilt : (p * q).divisors.filter (fun d : ℕ => (d : ℝ) < A) = {1, p} := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hd, _⟩, hdA⟩
          have hmem : d = 1 ∨ d = p ∨ d = q ∨ d = p * q := by
            have hgcd : Nat.gcd d p = 1 ∨ Nat.gcd d p = p := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right d p)
            rcases hgcd with hg1 | hgp
            · have hv : d ∣ q := Nat.Coprime.dvd_of_dvd_mul_left hg1 hd
              rcases (Nat.dvd_prime hq).mp hv with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
            · have hpd : p ∣ d := hgp ▸ Nat.gcd_dvd_left d p
              rcases hpd with ⟨k, rfl⟩
              have hk : k ∣ q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
              rcases (Nat.dvd_prime hq).mp hk with rfl | rfl
              · exact Or.inr (Or.inl (mul_one p))
              · exact Or.inr (Or.inr (Or.inr rfl))
          rcases hmem with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · linarith
          · have hAX : A < X := by
              dsimp only [A]
              calc X ^ (a / 2) < X ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
              _ = X := Real.rpow_one X
            linarith
        · rintro (rfl | rfl)
          · refine ⟨⟨one_dvd _, mul_ne_zero hp.ne_zero hq.ne_zero⟩, ?_⟩
            dsimp only [A]
            exact Real.one_lt_rpow (by linarith) (by linarith)
          · exact ⟨⟨dvd_mul_right d q, mul_ne_zero hp.ne_zero hq.ne_zero⟩, hpA⟩
      have hbound := hS (p * q) hXpq hunf
      rw [ite_eq_right hnotp, hfilt, Finset.sum_pair hp.ne_one.symm, hlam1] at hbound
      linarith
    · intro p q r hp hq hr hpq hqr hrA hBpq hXpqr hlp hlq hlr
      have hpA : (p : ℝ) < A := lt_trans (by exact_mod_cast lt_trans hpq hqr) hrA
      have hqA : (q : ℝ) < A := lt_trans (by exact_mod_cast hqr) hrA
      have h1A : (1 : ℝ) < A := by
        dsimp only [A]
        exact Real.one_lt_rpow (by linarith) (by linarith)
      have hAX : A < X := by
        dsimp only [A]
        calc X ^ (a / 2) < X ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
        _ = X := Real.rpow_one X
      have hdiv_mem : ∀ d : ℕ, d ∣ p * q * r →
          d = 1 ∨ d = p ∨ d = q ∨ d = r ∨ d = p * q ∨ d = p * r ∨ d = q * r ∨ d = p * q * r := by
        intro d hd
        have hgp := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right d p)
        have split_qr : ∀ k : ℕ, k ∣ q * r → k = 1 ∨ k = q ∨ k = r ∨ k = q * r := by
          intro k hk
          rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_right k q) with hgq1 | hgqq
          · rcases (Nat.dvd_prime hr).mp (Nat.Coprime.dvd_of_dvd_mul_left hgq1 hk) with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
          · rcases (hgqq ▸ Nat.gcd_dvd_left k q) with ⟨m, rfl⟩
            rcases (Nat.dvd_prime hr).mp ((Nat.mul_dvd_mul_iff_left hq.pos).mp hk) with rfl | rfl
            · exact Or.inr (Or.inl (mul_one q))
            · exact Or.inr (Or.inr (Or.inr rfl))
        rcases hgp with hg1 | hgpp
        · have hk : d ∣ q * r := Nat.Coprime.dvd_of_dvd_mul_left hg1 (by simpa [mul_assoc] using hd)
          rcases split_qr d hk with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · rcases (hgpp ▸ Nat.gcd_dvd_left d p) with ⟨k, rfl⟩
          have hk : k ∣ q * r := (Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [mul_assoc] using hd)
          rcases split_qr k hk with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl (mul_one p))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ring)))))))
      have hfilt : (p * q * r).divisors.filter (fun d : ℕ => (d : ℝ) < A) = {1, p, q, r} := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
        have hne : p * q * r ≠ 0 := mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
        constructor
        · rintro ⟨⟨hd, _⟩, hdA⟩
          rcases hdiv_mem d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · linarith
          · have h1 : ((p * q : ℕ) : ℝ) ≤ ((p * r : ℕ) : ℝ) := by
              exact_mod_cast Nat.mul_le_mul_left p hqr.le
            linarith
          · have h1 : ((p * q : ℕ) : ℝ) ≤ ((q * r : ℕ) : ℝ) := by
              exact_mod_cast Nat.mul_le_mul (lt_trans hpq hqr).le (le_refl q) |>.trans_eq (by ring)
            have h2 : ((p * q : ℕ) : ℝ) ≤ ((q * r : ℕ) : ℝ) := by
              have : p * q ≤ r * q := Nat.mul_le_mul_right q (lt_trans hpq hqr).le
              exact_mod_cast this.trans_eq (by ring)
            linarith
          · linarith
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨⟨one_dvd _, hne⟩, h1A⟩
          · exact ⟨⟨⟨q * r, by ring⟩, hne⟩, hpA⟩
          · exact ⟨⟨⟨p * r, by ring⟩, hne⟩, hqA⟩
          · exact ⟨⟨⟨p * q, by ring⟩, hne⟩, hrA⟩
      have hsum : ∑ d ∈ (p * q * r).divisors.filter (fun d : ℕ => (d : ℝ) < A), lam d =
          1 + lam p + lam q + lam r := by
        rw [hfilt]
        have h1p : (1 : ℕ) ≠ p := hp.ne_one.symm
        have h1q : (1 : ℕ) ≠ q := hq.ne_one.symm
        have h1r : (1 : ℕ) ≠ r := hr.ne_one.symm
        rw [Finset.sum_insert (by simp [h1p, h1q, h1r]),
            Finset.sum_insert (by simp [hpq.ne, (lt_trans hpq hqr).ne]),
            Finset.sum_insert (by simp [hqr.ne]),
            Finset.sum_singleton, hlam1]
        ring
      exact ⟨hsum, by linarith⟩
  · intro a ha1 ha2
    let δ : ℝ := min (a - 4 / 5) (1 - a) / 10
    have hδpos : 0 < δ := by
      dsimp only [δ]
      have : 0 < min (a - 4 / 5) (1 - a) := lt_min (by linarith) (by linarith)
      linarith
    have hδ1 : δ ≤ (a - 4 / 5) / 10 := by
      dsimp only [δ]
      exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hδ2 : δ ≤ (1 - a) / 10 := by
      dsimp only [δ]
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    let t : Fin 5 → ℝ := fun i => if i.val = 0 then (2 - 2 * a) + δ else a / 2 - δ / 4
    refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [t] <;> constructor <;> linarith
    · simp [Fin.sum_univ_five, t]
      ring
    · intro S hne hnu
      have hcard_pos : 0 < S.card := Finset.card_pos.mpr hne
      have hcard_lt : S.card < 5 := by
        have h1 : S.card ≤ 5 := by simpa using Finset.card_le_univ S
        by_contra hc
        push Not at hc
        have : S.card = (Finset.univ : Finset (Fin 5)).card := by simp; omega
        exact hnu (Finset.eq_of_subset_of_card_le (Finset.subset_univ S) this.ge)
      have hsum_pair : ∀ i j : Fin 5, i ≠ j → t i + t j < a := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢ <;> first | contradiction | linarith
      have hsum_tot : ∑ i : Fin 5, t i = 2 := by
        simp [Fin.sum_univ_five, t]
        ring
      have hcompl : ∀ T : Finset (Fin 5), ∑ i ∈ T, t i = 2 - ∑ i ∈ Tᶜ, t i := by
        intro T
        have := Finset.sum_add_sum_compl T t
        linarith
      interval_cases hc : S.card
      · left
        rcases Finset.card_eq_one.mp hc with ⟨i, rfl⟩
        simp only [Finset.sum_singleton]
        fin_cases i <;> simp [t] <;> linarith
      · left
        rcases Finset.card_eq_two.mp hc with ⟨i, j, hij, rfl⟩
        rw [Finset.sum_pair hij]
        exact hsum_pair i j hij
      · right
        rw [hcompl S]
        have hcc : Sᶜ.card = 2 := by
          have := Finset.card_compl S
          simp only [Fintype.card_fin] at this
          omega
        rcases Finset.card_eq_two.mp hcc with ⟨i, j, hij, heq⟩
        rw [heq, Finset.sum_pair hij]
        linarith [hsum_pair i j hij]
      · right
        rw [hcompl S]
        have hcc : Sᶜ.card = 1 := by
          have := Finset.card_compl S
          simp only [Fintype.card_fin] at this
          omega
        rcases Finset.card_eq_one.mp hcc with ⟨i, heq⟩
        rw [heq, Finset.sum_singleton]
        fin_cases i <;> simp [t] <;> linarith
    · intro j hj
      fin_cases j <;> simp [t] at hj ⊢ <;> first | omega | linarith
    · intro i j hi hij
      fin_cases i <;> fin_cases j <;> simp [t] at hi hij ⊢ <;> first | omega | linarith
    · intro wGood wForb hw
      linarith
