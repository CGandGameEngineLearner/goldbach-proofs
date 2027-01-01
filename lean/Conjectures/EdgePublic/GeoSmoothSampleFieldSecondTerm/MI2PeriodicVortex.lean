import Mathlib
import Conjectures.EdgePublic.GeoMovingDiscOscillation.MQ3Energy

open MeasureTheory Filter Topology

namespace GeoSampleMI1

open GeoFreeBdy GeoFreeBdy.IntReg GeoMovingDisc

/-- Symmetric smooth bump supported in `(-3/4, 3/4)` with `phiBump (1/2) = 1/2`
    and strictly negative derivative on `(1/4, 3/4)`. -/
noncomputable def phiBump (t : ℝ) : ℝ :=
  ramp (2 * (t + 3 / 4)) * ramp (2 * (3 / 4 - t))

lemma contDiff_phiBump : ContDiff ℝ smTop phiBump :=
  (contDiff_ramp.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).mul
    (contDiff_ramp.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

lemma phiBump_symm (t : ℝ) : phiBump (-t) = phiBump t := by
  dsimp [phiBump]
  rw [show -t + 3 / 4 = 3 / 4 - t by ring, show 3 / 4 - -t = t + 3 / 4 by ring, mul_comm]

lemma phiBump_mem_Icc (t : ℝ) : phiBump t ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := ramp_mem_Icc (2 * (t + 3 / 4))
  have h2 := ramp_mem_Icc (2 * (3 / 4 - t))
  exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (mul_one 1)⟩

lemma phiBump_zero_of_le {t : ℝ} (ht : t ≤ -3 / 4) : phiBump t = 0 := by
  dsimp [phiBump]
  rw [ramp_zero_of_nonpos (by linarith only [ht]), zero_mul]

lemma phiBump_zero_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : phiBump t = 0 := by
  dsimp [phiBump]
  have h2 : ramp (2 * (3 / 4 - t)) = 0 := ramp_zero_of_nonpos (by linarith only [ht])
  rw [h2, mul_zero]

lemma phiBump_eq_ramp_of_ge {t : ℝ} (ht : -1 / 4 ≤ t) :
    phiBump t = ramp (2 * (3 / 4 - t)) := by
  dsimp [phiBump]
  rw [ramp_one_of_ge_one (by linarith only [ht]), one_mul]

lemma phiBump_one_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 4) : phiBump t = 1 := by
  have h := abs_le.mp ht
  dsimp [phiBump]
  rw [ramp_one_of_ge_one (by linarith only [h.1]), ramp_one_of_ge_one (by linarith only [h.2]), mul_one]

/-- Strictly positive lower bound on `deriv ramp u` on `[1/4, 3/4]`. -/
lemma deriv_ramp_pos_on_mid {u : ℝ} (hu1 : 1 / 4 ≤ u) (hu2 : u ≤ 3 / 4) :
    Real.exp (-8) ≤ deriv ramp u := by
  have hu_pos : 0 < u := by linarith only [hu1]
  have h1u_pos : 0 < 1 - u := by linarith only [hu2]
  have hden := ramp_den_pos u
  have hd1 : HasDerivAt expNegInvGlue (Real.exp (-u⁻¹) * (u ^ 2)⁻¹) u := by
    have hev : expNegInvGlue =ᶠ[𝓝 u] fun v => Real.exp (-v⁻¹) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hu_pos) fun v hv => by
        dsimp [expNegInvGlue]; rw [ite_eq_right (not_le.mpr hv)]
    have h0 : HasDerivAt (fun v : ℝ => -v⁻¹) ((u ^ 2)⁻¹) u := by
      convert (hasDerivAt_inv hu_pos.ne').neg using 1; field_simp [hu_pos.ne']
    exact h0.exp.congr_of_eventuallyEq hev
  have hd2 : HasDerivAt (fun v => expNegInvGlue (1 - v))
      (-(Real.exp (-(1 - u)⁻¹) * ((1 - u) ^ 2)⁻¹)) u := by
    have hev : (fun v => expNegInvGlue (1 - v)) =ᶠ[𝓝 u] fun v => Real.exp (-(1 - v)⁻¹) :=
      Filter.eventually_of_mem (Iio_mem_nhds (by linarith only [hu2] : u < 1)) fun v hv => by
        dsimp [expNegInvGlue]; rw [ite_eq_right (not_le.mpr (sub_pos.mpr hv))]
    have hs : HasDerivAt (fun v : ℝ => 1 - v) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
    have h0 : HasDerivAt (fun v : ℝ => -(1 - v)⁻¹) (-(((1 - u) ^ 2)⁻¹)) u := by
      have hi : HasDerivAt (fun v : ℝ => (1 - v)⁻¹) (-((1 - u) ^ 2)⁻¹ * -1) u :=
        (hasDerivAt_inv h1u_pos.ne').comp u hs
      exact hi.neg.congr_deriv (by ring)
    exact h0.exp.congr_of_eventuallyEq hev |>.congr_deriv (by ring)
  have hdr := (hd1.div (hd1.add hd2) hden.ne').deriv
  have he1 : expNegInvGlue u = Real.exp (-u⁻¹) := by
    dsimp [expNegInvGlue]; rw [ite_eq_right (not_le.mpr hu_pos)]
  have he2 : expNegInvGlue (1 - u) = Real.exp (-(1 - u)⁻¹) := by
    dsimp [expNegInvGlue]; rw [ite_eq_right (not_le.mpr h1u_pos)]
  have hden_le : expNegInvGlue u + expNegInvGlue (1 - u) ≤ 2 := by
    rw [he1, he2]
    have h1 : Real.exp (-u⁻¹) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr hu_pos.le))
    have h2 : Real.exp (-(1 - u)⁻¹) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr h1u_pos.le))
    linarith only [h1, h2]
  have huinv : u⁻¹ ≤ 4 := by
    rw [inv_le_iff_one_le_mul₀ hu_pos]; linarith only [hu1]
  have h1uinv : (1 - u)⁻¹ ≤ 4 := by
    rw [inv_le_iff_one_le_mul₀ h1u_pos]; linarith only [hu2]
  have hex1 : Real.exp (-4) ≤ Real.exp (-u⁻¹) := Real.exp_le_exp.mpr (by linarith only [huinv])
  have hex2 : Real.exp (-4) ≤ Real.exp (-(1 - u)⁻¹) := Real.exp_le_exp.mpr (by linarith only [h1uinv])
  have hnum_ge : 4 * Real.exp (-8) ≤
      Real.exp (-u⁻¹) * (u ^ 2)⁻¹ * (Real.exp (-u⁻¹) + Real.exp (-(1 - u)⁻¹)) -
      Real.exp (-u⁻¹) * (Real.exp (-u⁻¹) * (u ^ 2)⁻¹ + -(Real.exp (-(1 - u)⁻¹) * ((1 - u) ^ 2)⁻¹)) := by
    have hsimp :
        Real.exp (-u⁻¹) * (u ^ 2)⁻¹ * (Real.exp (-u⁻¹) + Real.exp (-(1 - u)⁻¹)) -
        Real.exp (-u⁻¹) * (Real.exp (-u⁻¹) * (u ^ 2)⁻¹ + -(Real.exp (-(1 - u)⁻¹) * ((1 - u) ^ 2)⁻¹)) =
        Real.exp (-u⁻¹) * Real.exp (-(1 - u)⁻¹) * ((u ^ 2)⁻¹ + ((1 - u) ^ 2)⁻¹) := by ring
    rw [hsimp]
    have hprod : Real.exp (-8) ≤ Real.exp (-u⁻¹) * Real.exp (-(1 - u)⁻¹) := by
      have : Real.exp (-8) = Real.exp (-4) * Real.exp (-4) := by rw [← Real.exp_add]; norm_num
      rw [this]
      exact mul_le_mul hex1 hex2 (Real.exp_pos _).le (Real.exp_pos _).le
    have hprod_nn : 0 ≤ Real.exp (-u⁻¹) * Real.exp (-(1 - u)⁻¹) := by positivity
    have hcs : 8 ≤ (u ^ 2)⁻¹ + ((1 - u) ^ 2)⁻¹ := by
      have h1 : 0 ≤ (u - (1 - u)) ^ 2 := sq_nonneg _
      have h2 : u * (1 - u) ≤ 1 / 4 := by nlinarith only [h1]
      have h3 : 1 / 2 ≤ u ^ 2 + (1 - u) ^ 2 := by nlinarith only [h1]
      have h4 : (u ^ 2)⁻¹ + ((1 - u) ^ 2)⁻¹ = (u ^ 2 + (1 - u) ^ 2) / (u * (1 - u)) ^ 2 := by
        field_simp [hu_pos.ne', h1u_pos.ne']; ring
      rw [h4, le_div_iff₀ (pow_pos (mul_pos hu_pos h1u_pos) 2)]
      have h5 : (u * (1 - u)) ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (mul_pos hu_pos h1u_pos).le h2 2
      nlinarith only [h3, h5]
    nlinarith only [hprod, hcs, hprod_nn, Real.exp_pos (-8)]
  have hden_sq : (expNegInvGlue u + expNegInvGlue (1 - u)) ^ 2 ≤ 4 := by
    nlinarith only [hden, hden_le]
  rw [show deriv ramp u = _ from hdr]
  dsimp only [Pi.add_apply]
  rw [he1, he2] at hden hden_sq ⊢
  rw [le_div_iff₀ (pow_pos hden 2)]
  calc Real.exp (-8) * (Real.exp (-u⁻¹) + Real.exp (-(1 - u)⁻¹)) ^ 2
      ≤ Real.exp (-8) * 4 := mul_le_mul_of_nonneg_left hden_sq (Real.exp_pos _).le
    _ = 4 * Real.exp (-8) := by ring
    _ ≤ _ := hnum_ge

lemma ramp_sub_ge_of_mid {u v : ℝ} (hu1 : 1 / 4 ≤ u) (hv2 : v ≤ 3 / 4) (huv : u ≤ v) :
    Real.exp (-8) * (v - u) ≤ ramp v - ramp u := by
  have hcd : ∀ x ∈ Set.Icc u v, HasDerivAt ramp (deriv ramp x) x := fun x _ =>
    (contDiff_ramp.differentiable smTop_ne_zero x).hasDerivAt
  have hftc : ∫ x in u..v, deriv ramp x = ramp v - ramp u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => by
      rw [Set.uIcc_of_le huv] at hx; exact hcd x hx)
      ((contDiff_ramp.continuous_deriv one_le_smTop).intervalIntegrable u v)
  rw [← hftc]
  calc Real.exp (-8) * (v - u)
      = ∫ _x in u..v, Real.exp (-8) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ ∫ x in u..v, deriv ramp x :=
        intervalIntegral.integral_mono_on huv intervalIntegrable_const
          ((contDiff_ramp.continuous_deriv one_le_smTop).intervalIntegrable u v)
          fun x hx => deriv_ramp_pos_on_mid (hu1.trans hx.1) (hx.2.trans hv2)

lemma ramp_pos_at_quarter : Real.exp (-4) / 2 ≤ ramp (1 / 4) := by
  dsimp [ramp]
  have h1 : expNegInvGlue (1 / 4 : ℝ) = Real.exp (-4) := by
    dsimp [expNegInvGlue]; rw [ite_eq_right (by norm_num)]; norm_num
  have h2 : expNegInvGlue (1 - 1 / 4 : ℝ) = Real.exp (-(4 / 3)) := by
    dsimp [expNegInvGlue]; rw [ite_eq_right (by norm_num)]; norm_num
  rw [h1, h2]
  have hden_pos : 0 < Real.exp (-4) + Real.exp (-(4 / 3)) := by positivity
  have hden_le : Real.exp (-4) + Real.exp (-(4 / 3)) ≤ 2 := by
    have a : Real.exp (-4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have b : Real.exp (-(4 / 3)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith only [a, b]
  rw [div_le_div_iff₀ (by norm_num) hden_pos]
  nlinarith only [hden_le, Real.exp_pos (-4)]

lemma ramp_mono_le {u v : ℝ} (huv : u ≤ v) : ramp u ≤ ramp v := by
  have hcd : ∀ x ∈ Set.Icc u v, HasDerivAt ramp (deriv ramp x) x := fun x _ =>
    (contDiff_ramp.differentiable smTop_ne_zero x).hasDerivAt
  have hftc : ∫ x in u..v, deriv ramp x = ramp v - ramp u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => by
      rw [Set.uIcc_of_le huv] at hx; exact hcd x hx)
      ((contDiff_ramp.continuous_deriv one_le_smTop).intervalIntegrable u v)
  have hnn : 0 ≤ ∫ x in u..v, deriv ramp x := by
    refine intervalIntegral.integral_nonneg huv fun x _ => ?_
    by_cases hx0 : x ≤ 0
    · by_cases hlt : x < 0
      · have hev : ramp =ᶠ[𝓝 x] fun _ => 0 :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy => ramp_zero_of_nonpos hy.le
        rw [hev.deriv_eq, deriv_const]
      · have : x = 0 := le_antisymm hx0 (not_lt.mp hlt); rw [this]
        have hd := (contDiff_ramp.differentiable smTop_ne_zero 0).hasDerivAt
        have hlim : Tendsto (fun t : ℝ => (ramp t - ramp 0) / t) (𝓝[>] 0) (𝓝 (deriv ramp 0)) :=
          hd.tendsto_slope_zero_right.congr fun t => by simp [smul_eq_mul, inv_mul_eq_div]
        exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht =>
          div_nonneg (by rw [ramp_zero_of_nonpos le_rfl, sub_zero]; exact (ramp_mem_Icc t).1) (Set.mem_Ioi.mp ht).le)
    · by_cases hx1 : 1 ≤ x
      · by_cases hgt : 1 < x
        · have hev : ramp =ᶠ[𝓝 x] fun _ => 1 :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy => ramp_one_of_ge_one hy.le
          rw [hev.deriv_eq, deriv_const]
        · have : x = 1 := le_antisymm (not_lt.mp hgt) hx1; rw [this]
          have hd := (contDiff_ramp.differentiable smTop_ne_zero 1).hasDerivAt
          have hlim : Tendsto (fun t : ℝ => (ramp (1 + t) - ramp 1) / t) (𝓝[>] 0) (𝓝 (deriv ramp 1)) :=
            hd.tendsto_slope_zero_right.congr fun t => by simp [smul_eq_mul, inv_mul_eq_div]
          have h0 : Tendsto (fun t : ℝ => (ramp (1 + t) - ramp 1) / t) (𝓝[>] 0) (𝓝 0) :=
            tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => by
              simp [ramp_one_of_ge_one (by linarith only [Set.mem_Ioi.mp ht] : 1 ≤ 1 + t), ramp_one_of_ge_one le_rfl])
          linarith only [tendsto_nhds_unique hlim h0]
      · push Not at hx0 hx1
        have hden := ramp_den_pos x
        have hd1 : HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
          have hev : expNegInvGlue =ᶠ[𝓝 x] fun y => Real.exp (-y⁻¹) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hx0) fun y hy => by dsimp [expNegInvGlue]; rw [ite_eq_right (not_le.mpr hy)]
          have h0 : HasDerivAt (fun y : ℝ => -y⁻¹) ((x ^ 2)⁻¹) x := by
            convert (hasDerivAt_inv hx0.ne').neg using 1; field_simp [hx0.ne']
          exact h0.exp.congr_of_eventuallyEq hev
        have hd2 : HasDerivAt (fun y => expNegInvGlue (1 - y)) (-(Real.exp (-(1 - x)⁻¹) * ((1 - x) ^ 2)⁻¹)) x := by
          have h1x : 0 < 1 - x := sub_pos.mpr hx1
          have hev : (fun y => expNegInvGlue (1 - y)) =ᶠ[𝓝 x] fun y => Real.exp (-(1 - y)⁻¹) :=
            Filter.eventually_of_mem (Iio_mem_nhds hx1) fun y hy => by
              dsimp [expNegInvGlue]; rw [ite_eq_right (not_le.mpr (sub_pos.mpr hy))]
          have hs : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
            ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
          have h0 : HasDerivAt (fun y : ℝ => -(1 - y)⁻¹) (-(((1 - x) ^ 2)⁻¹)) x := by
            have hi : HasDerivAt (fun y : ℝ => (1 - y)⁻¹) (-((1 - x) ^ 2)⁻¹ * -1) x :=
              (hasDerivAt_inv h1x.ne').comp x hs
            exact hi.neg.congr_deriv (by ring)
          exact h0.exp.congr_of_eventuallyEq hev |>.congr_deriv (by ring)
        rw [show deriv ramp x = _ from (hd1.div (hd1.add hd2) hden.ne').deriv]
        refine div_nonneg ?_ (sq_nonneg _)
        have he1 : expNegInvGlue x = Real.exp (-x⁻¹) := by dsimp [expNegInvGlue]; rw [ite_eq_right (not_le.mpr hx0)]
        have hB := expNegInvGlue.nonneg (1 - x)
        dsimp only [Pi.add_apply]; rw [he1]
        nlinarith only [hB, mul_nonneg (Real.exp_pos (-x⁻¹)).le (inv_nonneg.mpr (sq_nonneg x)),
          mul_nonneg (Real.exp_pos (-(1 - x)⁻¹)).le (inv_nonneg.mpr (sq_nonneg (1 - x))), (Real.exp_pos (-x⁻¹)).le]
  linarith only [hftc, hnn]

/-- Locally finite 2-term magnetic-periodic function on `ℂ`:
    `f0Lat z = ∑' n : ℤ, phiBump (z.re - n) * exp(2π i n z.im)`. -/
noncomputable def f0Term (n : ℤ) (z : ℂ) : ℂ :=
  (phiBump (z.re - (n : ℝ)) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (z.im : ℂ))

noncomputable def f0Lat (z : ℂ) : ℂ := ∑' n : ℤ, f0Term n z

lemma f0Term_eq_zero_of_abs_ge {n : ℤ} {z : ℂ} (h : 3 / 4 ≤ |z.re - (n : ℝ)|) :
    f0Term n z = 0 := by
  dsimp [f0Term]
  rcases le_abs.mp h with h1 | h2
  · rw [phiBump_zero_of_ge h1, Complex.ofReal_zero, zero_mul]
  · rw [phiBump_zero_of_le (by linarith only [h2]), Complex.ofReal_zero, zero_mul]

lemma f0Lat_eq_finset_sum {z : ℂ} {k : ℤ} (h1 : (k : ℝ) - 1 ≤ z.re) (h2 : z.re ≤ (k : ℝ) + 1) :
    f0Lat z = ∑ n ∈ Finset.Icc (k - 2) (k + 2), f0Term n z := by
  refine tsum_eq_sum fun n hn => ?_
  apply f0Term_eq_zero_of_abs_ge
  rw [Finset.mem_Icc] at hn; push Not at hn
  by_cases hle : k - 2 ≤ n
  · have hgt : k + 2 < n := hn hle
    have hge : (k : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 3 ≤ n)
    rw [abs_of_neg (by linarith only [h2, hge])]; linarith only [h2, hge]
  · have hlt : n < k - 2 := not_le.mp hle
    have hle' : (n : ℝ) ≤ (k : ℝ) - 3 := by exact_mod_cast (by omega : n ≤ k - 3)
    rw [abs_of_pos (by linarith only [h1, hle'])]; linarith only [h1, hle']

lemma f0Lat_eq_two_terms {z : ℂ} (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) :
    f0Lat z = (phiBump z.re : ℂ) +
      (phiBump (1 - z.re) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (z.im : ℂ)) := by
  have hs := f0Lat_eq_finset_sum (k := 0) (by simpa using (by linarith only [h0] : (-1 : ℝ) ≤ z.re))
    (by simpa using h1)
  rw [hs]
  have hIcc : Finset.Icc (0 - 2 : ℤ) (0 + 2) = {-2, -1, 0, 1, 2} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hz_m2 : f0Term (-2) z = 0 := f0Term_eq_zero_of_abs_ge (by
    push_cast; rw [abs_of_pos (by linarith only [h0])]; linarith only [h0])
  have hz_m1 : f0Term (-1) z = 0 := f0Term_eq_zero_of_abs_ge (by
    push_cast; rw [abs_of_pos (by linarith only [h0])]; linarith only [h0])
  have hz_2 : f0Term 2 z = 0 := f0Term_eq_zero_of_abs_ge (by
    push_cast; rw [abs_of_neg (by linarith only [h1])]; linarith only [h1])
  rw [hz_m2, hz_m1, hz_2, zero_add, zero_add, add_zero]
  dsimp [f0Term]
  simp only [Int.cast_zero, sub_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Int.cast_one]
  rw [show z.re - 1 = -(1 - z.re) by ring, phiBump_symm]

lemma contDiff_f0Term (n : ℤ) : ContDiff ℝ smTop (f0Term n) := by
  have h1 : ContDiff ℝ smTop (fun z : ℂ => (phiBump (z.re - (n : ℝ)) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_phiBump.comp (Complex.reCLM.contDiff.sub contDiff_const))
  have h2 : ContDiff ℝ smTop (fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (z.im : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff))
  exact h1.mul h2

lemma contDiff_f0Lat : ContDiff ℝ smTop f0Lat :=
  contDiff_iff_contDiffAt.mpr fun z₀ => by
    let k : ℤ := ⌊z₀.re⌋
    have hk1 : (k : ℝ) ≤ z₀.re := Int.floor_le z₀.re
    have hk2 : z₀.re < (k : ℝ) + 1 := Int.lt_floor_add_one z₀.re
    have hopen : IsOpen ({z : ℂ | (k : ℝ) - 1 < z.re} ∩ {z : ℂ | z.re < (k : ℝ) + 1}) :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hmem : z₀ ∈ {z : ℂ | (k : ℝ) - 1 < z.re} ∩ {z : ℂ | z.re < (k : ℝ) + 1} :=
      ⟨show (k : ℝ) - 1 < z₀.re by linarith only [hk1], hk2⟩
    have hev : f0Lat =ᶠ[𝓝 z₀] fun z => ∑ n ∈ Finset.Icc (k - 2) (k + 2), f0Term n z :=
      Filter.eventually_of_mem (hopen.mem_nhds hmem) fun z hz => f0Lat_eq_finset_sum hz.1.le hz.2.le
    have hsum_cd : ContDiff ℝ smTop (fun z => ∑ n ∈ Finset.Icc (k - 2) (k + 2), f0Term n z) :=
      ContDiff.sum fun n _ => contDiff_f0Term n
    exact hsum_cd.contDiffAt.congr_of_eventuallyEq hev

lemma f0Lat_period_im (z : ℂ) : f0Lat (z + Complex.I) = f0Lat z := by
  dsimp [f0Lat]
  congr 1; ext n; dsimp [f0Term]
  simp only [add_zero]
  congr 1
  have hrew : 2 * Real.pi * Complex.I * (n : ℂ) * ((z.im + 1 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (n : ℂ) * (z.im : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hrew, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma f0Lat_period_re (z : ℂ) :
    f0Lat (z + 1) = Complex.exp (2 * Real.pi * Complex.I * (z.im : ℂ)) * f0Lat z := by
  dsimp [f0Lat]
  rw [← tsum_mul_left]
  have heq : (fun n : ℤ => f0Term n (z + 1)) =
      fun n : ℤ => Complex.exp (2 * Real.pi * Complex.I * (z.im : ℂ)) * f0Term (n - 1) z := by
    ext n; dsimp [f0Term]
    simp only [add_zero, Int.cast_sub, Int.cast_one]
    have h1 : z.re + 1 - (n : ℝ) = z.re - ((n : ℝ) - 1) := by ring
    have h2 : 2 * Real.pi * Complex.I * (n : ℂ) * (z.im : ℂ) =
        2 * Real.pi * Complex.I * (z.im : ℂ) + 2 * Real.pi * Complex.I * ((n : ℂ) - 1) * (z.im : ℂ) := by ring
    rw [h1, h2, Complex.exp_add]; ring
  rw [heq]
  exact (Equiv.subRight (1 : ℤ)).tsum_eq fun m =>
    Complex.exp (2 * Real.pi * Complex.I * (z.im : ℂ)) * f0Term m z

lemma f0Lat_norm_period_re (z : ℂ) : ‖f0Lat (z + 1)‖ = ‖f0Lat z‖ := by
  rw [f0Lat_period_re, norm_mul,
      show 2 * Real.pi * Complex.I * (z.im : ℂ) = ((2 * Real.pi * z.im : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]

lemma f0Lat_norm_period_im (z : ℂ) : ‖f0Lat (z + Complex.I)‖ = ‖f0Lat z‖ := by
  rw [f0Lat_period_im]

lemma f0Lat_norm_le_two (z : ℂ) : ‖f0Lat z‖ ≤ 2 := by
  let k : ℤ := ⌊z.re⌋
  have hre : 0 ≤ z.re - (k : ℝ) ∧ z.re - (k : ℝ) ≤ 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le z.re), by linarith only [Int.lt_floor_add_one z.re]⟩
  have hshift : ∀ m : ℤ, ∀ w : ℂ, ‖f0Lat (w + (m : ℂ))‖ = ‖f0Lat w‖ := fun m => by
    induction m using Int.induction_on with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      have h1 : w + (((n : ℤ) + 1 : ℤ) : ℂ) = (w + ((n : ℤ) : ℂ)) + 1 := by push_cast; ring
      rw [h1, f0Lat_norm_period_re, ih]
    | pred n ih =>
      intro w
      have h1 : w + ((-n - 1 : ℤ) : ℂ) + 1 = w + ((-n : ℤ) : ℂ) := by push_cast; ring
      rw [← f0Lat_norm_period_re, h1, ih]
  have hrew : z = (z - (k : ℂ)) + (k : ℂ) := by ring
  rw [hrew, hshift k]
  have hz0 : 0 ≤ (z - (k : ℂ)).re := by simpa using hre.1
  have hz1 : (z - (k : ℂ)).re ≤ 1 := by simpa using hre.2
  rw [f0Lat_eq_two_terms hz0 hz1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      show 2 * Real.pi * Complex.I * ((z - (k : ℂ)).im : ℂ) =
        ((2 * Real.pi * (z - (k : ℂ)).im : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have b1 := phiBump_mem_Icc (z - (k : ℂ)).re
  have b2 := phiBump_mem_Icc (1 - (z - (k : ℂ)).re)
  rw [abs_of_nonneg b1.1, abs_of_nonneg b2.1]; linarith only [b1.2, b2.2]

/-- Explicit lower bound on `‖f0Lat z‖²` on the unit square `[0, 1] × [0, 1]`:
    `c_zero * min 1 ‖z - (1/2 + I/2)‖² ≤ ‖f0Lat z‖²` with `c_zero = exp(-16) / 64`. -/
lemma f0Lat_norm_sq_lower {z : ℂ} (hx0 : 0 ≤ z.re) (hx1 : z.re ≤ 1)
    (hy0 : 0 ≤ z.im) (hy1 : z.im ≤ 1) :
    let zc : ℂ := (1 / 2 : ℝ) + (1 / 2 : ℝ) * Complex.I
    (Real.exp (-16) / 64) * min 1 (‖z - zc‖ ^ 2) ≤ ‖f0Lat z‖ ^ 2 := by
  intro zc
  rw [f0Lat_eq_two_terms hx0 hx1]
  set α := phiBump z.re
  set β := phiBump (1 - z.re)
  have hα := phiBump_mem_Icc z.re
  have hβ := phiBump_mem_Icc (1 - z.re)
  have hid : ‖(α : ℂ) + (β : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (z.im : ℂ))‖ ^ 2 =
      (α - β) ^ 2 + 4 * α * β * Real.cos (Real.pi * z.im) ^ 2 := by
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (z.im : ℂ)) =
        (Real.cos (2 * Real.pi * z.im) : ℂ) + (Real.sin (2 * Real.pi * z.im) : ℂ) * Complex.I := by
      rw [show 2 * Real.pi * Complex.I * (z.im : ℂ) = ((2 * Real.pi * z.im : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, mul_one]
    have htrig : Real.cos (2 * Real.pi * z.im) ^ 2 + Real.sin (2 * Real.pi * z.im) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hdbl : Real.cos (2 * Real.pi * z.im) = 2 * Real.cos (Real.pi * z.im) ^ 2 - 1 := by
      rw [show 2 * Real.pi * z.im = 2 * (Real.pi * z.im) by ring, Real.cos_two_mul]
    linear_combination β ^ 2 * htrig + 2 * α * β * hdbl
  rw [hid]
  have he8_sq : Real.exp (-16) = Real.exp (-8) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  have he4_sq : Real.exp (-8) = Real.exp (-4) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  by_cases hfar : 1 / 8 ≤ |z.re - 1 / 2|
  · have hgap : Real.exp (-8) / 2 ≤ |α - β| := by
      rcases le_abs.mp hfar with hge | hle
      · have hx_ge : 5 / 8 ≤ z.re := by linarith only [hge]
        have h1x_le : 1 - z.re ≤ 3 / 8 := by linarith only [hx_ge]
        have hα_le : α ≤ ramp (1 / 4) := by
          dsimp [α]; rw [phiBump_eq_ramp_of_ge (by linarith only [hx0])]
          exact ramp_mono_le (by linarith only [hx_ge])
        have hβ_ge : ramp (3 / 4) ≤ β := by
          dsimp [β]; rw [phiBump_eq_ramp_of_ge (by linarith only [hx1])]
          exact ramp_mono_le (by linarith only [h1x_le])
        have hsub := ramp_sub_ge_of_mid (u := 1 / 4) (v := 3 / 4) le_rfl le_rfl (by norm_num)
        rw [abs_of_nonpos (by linarith only [hα_le, hβ_ge, hsub, Real.exp_pos (-8)])]
        linarith only [hα_le, hβ_ge, hsub]
      · have hx_le : z.re ≤ 3 / 8 := by linarith only [hle]
        have h1x_ge : 5 / 8 ≤ 1 - z.re := by linarith only [hx_le]
        have hα_ge : ramp (3 / 4) ≤ α := by
          dsimp [α]; rw [phiBump_eq_ramp_of_ge (by linarith only [hx0])]
          exact ramp_mono_le (by linarith only [hx_le])
        have hβ_le : β ≤ ramp (1 / 4) := by
          dsimp [β]; rw [phiBump_eq_ramp_of_ge (by linarith only [hx1])]
          exact ramp_mono_le (by linarith only [h1x_ge])
        have hsub := ramp_sub_ge_of_mid (u := 1 / 4) (v := 3 / 4) le_rfl le_rfl (by norm_num)
        rw [abs_of_nonneg (by linarith only [hα_ge, hβ_le, hsub, Real.exp_pos (-8)])]
        linarith only [hα_ge, hβ_le, hsub]
    have hsq : Real.exp (-16) / 4 ≤ (α - β) ^ 2 := by
      rw [← sq_abs]
      have := pow_le_pow_left₀ (by positivity) hgap 2
      nlinarith only [this, he8_sq]
    have hmin : min 1 (‖z - zc‖ ^ 2) ≤ 1 := min_le_left _ _
    have hnn : 0 ≤ 4 * α * β * Real.cos (Real.pi * z.im) ^ 2 := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα.1) hβ.1) (sq_nonneg _)
    nlinarith only [hsq, hmin, hnn, Real.exp_pos (-16)]
  · push Not at hfar
    have hxb := abs_lt.mp hfar
    have hα_eq : α = ramp (2 * (3 / 4 - z.re)) := phiBump_eq_ramp_of_ge (by linarith only [hx0])
    have hβ_eq : β = ramp (2 * (3 / 4 - (1 - z.re))) := phiBump_eq_ramp_of_ge (by linarith only [hx1])
    have hu_mid : 1 / 4 ≤ 2 * (3 / 4 - z.re) ∧ 2 * (3 / 4 - z.re) ≤ 3 / 4 :=
      ⟨by linarith only [hxb.2], by linarith only [hxb.1]⟩
    have hv_mid : 1 / 4 ≤ 2 * (3 / 4 - (1 - z.re)) ∧ 2 * (3 / 4 - (1 - z.re)) ≤ 3 / 4 :=
      ⟨by linarith only [hxb.1], by linarith only [hxb.2]⟩
    have hα_lo : Real.exp (-4) / 2 ≤ α :=
      ramp_pos_at_quarter.trans (by rw [hα_eq]; exact ramp_mono_le hu_mid.1)
    have hβ_lo : Real.exp (-4) / 2 ≤ β :=
      ramp_pos_at_quarter.trans (by rw [hβ_eq]; exact ramp_mono_le hv_mid.1)
    have hre_gap : 4 * Real.exp (-8) * |z.re - 1 / 2| ≤ |α - β| := by
      rw [hα_eq, hβ_eq]
      by_cases hle : z.re ≤ 1 / 2
      · have hsub := ramp_sub_ge_of_mid hv_mid.1 hu_mid.2 (by linarith only [hle])
        rw [abs_of_nonpos (by linarith only [hle]), abs_of_nonneg (by
          have : 0 ≤ Real.exp (-8) * (2 * (3 / 4 - z.re) - 2 * (3 / 4 - (1 - z.re))) := by
            refine mul_nonneg (Real.exp_pos _).le (by linarith only [hle])
          linarith only [hsub, this])]
        linarith only [hsub]
      · have hgt : 1 / 2 < z.re := not_le.mp hle
        have hsub := ramp_sub_ge_of_mid hu_mid.1 hv_mid.2 (by linarith only [hgt])
        rw [abs_of_pos (by linarith only [hgt]), abs_of_nonpos (by
          have : 0 ≤ Real.exp (-8) * (2 * (3 / 4 - (1 - z.re)) - 2 * (3 / 4 - z.re)) := by
            refine mul_nonneg (Real.exp_pos _).le (by linarith only [hgt])
          linarith only [hsub, this])]
        linarith only [hsub]
    have hre_sq : 16 * Real.exp (-16) * (z.re - 1 / 2) ^ 2 ≤ (α - β) ^ 2 := by
      rw [← sq_abs (α - β)]
      have h1 := pow_le_pow_left₀ (by positivity) hre_gap 2
      rw [mul_pow, mul_pow, sq_abs] at h1
      nlinarith only [h1, he8_sq]
    have hcos_ge : 2 * |z.im - 1 / 2| ≤ |Real.cos (Real.pi * z.im)| := by
      have hrew : Real.cos (Real.pi * z.im) = -Real.sin (Real.pi * (z.im - 1 / 2)) := by
        rw [show Real.pi * (z.im - 1 / 2) = Real.pi * z.im - Real.pi / 2 by ring,
            Real.sin_sub_pi_div_two]; ring
      rw [hrew, abs_neg]
      have harg : |Real.pi * (z.im - 1 / 2)| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        have : |z.im - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hy0], by linarith only [hy1]⟩
        nlinarith only [this, Real.pi_pos]
      have hsin := Real.mul_abs_le_abs_sin (x := Real.pi * (z.im - 1 / 2)) harg
      rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
      have hsimp : (2 / Real.pi) * (Real.pi * |z.im - 1 / 2|) = 2 * |z.im - 1 / 2| := by
        field_simp [Real.pi_pos.ne']
      linarith only [hsin, hsimp]
    have him_sq : 4 * Real.exp (-8) * (z.im - 1 / 2) ^ 2 ≤ 4 * α * β * Real.cos (Real.pi * z.im) ^ 2 := by
      have hcs : 4 * (z.im - 1 / 2) ^ 2 ≤ Real.cos (Real.pi * z.im) ^ 2 := by
        rw [← sq_abs (Real.cos _)]
        have h1 := pow_le_pow_left₀ (by positivity) hcos_ge 2
        rw [mul_pow, sq_abs] at h1; nlinarith only [h1]
      have hprod : Real.exp (-8) / 4 ≤ α * β := by
        have h1 := mul_le_mul hα_lo hβ_lo (by positivity) hα.1
        nlinarith only [h1, he4_sq]
      have h4 : Real.exp (-8) ≤ 4 * α * β := by linarith only [hprod]
      nlinarith only [h4, hcs, sq_nonneg (z.im - 1 / 2), Real.exp_pos (-8)]
    have he8_ge : Real.exp (-16) ≤ Real.exp (-8) := Real.exp_le_exp.mpr (by norm_num)
    have hnorm_sq : ‖z - zc‖ ^ 2 = (z.re - 1 / 2) ^ 2 + (z.im - 1 / 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp [zc]; simp; ring
    have hmin : min 1 (‖z - zc‖ ^ 2) ≤ ‖z - zc‖ ^ 2 := min_le_right _ _
    nlinarith only [hre_sq, him_sq, he8_ge, hnorm_sq, hmin, sq_nonneg (z.re - 1 / 2), sq_nonneg (z.im - 1 / 2), Real.exp_pos (-16)]

/-- Uniform `C¹` bound on `f0Lat` on `[0, 1] × [0, 1]`. -/
lemma f0Lat_grad_bound_unit :
    ∃ C_f : ℝ, 1 ≤ C_f ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → 0 ≤ z.im → z.im ≤ 1 →
      ‖cdx f0Lat z‖ ^ 2 + ‖cdy f0Lat z‖ ^ 2 ≤ C_f ^ 2 := by
  let S : Set ℂ := {z : ℂ | z.re ∈ Set.Icc (0 : ℝ) 1 ∧ z.im ∈ Set.Icc (0 : ℝ) 1}
  have hS_cpct : IsCompact S := by
    have heq : S = Complex.equivRealProdCLM.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      ext z; constructor
      · intro hz; exact ⟨(z.re, z.im), hz, by apply Complex.ext <;> simp⟩
      · rintro ⟨⟨x, y⟩, hxy, rfl⟩; exact ⟨⟨hxy.1.1, hxy.1.2⟩, ⟨hxy.2.1, hxy.2.2⟩⟩
    rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hcont : Continuous (fun z : ℂ => ‖cdx f0Lat z‖ ^ 2 + ‖cdy f0Lat z‖ ^ 2) :=
    ((contDiff_cdx contDiff_f0Lat).continuous.norm.pow 2).add
      ((contDiff_cdy contDiff_f0Lat).continuous.norm.pow 2)
  obtain ⟨M, hM⟩ := hS_cpct.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 1 (Real.sqrt (max 0 M)), le_max_left _ _, fun z hx0 hx1 hy0 hy1 => ?_⟩
  have h1 := hM z ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  rw [Real.norm_of_nonneg (by positivity)] at h1
  have h2 : ‖cdx f0Lat z‖ ^ 2 + ‖cdy f0Lat z‖ ^ 2 ≤ max 0 M := h1.trans (le_max_right _ _)
  have h3 : max 0 M ≤ (max 1 (Real.sqrt (max 0 M))) ^ 2 := by
    calc max 0 M = Real.sqrt (max 0 M) ^ 2 := (Real.sq_sqrt (le_max_left _ _)).symm
      _ ≤ (max 1 (Real.sqrt (max 0 M))) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  exact h2.trans h3

/-- Regularized unit-cell periodic vortex map `pLatUnit Q z = f0Lat z / √(‖f0Lat z‖² + Q⁻²)`. -/
noncomputable def pLatUnit (Q : ℝ) (z : ℂ) : ℂ :=
  f0Lat z / (Real.sqrt (‖f0Lat z‖ ^ 2 + Q⁻¹ ^ 2) : ℂ)

lemma pLatUnit_den_pos {Q : ℝ} (hQ : 0 < Q) (z : ℂ) :
    0 < Real.sqrt (‖f0Lat z‖ ^ 2 + Q⁻¹ ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

lemma contDiff_pLatUnit {Q : ℝ} (hQ : 0 < Q) : ContDiff ℝ smTop (pLatUnit Q) := by
  have hnsq : ContDiff ℝ smTop (fun z : ℂ => ‖f0Lat z‖ ^ 2 + Q⁻¹ ^ 2) := by
    have heq : (fun z : ℂ => ‖f0Lat z‖ ^ 2 + Q⁻¹ ^ 2) =
        fun z => (f0Lat z).re ^ 2 + (f0Lat z).im ^ 2 + Q⁻¹ ^ 2 := funext fun z => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    exact (((Complex.reCLM.contDiff.comp contDiff_f0Lat).pow 2).add
      ((Complex.imCLM.contDiff.comp contDiff_f0Lat).pow 2)).add contDiff_const
  have hsqrt : ContDiff ℝ smTop (fun z : ℂ => Real.sqrt (‖f0Lat z‖ ^ 2 + Q⁻¹ ^ 2)) :=
    contDiff_iff_contDiffAt.mpr fun z => by
      have hpos : ‖f0Lat z‖ ^ 2 + Q⁻¹ ^ 2 ≠ 0 := (by positivity : 0 < ‖f0Lat z‖ ^ 2 + Q⁻¹ ^ 2).ne'
      have hs : ContDiffAt ℝ smTop Real.sqrt (‖f0Lat z‖ ^ 2 + Q⁻¹ ^ 2) := by
        change ContDiffAt ℝ (⊤ : ℕ∞) Real.sqrt _
        exact contDiffAt_infty.mpr fun _ => Real.contDiffAt_sqrt hpos
      exact hs.comp z hnsq.contDiffAt
  have heq : pLatUnit Q = fun z => f0Lat z * (Complex.ofRealCLM ((Real.sqrt (‖f0Lat z‖ ^ 2 + Q⁻¹ ^ 2))⁻¹)) :=
    funext fun z => by dsimp [pLatUnit]; rw [Complex.ofReal_inv, div_eq_mul_inv]
  rw [heq]
  exact contDiff_f0Lat.mul
    (Complex.ofRealCLM.contDiff.comp (hsqrt.inv fun z => (pLatUnit_den_pos hQ z).ne'))

lemma pLatUnit_norm_le_one {Q : ℝ} (hQ : 0 < Q) (z : ℂ) : ‖pLatUnit Q z‖ ≤ 1 := by
  dsimp [pLatUnit]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_le_one (pLatUnit_den_pos hQ z)]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
    (Real.sqrt_le_sqrt (by linarith only [sq_nonneg (Q⁻¹)]))

lemma pLatUnit_period_im (Q : ℝ) (z : ℂ) : pLatUnit Q (z + Complex.I) = pLatUnit Q z := by
  dsimp [pLatUnit]; rw [f0Lat_period_im]

lemma pLatUnit_period_re (Q : ℝ) (z : ℂ) :
    pLatUnit Q (z + 1) = Complex.exp (2 * Real.pi * Complex.I * (z.im : ℂ)) * pLatUnit Q z := by
  dsimp [pLatUnit]; rw [f0Lat_norm_period_re, f0Lat_period_re]; ring

/-- Directional derivative bound for `pLatUnit Q` along any smooth curve `γ`. -/
private lemma pLatUnit_dir_le {Q : ℝ} (hQ : 0 < Q) {z : ℂ} {γ : ℝ → ℂ} {df : ℂ}
    (hfd : HasDerivAt (fun t => f0Lat (γ t)) df 0) (hγ0 : γ 0 = z) :
    ‖deriv (fun t => pLatUnit Q (γ t)) 0‖ ≤ 2 * ‖df‖ / Real.sqrt (‖f0Lat z‖ ^ 2 + Q⁻¹ ^ 2) := by
  let R : ℂ → ℝ := fun w => Real.sqrt (‖f0Lat w‖ ^ 2 + Q⁻¹ ^ 2)
  have hR_pos : ∀ w, 0 < R w := fun w => pLatUnit_den_pos hQ w
  have hre : HasDerivAt (fun t => (f0Lat (γ t)).re) df.re 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hfd
  have him : HasDerivAt (fun t => (f0Lat (γ t)).im) df.im 0 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hfd
  have hns : HasDerivAt (fun t => ‖f0Lat (γ t)‖ ^ 2 + Q⁻¹ ^ 2)
      (2 * ((f0Lat z).re * df.re + (f0Lat z).im * df.im)) 0 := by
    have heq : (fun t => ‖f0Lat (γ t)‖ ^ 2 + Q⁻¹ ^ 2) =
        fun t => (f0Lat (γ t)).re ^ 2 + (f0Lat (γ t)).im ^ 2 + Q⁻¹ ^ 2 := funext fun t => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    exact (((hre.pow 2).add (him.pow 2)).add_const _).congr_deriv (by rw [hγ0]; ring)
  have hRd : HasDerivAt (fun t => R (γ t))
      (((f0Lat z).re * df.re + (f0Lat z).im * df.im) / R z) 0 := by
    have hpos : ‖f0Lat (γ 0)‖ ^ 2 + Q⁻¹ ^ 2 ≠ 0 := (by positivity : 0 < ‖f0Lat (γ 0)‖ ^ 2 + Q⁻¹ ^ 2).ne'
    have hs := hns.sqrt hpos
    refine hs.congr_deriv ?_
    rw [hγ0]; dsimp [R]; field_simp [(hR_pos z).ne']
  have hdiv := hfd.div (hRd.ofReal_comp) (Complex.ofReal_ne_zero.mpr (by rw [hγ0]; exact (hR_pos z).ne'))
  have hdiv_d : deriv (fun t => f0Lat (γ t) / (R (γ t) : ℂ)) 0 = _ := hdiv.deriv
  change ‖deriv (fun t => f0Lat (γ t) / (R (γ t) : ℂ)) 0‖ ≤ _
  rw [hdiv_d, hγ0]
  have hcs : |(f0Lat z).re * df.re + (f0Lat z).im * df.im| ≤ ‖f0Lat z‖ * ‖df‖ := by
    have h1 : ((f0Lat z).re * df.re + (f0Lat z).im * df.im) ^ 2 ≤ ‖f0Lat z‖ ^ 2 * ‖df‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      nlinarith only [sq_nonneg ((f0Lat z).re * df.im - (f0Lat z).im * df.re)]
    have h2 : |(f0Lat z).re * df.re + (f0Lat z).im * df.im| ^ 2 ≤ (‖f0Lat z‖ * ‖df‖) ^ 2 := by
      rw [sq_abs, mul_pow]; exact h1
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h2
  have hfn_le : ‖f0Lat z‖ ≤ R z :=
    (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt (by linarith only [sq_nonneg (Q⁻¹)]))
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hR_pos z).le]
  have hnum : ‖df * (R z : ℂ) - f0Lat z * ((((f0Lat z).re * df.re + (f0Lat z).im * df.im) / R z : ℝ) : ℂ)‖ ≤
      2 * ‖df‖ * R z := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hR_pos z).le, Real.norm_eq_abs, abs_div, abs_of_pos (hR_pos z)]
    have h2 : ‖f0Lat z‖ * (|(f0Lat z).re * df.re + (f0Lat z).im * df.im| / R z) ≤ ‖df‖ * R z := by
      calc ‖f0Lat z‖ * (|(f0Lat z).re * df.re + (f0Lat z).im * df.im| / R z)
          ≤ ‖f0Lat z‖ * (‖f0Lat z‖ * ‖df‖ / R z) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcs (hR_pos z).le) (norm_nonneg _)
        _ = (‖f0Lat z‖ ^ 2 / R z) * ‖df‖ := by ring
        _ ≤ R z * ‖df‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [div_le_iff₀ (hR_pos z)]
            have := pow_le_pow_left₀ (norm_nonneg _) hfn_le 2; nlinarith only [this]
        _ = ‖df‖ * R z := mul_comm _ _
    linarith only [h2]
  rw [div_le_div_iff₀ (pow_pos (hR_pos z) 2) (hR_pos z)]
  nlinarith only [hnum, hR_pos z]

private lemma hasDerivAt_cdx {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (cdx f z) 0 := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ => z + (t : ℂ)) 0 :=
    (differentiableAt_const z).add Complex.ofRealCLM.differentiableAt
  have hcomp : DifferentiableAt ℝ (f ∘ fun t : ℝ => z + (t : ℂ)) 0 :=
    (by simpa using hf : DifferentiableAt ℝ f (z + ((0 : ℝ) : ℂ))).comp (0 : ℝ) hlin
  exact hcomp.hasDerivAt

private lemma hasDerivAt_cdy {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (cdy f z) 0 := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
    (differentiableAt_const z).add
      ((differentiableAt_const Complex.I).mul Complex.ofRealCLM.differentiableAt)
  have hcomp : DifferentiableAt ℝ (f ∘ fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
    (by simpa using hf : DifferentiableAt ℝ f (z + Complex.I * ((0 : ℝ) : ℂ))).comp (0 : ℝ) hlin
  exact hcomp.hasDerivAt

/-- Pointwise derivative bound for `pLatUnit Q` via `f / √(‖f‖² + Q⁻²)`. -/
lemma pLatUnit_grad_le {Q : ℝ} (hQ : 0 < Q) (z : ℂ) :
    ‖cdx (pLatUnit Q) z‖ ^ 2 + ‖cdy (pLatUnit Q) z‖ ^ 2 ≤
      4 * (‖cdx f0Lat z‖ ^ 2 + ‖cdy f0Lat z‖ ^ 2) / (‖f0Lat z‖ ^ 2 + Q⁻¹ ^ 2) := by
  let R := Real.sqrt (‖f0Lat z‖ ^ 2 + Q⁻¹ ^ 2)
  have hR_sq : R ^ 2 = ‖f0Lat z‖ ^ 2 + Q⁻¹ ^ 2 := Real.sq_sqrt (by positivity)
  have hdiff_f0 : DifferentiableAt ℝ f0Lat z := contDiff_f0Lat.differentiable smTop_ne_zero z
  have hdx_f0 := hasDerivAt_cdx hdiff_f0
  have hdy_f0 := hasDerivAt_cdy hdiff_f0
  have hx : ‖cdx (pLatUnit Q) z‖ ≤ 2 * ‖cdx f0Lat z‖ / R := by
    change ‖deriv (fun t : ℝ => pLatUnit Q (z + (t : ℂ))) 0‖ ≤ 2 * ‖cdx f0Lat z‖ / R
    exact pLatUnit_dir_le hQ hdx_f0 (by simp)
  have hy : ‖cdy (pLatUnit Q) z‖ ≤ 2 * ‖cdy f0Lat z‖ / R := by
    change ‖deriv (fun t : ℝ => pLatUnit Q (z + Complex.I * (t : ℂ))) 0‖ ≤ 2 * ‖cdy f0Lat z‖ / R
    exact pLatUnit_dir_le hQ hdy_f0 (by simp)
  have hx2 : ‖cdx (pLatUnit Q) z‖ ^ 2 ≤ 4 * ‖cdx f0Lat z‖ ^ 2 / R ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hx 2; rw [div_pow, mul_pow] at this; linarith only [this]
  have hy2 : ‖cdy (pLatUnit Q) z‖ ^ 2 ≤ 4 * ‖cdy f0Lat z‖ ^ 2 / R ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hy 2; rw [div_pow, mul_pow] at this; linarith only [this]
  rw [← hR_sq]; linarith only [hx2, hy2, show 4 * (‖cdx f0Lat z‖ ^ 2 + ‖cdy f0Lat z‖ ^ 2) / R ^ 2 =
    4 * ‖cdx f0Lat z‖ ^ 2 / R ^ 2 + 4 * ‖cdy f0Lat z‖ ^ 2 / R ^ 2 by ring]

/-- Landau gauge potential `aLat1 = 0`, `aLat2 = b * w.re`, with `curl = b` everywhere. -/
def aLat1 (_b : ℝ) (_w : ℂ) : ℝ := 0
def aLat2 (b : ℝ) (w : ℂ) : ℝ := b * w.re

lemma contDiff_aLat1 (b : ℝ) : ContDiff ℝ smTop (aLat1 b) := contDiff_const
lemma contDiff_aLat2 (b : ℝ) : ContDiff ℝ smTop (aLat2 b) := contDiff_const.mul Complex.reCLM.contDiff

lemma curl_aLat (b : ℝ) (w : ℂ) : dx (aLat2 b) w - dy (aLat1 b) w = b := by
  have h1 : dx (aLat2 b) w = b := by
    have h : HasDerivAt (fun t : ℝ => b * (w.re + t)) b 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add w.re).const_mul b).congr_deriv (by ring)
    dsimp [dx, aLat2]
    exact h.deriv
  have h2 : dy (aLat1 b) w = 0 := by dsimp [dy, aLat1]; exact deriv_const 0 0
  linarith only [h1, h2]

/-- Shifted magnetic-periodic vortex lattice at magnetic field `b > 0` (`s = √(2π / b)`). -/
noncomputable def pLat (Q b : ℝ) (v w : ℂ) : ℂ :=
  let s := Real.sqrt (2 * Real.pi / b)
  pLatUnit Q ((w - v) / (s : ℂ)) * Complex.exp (Complex.I * ((b * v.re * w.im : ℝ) : ℂ))

lemma contDiff_pLat {Q b : ℝ} (hQ : 0 < Q) (v : ℂ) : ContDiff ℝ smTop (pLat Q b v) :=
  ((contDiff_pLatUnit hQ).comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Complex.imCLM.contDiff))))

lemma pLat_norm_le_one {Q b : ℝ} (hQ : 0 < Q) (v w : ℂ) : ‖pLat Q b v w‖ ≤ 1 := by
  dsimp [pLat]
  rw [norm_mul,
      show Complex.I * ((b * v.re * w.im : ℝ) : ℂ) = ((b * v.re * w.im : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  exact pLatUnit_norm_le_one hQ _

/-- Covariant energy density of the unshifted periodic lattice at `(Q, b)`. -/
noncomputable def latDens (Q b : ℝ) (w : ℂ) : ℝ :=
  ‖covX (pLat Q b 0, aLat1 b, aLat2 b) w‖ ^ 2 +
  ‖covY (pLat Q b 0, aLat1 b, aLat2 b) w‖ ^ 2 +
  Q ^ 2 * (1 - ‖pLat Q b 0 w‖ ^ 2) ^ 2

lemma cont_latDens {Q b : ℝ} (hQ : 0 < Q) : Continuous (latDens Q b) := by
  have hok : okS (pLat Q b 0, aLat1 b, aLat2 b) := ⟨contDiff_pLat hQ 0, contDiff_aLat1 b, contDiff_aLat2 b⟩
  exact (((contDiff_covX hok).continuous.norm.pow 2).add ((contDiff_covY hok).continuous.norm.pow 2)).add
    (continuous_const.mul ((continuous_const.sub ((contDiff_pLat hQ 0).continuous.norm.pow 2)).pow 2))

lemma latDens_nonneg (Q b : ℝ) (w : ℂ) : 0 ≤ latDens Q b w := by
  dsimp [latDens]; positivity

/-- Shifted lattice covariant energy density equals `latDens Q b (w - v)`. -/
lemma pLat_cov_energy_shift {Q b : ℝ} (hQ : 0 < Q) (v w : ℂ) :
    ‖covX (pLat Q b v, aLat1 b, aLat2 b) w‖ ^ 2 +
    ‖covY (pLat Q b v, aLat1 b, aLat2 b) w‖ ^ 2 +
    Q ^ 2 * (1 - ‖pLat Q b v w‖ ^ 2) ^ 2 = latDens Q b (w - v) := by
  let s := Real.sqrt (2 * Real.pi / b)
  let g : ℂ → ℂ := fun z => pLatUnit Q (z / (s : ℂ))
  have hg_cd : ContDiff ℝ smTop g := (contDiff_pLatUnit hQ).comp (contDiff_id.div_const _)
  have h0_eq : pLat Q b 0 = g := funext fun z => by dsimp [pLat, g, s]; simp
  have hv_eq : ∀ z, pLat Q b v z = g (z - v) * Complex.exp (Complex.I * ((b * v.re * z.im : ℝ) : ℂ)) :=
    fun z => rfl
  have hexp_n : ‖Complex.exp (Complex.I * ((b * v.re * w.im : ℝ) : ℂ))‖ = 1 := by
    rw [show Complex.I * ((b * v.re * w.im : ℝ) : ℂ) = ((b * v.re * w.im : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
  have hnorm : ‖pLat Q b v w‖ = ‖pLat Q b 0 (w - v)‖ := by
    rw [hv_eq, h0_eq, norm_mul, hexp_n, mul_one]
  have hcx : covX (pLat Q b v, aLat1 b, aLat2 b) w =
      covX (pLat Q b 0, aLat1 b, aLat2 b) (w - v) * Complex.exp (Complex.I * ((b * v.re * w.im : ℝ) : ℂ)) := by
    dsimp [covX, aLat1]
    simp only [mul_zero, zero_mul, sub_zero]
    rw [h0_eq]
    have h1 : (fun t : ℝ => pLat Q b v (w + (t : ℂ))) =
        fun t : ℝ => g (w - v + (t : ℂ)) * Complex.exp (Complex.I * ((b * v.re * w.im : ℝ) : ℂ)) := funext fun t => by
      rw [hv_eq]; simp [add_sub_right_comm]
    rw [h1, deriv_mul_const]
    exact (hg_cd.comp (contDiff_const.add Complex.ofRealCLM.contDiff)).differentiable smTop_ne_zero 0
  have hcy : covY (pLat Q b v, aLat1 b, aLat2 b) w =
      covY (pLat Q b 0, aLat1 b, aLat2 b) (w - v) * Complex.exp (Complex.I * ((b * v.re * w.im : ℝ) : ℂ)) := by
    dsimp [covY, aLat2]
    rw [h0_eq]
    have hdg : HasDerivAt (fun t : ℝ => g (w - v + Complex.I * (t : ℂ)))
        (deriv (fun t : ℝ => g (w - v + Complex.I * (t : ℂ))) 0) 0 :=
      ((hg_cd.comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))).differentiable smTop_ne_zero 0).hasDerivAt
    have hde : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((b * v.re * (w.im + t) : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((b * v.re * w.im : ℝ) : ℂ)) * (Complex.I * ((b * v.re : ℝ) : ℂ))) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => Complex.I * ((b * v.re * (w.im + t) : ℝ) : ℂ))
          (Complex.I * ((b * v.re : ℝ) : ℂ)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => b * v.re * (w.im + t)) (b * v.re) 0 :=
          (((hasDerivAt_id (0 : ℝ)).const_add w.im).const_mul (b * v.re)).congr_deriv (by ring)
        exact h1.ofReal_comp.const_mul Complex.I
      simpa only [add_zero] using hlin.cexp
    have h1 : (fun t : ℝ => pLat Q b v (w + Complex.I * (t : ℂ))) =
        fun t : ℝ => g (w - v + Complex.I * (t : ℂ)) * Complex.exp (Complex.I * ((b * v.re * (w.im + t) : ℝ) : ℂ)) :=
      funext fun t => by rw [hv_eq]; simp [add_sub_right_comm]
    have hdm : deriv (fun t : ℝ => g (w - v + Complex.I * (t : ℂ)) *
        Complex.exp (Complex.I * ((b * v.re * (w.im + t) : ℝ) : ℂ))) 0 = _ := (hdg.mul hde).deriv
    rw [h1, hdm, hv_eq]
    simp only [Complex.ofReal_zero, mul_zero, add_zero]
    push_cast; ring
  dsimp [latDens]
  rw [hcx, hcy, hnorm, norm_mul, norm_mul, hexp_n, mul_one, mul_one]

/-- Exact `(s, s)`-periodicity of `latDens Q b` when `s = √(2π / b)` and `b > 0`. -/
lemma latDens_period {Q b : ℝ} (hQ : 0 < Q) (hb : 0 < b) (w : ℂ) :
    let s := Real.sqrt (2 * Real.pi / b)
    latDens Q b (w + (s : ℂ)) = latDens Q b w ∧
    latDens Q b (w + Complex.I * (s : ℂ)) = latDens Q b w := by
  intro s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : b * s ^ 2 = 2 * Real.pi := by
    dsimp [s]; rw [Real.sq_sqrt (by positivity)]; field_simp [hb.ne']
  have h0_eq : ∀ z, pLat Q b 0 z = pLatUnit Q (z / (s : ℂ)) := fun z => by dsimp [pLat, s]; simp
  have hg_cd : ContDiff ℝ smTop (pLat Q b 0) := contDiff_pLat hQ 0
  constructor
  · have hphase : ∀ z, pLat Q b 0 (z + (s : ℂ)) =
        Complex.exp (Complex.I * ((b * s * z.im : ℝ) : ℂ)) * pLat Q b 0 z := fun z => by
      rw [h0_eq, h0_eq, show (z + (s : ℂ)) / (s : ℂ) = z / (s : ℂ) + 1 by
        field_simp [Complex.ofReal_ne_zero.mpr hs_pos.ne'], pLatUnit_period_re]
      congr 2
      have him : (z / (s : ℂ)).im = z.im / s := by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]; ring
      rw [him]
      have hcoef : 2 * Real.pi * (z.im / s) = b * s * z.im := by
        rw [← hs_sq]; field_simp [hs_pos.ne']
      calc 2 * Real.pi * Complex.I * ((z.im / s : ℝ) : ℂ)
          = Complex.I * ((2 * Real.pi * (z.im / s) : ℝ) : ℂ) := by push_cast; ring
        _ = Complex.I * ((b * s * z.im : ℝ) : ℂ) := by rw [hcoef]
    have hexp_n : ‖Complex.exp (Complex.I * ((b * s * w.im : ℝ) : ℂ))‖ = 1 := by
      rw [show Complex.I * ((b * s * w.im : ℝ) : ℂ) = ((b * s * w.im : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I]
    have hcx : covX (pLat Q b 0, aLat1 b, aLat2 b) (w + (s : ℂ)) =
        Complex.exp (Complex.I * ((b * s * w.im : ℝ) : ℂ)) * covX (pLat Q b 0, aLat1 b, aLat2 b) w := by
      dsimp [covX, aLat1]; simp only [mul_zero, zero_mul, sub_zero]
      have h1 : (fun t : ℝ => pLat Q b 0 (w + (s : ℂ) + (t : ℂ))) =
          fun t : ℝ => Complex.exp (Complex.I * ((b * s * w.im : ℝ) : ℂ)) * pLat Q b 0 (w + (t : ℂ)) := funext fun t => by
        rw [show w + (s : ℂ) + (t : ℂ) = (w + (t : ℂ)) + (s : ℂ) by ring, hphase]; simp
      rw [h1, deriv_const_mul]
      exact (hg_cd.comp (contDiff_const.add Complex.ofRealCLM.contDiff)).differentiable smTop_ne_zero 0
    have hcy : covY (pLat Q b 0, aLat1 b, aLat2 b) (w + (s : ℂ)) =
        Complex.exp (Complex.I * ((b * s * w.im : ℝ) : ℂ)) * covY (pLat Q b 0, aLat1 b, aLat2 b) w := by
      dsimp [covY, aLat2]
      have hdg : HasDerivAt (fun t : ℝ => pLat Q b 0 (w + Complex.I * (t : ℂ)))
          (deriv (fun t : ℝ => pLat Q b 0 (w + Complex.I * (t : ℂ))) 0) 0 :=
        ((hg_cd.comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))).differentiable smTop_ne_zero 0).hasDerivAt
      have hde : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((b * s * (w.im + t) : ℝ) : ℂ)))
          (Complex.exp (Complex.I * ((b * s * w.im : ℝ) : ℂ)) * (Complex.I * ((b * s : ℝ) : ℂ))) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => Complex.I * ((b * s * (w.im + t) : ℝ) : ℂ))
            (Complex.I * ((b * s : ℝ) : ℂ)) 0 :=
          ((((hasDerivAt_id (0 : ℝ)).const_add w.im).const_mul (b * s)).congr_deriv (by ring)).ofReal_comp.const_mul Complex.I
        simpa only [add_zero] using hlin.cexp
      have h1 : (fun t : ℝ => pLat Q b 0 (w + (s : ℂ) + Complex.I * (t : ℂ))) =
          fun t : ℝ => Complex.exp (Complex.I * ((b * s * (w.im + t) : ℝ) : ℂ)) * pLat Q b 0 (w + Complex.I * (t : ℂ)) :=
        funext fun t => by
          rw [show w + (s : ℂ) + Complex.I * (t : ℂ) = (w + Complex.I * (t : ℂ)) + (s : ℂ) by ring, hphase]; simp
      have hdm : deriv (fun t : ℝ => Complex.exp (Complex.I * ((b * s * (w.im + t) : ℝ) : ℂ)) *
          pLat Q b 0 (w + Complex.I * (t : ℂ))) 0 = _ := (hde.mul hdg).deriv
      rw [h1, hdm, hphase]
      simp only [Complex.ofReal_zero, mul_zero, add_zero]
      push_cast; ring
    dsimp [latDens]
    rw [hcx, hcy, hphase, norm_mul, norm_mul, norm_mul, hexp_n, one_mul, one_mul, one_mul]
  · have hper : ∀ z, pLat Q b 0 (z + Complex.I * (s : ℂ)) = pLat Q b 0 z := fun z => by
      rw [h0_eq, h0_eq, show (z + Complex.I * (s : ℂ)) / (s : ℂ) = z / (s : ℂ) + Complex.I by
        field_simp [Complex.ofReal_ne_zero.mpr hs_pos.ne'], pLatUnit_period_im]
    have hcx : covX (pLat Q b 0, aLat1 b, aLat2 b) (w + Complex.I * (s : ℂ)) =
        covX (pLat Q b 0, aLat1 b, aLat2 b) w := by
      dsimp [covX, aLat1]
      have h1 : (fun t : ℝ => pLat Q b 0 (w + Complex.I * (s : ℂ) + (t : ℂ))) =
          fun t : ℝ => pLat Q b 0 (w + (t : ℂ)) := funext fun t => by
        rw [show w + Complex.I * (s : ℂ) + (t : ℂ) = (w + (t : ℂ)) + Complex.I * (s : ℂ) by ring, hper]
      rw [h1, hper]
    have hcy : covY (pLat Q b 0, aLat1 b, aLat2 b) (w + Complex.I * (s : ℂ)) =
        covY (pLat Q b 0, aLat1 b, aLat2 b) w := by
      dsimp [covY, aLat2]
      have h1 : (fun t : ℝ => pLat Q b 0 (w + Complex.I * (s : ℂ) + Complex.I * (t : ℂ))) =
          fun t : ℝ => pLat Q b 0 (w + Complex.I * (t : ℂ)) := funext fun t => by
        rw [show w + Complex.I * (s : ℂ) + Complex.I * (t : ℂ) = (w + Complex.I * (t : ℂ)) + Complex.I * (s : ℂ) by ring, hper]
      rw [h1, hper]; simp
    dsimp [latDens]; rw [hcx, hcy, hper]

/-- Radial integral of `1 / (c * min 1 r² + Q⁻²)` over `closedBall 0 1` is `≤ C * log Q`. -/
private lemma integral_inv_core_le {Q c : ℝ} (hQ : 4 ≤ Q) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∫ w in Metric.closedBall (0 : ℂ) 1, (c * ‖w‖ ^ 2 + Q⁻¹ ^ 2)⁻¹ ≤
      (4 * Real.pi / c) * Real.log Q := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hcont : Continuous (fun w : ℂ => (c * ‖w‖ ^ 2 + Q⁻¹ ^ 2)⁻¹) :=
    ((continuous_const.mul (continuous_norm.pow 2)).add continuous_const).inv₀
      (fun w => (by positivity : 0 < c * ‖w‖ ^ 2 + Q⁻¹ ^ 2).ne')
  rw [mq3_polar_ball zero_le_one hcont]
  have hsimp : (fun ρ : ℝ => ρ * ∫ θ in (-Real.pi)..Real.pi,
      (c * ‖Complex.polarCoord.symm (ρ, θ)‖ ^ 2 + Q⁻¹ ^ 2)⁻¹) =
      fun ρ => (2 * Real.pi) * (ρ / (c * ρ ^ 2 + Q⁻¹ ^ 2)) := funext fun ρ => by
    have hθ : (fun θ : ℝ => (c * ‖Complex.polarCoord.symm (ρ, θ)‖ ^ 2 + Q⁻¹ ^ 2)⁻¹) =
        fun _ => (c * ρ ^ 2 + Q⁻¹ ^ 2)⁻¹ := funext fun θ => by
      simp [Complex.polarCoord_symm_apply, sq_abs]
    rw [hθ, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hsimp, intervalIntegral.integral_const_mul]
  have hftc : ∫ ρ in (0 : ℝ)..1, ρ / (c * ρ ^ 2 + Q⁻¹ ^ 2) =
      (1 / (2 * c)) * (Real.log (c + Q⁻¹ ^ 2) - Real.log (Q⁻¹ ^ 2)) := by
    have hF : ∀ ρ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun r : ℝ => (1 / (2 * c)) * Real.log (c * r ^ 2 + Q⁻¹ ^ 2))
        (ρ / (c * ρ ^ 2 + Q⁻¹ ^ 2)) ρ := fun ρ _ => by
      have h1 : HasDerivAt (fun r : ℝ => c * r ^ 2 + Q⁻¹ ^ 2) (2 * c * ρ) ρ := by
        have := ((hasDerivAt_pow 2 ρ).const_mul c).add_const (Q⁻¹ ^ 2)
        exact this.congr_deriv (by ring)
      have hpos : c * ρ ^ 2 + Q⁻¹ ^ 2 ≠ 0 := (by positivity : 0 < c * ρ ^ 2 + Q⁻¹ ^ 2).ne'
      exact (h1.log hpos).const_mul (1 / (2 * c)) |>.congr_deriv (by field_simp [hc.ne', hpos])
    have hI : IntervalIntegrable (fun ρ : ℝ => ρ / (c * ρ ^ 2 + Q⁻¹ ^ 2)) volume 0 1 :=
      (continuous_id.div ((continuous_const.mul (continuous_id.pow 2)).add continuous_const)
        fun r => (by positivity : 0 < c * r ^ 2 + Q⁻¹ ^ 2).ne').intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hI]
    simp; ring
  rw [hftc]
  have hlog : Real.log (c + Q⁻¹ ^ 2) - Real.log (Q⁻¹ ^ 2) ≤ 4 * Real.log Q := by
    have h1 : c + Q⁻¹ ^ 2 ≤ 2 := by
      have : Q⁻¹ ^ 2 ≤ 1 := by
        have : Q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hQ])
        nlinarith only [this, inv_nonneg.mpr hQ_pos.le]
      linarith only [hc1, this]
    have h2 : Real.log (c + Q⁻¹ ^ 2) ≤ Real.log 2 := Real.log_le_log (by positivity) h1
    have h3 : Real.log (Q⁻¹ ^ 2) = -2 * Real.log Q := by
      rw [Real.log_pow, Real.log_inv]; ring
    have h4 : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) (by linarith only [hQ])
    have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg (by linarith only [hQ])
    linarith only [h2, h3, h4, hlogQ_nn]
  have hcoef : 2 * Real.pi * (1 / (2 * c) * (Real.log (c + Q⁻¹ ^ 2) - Real.log (Q⁻¹ ^ 2))) =
      (Real.pi / c) * (Real.log (c + Q⁻¹ ^ 2) - Real.log (Q⁻¹ ^ 2)) := by field_simp [hc.ne']
  rw [hcoef]
  have := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ Real.pi / c)
  linarith only [this, show Real.pi / c * (4 * Real.log Q) = 4 * Real.pi / c * Real.log Q by ring]

/-- Radial integral of `Q⁻² / (c * r² + Q⁻²)²` over `closedBall 0 1` is `≤ π / c`. -/
private lemma integral_pot_core_le {Q c : ℝ} (hQ : 0 < Q) (hc : 0 < c) :
    ∫ w in Metric.closedBall (0 : ℂ) 1, Q⁻¹ ^ 2 / (c * ‖w‖ ^ 2 + Q⁻¹ ^ 2) ^ 2 ≤ Real.pi / c := by
  have hcont : Continuous (fun w : ℂ => Q⁻¹ ^ 2 / (c * ‖w‖ ^ 2 + Q⁻¹ ^ 2) ^ 2) :=
    continuous_const.div (((continuous_const.mul (continuous_norm.pow 2)).add continuous_const).pow 2)
      fun w => (pow_pos (by positivity : 0 < c * ‖w‖ ^ 2 + Q⁻¹ ^ 2) 2).ne'
  rw [mq3_polar_ball zero_le_one hcont]
  have hsimp : (fun ρ : ℝ => ρ * ∫ θ in (-Real.pi)..Real.pi,
      Q⁻¹ ^ 2 / (c * ‖Complex.polarCoord.symm (ρ, θ)‖ ^ 2 + Q⁻¹ ^ 2) ^ 2) =
      fun ρ => (2 * Real.pi * Q⁻¹ ^ 2) * (ρ / (c * ρ ^ 2 + Q⁻¹ ^ 2) ^ 2) := funext fun ρ => by
    have hθ : (fun θ : ℝ => Q⁻¹ ^ 2 / (c * ‖Complex.polarCoord.symm (ρ, θ)‖ ^ 2 + Q⁻¹ ^ 2) ^ 2) =
        fun _ => Q⁻¹ ^ 2 / (c * ρ ^ 2 + Q⁻¹ ^ 2) ^ 2 := funext fun θ => by
      simp [Complex.polarCoord_symm_apply, sq_abs]
    rw [hθ, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hsimp, intervalIntegral.integral_const_mul]
  have hftc : ∫ ρ in (0 : ℝ)..1, ρ / (c * ρ ^ 2 + Q⁻¹ ^ 2) ^ 2 =
      (1 / (2 * c)) * ((Q⁻¹ ^ 2)⁻¹ - (c + Q⁻¹ ^ 2)⁻¹) := by
    have hF : ∀ ρ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun r : ℝ => -(1 / (2 * c)) * (c * r ^ 2 + Q⁻¹ ^ 2)⁻¹)
        (ρ / (c * ρ ^ 2 + Q⁻¹ ^ 2) ^ 2) ρ := fun ρ _ => by
      have h1 : HasDerivAt (fun r : ℝ => c * r ^ 2 + Q⁻¹ ^ 2) (2 * c * ρ) ρ :=
        (((hasDerivAt_pow 2 ρ).const_mul c).add_const (Q⁻¹ ^ 2)).congr_deriv (by ring)
      have hpos : c * ρ ^ 2 + Q⁻¹ ^ 2 ≠ 0 := (by positivity : 0 < c * ρ ^ 2 + Q⁻¹ ^ 2).ne'
      exact ((h1.inv hpos).const_mul (-(1 / (2 * c)))).congr_deriv (by field_simp [hc.ne', hpos])
    have hI : IntervalIntegrable (fun ρ : ℝ => ρ / (c * ρ ^ 2 + Q⁻¹ ^ 2) ^ 2) volume 0 1 :=
      (continuous_id.div (((continuous_const.mul (continuous_id.pow 2)).add continuous_const).pow 2)
        fun r => (pow_pos (by positivity : 0 < c * r ^ 2 + Q⁻¹ ^ 2) 2).ne').intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hI]
    simp; ring
  rw [hftc]
  have hpos2 : 0 ≤ (c + Q⁻¹ ^ 2)⁻¹ := by positivity
  have h1 : (Q⁻¹ ^ 2)⁻¹ - (c + Q⁻¹ ^ 2)⁻¹ ≤ (Q⁻¹ ^ 2)⁻¹ := by linarith only [hpos2]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.pi * Q⁻¹ ^ 2 * (1 / (2 * c)))
  have h3 : 2 * Real.pi * Q⁻¹ ^ 2 * (1 / (2 * c)) * (Q⁻¹ ^ 2)⁻¹ = Real.pi / c := by
    field_simp [hc.ne', hQ.ne']
  linarith only [h2, h3, show 2 * Real.pi * Q⁻¹ ^ 2 * (1 / (2 * c) * ((Q⁻¹ ^ 2)⁻¹ - (c + Q⁻¹ ^ 2)⁻¹)) =
    2 * Real.pi * Q⁻¹ ^ 2 * (1 / (2 * c)) * ((Q⁻¹ ^ 2)⁻¹ - (c + Q⁻¹ ^ 2)⁻¹) by ring]

/-- Single-cell energy bound for `latDens Q b` on `[0, s] × [0, s]` (`1/2 ≤ b ≤ 2`, `4 ≤ Q`). -/
lemma latDens_cell_integral_le :
    ∃ C_cell : ℝ, 0 < C_cell ∧ ∀ {Q b : ℝ}, 4 ≤ Q → 1 / 2 ≤ b → b ≤ 2 →
      let s := Real.sqrt (2 * Real.pi / b)
      let cell : Set ℂ := {w : ℂ | w.re ∈ Set.Icc (0 : ℝ) s ∧ w.im ∈ Set.Icc (0 : ℝ) s}
      ∫ w in cell, latDens Q b w ≤ C_cell * Real.log Q := by
  obtain ⟨C_f, hCf1, hCf⟩ := f0Lat_grad_bound_unit
  let c0 : ℝ := Real.exp (-16) / 64
  have hc0_pos : 0 < c0 := by dsimp [c0]; positivity
  have hc0_le1 : c0 ≤ 1 := by
    have : Real.exp (-16) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    dsimp [c0]; linarith only [this]
  let C_cell : ℝ := 32 * C_f ^ 2 * (4 * Real.pi / c0 + 1 / c0) + 128 * Real.pi +
      16 * Real.pi * (Real.pi / c0 + 1 / c0 ^ 2)
  refine ⟨C_cell, by positivity, fun {Q b} hQ hb1 hb2 => ?_⟩
  intro s cell
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hb_pos : 0 < b := by linarith only [hb1]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * Real.pi / b := Real.sq_sqrt (by positivity)
  have hs_sq_le : s ^ 2 ≤ 4 * Real.pi := by rw [hs_sq, div_le_iff₀ hb_pos]; nlinarith only [hb1, Real.pi_pos]
  have hs_sq_ge : Real.pi ≤ s ^ 2 := by rw [hs_sq, le_div_iff₀ hb_pos]; nlinarith only [hb2, Real.pi_pos]
  have hlog_ge1 : 1 ≤ Real.log Q := by
    have : Real.exp 1 ≤ 4 := by
      have := Real.exp_one_lt_d9; linarith only [this]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (this.trans hQ)
  -- Rescale `w = s * z` from unit square `unitSq = [0,1]×[0,1]` to `cell = [0,s]×[0,s]`.
  let unitSq : Set ℂ := {z : ℂ | z.re ∈ Set.Icc (0 : ℝ) 1 ∧ z.im ∈ Set.Icc (0 : ℝ) 1}
  have hcell_m : MeasurableSet cell :=
    (isClosed_Icc.preimage Complex.continuous_re).measurableSet.inter
      (isClosed_Icc.preimage Complex.continuous_im).measurableSet
  have hunit_m : MeasurableSet unitSq :=
    (isClosed_Icc.preimage Complex.continuous_re).measurableSet.inter
      (isClosed_Icc.preimage Complex.continuous_im).measurableSet
  have hsc : ∫ w in cell, latDens Q b w = s ^ 2 * ∫ z in unitSq, latDens Q b ((s : ℂ) * z) := by
    rw [← integral_indicator hcell_m, ← integral_indicator hunit_m]
    have hsm := MeasureTheory.Measure.integral_comp_smul volume (cell.indicator (latDens Q b)) s
    rw [Complex.finrank_real_complex, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs_pos))] at hsm
    have hmul : ∫ y : ℂ, cell.indicator (latDens Q b) y =
        s ^ 2 * ∫ z : ℂ, cell.indicator (latDens Q b) (s • z) := by
      have := congrArg (fun x => s ^ 2 * x) hsm
      rw [smul_eq_mul, ← mul_assoc, show s ^ 2 * (s ^ 2)⁻¹ = 1 by field_simp [hs_pos.ne'], one_mul] at this
      exact this.symm
    rw [hmul]; congr 2; ext z
    have hmem : s • z ∈ cell ↔ z ∈ unitSq := by
      simp only [cell, unitSq, Set.mem_ofPred_eq, Set.mem_Icc, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      constructor
      · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
        exact ⟨⟨nonneg_of_mul_nonneg_right a1 hs_pos, (mul_le_iff_le_one_right hs_pos).mp a2⟩,
               ⟨nonneg_of_mul_nonneg_right b1 hs_pos, (mul_le_iff_le_one_right hs_pos).mp b2⟩⟩
      · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
        exact ⟨⟨mul_nonneg hs_pos.le a1, mul_le_of_le_one_right hs_pos.le a2⟩,
               ⟨mul_nonneg hs_pos.le b1, mul_le_of_le_one_right hs_pos.le b2⟩⟩
    by_cases hz : z ∈ unitSq
    · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz, Complex.real_smul]
    · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]
  rw [hsc]
  -- Pointwise bound on `latDens Q b (s * z)` for `z ∈ unitSq`.
  let zc : ℂ := (1 / 2 : ℝ) + (1 / 2 : ℝ) * Complex.I
  have hpt : ∀ z ∈ unitSq,
      s ^ 2 * latDens Q b ((s : ℂ) * z) ≤
        8 * C_f ^ 2 * (c0 * min 1 (‖z - zc‖ ^ 2) + Q⁻¹ ^ 2)⁻¹ +
        32 * Real.pi +
        4 * Real.pi * (Q⁻¹ ^ 2 / (c0 * min 1 (‖z - zc‖ ^ 2) + Q⁻¹ ^ 2) ^ 2) := fun z hz => by
    have h0_eq : ∀ w, pLat Q b 0 w = pLatUnit Q (w / (s : ℂ)) := fun w => by dsimp [pLat, s]; simp
    have hcdx_eq : cdx (pLat Q b 0) ((s : ℂ) * z) = cdx (pLatUnit Q) z / (s : ℂ) := by
      have h1 : HasDerivAt (fun t : ℝ => ((s : ℂ) * z + (t : ℂ)) / (s : ℂ)) (1 / (s : ℂ)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => z + ((t / s : ℝ) : ℂ)) (1 / (s : ℂ)) 0 := by
          have hd : HasDerivAt (fun t : ℝ => t / s) (1 / s) 0 := (hasDerivAt_id (0 : ℝ)).div_const s
          simpa [Complex.ofReal_div] using hd.ofReal_comp.const_add z
        refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs_pos.ne']
      have h2 : HasFDerivAt (pLatUnit Q) (fderiv ℝ (pLatUnit Q) z) (((s : ℂ) * z + ((0 : ℝ) : ℂ)) / (s : ℂ)) := by
        rw [Complex.ofReal_zero, add_zero, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hs_pos.ne')]
        exact ((contDiff_pLatUnit hQ_pos).differentiable smTop_ne_zero z).hasFDerivAt
      have hc := (h2.comp_hasDerivAt (0 : ℝ) h1).deriv
      change cdx (pLat Q b 0) ((s : ℂ) * z) = _
      have hfun : (fun t : ℝ => pLat Q b 0 ((s : ℂ) * z + (t : ℂ))) =
          pLatUnit Q ∘ fun t : ℝ => ((s : ℂ) * z + (t : ℂ)) / (s : ℂ) := funext fun t => h0_eq _
      rw [cdx, hfun, hc]
      have hsm : (1 : ℂ) / (s : ℂ) = s⁻¹ • (1 : ℂ) := by rw [Complex.real_smul, one_div, Complex.ofReal_inv, mul_one]
      rw [hsm, map_smul, ← deriv_x_eq_fderiv ((contDiff_pLatUnit hQ_pos).differentiable smTop_ne_zero z),
          Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]; rfl
    have hcdy_eq : cdy (pLat Q b 0) ((s : ℂ) * z) = cdy (pLatUnit Q) z / (s : ℂ) := by
      have h1 : HasDerivAt (fun t : ℝ => ((s : ℂ) * z + Complex.I * (t : ℂ)) / (s : ℂ)) (Complex.I / (s : ℂ)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => z + Complex.I * ((t / s : ℝ) : ℂ)) (Complex.I / (s : ℂ)) 0 := by
          have hd : HasDerivAt (fun t : ℝ => t / s) (1 / s) 0 := (hasDerivAt_id (0 : ℝ)).div_const s
          simpa [Complex.ofReal_div, div_eq_mul_inv] using (hd.ofReal_comp.const_mul Complex.I).const_add z
        refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs_pos.ne']
      have h2 : HasFDerivAt (pLatUnit Q) (fderiv ℝ (pLatUnit Q) z) (((s : ℂ) * z + Complex.I * ((0 : ℝ) : ℂ)) / (s : ℂ)) := by
        rw [Complex.ofReal_zero, mul_zero, add_zero, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hs_pos.ne')]
        exact ((contDiff_pLatUnit hQ_pos).differentiable smTop_ne_zero z).hasFDerivAt
      have hc := (h2.comp_hasDerivAt (0 : ℝ) h1).deriv
      change cdy (pLat Q b 0) ((s : ℂ) * z) = _
      have hfun : (fun t : ℝ => pLat Q b 0 ((s : ℂ) * z + Complex.I * (t : ℂ))) =
          pLatUnit Q ∘ fun t : ℝ => ((s : ℂ) * z + Complex.I * (t : ℂ)) / (s : ℂ) := funext fun t => h0_eq _
      rw [cdy, hfun, hc]
      have hsm : Complex.I / (s : ℂ) = s⁻¹ • Complex.I := by rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
      rw [hsm, map_smul, ← deriv_y_eq_fderiv ((contDiff_pLatUnit hQ_pos).differentiable smTop_ne_zero z),
          Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]; rfl
    have hcovx : ‖covX (pLat Q b 0, aLat1 b, aLat2 b) ((s : ℂ) * z)‖ ^ 2 =
        ‖cdx (pLatUnit Q) z‖ ^ 2 / s ^ 2 := by
      change ‖cdx (pLat Q b 0) ((s : ℂ) * z) - Complex.I * (aLat1 b ((s : ℂ) * z) : ℂ) * pLat Q b 0 ((s : ℂ) * z)‖ ^ 2 = _
      rw [aLat1, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, hcdx_eq, norm_div, div_pow,
          Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have hcovy : ‖covY (pLat Q b 0, aLat1 b, aLat2 b) ((s : ℂ) * z)‖ ^ 2 ≤
        2 * (‖cdy (pLatUnit Q) z‖ ^ 2 / s ^ 2) + 2 * (b * s) ^ 2 := by
      change ‖cdy (pLat Q b 0) ((s : ℂ) * z) - Complex.I * (aLat2 b ((s : ℂ) * z) : ℂ) * pLat Q b 0 ((s : ℂ) * z)‖ ^ 2 ≤ _
      have htri : ‖cdy (pLat Q b 0) ((s : ℂ) * z) - Complex.I * (aLat2 b ((s : ℂ) * z) : ℂ) * pLat Q b 0 ((s : ℂ) * z)‖ ≤
          ‖cdy (pLatUnit Q) z‖ / s + b * s := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [hcdy_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have ha2 : |aLat2 b ((s : ℂ) * z)| ≤ b * s := by
            dsimp [aLat2]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            rw [abs_of_nonneg (mul_nonneg hb_pos.le (mul_nonneg hs_pos.le hz.1.1))]
            have h1 : s * z.re ≤ s := mul_le_of_le_one_right hs_pos.le hz.1.2
            exact mul_le_mul_of_nonneg_left h1 hb_pos.le
          exact (mul_le_of_le_one_right (abs_nonneg _) (pLat_norm_le_one hQ_pos 0 _)).trans ha2
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [hsq, sq_nonneg (‖cdy (pLatUnit Q) z‖ / s - b * s), div_pow ‖cdy (pLatUnit Q) z‖ s 2]
    have hpot_eq : 1 - ‖pLat Q b 0 ((s : ℂ) * z)‖ ^ 2 = Q⁻¹ ^ 2 / (‖f0Lat z‖ ^ 2 + Q⁻¹ ^ 2) := by
      rw [h0_eq, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hs_pos.ne')]
      dsimp [pLatUnit]
      rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (by positivity)]
      field_simp [(by positivity : 0 < ‖f0Lat z‖ ^ 2 + Q⁻¹ ^ 2).ne']
      ring
    have hfl := f0Lat_norm_sq_lower hz.1.1 hz.1.2 hz.2.1 hz.2.2
    have hden_ge : c0 * min 1 (‖z - zc‖ ^ 2) + Q⁻¹ ^ 2 ≤ ‖f0Lat z‖ ^ 2 + Q⁻¹ ^ 2 := by
      dsimp [c0]; linarith only [hfl]
    have hden_pos : 0 < c0 * min 1 (‖z - zc‖ ^ 2) + Q⁻¹ ^ 2 := by
      have : 0 ≤ min 1 (‖z - zc‖ ^ 2) := le_min zero_le_one (sq_nonneg _)
      positivity
    have hgr := pLatUnit_grad_le hQ_pos z
    have hcf := hCf z hz.1.1 hz.1.2 hz.2.1 hz.2.2
    have hkin : s ^ 2 * (‖covX (pLat Q b 0, aLat1 b, aLat2 b) ((s : ℂ) * z)‖ ^ 2 +
        ‖covY (pLat Q b 0, aLat1 b, aLat2 b) ((s : ℂ) * z)‖ ^ 2) ≤
        8 * C_f ^ 2 * (c0 * min 1 (‖z - zc‖ ^ 2) + Q⁻¹ ^ 2)⁻¹ + 32 * Real.pi := by
      have h1 : s ^ 2 * (‖cdx (pLatUnit Q) z‖ ^ 2 / s ^ 2 + 2 * (‖cdy (pLatUnit Q) z‖ ^ 2 / s ^ 2)) ≤
          2 * (‖cdx (pLatUnit Q) z‖ ^ 2 + ‖cdy (pLatUnit Q) z‖ ^ 2) := by
        have hrew : s ^ 2 * (‖cdx (pLatUnit Q) z‖ ^ 2 / s ^ 2 + 2 * (‖cdy (pLatUnit Q) z‖ ^ 2 / s ^ 2)) =
            ‖cdx (pLatUnit Q) z‖ ^ 2 + 2 * ‖cdy (pLatUnit Q) z‖ ^ 2 := by field_simp [hs_pos.ne']
        rw [hrew]; linarith only [sq_nonneg ‖cdx (pLatUnit Q) z‖]
      have h2 : 2 * (‖cdx (pLatUnit Q) z‖ ^ 2 + ‖cdy (pLatUnit Q) z‖ ^ 2) ≤
          8 * C_f ^ 2 * (c0 * min 1 (‖z - zc‖ ^ 2) + Q⁻¹ ^ 2)⁻¹ := by
        calc 2 * (‖cdx (pLatUnit Q) z‖ ^ 2 + ‖cdy (pLatUnit Q) z‖ ^ 2)
            ≤ 2 * (4 * (‖cdx f0Lat z‖ ^ 2 + ‖cdy f0Lat z‖ ^ 2) / (‖f0Lat z‖ ^ 2 + Q⁻¹ ^ 2)) :=
              mul_le_mul_of_nonneg_left hgr (by norm_num)
          _ ≤ 2 * (4 * C_f ^ 2 / (c0 * min 1 (‖z - zc‖ ^ 2) + Q⁻¹ ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcf (by norm_num)) hden_pos hden_ge
          _ = 8 * C_f ^ 2 * (c0 * min 1 (‖z - zc‖ ^ 2) + Q⁻¹ ^ 2)⁻¹ := by ring
      have h3 : s ^ 2 * (2 * (b * s) ^ 2) ≤ 32 * Real.pi := by
        have hrew : s ^ 2 * (2 * (b * s) ^ 2) = 2 * (b * s ^ 2) ^ 2 := by ring
        rw [hrew, hs_sq, mul_div_cancel₀ _ hb_pos.ne']
        have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
        nlinarith only [hpi4, Real.pi_pos]
      nlinarith only [hcovx, hcovy, h1, h2, h3, sq_nonneg s]
    have hpot : s ^ 2 * (Q ^ 2 * (1 - ‖pLat Q b 0 ((s : ℂ) * z)‖ ^ 2) ^ 2) ≤
        4 * Real.pi * (Q⁻¹ ^ 2 / (c0 * min 1 (‖z - zc‖ ^ 2) + Q⁻¹ ^ 2) ^ 2) := by
      rw [hpot_eq, div_pow]
      have hq : Q ^ 2 * (Q⁻¹ ^ 2) ^ 2 = Q⁻¹ ^ 2 := by field_simp [hQ_pos.ne']
      have hle : Q ^ 2 * ((Q⁻¹ ^ 2) ^ 2 / (‖f0Lat z‖ ^ 2 + Q⁻¹ ^ 2) ^ 2) ≤
          Q⁻¹ ^ 2 / (c0 * min 1 (‖z - zc‖ ^ 2) + Q⁻¹ ^ 2) ^ 2 := by
        rw [← mul_div_assoc, hq]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hden_pos 2)
          (pow_le_pow_left₀ hden_pos.le hden_ge 2)
      exact mul_le_mul hs_sq_le hle (by positivity) (by positivity)
    dsimp [latDens]; linarith only [hkin, hpot]
  -- Note `unitSq ⊆ closedBall zc 1`! So `min 1 ‖z - zc‖² = ‖z - zc‖²` on `unitSq`!
  have hsub_ball : unitSq ⊆ Metric.closedBall zc 1 := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hns : ‖z - zc‖ ^ 2 = (z.re - 1 / 2) ^ 2 + (z.im - 1 / 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [zc]; simp; ring
    have hx : (z.re - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith only [hz.1.1, hz.1.2]
    have hy : (z.im - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith only [hz.2.1, hz.2.2]
    nlinarith only [hns, hx, hy, norm_nonneg (z - zc)]
  have hmin_eq : ∀ z ∈ unitSq, min 1 (‖z - zc‖ ^ 2) = ‖z - zc‖ ^ 2 := fun z hz => by
    have hb : ‖z - zc‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hsub_ball hz
    exact min_eq_right (by nlinarith only [hb, norm_nonneg (z - zc)])
  have hI_lhs : IntegrableOn (fun z => s ^ 2 * latDens Q b ((s : ℂ) * z)) unitSq := by
    have hcpct : IsCompact unitSq := by
      have heq : unitSq = Complex.equivRealProdCLM.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        ext z; constructor
        · intro hz; exact ⟨(z.re, z.im), hz, by apply Complex.ext <;> simp⟩
        · rintro ⟨⟨x, y⟩, hxy, rfl⟩; exact ⟨⟨hxy.1.1, hxy.1.2⟩, ⟨hxy.2.1, hxy.2.2⟩⟩
      rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    exact (continuous_const.mul ((cont_latDens hQ_pos).comp (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact hcpct
  let g1 : ℂ → ℝ := fun z => (c0 * ‖z - zc‖ ^ 2 + Q⁻¹ ^ 2)⁻¹
  let g2 : ℂ → ℝ := fun z => Q⁻¹ ^ 2 / (c0 * ‖z - zc‖ ^ 2 + Q⁻¹ ^ 2) ^ 2
  have hg1_c : Continuous g1 :=
    ((continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).add continuous_const).inv₀
      (fun z => (by positivity : 0 < c0 * ‖z - zc‖ ^ 2 + Q⁻¹ ^ 2).ne')
  have hg2_c : Continuous g2 :=
    continuous_const.div (((continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).add continuous_const).pow 2)
      fun z => (pow_pos (by positivity : 0 < c0 * ‖z - zc‖ ^ 2 + Q⁻¹ ^ 2) 2).ne'
  have hg1_i : IntegrableOn g1 (Metric.closedBall zc 1) := hg1_c.continuousOn.integrableOn_compact (isCompact_closedBall zc 1)
  have hg2_i : IntegrableOn g2 (Metric.closedBall zc 1) := hg2_c.continuousOn.integrableOn_compact (isCompact_closedBall zc 1)
  have hvol_u : (volume unitSq).toReal = 1 := by
    have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = unitSq := by
      ext z; rfl
    have hvol_eq : volume unitSq = volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
    rw [hvol_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    simp
  have hI_rhs : IntegrableOn (fun z => 8 * C_f ^ 2 * g1 z + 32 * Real.pi + 4 * Real.pi * g2 z) unitSq :=
    (((hg1_i.mono_set hsub_ball).const_mul _).add (integrableOn_const (by
      have hlt : volume unitSq < ⊤ := (measure_mono hsub_ball).trans_lt measure_closedBall_lt_top
      exact hlt.ne))).add ((hg2_i.mono_set hsub_ball).const_mul _)
  have hmono : ∫ z in unitSq, s ^ 2 * latDens Q b ((s : ℂ) * z) ≤
      ∫ z in unitSq, (8 * C_f ^ 2 * g1 z + 32 * Real.pi + 4 * Real.pi * g2 z) :=
    setIntegral_mono_on hI_lhs hI_rhs hunit_m fun z hz => by
      have := hpt z hz; rwa [hmin_eq z hz] at this
  rw [← integral_const_mul]
  have hsplit : ∫ z in unitSq, (8 * C_f ^ 2 * g1 z + 32 * Real.pi + 4 * Real.pi * g2 z) =
      8 * C_f ^ 2 * (∫ z in unitSq, g1 z) + 32 * Real.pi + 4 * Real.pi * (∫ z in unitSq, g2 z) := by
    have ha := (hg1_i.mono_set hsub_ball).const_mul (8 * C_f ^ 2)
    have hb := integrableOn_const (μ := volume) (s := unitSq) (C := 32 * Real.pi)
      ((measure_mono hsub_ball).trans_lt measure_closedBall_lt_top).ne
    have hc' := (hg2_i.mono_set hsub_ball).const_mul (4 * Real.pi)
    have hadd1 := integral_add (ha.add hb) hc'
    have hadd2 := integral_add ha hb
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, integral_const_mul (8 * C_f ^ 2) g1, integral_const_mul (4 * Real.pi) g2,
        setIntegral_const, smul_eq_mul, Measure.real, hvol_u, one_mul]
  have hg1_bd : ∫ z in unitSq, g1 z ≤ (4 * Real.pi / c0) * Real.log Q := by
    calc ∫ z in unitSq, g1 z
        ≤ ∫ z in Metric.closedBall zc 1, g1 z :=
          setIntegral_mono_set hg1_i (Eventually.of_forall fun _ => by dsimp [g1]; positivity)
            (Eventually.of_forall hsub_ball)
      _ = ∫ w in Metric.closedBall (0 : ℂ) 1, (c0 * ‖w‖ ^ 2 + Q⁻¹ ^ 2)⁻¹ := by
          rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall,
              ← MeasureTheory.integral_add_left_eq_self (fun z => (Metric.closedBall zc 1).indicator g1 z) zc]
          congr 1; ext w
          have hm : zc + w ∈ Metric.closedBall zc 1 ↔ w ∈ Metric.closedBall (0 : ℂ) 1 := by
            simp [Metric.mem_closedBall, dist_eq_norm]
          by_cases h : w ∈ Metric.closedBall (0 : ℂ) 1
          · rw [Set.indicator_of_mem (hm.mpr h), Set.indicator_of_mem h]; dsimp [g1]; simp
          · rw [Set.indicator_of_notMem (mt hm.mp h), Set.indicator_of_notMem h]
      _ ≤ (4 * Real.pi / c0) * Real.log Q := integral_inv_core_le hQ hc0_pos hc0_le1
  have hg2_bd : ∫ z in unitSq, g2 z ≤ Real.pi / c0 := by
    calc ∫ z in unitSq, g2 z
        ≤ ∫ z in Metric.closedBall zc 1, g2 z :=
          setIntegral_mono_set hg2_i (Eventually.of_forall fun _ => by dsimp [g2]; positivity)
            (Eventually.of_forall hsub_ball)
      _ = ∫ w in Metric.closedBall (0 : ℂ) 1, Q⁻¹ ^ 2 / (c0 * ‖w‖ ^ 2 + Q⁻¹ ^ 2) ^ 2 := by
          rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall,
              ← MeasureTheory.integral_add_left_eq_self (fun z => (Metric.closedBall zc 1).indicator g2 z) zc]
          congr 1; ext w
          have hm : zc + w ∈ Metric.closedBall zc 1 ↔ w ∈ Metric.closedBall (0 : ℂ) 1 := by
            simp [Metric.mem_closedBall, dist_eq_norm]
          by_cases h : w ∈ Metric.closedBall (0 : ℂ) 1
          · rw [Set.indicator_of_mem (hm.mpr h), Set.indicator_of_mem h]; dsimp [g2]; simp
          · rw [Set.indicator_of_notMem (mt hm.mp h), Set.indicator_of_notMem h]
      _ ≤ Real.pi / c0 := integral_pot_core_le hQ_pos hc0_pos
  rw [hsplit] at hmono
  have hfinal : 8 * C_f ^ 2 * ((4 * Real.pi / c0) * Real.log Q) + 32 * Real.pi +
      4 * Real.pi * (Real.pi / c0) ≤ C_cell * Real.log Q := by
    dsimp [C_cell]
    have h1 : 32 * Real.pi ≤ 128 * Real.pi * Real.log Q := by nlinarith only [hlog_ge1, Real.pi_pos]
    have h2 : 4 * Real.pi * (Real.pi / c0) ≤ 16 * Real.pi * (Real.pi / c0 + 1 / c0 ^ 2) * Real.log Q := by
      have h2a : 4 * Real.pi * (Real.pi / c0) ≤ 16 * Real.pi * (Real.pi / c0 + 1 / c0 ^ 2) := by
        have hpa : 0 ≤ Real.pi * (Real.pi / c0) := by positivity
        have hpb : 0 ≤ Real.pi * (1 / c0 ^ 2) := by positivity
        linarith only [hpa, hpb]
      exact h2a.trans (le_mul_of_one_le_right (by positivity) hlog_ge1)
    have h3 : 8 * C_f ^ 2 * ((4 * Real.pi / c0) * Real.log Q) ≤
        32 * C_f ^ 2 * (4 * Real.pi / c0 + 1 / c0) * Real.log Q := by
      have hpos1 : 0 ≤ C_f ^ 2 * (1 / c0) * Real.log Q := by positivity
      have hpos2 : 0 ≤ C_f ^ 2 * (4 * Real.pi / c0) * Real.log Q := by positivity
      nlinarith only [hpos1, hpos2]
    linarith only [h1, h2, h3]
  calc ∫ z in unitSq, s ^ 2 * latDens Q b ((s : ℂ) * z)
      ≤ 8 * C_f ^ 2 * (∫ z in unitSq, g1 z) + 32 * Real.pi + 4 * Real.pi * (∫ z in unitSq, g2 z) := hmono
    _ ≤ 8 * C_f ^ 2 * ((4 * Real.pi / c0) * Real.log Q) + 32 * Real.pi + 4 * Real.pi * (Real.pi / c0) := by
        have := mul_le_mul_of_nonneg_left hg1_bd (by positivity : 0 ≤ 8 * C_f ^ 2)
        have := mul_le_mul_of_nonneg_left hg2_bd (by positivity : 0 ≤ 4 * Real.pi)
        linarith only [‹8 * C_f ^ 2 * ∫ z in unitSq, g1 z ≤ _›, ‹4 * Real.pi * ∫ z in unitSq, g2 z ≤ _›]
    _ ≤ C_cell * Real.log Q := hfinal

/-- Translation invariance of cell integral for any `(s, s)`-periodic continuous function. -/
lemma integral_periodic_cell_shift {s : ℝ} (hs : 0 < s) {f : ℂ → ℝ} (hf : Continuous f)
    (hper_x : ∀ w, f (w + (s : ℂ)) = f w) (hper_y : ∀ w, f (w + Complex.I * (s : ℂ)) = f w)
    (w₀ : ℂ) :
    let cell : Set ℂ := {v : ℂ | v.re ∈ Set.Icc (0 : ℝ) s ∧ v.im ∈ Set.Icc (0 : ℝ) s}
    ∫ v in cell, f (w₀ - v) = ∫ v in cell, f v := by
  intro cell
  -- First reflect `v ↦ -v` inside the `s`-periodic square via 2D Fubini on `[0, s] × [0, s]`.
  have hconv : ∀ g : ℂ → ℝ, Continuous g →
      ∫ v in cell, g v = ∫ x in (0 : ℝ)..s, ∫ y in (0 : ℝ)..s, g ((x : ℂ) + (y : ℂ) * Complex.I) := fun g hg => by
    have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.Icc (0 : ℝ) s ×ˢ Set.Icc (0 : ℝ) s) = cell := by
      ext z; rfl
    have h1 : ∫ v in cell, g v = ∫ p in Set.Icc (0 : ℝ) s ×ˢ Set.Icc (0 : ℝ) s, g (Complex.equivRealProdCLM.symm p) := by
      rw [← hpre, ← Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
        Complex.measurableEquivRealProd.measurableEmbedding (fun p => g (Complex.equivRealProdCLM.symm p))]
      refine setIntegral_congr_fun (by
        rw [hpre]
        exact (isClosed_Icc.preimage Complex.continuous_re).measurableSet.inter
          (isClosed_Icc.preimage Complex.continuous_im).measurableSet) fun z _ => rfl
    rw [h1]
    have hI : IntegrableOn (fun p : ℝ × ℝ => g (Complex.equivRealProdCLM.symm p))
        (Set.Icc (0 : ℝ) s ×ˢ Set.Icc (0 : ℝ) s) :=
      (hg.comp Complex.equivRealProdCLM.symm.continuous).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hae : (Set.Icc (0 : ℝ) s ×ˢ Set.Icc (0 : ℝ) s : Set (ℝ × ℝ)) =ᵐ[volume]
        (Set.Ioc (0 : ℝ) s ×ˢ Set.Ioc (0 : ℝ) s) := by
      have hsub : Set.Ioc (0 : ℝ) s ×ˢ Set.Ioc (0 : ℝ) s ⊆ Set.Icc (0 : ℝ) s ×ˢ Set.Icc (0 : ℝ) s :=
        Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
      have hdiff : (Set.Icc (0 : ℝ) s ×ˢ Set.Icc (0 : ℝ) s) \ (Set.Ioc (0 : ℝ) s ×ˢ Set.Ioc (0 : ℝ) s) ⊆
          ({(0 : ℝ)} ×ˢ Set.Icc (0 : ℝ) s) ∪ (Set.Icc (0 : ℝ) s ×ˢ {(0 : ℝ)}) := by
        rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hnot⟩
        by_cases hx0 : x = 0
        · exact Or.inl ⟨hx0, hy⟩
        · by_cases hy0 : y = 0
          · exact Or.inr ⟨hx, hy0⟩
          · exact absurd ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩,
                          ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), hy.2⟩⟩ hnot
      have hnull1 : volume ({(0 : ℝ)} ×ˢ Set.Icc (0 : ℝ) s) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      have hnull2 : volume (Set.Icc (0 : ℝ) s ×ˢ {(0 : ℝ)}) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
      exact MeasureTheory.ae_eq_set.mpr
        ⟨measure_mono_null hdiff (measure_union_null hnull1 hnull2),
         by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩
    rw [setIntegral_congr_set hae, Measure.volume_eq_prod]
    have hprod : (volume.prod volume).restrict (Set.Ioc (0 : ℝ) s ×ˢ Set.Ioc (0 : ℝ) s) =
        (volume.restrict (Set.Ioc (0 : ℝ) s)).prod (volume.restrict (Set.Ioc (0 : ℝ) s)) :=
      (Measure.prod_restrict (Set.Ioc (0 : ℝ) s) (Set.Ioc (0 : ℝ) s)).symm
    change ∫ p, g (Complex.equivRealProdCLM.symm p) ∂((volume.prod volume).restrict _) = _
    rw [hprod, integral_prod _ (by rw [← hprod, ← Measure.volume_eq_prod]; exact hI.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))]
    rw [intervalIntegral.integral_of_le hs.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    rw [intervalIntegral.integral_of_le hs.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    congr 1; apply Complex.ext <;> simp
  rw [hconv (fun v => f (w₀ - v)) (hf.comp (continuous_const.sub continuous_id)), hconv f hf]
  -- 1D periodic shift + reflection helper: for `s`-periodic continuous `φ`, `∫_0^s φ (a - t) dt = ∫_0^s φ t dt`.
  have h1d : ∀ (φ : ℝ → ℝ) (a : ℝ), Continuous φ → (∀ t, φ (t + s) = φ t) →
      ∫ t in (0 : ℝ)..s, φ (a - t) = ∫ t in (0 : ℝ)..s, φ t := fun φ a _hφ hper => by
    have hrefl : ∫ t in (0 : ℝ)..s, φ (a - t) = ∫ u in (a - s)..a, φ u := by
      rw [intervalIntegral.integral_comp_sub_left φ a]; simp
    rw [hrefl]
    have hp : Function.Periodic φ s := hper
    have hper_eq := hp.intervalIntegral_add_eq (a - s) 0
    rw [show a - s + s = a by ring, zero_add] at hper_eq
    exact hper_eq
  -- Apply `h1d` to inner `y` integral, then outer `x` integral.
  have hinner : ∀ x : ℝ,
      ∫ y in (0 : ℝ)..s, f (w₀ - ((x : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y in (0 : ℝ)..s, f (((w₀.re - x : ℝ) : ℂ) + (y : ℂ) * Complex.I) := fun x => by
    have hrew : (fun y : ℝ => f (w₀ - ((x : ℂ) + (y : ℂ) * Complex.I))) =
        fun y => f (((w₀.re - x : ℝ) : ℂ) + ((w₀.im - y : ℝ) : ℂ) * Complex.I) := funext fun y => by
      congr 1; apply Complex.ext <;> simp
    rw [hrew]
    exact h1d (fun y => f (((w₀.re - x : ℝ) : ℂ) + (y : ℂ) * Complex.I)) w₀.im
      (hf.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
      fun y => by
        have : ((w₀.re - x : ℝ) : ℂ) + ((y + s : ℝ) : ℂ) * Complex.I =
            (((w₀.re - x : ℝ) : ℂ) + (y : ℂ) * Complex.I) + Complex.I * (s : ℂ) := by push_cast; ring
        rw [this, hper_y]
  simp_rw [hinner]
  have houter_c : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..s, f ((x : ℂ) + (y : ℂ) * Complex.I)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x y : ℝ) => f ((x : ℂ) + (y : ℂ) * Complex.I))
      (hf.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) 0 s
  exact h1d (fun x => ∫ y in (0 : ℝ)..s, f ((x : ℂ) + (y : ℂ) * Complex.I)) w₀.re houter_c
    fun x => by
      refine intervalIntegral.integral_congr fun y _ => ?_
      have : ((x + s : ℝ) : ℂ) + (y : ℂ) * Complex.I = ((x : ℂ) + (y : ℂ) * Complex.I) + (s : ℂ) := by
        push_cast; ring
      rw [this, hper_x]

/-- Simultaneous existence of a good lattice shift `v ∈ [0, s]²` bounding BOTH the disk energy
    on `closedBall 0 ρ` AND the boundary circle energy on `sphere 0 ρ`! -/
lemma exists_good_lattice_shift :
    ∃ C_lat : ℝ, 0 < C_lat ∧ ∀ {Q b ρ : ℝ}, 4 ≤ Q → 1 / 2 ≤ b → b ≤ 2 → 0 < ρ →
      ∃ v : ℂ,
        (∫ w in Metric.closedBall (0 : ℂ) ρ,
          ‖covX (pLat Q b v, aLat1 b, aLat2 b) w‖ ^ 2 +
          ‖covY (pLat Q b v, aLat1 b, aLat2 b) w‖ ^ 2 +
          Q ^ 2 * (1 - ‖pLat Q b v w‖ ^ 2) ^ 2) ≤ C_lat * Real.log Q * ρ ^ 2 ∧
        (∫ θ in (-Real.pi)..Real.pi,
          (‖covX (pLat Q b v, aLat1 b, aLat2 b) (Complex.polarCoord.symm (ρ, θ))‖ ^ 2 +
           ‖covY (pLat Q b v, aLat1 b, aLat2 b) (Complex.polarCoord.symm (ρ, θ))‖ ^ 2 +
           Q ^ 2 * (1 - ‖pLat Q b v (Complex.polarCoord.symm (ρ, θ))‖ ^ 2) ^ 2)) * ρ ≤
          C_lat * Real.log Q * ρ := by
  obtain ⟨C_cell, hCcell_pos, hcell_bd⟩ := latDens_cell_integral_le
  refine ⟨8 * C_cell, by positivity, fun {Q b ρ} hQ hb1 hb2 hρ => ?_⟩
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hb_pos : 0 < b := by linarith only [hb1]
  let s := Real.sqrt (2 * Real.pi / b)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * Real.pi / b := Real.sq_sqrt (by positivity)
  have hs_sq_ge : Real.pi ≤ s ^ 2 := by rw [hs_sq, le_div_iff₀ hb_pos]; nlinarith only [hb2, Real.pi_pos]
  let cell : Set ℂ := {v : ℂ | v.re ∈ Set.Icc (0 : ℝ) s ∧ v.im ∈ Set.Icc (0 : ℝ) s}
  have hcell_cpct : IsCompact cell := by
    have heq : cell = Complex.equivRealProdCLM.symm '' (Set.Icc (0 : ℝ) s ×ˢ Set.Icc (0 : ℝ) s) := by
      ext z; constructor
      · intro hz; exact ⟨(z.re, z.im), hz, by apply Complex.ext <;> simp⟩
      · rintro ⟨⟨x, y⟩, hxy, rfl⟩; exact ⟨⟨hxy.1.1, hxy.1.2⟩, ⟨hxy.2.1, hxy.2.2⟩⟩
    rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hcell_vol : (volume cell).toReal = s ^ 2 := by
    have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.Icc (0 : ℝ) s ×ˢ Set.Icc (0 : ℝ) s) = cell := by
      ext z; rfl
    have hv : volume cell = volume (Set.Icc (0 : ℝ) s ×ˢ Set.Icc (0 : ℝ) s) := by
      rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
    rw [hv, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs_pos.le]; ring
  let I_cell : ℝ := ∫ v in cell, latDens Q b v
  have hI_cell_le : I_cell ≤ C_cell * Real.log Q := hcell_bd hQ hb1 hb2
  have hI_cell_nn : 0 ≤ I_cell := setIntegral_nonneg hcell_cpct.measurableSet fun _ _ => latDens_nonneg _ _ _
  have hshift_eq : ∀ w : ℂ, ∫ v in cell, latDens Q b (w - v) = I_cell := fun w =>
    integral_periodic_cell_shift hs_pos (cont_latDens hQ_pos)
      (fun z => (latDens_period hQ_pos hb_pos z).1)
      (fun z => (latDens_period hQ_pos hb_pos z).2) w
  let F1 : ℂ → ℝ := fun v => ∫ w in Metric.closedBall (0 : ℂ) ρ, latDens Q b (w - v)
  let F2 : ℂ → ℝ := fun v => (∫ θ in (-Real.pi)..Real.pi, latDens Q b (Complex.polarCoord.symm (ρ, θ) - v)) * ρ
  have hF1_int : ∫ v in cell, F1 v = Real.pi * ρ ^ 2 * I_cell := by
    have hprod_i : Integrable (fun p : ℂ × ℂ => latDens Q b (p.2 - p.1))
        ((volume.restrict cell).prod (volume.restrict (Metric.closedBall (0 : ℂ) ρ))) := by
      rw [Measure.prod_restrict]
      exact ((cont_latDens hQ_pos).comp (continuous_snd.sub continuous_fst)).continuousOn.integrableOn_compact
        (hcell_cpct.prod (isCompact_closedBall 0 ρ))
    dsimp [F1]
    rw [integral_integral_swap hprod_i]
    simp_rw [hshift_eq]
    rw [setIntegral_const, smul_eq_mul, Measure.real, Complex.volume_closedBall,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.le, ENNReal.coe_toReal]
    change ρ ^ 2 * Real.pi * I_cell = Real.pi * ρ ^ 2 * I_cell; ring
  have hF2_int : ∫ v in cell, F2 v = 2 * Real.pi * ρ * I_cell := by
    have hpol_c : Continuous (fun θ : ℝ => Complex.polarCoord.symm (ρ, θ)) := by
      have heq : (fun θ : ℝ => Complex.polarCoord.symm (ρ, θ)) =
          fun θ => (ρ : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) :=
        funext fun θ => Complex.polarCoord_symm_apply (ρ, θ)
      rw [heq]; fun_prop
    have hprod_i : Integrable (fun p : ℂ × ℝ => latDens Q b (Complex.polarCoord.symm (ρ, p.2) - p.1))
        ((volume.restrict cell).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict]
      exact (((cont_latDens hQ_pos).comp ((hpol_c.comp continuous_snd).sub continuous_fst)).continuousOn.integrableOn_compact
        (hcell_cpct.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Subset.rfl Set.Ioc_subset_Icc_self)
    dsimp [F2]
    rw [integral_mul_const]
    have hrew : (fun v : ℂ => ∫ θ in (-Real.pi)..Real.pi, latDens Q b (Complex.polarCoord.symm (ρ, θ) - v)) =
        fun v => ∫ θ in Set.Ioc (-Real.pi) Real.pi, latDens Q b (Complex.polarCoord.symm (ρ, θ) - v) :=
      funext fun _ => intervalIntegral.integral_of_le (by linarith only [Real.pi_pos])
    rw [hrew, integral_integral_swap hprod_i]
    simp_rw [hshift_eq]
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith only [Real.pi_pos])]
    ring
  -- Average `F1 v / (ρ ^ 2) + F2 v / ρ` over `v ∈ cell`: integral is `3 π I_cell ≤ 3 s² I_cell`.
  let G : ℂ → ℝ := fun v => F1 v / ρ ^ 2 + F2 v / ρ
  have hF1_c : Continuous F1 :=
    continuous_iff_continuousAt.mpr fun v₀ => by
      obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) ρ).prod (isCompact_closedBall v₀ 1)).exists_bound_of_continuousOn
        ((cont_latDens hQ_pos).comp (continuous_fst.sub continuous_snd)).continuousOn
      exact continuousAt_of_dominated (μ := volume.restrict (Metric.closedBall (0 : ℂ) ρ)) (bound := fun _ => M)
        (Eventually.of_forall fun v => ((cont_latDens hQ_pos).comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds v₀ one_pos) fun v hv =>
          (ae_restrict_mem measurableSet_closedBall).mono fun w hw => hM (w, v) ⟨hw, Metric.ball_subset_closedBall hv⟩)
        (integrableOn_const measure_closedBall_lt_top.ne)
        (Eventually.of_forall fun w => ((cont_latDens hQ_pos).comp (continuous_const.sub continuous_id)).continuousAt)
  have hF2_c : Continuous F2 := by
    have hpol_c : Continuous (fun θ : ℝ => Complex.polarCoord.symm (ρ, θ)) := by
      have heq : (fun θ : ℝ => Complex.polarCoord.symm (ρ, θ)) =
          fun θ => (ρ : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) :=
        funext fun θ => Complex.polarCoord_symm_apply (ρ, θ)
      rw [heq]; fun_prop
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun v θ => latDens Q b (Complex.polarCoord.symm (ρ, θ) - v))
      ((cont_latDens hQ_pos).comp ((hpol_c.comp continuous_snd).sub continuous_fst)) (-Real.pi) Real.pi).mul continuous_const
  have hG_i : IntegrableOn G cell :=
    ((hF1_c.div_const _).add (hF2_c.div_const _)).continuousOn.integrableOn_compact hcell_cpct
  have hG_int : ∫ v in cell, G v = 3 * Real.pi * I_cell := by
    dsimp [G]
    rw [integral_add ((hF1_c.div_const _).continuousOn.integrableOn_compact hcell_cpct)
          ((hF2_c.div_const _).continuousOn.integrableOn_compact hcell_cpct),
        integral_div, integral_div, hF1_int, hF2_int]
    field_simp [hρ.ne']; ring
  -- Pigeonhole on `cell`: `∃ v ∈ cell, G v ≤ 8 * C_cell * log Q`!
  have hex : ∃ v ∈ cell, G v ≤ 8 * C_cell * Real.log Q := by
    by_contra hall; push Not at hall
    have hpos_v : 0 < (volume cell).toReal := by rw [hcell_vol]; positivity
    have hIc : IntegrableOn (fun _ : ℂ => 8 * C_cell * Real.log Q) cell :=
      integrableOn_const (hcell_cpct.measure_lt_top.ne)
    have hpos_d : 0 < ∫ v in cell, (G v - 8 * C_cell * Real.log Q) := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem hcell_cpct.measurableSet).mono fun v hv => (sub_pos.mpr (hall v hv)).le)
        (hG_i.sub hIc)]
      have hsub : cell ⊆ Function.support (fun v => G v - 8 * C_cell * Real.log Q) :=
        fun v hv => (sub_pos.mpr (hall v hv)).ne'
      rw [Set.inter_eq_self_of_subset_right hsub]
      by_contra h0
      have hz : volume cell = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
      rw [hz] at hpos_v; simp at hpos_v
    rw [integral_sub hG_i hIc, hG_int, setIntegral_const, smul_eq_mul, Measure.real, hcell_vol] at hpos_d
    have hle : 3 * Real.pi * I_cell ≤ s ^ 2 * (8 * C_cell * Real.log Q) := by
      have hlog_nn : 0 ≤ Real.log Q := Real.log_nonneg (by linarith only [hQ])
      calc 3 * Real.pi * I_cell
          ≤ 3 * s ^ 2 * (C_cell * Real.log Q) := by
            have := mul_le_mul hs_sq_ge hI_cell_le hI_cell_nn (by positivity)
            linarith only [this]
        _ ≤ s ^ 2 * (8 * C_cell * Real.log Q) := by
            have : 0 ≤ s ^ 2 * C_cell * Real.log Q := by positivity
            linarith only [this]
    linarith only [hpos_d, hle]
  obtain ⟨v, _, hv_bd⟩ := hex
  refine ⟨v, ?_, ?_⟩
  · have hF2_nn : 0 ≤ F2 v :=
      mul_nonneg (intervalIntegral.integral_nonneg (by linarith only [Real.pi_pos]) fun _ _ => latDens_nonneg _ _ _) hρ.le
    have h1 : F1 v / ρ ^ 2 ≤ 8 * C_cell * Real.log Q := by
      have : 0 ≤ F2 v / ρ := div_nonneg hF2_nn hρ.le
      dsimp [G] at hv_bd; linarith only [hv_bd, this]
    have h2 : F1 v ≤ 8 * C_cell * Real.log Q * ρ ^ 2 := (div_le_iff₀ (pow_pos hρ 2)).mp h1
    simpa only [F1, ← pLat_cov_energy_shift hQ_pos v] using h2
  · have hF1_nn : 0 ≤ F1 v := setIntegral_nonneg measurableSet_closedBall fun _ _ => latDens_nonneg _ _ _
    have h1 : F2 v / ρ ≤ 8 * C_cell * Real.log Q := by
      have : 0 ≤ F1 v / ρ ^ 2 := div_nonneg hF1_nn (sq_nonneg ρ)
      dsimp [G] at hv_bd; linarith only [hv_bd, this]
    have h2 : F2 v ≤ 8 * C_cell * Real.log Q * ρ := (div_le_iff₀ hρ).mp h1
    simpa only [F2, ← pLat_cov_energy_shift hQ_pos v] using h2

end GeoSampleMI1
