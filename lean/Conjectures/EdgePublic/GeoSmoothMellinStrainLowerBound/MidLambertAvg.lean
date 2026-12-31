import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.LowGaussian
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.Perturb
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.MidAux
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.MidGaussian
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.MidLambertGeom

/-!
  Intermediate Gaussian parameter bound (LB5, LB7, LB8) via exact Lambert
  equal-area distortion averaging and spherical packing.
  Follows EDGE-Public D1/paper.md section LB3.
-/

noncomputable section
namespace GeoSmoothMellin

open GeoCD MeasureTheory Set Filter Topology Real
open scoped BigOperators Classical ENNReal RealInnerProductSpace Matrix

lemma lambertAt_measurable_right (H0 : ℝ) (u : X) :
    Measurable (fun p : X => lambertAt H0 p u) := by
  have hr : Measurable (fun p : X => reflE3 p u) :=
    reflE3_measurable.comp (show Measurable (fun p : X => (p, u)) from measurable_id.prodMk measurable_const)
  have hm_re : Measurable (fun p : X => H0 * (reflE3 p u 0 / Real.sqrt ((1 + reflE3 p u 2) / 2))) :=
    measurable_const.mul (((measurable_pi_apply 0).comp hr).div
      (Real.continuous_sqrt.measurable.comp ((measurable_const.add ((measurable_pi_apply 2).comp hr)).div_const 2)))
  have hm_im : Measurable (fun p : X => H0 * (reflE3 p u 1 / Real.sqrt ((1 + reflE3 p u 2) / 2))) :=
    measurable_const.mul (((measurable_pi_apply 1).comp hr).div
      (Real.continuous_sqrt.measurable.comp ((measurable_const.add ((measurable_pi_apply 2).comp hr)).div_const 2)))
  have heq : (fun p : X => lambertAt H0 p u) = fun p : X =>
      Complex.measurableEquivRealProd.symm
        (H0 * (reflE3 p u 0 / Real.sqrt ((1 + reflE3 p u 2) / 2)),
         H0 * (reflE3 p u 1 / Real.sqrt ((1 + reflE3 p u 2) / 2))) := by
    funext p; apply Complex.ext <;> simp [lambertAt, lambertC]
  exact heq ▸ Complex.measurableEquivRealProd.symm.measurable.comp (hm_re.prodMk hm_im)

lemma lambert_pair_meas (H0 L v : ℝ) (x y : X) :
    Measurable (fun p : X =>
      bumpPhi (lambertAt H0 p x / (L : ℂ)) ^ 2 *
        Real.exp (-v * ‖lambertAt H0 p x - lambertAt H0 p y‖ ^ 2)) := by
  have hm1 := lambertAt_measurable_right H0 x
  have hm2 := lambertAt_measurable_right H0 y
  have hbm : Measurable (fun p : X => bumpPhi (lambertAt H0 p x / (L : ℂ)) ^ 2) :=
    ((bumpPhi_continuous.pow 2).measurable).comp (hm1.div_const (L : ℂ))
  have hem : Measurable (fun p : X => Real.exp (-v * ‖lambertAt H0 p x - lambertAt H0 p y‖ ^ 2)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).measurable.comp (hm1.sub hm2)
  exact hbm.mul hem

private lemma exp_taylor_half (a A : ℝ) (ha : 0 ≤ a) (hA : 1 / 2 ≤ A) :
    Real.exp (-a * A) ≤
      Real.exp (-a) * (1 - a * (A - 1)) +
        (1 / 2 : ℝ) * a ^ 2 * (A - 1) ^ 2 * Real.exp (-a / 2) := by
  let φt : ℝ → ℝ := fun u => Real.exp (-a * (1 + u * (A - 1)))
  let M2 := a ^ 2 * (A - 1) ^ 2 * Real.exp (-a / 2)
  have hφ_d1 : ∀ u : ℝ, HasDerivAt φt (-a * (A - 1) * φt u) u := fun u =>
    ((((hasDerivAt_id u).mul_const (A - 1)).const_add 1).const_mul (-a)).exp.congr_deriv
      (by simp only [φt, id_eq]; ring)
  have hφ_d2 : ∀ u : ℝ, HasDerivAt (fun u => -a * (A - 1) * φt u)
      (a ^ 2 * (A - 1) ^ 2 * φt u) u := fun u =>
    ((hφ_d1 u).const_mul (-a * (A - 1))).congr_deriv (by ring)
  have hsub_d : ∀ u : ℝ, HasDerivAt (fun u => φt u - (1 - a * (A - 1) * u) * Real.exp (-a) - M2 * u ^ 2 / 2)
      ((-a * (A - 1) * φt u + a * (A - 1) * Real.exp (-a)) - M2 * u) u := fun u =>
    (((hφ_d1 u).sub ((((hasDerivAt_id u).const_mul (a * (A - 1))).const_sub 1).mul_const (Real.exp (-a)))).sub
      ((((hasDerivAt_id u).pow 2).const_mul M2).div_const 2)).congr_deriv (by simp only [id_eq]; ring)
  have hdp_nonpos : ∀ u ∈ Icc (0 : ℝ) 1,
      (-a * (A - 1) * φt u + a * (A - 1) * Real.exp (-a)) - M2 * u ≤ 0 := by
    intro u hu
    let ψ : ℝ → ℝ := fun s => (-a * (A - 1) * φt s + a * (A - 1) * Real.exp (-a)) - M2 * s
    have hψ_d : ∀ s : ℝ, HasDerivAt ψ (a ^ 2 * (A - 1) ^ 2 * φt s - M2) s := fun s =>
      (((hφ_d2 s).add_const _).sub ((hasDerivAt_id s).const_mul M2)).congr_deriv (by ring)
    have hψ0 : ψ 0 = 0 := by simp [ψ, φt]
    have hanti : AntitoneOn ψ (Icc (0 : ℝ) 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun s _ => (hψ_d s).continuousAt.continuousWithinAt)
        (fun s _ => (hψ_d s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hψ_d s).deriv]
          have hs' := interior_subset hs
          have hle : φt s ≤ Real.exp (-a / 2) := Real.exp_le_exp.mpr (by
            have : 1 / 2 ≤ 1 + s * (A - 1) := by nlinarith only [hs'.1, hs'.2, hA]
            nlinarith only [this, ha])
          dsimp only [M2]; nlinarith only [hle, sq_nonneg (a * (A - 1))])
    rw [← hψ0]; exact hanti ⟨le_rfl, zero_le_one⟩ hu hu.1
  have hanti2 : AntitoneOn (fun u => φt u - (1 - a * (A - 1) * u) * Real.exp (-a) - M2 * u ^ 2 / 2) (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun u _ => (hsub_d u).continuousAt.continuousWithinAt)
      (fun u _ => (hsub_d u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hsub_d u).deriv]; exact hdp_nonpos u (interior_subset hu))
  have := hanti2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h0 : 1 + 0 * (A - 1) = (1 : ℝ) := by ring
  simp only [φt, h0, mul_one, mul_zero, one_pow, zero_pow two_ne_zero, zero_div, sub_zero, one_mul] at this
  rw [show 1 + (A - 1) = A by ring] at this
  dsimp only [M2] at this; linarith only [this]

private lemma dot_le_one_of_sph {a c : X} (ha : sphere a) (hc : sphere c) : dot a c ≤ 1 := by
  have hna : ‖toE3 a‖ = 1 := by have := norm_sq_toE3 a; rw [ha] at this; nlinarith only [this, norm_nonneg (toE3 a)]
  have hnc : ‖toE3 c‖ = 1 := by have := norm_sq_toE3 c; rw [hc] at this; nlinarith only [this, norm_nonneg (toE3 c)]
  have h := abs_real_inner_le_norm (toE3 a) (toE3 c)
  rw [inner_toE3, hna, hnc, mul_one] at h
  exact (abs_le.mp h).2

private lemma lambert_A_alg {H0 r d1 d2 s1 s2 D : ℝ}
    (hr : 0 < r) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (hsq1 : s1 ^ 2 = (1 + d1) / 2) (hsq2 : s2 ^ 2 = (1 + d2) / 2)
    (hD : D = r ^ 2 / (s1 * s2) - 4 * H0 ^ 2 * (s1 - s2) ^ 2 * (1 + s1 * s2) / (s1 * s2)) :
    D / r ^ 2 = 1 / (s1 * s2) -
      (1 + s1 * s2) / (s1 * s2 * (s1 + s2) ^ 2) * ((H0 / r) * (d1 - d2)) ^ 2 := by
  have hsum : s1 + s2 ≠ 0 := (add_pos hs1 hs2).ne'
  have hs12 : s1 - s2 = (d1 - d2) / (2 * (s1 + s2)) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hsum)]
    linear_combination 2 * hsq1 - 2 * hsq2
  rw [hD, hs12]
  field_simp [hr.ne', hs1.ne', hs2.ne', hsum]; ring

private lemma lambert_pair_pt_bound {H0 v δ : ℝ} (hH0 : 0 < H0) (hv : 0 < v)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    {x y y1 : X} (hx : sphere x) (hy : sphere y) (hy1_sph : sphere y1)
    (hxy_dot : y1 2 = dot x y) (hxy_le : H0 * chord x y ≤ 4 * H0 * δ)
    (hr_pos : 0 < H0 * chord x y)
    {U : E3 ≃ₗᵢ[ℝ] E3} (hU_e3 : U e3E = toE3 x)
    (hU_y : U (toE3 ![Real.sqrt (y1 0 ^ 2 + y1 1 ^ 2), 0, dot x y]) = toE3 y)
    {t θ : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    let L := H0 * δ
    let r := H0 * chord x y
    let t0 := 1 - δ ^ 2 / 2
    let P := lambertAt H0
    let rotX : X → X := fun q => ofE3 (U (toE3 q))
    let A := if t0 ≤ t then ‖P (rotX (cyl (t, θ))) x - P (rotX (cyl (t, θ))) y‖ ^ 2 / r ^ 2 else 1
    bumpPhi (P (rotX (cyl (t, θ))) x / (L : ℂ)) ^ 2 *
        Real.exp (-v * ‖P (rotX (cyl (t, θ))) x - P (rotX (cyl (t, θ))) y‖ ^ 2) ≤
      bumpEta (2 * H0 ^ 2 * (1 - t) / L ^ 2) ^ 2 * (Real.exp (-v * r ^ 2) *
        (1 - v * r ^ 2 * (A - 1)) +
        (1 / 2 : ℝ) * (v * r ^ 2) ^ 2 * (A - 1) ^ 2 * Real.exp (-v * r ^ 2 / 2)) := by
  intro L r t0 P rotX A
  set ρy := Real.sqrt (y1 0 ^ 2 + y1 1 ^ 2)
  have hL : 0 < L := mul_pos hH0 hδ0
  have hq_sph : sphere (cyl (t, θ)) := cyl_sphere (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
  have hpx_sph : sphere (rotX (cyl (t, θ))) := by
    unfold sphere
    rw [← norm_sq_toE3, show toE3 (rotX (cyl (t, θ))) = U (toE3 (cyl (t, θ))) from rfl,
      U.norm_map, norm_sq_toE3]; exact hq_sph
  have hdot_x : dot (rotX (cyl (t, θ))) x = t := by
    rw [← inner_toE3, show toE3 (rotX (cyl (t, θ))) = U (toE3 (cyl (t, θ))) from rfl,
      ← hU_e3, U.inner_map_map, show e3E = toE3 e3 from rfl, inner_toE3]; simp [dot, e3, cyl, Fin.sum_univ_three]
  have hdot_y : dot (rotX (cyl (t, θ))) y =
      t * dot x y + Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ := by
    rw [← inner_toE3, show toE3 (rotX (cyl (t, θ))) = U (toE3 (cyl (t, θ))) from rfl,
      ← hU_y, U.inner_map_map, inner_toE3]; simp [dot, cyl, Fin.sum_univ_three]; ring
  have hwx_eq : bumpPhi (P (rotX (cyl (t, θ))) x / (L : ℂ)) =
      bumpEta (2 * H0 ^ 2 * (1 - t) / L ^ 2) := by
    dsimp only [bumpPhi]; congr 1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, div_pow,
      lambertAt_norm_sq hH0 hpx_sph hx (by linarith only [hdot_x, ht.1]), mul_pow,
      chord_sq_sphere hpx_sph hx, hdot_x]; ring
  rw [hwx_eq]
  by_cases htm : t0 ≤ t
  · have hA_def : A = ‖P (rotX (cyl (t, θ))) x - P (rotX (cyl (t, θ))) y‖ ^ 2 / r ^ 2 := ite_eq_left htm
    have h1_xy : 1 - dot x y = r ^ 2 / (2 * H0 ^ 2) := by
      have := chord_sq_sphere hx hy; dsimp only [r]; rw [mul_pow, this]; field_simp [hH0.ne']
    have hρy_sq : ρy ^ 2 = (r / H0) ^ 2 * (1 - r ^ 2 / (4 * H0 ^ 2)) := by
      have hs : y1 0 ^ 2 + y1 1 ^ 2 = 1 - y1 2 ^ 2 := by
        simp only [sphere, dot, Fin.sum_univ_three] at hy1_sph; linarith
      rw [show ρy ^ 2 = y1 0 ^ 2 + y1 1 ^ 2 from Real.sq_sqrt (by positivity), hs, hxy_dot]
      have : dot x y = 1 - r ^ 2 / (2 * H0 ^ 2) := by linarith
      rw [this]; ring
    have hu1 : 1 - t ≤ δ ^ 2 / 2 := by dsimp only [t0] at htm; linarith
    have hrH : r / H0 ≤ 4 * δ := (div_le_iff₀ hH0).mpr (by linarith only [hxy_le])
    have ht0_pos : 1 / 2 < t0 := by dsimp only [t0]; nlinarith only [hδ0, hδ1]
    have hd_bd : |dot (rotX (cyl (t, θ))) x - dot (rotX (cyl (t, θ))) y| ≤ 6 * (r / H0) * δ := by
      rw [hdot_x, hdot_y, show t - (t * dot x y + Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ) =
        t * (1 - dot x y) - Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ by ring]
      have ht_nn : 0 ≤ t := by linarith only [ht0_pos, htm]
      have ha1 : |t * (1 - dot x y)| ≤ 2 * (r / H0) * δ := by
        rw [abs_of_nonneg (mul_nonneg ht_nn (by linarith only [h1_xy, show 0 ≤ r ^ 2 / (2 * H0 ^ 2) by positivity])), h1_xy]
        have : r ^ 2 / (2 * H0 ^ 2) = (r / H0) * (r / H0) / 2 := by ring
        nlinarith only [this, ht.2, hrH, div_nonneg hr_pos.le hH0.le]
      have hst : Real.sqrt (1 - t ^ 2) ≤ δ :=
        Real.sqrt_le_iff.mpr ⟨hδ0.le, by nlinarith only [hu1, ht.2, ht_nn]⟩
      have hρ_le : ρy ≤ r / H0 :=
        Real.sqrt_le_iff.mpr ⟨div_nonneg hr_pos.le hH0.le, by
          have : y1 0 ^ 2 + y1 1 ^ 2 = ρy ^ 2 := (Real.sq_sqrt (by positivity)).symm
          rw [this, hρy_sq]
          exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [show 0 ≤ r ^ 2 / (4 * H0 ^ 2) by positivity])⟩
      have ha2 : |Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ| ≤ (r / H0) * δ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        calc _ ≤ δ * (r / H0) * 1 :=
              mul_le_mul (mul_le_mul hst hρ_le (Real.sqrt_nonneg _) hδ0.le)
                (Real.abs_cos_le_one _) (abs_nonneg _) (mul_nonneg hδ0.le (div_nonneg hr_pos.le hH0.le))
          _ = (r / H0) * δ := by ring
      have hpos_rδ : 0 ≤ (r / H0) * δ := mul_nonneg (div_nonneg hr_pos.le hH0.le) hδ0.le
      have := abs_sub (t * (1 - dot x y)) (Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ)
      linarith only [this, ha1, ha2, hpos_rδ]
    have hu2_le : 1 - dot (rotX (cyl (t, θ))) y ≤ 25 * δ ^ 2 := by
      have h1 : dot (rotX (cyl (t, θ))) x - dot (rotX (cyl (t, θ))) y ≤ 6 * (r / H0) * δ :=
        (abs_le.mp hd_bd).2
      rw [hdot_x] at h1
      have h2 : 6 * (r / H0) * δ ≤ 24 * δ ^ 2 := by nlinarith only [hrH, hδ0]
      linarith only [hu1, h1, h2, sq_nonneg δ]
    have hty_gt : -1 < dot (rotX (cyl (t, θ))) y := by nlinarith only [hu2_le, hδ0, hδ1]
    set s1 := Real.sqrt ((1 + dot (rotX (cyl (t, θ))) x) / 2)
    set s2 := Real.sqrt ((1 + dot (rotX (cyl (t, θ))) y) / 2)
    have hd2 : δ ^ 2 ≤ 1 / 256 := by nlinarith only [hδ0, hδ1]
    have hd4 : δ ^ 4 ≤ δ ^ 2 / 256 := by
      have : δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
      rw [this]; nlinarith only [hd2, sq_nonneg δ]
    have hs1_lo : 1 - δ ^ 2 / 2 ≤ s1 := by
      apply Real.le_sqrt_of_sq_le; rw [hdot_x]; linarith only [hu1, hd2, hd4, sq_nonneg δ]
    have hs2_lo : 1 - 25 * δ ^ 2 ≤ s2 := by
      apply Real.le_sqrt_of_sq_le; nlinarith only [hu2_le, hd2, hd4, sq_nonneg δ]
    have hs1_le1 : s1 ≤ 1 := by
      apply Real.sqrt_le_one.mpr; rw [hdot_x]; linarith only [ht.2]
    have hs2_le1 : s2 ≤ 1 := by
      apply Real.sqrt_le_one.mpr; linarith only [dot_le_one_of_sph hpx_sph hy]
    have hs1_pos : 0 < s1 := by nlinarith only [hs1_lo, hδ0, hδ1]
    have hs2_pos : 0 < s2 := by nlinarith only [hs2_lo, hδ0, hδ1]
    have hsum_pos : 0 < s1 + s2 := add_pos hs1_pos hs2_pos
    have hA_eq : A = 1 / (s1 * s2) -
        (1 + s1 * s2) / (s1 * s2 * (s1 + s2) ^ 2) *
          ((H0 / r) * (dot (rotX (cyl (t, θ))) x - dot (rotX (cyl (t, θ))) y)) ^ 2 := by
      rw [hA_def]
      exact lambert_A_alg hr_pos hs1_pos hs2_pos
        (Real.sq_sqrt (by linarith only [hdot_x, ht.1]))
        (Real.sq_sqrt (by linarith only [hty_gt]))
        (lambertAt_dist_sq hH0 hpx_sph hx hy (by linarith only [hdot_x, ht.1]) hty_gt)
    have hq_sq : ((H0 / r) * (dot (rotX (cyl (t, θ))) x - dot (rotX (cyl (t, θ))) y)) ^ 2 ≤ 36 * δ ^ 2 := by
      have habs : |(H0 / r) * (dot (rotX (cyl (t, θ))) x - dot (rotX (cyl (t, θ))) y)| ≤ 6 * δ := by
        rw [abs_mul, abs_of_pos (div_pos hH0 hr_pos)]
        calc (H0 / r) * |dot (rotX (cyl (t, θ))) x - dot (rotX (cyl (t, θ))) y|
            ≤ (H0 / r) * (6 * (r / H0) * δ) := mul_le_mul_of_nonneg_left hd_bd (div_nonneg hH0.le hr_pos.le)
          _ = 6 * δ := by field_simp [hH0.ne', hr_pos.ne']; exact div_self hr_pos.ne'
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2 |>.trans_eq (by ring)
    have hprod_lo : 1 - 26 * δ ^ 2 ≤ s1 * s2 := by
      nlinarith only [hs1_lo, hs2_lo, hs1_pos, hs2_pos, hd2, hd4, sq_nonneg δ]
    have hcoef_bd : (1 + s1 * s2) / (s1 * s2 * (s1 + s2) ^ 2) ≤ 1 := by
      rw [div_le_one (mul_pos (mul_pos hs1_pos hs2_pos) (sq_pos_of_pos hsum_pos))]
      have hp_ge : 3 / 4 ≤ s1 * s2 := by linarith only [hprod_lo, hd2]
      have hs_ge : 7 / 4 ≤ s1 + s2 := by linarith only [hs1_lo, hs2_lo, hd2]
      nlinarith only [hp_ge, hs_ge, hs1_le1, hs2_le1]
    have hA_lo : 1 / 2 ≤ A := by
      have h1 : 1 ≤ 1 / (s1 * s2) := by
        rw [le_div_iff₀ (mul_pos hs1_pos hs2_pos)]
        nlinarith only [hs1_le1, hs2_le1, hs1_pos, hs2_pos]
      have h2 : (1 + s1 * s2) / (s1 * s2 * (s1 + s2) ^ 2) *
          ((H0 / r) * (dot (rotX (cyl (t, θ))) x - dot (rotX (cyl (t, θ))) y)) ^ 2 ≤ 36 * δ ^ 2 :=
        (mul_le_mul_of_nonneg_right hcoef_bd (sq_nonneg _)).trans (by linarith only [hq_sq])
      linarith only [hA_eq, h1, h2, hd2]
    set a := v * r ^ 2
    have htaylor := exp_taylor_half a A (mul_nonneg hv.le (sq_nonneg r)) hA_lo
    have hexp_eq : Real.exp (-v * ‖P (rotX (cyl (t, θ))) x - P (rotX (cyl (t, θ))) y‖ ^ 2) =
        Real.exp (-a * A) := by
      congr 1; rw [hA_def]; dsimp only [a]
      rw [show -(v * r ^ 2) * (‖P (rotX (cyl (t, θ))) x - P (rotX (cyl (t, θ))) y‖ ^ 2 / r ^ 2) =
        -v * (‖P (rotX (cyl (t, θ))) x - P (rotX (cyl (t, θ))) y‖ ^ 2 * (r ^ 2 / r ^ 2)) by ring,
        div_self (pow_pos hr_pos 2).ne', mul_one]
    rw [hexp_eq]
    have htaylor' : Real.exp (-a * A) ≤
        Real.exp (-v * r ^ 2) * (1 - a * (A - 1)) +
          (1 / 2 : ℝ) * a ^ 2 * (A - 1) ^ 2 * Real.exp (-v * r ^ 2 / 2) := by
      rw [show -v * r ^ 2 = -a by dsimp only [a]; ring]
      exact htaylor
    exact mul_le_mul_of_nonneg_left htaylor' (sq_nonneg _)
  · have hge1 : 1 ≤ 2 * H0 ^ 2 * (1 - t) / L ^ 2 := by
      dsimp only [t0, L] at htm ⊢; rw [le_div_iff₀ (by positivity)]; nlinarith
    have h0 : bumpEta (2 * H0 ^ 2 * (1 - t) / L ^ 2) = 0 := by
      unfold bumpEta; split_ifs with h
      · rw [le_antisymm h hge1]; norm_num
      · rfl
    rw [h0]; simp

private lemma lambert_pair_trig_bound {H0 v δ : ℝ} (hH0 : 0 < H0) (hv : 0 < v)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    {x y y1 : X} (hx : sphere x) (hy : sphere y) (hy1_sph : sphere y1)
    (hxy_dot : y1 2 = dot x y) (hxy_le : H0 * chord x y ≤ 4 * H0 * δ)
    (hr_pos : 0 < H0 * chord x y)
    {U : E3 ≃ₗᵢ[ℝ] E3} (hU_e3 : U e3E = toE3 x)
    (hU_y : U (toE3 ![Real.sqrt (y1 0 ^ 2 + y1 1 ^ 2), 0, dot x y]) = toE3 y)
    (hcoef_exp : 1873 * (v * (H0 * chord x y) ^ 2) * Real.exp (-(v * (H0 * chord x y) ^ 2)) +
      1352 * (v * (H0 * chord x y) ^ 2) ^ 2 * Real.exp (-(v * (H0 * chord x y) ^ 2) / 2) ≤
      500000 * Real.exp (-(v * (H0 * chord x y) ^ 2) / 4))
    {t θ : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    let L := H0 * δ
    let r := H0 * chord x y
    let a := v * r ^ 2
    let ρy := Real.sqrt (y1 0 ^ 2 + y1 1 ^ 2)
    let P := lambertAt H0
    let rotX : X → X := fun q => ofE3 (U (toE3 q))
    let w_val := bumpEta (2 * H0 ^ 2 * (1 - t) / L ^ 2)
    let trig := -((1 - t ^ 2) / 4) * Real.cos (2 * θ) + (t / 2 - 1 / 4) * Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ
    bumpPhi (P (rotX (cyl (t, θ))) x / (L : ℂ)) ^ 2 *
        Real.exp (-v * ‖P (rotX (cyl (t, θ))) x - P (rotX (cyl (t, θ))) y‖ ^ 2) ≤
      w_val ^ 2 * (Real.exp (-a) - a * Real.exp (-a) * trig + 500000 * δ ^ 4 * Real.exp (-a / 4)) := by
  intro L r a ρy P rotX w_val trig
  set t0 := 1 - δ ^ 2 / 2
  have hbase := lambert_pair_pt_bound hH0 hv hδ0 hδ1 hx hy hy1_sph hxy_dot hxy_le hr_pos hU_e3 hU_y (θ := θ) ht
  dsimp only at hbase
  have h1_xy : 1 - dot x y = r ^ 2 / (2 * H0 ^ 2) := by
    have := chord_sq_sphere hx hy; dsimp only [r]; rw [mul_pow, this]; field_simp [hH0.ne']
  have hρy_sq : ρy ^ 2 = (r / H0) ^ 2 * (1 - r ^ 2 / (4 * H0 ^ 2)) := by
    have hs : y1 0 ^ 2 + y1 1 ^ 2 = 1 - y1 2 ^ 2 := by
      simp only [sphere, dot, Fin.sum_univ_three] at hy1_sph; linarith
    rw [show ρy ^ 2 = y1 0 ^ 2 + y1 1 ^ 2 from Real.sq_sqrt (by positivity), hs, hxy_dot]
    have : dot x y = 1 - r ^ 2 / (2 * H0 ^ 2) := by linarith
    rw [this]; ring
  by_cases htm : t0 ≤ t
  · rw [ite_eq_left htm] at hbase
    have hq_sph : sphere (cyl (t, θ)) := cyl_sphere (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
    have hpx_sph : sphere (rotX (cyl (t, θ))) := by
      unfold sphere
      rw [← norm_sq_toE3, show toE3 (rotX (cyl (t, θ))) = U (toE3 (cyl (t, θ))) from rfl,
        U.norm_map, norm_sq_toE3]; exact hq_sph
    have hdot_x : dot (rotX (cyl (t, θ))) x = t := by
      rw [← inner_toE3, show toE3 (rotX (cyl (t, θ))) = U (toE3 (cyl (t, θ))) from rfl,
        ← hU_e3, U.inner_map_map, show e3E = toE3 e3 from rfl, inner_toE3]; simp [dot, e3, cyl, Fin.sum_univ_three]
    have hdot_y : dot (rotX (cyl (t, θ))) y =
        t * dot x y + Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ := by
      rw [← inner_toE3, show toE3 (rotX (cyl (t, θ))) = U (toE3 (cyl (t, θ))) from rfl,
        ← hU_y, U.inner_map_map, inner_toE3]; simp [dot, cyl, Fin.sum_univ_three]; ring
    have hu1 : 1 - t ≤ δ ^ 2 / 2 := by dsimp only [t0] at htm; linarith
    have ht0_pos : 1 / 2 < t0 := by dsimp only [t0]; nlinarith only [hδ0, hδ1]
    have hd2 : δ ^ 2 ≤ 1 / 256 := by nlinarith only [hδ0, hδ1]
    have hrH : r / H0 ≤ 4 * δ := (div_le_iff₀ hH0).mpr (by linarith only [hxy_le])
    have hρ_le : ρy ≤ r / H0 :=
      Real.sqrt_le_iff.mpr ⟨div_nonneg hr_pos.le hH0.le, by
        rw [show y1 0 ^ 2 + y1 1 ^ 2 = ρy ^ 2 from (Real.sq_sqrt (by positivity)).symm, hρy_sq]
        exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [show 0 ≤ r ^ 2 / (4 * H0 ^ 2) by positivity])⟩
    have hst : Real.sqrt (1 - t ^ 2) ≤ δ :=
      Real.sqrt_le_iff.mpr ⟨hδ0.le, by nlinarith only [hu1, ht.2, ht0_pos, htm]⟩
    set d := dot (rotX (cyl (t, θ))) x - dot (rotX (cyl (t, θ))) y
    have hd_eq : d = t * (r ^ 2 / (2 * H0 ^ 2)) - Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ := by
      dsimp only [d]; rw [hdot_x, hdot_y,
        show t - (t * dot x y + Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ) =
          t * (1 - dot x y) - Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ by ring, h1_xy]
    have hd_bd : |d| ≤ 6 * (r / H0) * δ := by
      rw [hd_eq]
      have ha1 : |t * (r ^ 2 / (2 * H0 ^ 2))| ≤ 2 * (r / H0) * δ := by
        rw [abs_of_nonneg (mul_nonneg (by linarith only [htm, ht0_pos]) (by positivity))]
        have : r ^ 2 / (2 * H0 ^ 2) = (r / H0) * (r / H0) / 2 := by ring
        nlinarith only [this, ht.2, hrH, div_nonneg hr_pos.le hH0.le]
      have ha2 : |Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ| ≤ (r / H0) * δ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        calc _ ≤ δ * (r / H0) * 1 :=
              mul_le_mul (mul_le_mul hst hρ_le (Real.sqrt_nonneg _) hδ0.le)
                (Real.abs_cos_le_one _) (abs_nonneg _) (mul_nonneg hδ0.le (div_nonneg hr_pos.le hH0.le))
          _ = (r / H0) * δ := by ring
      have hpos_rδ : 0 ≤ (r / H0) * δ := mul_nonneg (div_nonneg hr_pos.le hH0.le) hδ0.le
      linarith only [abs_sub (t * (r ^ 2 / (2 * H0 ^ 2))) (Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ),
        ha1, ha2, hpos_rδ]
    set u1 := 1 - dot (rotX (cyl (t, θ))) x
    set u2 := 1 - dot (rotX (cyl (t, θ))) y
    have hu1_nn : 0 ≤ u1 := by rw [show u1 = 1 - t by dsimp only [u1]; rw [hdot_x]]; linarith only [ht.2]
    have hu1_le : u1 ≤ δ ^ 2 / 2 := by dsimp only [u1]; rw [hdot_x]; exact hu1
    have hu2_nn : 0 ≤ u2 := by linarith only [dot_le_one_of_sph hpx_sph hy]
    have hu2_le : u2 ≤ 25 * δ ^ 2 := by
      have h1 : d ≤ 6 * (r / H0) * δ := (abs_le.mp hd_bd).2
      have h2 : 6 * (r / H0) * δ ≤ 24 * δ ^ 2 := by nlinarith only [hrH, hδ0]
      have hdu : u2 = u1 + d := by dsimp only [u2, u1, d]; ring
      linarith only [hdu, hu1_le, h1, h2, sq_nonneg δ]
    have hty_gt : -1 < dot (rotX (cyl (t, θ))) y := by nlinarith only [hu2_le, hd2]
    have hd4 : δ ^ 4 ≤ δ ^ 2 / 256 := by
      have : δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
      rw [this]; nlinarith only [hd2, sq_nonneg δ]
    set s1 := Real.sqrt ((1 + dot (rotX (cyl (t, θ))) x) / 2)
    set s2 := Real.sqrt ((1 + dot (rotX (cyl (t, θ))) y) / 2)
    have hs1_sq : s1 ^ 2 = 1 - u1 / 2 := by
      dsimp only [s1, u1]; rw [Real.sq_sqrt (by linarith only [hdot_x, ht.1])]; ring
    have hs2_sq : s2 ^ 2 = 1 - u2 / 2 := by
      dsimp only [s2, u2]; rw [Real.sq_sqrt (by linarith only [hty_gt])]; ring
    have hs1_hi : s1 ≤ 1 - u1 / 4 :=
      Real.sqrt_le_iff.mpr ⟨by linarith only [hu1_le, hd2], by
        rw [show (1 + dot (rotX (cyl (t, θ))) x) / 2 = 1 - u1 / 2 by dsimp only [u1]; ring]
        nlinarith only [sq_nonneg u1]⟩
    have hs2_hi : s2 ≤ 1 - u2 / 4 :=
      Real.sqrt_le_iff.mpr ⟨by linarith only [hu2_le, hd2], by
        rw [show (1 + dot (rotX (cyl (t, θ))) y) / 2 = 1 - u2 / 2 by dsimp only [u2]; ring]
        nlinarith only [sq_nonneg u2]⟩
    have hs1_lo : 1 - δ ^ 2 / 2 ≤ s1 :=
      Real.le_sqrt_of_sq_le (by rw [hdot_x]; linarith only [hu1, hd2, hd4, sq_nonneg δ])
    have hs2_lo : 1 - 25 * δ ^ 2 ≤ s2 :=
      Real.le_sqrt_of_sq_le (by nlinarith only [hu2_le, hd2, hd4, sq_nonneg δ])
    have hs1_p : 0 < s1 := by linarith only [hs1_lo, hd2]
    have hs2_p : 0 < s2 := by linarith only [hs2_lo, hd2]
    have hs1_le1 : s1 ≤ 1 := by linarith only [hs1_hi, hu1_nn]
    have hs2_le1 : s2 ≤ 1 := by linarith only [hs2_hi, hu2_nn]
    have hprod_lo : 1 - 26 * δ ^ 2 ≤ s1 * s2 := by
      nlinarith only [hs1_lo, hs2_lo, hs1_p, hs2_p, hd2, hd4, sq_nonneg δ]
    have hprod_hi : s1 * s2 ≤ 1 - (u1 + u2) / 4 + δ ^ 4 := by
      have h1 : s1 * s2 ≤ (1 - u1 / 4) * (1 - u2 / 4) :=
        mul_le_mul hs1_hi hs2_hi hs2_p.le (by linarith only [hu1_le, hd2])
      have h2 : u1 * u2 ≤ (δ ^ 2 / 2) * (25 * δ ^ 2) :=
        mul_le_mul hu1_le hu2_le hu2_nn (by positivity)
      nlinarith only [h1, h2]
    have hprod_p : 0 < s1 * s2 := mul_pos hs1_p hs2_p
    have hinv_lo : (u1 + u2) / 4 - δ ^ 4 ≤ 1 / (s1 * s2) - 1 := by
      have h1 : 1 - s1 * s2 ≤ 1 / (s1 * s2) - 1 := by
        rw [show 1 / (s1 * s2) - 1 = (1 - s1 * s2) / (s1 * s2) by field_simp [hprod_p.ne'], le_div_iff₀ hprod_p]
        have hle1 : s1 * s2 ≤ 1 := (mul_le_mul_of_nonneg_left hs2_le1 hs1_p.le).trans (by linarith only [hs1_le1])
        exact mul_le_of_le_one_right (by linarith only [hle1]) hle1
      linarith only [h1, hprod_hi]
    have hinv_hi : 1 / (s1 * s2) - 1 ≤ 52 * δ ^ 2 := by
      rw [show 1 / (s1 * s2) - 1 = (1 - s1 * s2) / (s1 * s2) by field_simp [hprod_p.ne'], div_le_iff₀ hprod_p]
      have hp_half : 1 / 2 ≤ s1 * s2 := by linarith only [hprod_lo, hd2]
      nlinarith only [hprod_lo, hp_half, sq_nonneg δ]
    have hq_sq : ((H0 / r) * d) ^ 2 ≤ 36 * δ ^ 2 := by
      have habs : |(H0 / r) * d| ≤ 6 * δ := by
        rw [abs_mul, abs_of_pos (div_pos hH0 hr_pos)]
        calc (H0 / r) * |d| ≤ (H0 / r) * (6 * (r / H0) * δ) :=
              mul_le_mul_of_nonneg_left hd_bd (div_nonneg hH0.le hr_pos.le)
          _ = 6 * δ := by field_simp [hH0.ne', hr_pos.ne']; exact div_self hr_pos.ne'
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
    set A := ‖P (rotX (cyl (t, θ))) x - P (rotX (cyl (t, θ))) y‖ ^ 2 / r ^ 2
    have hA_eq : A = 1 / (s1 * s2) - (1 + s1 * s2) / (s1 * s2 * (s1 + s2) ^ 2) * ((H0 / r) * d) ^ 2 :=
      lambert_A_alg hr_pos hs1_p hs2_p
        (Real.sq_sqrt (by linarith only [hdot_x, ht.1]))
        (Real.sq_sqrt (by linarith only [hty_gt]))
        (lambertAt_dist_sq hH0 hpx_sph hx hy (by linarith only [hdot_x, ht.1]) hty_gt)
    have hsum_p : 0 < s1 + s2 := add_pos hs1_p hs2_p
    have hden_p : 0 < s1 * s2 * (s1 + s2) ^ 2 := mul_pos hprod_p (sq_pos_of_pos hsum_p)
    have hcoef_hi : (1 + s1 * s2) / (s1 * s2 * (s1 + s2) ^ 2) ≤ (1 + 104 * δ ^ 2) / 2 := by
      rw [div_le_div_iff₀ hden_p (by norm_num : (0 : ℝ) < 2)]
      have h1 : 1 + s1 * s2 ≤ 2 := by nlinarith only [hs1_le1, hs2_le1, hs1_p, hs2_p]
      have hsum_lo : 2 - 26 * δ ^ 2 ≤ s1 + s2 := by linarith only [hs1_lo, hs2_lo, sq_nonneg δ]
      have hsum_sq : 4 * (1 - 26 * δ ^ 2) ≤ (s1 + s2) ^ 2 := by
        nlinarith only [hsum_lo, hd2, sq_nonneg δ]
      have hprod_den : 4 * (1 - 52 * δ ^ 2) ≤ s1 * s2 * (s1 + s2) ^ 2 := by
        have hm := mul_le_mul hprod_lo hsum_sq (by linarith only [hd2]) hprod_p.le
        nlinarith only [hm, hd2, sq_nonneg δ]
      have haux_lin : 2 ≤ (1 + 104 * δ ^ 2) * (1 - 52 * δ ^ 2) * 2 := by
        have : (1 + 104 * δ ^ 2) * (1 - 52 * δ ^ 2) = 1 + 52 * δ ^ 2 * (1 - 104 * δ ^ 2) := by ring
        rw [this]; nlinarith only [hd2, sq_nonneg δ]
      nlinarith only [h1, hprod_den, haux_lin, hd2]
    have hcoef_nn : 0 ≤ (1 + s1 * s2) / (s1 * s2 * (s1 + s2) ^ 2) := by positivity
    have hcoef_le1 : (1 + s1 * s2) / (s1 * s2 * (s1 + s2) ^ 2) ≤ 1 := by
      linarith only [hcoef_hi, hd2]
    have hA_abs : (A - 1) ^ 2 ≤ 2704 * δ ^ 4 := by
      have h1_ge : 0 ≤ 1 / (s1 * s2) - 1 := by
        have : 1 ≤ 1 / (s1 * s2) := (le_div_iff₀ hprod_p).mpr (by nlinarith only [hs1_le1, hs2_le1, hs1_p, hs2_p])
        linarith only [this]
      have hlo : -36 * δ ^ 2 ≤ A - 1 := by
        have hm : (1 + s1 * s2) / (s1 * s2 * (s1 + s2) ^ 2) * ((H0 / r) * d) ^ 2 ≤ 36 * δ ^ 2 :=
          (mul_le_mul_of_nonneg_right hcoef_le1 (sq_nonneg _)).trans (by linarith only [hq_sq])
        linarith only [hA_eq, h1_ge, hm]
      have hhi : A - 1 ≤ 52 * δ ^ 2 := by
        have hm : 0 ≤ (1 + s1 * s2) / (s1 * s2 * (s1 + s2) ^ 2) * ((H0 / r) * d) ^ 2 :=
          mul_nonneg hcoef_nn (sq_nonneg _)
        linarith only [hA_eq, hinv_hi, hm]
      nlinarith only [hlo, hhi, sq_nonneg δ]
    have hA_lo : trig - 1873 * δ ^ 4 ≤ A - 1 := by
      have hmain : trig ≤ (u1 + u2) / 4 - (1 / 2 : ℝ) * ((H0 / r) * d) ^ 2 := by
        have hu_sum : (u1 + u2) / 4 =
            (1 - t) / 2 + t * r ^ 2 / (8 * H0 ^ 2) - (1 / 4 : ℝ) * Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ := by
          dsimp only [u1, u2]; rw [hdot_x, hdot_y]; linarith only [h1_xy,
            show t * (1 - dot x y) / 4 = t * r ^ 2 / (8 * H0 ^ 2) by rw [h1_xy]; ring]
        have hd_sq : (1 / 2 : ℝ) * ((H0 / r) * d) ^ 2 =
            (1 / 2 : ℝ) * (1 - t ^ 2) * (1 - r ^ 2 / (4 * H0 ^ 2)) * Real.cos θ ^ 2 -
            (t / 2) * Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ +
            t ^ 2 * r ^ 2 / (8 * H0 ^ 2) := by
          rw [hd_eq]
          have hcs := Real.sq_sqrt (by nlinarith only [ht.1, ht.2] : 0 ≤ 1 - t ^ 2)
          have hr_ne : r ≠ 0 := hr_pos.ne'
          have hterm1 : (1 / 2 : ℝ) * (H0 / r) ^ 2 * (Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ) ^ 2 =
              (1 / 2 : ℝ) * (1 - t ^ 2) * (1 - r ^ 2 / (4 * H0 ^ 2)) * Real.cos θ ^ 2 := by
            rw [mul_pow, mul_pow, hcs, hρy_sq]; field_simp [hH0.ne', hr_ne]
          have hterm2 : (1 / 2 : ℝ) * (H0 / r) ^ 2 * (2 * (t * (r ^ 2 / (2 * H0 ^ 2))) *
              (Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ)) = (t / 2) * Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ := by
            field_simp [hH0.ne', hr_ne]
          have hterm3 : (1 / 2 : ℝ) * (H0 / r) ^ 2 * (t * (r ^ 2 / (2 * H0 ^ 2))) ^ 2 =
              t ^ 2 * r ^ 2 / (8 * H0 ^ 2) := by
            field_simp [hH0.ne', hr_ne]; ring
          rw [mul_pow, show (t * (r ^ 2 / (2 * H0 ^ 2)) - Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ) ^ 2 =
            (t * (r ^ 2 / (2 * H0 ^ 2))) ^ 2 - 2 * (t * (r ^ 2 / (2 * H0 ^ 2))) * (Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ) +
            (Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ) ^ 2 by ring]
          linarith only [hterm1, hterm2, hterm3]
        have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
        have ht1 : 0 ≤ t * (1 - t) * r ^ 2 / (8 * H0 ^ 2) :=
          div_nonneg (mul_nonneg (mul_nonneg (by linarith only [htm, ht0_pos]) (by linarith only [ht.2])) (sq_nonneg r)) (by positivity)
        have ht2 : 0 ≤ (1 - t ^ 2) * r ^ 2 / (8 * H0 ^ 2) * Real.cos θ ^ 2 :=
          mul_nonneg (div_nonneg (mul_nonneg (by nlinarith only [ht.1, ht.2]) (sq_nonneg r)) (by positivity)) (sq_nonneg _)
        have ht3 : 0 ≤ (1 - t) ^ 2 / 4 := by positivity
        have hdiff :
            (1 - t) / 2 + t * r ^ 2 / (8 * H0 ^ 2) - (1 / 4 : ℝ) * Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ -
              ((1 / 2 : ℝ) * (1 - t ^ 2) * (1 - r ^ 2 / (4 * H0 ^ 2)) * Real.cos θ ^ 2 -
                (t / 2) * Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ + t ^ 2 * r ^ 2 / (8 * H0 ^ 2)) -
              (-((1 - t ^ 2) / 4) * (2 * Real.cos θ ^ 2 - 1) +
                (t / 2 - 1 / 4) * Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ) =
            t * (1 - t) * r ^ 2 / (8 * H0 ^ 2) +
              (1 - t ^ 2) * r ^ 2 / (8 * H0 ^ 2) * Real.cos θ ^ 2 + (1 - t) ^ 2 / 4 := by ring
        dsimp only [trig]; rw [hu_sum, hd_sq, hcos2]
        linarith only [hdiff, ht1, ht2, ht3]
      have hdrop : (1 + s1 * s2) / (s1 * s2 * (s1 + s2) ^ 2) * ((H0 / r) * d) ^ 2 ≤
          (1 / 2 : ℝ) * ((H0 / r) * d) ^ 2 + 1872 * δ ^ 4 := by
        have hm := mul_le_mul_of_nonneg_right hcoef_hi (sq_nonneg ((H0 / r) * d))
        have hq' := mul_le_mul_of_nonneg_left hq_sq (by positivity : 0 ≤ 52 * δ ^ 2)
        linarith only [hm, hq']
      linarith only [hA_eq, hinv_lo, hmain, hdrop]
    refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have ha_nn : 0 ≤ a := mul_nonneg hv.le (sq_nonneg r)
    have h1 : Real.exp (-a) * (1 - a * (A - 1)) ≤ Real.exp (-a) - a * Real.exp (-a) * trig + 1873 * a * Real.exp (-a) * δ ^ 4 := by
      have hm := mul_le_mul_of_nonneg_left hA_lo (mul_nonneg ha_nn (Real.exp_nonneg (-a)))
      linarith only [hm]
    have h2 : (1 / 2 : ℝ) * a ^ 2 * (A - 1) ^ 2 * Real.exp (-a / 2) ≤ 1352 * a ^ 2 * Real.exp (-a / 2) * δ ^ 4 := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA_abs (by positivity : 0 ≤ (1 / 2 : ℝ) * a ^ 2)) (Real.exp_nonneg (-a / 2))
      linarith only [hm]
    have h3 : (1873 * a * Real.exp (-a) + 1352 * a ^ 2 * Real.exp (-a / 2)) * δ ^ 4 ≤
        500000 * Real.exp (-a / 4) * δ ^ 4 :=
      mul_le_mul_of_nonneg_right hcoef_exp (pow_nonneg hδ0.le 4)
    have heq_a : -v * r ^ 2 = -a := by dsimp only [a]; ring
    rw [heq_a]; linarith only [h1, h2, h3]
  · have hge1 : 1 ≤ 2 * H0 ^ 2 * (1 - t) / L ^ 2 := by
      dsimp only [t0, L] at htm ⊢; rw [le_div_iff₀ (by positivity)]; nlinarith
    have h0 : bumpEta (2 * H0 ^ 2 * (1 - t) / L ^ 2) = 0 := by
      unfold bumpEta; split_ifs with h
      · rw [le_antisymm h hge1]; norm_num
      · rfl
    change bumpPhi (P (rotX (cyl (t, θ))) x / (L : ℂ)) ^ 2 *
        Real.exp (-v * ‖P (rotX (cyl (t, θ))) x - P (rotX (cyl (t, θ))) y‖ ^ 2) ≤
      bumpEta (2 * H0 ^ 2 * (1 - t) / L ^ 2) ^ 2 * _
    have hL : 0 < L := mul_pos hH0 hδ0
    have hq_sph : sphere (cyl (t, θ)) := cyl_sphere (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
    have hpx_sph : sphere (rotX (cyl (t, θ))) := by
      unfold sphere
      rw [← norm_sq_toE3, show toE3 (rotX (cyl (t, θ))) = U (toE3 (cyl (t, θ))) from rfl,
        U.norm_map, norm_sq_toE3]; exact hq_sph
    have hdot_x : dot (rotX (cyl (t, θ))) x = t := by
      rw [← inner_toE3, show toE3 (rotX (cyl (t, θ))) = U (toE3 (cyl (t, θ))) from rfl,
        ← hU_e3, U.inner_map_map, show e3E = toE3 e3 from rfl, inner_toE3]; simp [dot, e3, cyl, Fin.sum_univ_three]
    have hwx_eq : bumpPhi (P (rotX (cyl (t, θ))) x / (L : ℂ)) = bumpEta (2 * H0 ^ 2 * (1 - t) / L ^ 2) := by
      dsimp only [bumpPhi]; congr 1
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, div_pow,
        lambertAt_norm_sq hH0 hpx_sph hx (by linarith only [hdot_x, ht.1]), mul_pow,
        chord_sq_sphere hpx_sph hx, hdot_x]; ring
    rw [hwx_eq, h0]; simp

/-- Pair average of `exp (-v * ‖P_p(x) - P_p(y)‖^2)` over `p ∈ S^2`,
    weighted by `w_p(x)^2 = φ_L(P_p(x))^2`. (Key ingredient of LB7.) -/
private lemma lambert_w_sq_norm {H0 L δ : ℝ} (hH0 : 0 < H0) (hL : 0 < L) (hδ1 : δ ≤ 1 / 16)
    (hL_eq : L = H0 * δ) :
    (4 * Real.pi)⁻¹ *
      ∫ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, bumpEta (2 * H0 ^ 2 * (1 - q.1) / L ^ 2) ^ 2 =
      (4 * Real.pi * H0 ^ 2)⁻¹ * (Aphi2 * L ^ 2) := by
  have h1 := s2Prob_bump_sq_avg sphere_e3 hH0 hL (by rw [hL_eq]; nlinarith only [hH0, hδ1])
  have hm_c : Measurable (lambertC H0) := by
    have hm_s : Measurable (fun u : X => Real.sqrt ((1 + u 2) / 2)) :=
      Real.continuous_sqrt.measurable.comp ((measurable_const.add (measurable_pi_apply 2)).div_const 2)
    have hre : Measurable (fun u : X => H0 * (u 0 / Real.sqrt ((1 + u 2) / 2))) :=
      measurable_const.mul ((measurable_pi_apply 0).div hm_s)
    have him : Measurable (fun u : X => H0 * (u 1 / Real.sqrt ((1 + u 2) / 2))) :=
      measurable_const.mul ((measurable_pi_apply 1).div hm_s)
    have heq : lambertC H0 = fun u : X => Complex.equivRealProdCLM.symm
        (H0 * (u 0 / Real.sqrt ((1 + u 2) / 2)), H0 * (u 1 / Real.sqrt ((1 + u 2) / 2))) := by
      funext u; apply Complex.ext <;> simp [lambertC]
    rw [heq]
    exact Complex.equivRealProdCLM.symm.continuous.measurable.comp (hre.prodMk him)
  have hmeas_sq : AEStronglyMeasurable (fun p : X => bumpPhi (lambertC H0 p / (L : ℂ)) ^ 2) s2Prob :=
    ((bumpPhi_continuous.measurable.comp (hm_c.div_const (L : ℂ))).pow_const 2).aestronglyMeasurable
  rw [integral_s2Prob hmeas_sq] at h1
  rw [← h1]; congr 1
  refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨t, θ⟩ ⟨ht, _⟩ => ?_
  dsimp only [bumpPhi]; congr 2
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, div_pow,
    lambertC_norm_sq hH0 (cyl_sphere (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)) (by simpa [cyl] using ht.1),
    mul_pow H0 (chord e3 (cyl (t, θ))) 2,
    chord_sq_sphere sphere_e3 (cyl_sphere (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))]
  simp only [dot, e3, cyl, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma lambert_pair_avg_rhs {H0 L δ a ρy : ℝ} :
    ∫ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
      bumpEta (2 * H0 ^ 2 * (1 - q.1) / L ^ 2) ^ 2 *
        (Real.exp (-a) - a * Real.exp (-a) *
          (-((1 - q.1 ^ 2) / 4) * Real.cos (2 * q.2) +
            (q.1 / 2 - 1 / 4) * Real.sqrt (1 - q.1 ^ 2) * ρy * Real.cos q.2) +
          500000 * δ ^ 4 * Real.exp (-a / 4)) =
      (Real.exp (-a) + 500000 * δ ^ 4 * Real.exp (-a / 4)) *
        ∫ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, bumpEta (2 * H0 ^ 2 * (1 - q.1) / L ^ 2) ^ 2 := by
  have hcos1 : ∫ θ in Ioo (-Real.pi) Real.pi, Real.cos θ = 0 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_cos]; simp
  have hcos2 : ∫ θ in Ioo (-Real.pi) Real.pi, Real.cos (2 * θ) = 0 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => Real.sin (2 * θ) / 2) (Real.cos (2 * θ)) θ := fun θ =>
      ((((hasDerivAt_id θ).const_mul 2).sin).div_const 2).congr_deriv (by simp only [id_eq]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp [show 2 * -Real.pi = -(2 * Real.pi) by ring, Real.sin_neg]
  have he : Continuous bumpEta := continuous_iff_continuousAt.mpr fun t => (bumpEta_hasDerivAt t).continuousAt
  have hi_w : IntegrableOn (fun q : ℝ × ℝ => bumpEta (2 * H0 ^ 2 * (1 - q.1) / L ^ 2) ^ 2)
      (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) :=
    (((he.comp (by fun_prop)).pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hc_rhs : Continuous (fun q : ℝ × ℝ =>
      bumpEta (2 * H0 ^ 2 * (1 - q.1) / L ^ 2) ^ 2 *
        (Real.exp (-a) - a * Real.exp (-a) *
          (-((1 - q.1 ^ 2) / 4) * Real.cos (2 * q.2) +
            (q.1 / 2 - 1 / 4) * Real.sqrt (1 - q.1 ^ 2) * ρy * Real.cos q.2) +
          500000 * δ ^ 4 * Real.exp (-a / 4))) := by fun_prop
  have hi_r : IntegrableOn (fun q : ℝ × ℝ =>
      bumpEta (2 * H0 ^ 2 * (1 - q.1) / L ^ 2) ^ 2 *
        (Real.exp (-a) - a * Real.exp (-a) *
          (-((1 - q.1 ^ 2) / 4) * Real.cos (2 * q.2) +
            (q.1 / 2 - 1 / 4) * Real.sqrt (1 - q.1 ^ 2) * ρy * Real.cos q.2) +
          500000 * δ ^ 4 * Real.exp (-a / 4)))
      (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) :=
    (hc_rhs.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integral_prod _ (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]),
    MeasureTheory.integral_prod _ (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  have hi_c1 : IntegrableOn (fun θ : ℝ => Real.cos θ) (Ioo (-Real.pi) Real.pi) :=
    (Real.continuous_cos.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hi_c2 : IntegrableOn (fun θ : ℝ => Real.cos (2 * θ)) (Ioo (-Real.pi) Real.pi) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hfin_pi : volume (Ioo (-Real.pi) Real.pi) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hi_ea : IntegrableOn (fun _ : ℝ => Real.exp (-a)) (Ioo (-Real.pi) Real.pi) :=
    integrableOn_const hfin_pi
  have hi_ec : IntegrableOn (fun _ : ℝ => 500000 * δ ^ 4 * Real.exp (-a / 4)) (Ioo (-Real.pi) Real.pi) :=
    integrableOn_const hfin_pi
  have htr_i : IntegrableOn (fun θ : ℝ =>
      a * Real.exp (-a) * (-((1 - t ^ 2) / 4) * Real.cos (2 * θ) +
        (t / 2 - 1 / 4) * Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ)) (Ioo (-Real.pi) Real.pi) :=
    ((hi_c2.const_mul _).add (hi_c1.const_mul _)).const_mul _
  have hsub_tr : IntegrableOn (fun θ : ℝ =>
      Real.exp (-a) - a * Real.exp (-a) * (-((1 - t ^ 2) / 4) * Real.cos (2 * θ) +
        (t / 2 - 1 / 4) * Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ)) (Ioo (-Real.pi) Real.pi) :=
    hi_ea.sub htr_i
  have htrig_eq : ∫ θ in Ioo (-Real.pi) Real.pi,
      (-((1 - t ^ 2) / 4) * Real.cos (2 * θ) +
        (t / 2 - 1 / 4) * Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ) = 0 := by
    have ha1 := integral_add (hi_c2.const_mul (-((1 - t ^ 2) / 4)))
      (hi_c1.const_mul ((t / 2 - 1 / 4) * Real.sqrt (1 - t ^ 2) * ρy))
    rw [ha1, integral_const_mul, integral_const_mul, hcos2, hcos1]; ring
  have hinner_eq : ∫ θ in Ioo (-Real.pi) Real.pi,
      (Real.exp (-a) - a * Real.exp (-a) * (-((1 - t ^ 2) / 4) * Real.cos (2 * θ) +
        (t / 2 - 1 / 4) * Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ) +
        500000 * δ ^ 4 * Real.exp (-a / 4)) =
      (Real.exp (-a) + 500000 * δ ^ 4 * Real.exp (-a / 4)) * (2 * Real.pi) := by
    have ha2 := integral_add hsub_tr hi_ec
    have hs1 := integral_sub hi_ea htr_i
    rw [ha2, hs1, integral_const_mul, htrig_eq,
      setIntegral_const, setIntegral_const,
      Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    simp only [smul_eq_mul, mul_zero, sub_zero]; ring
  dsimp only
  rw [integral_const_mul, hinner_eq, setIntegral_const,
    Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  simp only [smul_eq_mul]; ring

lemma lambert_pair_avg_one {H0 v δ : ℝ} (hH0 : 0 < H0) (hv : 0 < v)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16) (_hδ_def : H0 ^ 2 * v * δ ^ 6 = 1)
    {x y : X} (hx : sphere x) (hy : sphere y) (hxy_ne : x ≠ y)
    (hxy_le : H0 * chord x y ≤ 4 * H0 * δ) :
    let L := H0 * δ
    let r := H0 * chord x y
    (4 * Real.pi * H0 ^ 2 / (Aphi2 * L ^ 2)) *
      ∫ p : X, bumpPhi (lambertAt H0 p x / (L : ℂ)) ^ 2 *
        Real.exp (-v * ‖lambertAt H0 p x - lambertAt H0 p y‖ ^ 2) ∂s2Prob ≤
      Real.exp (-v * r ^ 2) + 500000 * δ ^ 4 * Real.exp (-v * r ^ 2 / 4) := by
  intro L r
  have hL : 0 < L := mul_pos hH0 hδ0
  have hr_pos : 0 < r := mul_pos hH0 (Real.sqrt_pos.mpr (by
    by_contra h0; push Not at h0
    have hs : ∑ i : Fin 3, (x i - y i) ^ 2 = 0 := le_antisymm h0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    apply hxy_ne; ext i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (x j - y j)).mp hs i (Finset.mem_univ i)
    nlinarith))
  have hPn := fun (p u : X) (hp : sphere p) (hu : sphere u) (hpu : -1 < dot p u) => lambertAt_norm_sq hH0 hp hu hpu
  have hPd := fun (p u1 u2 : X) (hp : sphere p) (hu1 : sphere u1) (hu2 : sphere u2)
      (h1 : -1 < dot p u1) (h2 : -1 < dot p u2) => lambertAt_dist_sq hH0 hp hu1 hu2 h1 h2
  -- Choose orthonormal frame sending x ↦ e3 and y ↦ (ρy, 0, dot x y)
  obtain ⟨Ux, hUx⟩ := exists_orth_map hx
  let y1 : X := ofE3 (Ux.symm (toE3 y))
  have hy1_sph : sphere y1 := by
    have hn : ‖toE3 y1‖ = 1 := by
      have : toE3 y1 = Ux.symm (toE3 y) := rfl
      rw [this, Ux.symm.norm_map]
      have := norm_sq_toE3 y; rw [hy] at this; nlinarith [norm_nonneg (toE3 y)]
    have hsq := norm_sq_toE3 y1; rw [hn, one_pow] at hsq; exact hsq.symm
  have hxy_dot : y1 2 = dot x y := by
    have : inner ℝ e3E (toE3 y1) = dot x y := by
      rw [show toE3 y1 = Ux.symm (toE3 y) from rfl, ← Ux.inner_map_map, hUx, Ux.apply_symm_apply, inner_toE3]
    rw [e3E, inner_toE3] at this; simpa [dot, e3, Fin.sum_univ_three] using this
  -- Rotate around e3 in xy-plane so y1 lands at (sin α, 0, cos α)
  let ρy := Real.sqrt (y1 0 ^ 2 + y1 1 ^ 2)
  let cψ : ℝ := if ρy = 0 then 1 else y1 0 / ρy
  let sψ : ℝ := if ρy = 0 then 0 else y1 1 / ρy
  have hcsψ : cψ ^ 2 + sψ ^ 2 = 1 := by
    dsimp only [cψ, sψ]; split_ifs with h0
    · norm_num
    · have hp : ρy ^ 2 = y1 0 ^ 2 + y1 1 ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [h0]; linarith
  -- Compose Ux with z-axis rotation Rz
  let RzM : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![cψ, -sψ, 0], ![sψ, cψ, 0], ![0, 0, 1]]
  have hRz_orth : RzM * RzMᵀ = 1 := by
    ext i j
    change ∑ k : Fin 3, RzM i k * RzM j k = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [RzM] <;> linarith [hcsψ]
  have hRz_orth' : RzMᵀ * RzM = 1 := mul_eq_one_comm.mp hRz_orth
  let Rz : E3 ≃ₗᵢ[ℝ] E3 :=
    { toFun := fun w => toE3 (RzM.mulVec (ofE3 w))
      invFun := fun w => toE3 (RzMᵀ.mulVec (ofE3 w))
      map_add' := fun a c => by ext i; simp [Matrix.mulVec_add, toE3, ofE3]
      map_smul' := fun t a => by ext i; simp [Matrix.mulVec_smul, toE3, ofE3]
      left_inv := fun w => by
        change toE3 (RzMᵀ.mulVec (RzM.mulVec (ofE3 w))) = w
        rw [Matrix.mulVec_mulVec, hRz_orth', Matrix.one_mulVec]; rfl
      right_inv := fun w => by
        change toE3 (RzM.mulVec (RzMᵀ.mulVec (ofE3 w))) = w
        rw [Matrix.mulVec_mulVec, hRz_orth, Matrix.one_mulVec]; rfl
      norm_map' := fun w => by
        have hsq : ‖toE3 (RzM.mulVec (ofE3 w))‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [norm_sq_toE3]; change dotProduct (RzM.mulVec (ofE3 w)) (RzM.mulVec (ofE3 w)) = _
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hRz_orth', Matrix.vecMul_one]
          change dot (ofE3 w) (ofE3 w) = ‖w‖ ^ 2; rw [← norm_sq_toE3]; rfl
        have hnn : 0 ≤ ‖toE3 (RzM.mulVec (ofE3 w))‖ := norm_nonneg _
        have hnw : 0 ≤ ‖w‖ := norm_nonneg _
        exact le_antisymm (le_of_sq_le_sq hsq.le hnw) (le_of_sq_le_sq hsq.symm.le hnn) }
  let U : E3 ≃ₗᵢ[ℝ] E3 := Rz.trans Ux
  have hU_e3 : U e3E = toE3 x := by
    change Ux (Rz e3E) = toE3 x
    have : Rz e3E = e3E := by
      ext i; fin_cases i
      · show (RzM.mulVec e3) 0 = e3 0; simp [RzM, e3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · show (RzM.mulVec e3) 1 = e3 1; simp [RzM, e3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · show (RzM.mulVec e3) 2 = e3 2; simp [RzM, e3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [this, hUx]
  have hU_y : U (toE3 ![ρy, 0, dot x y]) = toE3 y := by
    have : Rz (toE3 ![ρy, 0, dot x y]) = toE3 y1 := by
      ext i; fin_cases i
      · show (RzM.mulVec ![ρy, 0, dot x y]) 0 = y1 0
        simp only [RzM, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        dsimp only [cψ]; split_ifs with h0
        · have hy0 : y1 0 ^ 2 + y1 1 ^ 2 = 0 := by
            have := Real.sq_sqrt (add_nonneg (sq_nonneg (y1 0)) (sq_nonneg (y1 1)))
            change ρy ^ 2 = _ at this; rw [h0] at this; linarith
          have : y1 0 = 0 := by nlinarith [sq_nonneg (y1 0), sq_nonneg (y1 1)]
          rw [h0]; simp [this]
        · rw [mul_zero, zero_mul, add_zero, add_zero, div_mul_cancel₀ _ h0]
      · show (RzM.mulVec ![ρy, 0, dot x y]) 1 = y1 1
        simp only [RzM, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        dsimp only [sψ]; split_ifs with h0
        · have hy0 : y1 0 ^ 2 + y1 1 ^ 2 = 0 := by
            have := Real.sq_sqrt (add_nonneg (sq_nonneg (y1 0)) (sq_nonneg (y1 1)))
            change ρy ^ 2 = _ at this; rw [h0] at this; linarith
          have : y1 1 = 0 := by nlinarith [sq_nonneg (y1 0), sq_nonneg (y1 1)]
          rw [h0]; simp [this]
        · rw [mul_zero, zero_mul, add_zero, add_zero, div_mul_cancel₀ _ h0]
      · show (RzM.mulVec ![ρy, 0, dot x y]) 2 = y1 2
        simp only [RzM, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        linarith [hxy_dot]
    change Ux (Rz (toE3 ![ρy, 0, dot x y])) = toE3 y
    rw [this, show toE3 y1 = Ux.symm (toE3 y) from rfl, Ux.apply_symm_apply]
  -- Change variables p = U(cyl(t, θ))!
  let P : X → X → ℂ := lambertAt H0
  let rotX : X → X := fun q => ofE3 (U (toE3 q))
  have hmap := s2Prob_map_orth U
  let g_p : X → ℝ := fun p => bumpPhi (P p x / (L : ℂ)) ^ 2 * Real.exp (-v * ‖P p x - P p y‖ ^ 2)
  have hg_meas : AEStronglyMeasurable g_p s2Prob :=
    (lambert_pair_meas H0 L v x y).aestronglyMeasurable
  have hchg : ∫ p : X, g_p p ∂s2Prob = ∫ q : X, g_p (rotX q) ∂s2Prob := by
    have hrm : Measurable rotX :=
      (EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
        (U.continuous.comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous) |>.measurable
    have hmap_eq : s2Prob.map rotX = s2Prob := hmap
    have hm_int : AEStronglyMeasurable g_p (s2Prob.map rotX) := hmap_eq.symm ▸ hg_meas
    have h := integral_map hrm.aemeasurable hm_int
    rwa [hmap_eq] at h
  -- On support of `bumpPhi (P (rotX q) x / L)`, we have `H0 * chord (rotX q) x ≤ L`, i.e., `1 - δ^2/2 ≤ q 2`!
  let t0 : ℝ := 1 - δ ^ 2 / 2
  have ht0_pos : 1 / 2 < t0 := by dsimp only [t0]; nlinarith
  have hpt_bd : ∀ q ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
      let t := q.1; let θ := q.2
      let u1 := 1 - t
      let d := t * (1 - dot x y) - Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ
      let u2 := u1 + d
      let w_val := bumpEta (2 * H0 ^ 2 * (1 - t) / L ^ 2)
      let A := if t0 ≤ t then ‖P (rotX (cyl q)) x - P (rotX (cyl q)) y‖ ^ 2 / r ^ 2 else 1
      g_p (rotX (cyl q)) ≤
        w_val ^ 2 * (Real.exp (-v * r ^ 2) *
          (1 - v * r ^ 2 * (A - 1)) +
          (1 / 2 : ℝ) * (v * r ^ 2) ^ 2 * (A - 1) ^ 2 * Real.exp (-v * r ^ 2 / 2)) :=
    fun ⟨t, θ⟩ ⟨ht, _⟩ => lambert_pair_pt_bound hH0 hv hδ0 hδ1 hx hy hy1_sph hxy_dot hxy_le hr_pos hU_e3 hU_y ht
  -- Integrate the exact pointwise bound over θ ∈ (-π, π) (where cos θ and cos 2θ vanish identically!)
  have h1_xy : 1 - dot x y = r ^ 2 / (2 * H0 ^ 2) := by
    have := chord_sq_sphere hx hy; dsimp only [r]; rw [mul_pow, this]; field_simp [hH0.ne']
  have hρy_sq : ρy ^ 2 = (r / H0) ^ 2 * (1 - r ^ 2 / (4 * H0 ^ 2)) := by
    have hs : y1 0 ^ 2 + y1 1 ^ 2 = 1 - y1 2 ^ 2 := by
      simp only [sphere, dot, Fin.sum_univ_three] at hy1_sph; linarith
    rw [show ρy ^ 2 = y1 0 ^ 2 + y1 1 ^ 2 from Real.sq_sqrt (by positivity), hs, hxy_dot]
    have : dot x y = 1 - r ^ 2 / (2 * H0 ^ 2) := by linarith
    rw [this]; ring
  set a := v * r ^ 2
  have ha_nn : 0 ≤ a := by positivity
  have hcoef_exp : 1873 * a * Real.exp (-a) + 1352 * a ^ 2 * Real.exp (-a / 2) ≤
      500000 * Real.exp (-a / 4) := by
    have he1 : 3 * a / 4 ≤ Real.exp (3 * a / 4) := by linarith [Real.add_one_le_exp (3 * a / 4)]
    have h1 : a * Real.exp (-a) ≤ (4 / 3 : ℝ) * Real.exp (-a / 4) := by
      calc a * Real.exp (-a) = (4 / 3 : ℝ) * (3 * a / 4) * Real.exp (-(3 * a / 4)) * Real.exp (-a / 4) := by
            rw [mul_assoc ((4 / 3 : ℝ) * _), ← Real.exp_add, show -(3 * a / 4) + -a / 4 = -a by ring]; ring
        _ ≤ (4 / 3 : ℝ) * Real.exp (3 * a / 4) * Real.exp (-(3 * a / 4)) * Real.exp (-a / 4) := by gcongr
        _ = (4 / 3 : ℝ) * Real.exp (-a / 4) := by
            rw [mul_assoc (4 / 3 : ℝ), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have he2 : a / 8 ≤ Real.exp (a / 8) := by linarith [Real.add_one_le_exp (a / 8)]
    have h2 : a ^ 2 * Real.exp (-a / 2) ≤ 64 * Real.exp (-a / 4) := by
      have hsq : (a / 8) ^ 2 ≤ Real.exp (a / 4) := by
        have := pow_le_pow_left₀ (by positivity) he2 2
        rw [← Real.exp_nat_mul] at this
        push_cast at this
        rwa [show (2 : ℝ) * (a / 8) = a / 4 by ring] at this
      calc a ^ 2 * Real.exp (-a / 2) = 64 * (a / 8) ^ 2 * Real.exp (-(a / 4)) * Real.exp (-a / 4) := by
            rw [mul_assoc (64 * _), ← Real.exp_add, show -(a / 4) + -a / 4 = -a / 2 by ring]; ring
        _ ≤ 64 * Real.exp (a / 4) * Real.exp (-(a / 4)) * Real.exp (-a / 4) := by gcongr
        _ = 64 * Real.exp (-a / 4) := by
            rw [mul_assoc (64 : ℝ), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    nlinarith [Real.exp_pos (-a / 4)]
  have hpt_trig : ∀ q ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
      let t := q.1; let θ := q.2
      let w_val := bumpEta (2 * H0 ^ 2 * (1 - t) / L ^ 2)
      let trig := -((1 - t ^ 2) / 4) * Real.cos (2 * θ) + (t / 2 - 1 / 4) * Real.sqrt (1 - t ^ 2) * ρy * Real.cos θ
      g_p (rotX (cyl q)) ≤
        w_val ^ 2 * (Real.exp (-a) - a * Real.exp (-a) * trig + 500000 * δ ^ 4 * Real.exp (-a / 4)) :=
    fun ⟨t, θ⟩ ⟨ht, _⟩ => lambert_pair_trig_bound hH0 hv hδ0 hδ1 hx hy hy1_sph hxy_dot hxy_le hr_pos hU_e3 hU_y hcoef_exp ht
  have hrot_m : Measurable rotX :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
      (U.continuous.comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous)).measurable
  have hrot_meas_g : AEStronglyMeasurable (fun q : X => g_p (rotX q)) s2Prob :=
    ((lambert_pair_meas H0 L v x y).comp hrot_m).aestronglyMeasurable
  rw [hchg, integral_s2Prob hrot_meas_g]
  have hi_l : IntegrableOn (fun q : ℝ × ℝ => g_p (rotX (cyl q)))
      (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
    have hfin : volume (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hc1 : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) volume :=
      integrableOn_const hfin
    refine Integrable.mono' hc1 ?_ (ae_of_all _ fun q => by
      dsimp only [g_p]
      have hnn : 0 ≤ bumpPhi (P (rotX (cyl q)) x / (L : ℂ)) ^ 2 *
          Real.exp (-v * ‖P (rotX (cyl q)) x - P (rotX (cyl q)) y‖ ^ 2) :=
        mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      have h1 : bumpPhi (P (rotX (cyl q)) x / (L : ℂ)) ^ 2 ≤ 1 :=
        pow_le_one₀ (bumpPhi_nonneg _) (bumpPhi_le_one _)
      have h2 : Real.exp (-v * ‖P (rotX (cyl q)) x - P (rotX (cyl q)) y‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith only [hv, sq_nonneg ‖P (rotX (cyl q)) x - P (rotX (cyl q)) y‖])
      exact (mul_le_mul h1 h2 (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have hrot_meas : Measurable (fun q : ℝ × ℝ => rotX (cyl q)) :=
      ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
        (U.continuous.comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous)).measurable.comp cyl_measurable
    have hm1 : Measurable (fun q : ℝ × ℝ => P (rotX (cyl q)) x) :=
      (lambertAt_measurable_right H0 x).comp hrot_meas
    have hm2 : Measurable (fun q : ℝ × ℝ => P (rotX (cyl q)) y) :=
      (lambertAt_measurable_right H0 y).comp hrot_meas
    exact (((bumpPhi_continuous.measurable.comp (hm1.div_const (L : ℂ))).pow_const 2).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul ((hm1.sub hm2).norm.pow_const 2)))).aestronglyMeasurable
  have hc_rhs : Continuous (fun q : ℝ × ℝ =>
      bumpEta (2 * H0 ^ 2 * (1 - q.1) / L ^ 2) ^ 2 *
        (Real.exp (-a) - a * Real.exp (-a) *
          (-((1 - q.1 ^ 2) / 4) * Real.cos (2 * q.2) +
            (q.1 / 2 - 1 / 4) * Real.sqrt (1 - q.1 ^ 2) * ρy * Real.cos q.2) +
          500000 * δ ^ 4 * Real.exp (-a / 4))) := by
    have he : Continuous bumpEta := continuous_iff_continuousAt.mpr fun t => (bumpEta_hasDerivAt t).continuousAt
    fun_prop
  have hi_r : IntegrableOn (fun q : ℝ × ℝ =>
      bumpEta (2 * H0 ^ 2 * (1 - q.1) / L ^ 2) ^ 2 *
        (Real.exp (-a) - a * Real.exp (-a) *
          (-((1 - q.1 ^ 2) / 4) * Real.cos (2 * q.2) +
            (q.1 / 2 - 1 / 4) * Real.sqrt (1 - q.1 ^ 2) * ρy * Real.cos q.2) +
          500000 * δ ^ 4 * Real.exp (-a / 4)))
      (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) :=
    (hc_rhs.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hmono := setIntegral_mono_on hi_l hi_r (measurableSet_Ioo.prod measurableSet_Ioo) hpt_trig
  have hrhs_eq := lambert_pair_avg_rhs (H0 := H0) (L := L) (δ := δ) (a := a) (ρy := ρy)
  rw [hrhs_eq] at hmono
  have hnorm_w := lambert_w_sq_norm hH0 hL hδ1 rfl
  have hfac_nn : 0 ≤ 4 * Real.pi * H0 ^ 2 / (Aphi2 * L ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg H0))
      (mul_pos Aphi2_pos (sq_pos_of_pos hL)).le
  calc (4 * Real.pi * H0 ^ 2 / (Aphi2 * L ^ 2)) *
        ((4 * Real.pi)⁻¹ * ∫ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, g_p (rotX (cyl q)))
      ≤ (4 * Real.pi * H0 ^ 2 / (Aphi2 * L ^ 2)) *
        ((4 * Real.pi)⁻¹ * ((Real.exp (-a) + 500000 * δ ^ 4 * Real.exp (-a / 4)) *
          ∫ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, bumpEta (2 * H0 ^ 2 * (1 - q.1) / L ^ 2) ^ 2)) := by
          gcongr
    _ = (Real.exp (-a) + 500000 * δ ^ 4 * Real.exp (-a / 4)) *
        ((4 * Real.pi * H0 ^ 2 / (Aphi2 * L ^ 2)) *
          ((4 * Real.pi)⁻¹ * ∫ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, bumpEta (2 * H0 ^ 2 * (1 - q.1) / L ^ 2) ^ 2)) := by ring
    _ = Real.exp (-a) + 500000 * δ ^ 4 * Real.exp (-a / 4) := by
          rw [hnorm_w]; field_simp [Real.pi_ne_zero, hH0.ne', Aphi2_pos.ne', hL.ne']
    _ = Real.exp (-v * r ^ 2) + 500000 * δ ^ 4 * Real.exp (-v * r ^ 2 / 4) := by
          dsimp only [a]; ring_nf


end GeoSmoothMellin
