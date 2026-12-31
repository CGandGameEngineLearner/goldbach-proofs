import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.LowGaussian
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.MidAux
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.MidGaussian

/-!
  Intermediate Gaussian parameter bound (LB5, LB7, LB8) via exact Lambert
  equal-area distortion averaging and spherical packing.
  Follows EDGE-Public D1/paper.md section LB3.
-/

noncomputable section
namespace GeoSmoothMellin

open GeoCD MeasureTheory Set Filter Topology Real
open scoped BigOperators Classical ENNReal RealInnerProductSpace Matrix

/-- Lambert equal-area projection `S^2 \ {-e3} → ℂ` scaled by `H0`:
    `P(x) = H0 * √(2 / (1 + x 2)) * (x 0 + i x 1)`. -/
def lambertC (H0 : ℝ) (x : X) : ℂ :=
  let s := Real.sqrt ((1 + x 2) / 2)
  ⟨H0 * (x 0 / s), H0 * (x 1 / s)⟩

/-- Exact planar distance-squared identity for `lambertC`. -/
lemma lambertC_dist_sq {H0 : ℝ} (hH0 : 0 < H0) {x y : X}
    (hx : sphere x) (hy : sphere y) (hpx : -1 < x 2) (hpy : -1 < y 2) :
    let s1 := Real.sqrt ((1 + x 2) / 2)
    let s2 := Real.sqrt ((1 + y 2) / 2)
    ‖lambertC H0 x - lambertC H0 y‖ ^ 2 =
      (H0 * chord x y) ^ 2 / (s1 * s2) -
        4 * H0 ^ 2 * (s1 - s2) ^ 2 * (1 + s1 * s2) / (s1 * s2) := by
  intro s1 s2
  have hs1p : 0 < s1 := Real.sqrt_pos.mpr (by linarith)
  have hs2p : 0 < s2 := Real.sqrt_pos.mpr (by linarith)
  have hs1q : s1 ^ 2 = (1 + x 2) / 2 := Real.sq_sqrt (by linarith)
  have hs2q : s2 ^ 2 = (1 + y 2) / 2 := Real.sq_sqrt (by linarith)
  have hxy1 : x 0 ^ 2 + x 1 ^ 2 = 1 - x 2 ^ 2 := by
    simp only [sphere, dot, Fin.sum_univ_three] at hx; linarith
  have hxy2 : y 0 ^ 2 + y 1 ^ 2 = 1 - y 2 ^ 2 := by
    simp only [sphere, dot, Fin.sum_univ_three] at hy; linarith
  have hch : chord x y ^ 2 = 2 - 2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) := by
    unfold chord; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [sphere, dot, Fin.sum_univ_three] at hx hy ⊢; linarith
  have hx01 : x 0 ^ 2 + x 1 ^ 2 = 4 * s1 ^ 2 * (1 - s1 ^ 2) := by nlinarith
  have hy01 : y 0 ^ 2 + y 1 ^ 2 = 4 * s2 ^ 2 * (1 - s2 ^ 2) := by nlinarith
  have hdot : x 2 = 2 * s1 ^ 2 - 1 := by linarith
  have hdot2 : y 2 = 2 * s2 ^ 2 - 1 := by linarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre_sub : (lambertC H0 x - lambertC H0 y).re = H0 * (x 0 / s1) - H0 * (y 0 / s2) := rfl
  have him_sub : (lambertC H0 x - lambertC H0 y).im = H0 * (x 1 / s1) - H0 * (y 1 / s2) := rfl
  rw [hre_sub, him_sub, mul_pow, hch, hdot, hdot2]
  field_simp [hs1p.ne', hs2p.ne']
  linear_combination s2 ^ 2 * hx01 + s1 ^ 2 * hy01

/-- Norm-squared of `lambertC H0 x` equals `(H0 * chord e3 x)^2` identically! -/
lemma lambertC_norm_sq {H0 : ℝ} (hH0 : 0 < H0) {x : X} (hx : sphere x) (hpx : -1 < x 2) :
    ‖lambertC H0 x‖ ^ 2 = (H0 * chord e3 x) ^ 2 := by
  have hs : Real.sqrt ((1 + x 2) / 2) ^ 2 = (1 + x 2) / 2 := Real.sq_sqrt (by linarith)
  have hsp : 0 < Real.sqrt ((1 + x 2) / 2) := Real.sqrt_pos.mpr (by linarith)
  have hxy : x 0 ^ 2 + x 1 ^ 2 = (1 - x 2) * (1 + x 2) := by
    simp only [sphere, dot, Fin.sum_univ_three] at hx; nlinarith
  have hch : chord e3 x ^ 2 = 2 * (1 - x 2) := by
    unfold chord; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [sphere, dot, e3, Fin.sum_univ_three] at hx ⊢; norm_num; linarith
  rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, hch]
  dsimp only [lambertC]
  field_simp [hsp.ne']
  nlinarith [hs, hxy]

/-- Area-preserving pushforward of `s2Prob` (on `S^2 \ {-e3}`) under `lambertC H0`:
    `∫ y, g (lambertC H0 y) ∂s2Prob = (4 * π * H0 ^ 2)⁻¹ * ∫ z : ℂ, g z` for `g` supported in `ball 0 (2 * H0)`! -/
lemma integral_s2Prob_lambertC {H0 : ℝ} (hH0 : 0 < H0) {g : ℂ → ℝ}
    (hg_cont : Continuous g) (hg_supp : ∀ z : ℂ, 2 * H0 ≤ ‖z‖ → g z = 0) :
    ∫ y : X, g (lambertC H0 y) ∂s2Prob = (4 * Real.pi * H0 ^ 2)⁻¹ * ∫ z : ℂ, g z := by
  -- Use cylindrical coordinates `(t, θ) ∈ (-1, 1) × (-π, π)` -> `z = H0 * √(2(1-t)) * exp(i θ)`
  -- Jacobian of `(t, θ) ↦ (ρ cos θ, ρ sin θ)` is `|-H0^2| = H0^2`!
  have hlam_m : Measurable (lambertC H0) := by
    have hr : Measurable (fun x : X => H0 * (x 0 / Real.sqrt ((1 + x 2) / 2))) := by fun_prop
    have hi : Measurable (fun x : X => H0 * (x 1 / Real.sqrt ((1 + x 2) / 2))) := by fun_prop
    have heq : lambertC H0 = fun x : X =>
        Complex.measurableEquivRealProd.symm (H0 * (x 0 / Real.sqrt ((1 + x 2) / 2)),
          H0 * (x 1 / Real.sqrt ((1 + x 2) / 2))) := by
      funext x; apply Complex.ext <;> simp [lambertC]
    rw [heq]; exact Complex.measurableEquivRealProd.symm.measurable.comp (hr.prodMk hi)
  have hcyl : ∫ y : X, g (lambertC H0 y) ∂s2Prob =
      (4 * Real.pi)⁻¹ * ∫ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
        g ⟨H0 * Real.sqrt (2 * (1 - q.1)) * Real.cos q.2,
           H0 * Real.sqrt (2 * (1 - q.1)) * Real.sin q.2⟩ := by
    rw [show (fun y : X => g (lambertC H0 y)) = g ∘ lambertC H0 from rfl,
      integral_s2Prob (hg_cont.measurable.comp hlam_m).aestronglyMeasurable, smul_eq_mul]
    have hcongr : ∀ q ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
        g (lambertC H0 (cyl q)) =
          g ⟨H0 * Real.sqrt (2 * (1 - q.1)) * Real.cos q.2,
             H0 * Real.sqrt (2 * (1 - q.1)) * Real.sin q.2⟩ := by
      rintro ⟨t, θ⟩ ⟨ht, _⟩
      congr 1
      have hs : Real.sqrt ((1 + t) / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [ht.1])).ne'
      have hs2 : Real.sqrt (1 - t ^ 2) = Real.sqrt (1 - t) * Real.sqrt (1 + t) := by
        rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.sqrt_mul (by linarith [ht.2])]
      have hrat : Real.sqrt (1 - t ^ 2) / Real.sqrt ((1 + t) / 2) = Real.sqrt (2 * (1 - t)) := by
        rw [hs2, Real.sqrt_div (by linarith [ht.1]), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hp : Real.sqrt (1 + t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [ht.1])).ne'
        have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
        field_simp [hp, h2]
      apply Complex.ext
      · simp only [lambertC, cyl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [show H0 * (Real.sqrt (1 - t ^ 2) * Real.cos θ / Real.sqrt ((1 + t) / 2)) =
            H0 * (Real.sqrt (1 - t ^ 2) / Real.sqrt ((1 + t) / 2)) * Real.cos θ by ring, hrat]
      · simp only [lambertC, cyl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [show H0 * (Real.sqrt (1 - t ^ 2) * Real.sin θ / Real.sqrt ((1 + t) / 2)) =
            H0 * (Real.sqrt (1 - t ^ 2) / Real.sqrt ((1 + t) / 2)) * Real.sin θ by ring, hrat]
    change (4 * Real.pi)⁻¹ * ∫ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, g (lambertC H0 (cyl q)) = _
    rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hcongr]
  -- Apply change of variables `LF : Fin 2 → ℝ → Fin 2 → ℝ` with `|det D LF| = H0^2`!
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.funUnique (Fin 1) ℝ))
  have hmp2 : MeasurePreserving e2 volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
      ((MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ))
  let D : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
  let S : Set (Fin 2 → ℝ) := e2 ⁻¹' D
  let Lmap : ℝ × ℝ → ℂ := fun q =>
    ⟨H0 * Real.sqrt (2 * (1 - q.1)) * Real.cos q.2,
     H0 * Real.sqrt (2 * (1 - q.1)) * Real.sin q.2⟩
  let LF : (Fin 2 → ℝ) → ℂ := fun x => Lmap (e2 x)
  have hL_inj : InjOn Lmap D := by
    rintro ⟨t1, θ1⟩ ⟨ht1, hθ1⟩ ⟨t2, θ2⟩ ⟨ht2, hθ2⟩ heq
    have hr1 : 0 < H0 * Real.sqrt (2 * (1 - t1)) := mul_pos hH0 (Real.sqrt_pos.mpr (by linarith [ht1.2]))
    have hr2 : 0 < H0 * Real.sqrt (2 * (1 - t2)) := mul_pos hH0 (Real.sqrt_pos.mpr (by linarith [ht2.2]))
    have hre : H0 * Real.sqrt (2 * (1 - t1)) * Real.cos θ1 = H0 * Real.sqrt (2 * (1 - t2)) * Real.cos θ2 :=
      congrArg Complex.re heq
    have him : H0 * Real.sqrt (2 * (1 - t1)) * Real.sin θ1 = H0 * Real.sqrt (2 * (1 - t2)) * Real.sin θ2 :=
      congrArg Complex.im heq
    have hnsq : (H0 * Real.sqrt (2 * (1 - t1))) ^ 2 = (H0 * Real.sqrt (2 * (1 - t2))) ^ 2 := by
      have h1 : (H0 * Real.sqrt (2 * (1 - t1)) * Real.cos θ1) ^ 2 +
          (H0 * Real.sqrt (2 * (1 - t1)) * Real.sin θ1) ^ 2 =
          (H0 * Real.sqrt (2 * (1 - t2)) * Real.cos θ2) ^ 2 +
          (H0 * Real.sqrt (2 * (1 - t2)) * Real.sin θ2) ^ 2 := by rw [hre, him]
      have h2 := Real.cos_sq_add_sin_sq θ1
      have h3 := Real.cos_sq_add_sin_sq θ2
      linear_combination h1 - (H0 * Real.sqrt (2 * (1 - t1))) ^ 2 * h2 +
        (H0 * Real.sqrt (2 * (1 - t2))) ^ 2 * h3
    have hreq : H0 * Real.sqrt (2 * (1 - t1)) = H0 * Real.sqrt (2 * (1 - t2)) := by nlinarith
    have hteq : t1 = t2 := by
      have hs : Real.sqrt (2 * (1 - t1)) ^ 2 = Real.sqrt (2 * (1 - t2)) ^ 2 := by
        rw [show Real.sqrt (2 * (1 - t1)) = Real.sqrt (2 * (1 - t2)) by nlinarith]
      rw [Real.sq_sqrt (by linarith [ht1.2]), Real.sq_sqrt (by linarith [ht2.2])] at hs; linarith
    have hcos : Real.cos θ1 = Real.cos θ2 := by rw [hreq] at hre; exact mul_left_cancel₀ hr2.ne' hre
    have hsin : Real.sin θ1 = Real.sin θ2 := by rw [hreq] at him; exact mul_left_cancel₀ hr2.ne' him
    have hθeq : θ1 = θ2 := by
      have harg : Complex.exp ((θ1 : ℂ) * Complex.I) = Complex.exp ((θ2 : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp [hcos, hsin]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp harg
      have hki : θ1 = θ2 + k * (2 * Real.pi) := by
        have := congrArg Complex.im hk; simp at this; linarith
      have hk0 : k = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith [hθ1.1, hθ2.2, Real.pi_pos]
        · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
          nlinarith [hθ1.2, hθ2.1, Real.pi_pos]
      rw [hk0] at hki; simpa using hki
    exact Prod.ext hteq hθeq
  let LFr : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => e2.symm (cEquiv (LF x))
  have hLFr_inj : InjOn LFr S := fun x1 h1 x2 h2 heq =>
    e2.injective (hL_inj h1 h2 (cEquiv.injective (e2.symm.injective heq)))
  have hSm : MeasurableSet S := e2.measurable (measurableSet_Ioo.prod measurableSet_Ioo)
  have hcov : ∫ x in S, g (LF x) = (H0 ^ 2)⁻¹ * ∫ y in LFr '' S, g (cEquiv.symm (e2 y)) := by
    let JM : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun x =>
      ![![-H0 / Real.sqrt (2 * (1 - x 0)) * Real.cos (x 1),
          -H0 * Real.sqrt (2 * (1 - x 0)) * Real.sin (x 1)],
        ![-H0 / Real.sqrt (2 * (1 - x 0)) * Real.sin (x 1),
           H0 * Real.sqrt (2 * (1 - x 0)) * Real.cos (x 1)]]
    have hfd : ∀ x ∈ S, HasFDerivAt LFr (Matrix.toLin' (JM x)).toContinuousLinearMap x := by
      intro x hx
      have ht_lt : x 0 < 1 := hx.1.2
      have hpos : 0 < 2 * (1 - x 0) := by linarith
      have hs_pos : 0 < Real.sqrt (2 * (1 - x 0)) := Real.sqrt_pos.mpr hpos
      let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
      have hρ : HasFDerivAt (fun u : Fin 2 → ℝ => H0 * Real.sqrt (2 * (1 - u 0)))
          ((-H0 / Real.sqrt (2 * (1 - x 0))) • p0) x := by
        have hsub : HasFDerivAt (fun u : Fin 2 → ℝ => 2 * (1 - u 0)) ((-2 : ℝ) • p0) x :=
          (((hasFDerivAt_const (1 : ℝ) x).sub (p0.hasFDerivAt (x := x))).const_mul 2).congr_fderiv
            (by ext v; simp [p0])
        exact (((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x hsub).const_mul H0).congr_fderiv
          (by ext v; simp [p0]; field_simp [hs_pos.ne'])
      have hcos : HasFDerivAt (fun u : Fin 2 → ℝ => Real.cos (u 1)) (-Real.sin (x 1) • p1) x := by
        have := (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x (p1.hasFDerivAt (x := x))
        exact this.congr_fderiv (by ext v; simp [p1])
      have hsin : HasFDerivAt (fun u : Fin 2 → ℝ => Real.sin (u 1)) (Real.cos (x 1) • p1) x := by
        have := (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x (p1.hasFDerivAt (x := x))
        exact this.congr_fderiv (by ext v; simp [p1])
      have hpi : HasFDerivAt LFr
          (ContinuousLinearMap.pi fun i : Fin 2 =>
            (ContinuousLinearMap.proj i).comp (Matrix.toLin' (JM x)).toContinuousLinearMap) x := by
        rw [hasFDerivAt_pi]; intro i; fin_cases i
        · exact (hρ.mul hcos).congr_fderiv (by
            ext v
            change (H0 * Real.sqrt (2 * (1 - x 0))) * (-Real.sin (x 1) * v 1) +
                Real.cos (x 1) * (-H0 / Real.sqrt (2 * (1 - x 0)) * v 0) =
              (Matrix.toLin' (JM x) v) 0
            rw [Matrix.toLin'_apply]
            simp only [JM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
            ring)
        · exact (hρ.mul hsin).congr_fderiv (by
            ext v
            change (H0 * Real.sqrt (2 * (1 - x 0))) * (Real.cos (x 1) * v 1) +
                Real.sin (x 1) * (-H0 / Real.sqrt (2 * (1 - x 0)) * v 0) =
              (Matrix.toLin' (JM x) v) 1
            rw [Matrix.toLin'_apply]
            simp only [JM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
            ring)
      exact hpi.congr_fderiv (by ext v i; simp)
    have hdet : ∀ x ∈ S, |(Matrix.toLin' (JM x)).toContinuousLinearMap.det| = H0 ^ 2 := by
      intro x hx
      have ht_lt : x 0 < 1 := hx.1.2
      have hs : Real.sqrt (2 * (1 - x 0)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      change |LinearMap.det (Matrix.toLin' (JM x))| = H0 ^ 2
      rw [LinearMap.det_toLin', Matrix.det_fin_two]
      simp only [JM, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcs := Real.cos_sq_add_sin_sq (x 1)
      have hval : -H0 / Real.sqrt (2 * (1 - x 0)) * Real.cos (x 1) * (H0 * Real.sqrt (2 * (1 - x 0)) * Real.cos (x 1)) -
          -H0 * Real.sqrt (2 * (1 - x 0)) * Real.sin (x 1) * (-H0 / Real.sqrt (2 * (1 - x 0)) * Real.sin (x 1)) =
          -(H0 ^ 2) := by field_simp [hs]; nlinarith [hcs]
      rw [hval, abs_neg, abs_of_nonneg (sq_nonneg _)]
    have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hSm
      (fun x hx => (hfd x hx).hasFDerivWithinAt) hLFr_inj (fun y => g (cEquiv.symm (e2 y)))
    rw [hchg]
    have h1' : (∫ x in S, |(Matrix.toLin' (JM x)).toContinuousLinearMap.det| • g (cEquiv.symm (e2 (LFr x)))) =
        H0 ^ 2 * ∫ x in S, g (LF x) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun hSm fun x hx => ?_
      rw [hdet x hx, smul_eq_mul]; simp [LFr]
    rw [h1', inv_mul_cancel_left₀ (pow_pos hH0 2).ne']
  -- Image `cEquiv.symm (e2 '' (LFr '' S))` covers `ball 0 (2 * H0)` up to measure-zero negative real axis!
  have himg_ae : (fun z : ℂ => g z) =ᵐ[volume]
      (Lmap '' D).indicator g := by
    have hbad : volume ({z : ℂ | z.im = 0 ∧ z.re ≤ 0}) = 0 := by
      have hsub : {z : ℂ | z.im = 0 ∧ z.re ≤ 0} ⊆ cEquiv ⁻¹' (univ ×ˢ ({0} : Set ℝ)) := by
        intro z hz; exact ⟨mem_univ _, hz.1⟩
      refine measure_mono_null hsub ?_
      rw [cEquiv_mp.measure_preimage (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    filter_upwards [compl_mem_ae_iff.mpr hbad] with z hz
    by_cases hn : ‖z‖ < 2 * H0
    · have hmem : z ∈ Lmap '' D := by
        let ρ := ‖z‖
        let t := 1 - ρ ^ 2 / (2 * H0 ^ 2)
        have hρ0 : 0 < ρ := by
          by_contra h0; push Not at h0
          have : z = 0 := norm_eq_zero.mp (le_antisymm h0 (norm_nonneg z))
          exact hz (by simp [this])
        have ht : t ∈ Ioo (-1 : ℝ) 1 := by
          constructor
          · dsimp only [t]
            have hlt : ρ ^ 2 < 4 * H0 ^ 2 := by
              have := pow_lt_pow_left₀ hn hρ0.le two_ne_zero; linarith
            have : ρ ^ 2 / (2 * H0 ^ 2) < 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
            linarith
          · dsimp only [t]
            have hpos : 0 < ρ ^ 2 / (2 * H0 ^ 2) := by positivity
            linarith
        have hnot_neg : ¬ (z.re ≤ 0 ∧ z.im = 0) := fun h => hz ⟨h.2, h.1⟩
        let θ := Complex.arg z
        have hθ : θ ∈ Ioo (-Real.pi) Real.pi := by
          refine ⟨Complex.neg_pi_lt_arg z,
            lt_of_le_of_ne (Complex.arg_le_pi z) fun heq => hnot_neg ?_⟩
          exact (Complex.arg_eq_pi_iff.mp heq).imp le_of_lt id
        refine ⟨(t, θ), ⟨ht, hθ⟩, ?_⟩
        have hρ_eq : H0 * Real.sqrt (2 * (1 - t)) = ρ := by
          have : 2 * (1 - t) = (ρ / H0) ^ 2 := by dsimp only [t]; field_simp [hH0.ne']; ring
          rw [this, Real.sqrt_sq (div_nonneg hρ0.le hH0.le), mul_div_cancel₀ _ hH0.ne']
        apply Complex.ext
        · dsimp only [Lmap]; rw [hρ_eq, Complex.cos_arg (fun h0 => hρ0.ne' (by simp [ρ, h0]))]
          exact mul_div_cancel₀ _ hρ0.ne'
        · dsimp only [Lmap]; rw [hρ_eq, Complex.sin_arg]; exact mul_div_cancel₀ _ hρ0.ne'
      rw [indicator_of_mem hmem]
    · push Not at hn
      rw [hg_supp z hn]
      by_cases hm : z ∈ Lmap '' D
      · rw [indicator_of_mem hm, hg_supp z hn]
      · rw [indicator_of_notMem hm]
  rw [hcyl]
  have hlhs : ∫ q in D, g (Lmap q) = ∫ x in S, g (LF x) := by
    rw [← hmp2.setIntegral_preimage_emb e2.measurableEmbedding (fun q => g (Lmap q)) D]
  rw [hlhs, hcov]
  have hrhs : ∫ y in LFr '' S, g (cEquiv.symm (e2 y)) = ∫ z : ℂ, g z := by
    have hpre : e2 ⁻¹' (cEquiv '' (Lmap '' D)) = LFr '' S := by
      ext y; simp only [mem_preimage, mem_image, LFr, LF, S]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, hy⟩; exact ⟨e2.symm q, by simpa using hq, by simp [hy]⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨Lmap (e2 x), ⟨e2 x, hx, rfl⟩, by simp⟩
    have hm_img : MeasurableSet (Lmap '' D) := by
      have hLFr_cont : Continuous LFr := by
        have h1 : Continuous (fun x : Fin 2 → ℝ => H0 * Real.sqrt (2 * (1 - x 0))) := by fun_prop
        have hLF_c : Continuous LF :=
          Complex.equivRealProdCLM.symm.continuous.comp
            ((h1.mul (Real.continuous_cos.comp (continuous_apply 1))).prodMk
             (h1.mul (Real.continuous_sin.comp (continuous_apply 1))))
        have he2s : Continuous e2.symm := continuous_pi fun i => by
          fin_cases i
          · exact continuous_fst
          · exact continuous_snd
        exact he2s.comp (Complex.equivRealProdCLM.continuous.comp hLF_c)
      have hmS : MeasurableSet (LFr '' S) :=
        hSm.image_of_continuousOn_injOn hLFr_cont.continuousOn hLFr_inj
      have : Lmap '' D = cEquiv ⁻¹' (e2.symm ⁻¹' (LFr '' S)) := by
        ext z; rw [← hpre]; simp
      rw [this]; exact cEquiv.measurable (e2.symm.measurable hmS)
    have h1 : ∫ y in LFr '' S, g (cEquiv.symm (e2 y)) = ∫ p in cEquiv '' (Lmap '' D), g (cEquiv.symm p) := by
      rw [← hpre]
      exact hmp2.setIntegral_preimage_emb e2.measurableEmbedding (fun p => g (cEquiv.symm p)) (cEquiv '' (Lmap '' D))
    have h2 : ∫ p in cEquiv '' (Lmap '' D), g (cEquiv.symm p) = ∫ z in Lmap '' D, g z := by
      have hpre2 : cEquiv ⁻¹' (cEquiv '' (Lmap '' D)) = Lmap '' D := cEquiv.preimage_image _
      rw [← cEquiv_mp.setIntegral_preimage_emb cEquiv.measurableEmbedding (fun p => g (cEquiv.symm p)), hpre2]
      simp
    rw [h1, h2, ← integral_indicator hm_img]
    exact integral_congr_ae himg_ae.symm
  rw [hrhs]; ring

/-- Helper: `s2Prob` weighted bump square average `∫ w_p(x)^2 dp = Aphi2 * L^2 / (4 π H^2)`. -/
lemma s2Prob_bump_sq_avg {x : X} (_hx : sphere x) {H0 L : ℝ} (hH0 : 0 < H0) (hL : 0 < L)
    (hLH : L ≤ 2 * H0) :
    ∫ p : X, bumpPhi (lambertC H0 (p) / (L : ℂ)) ^ 2 ∂s2Prob =
      (4 * Real.pi * H0 ^ 2)⁻¹ * (Aphi2 * L ^ 2) := by
  have h := integral_s2Prob_lambertC hH0
    (g := fun z : ℂ => bumpPhi (z / (L : ℂ)) ^ 2)
    ((bumpPhi_continuous.comp (by fun_prop)).pow 2)
    (fun z hz => by
      have h1 : 1 ≤ ‖z / (L : ℂ)‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, le_div_iff₀ hL]; linarith
      rw [bumpPhi_eq_zero_of_ge h1]; norm_num)
  rw [h]; congr 1
  rw [show (fun z : ℂ => bumpPhi (z / (L : ℂ)) ^ 2) = fun z => (fun u => bumpPhi u ^ 2) (z / (L : ℂ)) from rfl,
    integral_scale_C bumpPhi_sq_integrable hL, mul_comm]; rfl

/-- Helper: `s2Prob` weighted bump average `∫ w_p(x) dp = Aphi1 * L^2 / (4 π H^2)`. -/
lemma s2Prob_bump_avg {H0 L : ℝ} (hH0 : 0 < H0) (hL : 0 < L) (hLH : L ≤ 2 * H0) :
    ∫ p : X, bumpPhi (lambertC H0 p / (L : ℂ)) ∂s2Prob =
      (4 * Real.pi * H0 ^ 2)⁻¹ * (Aphi1 * L ^ 2) := by
  have h := integral_s2Prob_lambertC hH0
    (g := fun z : ℂ => bumpPhi (z / (L : ℂ)))
    (bumpPhi_continuous.comp (by fun_prop))
    (fun z hz => by
      have h1 : 1 ≤ ‖z / (L : ℂ)‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, le_div_iff₀ hL]; linarith
      exact bumpPhi_eq_zero_of_ge h1)
  rw [h]; congr 1
  rw [integral_scale_C bumpPhi_integrable hL, mul_comm]; rfl

/-- Explicit measurable orthogonal involution sending `p ↦ e3` for `p ∈ S^2`. -/
def reflE3 (p u : X) : X :=
  if p 2 = 1 then u else u - (dot u (p - e3) / (1 - p 2)) • (p - e3)

lemma reflE3_measurable : Measurable (fun q : X × X => reflE3 q.1 q.2) := by
  refine Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_snd ?_
  have hd : Measurable (fun q : X × X => dot q.2 (q.1 - e3)) := by unfold dot; fun_prop
  fun_prop

lemma reflE3_dot {p u v : X} (hp : sphere p) : dot (reflE3 p u) (reflE3 p v) = dot u v := by
  unfold reflE3; split_ifs with h1
  · rfl
  · have hne : 1 - p 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hww : dot (p - e3) (p - e3) = 2 * (1 - p 2) := by
      simp only [sphere, dot, e3, Fin.sum_univ_three, Pi.sub_apply] at hp ⊢; norm_num; linarith
    have hexp : ∀ (tu tv : ℝ),
        dot (u - tu • (p - e3)) (v - tv • (p - e3)) =
          dot u v - tu * dot (p - e3) v - tv * dot u (p - e3) + tu * tv * dot (p - e3) (p - e3) := by
      intro tu tv; simp [dot, Fin.sum_univ_three]; ring
    rw [hexp, hww, show dot (p - e3) v = dot v (p - e3) by simp [dot, mul_comm]]
    field_simp [hne]; ring

lemma reflE3_sphere {p u : X} (hp : sphere p) (hu : sphere u) : sphere (reflE3 p u) := by
  rw [sphere, reflE3_dot hp]; exact hu

lemma reflE3_self {p : X} (hp : sphere p) : reflE3 p p = e3 := by
  unfold reflE3; split_ifs with h1
  · have : p 0 ^ 2 + p 1 ^ 2 = 0 := by
      simp only [sphere, dot, Fin.sum_univ_three] at hp; nlinarith
    ext i; fin_cases i
    · dsimp [e3]; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    · dsimp [e3]; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    · exact h1
  · have hne : 1 - p 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hd : dot p (p - e3) = 1 - p 2 := by
      simp only [sphere, dot, e3, Fin.sum_univ_three, Pi.sub_apply] at hp ⊢; norm_num; linarith
    rw [hd, div_self hne, one_smul]; ext i; simp

lemma reflE3_e3 {p u : X} (hp : sphere p) : (reflE3 p u) 2 = dot p u := by
  have h1 : dot e3 (reflE3 p u) = (reflE3 p u) 2 := by simp [dot, e3, Fin.sum_univ_three]
  rw [← h1, ← reflE3_self hp, reflE3_dot hp]

lemma reflE3_chord {p u1 u2 : X} (hp : sphere p) :
    chord (reflE3 p u1) (reflE3 p u2) = chord u1 u2 := by
  unfold chord; congr 1
  have h1 : ∑ i : Fin 3, (reflE3 p u1 i - reflE3 p u2 i) ^ 2 =
      dot (reflE3 p u1) (reflE3 p u1) - 2 * dot (reflE3 p u1) (reflE3 p u2) +
        dot (reflE3 p u2) (reflE3 p u2) := by
    simp [dot, Fin.sum_univ_three]; ring
  have h2 : ∑ i : Fin 3, (u1 i - u2 i) ^ 2 =
      dot u1 u1 - 2 * dot u1 u2 + dot u2 u2 := by
    simp [dot, Fin.sum_univ_three]; ring
  rw [h1, h2, reflE3_dot hp, reflE3_dot hp, reflE3_dot hp]

/-- Canonical measurable Lambert equal-area chart centered at `p ∈ S^2`. -/
def lambertAt (H0 : ℝ) (p u : X) : ℂ := lambertC H0 (reflE3 p u)

lemma lambertAt_measurable {H0 : ℝ} : Measurable (fun q : X × X => lambertAt H0 q.1 q.2) := by
  unfold lambertAt lambertC
  have hr := reflE3_measurable
  have hm_re : Measurable (fun q : X × X => H0 * (reflE3 q.1 q.2 0 / Real.sqrt ((1 + reflE3 q.1 q.2 2) / 2))) := by
    exact measurable_const.mul (((measurable_pi_apply 0).comp hr).div
      (Real.continuous_sqrt.measurable.comp ((measurable_const.add ((measurable_pi_apply 2).comp hr)).div_const 2)))
  have hm_im : Measurable (fun q : X × X => H0 * (reflE3 q.1 q.2 1 / Real.sqrt ((1 + reflE3 q.1 q.2 2) / 2))) := by
    exact measurable_const.mul (((measurable_pi_apply 1).comp hr).div
      (Real.continuous_sqrt.measurable.comp ((measurable_const.add ((measurable_pi_apply 2).comp hr)).div_const 2)))
  have heq : (fun q : X × X => lambertAt H0 q.1 q.2) = fun q : X × X =>
      Complex.measurableEquivRealProd.symm
        (H0 * (reflE3 q.1 q.2 0 / Real.sqrt ((1 + reflE3 q.1 q.2 2) / 2)),
         H0 * (reflE3 q.1 q.2 1 / Real.sqrt ((1 + reflE3 q.1 q.2 2) / 2))) := by
    funext q; apply Complex.ext <;> simp [lambertAt, lambertC]
  exact heq ▸ Complex.measurableEquivRealProd.symm.measurable.comp (hm_re.prodMk hm_im)

lemma lambertAt_norm_sq {H0 : ℝ} (hH0 : 0 < H0) {p u : X} (hp : sphere p) (hu : sphere u)
    (hpu : -1 < dot p u) : ‖lambertAt H0 p u‖ ^ 2 = (H0 * chord p u) ^ 2 := by
  unfold lambertAt
  rw [lambertC_norm_sq hH0 (reflE3_sphere hp hu) (by rwa [reflE3_e3 hp]),
    ← reflE3_self hp, reflE3_chord hp]

lemma lambertAt_dist_sq {H0 : ℝ} (hH0 : 0 < H0) {p u1 u2 : X}
    (hp : sphere p) (hu1 : sphere u1) (hu2 : sphere u2)
    (h1 : -1 < dot p u1) (h2 : -1 < dot p u2) :
    let s1 := Real.sqrt ((1 + dot p u1) / 2)
    let s2 := Real.sqrt ((1 + dot p u2) / 2)
    ‖lambertAt H0 p u1 - lambertAt H0 p u2‖ ^ 2 =
      (H0 * chord u1 u2) ^ 2 / (s1 * s2) -
        4 * H0 ^ 2 * (s1 - s2) ^ 2 * (1 + s1 * s2) / (s1 * s2) := by
  unfold lambertAt
  rw [lambertC_dist_sq hH0 (reflE3_sphere hp hu1) (reflE3_sphere hp hu2)
    (by rwa [reflE3_e3 hp]) (by rwa [reflE3_e3 hp]), reflE3_e3 hp, reflE3_e3 hp, reflE3_chord hp]

end GeoSmoothMellin
