import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff

/-- Helper: dx and dy continuity for C^1 functions. -/
lemma cont_dx_of_contDiff {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (dx f) := by
  rw [show dx f = fun z => (fderiv ℝ f z) 1 from funext fun z =>
    dx_eq_fderiv ((hf.differentiable (by norm_num)).differentiableAt)]
  exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma cont_dy_of_contDiff {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (dy f) := by
  rw [show dy f = fun z => (fderiv ℝ f z) Complex.I from funext fun z =>
    dy_eq_fderiv ((hf.differentiable (by norm_num)).differentiableAt)]
  exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- 2D Green / divergence theorem on unitDisk for dx. -/
lemma ibp_dx_unitDisk {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ∫ z in unitDisk, (f z * dx g z + dx f z * g z) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (Complex.exp ((θ : ℂ) * Complex.I)) * g (Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ := by
  set h : ℂ → ℝ := fun z => f z * g z
  have hh_cd : ContDiff ℝ 1 h := hf.mul hg
  have hdh_eq : ∀ z : ℂ, f z * dx g z + dx f z * g z = dx h z := fun z => by
    rw [dx_mul (hf.differentiable (by norm_num)).differentiableAt
      (hg.differentiable (by norm_num)).differentiableAt]; ring
  simp_rw [hdh_eq]
  have hdh_c : Continuous (dx h) := cont_dx_of_contDiff hh_cd
  -- Map unitDisk to {(x, y) : ℝ × ℝ | x^2 + y^2 < 1} via Complex.measurableEquivRealProd
  have hvp := Complex.volume_preserving_equiv_real_prod.symm
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' unitDisk = S := by
    ext p
    simp only [mem_preimage, unitDisk, mem_ball_zero_iff, S, mem_ofPred_eq]
    have hn : ‖Complex.measurableEquivRealProd.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [norm_sq_eq_re_im]; rfl
    constructor
    · intro hp; nlinarith [norm_nonneg (Complex.measurableEquivRealProd.symm p)]
    · intro hp; nlinarith [norm_nonneg (Complex.measurableEquivRealProd.symm p)]
  have hmap : ∫ z in unitDisk, dx h z = ∫ p in S, dx h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    rw [← hvp.setIntegral_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
    rw [hpre]
    refine setIntegral_congr_fun (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet fun p _ => ?_
    congr 1; apply Complex.ext <;> simp
  rw [hmap]
  -- Write as iterated integral on Icc (-1) 1 × Icc (-1) 1 using indicator
  set B : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hSB : S ⊆ B := fun p hp => by
    have hlt : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
    exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
      ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩⟩
  have hS_meas : MeasurableSet S :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  have hind : ∫ p in S, dx h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) =
      ∫ p : ℝ × ℝ, S.indicator (fun q => dx h ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) p ∂(volume.prod volume) := by
    rw [integral_indicator hS_meas]; rfl
  have hint_S : Integrable (S.indicator (fun q : ℝ × ℝ => dx h ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)))
      (volume.prod volume) := by
    have hc_dx : Continuous (fun q : ℝ × ℝ => dx h ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) :=
      hdh_c.comp ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    have hfinB : IntegrableOn (fun q : ℝ × ℝ => dx h ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) B volume :=
      hc_dx.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hS_meas : MeasurableSet S :=
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
    exact (integrable_indicator_iff hS_meas).2 (hfinB.mono_set hSB)
  rw [hind, integral_prod_symm _ hint_S]
  -- Evaluate inner x-integral for each y ∈ (-1, 1) by FTC
  have hinner : ∀ y : ℝ, ∫ x : ℝ, S.indicator (fun q => dx h ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) (x, y) =
      (Ioo (-1 : ℝ) 1).indicator (fun y =>
        h ((Real.sqrt (1 - y ^ 2) : ℂ) + (y : ℂ) * Complex.I) -
        h ((-Real.sqrt (1 - y ^ 2) : ℂ) + (y : ℂ) * Complex.I)) y := fun y => by
    by_cases hy : y ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hy]
      set r := Real.sqrt (1 - y ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.2 (by nlinarith [hy.1, hy.2])
      have hsec : ∀ x : ℝ, (x, y) ∈ S ↔ x ∈ Ioo (-r) r := fun x => by
        simp only [S, mem_ofPred_eq, mem_Ioo]
        have hr2 : r ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith [hy.1, hy.2])
        constructor
        · intro hx; constructor <;> nlinarith
        · intro hx; nlinarith
      have hcongr : (fun x : ℝ => S.indicator (fun q => dx h ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) (x, y)) =
          (Ioo (-r) r).indicator (fun x => dx h ((x : ℂ) + (y : ℂ) * Complex.I)) := by
        funext x; by_cases hx : x ∈ Ioo (-r) r
        · rw [indicator_of_mem ((hsec x).2 hx), indicator_of_mem hx]
        · rw [indicator_of_notMem (mt (hsec x).1 hx), indicator_of_notMem hx]
      rw [hcongr, integral_indicator measurableSet_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
      have hhd : ∀ x ∈ uIcc (-r) r, HasDerivAt (fun t : ℝ => h ((t : ℂ) + (y : ℂ) * Complex.I))
          (dx h ((x : ℂ) + (y : ℂ) * Complex.I)) x := fun x _ => by
        have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) 1 x :=
          (Complex.ofRealCLM.hasDerivAt (x := x)).add_const _
        have hhat := (hh_cd.differentiable (by norm_num)).differentiableAt (x := (x : ℂ) + (y : ℂ) * Complex.I)
        have hcomp := hhat.hasFDerivAt.comp_hasDerivAt x hlin
        rwa [← dx_eq_fderiv hhat] at hcomp
      have hci : Continuous (fun x : ℝ => dx h ((x : ℂ) + (y : ℂ) * Complex.I)) :=
        hdh_c.comp (Complex.continuous_ofReal.add continuous_const)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd (hci.intervalIntegrable _ _)]
      push_cast; rfl
    · rw [indicator_of_notMem hy]
      have h0 : ∀ x : ℝ, (x, y) ∉ S := fun x hx => by
        have hlt : x ^ 2 + y ^ 2 < 1 := hx
        have : y ^ 2 < 1 := by nlinarith [sq_nonneg x]
        exact hy ⟨by nlinarith, by nlinarith⟩
      simp [indicator_of_notMem (h0 _)]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  -- Substitute y = sin θ on [-π/2, π/2]
  have hc_pos_fn : Continuous (fun θ : ℝ => h (Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ) :=
    (hh_cd.continuous.comp (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).mul
      Real.continuous_cos
  have hsub1 : ∫ y in (-1 : ℝ)..1,
        (h ((Real.sqrt (1 - y ^ 2) : ℂ) + (y : ℂ) * Complex.I) -
         h ((-Real.sqrt (1 - y ^ 2) : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        (h (Complex.exp ((θ : ℂ) * Complex.I)) -
         h (Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I))) * Real.cos θ := by
    have hc_pos_r : Continuous (fun y : ℝ => h ((Real.sqrt (1 - y ^ 2) : ℂ) + (y : ℂ) * Complex.I)) :=
      hh_cd.continuous.comp ((Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).add
        (Complex.continuous_ofReal.mul continuous_const))
    have hc_neg_r : Continuous (fun y : ℝ => h ((-Real.sqrt (1 - y ^ 2) : ℂ) + (y : ℂ) * Complex.I)) :=
      hh_cd.continuous.comp ((Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).neg).add
        (Complex.continuous_ofReal.mul continuous_const))
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (a := -(Real.pi / 2)) (b := Real.pi / 2)
      (f := Real.sin) (f' := Real.cos)
      (g := fun y => h ((Real.sqrt (1 - y ^ 2) : ℂ) + (y : ℂ) * Complex.I) -
        h ((-Real.sqrt (1 - y ^ 2) : ℂ) + (y : ℂ) * Complex.I))
      (fun θ _ => Real.hasDerivAt_sin θ)
      Real.continuous_cos.continuousOn
      (hc_pos_r.sub hc_neg_r)
    rw [Real.sin_neg, Real.sin_pi_div_two] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)] at hθ
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
    have hsqrt : Real.sqrt (1 - Real.sin θ ^ 2) = Real.cos θ := by
      rw [show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
        Real.sqrt_sq hcos_nn]
    dsimp only [Function.comp_def]
    rw [hsqrt]
    have he1 : (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I = Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have he2 : (-Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I = Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub]
      push_cast; ring
    rw [he1, he2]
  rw [hsub1]
  have hsplit : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        (h (Complex.exp ((θ : ℂ) * Complex.I)) -
         h (Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I))) * Real.cos θ =
      (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), h (Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ) +
      (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), h (Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ) := by
    have hrw : (fun θ : ℝ => (h (Complex.exp ((θ : ℂ) * Complex.I)) -
          h (Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I))) * Real.cos θ) =
        fun θ : ℝ => h (Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ -
          h (Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I)) * Real.cos θ := funext fun _ => by ring
    have hc_neg_fn : Continuous (fun θ : ℝ => h (Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I)) * Real.cos θ) :=
      (hh_cd.continuous.comp (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_id)).mul continuous_const))).mul Real.continuous_cos
    rw [hrw, intervalIntegral.integral_sub (hc_pos_fn.intervalIntegrable _ _) (hc_neg_fn.intervalIntegrable _ _)]
    have hflip : -(∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          h (Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I)) * Real.cos θ) =
        ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), h (Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ := by
      have hs := intervalIntegral.integral_comp_sub_left
        (fun φ : ℝ => h (Complex.exp ((φ : ℂ) * Complex.I)) * Real.cos φ) Real.pi
        (a := -(Real.pi / 2)) (b := Real.pi / 2)
      simp only [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
        show Real.pi - -(Real.pi / 2) = 3 * Real.pi / 2 by ring] at hs
      have hneg : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
            h (Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I)) * Real.cos (Real.pi - θ) =
          -(∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
            h (Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I)) * Real.cos θ) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [Real.cos_pi_sub, mul_neg]
      rw [hneg] at hs
      exact hs
    linarith
  rw [hsplit, intervalIntegral.integral_add_adjacent_intervals (hc_pos_fn.intervalIntegrable _ _) (hc_pos_fn.intervalIntegrable _ _)]
  have hper : Function.Periodic (fun θ : ℝ => h (Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ) (2 * Real.pi) := fun θ => by
    dsimp only
    rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (-(Real.pi / 2)) 0
  have hlen : -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 := by ring
  have hlen0 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
  rw [hlen, hlen0] at hshift
  exact hshift

/-- 2D Green / divergence theorem on unitDisk for dy (obtained by π/2 rotation from dx). -/
lemma ibp_dy_unitDisk {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ∫ z in unitDisk, (f z * dy g z + dy f z * g z) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (Complex.exp ((θ : ℂ) * Complex.I)) * g (Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ := by
  set f₁ : ℂ → ℝ := fun z => f (Complex.I * z)
  set g₁ : ℂ → ℝ := fun z => g (Complex.I * z)
  have hf₁ : ContDiff ℝ 1 f₁ := hf.comp (contDiff_const.mul contDiff_id)
  have hg₁ : ContDiff ℝ 1 g₁ := hg.comp (contDiff_const.mul contDiff_id)
  have hdx_rot : ∀ (u : ℂ → ℝ) (z : ℂ), dx (fun w => u (Complex.I * w)) z = dy u (Complex.I * z) := fun u z => by
    unfold dx dy
    congr 1; funext t; ring_nf
  have hrot_mp : MeasurePreserving (fun z : ℂ => Complex.I * z) volume volume := by
    have hnorm : ∀ z : ℂ, ‖Complex.I * z‖ = ‖z‖ := fun z => by simp
    let rot : ℂ ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.ofSurjective
      { toFun := fun z => Complex.I * z
        map_add' := fun a b => mul_add _ _ _
        map_smul' := fun c a => by simp [Complex.real_smul]; ring
        norm_map' := hnorm }
      (fun w => ⟨-Complex.I * w, by simp [← mul_assoc]⟩)
    exact rot.measurePreserving
  have hpre : (fun z : ℂ => Complex.I * z) ⁻¹' unitDisk = unitDisk := by
    ext z; simp [unitDisk]
  have heq : ∫ z in unitDisk, (f z * dy g z + dy f z * g z) =
      ∫ z in unitDisk, (f₁ z * dx g₁ z + dx f₁ z * g₁ z) := by
    have h1 := hrot_mp.setIntegral_preimage_emb (by
      let rot : ℂ ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.ofSurjective
        { toFun := fun z => Complex.I * z
          map_add' := fun a b => mul_add _ _ _
          map_smul' := fun c a => by simp [Complex.real_smul]; ring
          norm_map' := fun z => by simp }
        (fun w => ⟨-Complex.I * w, by simp [← mul_assoc]⟩)
      exact rot.toHomeomorph.measurableEmbedding)
      (fun w => f w * dy g w + dy f w * g w) unitDisk
    rw [hpre] at h1
    rw [← h1]
    refine setIntegral_congr_fun unitDisk_isOpen.measurableSet fun z _ => ?_
    simp [f₁, g₁, hdx_rot]
  rw [heq, ibp_dx_unitDisk hf₁ hg₁]
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun φ : ℝ => f (Complex.exp ((φ : ℂ) * Complex.I)) * g (Complex.exp ((φ : ℂ) * Complex.I)) * Real.sin φ)
    (Real.pi / 2) (a := (0 : ℝ)) (b := 2 * Real.pi)
  have hrew : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f₁ (Complex.exp ((θ : ℂ) * Complex.I)) * g₁ (Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (Complex.exp (((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) *
        g (Complex.exp (((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) * Real.sin (θ + Real.pi / 2) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hexp : Complex.I * Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [show ((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I + (θ : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    simp [f₁, g₁, hexp, Real.sin_add_pi_div_two]
  rw [hrew, hcomp]
  have hper : Function.Periodic (fun φ : ℝ =>
      f (Complex.exp ((φ : ℂ) * Complex.I)) * g (Complex.exp ((φ : ℂ) * Complex.I)) * Real.sin φ) (2 * Real.pi) := fun φ => by
    dsimp only
    rw [show ((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I = (φ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Real.sin_add_two_pi]
  have hsh := hper.intervalIntegral_add_eq (Real.pi / 2) 0
  rw [zero_add] at hsh
  rw [zero_add, add_comm (2 * Real.pi) (Real.pi / 2)]
  exact hsh

lemma ibp_dx_unitDisk_zero {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hbd : ∀ z ∈ frontier unitDisk, g z = 0) :
    ∫ z in unitDisk, (f z * dx g z + dx f z * g z) = 0 := by
  rw [ibp_dx_unitDisk hf hg]
  have hzero : ∀ θ : ℝ, f (Complex.exp ((θ : ℂ) * Complex.I)) * g (Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ = 0 := fun θ => by
    have hm : Complex.exp ((θ : ℂ) * Complex.I) ∈ frontier unitDisk := by
      rw [unitDisk_frontier, mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
    simp [hbd _ hm]
  simp [hzero]

lemma ibp_dy_unitDisk_zero {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hbd : ∀ z ∈ frontier unitDisk, g z = 0) :
    ∫ z in unitDisk, (f z * dy g z + dy f z * g z) = 0 := by
  rw [ibp_dy_unitDisk hf hg]
  have hzero : ∀ θ : ℝ, f (Complex.exp ((θ : ℂ) * Complex.I)) * g (Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ = 0 := fun θ => by
    have hm : Complex.exp ((θ : ℂ) * Complex.I) ∈ frontier unitDisk := by
      rw [unitDisk_frontier, mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
    simp [hbd _ hm]
  simp [hzero]

/-- Explicit C^1 bump function supported in ball z₀ r. -/
noncomputable def quadBump (z₀ : ℂ) (r : ℝ) (z : ℂ) : ℝ :=
  if ‖z - z₀‖ ^ 2 ≤ r ^ 2 then (r ^ 2 - ‖z - z₀‖ ^ 2) ^ 2 else 0

lemma quadBump_pos {z₀ z : ℂ} {r : ℝ} (hz : ‖z - z₀‖ < r) : 0 < quadBump z₀ r z := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hz
  have hlt : ‖z - z₀‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg (z - z₀)]
  unfold quadBump; rw [ite_eq_left hlt.le]; exact sq_pos_of_pos (by linarith)

lemma quadBump_nonneg (z₀ : ℂ) (r : ℝ) (z : ℂ) : 0 ≤ quadBump z₀ r z := by
  unfold quadBump; split_ifs <;> positivity

lemma quadBump_eq_zero {z₀ z : ℂ} {r : ℝ} (hz : r ≤ ‖z - z₀‖) (hr : 0 ≤ r) : quadBump z₀ r z = 0 := by
  unfold quadBump; split_ifs with h
  · have : ‖z - z₀‖ ^ 2 = r ^ 2 := le_antisymm h (by nlinarith)
    simp [this]
  · rfl

lemma quadBump_contDiff (z₀ : ℂ) (r : ℝ) : ContDiff ℝ 1 (quadBump z₀ r) := by
  set η : ℝ → ℝ := fun s => if s ≤ r ^ 2 then (r ^ 2 - s) ^ 2 else 0
  have hη_d : ∀ s : ℝ, HasDerivAt η (if s ≤ r ^ 2 then -2 * (r ^ 2 - s) else 0) s := fun s => by
    by_cases h1 : s < r ^ 2
    · rw [ite_eq_left h1.le]
      have hd : HasDerivAt (fun t : ℝ => (r ^ 2 - t) ^ 2) (-2 * (r ^ 2 - s)) s :=
        (((hasDerivAt_const s (r ^ 2)).sub (hasDerivAt_id s)).pow 2).congr_deriv (by simp)
      exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds h1) fun t ht => ite_eq_left ht.le)
    · by_cases h2 : r ^ 2 < s
      · rw [ite_eq_right (by linarith)]
        exact (hasDerivAt_const s 0).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds h2) fun t ht => by
            have : r ^ 2 < t := ht; exact ite_eq_right (by linarith))
      · have hs : s = r ^ 2 := by linarith
        subst hs; rw [ite_eq_left (le_refl _), sub_self, mul_zero]
        refine hasDerivAt_iff_tendsto_slope.2 ?_
        have hbd : ∀ t : ℝ, |slope η (r ^ 2) t| ≤ |t - r ^ 2| := fun t => by
          unfold slope η; simp only [le_refl, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, smul_eq_mul, vsub_eq_sub, sub_zero]
          split_ifs with ht
          · rw [abs_mul, abs_inv, abs_pow]
            by_cases he : t = r ^ 2
            · simp [he]
            · have hp : 0 < r ^ 2 - t := by linarith [lt_of_le_of_ne ht he]
              rw [abs_of_neg (by linarith : t - r ^ 2 < 0), abs_of_pos hp]
              have hneg : -(t - r ^ 2) = r ^ 2 - t := by ring
              rw [hneg]; field_simp [hp.ne']; linarith
          · simp
        exact squeeze_zero_norm hbd (by
          have ht : Tendsto (fun t : ℝ => |t - r ^ 2|) (𝓝 (r ^ 2)) (𝓝 0) := by
            have h0 := ((continuous_id.sub (continuous_const (y := r ^ 2))).abs.continuousAt (x := r ^ 2)).tendsto
            simpa using h0
          exact ht.mono_left nhdsWithin_le_nhds)
  have hη_cd : ContDiff ℝ 1 η := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s => (hη_d s).differentiableAt, ?_⟩
    rw [show deriv η = fun s => if s ≤ r ^ 2 then -2 * (r ^ 2 - s) else 0 from
      funext fun s => (hη_d s).deriv]
    exact Continuous.if_le (continuous_const.mul (continuous_const.sub continuous_id)) continuous_const
      continuous_id continuous_const fun s hs => by subst hs; ring
  have hr2_cd : ContDiff ℝ 1 (fun z : ℂ => ‖z - z₀‖ ^ 2) := by
    rw [show (fun z : ℂ => ‖z - z₀‖ ^ 2) = fun z => (z.re - z₀.re) ^ 2 + (z.im - z₀.im) ^ 2 from
      funext fun z => by rw [norm_sq_eq_re_im]; simp]
    exact ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
      ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)
  exact hη_cd.comp hr2_cd

/-- Fundamental lemma of the calculus of variations on unitDisk. -/
lemma fund_lemma_unitDisk {f : ℂ → ℝ} (hf_c : ContinuousOn f unitDisk)
    (horth : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → (∀ z : ℂ, z ∉ unitDisk → φ z = 0) →
      ∫ z in unitDisk, f z * φ z = 0) :
    ∀ z ∈ unitDisk, f z = 0 := by
  intro z₀ hz₀; by_contra hne
  wlog hpos : 0 < f z₀ generalizing f
  · have hneg : 0 < (-f) z₀ := by
      have : f z₀ < 0 := lt_of_le_of_ne (not_lt.1 hpos) hne
      simp; linarith
    have := this hf_c.neg (fun φ hφ hs => by
      have h0 := horth φ hφ hs
      have heq : ∫ z in unitDisk, (-f) z * φ z = -(∫ z in unitDisk, f z * φ z) := by
        rw [← integral_neg]; congr 1; funext z; change (-f z) * φ z = -(f z * φ z); ring
      rw [heq, h0, neg_zero]) (by simp [hne]) hneg
    simp at this
  have hopen : IsOpen {z ∈ unitDisk | f z₀ / 2 < f z} := by
    exact isOpen_iff_mem_nhds.2 fun z hz => by
      have hc := hf_c.continuousAt (unitDisk_isOpen.mem_nhds (s := unitDisk) hz.1)
      exact Filter.inter_mem (unitDisk_isOpen.mem_nhds (s := unitDisk) hz.1) (hc.preimage_mem_nhds (Ioi_mem_nhds hz.2))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hopen z₀ ⟨hz₀, by linarith⟩
  set r0 := r / 2
  have hr0_pos : 0 < r0 := by positivity
  have hr0_lt : r0 < r := by unfold r0; linarith
  set φ := quadBump z₀ r0
  have hφ_supp : ∀ z : ℂ, z ∉ unitDisk → φ z = 0 := fun z hz => by
    apply quadBump_eq_zero _ hr0_pos.le
    by_contra hlt; push Not at hlt
    have hm : z ∈ ball z₀ r := by
      rw [mem_ball, dist_eq_norm]; exact lt_trans hlt hr0_lt
    exact hz (hr_sub hm).1
  have hzero := horth φ (quadBump_contDiff z₀ r0) hφ_supp
  have hsub_disk : ball z₀ r0 ⊆ unitDisk := fun z hz =>
    (hr_sub (ball_subset_ball hr0_lt.le hz)).1
  have hind : ∫ z in unitDisk, f z * φ z = ∫ z in ball z₀ r0, f z * φ z := by
    rw [← integral_indicator unitDisk_isOpen.measurableSet, ← integral_indicator measurableSet_ball]
    congr 1; funext z
    by_cases hz : z ∈ ball z₀ r0
    · rw [indicator_of_mem (hsub_disk hz), indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      have hge : r0 ≤ ‖z - z₀‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hz
      simp [φ, quadBump_eq_zero hge hr0_pos.le]
  rw [hind] at hzero
  have hint_ball : IntegrableOn (fun z => f z * φ z) (ball z₀ r0) volume := by
    have hcb : closedBall z₀ r0 ⊆ unitDisk := fun z hz =>
      (hr_sub (lt_of_le_of_lt hz hr0_lt)).1
    exact ((hf_c.mono hcb).mul (quadBump_contDiff z₀ r0).continuous.continuousOn).integrableOn_compact
      (isCompact_closedBall z₀ r0) |>.mono_set ball_subset_closedBall
  have hnn : ∀ z ∈ ball z₀ r0, 0 ≤ f z * φ z := fun z hz => by
    have hfz := (hr_sub (lt_trans hz hr0_lt)).2
    exact mul_nonneg (by linarith) (quadBump_nonneg z₀ r0 z)
  have hsub2 : ball z₀ (r0 / 2) ⊆ ball z₀ r0 := ball_subset_ball (by linarith)
  have h1 := setIntegral_mono_set hint_ball (ae_restrict_of_forall_mem measurableSet_ball hnn)
    (Filter.Eventually.of_forall fun z hz => hsub2 hz)
  have hlb : ∀ z ∈ ball z₀ (r0 / 2), (f z₀ / 2) * (3 * r0 ^ 2 / 4) ^ 2 ≤ f z * φ z := fun z hz => by
    have hfz := (hr_sub (lt_trans (hsub2 hz) hr0_lt)).2
    have hdn : ‖z - z₀‖ < r0 / 2 := by simpa [mem_ball, dist_eq_norm] using hz
    have hsq : ‖z - z₀‖ ^ 2 ≤ r0 ^ 2 / 4 := by nlinarith [norm_nonneg (z - z₀)]
    have hφz : (3 * r0 ^ 2 / 4) ^ 2 ≤ φ z := by
      unfold φ quadBump; rw [ite_eq_left (by nlinarith)]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    exact mul_le_mul hfz.le hφz (by positivity) (by linarith)
  have hfin2 : volume (ball z₀ (r0 / 2)) < ⊤ :=
    (isCompact_closedBall z₀ (r0 / 2)).measure_lt_top.trans_le' (measure_mono ball_subset_closedBall)
  have : IsFiniteMeasure (volume.restrict (ball z₀ (r0 / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin2⟩
  have h2 := setIntegral_mono_on (integrable_const _) (hint_ball.mono_set hsub2) measurableSet_ball hlb
  have hvol : ∫ _ in ball z₀ (r0 / 2), (f z₀ / 2) * (3 * r0 ^ 2 / 4) ^ 2 =
      (f z₀ / 2) * (3 * r0 ^ 2 / 4) ^ 2 * volume.real (ball z₀ (r0 / 2)) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hpos_v : 0 < volume.real (ball z₀ (r0 / 2)) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨z₀, mem_ball_self (by positivity)⟩).ne' hfin2.ne
  have hpos_c : 0 < (f z₀ / 2) * (3 * r0 ^ 2 / 4) ^ 2 * volume.real (ball z₀ (r0 / 2)) := by positivity
  linarith

end SingleWellRefute
