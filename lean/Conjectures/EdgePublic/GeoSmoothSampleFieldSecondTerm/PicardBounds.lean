import Mathlib
import Conjectures.EdgePublic.GeoSmoothSampleFieldSecondTerm.PicardCore

open MeasureTheory Filter Topology

namespace GeoSampleMI1

open GeoFreeBdy GeoFreeBdy.IntReg GeoMovingDisc

/-!
# Picard Iterate Bounds, Contraction, Taylor Expansion, and Moser Jacobian Defect

Proves all pointwise and iterative estimates for `picardF W1 W2 J k`:
1. Real Jacobian entries `D11..D22`, `jacDet`, and `(fderiv ℝ f x).det = jacDet f x`.
2. Fixed-point property on `Metric.ball z (d / 4)` and outside `S`.
3. Uniform displacement and Jacobian derivative bounds on `t ∈ [0, 1]`.
4. Geometric contraction at rate `(1 / 2) ^ k` in position and first derivatives.
5. Second-order Taylor expansion `DF_{k+1}(1, x) = I + DW(x) + O((C_W + C_J)^2 * η(x)^2)`.
6. Exponentially small Moser Jacobian defect `|jacDet F_{k+1}(x) - J(x)| ≤ 40000 (C_W + C_J)^2 η(x)^2 (1/2)^k`.
-/

noncomputable def D11 (f : ℂ → ℂ) (x : ℂ) : ℝ := dx (fun w => (f w).re) x
noncomputable def D12 (f : ℂ → ℂ) (x : ℂ) : ℝ := dy (fun w => (f w).re) x
noncomputable def D21 (f : ℂ → ℂ) (x : ℂ) : ℝ := dx (fun w => (f w).im) x
noncomputable def D22 (f : ℂ → ℂ) (x : ℂ) : ℝ := dy (fun w => (f w).im) x

noncomputable def jacDet (f : ℂ → ℂ) (x : ℂ) : ℝ :=
  D11 f x * D22 f x - D12 f x * D21 f x

noncomputable def picardMap (W1 W2 J : ℂ → ℝ) (N : ℕ) (x : ℂ) : ℂ :=
  picardF W1 W2 J N (1, x)

noncomputable def picardInv (W1 W2 J : ℂ → ℝ) (N : ℕ) : ℂ → ℂ :=
  Function.invFun (picardMap W1 W2 J N)

lemma contDiff_picardMap {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (N : ℕ) :
    ContDiff ℝ smTop (picardMap W1 W2 J N) :=
  (contDiff_picardF H N).comp ((contDiff_const (c := (1 : ℝ))).prodMk (contDiff_id (𝕜 := ℝ) (E := ℂ)))

lemma cont_dx_tx {g : ℝ → ℂ → ℝ} (hg : ContDiff ℝ smTop (fun p : ℝ × ℂ => g p.1 p.2)) :
    Continuous (fun p : ℝ × ℂ => dx (g p.1) p.2) := by
  have hsm_t : smTop + 1 = smTop := by
    change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
  have hDF : ContDiff ℝ smTop (fderiv ℝ (fun p : ℝ × ℂ => g p.1 p.2)) := hg.fderiv_right (by rw [hsm_t])
  have heq : (fun p : ℝ × ℂ => dx (g p.1) p.2) = fun p => fderiv ℝ (fun q : ℝ × ℂ => g q.1 q.2) p (0, 1) :=
    funext fun p => by
      have hfd := (hg.differentiable smTop_ne_zero p).hasFDerivAt
      have hpair : HasFDerivAt (fun w : ℂ => (p.1, w)) (ContinuousLinearMap.inr ℝ ℝ ℂ) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      have hcomp := hfd.comp p.2 hpair
      change dx ((fun q : ℝ × ℂ => g q.1 q.2) ∘ fun w => (p.1, w)) p.2 = _
      rw [dx_eq_fderiv hcomp.differentiableAt, hcomp.fderiv]; simp [ContinuousLinearMap.inr_apply]
  rw [heq]; exact (hDF.clm_apply (contDiff_const (c := ((0 : ℝ), (1 : ℂ))))).continuous

lemma cont_dy_tx {g : ℝ → ℂ → ℝ} (hg : ContDiff ℝ smTop (fun p : ℝ × ℂ => g p.1 p.2)) :
    Continuous (fun p : ℝ × ℂ => dy (g p.1) p.2) := by
  have hsm_t : smTop + 1 = smTop := by
    change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
  have hDF : ContDiff ℝ smTop (fderiv ℝ (fun p : ℝ × ℂ => g p.1 p.2)) := hg.fderiv_right (by rw [hsm_t])
  have heq : (fun p : ℝ × ℂ => dy (g p.1) p.2) = fun p => fderiv ℝ (fun q : ℝ × ℂ => g q.1 q.2) p (0, Complex.I) :=
    funext fun p => by
      have hfd := (hg.differentiable smTop_ne_zero p).hasFDerivAt
      have hpair : HasFDerivAt (fun w : ℂ => (p.1, w)) (ContinuousLinearMap.inr ℝ ℝ ℂ) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      have hcomp := hfd.comp p.2 hpair
      change dy ((fun q : ℝ × ℂ => g q.1 q.2) ∘ fun w => (p.1, w)) p.2 = _
      rw [dy_eq_fderiv hcomp.differentiableAt, hcomp.fderiv]; simp [ContinuousLinearMap.inr_apply]
  rw [heq]; exact (hDF.clm_apply (contDiff_const (c := ((0 : ℝ), Complex.I)))).continuous

lemma cont_picardF_D {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (m : ℕ) (x : ℂ) :
    Continuous (fun s : ℝ => dx (fun w => (picardF W1 W2 J m (s, w)).re) x) ∧
    Continuous (fun s : ℝ => dy (fun w => (picardF W1 W2 J m (s, w)).re) x) ∧
    Continuous (fun s : ℝ => dx (fun w => (picardF W1 W2 J m (s, w)).im) x) ∧
    Continuous (fun s : ℝ => dy (fun w => (picardF W1 W2 J m (s, w)).im) x) := by
  have hF := contDiff_picardF H m
  have hre : ContDiff ℝ smTop (fun p : ℝ × ℂ => (picardF W1 W2 J m p).re) := Complex.reCLM.contDiff.comp hF
  have him : ContDiff ℝ smTop (fun p : ℝ × ℂ => (picardF W1 W2 J m p).im) := Complex.imCLM.contDiff.comp hF
  exact ⟨(cont_dx_tx (g := fun s w => (picardF W1 W2 J m (s, w)).re) hre).comp (continuous_id.prodMk continuous_const),
    (cont_dy_tx (g := fun s w => (picardF W1 W2 J m (s, w)).re) hre).comp (continuous_id.prodMk continuous_const),
    (cont_dx_tx (g := fun s w => (picardF W1 W2 J m (s, w)).im) him).comp (continuous_id.prodMk continuous_const),
    (cont_dy_tx (g := fun s w => (picardF W1 W2 J m (s, w)).im) him).comp (continuous_id.prodMk continuous_const)⟩

lemma abs_intervalIntegral_le_const {g : ℝ → ℝ} {t C : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hC : 0 ≤ C) (hg : ∀ s ∈ Set.Icc (0 : ℝ) t, |g s| ≤ C) :
    |∫ s in (0 : ℝ)..t, g s| ≤ C := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (C := C)
    fun s hs => by
      rw [Real.norm_eq_abs]
      rw [Set.uIoc_of_le ht0] at hs
      exact hg s ⟨hs.1.le, hs.2⟩
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht0] at h1
  calc |∫ s in (0 : ℝ)..t, g s| ≤ C * t := h1
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left ht1 hC
    _ = C := mul_one C

lemma rScale_etaW_prod_near {z : ℂ} {d h : ℝ} (hd : 0 < d) (hh : 0 < h) {x y : ℂ}
    (hxy : ‖y - x‖ ≤ rScale z d x / 2) :
    rScale z d y * etaW z d h y ≤ 2 * (rScale z d x * etaW z d h x) := by
  have hnr := rScale_etaW_near hd hh hxy
  have hrx : 0 < rScale z d x := rScale_pos hd x
  have hry : 0 < rScale z d y := rScale_pos hd y
  have heqx : rScale z d x * etaW z d h x = 1 / (h * rScale z d x) := by
    dsimp [rScale, etaW]; field_simp [hh.ne', hrx.ne']
  have heqy : rScale z d y * etaW z d h y = 1 / (h * rScale z d y) := by
    dsimp [rScale, etaW]; field_simp [hh.ne', hry.ne']
  rw [heqx, heqy, show 2 * (1 / (h * rScale z d x)) = 1 / (h * (rScale z d x / 2)) by
    field_simp [hh.ne', hrx.ne']]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hnr.1 hh.le)

lemma complex_norm_le_abs_re_add_abs_im (w : ℂ) : ‖w‖ ≤ |w.re| + |w.im| := by
  have h : w = (w.re : ℂ) + Complex.I * (w.im : ℂ) := by
    rw [mul_comm Complex.I]; exact (Complex.re_add_im w).symm
  conv_lhs => rw [h]
  calc ‖(w.re : ℂ) + Complex.I * (w.im : ℂ)‖
      ≤ ‖(w.re : ℂ)‖ + ‖Complex.I * (w.im : ℂ)‖ := norm_add_le _ _
    _ = |w.re| + |w.im| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]

lemma D_id (x : ℂ) :
    D11 id x = 1 ∧ D12 id x = 0 ∧ D21 id x = 0 ∧ D22 id x = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (fun s : ℝ => (x + (s : ℂ)).re) = fun s => x.re + s := funext fun s => by simp
    dsimp only [D11, dx, id]; rw [this]; exact ((hasDerivAt_id (0 : ℝ)).const_add x.re).deriv
  · have : (fun s : ℝ => (x + Complex.I * (s : ℂ)).re) = fun _ => x.re := funext fun s => by simp
    dsimp only [D12, dy, id]; rw [this, deriv_const]
  · have : (fun s : ℝ => (x + (s : ℂ)).im) = fun _ => x.im := funext fun s => by simp
    dsimp only [D21, dx, id]; rw [this, deriv_const]
  · have : (fun s : ℝ => (x + Complex.I * (s : ℂ)).im) = fun s => x.im + s := funext fun s => by simp
    dsimp only [D22, dy, id]; rw [this]; exact ((hasDerivAt_id (0 : ℝ)).const_add x.im).deriv

lemma fderiv_complex_apply {f : ℂ → ℂ} (hf : ContDiff ℝ smTop f) (x v : ℂ) :
    fderiv ℝ f x v =
      (((D11 f x * v.re + D12 f x * v.im : ℝ) : ℂ)) +
      Complex.I * (((D21 f x * v.re + D22 f x * v.im : ℝ) : ℂ)) := by
  have hre_cd : ContDiff ℝ smTop (fun w : ℂ => (f w).re) := Complex.reCLM.contDiff.comp hf
  have him_cd : ContDiff ℝ smTop (fun w : ℂ => (f w).im) := Complex.imCLM.contDiff.comp hf
  have hfd := (hf.differentiable smTop_ne_zero x).hasFDerivAt
  have hre_fd : fderiv ℝ (fun w => (f w).re) x = Complex.reCLM.comp (fderiv ℝ f x) :=
    (Complex.reCLM.hasFDerivAt.comp x hfd).fderiv
  have him_fd : fderiv ℝ (fun w => (f w).im) x = Complex.imCLM.comp (fderiv ℝ f x) :=
    (Complex.imCLM.hasFDerivAt.comp x hfd).fderiv
  have hre_v : (fderiv ℝ f x v).re = D11 f x * v.re + D12 f x * v.im := by
    have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hre_fd
    dsimp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply] at this
    rw [← this, clm_complex_real_eq (fderiv ℝ (fun w => (f w).re) x)]
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      ← dx_eq_fderiv (hre_cd.differentiable smTop_ne_zero x),
      ← dy_eq_fderiv (hre_cd.differentiable smTop_ne_zero x)]
    dsimp [D11, D12]
  have him_v : (fderiv ℝ f x v).im = D21 f x * v.re + D22 f x * v.im := by
    have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) him_fd
    dsimp only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply] at this
    rw [← this, clm_complex_real_eq (fderiv ℝ (fun w => (f w).im) x)]
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      ← dx_eq_fderiv (him_cd.differentiable smTop_ne_zero x),
      ← dy_eq_fderiv (him_cd.differentiable smTop_ne_zero x)]
    dsimp [D21, D22]
  apply Complex.ext
  · simp [hre_v]
  · simp [him_v]

/-- Real determinant of `fderiv ℝ f x : ℂ →L[ℝ] ℂ` equals `jacDet f x`. -/
lemma fderiv_det_eq_jacDet {f : ℂ → ℂ} (hf : ContDiff ℝ smTop f) (x : ℂ) :
    (fderiv ℝ f x).det = jacDet f x := by
  change LinearMap.det (fderiv ℝ f x).toLinearMap = jacDet f x
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (fderiv ℝ f x).toLinearMap 0 0 = D11 f x := by
    rw [LinearMap.toMatrix_apply]; simp [Complex.basisOneI, fderiv_complex_apply hf x 1]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (fderiv ℝ f x).toLinearMap 0 1 = D12 f x := by
    rw [LinearMap.toMatrix_apply]; simp [Complex.basisOneI, fderiv_complex_apply hf x Complex.I]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (fderiv ℝ f x).toLinearMap 1 0 = D21 f x := by
    rw [LinearMap.toMatrix_apply]; simp [Complex.basisOneI, fderiv_complex_apply hf x 1]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (fderiv ℝ f x).toLinearMap 1 1 = D22 f x := by
    rw [LinearMap.toMatrix_apply]; simp [Complex.basisOneI, fderiv_complex_apply hf x Complex.I]
  rw [h00, h01, h10, h11]; rfl

/-! ### Part 2: Fixed Points, Uniform Bounds, Contraction, and Taylor Expansion -/

lemma picardF_fixed_in {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (k : ℕ) (t : ℝ) {x : ℂ} (hx : x ∈ Metric.ball z (d / 4)) :
    picardF W1 W2 J k (t, x) = x := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    dsimp [picardF]
    have h1 : (fun u : ℝ => t * vVel1 W1 J (t * u) (picardF W1 W2 J k (t * u, x))) = fun _ => 0 :=
      funext fun u => by rw [ih (t * u), (vVel_zero_in H (t * u) hx).1, mul_zero]
    have h2 : (fun u : ℝ => t * vVel2 W2 J (t * u) (picardF W1 W2 J k (t * u, x))) = fun _ => 0 :=
      funext fun u => by rw [ih (t * u), (vVel_zero_in H (t * u) hx).2.1, mul_zero]
    rw [h1, h2]; simp

lemma picardF_fixed_out {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (k : ℕ) (t : ℝ) {x : ℂ} (hx : x ∉ S) :
    picardF W1 W2 J k (t, x) = x := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    dsimp [picardF]
    have h1 : (fun u : ℝ => t * vVel1 W1 J (t * u) (picardF W1 W2 J k (t * u, x))) = fun _ => 0 :=
      funext fun u => by rw [ih (t * u), (vVel_zero_out H (t * u) hx).1, mul_zero]
    have h2 : (fun u : ℝ => t * vVel2 W2 J (t * u) (picardF W1 W2 J k (t * u, x))) = fun _ => 0 :=
      funext fun u => by rw [ih (t * u), (vVel_zero_out H (t * u) hx).2.1, mul_zero]
    rw [h1, h2]; simp

/-- Uniform displacement and Jacobian derivative bounds for all Picard iterates `k` and `t ∈ [0, 1]`. -/
lemma picardF_disp_and_deriv {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℂ) :
    let r := rScale z d x
    let η := etaW z d h x
    let Fk := fun w => picardF W1 W2 J k (t, w)
    ‖Fk x - x‖ ≤ 8 * C_W * r * η ∧
    |D11 Fk x - 1| ≤ 64 * C_W * η ∧ |D12 Fk x| ≤ 64 * C_W * η ∧
    |D21 Fk x| ≤ 64 * C_W * η ∧ |D22 Fk x - 1| ≤ 64 * C_W * η := by
  dsimp only
  set r := rScale z d x
  set η := etaW z d h x
  have hr_pos : 0 < r := rScale_pos H.hd x
  have hη_pos : 0 < η := etaW_pos H.hd H.hh x
  have hCW_pos : 0 < C_W := by linarith only [H.hCW]
  have hsm : (C_W + C_J) * η ≤ 1 / 10 ^ 5 := small_CW_eta H x
  have hCWη : C_W * η ≤ 1 / 10 ^ 5 := by nlinarith only [hsm, H.hCJ, hη_pos]
  induction k generalizing t with
  | zero =>
    have hid := D_id x
    refine ⟨by simp [picardF]; positivity, ?_, ?_, ?_, ?_⟩
    · change |D11 id x - 1| ≤ _; rw [hid.1, sub_self, abs_zero]; positivity
    · change |D12 id x| ≤ _; rw [hid.2.1, abs_zero]; positivity
    · change |D21 id x| ≤ _; rw [hid.2.2.1, abs_zero]; positivity
    · change |D22 id x - 1| ≤ _; rw [hid.2.2.2, sub_self, abs_zero]; positivity
  | succ k ih =>
    have hform := picardF_integral_formulas H k t x
    have hsub_s : ∀ s ∈ Set.Icc (0 : ℝ) t, s ∈ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    have hnear_s : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖picardF W1 W2 J k (s, x) - x‖ ≤ r / 2 := fun s hs => by
      have hih := (ih (hsub_s s hs)).1
      calc ‖picardF W1 W2 J k (s, x) - x‖ ≤ 8 * C_W * r * η := hih
        _ = 8 * (C_W * η) * r := by ring
        _ ≤ 8 * (1 / 10 ^ 5) * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCWη (by norm_num)) hr_pos.le
        _ ≤ r / 2 := by linarith only [hr_pos]
    have hre_bd : |(picardF W1 W2 J (k + 1) (t, x) - x).re| ≤ 4 * C_W * r * η := by
      rw [Complex.sub_re, hform.1, add_sub_cancel_left]
      refine abs_intervalIntegral_le_const ht.1 ht.2 (by positivity) fun s hs => ?_
      have hvb := (vVel_deriv_bounds H (hsub_s s hs) (picardF W1 W2 J k (s, x))).1.1
      have hpr := rScale_etaW_prod_near H.hd H.hh (hnear_s s hs)
      calc |vVel1 W1 J s (picardF W1 W2 J k (s, x))|
          ≤ 2 * C_W * (rScale z d _ * etaW z d h _) := by linarith only [hvb]
        _ ≤ 2 * C_W * (2 * (r * η)) := mul_le_mul_of_nonneg_left hpr (by positivity)
        _ = 4 * C_W * r * η := by ring
    have him_bd : |(picardF W1 W2 J (k + 1) (t, x) - x).im| ≤ 4 * C_W * r * η := by
      rw [Complex.sub_im, hform.2.1, add_sub_cancel_left]
      refine abs_intervalIntegral_le_const ht.1 ht.2 (by positivity) fun s hs => ?_
      have hvb := (vVel_deriv_bounds H (hsub_s s hs) (picardF W1 W2 J k (s, x))).1.2.1
      have hpr := rScale_etaW_prod_near H.hd H.hh (hnear_s s hs)
      calc |vVel2 W2 J s (picardF W1 W2 J k (s, x))|
          ≤ 2 * C_W * (rScale z d _ * etaW z d h _) := by linarith only [hvb]
        _ ≤ 2 * C_W * (2 * (r * η)) := mul_le_mul_of_nonneg_left hpr (by positivity)
        _ = 4 * C_W * r * η := by ring
    have hdisp : ‖picardF W1 W2 J (k + 1) (t, x) - x‖ ≤ 8 * C_W * r * η :=
      (complex_norm_le_abs_re_add_abs_im _).trans (by linarith only [hre_bd, him_bd])
    have hstep_D : ∀ {a b c e : ℝ}, |a| ≤ 32 * C_W * η → |b| ≤ 32 * C_W * η →
        |c| ≤ 3 / 2 → |e| ≤ 1 / 2 → |a * c + b * e| ≤ 64 * C_W * η := fun {a b c e} ha hb hc he => by
      have h1 : |a * c| ≤ 48 * C_W * η := by
        rw [abs_mul]
        calc |a| * |c| ≤ (32 * C_W * η) * (3 / 2) := mul_le_mul ha hc (abs_nonneg _) (by positivity)
          _ = 48 * C_W * η := by ring
      have h2 : |b * e| ≤ 16 * C_W * η := by
        rw [abs_mul]
        calc |b| * |e| ≤ (32 * C_W * η) * (1 / 2) := mul_le_mul hb he (abs_nonneg _) (by positivity)
          _ = 16 * C_W * η := by ring
      exact (abs_add_le _ _).trans (by linarith only [h1, h2])
    have hstep_D' : ∀ {a b c e : ℝ}, |a| ≤ 32 * C_W * η → |b| ≤ 32 * C_W * η →
        |c| ≤ 1 / 2 → |e| ≤ 3 / 2 → |a * c + b * e| ≤ 64 * C_W * η := fun {a b c e} ha hb hc he => by
      rw [add_comm]; exact hstep_D hb ha he hc
    have hdv_s : ∀ s ∈ Set.Icc (0 : ℝ) t,
        |dx (vVel1 W1 J s) (picardF W1 W2 J k (s, x))| ≤ 32 * C_W * η ∧
        |dy (vVel1 W1 J s) (picardF W1 W2 J k (s, x))| ≤ 32 * C_W * η ∧
        |dx (vVel2 W2 J s) (picardF W1 W2 J k (s, x))| ≤ 32 * C_W * η ∧
        |dy (vVel2 W2 J s) (picardF W1 W2 J k (s, x))| ≤ 32 * C_W * η := fun s hs => by
      have hnr := (rScale_etaW_near H.hd H.hh (hnear_s s hs)).2.2.1
      have hvb := (vVel_deriv_bounds H (hsub_s s hs) (picardF W1 W2 J k (s, x))).2.1
      exact ⟨hvb.1.trans (by nlinarith only [hnr, hCW_pos]), hvb.2.1.trans (by nlinarith only [hnr, hCW_pos]),
        hvb.2.2.1.trans (by nlinarith only [hnr, hCW_pos]), hvb.2.2.2.trans (by nlinarith only [hnr, hCW_pos])⟩
    have hDk_s : ∀ s ∈ Set.Icc (0 : ℝ) t,
        |D11 (fun w => picardF W1 W2 J k (s, w)) x| ≤ 3 / 2 ∧
        |D12 (fun w => picardF W1 W2 J k (s, w)) x| ≤ 1 / 2 ∧
        |D21 (fun w => picardF W1 W2 J k (s, w)) x| ≤ 1 / 2 ∧
        |D22 (fun w => picardF W1 W2 J k (s, w)) x| ≤ 3 / 2 := fun s hs => by
      have hih := ih (hsub_s s hs)
      have h64 : 64 * C_W * η ≤ 1 / 2 := by linarith only [hCWη]
      have h1a : |(1 : ℝ)| = 1 := abs_one
      exact ⟨by linarith only [abs_sub_abs_le_abs_sub (D11 (fun w => picardF W1 W2 J k (s, w)) x) 1, h1a, hih.2.1, h64],
        hih.2.2.1.trans h64, hih.2.2.2.1.trans h64,
        by linarith only [abs_sub_abs_le_abs_sub (D22 (fun w => picardF W1 W2 J k (s, w)) x) 1, h1a, hih.2.2.2.2, h64]⟩
    refine ⟨hdisp, ?_, ?_, ?_, ?_⟩
    · dsimp only [D11]; rw [hform.2.2.1, add_sub_cancel_left]
      exact abs_intervalIntegral_le_const ht.1 ht.2 (by positivity) fun s hs =>
        hstep_D (hdv_s s hs).1 (hdv_s s hs).2.1 (hDk_s s hs).1 (hDk_s s hs).2.2.1
    · dsimp only [D12]; rw [hform.2.2.2.1]
      exact abs_intervalIntegral_le_const ht.1 ht.2 (by positivity) fun s hs =>
        hstep_D' (hdv_s s hs).1 (hdv_s s hs).2.1 (hDk_s s hs).2.1 (hDk_s s hs).2.2.2
    · dsimp only [D21]; rw [hform.2.2.2.2.1]
      exact abs_intervalIntegral_le_const ht.1 ht.2 (by positivity) fun s hs =>
        hstep_D (hdv_s s hs).2.2.1 (hdv_s s hs).2.2.2 (hDk_s s hs).1 (hDk_s s hs).2.2.1
    · dsimp only [D22]; rw [hform.2.2.2.2.2, add_sub_cancel_left]
      exact abs_intervalIntegral_le_const ht.1 ht.2 (by positivity) fun s hs =>
        hstep_D' (hdv_s s hs).2.2.1 (hdv_s s hs).2.2.2 (hDk_s s hs).2.1 (hDk_s s hs).2.2.2

/-- Geometric contraction of Picard iterates in position and first spatial derivatives. -/
lemma picardF_contraction {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℂ) :
    let r := rScale z d x
    let η := etaW z d h x
    let Fk := fun w => picardF W1 W2 J k (t, w)
    let Fkp := fun w => picardF W1 W2 J (k + 1) (t, w)
    ‖Fkp x - Fk x‖ ≤ 8 * C_W * r * η * (1 / 2 : ℝ) ^ k ∧
    |D11 Fkp x - D11 Fk x| ≤ 64 * C_W * η * (1 / 2 : ℝ) ^ k ∧
    |D12 Fkp x - D12 Fk x| ≤ 64 * C_W * η * (1 / 2 : ℝ) ^ k ∧
    |D21 Fkp x - D21 Fk x| ≤ 64 * C_W * η * (1 / 2 : ℝ) ^ k ∧
    |D22 Fkp x - D22 Fk x| ≤ 64 * C_W * η * (1 / 2 : ℝ) ^ k := by
  dsimp only
  set r := rScale z d x
  set η := etaW z d h x
  have hr_pos : 0 < r := rScale_pos H.hd x
  have hη_pos : 0 < η := etaW_pos H.hd H.hh x
  have hCW_pos : 0 < C_W := by linarith only [H.hCW]
  have hsm : (C_W + C_J) * η ≤ 1 / 10 ^ 5 := small_CW_eta H x
  have hCWη : C_W * η ≤ 1 / 10 ^ 5 := by nlinarith only [hsm, H.hCJ, hη_pos]
  have hv := contDiff_vVel H
  induction k generalizing t with
  | zero =>
    have hb := picardF_disp_and_deriv H 1 ht x
    have hid := D_id x
    simpa only [pow_zero, mul_one, picardF, show D11 (fun w => w) x = 1 from hid.1,
      show D12 (fun w => w) x = 0 from hid.2.1, show D21 (fun w => w) x = 0 from hid.2.2.1,
      show D22 (fun w => w) x = 1 from hid.2.2.2, sub_zero] using hb
  | succ k ih =>
    have hf1 := picardF_integral_formulas H (k + 1) t x
    have hf0 := picardF_integral_formulas H k t x
    have hsub_s : ∀ s ∈ Set.Icc (0 : ℝ) t, s ∈ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    have hnear_s : ∀ (m : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) t → ‖picardF W1 W2 J m (s, x) - x‖ ≤ r / 2 := fun m s hs => by
      have hm := (picardF_disp_and_deriv H m (hsub_s s hs) x).1
      calc ‖picardF W1 W2 J m (s, x) - x‖ ≤ 8 * C_W * r * η := hm
        _ = 8 * (C_W * η) * r := by ring
        _ ≤ 8 * (1 / 10 ^ 5) * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCWη (by norm_num)) hr_pos.le
        _ ≤ r / 2 := by linarith only [hr_pos]
    have hcont_re_v : ∀ m : ℕ, Continuous (fun s : ℝ => vVel1 W1 J s (picardF W1 W2 J m (s, x))) := fun m =>
      (contDiff_vVel_comp H (contDiff_id (𝕜 := ℝ) (E := ℝ))
        ((contDiff_picardF H m).comp ((contDiff_id (𝕜 := ℝ) (E := ℝ)).prodMk (contDiff_const (c := x))))).1.continuous
    have hcont_im_v : ∀ m : ℕ, Continuous (fun s : ℝ => vVel2 W2 J s (picardF W1 W2 J m (s, x))) := fun m =>
      (contDiff_vVel_comp H (contDiff_id (𝕜 := ℝ) (E := ℝ))
        ((contDiff_picardF H m).comp ((contDiff_id (𝕜 := ℝ) (E := ℝ)).prodMk (contDiff_const (c := x))))).2.continuous
    have hre_diff : |(picardF W1 W2 J (k + 2) (t, x) - picardF W1 W2 J (k + 1) (t, x)).re| ≤
        4 * C_W * r * η * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [Complex.sub_re, hf1.1, hf0.1, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub ((hcont_re_v (k + 1)).intervalIntegrable 0 t) ((hcont_re_v k).intervalIntegrable 0 t)]
      refine abs_intervalIntegral_le_const ht.1 ht.2 (by positivity) fun s hs => ?_
      have hlip := (vVel_local_lipschitz H (hsub_s s hs) (hnear_s k s hs) (hnear_s (k + 1) s hs)).1.1
      have hih := (ih (hsub_s s hs)).1
      calc |vVel1 W1 J s (picardF W1 W2 J (k + 1) (s, x)) - vVel1 W1 J s (picardF W1 W2 J k (s, x))|
          ≤ 64 * C_W * η * ‖picardF W1 W2 J (k + 1) (s, x) - picardF W1 W2 J k (s, x)‖ := hlip
        _ ≤ 64 * C_W * η * (8 * C_W * r * η * (1 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hih (by positivity)
        _ = (256 * (C_W * η)) * (2 * C_W * r * η * (1 / 2 : ℝ) ^ k) := by ring
        _ ≤ 1 * (2 * C_W * r * η * (1 / 2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_right (by linarith only [hCWη]) (by positivity)
        _ = 4 * C_W * r * η * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    have him_diff : |(picardF W1 W2 J (k + 2) (t, x) - picardF W1 W2 J (k + 1) (t, x)).im| ≤
        4 * C_W * r * η * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [Complex.sub_im, hf1.2.1, hf0.2.1, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub ((hcont_im_v (k + 1)).intervalIntegrable 0 t) ((hcont_im_v k).intervalIntegrable 0 t)]
      refine abs_intervalIntegral_le_const ht.1 ht.2 (by positivity) fun s hs => ?_
      have hlip := (vVel_local_lipschitz H (hsub_s s hs) (hnear_s k s hs) (hnear_s (k + 1) s hs)).1.2.1
      have hih := (ih (hsub_s s hs)).1
      calc |vVel2 W2 J s (picardF W1 W2 J (k + 1) (s, x)) - vVel2 W2 J s (picardF W1 W2 J k (s, x))|
          ≤ 64 * C_W * η * ‖picardF W1 W2 J (k + 1) (s, x) - picardF W1 W2 J k (s, x)‖ := hlip
        _ ≤ 64 * C_W * η * (8 * C_W * r * η * (1 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hih (by positivity)
        _ = (256 * (C_W * η)) * (2 * C_W * r * η * (1 / 2 : ℝ) ^ k) := by ring
        _ ≤ 1 * (2 * C_W * r * η * (1 / 2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_right (by linarith only [hCWη]) (by positivity)
        _ = 4 * C_W * r * η * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    have hdisp : ‖picardF W1 W2 J (k + 2) (t, x) - picardF W1 W2 J (k + 1) (t, x)‖ ≤
        8 * C_W * r * η * (1 / 2 : ℝ) ^ (k + 1) :=
      (complex_norm_le_abs_re_add_abs_im _).trans (by linarith only [hre_diff, him_diff])
    have hpath_c : ∀ m : ℕ, Continuous (fun s : ℝ => (s, picardF W1 W2 J m (s, x))) := fun m =>
      continuous_id.prodMk ((contDiff_picardF H m).continuous.comp (continuous_id.prodMk continuous_const))
    have hstep_alg : ∀ {a₁ a₀ b₁ b₀ c₁ c₀ e₁ e₀ : ℝ},
        |a₁ - a₀| ≤ 8192 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k →
        |b₁ - b₀| ≤ 8192 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k →
        |a₀| ≤ 32 * C_W * η → |b₀| ≤ 32 * C_W * η →
        |c₁| ≤ 3 / 2 → |e₁| ≤ 3 / 2 →
        |c₁ - c₀| ≤ 64 * C_W * η * (1 / 2 : ℝ) ^ k →
        |e₁ - e₀| ≤ 64 * C_W * η * (1 / 2 : ℝ) ^ k →
        |(a₁ * c₁ + b₁ * e₁) - (a₀ * c₀ + b₀ * e₀)| ≤ 64 * C_W * η * (1 / 2 : ℝ) ^ (k + 1) :=
      fun {a₁ a₀ b₁ b₀ c₁ c₀ e₁ e₀} hda hdb ha0 hb0 hc1 he1 hdc hde => by
        have hsplit : (a₁ * c₁ + b₁ * e₁) - (a₀ * c₀ + b₀ * e₀) =
            (a₁ - a₀) * c₁ + a₀ * (c₁ - c₀) + ((b₁ - b₀) * e₁ + b₀ * (e₁ - e₀)) := by ring
        rw [hsplit]
        have h1 : |(a₁ - a₀) * c₁| ≤ 12288 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by
          rw [abs_mul]
          calc _ ≤ (8192 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k) * (3 / 2) :=
                mul_le_mul hda hc1 (abs_nonneg _) (by positivity)
            _ = 12288 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by ring
        have h2 : |a₀ * (c₁ - c₀)| ≤ 2048 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by
          rw [abs_mul]
          calc _ ≤ (32 * C_W * η) * (64 * C_W * η * (1 / 2 : ℝ) ^ k) :=
                mul_le_mul ha0 hdc (abs_nonneg _) (by positivity)
            _ = 2048 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by ring
        have h3 : |(b₁ - b₀) * e₁| ≤ 12288 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by
          rw [abs_mul]
          calc _ ≤ (8192 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k) * (3 / 2) :=
                mul_le_mul hdb he1 (abs_nonneg _) (by positivity)
            _ = 12288 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by ring
        have h4 : |b₀ * (e₁ - e₀)| ≤ 2048 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by
          rw [abs_mul]
          calc _ ≤ (32 * C_W * η) * (64 * C_W * η * (1 / 2 : ℝ) ^ k) :=
                mul_le_mul hb0 hde (abs_nonneg _) (by positivity)
            _ = 2048 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by ring
        have hsum_bd : 28672 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k ≤ 64 * C_W * η * (1 / 2 : ℝ) ^ (k + 1) := by
          rw [pow_succ]
          calc 28672 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k = (28672 * (C_W * η)) * (C_W * η * (1 / 2 : ℝ) ^ k) := by ring
            _ ≤ 32 * (C_W * η * (1 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_right (by linarith only [hCWη]) (by positivity)
            _ = 64 * C_W * η * ((1 / 2 : ℝ) ^ k * (1 / 2)) := by ring
        calc _ ≤ |(a₁ - a₀) * c₁ + a₀ * (c₁ - c₀)| + |(b₁ - b₀) * e₁ + b₀ * (e₁ - e₀)| := abs_add_le _ _
          _ ≤ (|(a₁ - a₀) * c₁| + |a₀ * (c₁ - c₀)|) + (|(b₁ - b₀) * e₁| + |b₀ * (e₁ - e₀)|) := by
              exact add_le_add (abs_add_le _ _) (abs_add_le _ _)
          _ ≤ 64 * C_W * η * (1 / 2 : ℝ) ^ (k + 1) := by linarith only [h1, h2, h3, h4, hsum_bd]
    have hdv_lip_s : ∀ s ∈ Set.Icc (0 : ℝ) t,
        |dx (vVel1 W1 J s) (picardF W1 W2 J (k + 1) (s, x)) - dx (vVel1 W1 J s) (picardF W1 W2 J k (s, x))| ≤
          8192 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k ∧
        |dy (vVel1 W1 J s) (picardF W1 W2 J (k + 1) (s, x)) - dy (vVel1 W1 J s) (picardF W1 W2 J k (s, x))| ≤
          8192 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k ∧
        |dx (vVel2 W2 J s) (picardF W1 W2 J (k + 1) (s, x)) - dx (vVel2 W2 J s) (picardF W1 W2 J k (s, x))| ≤
          8192 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k ∧
        |dy (vVel2 W2 J s) (picardF W1 W2 J (k + 1) (s, x)) - dy (vVel2 W2 J s) (picardF W1 W2 J k (s, x))| ≤
          8192 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := fun s hs => by
      have hlip := (vVel_local_lipschitz H (hsub_s s hs) (hnear_s k s hs) (hnear_s (k + 1) s hs)).2
      have hih := (ih (hsub_s s hs)).1
      have hfac : 1024 * C_W * (η / r) * (8 * C_W * r * η * (1 / 2 : ℝ) ^ k) =
          8192 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by field_simp [hr_pos.ne']; ring
      exact ⟨hlip.1.trans ((mul_le_mul_of_nonneg_left hih (by positivity)).trans_eq hfac),
        hlip.2.1.trans ((mul_le_mul_of_nonneg_left hih (by positivity)).trans_eq hfac),
        hlip.2.2.1.trans ((mul_le_mul_of_nonneg_left hih (by positivity)).trans_eq hfac),
        hlip.2.2.2.trans ((mul_le_mul_of_nonneg_left hih (by positivity)).trans_eq hfac)⟩
    have hdv0_s : ∀ s ∈ Set.Icc (0 : ℝ) t,
        |dx (vVel1 W1 J s) (picardF W1 W2 J k (s, x))| ≤ 32 * C_W * η ∧
        |dy (vVel1 W1 J s) (picardF W1 W2 J k (s, x))| ≤ 32 * C_W * η ∧
        |dx (vVel2 W2 J s) (picardF W1 W2 J k (s, x))| ≤ 32 * C_W * η ∧
        |dy (vVel2 W2 J s) (picardF W1 W2 J k (s, x))| ≤ 32 * C_W * η := fun s hs => by
      have hnr := (rScale_etaW_near H.hd H.hh (hnear_s k s hs)).2.2.1
      have hvb := (vVel_deriv_bounds H (hsub_s s hs) (picardF W1 W2 J k (s, x))).2.1
      exact ⟨hvb.1.trans (by nlinarith only [hnr, hCW_pos]), hvb.2.1.trans (by nlinarith only [hnr, hCW_pos]),
        hvb.2.2.1.trans (by nlinarith only [hnr, hCW_pos]), hvb.2.2.2.trans (by nlinarith only [hnr, hCW_pos])⟩
    have hD1_s : ∀ s ∈ Set.Icc (0 : ℝ) t,
        |D11 (fun w => picardF W1 W2 J (k + 1) (s, w)) x| ≤ 3 / 2 ∧
        |D12 (fun w => picardF W1 W2 J (k + 1) (s, w)) x| ≤ 3 / 2 ∧
        |D21 (fun w => picardF W1 W2 J (k + 1) (s, w)) x| ≤ 3 / 2 ∧
        |D22 (fun w => picardF W1 W2 J (k + 1) (s, w)) x| ≤ 3 / 2 := fun s hs => by
      have hb := picardF_disp_and_deriv H (k + 1) (hsub_s s hs) x
      have h64 : 64 * C_W * η ≤ 1 / 2 := by linarith only [hCWη]
      have h1a : |(1 : ℝ)| = 1 := abs_one
      exact ⟨by linarith only [abs_sub_abs_le_abs_sub (D11 (fun w => picardF W1 W2 J (k + 1) (s, w)) x) 1, h1a, hb.2.1, h64],
        hb.2.2.1.trans (by linarith only [h64]), hb.2.2.2.1.trans (by linarith only [h64]),
        by linarith only [abs_sub_abs_le_abs_sub (D22 (fun w => picardF W1 W2 J (k + 1) (s, w)) x) 1, h1a, hb.2.2.2.2, h64]⟩
    have hci1x : ∀ m : ℕ, IntervalIntegrable
        (fun s : ℝ => dx (vVel1 W1 J s) (picardF W1 W2 J m (s, x)) * dx (fun w => (picardF W1 W2 J m (s, w)).re) x +
          dy (vVel1 W1 J s) (picardF W1 W2 J m (s, x)) * dx (fun w => (picardF W1 W2 J m (s, w)).im) x) volume 0 t := fun m =>
      ((((cont_dx_tx hv.1).comp (hpath_c m)).mul (cont_picardF_D H m x).1).add
        (((cont_dy_tx hv.1).comp (hpath_c m)).mul (cont_picardF_D H m x).2.2.1)).intervalIntegrable 0 t
    have hci1y : ∀ m : ℕ, IntervalIntegrable
        (fun s : ℝ => dx (vVel1 W1 J s) (picardF W1 W2 J m (s, x)) * dy (fun w => (picardF W1 W2 J m (s, w)).re) x +
          dy (vVel1 W1 J s) (picardF W1 W2 J m (s, x)) * dy (fun w => (picardF W1 W2 J m (s, w)).im) x) volume 0 t := fun m =>
      ((((cont_dx_tx hv.1).comp (hpath_c m)).mul (cont_picardF_D H m x).2.1).add
        (((cont_dy_tx hv.1).comp (hpath_c m)).mul (cont_picardF_D H m x).2.2.2)).intervalIntegrable 0 t
    have hci2x : ∀ m : ℕ, IntervalIntegrable
        (fun s : ℝ => dx (vVel2 W2 J s) (picardF W1 W2 J m (s, x)) * dx (fun w => (picardF W1 W2 J m (s, w)).re) x +
          dy (vVel2 W2 J s) (picardF W1 W2 J m (s, x)) * dx (fun w => (picardF W1 W2 J m (s, w)).im) x) volume 0 t := fun m =>
      ((((cont_dx_tx hv.2.1).comp (hpath_c m)).mul (cont_picardF_D H m x).1).add
        (((cont_dy_tx hv.2.1).comp (hpath_c m)).mul (cont_picardF_D H m x).2.2.1)).intervalIntegrable 0 t
    have hci2y : ∀ m : ℕ, IntervalIntegrable
        (fun s : ℝ => dx (vVel2 W2 J s) (picardF W1 W2 J m (s, x)) * dy (fun w => (picardF W1 W2 J m (s, w)).re) x +
          dy (vVel2 W2 J s) (picardF W1 W2 J m (s, x)) * dy (fun w => (picardF W1 W2 J m (s, w)).im) x) volume 0 t := fun m =>
      ((((cont_dx_tx hv.2.1).comp (hpath_c m)).mul (cont_picardF_D H m x).2.1).add
        (((cont_dy_tx hv.2.1).comp (hpath_c m)).mul (cont_picardF_D H m x).2.2.2)).intervalIntegrable 0 t
    refine ⟨hdisp, ?_, ?_, ?_, ?_⟩
    · dsimp only [D11]; rw [hf1.2.2.1, hf0.2.2.1, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hci1x (k + 1)) (hci1x k)]
      exact abs_intervalIntegral_le_const ht.1 ht.2 (by positivity) fun s hs =>
        hstep_alg (hdv_lip_s s hs).1 (hdv_lip_s s hs).2.1 (hdv0_s s hs).1 (hdv0_s s hs).2.1
          (hD1_s s hs).1 (hD1_s s hs).2.2.1 (ih (hsub_s s hs)).2.1 (ih (hsub_s s hs)).2.2.2.1
    · dsimp only [D12]; rw [hf1.2.2.2.1, hf0.2.2.2.1,
        ← intervalIntegral.integral_sub (hci1y (k + 1)) (hci1y k)]
      exact abs_intervalIntegral_le_const ht.1 ht.2 (by positivity) fun s hs =>
        hstep_alg (hdv_lip_s s hs).1 (hdv_lip_s s hs).2.1 (hdv0_s s hs).1 (hdv0_s s hs).2.1
          (hD1_s s hs).2.1 (hD1_s s hs).2.2.2 (ih (hsub_s s hs)).2.2.1 (ih (hsub_s s hs)).2.2.2.2
    · dsimp only [D21]; rw [hf1.2.2.2.2.1, hf0.2.2.2.2.1,
        ← intervalIntegral.integral_sub (hci2x (k + 1)) (hci2x k)]
      exact abs_intervalIntegral_le_const ht.1 ht.2 (by positivity) fun s hs =>
        hstep_alg (hdv_lip_s s hs).2.2.1 (hdv_lip_s s hs).2.2.2 (hdv0_s s hs).2.2.1 (hdv0_s s hs).2.2.2
          (hD1_s s hs).1 (hD1_s s hs).2.2.1 (ih (hsub_s s hs)).2.1 (ih (hsub_s s hs)).2.2.2.1
    · dsimp only [D22]; rw [hf1.2.2.2.2.2, hf0.2.2.2.2.2, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hci2y (k + 1)) (hci2y k)]
      exact abs_intervalIntegral_le_const ht.1 ht.2 (by positivity) fun s hs =>
        hstep_alg (hdv_lip_s s hs).2.2.1 (hdv_lip_s s hs).2.2.2 (hdv0_s s hs).2.2.1 (hdv0_s s hs).2.2.2
          (hD1_s s hs).2.1 (hD1_s s hs).2.2.2 (ih (hsub_s s hs)).2.2.1 (ih (hsub_s s hs)).2.2.2.2

/-- Second-order Taylor expansion `DF_{k+1}(1, x) = I + DW(x) + O((C_W + C_J)^2 * η(x)^2)`. -/
lemma picardMap_taylor {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (k : ℕ) (x : ℂ) :
    let F := picardMap W1 W2 J (k + 1)
    let η := etaW z d h x
    |D11 F x - (1 + dx W1 x)| ≤ 20000 * (C_W + C_J) ^ 2 * η ^ 2 ∧
    |D12 F x - dy W1 x| ≤ 20000 * (C_W + C_J) ^ 2 * η ^ 2 ∧
    |D21 F x - dx W2 x| ≤ 20000 * (C_W + C_J) ^ 2 * η ^ 2 ∧
    |D22 F x - (1 + dy W2 x)| ≤ 20000 * (C_W + C_J) ^ 2 * η ^ 2 := by
  dsimp only
  set r := rScale z d x
  set η := etaW z d h x
  have hr_pos : 0 < r := rScale_pos H.hd x
  have hη_pos : 0 < η := etaW_pos H.hd H.hh x
  have hCW_pos : 0 < C_W := by linarith only [H.hCW]
  have hCJ_pos : 0 < C_J := by linarith only [H.hCJ]
  have hsm : (C_W + C_J) * η ≤ 1 / 10 ^ 5 := small_CW_eta H x
  have hCWη : C_W * η ≤ 1 / 10 ^ 5 := by nlinarith only [hsm, hCJ_pos, hη_pos]
  have hform := picardF_integral_formulas H k 1 x
  have hW := H.hW_bd x
  have hnear_s : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖picardF W1 W2 J k (s, x) - x‖ ≤ r / 2 := fun s hs => by
    have hm := (picardF_disp_and_deriv H k hs x).1
    calc ‖picardF W1 W2 J k (s, x) - x‖ ≤ 8 * C_W * r * η := hm
      _ = 8 * (C_W * η) * r := by ring
      _ ≤ 8 * (1 / 10 ^ 5) * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCWη (by norm_num)) hr_pos.le
      _ ≤ r / 2 := by linarith only [hr_pos]
  have hv := contDiff_vVel H
  have hFk := contDiff_picardF H k
  have hpath : Continuous (fun s : ℝ => (s, picardF W1 W2 J k (s, x))) :=
    continuous_id.prodMk (hFk.continuous.comp (continuous_id.prodMk continuous_const))
  have hc_re_x : Continuous (fun s : ℝ => dx (fun w => (picardF W1 W2 J k (s, w)).re) x) :=
    (cont_dx_tx (g := fun s w => (picardF W1 W2 J k (s, w)).re) (Complex.reCLM.contDiff.comp hFk)).comp
      (continuous_id.prodMk continuous_const)
  have hc_re_y : Continuous (fun s : ℝ => dy (fun w => (picardF W1 W2 J k (s, w)).re) x) :=
    (cont_dy_tx (g := fun s w => (picardF W1 W2 J k (s, w)).re) (Complex.reCLM.contDiff.comp hFk)).comp
      (continuous_id.prodMk continuous_const)
  have hc_im_x : Continuous (fun s : ℝ => dx (fun w => (picardF W1 W2 J k (s, w)).im) x) :=
    (cont_dx_tx (g := fun s w => (picardF W1 W2 J k (s, w)).im) (Complex.imCLM.contDiff.comp hFk)).comp
      (continuous_id.prodMk continuous_const)
  have hc_im_y : Continuous (fun s : ℝ => dy (fun w => (picardF W1 W2 J k (s, w)).im) x) :=
    (cont_dy_tx (g := fun s w => (picardF W1 W2 J k (s, w)).im) (Complex.imCLM.contDiff.comp hFk)).comp
      (continuous_id.prodMk continuous_const)
  have hstep : ∀ {a_f a_x dw b_f d_main d_off : ℝ},
      |a_f - a_x| ≤ 8192 * C_W ^ 2 * η ^ 2 →
      |a_x - dw| ≤ 16 * C_W * C_J * η ^ 2 →
      |dw| ≤ C_W * η → |b_f| ≤ 32 * C_W * η →
      |d_main - 1| ≤ 64 * C_W * η → |d_off| ≤ 64 * C_W * η →
      |(a_f * d_main + b_f * d_off) - dw| ≤ 20000 * (C_W + C_J) ^ 2 * η ^ 2 :=
    fun {a_f a_x dw b_f d_main d_off} haf hax hdw hbf hdm hdo => by
      have h1a : |(1 : ℝ)| = 1 := abs_one
      have hdm_abs : |d_main| ≤ 3 / 2 := by
        linarith only [abs_sub_abs_le_abs_sub d_main 1, h1a, hdm, show 64 * C_W * η ≤ 1 / 2 by linarith only [hCWη]]
      have hsplit : (a_f * d_main + b_f * d_off) - dw =
          ((a_f - a_x) * d_main + (a_x - dw) * d_main) + (dw * (d_main - 1) + b_f * d_off) := by ring
      rw [hsplit]
      have t1 : |(a_f - a_x) * d_main| ≤ 12288 * C_W ^ 2 * η ^ 2 := by
        rw [abs_mul]
        calc _ ≤ (8192 * C_W ^ 2 * η ^ 2) * (3 / 2) := mul_le_mul haf hdm_abs (abs_nonneg _) (by positivity)
          _ = 12288 * C_W ^ 2 * η ^ 2 := by ring
      have t2 : |(a_x - dw) * d_main| ≤ 24 * C_W * C_J * η ^ 2 := by
        rw [abs_mul]
        calc _ ≤ (16 * C_W * C_J * η ^ 2) * (3 / 2) := mul_le_mul hax hdm_abs (abs_nonneg _) (by positivity)
          _ = 24 * C_W * C_J * η ^ 2 := by ring
      have t3 : |dw * (d_main - 1)| ≤ 64 * C_W ^ 2 * η ^ 2 := by
        rw [abs_mul]
        calc _ ≤ (C_W * η) * (64 * C_W * η) := mul_le_mul hdw hdm (abs_nonneg _) (by positivity)
          _ = 64 * C_W ^ 2 * η ^ 2 := by ring
      have t4 : |b_f * d_off| ≤ 2048 * C_W ^ 2 * η ^ 2 := by
        rw [abs_mul]
        calc _ ≤ (32 * C_W * η) * (64 * C_W * η) := mul_le_mul hbf hdo (abs_nonneg _) (by positivity)
          _ = 2048 * C_W ^ 2 * η ^ 2 := by ring
      have hsq_exp : 20000 * (C_W + C_J) ^ 2 * η ^ 2 =
          20000 * C_W ^ 2 * η ^ 2 + 40000 * C_W * C_J * η ^ 2 + 20000 * C_J ^ 2 * η ^ 2 := by ring
      calc _ ≤ |(a_f - a_x) * d_main + (a_x - dw) * d_main| + |dw * (d_main - 1) + b_f * d_off| := abs_add_le _ _
        _ ≤ (|(a_f - a_x) * d_main| + |(a_x - dw) * d_main|) + (|dw * (d_main - 1)| + |b_f * d_off|) := by
            exact add_le_add (abs_add_le _ _) (abs_add_le _ _)
        _ ≤ 20000 * (C_W + C_J) ^ 2 * η ^ 2 := by
            rw [hsq_exp]
            have hnn1 : 0 ≤ C_W ^ 2 * η ^ 2 := by positivity
            have hnn2 : 0 ≤ C_W * C_J * η ^ 2 := by positivity
            have hnn3 : 0 ≤ C_J ^ 2 * η ^ 2 := by positivity
            linarith only [t1, t2, t3, t4, hnn1, hnn2, hnn3]
  have hdiff_v : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |dx (vVel1 W1 J s) (picardF W1 W2 J k (s, x)) - dx (vVel1 W1 J s) x| ≤ 8192 * C_W ^ 2 * η ^ 2 ∧
      |dy (vVel1 W1 J s) (picardF W1 W2 J k (s, x)) - dy (vVel1 W1 J s) x| ≤ 8192 * C_W ^ 2 * η ^ 2 ∧
      |dx (vVel2 W2 J s) (picardF W1 W2 J k (s, x)) - dx (vVel2 W2 J s) x| ≤ 8192 * C_W ^ 2 * η ^ 2 ∧
      |dy (vVel2 W2 J s) (picardF W1 W2 J k (s, x)) - dy (vVel2 W2 J s) x| ≤ 8192 * C_W ^ 2 * η ^ 2 := fun s hs => by
    have h0 : ‖x - x‖ ≤ r / 2 := by rw [sub_self, norm_zero]; positivity
    have hlip := (vVel_local_lipschitz H hs h0 (hnear_s s hs)).2
    have hd := (picardF_disp_and_deriv H k hs x).1
    have hfac : 1024 * C_W * (η / r) * (8 * C_W * r * η) = 8192 * C_W ^ 2 * η ^ 2 := by field_simp [hr_pos.ne']; ring
    exact ⟨hlip.1.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq hfac),
      hlip.2.1.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq hfac),
      hlip.2.2.1.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq hfac),
      hlip.2.2.2.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq hfac)⟩
  have hdv_s : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |dx (vVel1 W1 J s) (picardF W1 W2 J k (s, x))| ≤ 32 * C_W * η ∧
      |dy (vVel1 W1 J s) (picardF W1 W2 J k (s, x))| ≤ 32 * C_W * η ∧
      |dx (vVel2 W2 J s) (picardF W1 W2 J k (s, x))| ≤ 32 * C_W * η ∧
      |dy (vVel2 W2 J s) (picardF W1 W2 J k (s, x))| ≤ 32 * C_W * η := fun s hs => by
    have hnr := (rScale_etaW_near H.hd H.hh (hnear_s s hs)).2.2.1
    have hvb := (vVel_deriv_bounds H hs (picardF W1 W2 J k (s, x))).2.1
    exact ⟨hvb.1.trans (by nlinarith only [hnr, hCW_pos]), hvb.2.1.trans (by nlinarith only [hnr, hCW_pos]),
      hvb.2.2.1.trans (by nlinarith only [hnr, hCW_pos]), hvb.2.2.2.trans (by nlinarith only [hnr, hCW_pos])⟩
  have hconst_int : ∀ c : ℝ, c = ∫ _ in (0 : ℝ)..1, c := fun c => by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : D11 (picardMap W1 W2 J (k + 1)) x - (1 + dx W1 x) =
        ∫ s in (0 : ℝ)..1, ((dx (vVel1 W1 J s) (picardF W1 W2 J k (s, x)) * dx (fun w => (picardF W1 W2 J k (s, w)).re) x +
          dy (vVel1 W1 J s) (picardF W1 W2 J k (s, x)) * dx (fun w => (picardF W1 W2 J k (s, w)).im) x) - dx W1 x) := by
      dsimp only [D11, picardMap]
      rw [hform.2.2.1, show 1 + (∫ s in (0 : ℝ)..1, _) - (1 + dx W1 x) = (∫ s in (0 : ℝ)..1, _) - dx W1 x by ring]
      conv_lhs => rw [hconst_int (dx W1 x)]
      exact (intervalIntegral.integral_sub
        ((((cont_dx_tx hv.1).comp hpath).mul hc_re_x).add (((cont_dy_tx hv.1).comp hpath).mul hc_im_x) |>.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1)).symm
    rw [heq]
    exact abs_intervalIntegral_le_const zero_le_one le_rfl (by positivity) fun s hs =>
      hstep (hdiff_v s hs).1 (vVel_deriv_bounds H hs x).2.2.1.1 hW.2.2.1 (hdv_s s hs).2.1
        (picardF_disp_and_deriv H k hs x).2.1 (picardF_disp_and_deriv H k hs x).2.2.2.1
  · have heq : D12 (picardMap W1 W2 J (k + 1)) x - dy W1 x =
        ∫ s in (0 : ℝ)..1, ((dy (vVel1 W1 J s) (picardF W1 W2 J k (s, x)) * dy (fun w => (picardF W1 W2 J k (s, w)).im) x +
          dx (vVel1 W1 J s) (picardF W1 W2 J k (s, x)) * dy (fun w => (picardF W1 W2 J k (s, w)).re) x) - dy W1 x) := by
      dsimp only [D12, picardMap]; rw [hform.2.2.2.1]
      have hcomm : (fun s => dx (vVel1 W1 J s) (picardF W1 W2 J k (s, x)) * dy (fun w => (picardF W1 W2 J k (s, w)).re) x +
          dy (vVel1 W1 J s) (picardF W1 W2 J k (s, x)) * dy (fun w => (picardF W1 W2 J k (s, w)).im) x) =
          fun s => dy (vVel1 W1 J s) (picardF W1 W2 J k (s, x)) * dy (fun w => (picardF W1 W2 J k (s, w)).im) x +
            dx (vVel1 W1 J s) (picardF W1 W2 J k (s, x)) * dy (fun w => (picardF W1 W2 J k (s, w)).re) x :=
        funext fun s => add_comm _ _
      rw [hcomm]; conv_lhs => rw [hconst_int (dy W1 x)]
      exact (intervalIntegral.integral_sub
        ((((cont_dy_tx hv.1).comp hpath).mul hc_im_y).add (((cont_dx_tx hv.1).comp hpath).mul hc_re_y) |>.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1)).symm
    rw [heq]
    exact abs_intervalIntegral_le_const zero_le_one le_rfl (by positivity) fun s hs =>
      hstep (hdiff_v s hs).2.1 (vVel_deriv_bounds H hs x).2.2.1.2.1 hW.2.2.2.1 (hdv_s s hs).1
        (picardF_disp_and_deriv H k hs x).2.2.2.2 (picardF_disp_and_deriv H k hs x).2.2.1
  · have heq : D21 (picardMap W1 W2 J (k + 1)) x - dx W2 x =
        ∫ s in (0 : ℝ)..1, ((dx (vVel2 W2 J s) (picardF W1 W2 J k (s, x)) * dx (fun w => (picardF W1 W2 J k (s, w)).re) x +
          dy (vVel2 W2 J s) (picardF W1 W2 J k (s, x)) * dx (fun w => (picardF W1 W2 J k (s, w)).im) x) - dx W2 x) := by
      dsimp only [D21, picardMap]; rw [hform.2.2.2.2.1]
      conv_lhs => rw [hconst_int (dx W2 x)]
      exact (intervalIntegral.integral_sub
        ((((cont_dx_tx hv.2.1).comp hpath).mul hc_re_x).add (((cont_dy_tx hv.2.1).comp hpath).mul hc_im_x) |>.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1)).symm
    rw [heq]
    exact abs_intervalIntegral_le_const zero_le_one le_rfl (by positivity) fun s hs =>
      hstep (hdiff_v s hs).2.2.1 (vVel_deriv_bounds H hs x).2.2.1.2.2.1 hW.2.2.2.2.1 (hdv_s s hs).2.2.2
        (picardF_disp_and_deriv H k hs x).2.1 (picardF_disp_and_deriv H k hs x).2.2.2.1
  · have heq : D22 (picardMap W1 W2 J (k + 1)) x - (1 + dy W2 x) =
        ∫ s in (0 : ℝ)..1, ((dy (vVel2 W2 J s) (picardF W1 W2 J k (s, x)) * dy (fun w => (picardF W1 W2 J k (s, w)).im) x +
          dx (vVel2 W2 J s) (picardF W1 W2 J k (s, x)) * dy (fun w => (picardF W1 W2 J k (s, w)).re) x) - dy W2 x) := by
      dsimp only [D22, picardMap]
      rw [hform.2.2.2.2.2, show 1 + (∫ s in (0 : ℝ)..1, _) - (1 + dy W2 x) = (∫ s in (0 : ℝ)..1, _) - dy W2 x by ring]
      have hcomm : (fun s => dx (vVel2 W2 J s) (picardF W1 W2 J k (s, x)) * dy (fun w => (picardF W1 W2 J k (s, w)).re) x +
          dy (vVel2 W2 J s) (picardF W1 W2 J k (s, x)) * dy (fun w => (picardF W1 W2 J k (s, w)).im) x) =
          fun s => dy (vVel2 W2 J s) (picardF W1 W2 J k (s, x)) * dy (fun w => (picardF W1 W2 J k (s, w)).im) x +
            dx (vVel2 W2 J s) (picardF W1 W2 J k (s, x)) * dy (fun w => (picardF W1 W2 J k (s, w)).re) x :=
        funext fun s => add_comm _ _
      rw [hcomm]; conv_lhs => rw [hconst_int (dy W2 x)]
      exact (intervalIntegral.integral_sub
        ((((cont_dy_tx hv.2.1).comp hpath).mul hc_im_y).add (((cont_dx_tx hv.2.1).comp hpath).mul hc_re_y) |>.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1)).symm
    rw [heq]
    exact abs_intervalIntegral_le_const zero_le_one le_rfl (by positivity) fun s hs =>
      hstep (hdiff_v s hs).2.2.2 (vVel_deriv_bounds H hs x).2.2.1.2.2.2 hW.2.2.2.2.2.1 (hdv_s s hs).2.2.1
        (picardF_disp_and_deriv H k hs x).2.2.2.2 (picardF_disp_and_deriv H k hs x).2.2.1

/-! ### Part 3: Exponentially Small Moser Jacobian Defect -/

/-- Moser continuity cancellation at any `t ∈ [0, 1]` and `y : ℂ`. -/
private lemma moser_continuity_id {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℂ) :
    (1 - J y) + (1 - t) * (dx J y * vVel1 W1 J t y + dy J y * vVel2 W2 J t y) +
      rhoT J t y * (dx (vVel1 W1 J t) y + dy (vVel2 W2 J t) y) = 0 := by
  have hρ_pos : 0 < rhoT J t y := by linarith only [(rhoT_bounds H t y).2.1]
  have hdxv : dx (vVel1 W1 J t) y = (dx W1 y * rhoT J t y - W1 y * ((1 - t) * dx J y)) / rhoT J t y ^ 2 := by
    have hdf : HasDerivAt (fun s : ℝ => W1 (y + (s : ℂ))) (dx W1 y) 0 :=
      (hasDerivAt_x_comp (H.hW1.differentiable smTop_ne_zero y)).congr_deriv (dx_eq_fderiv (H.hW1.differentiable smTop_ne_zero y)).symm
    have hdJ : HasDerivAt (fun s : ℝ => J (y + (s : ℂ))) (dx J y) 0 :=
      (hasDerivAt_x_comp (H.hJ.differentiable smTop_ne_zero y)).congr_deriv (dx_eq_fderiv (H.hJ.differentiable smTop_ne_zero y)).symm
    have hdρ : HasDerivAt (fun s : ℝ => rhoT J t (y + (s : ℂ))) ((1 - t) * dx J y) 0 := by
      have heq : (fun s : ℝ => rhoT J t (y + (s : ℂ))) = fun s : ℝ => (1 - t) * J (y + (s : ℂ)) + t :=
        funext fun s => rhoT_eq_on_Icc J ht _
      rw [heq]; exact (hdJ.const_mul (1 - t)).add_const t
    have hq := (hdf.div hdρ (by simpa using hρ_pos.ne')).deriv
    change deriv ((fun s : ℝ => W1 (y + (s : ℂ))) / (fun s : ℝ => rhoT J t (y + (s : ℂ)))) 0 = _
    rw [hq]; simp only [Complex.ofReal_zero, add_zero]
  have hdyv : dy (vVel2 W2 J t) y = (dy W2 y * rhoT J t y - W2 y * ((1 - t) * dy J y)) / rhoT J t y ^ 2 := by
    have hdf : HasDerivAt (fun s : ℝ => W2 (y + Complex.I * (s : ℂ))) (dy W2 y) 0 :=
      (hasDerivAt_y_comp (H.hW2.differentiable smTop_ne_zero y)).congr_deriv (dy_eq_fderiv (H.hW2.differentiable smTop_ne_zero y)).symm
    have hdJ : HasDerivAt (fun s : ℝ => J (y + Complex.I * (s : ℂ))) (dy J y) 0 :=
      (hasDerivAt_y_comp (H.hJ.differentiable smTop_ne_zero y)).congr_deriv (dy_eq_fderiv (H.hJ.differentiable smTop_ne_zero y)).symm
    have hdρ : HasDerivAt (fun s : ℝ => rhoT J t (y + Complex.I * (s : ℂ))) ((1 - t) * dy J y) 0 := by
      have heq : (fun s : ℝ => rhoT J t (y + Complex.I * (s : ℂ))) = fun s : ℝ => (1 - t) * J (y + Complex.I * (s : ℂ)) + t :=
        funext fun s => rhoT_eq_on_Icc J ht _
      rw [heq]; exact (hdJ.const_mul (1 - t)).add_const t
    have hq := (hdf.div hdρ (by simpa using hρ_pos.ne')).deriv
    change deriv ((fun s : ℝ => W2 (y + Complex.I * (s : ℂ))) / (fun s : ℝ => rhoT J t (y + Complex.I * (s : ℂ)))) 0 = _
    rw [hq]; simp only [Complex.ofReal_zero, mul_zero, add_zero]
  have hdiv := H.hdiv y
  rw [hdxv, hdyv]; dsimp [vVel1, vVel2]
  field_simp [hρ_pos.ne']
  linear_combination rhoT J t y * hdiv

/-- Exponentially small Moser Jacobian defect `|jacDet (picardMap W1 W2 J (k + 1)) x - J x| ≤ 40000 * (C_W + C_J)^2 * η^2 * (1/2)^k`. -/
lemma picardMap_jacobian_defect {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (k : ℕ) (x : ℂ) :
    |jacDet (picardMap W1 W2 J (k + 1)) x - J x| ≤
      40000 * (C_W + C_J) ^ 2 * etaW z d h x ^ 2 * (1 / 2 : ℝ) ^ k := by
  set r := rScale z d x
  set η := etaW z d h x
  have hr_pos : 0 < r := rScale_pos H.hd x
  have hη_pos : 0 < η := etaW_pos H.hd H.hh x
  have hCW_pos : 0 < C_W := by linarith only [H.hCW]
  have hCJ_pos : 0 < C_J := by linarith only [H.hCJ]
  have hsm : (C_W + C_J) * η ≤ 1 / 10 ^ 5 := small_CW_eta H x
  have hCWη : C_W * η ≤ 1 / 10 ^ 5 := by nlinarith only [hsm, hCJ_pos, hη_pos]
  let Fk : ℝ → ℂ := fun t => picardF W1 W2 J k (t, x)
  let Fkp : ℝ → ℂ := fun t => picardF W1 W2 J (k + 1) (t, x)
  let a : ℝ → ℝ := fun t => D11 (fun w => picardF W1 W2 J (k + 1) (t, w)) x
  let b : ℝ → ℝ := fun t => D12 (fun w => picardF W1 W2 J (k + 1) (t, w)) x
  let c : ℝ → ℝ := fun t => D21 (fun w => picardF W1 W2 J (k + 1) (t, w)) x
  let d_ : ℝ → ℝ := fun t => D22 (fun w => picardF W1 W2 J (k + 1) (t, w)) x
  let a0 : ℝ → ℝ := fun t => D11 (fun w => picardF W1 W2 J k (t, w)) x
  let b0 : ℝ → ℝ := fun t => D12 (fun w => picardF W1 W2 J k (t, w)) x
  let c0 : ℝ → ℝ := fun t => D21 (fun w => picardF W1 W2 J k (t, w)) x
  let d0 : ℝ → ℝ := fun t => D22 (fun w => picardF W1 W2 J k (t, w)) x
  let detF : ℝ → ℝ := fun t => a t * d_ t - b t * c t
  let rhoF : ℝ → ℝ := fun t => (1 - t) * J (Fkp t) + t
  let E : ℝ → ℝ := fun t => rhoF t * detF t
  let v1x : ℝ → ℝ := fun t => dx (vVel1 W1 J t) (Fk t)
  let v1y : ℝ → ℝ := fun t => dy (vVel1 W1 J t) (Fk t)
  let v2x : ℝ → ℝ := fun t => dx (vVel2 W2 J t) (Fk t)
  let v2y : ℝ → ℝ := fun t => dy (vVel2 W2 J t) (Fk t)
  let rhoF' : ℝ → ℝ := fun t =>
    (1 - J (Fkp t)) + (1 - t) * (dx J (Fkp t) * vVel1 W1 J t (Fk t) + dy J (Fkp t) * vVel2 W2 J t (Fk t))
  let detF' : ℝ → ℝ := fun t =>
    (v1x t * a0 t + v1y t * c0 t) * d_ t + a t * (v2x t * b0 t + v2y t * d0 t) -
    (v1x t * b0 t + v1y t * d0 t) * c t - b t * (v2x t * a0 t + v2y t * c0 t)
  let E' : ℝ → ℝ := fun t => rhoF' t * detF t + rhoF t * detF' t
  have hderiv_E : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt E (E' t) t := fun t _ => by
    have hd := hasDerivAt_picardF_all H k t x
    have hFkp_d : HasDerivAt Fkp ((vVel1 W1 J t (Fk t) : ℂ) + Complex.I * (vVel2 W2 J t (Fk t) : ℂ)) t := by
      have hsum := hd.1.ofReal_comp.add (hd.2.1.ofReal_comp.const_mul Complex.I)
      refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      dsimp only [Pi.add_apply, Fkp]
      rw [mul_comm Complex.I ((picardF W1 W2 J (k + 1) (s, x)).im : ℂ)]
      exact (Complex.re_add_im _).symm
    have hJ_d : HasDerivAt (fun s => J (Fkp s))
        (dx J (Fkp t) * vVel1 W1 J t (Fk t) + dy J (Fkp t) * vVel2 W2 J t (Fk t)) t := by
      have hcomp := (H.hJ.differentiable smTop_ne_zero (Fkp t)).hasFDerivAt.comp_hasDerivAt t hFkp_d
      refine hcomp.congr_deriv ?_
      rw [clm_complex_real_eq (fderiv ℝ J (Fkp t))]
      simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, ← dx_eq_fderiv (H.hJ.differentiable smTop_ne_zero (Fkp t)),
        ← dy_eq_fderiv (H.hJ.differentiable smTop_ne_zero (Fkp t))]; ring
    have h1mt_d : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hrho_d : HasDerivAt rhoF (rhoF' t) t := by
      have h1 := (h1mt_d.mul hJ_d).add (hasDerivAt_id t)
      exact h1.congr_deriv (by dsimp [rhoF']; ring)
    have hdet_d : HasDerivAt detF (detF' t) t := by
      have h1 := (hd.2.2.1.mul hd.2.2.2.2.2).sub (hd.2.2.2.1.mul hd.2.2.2.2.1)
      exact h1.congr_deriv (by dsimp [detF', v1x, v1y, v2x, v2y, a, b, c, d_, a0, b0, c0, d0, D11, D12, D21, D22]; ring)
    exact (hrho_d.mul hdet_d).congr_deriv (by dsimp [E'])
  have hcont_E' : Continuous E' := by
    have hv := contDiff_vVel H
    have hFk_cd := contDiff_picardF H k
    have hFkp_cd := contDiff_picardF H (k + 1)
    have hFk_c : Continuous Fk := hFk_cd.continuous.comp (continuous_id.prodMk continuous_const)
    have hFkp_c : Continuous Fkp := hFkp_cd.continuous.comp (continuous_id.prodMk continuous_const)
    have hpath_k : Continuous (fun t => (t, Fk t)) := continuous_id.prodMk hFk_c
    have hFk_t : ContDiff ℝ smTop Fk := hFk_cd.comp ((contDiff_id (𝕜 := ℝ) (E := ℝ)).prodMk (contDiff_const (c := x)))
    have hv_Fk := contDiff_vVel_comp H (contDiff_id (𝕜 := ℝ) (E := ℝ)) hFk_t
    have hDkp := cont_picardF_D H (k + 1) x
    have hDk := cont_picardF_D H k x
    have ha_c : Continuous a := hDkp.1
    have hb_c : Continuous b := hDkp.2.1
    have hc_c : Continuous c := hDkp.2.2.1
    have hd_c : Continuous d_ := hDkp.2.2.2
    have ha0_c : Continuous a0 := hDk.1
    have hb0_c : Continuous b0 := hDk.2.1
    have hc0_c : Continuous c0 := hDk.2.2.1
    have hd0_c : Continuous d0 := hDk.2.2.2
    have hv1x_c : Continuous v1x := by simpa only [Function.comp_def] using (cont_dx_tx hv.1).comp hpath_k
    have hv1y_c : Continuous v1y := by simpa only [Function.comp_def] using (cont_dy_tx hv.1).comp hpath_k
    have hv2x_c : Continuous v2x := by simpa only [Function.comp_def] using (cont_dx_tx hv.2.1).comp hpath_k
    have hv2y_c : Continuous v2y := by simpa only [Function.comp_def] using (cont_dy_tx hv.2.1).comp hpath_k
    have hrhoF_c : Continuous rhoF := ((continuous_const.sub continuous_id).mul (H.hJ.continuous.comp hFkp_c)).add continuous_id
    have hrhoF'_c : Continuous rhoF' :=
      (continuous_const.sub (H.hJ.continuous.comp hFkp_c)).add
        ((continuous_const.sub continuous_id).mul
          ((((contDiff_dx H.hJ).continuous.comp hFkp_c).mul hv_Fk.1.continuous).add
           (((contDiff_dy H.hJ).continuous.comp hFkp_c).mul hv_Fk.2.continuous)))
    have hdetF_c : Continuous detF := (ha_c.mul hd_c).sub (hb_c.mul hc_c)
    have hdetF'_c : Continuous detF' :=
      ((((hv1x_c.mul ha0_c).add (hv1y_c.mul hc0_c)).mul hd_c).add
        (ha_c.mul ((hv2x_c.mul hb0_c).add (hv2y_c.mul hd0_c)))).sub
        (((hv1x_c.mul hb0_c).add (hv1y_c.mul hd0_c)).mul hc_c) |>.sub
        (hb_c.mul ((hv2x_c.mul ha0_c).add (hv2y_c.mul hc0_c)))
    exact (hrhoF'_c.mul hdetF_c).add (hrhoF_c.mul hdetF'_c)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_E (hcont_E'.intervalIntegrable 0 1)
  have hE1 : E 1 = jacDet (picardMap W1 W2 J (k + 1)) x := by
    dsimp only [E, rhoF, detF, jacDet, a, b, c, d_]
    rw [sub_self, zero_mul, zero_add, one_mul]; rfl
  have hE0 : E 0 = J x := by
    have h0_fn : (fun w => picardF W1 W2 J (k + 1) (0, w)) = id := funext fun w => picardF_zero_t W1 W2 J (k + 1) w
    have hid := D_id x
    dsimp [E, rhoF, detF, a, b, c, d_, Fkp]
    rw [picardF_zero_t, h0_fn, hid.1, hid.2.1, hid.2.2.1, hid.2.2.2]; ring
  rw [← hE1, ← hE0, ← hftc]
  refine abs_intervalIntegral_le_const zero_le_one le_rfl (by positivity) fun t ht => ?_
  have hnear_k : ‖Fk t - x‖ ≤ r / 2 := by
    have hm := (picardF_disp_and_deriv H k ht x).1
    calc ‖Fk t - x‖ ≤ 8 * C_W * r * η := hm
      _ = 8 * (C_W * η) * r := by ring
      _ ≤ 8 * (1 / 10 ^ 5) * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCWη (by norm_num)) hr_pos.le
      _ ≤ r / 2 := by linarith only [hr_pos]
  have hnear_kp : ‖Fkp t - x‖ ≤ r / 2 := by
    have hm := (picardF_disp_and_deriv H (k + 1) ht x).1
    calc ‖Fkp t - x‖ ≤ 8 * C_W * r * η := hm
      _ = 8 * (C_W * η) * r := by ring
      _ ≤ 8 * (1 / 10 ^ 5) * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCWη (by norm_num)) hr_pos.le
      _ ≤ r / 2 := by linarith only [hr_pos]
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖(Fk t + (s : ℂ) * (Fkp t - Fk t)) - x‖ ≤ r / 2 := fun s hs => by
    have heq : (Fk t + (s : ℂ) * (Fkp t - Fk t)) - x = ((1 - s : ℝ) : ℂ) * (Fk t - x) + (s : ℂ) * (Fkp t - x) := by
      push_cast; ring
    rw [heq]
    calc _ ≤ ‖((1 - s : ℝ) : ℂ) * (Fk t - x)‖ + ‖(s : ℂ) * (Fkp t - x)‖ := norm_add_le _ _
      _ = (1 - s) * ‖Fk t - x‖ + s * ‖Fkp t - x‖ := by
            rw [norm_mul, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hs.2), Complex.norm_of_nonneg hs.1]
      _ ≤ (1 - s) * (r / 2) + s * (r / 2) := by
            exact add_le_add (mul_le_mul_of_nonneg_left hnear_k (sub_nonneg.mpr hs.2))
              (mul_le_mul_of_nonneg_left hnear_kp hs.1)
      _ = r / 2 := by ring
  have hcon := picardF_contraction H k ht x
  have hJ_lip : |J (Fkp t) - J (Fk t)| ≤ 128 * C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k := by
    have hm := segment_mvt_real H.hJ (M := 8 * C_J * (η / r)) (by positivity) fun s hs => by
      have hnr := (rScale_etaW_near H.hd H.hh (hseg s hs)).2.2.2
      have hJb := H.hJ_bd (Fk t + (s : ℂ) * (Fkp t - Fk t))
      have hm1 : C_J * etaW z d h (Fk t + (s : ℂ) * (Fkp t - Fk t)) / rScale z d (Fk t + (s : ℂ) * (Fkp t - Fk t)) ≤
          8 * C_J * (η / r) := by
        rw [show C_J * etaW z d h _ / rScale z d _ = C_J * (etaW z d h _ / rScale z d _) by ring,
            show 8 * C_J * (η / r) = C_J * (8 * η / r) by ring]
        exact mul_le_mul_of_nonneg_left hnr hCJ_pos.le
      exact ⟨hJb.2.1.trans hm1, hJb.2.2.1.trans hm1⟩
    calc |J (Fkp t) - J (Fk t)| ≤ 2 * (8 * C_J * (η / r)) * ‖Fkp t - Fk t‖ := hm
      _ ≤ 2 * (8 * C_J * (η / r)) * (8 * C_W * r * η * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hcon.1 (by positivity)
      _ = 128 * C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k := by field_simp [hr_pos.ne']; ring
  have hdxJ_lip : |dx J (Fkp t) - dx J (Fk t)| ≤ 256 * C_W * C_J * (η ^ 2 / r) * (1 / 2 : ℝ) ^ k := by
    have hm := segment_mvt_real (contDiff_dx H.hJ) (M := 16 * C_J * (η / r ^ 2)) (by positivity) fun s hs => by
      have hnr := rScale_etaW_near H.hd H.hh (hseg s hs)
      have hJb := H.hJ_bd (Fk t + (s : ℂ) * (Fkp t - Fk t))
      have hm1 : C_J * etaW z d h (Fk t + (s : ℂ) * (Fkp t - Fk t)) / rScale z d (Fk t + (s : ℂ) * (Fkp t - Fk t)) ^ 2 ≤
          16 * C_J * (η / r ^ 2) := by
        have hsq : r ^ 2 / 4 ≤ rScale z d (Fk t + (s : ℂ) * (Fkp t - Fk t)) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hnr.1 2; linarith only [this]
        calc C_J * etaW z d h _ / rScale z d _ ^ 2
            ≤ (C_J * (4 * η)) / (r ^ 2 / 4) := div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hnr.2.2.1 hCJ_pos.le) (by positivity) hsq
          _ = 16 * C_J * (η / r ^ 2) := by field_simp [hr_pos.ne']; ring
      exact ⟨hJb.2.2.2.1.trans hm1, hJb.2.2.2.2.2.1.trans hm1⟩
    calc |dx J (Fkp t) - dx J (Fk t)| ≤ 2 * (16 * C_J * (η / r ^ 2)) * ‖Fkp t - Fk t‖ := hm
      _ ≤ 2 * (16 * C_J * (η / r ^ 2)) * (8 * C_W * r * η * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hcon.1 (by positivity)
      _ = 256 * C_W * C_J * (η ^ 2 / r) * (1 / 2 : ℝ) ^ k := by field_simp [hr_pos.ne']; ring
  have hdyJ_lip : |dy J (Fkp t) - dy J (Fk t)| ≤ 256 * C_W * C_J * (η ^ 2 / r) * (1 / 2 : ℝ) ^ k := by
    have hm := segment_mvt_real (contDiff_dy H.hJ) (M := 16 * C_J * (η / r ^ 2)) (by positivity) fun s hs => by
      have hnr := rScale_etaW_near H.hd H.hh (hseg s hs)
      have hJb := H.hJ_bd (Fk t + (s : ℂ) * (Fkp t - Fk t))
      have hm1 : C_J * etaW z d h (Fk t + (s : ℂ) * (Fkp t - Fk t)) / rScale z d (Fk t + (s : ℂ) * (Fkp t - Fk t)) ^ 2 ≤
          16 * C_J * (η / r ^ 2) := by
        have hsq : r ^ 2 / 4 ≤ rScale z d (Fk t + (s : ℂ) * (Fkp t - Fk t)) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hnr.1 2; linarith only [this]
        calc C_J * etaW z d h _ / rScale z d _ ^ 2
            ≤ (C_J * (4 * η)) / (r ^ 2 / 4) := div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hnr.2.2.1 hCJ_pos.le) (by positivity) hsq
          _ = 16 * C_J * (η / r ^ 2) := by field_simp [hr_pos.ne']; ring
      exact ⟨hJb.2.2.2.2.1.trans hm1, hJb.2.2.2.2.2.2.trans hm1⟩
    calc |dy J (Fkp t) - dy J (Fk t)| ≤ 2 * (16 * C_J * (η / r ^ 2)) * ‖Fkp t - Fk t‖ := hm
      _ ≤ 2 * (16 * C_J * (η / r ^ 2)) * (8 * C_W * r * η * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hcon.1 (by positivity)
      _ = 256 * C_W * C_J * (η ^ 2 / r) * (1 / 2 : ℝ) ^ k := by field_simp [hr_pos.ne']; ring
  have hmos := moser_continuity_id H ht (Fk t)
  rw [rhoT_eq_on_Icc J ht (Fk t)] at hmos
  let err_det : ℝ :=
    (v1x t * (a0 t - a t) + v1y t * (c0 t - c t)) * d_ t +
    a t * (v2x t * (b0 t - b t) + v2y t * (d0 t - d_ t)) -
    (v1x t * (b0 t - b t) + v1y t * (d0 t - d_ t)) * c t -
    b t * (v2x t * (a0 t - a t) + v2y t * (c0 t - c t))
  have hE'_eq : E' t =
      (-(J (Fkp t) - J (Fk t)) +
        (1 - t) * ((dx J (Fkp t) - dx J (Fk t)) * vVel1 W1 J t (Fk t) +
                   (dy J (Fkp t) - dy J (Fk t)) * vVel2 W2 J t (Fk t)) +
        (1 - t) * (J (Fkp t) - J (Fk t)) * (v1x t + v2y t)) * detF t +
      rhoF t * err_det := by
    dsimp [E', rhoF', rhoF, detF', detF, err_det, v1x, v1y, v2x, v2y]
    linear_combination (a t * d_ t - b t * c t) * hmos
  have hkp := picardF_disp_and_deriv H (k + 1) ht x
  have h64 : 64 * C_W * η ≤ 1 / 2 := by linarith only [hCWη]
  have h1a : |(1 : ℝ)| = 1 := abs_one
  have ha_bd : |a t| ≤ 3 / 2 := by linarith only [abs_sub_abs_le_abs_sub (a t) 1, h1a, hkp.2.1, h64]
  have hb_bd : |b t| ≤ 1 / 2 := hkp.2.2.1.trans h64
  have hc_bd : |c t| ≤ 1 / 2 := hkp.2.2.2.1.trans h64
  have hd_bd : |d_ t| ≤ 3 / 2 := by linarith only [abs_sub_abs_le_abs_sub (d_ t) 1, h1a, hkp.2.2.2.2, h64]
  have hdet_bd : |detF t| ≤ 3 := by
    dsimp [detF]
    have h1 : |a t * d_ t| ≤ 9 / 4 := by
      rw [abs_mul]
      calc _ ≤ (3 / 2) * (3 / 2) := mul_le_mul ha_bd hd_bd (abs_nonneg _) (by norm_num)
        _ = 9 / 4 := by norm_num
    have h2 : |b t * c t| ≤ 1 / 4 := by
      rw [abs_mul]
      calc _ ≤ (1 / 2) * (1 / 2) := mul_le_mul hb_bd hc_bd (abs_nonneg _) (by norm_num)
        _ = 1 / 4 := by norm_num
    exact (abs_sub _ _).trans (by linarith only [h1, h2])
  have hrho_bd : |rhoF t| ≤ 3 / 2 := by
    have hrb := rhoT_bounds H t (Fkp t)
    rw [rhoT_eq_on_Icc J ht (Fkp t)] at hrb
    rw [abs_of_nonneg (by linarith only [hrb.2.1])]; exact hrb.2.2
  have h1mt : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hv_k := vVel_deriv_bounds H ht (Fk t)
  have hpr_k := rScale_etaW_prod_near H.hd H.hh hnear_k
  have hnr_k := (rScale_etaW_near H.hd H.hh hnear_k).2.2.1
  have hv1_bd : |vVel1 W1 J t (Fk t)| ≤ 4 * C_W * r * η := by
    calc _ ≤ 2 * C_W * (rScale z d (Fk t) * etaW z d h (Fk t)) := by linarith only [hv_k.1.1]
      _ ≤ 2 * C_W * (2 * (r * η)) := mul_le_mul_of_nonneg_left hpr_k (by positivity)
      _ = 4 * C_W * r * η := by ring
  have hv2_bd : |vVel2 W2 J t (Fk t)| ≤ 4 * C_W * r * η := by
    calc _ ≤ 2 * C_W * (rScale z d (Fk t) * etaW z d h (Fk t)) := by linarith only [hv_k.1.2.1]
      _ ≤ 2 * C_W * (2 * (r * η)) := mul_le_mul_of_nonneg_left hpr_k (by positivity)
      _ = 4 * C_W * r * η := by ring
  have hv1x_bd : |v1x t| ≤ 32 * C_W * η := hv_k.2.1.1.trans (by nlinarith only [hnr_k, hCW_pos])
  have hv1y_bd : |v1y t| ≤ 32 * C_W * η := hv_k.2.1.2.1.trans (by nlinarith only [hnr_k, hCW_pos])
  have hv2x_bd : |v2x t| ≤ 32 * C_W * η := hv_k.2.1.2.2.1.trans (by nlinarith only [hnr_k, hCW_pos])
  have hv2y_bd : |v2y t| ≤ 32 * C_W * η := hv_k.2.1.2.2.2.trans (by nlinarith only [hnr_k, hCW_pos])
  have herr_piece : ∀ {u v p q m : ℝ}, |u| ≤ 32 * C_W * η → |v| ≤ 32 * C_W * η →
      |p| ≤ 64 * C_W * η * (1 / 2 : ℝ) ^ k → |q| ≤ 64 * C_W * η * (1 / 2 : ℝ) ^ k → |m| ≤ 3 / 2 →
      |(u * p + v * q) * m| ≤ 6144 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := fun {u v p q m} hu hv' hp hq hm => by
    have h1 : |u * p| ≤ 2048 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by
      rw [abs_mul]
      calc _ ≤ (32 * C_W * η) * (64 * C_W * η * (1 / 2 : ℝ) ^ k) := mul_le_mul hu hp (abs_nonneg _) (by positivity)
        _ = 2048 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by ring
    have h2 : |v * q| ≤ 2048 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by
      rw [abs_mul]
      calc _ ≤ (32 * C_W * η) * (64 * C_W * η * (1 / 2 : ℝ) ^ k) := mul_le_mul hv' hq (abs_nonneg _) (by positivity)
        _ = 2048 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by ring
    rw [abs_mul]
    calc _ ≤ (4096 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k) * (3 / 2) :=
          mul_le_mul ((abs_add_le _ _).trans (by linarith only [h1, h2])) hm (abs_nonneg _) (by positivity)
      _ = 6144 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by ring
  have herr_bd : |err_det| ≤ 24576 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by
    have ha_d : |a0 t - a t| ≤ 64 * C_W * η * (1 / 2 : ℝ) ^ k := by rw [abs_sub_comm]; exact hcon.2.1
    have hb_d : |b0 t - b t| ≤ 64 * C_W * η * (1 / 2 : ℝ) ^ k := by rw [abs_sub_comm]; exact hcon.2.2.1
    have hc_d : |c0 t - c t| ≤ 64 * C_W * η * (1 / 2 : ℝ) ^ k := by rw [abs_sub_comm]; exact hcon.2.2.2.1
    have hd_d : |d0 t - d_ t| ≤ 64 * C_W * η * (1 / 2 : ℝ) ^ k := by rw [abs_sub_comm]; exact hcon.2.2.2.2
    have e1 := herr_piece hv1x_bd hv1y_bd ha_d hc_d hd_bd
    have e2 : |a t * (v2x t * (b0 t - b t) + v2y t * (d0 t - d_ t))| ≤ 6144 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by
      rw [mul_comm]; exact herr_piece hv2x_bd hv2y_bd hb_d hd_d ha_bd
    have e3 := herr_piece hv1x_bd hv1y_bd hb_d hd_d (hc_bd.trans (by norm_num))
    have e4 : |b t * (v2x t * (a0 t - a t) + v2y t * (c0 t - c t))| ≤ 6144 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by
      rw [mul_comm]; exact herr_piece hv2x_bd hv2y_bd ha_d hc_d (hb_bd.trans (by norm_num))
    dsimp [err_det]
    calc _ ≤ |(v1x t * (a0 t - a t) + v1y t * (c0 t - c t)) * d_ t + a t * (v2x t * (b0 t - b t) + v2y t * (d0 t - d_ t)) -
              (v1x t * (b0 t - b t) + v1y t * (d0 t - d_ t)) * c t| +
             |b t * (v2x t * (a0 t - a t) + v2y t * (c0 t - c t))| := abs_sub _ _
      _ ≤ (|(v1x t * (a0 t - a t) + v1y t * (c0 t - c t)) * d_ t + a t * (v2x t * (b0 t - b t) + v2y t * (d0 t - d_ t))| +
            |(v1x t * (b0 t - b t) + v1y t * (d0 t - d_ t)) * c t|) +
            |b t * (v2x t * (a0 t - a t) + v2y t * (c0 t - c t))| := by
            exact add_le_add (abs_sub _ _) le_rfl
      _ ≤ ((|(v1x t * (a0 t - a t) + v1y t * (c0 t - c t)) * d_ t| + |a t * (v2x t * (b0 t - b t) + v2y t * (d0 t - d_ t))|) +
            |(v1x t * (b0 t - b t) + v1y t * (d0 t - d_ t)) * c t|) +
            |b t * (v2x t * (a0 t - a t) + v2y t * (c0 t - c t))| := by
            exact add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ 24576 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by linarith only [e1, e2, e3, e4]
  have hpart1 : |-(J (Fkp t) - J (Fk t)) +
      (1 - t) * ((dx J (Fkp t) - dx J (Fk t)) * vVel1 W1 J t (Fk t) +
                 (dy J (Fkp t) - dy J (Fk t)) * vVel2 W2 J t (Fk t)) +
      (1 - t) * (J (Fkp t) - J (Fk t)) * (v1x t + v2y t)| ≤ 300 * C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k := by
    have p1 : |-(J (Fkp t) - J (Fk t))| ≤ 128 * C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k := by rw [abs_neg]; exact hJ_lip
    have p2a : |(dx J (Fkp t) - dx J (Fk t)) * vVel1 W1 J t (Fk t)| ≤ C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k := by
      rw [abs_mul]
      calc _ ≤ (256 * C_W * C_J * (η ^ 2 / r) * (1 / 2 : ℝ) ^ k) * (4 * C_W * r * η) :=
            mul_le_mul hdxJ_lip hv1_bd (abs_nonneg _) (by positivity)
        _ = (1024 * (C_W * η)) * (C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k) := by field_simp [hr_pos.ne']; ring
        _ ≤ 1 * (C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_right (by linarith only [hCWη]) (by positivity)
        _ = C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k := one_mul _
    have p2b : |(dy J (Fkp t) - dy J (Fk t)) * vVel2 W2 J t (Fk t)| ≤ C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k := by
      rw [abs_mul]
      calc _ ≤ (256 * C_W * C_J * (η ^ 2 / r) * (1 / 2 : ℝ) ^ k) * (4 * C_W * r * η) :=
            mul_le_mul hdyJ_lip hv2_bd (abs_nonneg _) (by positivity)
        _ = (1024 * (C_W * η)) * (C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k) := by field_simp [hr_pos.ne']; ring
        _ ≤ 1 * (C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_right (by linarith only [hCWη]) (by positivity)
        _ = C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k := one_mul _
    have p2 : |(1 - t) * ((dx J (Fkp t) - dx J (Fk t)) * vVel1 W1 J t (Fk t) +
        (dy J (Fkp t) - dy J (Fk t)) * vVel2 W2 J t (Fk t))| ≤ 2 * C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1mt).trans ((abs_add_le _ _).trans (by linarith only [p2a, p2b]))
    have p3 : |(1 - t) * (J (Fkp t) - J (Fk t)) * (v1x t + v2y t)| ≤ C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k := by
      rw [abs_mul, abs_mul]
      have hdiv_v : |v1x t + v2y t| ≤ 64 * C_W * η := (abs_add_le _ _).trans (by linarith only [hv1x_bd, hv2y_bd])
      have h12 : |1 - t| * |J (Fkp t) - J (Fk t)| ≤ 128 * C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k :=
        (mul_le_of_le_one_left (abs_nonneg _) h1mt).trans hJ_lip
      calc _ ≤ (128 * C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k) * (64 * C_W * η) :=
            mul_le_mul h12 hdiv_v (abs_nonneg _) (by positivity)
        _ = (8192 * (C_W * η)) * (C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k) := by ring
        _ ≤ 1 * (C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_right (by linarith only [hCWη]) (by positivity)
        _ = C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k := one_mul _
    calc _ ≤ |-(J (Fkp t) - J (Fk t)) + (1 - t) * ((dx J (Fkp t) - dx J (Fk t)) * vVel1 W1 J t (Fk t) +
                (dy J (Fkp t) - dy J (Fk t)) * vVel2 W2 J t (Fk t))| +
             |(1 - t) * (J (Fkp t) - J (Fk t)) * (v1x t + v2y t)| := abs_add_le _ _
      _ ≤ (|-(J (Fkp t) - J (Fk t))| + |(1 - t) * ((dx J (Fkp t) - dx J (Fk t)) * vVel1 W1 J t (Fk t) +
                (dy J (Fkp t) - dy J (Fk t)) * vVel2 W2 J t (Fk t))|) +
             |(1 - t) * (J (Fkp t) - J (Fk t)) * (v1x t + v2y t)| := by
             exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 300 * C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k := by
             linarith only [p1, p2, p3, show (0 : ℝ) ≤ C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k by positivity]
  rw [hE'_eq]
  have hT1 : |(-(J (Fkp t) - J (Fk t)) +
      (1 - t) * ((dx J (Fkp t) - dx J (Fk t)) * vVel1 W1 J t (Fk t) +
                 (dy J (Fkp t) - dy J (Fk t)) * vVel2 W2 J t (Fk t)) +
      (1 - t) * (J (Fkp t) - J (Fk t)) * (v1x t + v2y t)) * detF t| ≤ 900 * C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k := by
    rw [abs_mul]
    calc _ ≤ (300 * C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k) * 3 :=
          mul_le_mul hpart1 hdet_bd (abs_nonneg _) (by positivity)
      _ = 900 * C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k := by ring
  have hT2 : |rhoF t * err_det| ≤ 36864 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by
    rw [abs_mul]
    calc _ ≤ (3 / 2) * (24576 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul hrho_bd herr_bd (abs_nonneg _) (by norm_num)
      _ = 36864 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by ring
  have hsq : 40000 * (C_W + C_J) ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k =
      40000 * C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k + 80000 * C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k +
      40000 * C_J ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by ring
  calc _ ≤ _ + _ := abs_add_le _ _
    _ ≤ 40000 * (C_W + C_J) ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by
        rw [hsq]
        have hnn1 : 0 ≤ C_W ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by positivity
        have hnn2 : 0 ≤ C_W * C_J * η ^ 2 * (1 / 2 : ℝ) ^ k := by positivity
        have hnn3 : 0 ≤ C_J ^ 2 * η ^ 2 * (1 / 2 : ℝ) ^ k := by positivity
        linarith only [hT1, hT2, hnn1, hnn2, hnn3]

end GeoSampleMI1
