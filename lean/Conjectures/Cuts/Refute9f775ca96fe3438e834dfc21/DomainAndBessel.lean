import Mathlib

namespace SingleWellRefute

open scoped ContDiff

noncomputable abbrev Field := (ℂ → ℂ) × (ℂ → ℝ) × (ℂ → ℝ)

noncomputable def dx (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  deriv (fun t : ℝ => f (z + (t : ℂ))) 0

noncomputable def dy (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0

noncomputable def magB (U : Field) (z : ℂ) : ℝ :=
  dx U.2.2 z - dy U.2.1 z

noncomputable def covX (U : Field) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0 - Complex.I * (U.2.1 z : ℂ) * U.1 z

noncomputable def covY (U : Field) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0 - Complex.I * (U.2.2 z : ℂ) * U.1 z

def okF (U : Field) : Prop :=
  ContDiff ℝ ⊤ U.1 ∧ ContDiff ℝ ⊤ U.2.1 ∧ ContDiff ℝ ⊤ U.2.2

noncomputable def glG (K h : ℝ) (U : Field) (z : ℂ) : ℝ :=
  (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + (magB U z - h) ^ 2 + K ^ 2 * (1 - ‖U.1 z‖ ^ 2) ^ 2 / 4) / 2

noncomputable def unitDisk : Set ℂ := Metric.ball (0 : ℂ) 1

noncomputable def glE (K h : ℝ) (U : Field) : ℝ :=
  ∫ z in unitDisk, glG K h U z

def minimF (K h : ℝ) (U : Field) : Prop :=
  okF U ∧ ∀ W, okF W → glE K h U ≤ glE K h W

def zeroSet (U : Field) : Set ℂ :=
  {z ∈ closure unitDisk | U.1 z = 0}

lemma analyticOnNhd_of_contDiff_top {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ⊤ f) :
    AnalyticOnNhd ℝ f Set.univ := fun _ _ => hf.contDiffAt.analyticAt

lemma dx_eq_fderiv {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dx f z = (fderiv ℝ f z) 1 := by
  unfold dx
  have hg : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 (0 : ℝ) := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 (0 : ℝ) := Complex.ofRealCLM.hasDerivAt
    exact h1.const_add z
  have hcomp : HasDerivAt (f ∘ fun t : ℝ => z + (t : ℂ)) ((fderiv ℝ f z) 1) (0 : ℝ) :=
    (by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f z) (z + ((0 : ℝ) : ℂ))).comp_hasDerivAt (0 : ℝ) hg
  simpa [Function.comp_def] using hcomp.deriv

lemma dy_eq_fderiv {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dy f z = (fderiv ℝ f z) Complex.I := by
  unfold dy
  have hg : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I (0 : ℝ) := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 (0 : ℝ) := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I (0 : ℝ) := by
      simpa using h1.const_mul Complex.I
    exact h2.const_add z
  have hcomp : HasDerivAt (f ∘ fun t : ℝ => z + Complex.I * (t : ℂ)) ((fderiv ℝ f z) Complex.I) (0 : ℝ) :=
    (by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f z) (z + Complex.I * ((0 : ℝ) : ℂ))).comp_hasDerivAt (0 : ℝ) hg
  simpa [Function.comp_def] using hcomp.deriv

lemma dx_eq_deriv_re {f : ℂ → ℝ} {z : ℂ} (_hf : DifferentiableAt ℝ f z) :
    dx f z = deriv (fun x : ℝ => f (x + z.im * Complex.I)) z.re := by
  unfold dx
  have hshift : (fun t : ℝ => f (z + (t : ℂ))) =
      fun t : ℝ => (fun x : ℝ => f ((x : ℂ) + (z.im : ℂ) * Complex.I)) (z.re + t) := by
    funext t; congr 1
    apply Complex.ext <;> simp
  rw [hshift]
  have h := deriv_comp_const_add (fun x : ℝ => f ((x : ℂ) + (z.im : ℂ) * Complex.I)) z.re (0 : ℝ)
  simpa [mul_comm] using h

lemma dy_eq_deriv_im {f : ℂ → ℝ} {z : ℂ} (_hf : DifferentiableAt ℝ f z) :
    dy f z = deriv (fun y : ℝ => f (z.re + y * Complex.I)) z.im := by
  unfold dy
  have hshift : (fun t : ℝ => f (z + Complex.I * (t : ℂ))) =
      fun t : ℝ => (fun y : ℝ => f ((z.re : ℂ) + (y : ℂ) * Complex.I)) (z.im + t) := by
    funext t; congr 1
    apply Complex.ext <;> simp
  rw [hshift]
  have h := deriv_comp_const_add (fun y : ℝ => f ((z.re : ℂ) + (y : ℂ) * Complex.I)) z.im (0 : ℝ)
  simpa using h

lemma dx_add {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx (fun w => f w + g w) z = dx f z + dx g z := by
  change dx (f + g) z = dx f z + dx g z
  rw [dx_eq_fderiv (hf.add hg), dx_eq_fderiv hf, dx_eq_fderiv hg, fderiv_add hf hg]; rfl

lemma dy_add {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dy (fun w => f w + g w) z = dy f z + dy g z := by
  change dy (f + g) z = dy f z + dy g z
  rw [dy_eq_fderiv (hf.add hg), dy_eq_fderiv hf, dy_eq_fderiv hg, fderiv_add hf hg]; rfl

lemma dx_mul {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx (fun w => f w * g w) z = dx f z * g z + f z * dx g z := by
  change dx (f * g) z = dx f z * g z + f z * dx g z
  rw [dx_eq_fderiv (hf.mul hg), dx_eq_fderiv hf, dx_eq_fderiv hg, fderiv_mul hf hg]; simp; ring

lemma dy_mul {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dy (fun w => f w * g w) z = dy f z * g z + f z * dy g z := by
  change dy (f * g) z = dy f z * g z + f z * dy g z
  rw [dy_eq_fderiv (hf.mul hg), dy_eq_fderiv hf, dy_eq_fderiv hg, fderiv_mul hf hg]; simp; ring

lemma dx_radial {φ : ℝ → ℝ} {z : ℂ} (hφ : DifferentiableAt ℝ φ (z.re ^ 2 + z.im ^ 2)) :
    dx (fun w => φ (w.re ^ 2 + w.im ^ 2)) z = 2 * z.re * deriv φ (z.re ^ 2 + z.im ^ 2) := by
  unfold dx
  have hlin : HasDerivAt (fun t : ℝ => z.re + t) 1 (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).const_add z.re
  have hsq : HasDerivAt (fun t : ℝ => (z.re + t) ^ 2) (2 * z.re) (0 : ℝ) := by
    have h0 := hlin.pow 2
    convert h0 using 1; ring
  have h1 : HasDerivAt (fun t : ℝ => (z.re + t) ^ 2 + z.im ^ 2) (2 * z.re) (0 : ℝ) :=
    hsq.add_const (z.im ^ 2)
  have heq : (fun t : ℝ => φ ((z + (t : ℂ)).re ^ 2 + (z + (t : ℂ)).im ^ 2)) =
      (fun t : ℝ => φ ((z.re + t) ^ 2 + z.im ^ 2)) := by
    funext t; simp
  rw [heq]
  have hφ' : HasDerivAt φ (deriv φ (z.re ^ 2 + z.im ^ 2)) ((z.re + (0 : ℝ)) ^ 2 + z.im ^ 2) := by
    rw [add_zero]; exact hφ.hasDerivAt
  have hc := hφ'.comp (0 : ℝ) h1
  simpa [Function.comp_def, mul_comm] using hc.deriv

lemma dy_radial {φ : ℝ → ℝ} {z : ℂ} (hφ : DifferentiableAt ℝ φ (z.re ^ 2 + z.im ^ 2)) :
    dy (fun w => φ (w.re ^ 2 + w.im ^ 2)) z = 2 * z.im * deriv φ (z.re ^ 2 + z.im ^ 2) := by
  unfold dy
  have hlin : HasDerivAt (fun t : ℝ => z.im + t) 1 (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).const_add z.im
  have hsq : HasDerivAt (fun t : ℝ => (z.im + t) ^ 2) (2 * z.im) (0 : ℝ) := by
    have h0 := hlin.pow 2
    convert h0 using 1; ring
  have h1 : HasDerivAt (fun t : ℝ => z.re ^ 2 + (z.im + t) ^ 2) (2 * z.im) (0 : ℝ) :=
    hsq.const_add (z.re ^ 2)
  have heq : (fun t : ℝ => φ ((z + Complex.I * (t : ℂ)).re ^ 2 + (z + Complex.I * (t : ℂ)).im ^ 2)) =
      (fun t : ℝ => φ (z.re ^ 2 + (z.im + t) ^ 2)) := by
    funext t; simp
  rw [heq]
  have hφ' : HasDerivAt φ (deriv φ (z.re ^ 2 + z.im ^ 2)) (z.re ^ 2 + (z.im + (0 : ℝ)) ^ 2) := by
    rw [add_zero]; exact hφ.hasDerivAt
  have hc := hφ'.comp (0 : ℝ) h1
  simpa [Function.comp_def, mul_comm] using hc.deriv

lemma norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma unitDisk_isOpen : IsOpen unitDisk := Metric.isOpen_ball

lemma unitDisk_isConnected : IsConnected unitDisk :=
  ⟨⟨0, Metric.mem_ball_self (by norm_num)⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩

lemma unitDisk_closure : closure unitDisk = Metric.closedBall (0 : ℂ) 1 :=
  closure_ball (0 : ℂ) (by norm_num)

lemma unitDisk_frontier : frontier unitDisk = Metric.sphere (0 : ℂ) 1 :=
  frontier_ball (0 : ℂ) (by norm_num)

lemma unitDisk_isCompact_closure : IsCompact (closure unitDisk) := by
  rw [unitDisk_closure]; exact isCompact_closedBall (0 : ℂ) 1

lemma unitDisk_smooth_boundary :
    ∀ z ∈ frontier unitDisk, ∃ (f : ℂ → ℝ) (r : ℝ), 0 < r ∧ ContDiff ℝ ⊤ f ∧
      f z = 0 ∧ (dx f z ≠ 0 ∨ dy f z ≠ 0) ∧ ∀ w ∈ Metric.ball z r, (w ∈ unitDisk ↔ f w < 0) := by
  intro z hz
  rw [unitDisk_frontier, Metric.mem_sphere, dist_zero_right] at hz
  refine ⟨fun w => w.re ^ 2 + w.im ^ 2 - 1, 1, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).sub contDiff_const
  · dsimp only; rw [← norm_sq_eq_re_im, hz]; norm_num
  · have hre : dx (fun w => w.re ^ 2 + w.im ^ 2 - 1) z = 2 * z.re := by
      have hd : DifferentiableAt ℝ (fun t : ℝ => t - 1) (z.re ^ 2 + z.im ^ 2) :=
        differentiableAt_id.sub (differentiableAt_const _)
      rw [dx_radial hd, show deriv (fun t : ℝ => t - 1) (z.re ^ 2 + z.im ^ 2) = 1 by
        exact ((hasDerivAt_id (z.re ^ 2 + z.im ^ 2)).sub_const 1).deriv]; ring
    have him : dy (fun w => w.re ^ 2 + w.im ^ 2 - 1) z = 2 * z.im := by
      have hd : DifferentiableAt ℝ (fun t : ℝ => t - 1) (z.re ^ 2 + z.im ^ 2) :=
        differentiableAt_id.sub (differentiableAt_const _)
      rw [dy_radial hd, show deriv (fun t : ℝ => t - 1) (z.re ^ 2 + z.im ^ 2) = 1 by
        exact ((hasDerivAt_id (z.re ^ 2 + z.im ^ 2)).sub_const 1).deriv]; ring
    rw [hre, him]
    by_contra h; push Not at h
    have h0 : z.re = 0 ∧ z.im = 0 := ⟨by linarith, by linarith⟩
    have : ‖z‖ ^ 2 = 0 := by rw [norm_sq_eq_re_im, h0.1, h0.2]; norm_num
    rw [hz] at this; norm_num at this
  · intro w _
    simp only [unitDisk, Metric.mem_ball, dist_zero_right]
    rw [← norm_sq_eq_re_im]
    constructor
    · intro hw; nlinarith [norm_nonneg w]
    · intro hw; nlinarith [norm_nonneg w]

-- Modified Bessel function I0(√t) as an entire power series in t
noncomputable def besselCoeff (m : ℕ) : ℝ :=
  1 / ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2)

noncomputable def besselSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ besselCoeff

noncomputable def besselFn (t : ℝ) : ℝ :=
  ∑' m : ℕ, besselCoeff m * t ^ m

lemma besselCoeff_pos (m : ℕ) : 0 < besselCoeff m := by
  unfold besselCoeff; positivity

lemma besselSeries_hasSum (t : ℝ) : Summable (fun m : ℕ => besselCoeff m * |t| ^ m) := by
  have h1 : ∀ m : ℕ, besselCoeff m * |t| ^ m ≤ (|t| / 4) ^ m / (m.factorial : ℝ) := fun m => by
    unfold besselCoeff
    have hm1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hsq : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by nlinarith
    rw [div_pow, div_div]
    calc 1 / ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) * |t| ^ m
        = |t| ^ m / ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) := by ring
      _ ≤ |t| ^ m / ((4 : ℝ) ^ m * (m.factorial : ℝ)) := by
          gcongr
  exact Summable.of_nonneg_of_le
    (fun m => mul_nonneg (besselCoeff_pos m).le (pow_nonneg (abs_nonneg t) m))
    h1 (Real.summable_pow_div_factorial (|t| / 4))

lemma besselSeries_norm_le (m : ℕ) : ‖besselSeries m‖ ≤ besselCoeff m := by
  refine ContinuousMultilinearMap.opNorm_le_bound (besselCoeff_pos m).le fun v => ?_
  have hnorm_prod : ∀ l : List ℝ, ‖l.prod‖ = (l.map norm).prod := fun l => by
    induction l with
    | nil => simp
    | cons a t ih => simp [norm_mul, ih]
  unfold besselSeries FormalMultilinearSeries.ofScalars
  rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (besselCoeff_pos m),
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, hnorm_prod, List.map_ofFn, List.prod_ofFn]
  rfl

lemma besselSeries_radius : besselSeries.radius = ⊤ := by
  refine eq_top_iff.2 (le_of_forall_lt fun r hr => ?_)
  set s : NNReal := r.toNNReal + 1
  have hsum : Summable (fun m : ℕ => besselCoeff m * (s : ℝ) ^ m) := by
    simpa [abs_of_nonneg s.coe_nonneg] using besselSeries_hasSum (s : ℝ)
  have hbd : ∀ m : ℕ, ‖besselSeries m‖ * (s : ℝ) ^ m ≤ ∑' k : ℕ, besselCoeff k * (s : ℝ) ^ k :=
    fun m => (mul_le_mul_of_nonneg_right (besselSeries_norm_le m) (pow_nonneg s.coe_nonneg m)).trans
      (hsum.le_tsum m fun k _ => mul_nonneg (besselCoeff_pos k).le (pow_nonneg s.coe_nonneg k))
  have hle : (s : ENNReal) ≤ besselSeries.radius :=
    besselSeries.le_radius_of_bound (∑' k : ℕ, besselCoeff k * (s : ℝ) ^ k) hbd
  have hlt : r < (s : ENNReal) := by
    rw [← ENNReal.coe_toNNReal hr.ne]
    exact ENNReal.coe_lt_coe.2 (lt_add_one r.toNNReal)
  exact lt_of_lt_of_le hlt hle

lemma besselFn_hasFPowerSeriesOnBall :
    HasFPowerSeriesOnBall besselFn besselSeries 0 ⊤ := by
  have h := besselSeries.hasFPowerSeriesOnBall (by rw [besselSeries_radius]; exact ENNReal.zero_lt_top)
  rw [besselSeries_radius] at h
  convert h using 1
  funext t
  unfold besselFn besselSeries
  simp only [FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, mul_comm]

lemma besselFn_contDiff : ContDiff ℝ ⊤ besselFn := by
  have han : AnalyticOnNhd ℝ besselFn Set.univ := fun t _ =>
    besselFn_hasFPowerSeriesOnBall.analyticAt_of_mem (by simp)
  exact han.contDiff

lemma besselCoeff_rel (m : ℕ) :
    besselCoeff (m + 1) * ((m + 1 : ℕ) : ℝ) = besselCoeff m / (4 * ((m + 1 : ℕ) : ℝ)) := by
  unfold besselCoeff; rw [pow_succ, Nat.factorial_succ]; push_cast; field_simp

lemma besselFn_hasDerivAt (t : ℝ) :
    HasDerivAt besselFn (∑' m : ℕ, besselCoeff (m + 1) * ((m + 1 : ℕ) : ℝ) * t ^ m) t := by
  have hb : ∀ R : ℝ, 0 < R → ∀ x : ℝ, |x| ≤ R →
      ∀ m : ℕ, ‖besselCoeff (m + 1) * ((m + 1 : ℕ) : ℝ) * x ^ m‖ ≤
        besselCoeff m * R ^ m := fun R _ x hx m => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (besselCoeff_pos _), abs_of_nonneg (by positivity),
      abs_pow, besselCoeff_rel m]
    have hden : (1 : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith
    exact mul_le_mul (div_le_self (besselCoeff_pos m).le hden)
      (pow_le_pow_left₀ (abs_nonneg x) hx m) (by positivity) (besselCoeff_pos m).le
  set R : ℝ := |t| + 1
  have hR : 0 < R := by positivity
  have hstep := hasDerivAt_tsum_of_isPreconnected
    (g := fun m x => besselCoeff m * x ^ m)
    (g' := fun m x => besselCoeff m * (m : ℝ) * x ^ (m - 1))
    (u := fun m => if m = 0 then 0 else besselCoeff (m - 1) * R ^ (m - 1))
    (t := Metric.ball (0 : ℝ) R)
    (by
      rw [← summable_nat_add_iff 1]
      simpa [abs_of_pos hR] using besselSeries_hasSum R)
    Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    (fun m x _ => by
      simpa [mul_assoc] using (hasDerivAt_pow m x).const_mul (besselCoeff m))
    (fun m x hx => by
      cases m with
      | zero => simp
      | succ k =>
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
        simpa using hb R hR x hx.le k)
    (Metric.mem_ball_self hR)
    (summable_of_ne_finset_zero (s := {0}) (fun m hm => by
      simp only [Finset.mem_singleton] at hm; simp [zero_pow hm]))
    (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
  have hS : Summable (fun m : ℕ => besselCoeff m * (m : ℝ) * t ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_norm_bounded (by simpa [abs_of_pos hR] using besselSeries_hasSum R)
      (fun k => by simpa using hb R hR t (by linarith) k)
  have heq : (∑' m : ℕ, besselCoeff m * (m : ℝ) * t ^ (m - 1)) =
      ∑' m : ℕ, besselCoeff (m + 1) * ((m + 1 : ℕ) : ℝ) * t ^ m := by
    rw [hS.tsum_eq_zero_add]; simp
  rw [heq] at hstep
  exact hstep

lemma besselFn_ode (t : ℝ) :
    4 * t * deriv (deriv besselFn) t + 4 * deriv besselFn t = besselFn t := by
  have hd1 : ∀ s : ℝ, deriv besselFn s =
      ∑' m : ℕ, besselCoeff (m + 1) * ((m + 1 : ℕ) : ℝ) * s ^ m :=
    fun s => (besselFn_hasDerivAt s).deriv
  have hfn : deriv besselFn =
      fun s : ℝ => ∑' m : ℕ, besselCoeff (m + 1) * ((m + 1 : ℕ) : ℝ) * s ^ m := funext hd1
  set R : ℝ := |t| + 1
  have hR : 0 < R := by positivity
  have hhb : ∀ m : ℕ, ∀ x : ℝ, |x| ≤ R →
      ‖besselCoeff (m + 2) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * x ^ m‖ ≤
        besselCoeff m * R ^ m := fun m x hx => by
    have hle : besselCoeff (m + 2) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ besselCoeff m := by
      rw [besselCoeff_rel (m + 1)]
      calc besselCoeff (m + 1) / (4 * ((m + 2 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ)
          = (besselCoeff (m + 1) * ((m + 1 : ℕ) : ℝ)) / (4 * ((m + 2 : ℕ) : ℝ)) := by ring
        _ = besselCoeff m / (16 * ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
            rw [besselCoeff_rel m, div_div]; ring
        _ ≤ besselCoeff m := div_le_self (besselCoeff_pos m).le (by
            have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            have h2 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 1)
            nlinarith)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (besselCoeff_pos _),
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_pow]
    exact mul_le_mul hle (pow_le_pow_left₀ (abs_nonneg x) hx m) (by positivity) (besselCoeff_pos m).le
  have hsum_d2 : Summable (fun m : ℕ =>
      besselCoeff (m + 2) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * t ^ m) :=
    Summable.of_norm_bounded (by simpa [abs_of_pos hR] using besselSeries_hasSum R)
      (fun m => hhb m t (by linarith))
  have hsum_d1 : Summable (fun m : ℕ => besselCoeff (m + 1) * ((m + 1 : ℕ) : ℝ) * t ^ m) :=
    Summable.of_norm_bounded (by simpa [abs_of_pos hR] using besselSeries_hasSum R) (fun m => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (besselCoeff_pos _),
        abs_of_nonneg (by positivity), abs_pow, besselCoeff_rel m]
      exact mul_le_mul (div_le_self (besselCoeff_pos m).le (by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith)) (pow_le_pow_left₀ (abs_nonneg t) (by linarith) m) (by positivity) (besselCoeff_pos m).le)
  have hd2 : HasDerivAt (deriv besselFn)
      (∑' m : ℕ, besselCoeff (m + 2) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * t ^ m) t := by
    rw [hfn]
    have hstep := hasDerivAt_tsum_of_isPreconnected
      (g := fun m x => besselCoeff (m + 1) * ((m + 1 : ℕ) : ℝ) * x ^ m)
      (g' := fun m x => besselCoeff (m + 1) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * x ^ (m - 1))
      (u := fun m => if m = 0 then 0 else besselCoeff (m - 1) * R ^ (m - 1))
      (t := Metric.ball (0 : ℝ) R)
      (by
        rw [← summable_nat_add_iff 1]
        simpa [abs_of_pos hR] using besselSeries_hasSum R)
      Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
      (fun m x _ => by
        simpa [mul_assoc] using (hasDerivAt_pow m x).const_mul (besselCoeff (m + 1) * ((m + 1 : ℕ) : ℝ)))
      (fun m x hx => by
        cases m with
        | zero => simp
        | succ k =>
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
          simpa [Nat.add_assoc, mul_assoc] using hhb k x hx.le)
      (Metric.mem_ball_self hR)
      (summable_of_ne_finset_zero (s := {0}) (fun m hm => by
        simp only [Finset.mem_singleton] at hm; simp [zero_pow hm]))
      (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
    have hS : Summable (fun m : ℕ => besselCoeff (m + 1) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * t ^ (m - 1)) := by
      rw [← summable_nat_add_iff 1]; simpa [Nat.add_assoc, mul_assoc] using hsum_d2
    have heq : (∑' m : ℕ, besselCoeff (m + 1) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * t ^ (m - 1)) =
        ∑' m : ℕ, besselCoeff (m + 2) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * t ^ m := by
      rw [hS.tsum_eq_zero_add]; simp [Nat.add_assoc, mul_assoc]
    rw [heq] at hstep
    exact hstep
  rw [hd2.deriv, hd1 t, besselFn]
  have hS0 : Summable (fun m : ℕ => besselCoeff m * t ^ m) :=
    Summable.of_norm_bounded (besselSeries_hasSum t) (fun m => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (besselCoeff_pos m), abs_pow])
  rw [hS0.tsum_eq_zero_add, hsum_d1.tsum_eq_zero_add, ← tsum_mul_left]
  have h0 : 4 * (besselCoeff 1 * ((1 : ℕ) : ℝ) * t ^ 0) = besselCoeff 0 * t ^ 0 := by
    unfold besselCoeff; norm_num
  have htail : (∑' k : ℕ, 4 * t * (besselCoeff (k + 2) * ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * t ^ k)) +
      (∑' k : ℕ, 4 * (besselCoeff (k + 2) * ((k + 2 : ℕ) : ℝ) * t ^ (k + 1))) =
      ∑' k : ℕ, besselCoeff (k + 1) * t ^ (k + 1) := by
    rw [← (hsum_d2.mul_left (4 * t)).tsum_add (((summable_nat_add_iff 1).2 hsum_d1).mul_left 4)]
    congr 1; funext k
    have hc : 4 * besselCoeff (k + 2) * ((k + 2 : ℕ) : ℝ) ^ 2 = besselCoeff (k + 1) := by
      unfold besselCoeff; rw [pow_succ, Nat.factorial_succ]; push_cast; field_simp; ring
    have hpow : t * t ^ k = t ^ (k + 1) := by rw [pow_succ']
    calc 4 * t * (besselCoeff (k + 2) * ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * t ^ k) +
          4 * (besselCoeff (k + 2) * ((k + 2 : ℕ) : ℝ) * t ^ (k + 1))
        = 4 * besselCoeff (k + 2) * ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (t * t ^ k) + t ^ (k + 1)) := by ring
      _ = (4 * besselCoeff (k + 2) * ((k + 2 : ℕ) : ℝ) ^ 2) * t ^ (k + 1) := by rw [hpow]; push_cast; ring
      _ = besselCoeff (k + 1) * t ^ (k + 1) := by rw [hc]
  have h1 : 4 * (besselCoeff (0 + 1) * ((0 + 1 : ℕ) : ℝ) * t ^ 0 +
        ∑' b : ℕ, besselCoeff (b + 1 + 1) * ((b + 1 + 1 : ℕ) : ℝ) * t ^ (b + 1)) =
      4 * (besselCoeff 1 * ((1 : ℕ) : ℝ) * t ^ 0) +
      ∑' k : ℕ, 4 * (besselCoeff (k + 2) * ((k + 2 : ℕ) : ℝ) * t ^ (k + 1)) := by
    rw [mul_add, ← tsum_mul_left]
  linarith [h0, htail, h1]

lemma besselFn_zero : besselFn 0 = 1 := by
  unfold besselFn
  rw [tsum_eq_single 0]
  · unfold besselCoeff; norm_num
  · intro m hm; simp [zero_pow hm]

lemma besselFn_gt_one {t : ℝ} (ht : 0 < t) : 1 < besselFn t := by
  have hS : Summable (fun m : ℕ => besselCoeff m * t ^ m) := by
    simpa [abs_of_pos ht] using besselSeries_hasSum t
  have hsum : (∑ m ∈ ({0, 1} : Finset ℕ), besselCoeff m * t ^ m) ≤ besselFn t :=
    hS.sum_le_tsum {0, 1} (fun m _ => mul_nonneg (besselCoeff_pos m).le (pow_nonneg ht.le m))
  have hval : (∑ m ∈ ({0, 1} : Finset ℕ), besselCoeff m * t ^ m) = 1 + t / 4 := by
    rw [Finset.sum_pair (by norm_num)]; unfold besselCoeff; norm_num; ring
  linarith

lemma besselFn_deriv_zero : deriv besselFn 0 = 1 / 4 := by
  rw [(besselFn_hasDerivAt 0).deriv, tsum_eq_single 0]
  · unfold besselCoeff; norm_num
  · intro m hm; simp [zero_pow hm]

noncomputable def wellB (w : ℂ) : ℝ :=
  besselFn (w.re ^ 2 + w.im ^ 2) / besselFn 1

lemma wellB_contDiff : ContDiff ℝ ⊤ wellB := by
  unfold wellB
  exact (besselFn_contDiff.comp ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))).div_const _

lemma besselFn_diff : Differentiable ℝ besselFn :=
  fun t => (besselFn_hasDerivAt t).differentiableAt

lemma besselFn_deriv_diff : Differentiable ℝ (deriv besselFn) := by
  have h2 : ContDiff ℝ 2 besselFn := besselFn_contDiff.of_le (by simp)
  have h1 : ContDiff ℝ 1 (deriv besselFn) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).1 h2).2.2
  exact h1.differentiable (by simp)

lemma wellB_dx : dx wellB = fun z => 2 * z.re * deriv besselFn (z.re ^ 2 + z.im ^ 2) / besselFn 1 := by
  funext z; unfold wellB
  have h_arg : DifferentiableAt ℝ (fun w : ℂ => w.re ^ 2 + w.im ^ 2) z :=
    (Complex.reCLM.differentiableAt.pow 2).add (Complex.imCLM.differentiableAt.pow 2)
  have h_comp : DifferentiableAt ℝ (fun w : ℂ => besselFn (w.re ^ 2 + w.im ^ 2)) z :=
    besselFn_diff.differentiableAt.comp z h_arg
  rw [show (fun w : ℂ => besselFn (w.re ^ 2 + w.im ^ 2) / besselFn 1) =
      (fun w : ℂ => besselFn (w.re ^ 2 + w.im ^ 2) * (besselFn 1)⁻¹) by funext u; rw [div_eq_mul_inv]]
  rw [dx_mul h_comp (differentiableAt_const _),
    dx_eq_fderiv (differentiableAt_const _), fderiv_const_apply, zero_apply,
    mul_zero, add_zero, dx_radial besselFn_diff.differentiableAt, div_eq_mul_inv]

lemma wellB_dy : dy wellB = fun z => 2 * z.im * deriv besselFn (z.re ^ 2 + z.im ^ 2) / besselFn 1 := by
  funext z; unfold wellB
  have h_arg : DifferentiableAt ℝ (fun w : ℂ => w.re ^ 2 + w.im ^ 2) z :=
    (Complex.reCLM.differentiableAt.pow 2).add (Complex.imCLM.differentiableAt.pow 2)
  have h_comp : DifferentiableAt ℝ (fun w : ℂ => besselFn (w.re ^ 2 + w.im ^ 2)) z :=
    besselFn_diff.differentiableAt.comp z h_arg
  rw [show (fun w : ℂ => besselFn (w.re ^ 2 + w.im ^ 2) / besselFn 1) =
      (fun w : ℂ => besselFn (w.re ^ 2 + w.im ^ 2) * (besselFn 1)⁻¹) by funext u; rw [div_eq_mul_inv]]
  rw [dy_mul h_comp (differentiableAt_const _),
    dy_eq_fderiv (differentiableAt_const _), fderiv_const_apply, zero_apply,
    mul_zero, add_zero, dy_radial besselFn_diff.differentiableAt, div_eq_mul_inv]

lemma wellB_laplacian (w : ℂ) :
    dx (dx wellB) w + dy (dy wellB) w = wellB w := by
  have hd_b' : Differentiable ℝ (deriv besselFn) := besselFn_deriv_diff
  rw [wellB_dx, wellB_dy]
  have hr : dx (fun z : ℂ => 2 * z.re * deriv besselFn (z.re ^ 2 + z.im ^ 2) / besselFn 1) w =
      (2 * deriv besselFn (w.re ^ 2 + w.im ^ 2) + 4 * w.re ^ 2 * deriv (deriv besselFn) (w.re ^ 2 + w.im ^ 2)) / besselFn 1 := by
    have h_arg : DifferentiableAt ℝ (fun z : ℂ => z.re ^ 2 + z.im ^ 2) w :=
      (Complex.reCLM.differentiableAt.pow 2).add (Complex.imCLM.differentiableAt.pow 2)
    have h_f1 : DifferentiableAt ℝ (fun z : ℂ => 2 * z.re) w :=
      Complex.reCLM.differentiableAt.const_mul 2
    have h_f2 : DifferentiableAt ℝ (fun z : ℂ => deriv besselFn (z.re ^ 2 + z.im ^ 2)) w :=
      hd_b'.differentiableAt.comp w h_arg
    have h_f12 : DifferentiableAt ℝ (fun z : ℂ => 2 * z.re * deriv besselFn (z.re ^ 2 + z.im ^ 2)) w :=
      h_f1.mul h_f2
    rw [show (fun z : ℂ => 2 * z.re * deriv besselFn (z.re ^ 2 + z.im ^ 2) / besselFn 1) =
        (fun z : ℂ => (2 * z.re * deriv besselFn (z.re ^ 2 + z.im ^ 2)) * (besselFn 1)⁻¹) by funext u; rw [div_eq_mul_inv]]
    rw [dx_mul h_f12 (differentiableAt_const _),
      dx_eq_fderiv (differentiableAt_const _), fderiv_const_apply, zero_apply,
      mul_zero, add_zero, dx_mul (f := fun z : ℂ => 2 * z.re)
        (g := fun z : ℂ => deriv besselFn (z.re ^ 2 + z.im ^ 2)) h_f1 h_f2,
      dx_radial hd_b'.differentiableAt]
    have hre : dx (fun z : ℂ => 2 * z.re) w = 2 := by
      unfold dx
      have : (fun t : ℝ => 2 * (w + (t : ℂ)).re) = fun t => 2 * w.re + 2 * t := by funext t; simp; ring
      rw [this]
      exact ((((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * w.re)).deriv).trans (by ring)
    rw [hre]; ring
  have hi : dy (fun z : ℂ => 2 * z.im * deriv besselFn (z.re ^ 2 + z.im ^ 2) / besselFn 1) w =
      (2 * deriv besselFn (w.re ^ 2 + w.im ^ 2) + 4 * w.im ^ 2 * deriv (deriv besselFn) (w.re ^ 2 + w.im ^ 2)) / besselFn 1 := by
    have h_arg : DifferentiableAt ℝ (fun z : ℂ => z.re ^ 2 + z.im ^ 2) w :=
      (Complex.reCLM.differentiableAt.pow 2).add (Complex.imCLM.differentiableAt.pow 2)
    have h_f1 : DifferentiableAt ℝ (fun z : ℂ => 2 * z.im) w :=
      Complex.imCLM.differentiableAt.const_mul 2
    have h_f2 : DifferentiableAt ℝ (fun z : ℂ => deriv besselFn (z.re ^ 2 + z.im ^ 2)) w :=
      hd_b'.differentiableAt.comp w h_arg
    have h_f12 : DifferentiableAt ℝ (fun z : ℂ => 2 * z.im * deriv besselFn (z.re ^ 2 + z.im ^ 2)) w :=
      h_f1.mul h_f2
    rw [show (fun z : ℂ => 2 * z.im * deriv besselFn (z.re ^ 2 + z.im ^ 2) / besselFn 1) =
        (fun z : ℂ => (2 * z.im * deriv besselFn (z.re ^ 2 + z.im ^ 2)) * (besselFn 1)⁻¹) by funext u; rw [div_eq_mul_inv]]
    rw [dy_mul h_f12 (differentiableAt_const _),
      dy_eq_fderiv (differentiableAt_const _), fderiv_const_apply, zero_apply,
      mul_zero, add_zero, dy_mul (f := fun z : ℂ => 2 * z.im)
        (g := fun z : ℂ => deriv besselFn (z.re ^ 2 + z.im ^ 2)) h_f1 h_f2,
      dy_radial hd_b'.differentiableAt]
    have him : dy (fun z : ℂ => 2 * z.im) w = 2 := by
      unfold dy
      have : (fun t : ℝ => 2 * (w + Complex.I * (t : ℂ)).im) = fun t => 2 * w.im + 2 * t := by funext t; simp; ring
      rw [this]
      exact ((((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * w.im)).deriv).trans (by ring)
    rw [him]; ring
  rw [hr, hi, ← add_div]
  unfold wellB; congr 1
  linarith [besselFn_ode (w.re ^ 2 + w.im ^ 2)]

lemma wellB_props :
    (∀ x ∈ frontier unitDisk, wellB x = 1) ∧
    (0 : ℂ) ∈ unitDisk ∧ 0 < wellB 0 ∧ wellB 0 < 1 ∧
    (∀ x ∈ closure unitDisk, x ≠ 0 → wellB 0 < wellB x) ∧
    dx (dx wellB) 0 * dy (dy wellB) 0 > (dx (dy wellB) 0) ^ 2 := by
  have h1_gt : 1 < besselFn 1 := besselFn_gt_one (by norm_num)
  have h1_pos : 0 < besselFn 1 := by linarith
  have hd_b' : Differentiable ℝ (deriv besselFn) := besselFn_deriv_diff
  refine ⟨?_, Metric.mem_ball_self (by norm_num), ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [unitDisk_frontier, Metric.mem_sphere, dist_zero_right] at hx
    unfold wellB; rw [← norm_sq_eq_re_im, hx, one_pow, div_self h1_pos.ne']
  · unfold wellB; simp [besselFn_zero]; positivity
  · unfold wellB; simp [besselFn_zero]; exact inv_lt_one_of_one_lt₀ h1_gt
  · intro x _ hx
    unfold wellB; simp only [Complex.zero_re, Complex.zero_im, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, besselFn_zero]
    apply div_lt_div_of_pos_right _ h1_pos
    apply besselFn_gt_one
    rw [← norm_sq_eq_re_im]; exact sq_pos_of_pos (norm_pos_iff.2 hx)
  · rw [wellB_dx, wellB_dy]
    have hline : HasDerivAt (fun t : ℝ => (2 / besselFn 1) * (t * deriv besselFn (t ^ 2)))
        (1 / (2 * besselFn 1)) (0 : ℝ) := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) 0 (0 : ℝ) := by
        convert (hasDerivAt_pow 2 (0 : ℝ)) using 1; norm_num
      have hcomp : HasDerivAt (fun t : ℝ => deriv besselFn (t ^ 2)) (deriv (deriv besselFn) 0 * 0) (0 : ℝ) := by
        have h0 : HasDerivAt (deriv besselFn) (deriv (deriv besselFn) 0) ((0 : ℝ) ^ 2) := by
          rw [zero_pow (by norm_num : 2 ≠ 0)]; exact hd_b'.differentiableAt.hasDerivAt
        simpa [Function.comp_def] using h0.comp (0 : ℝ) hsq
      have hprod : HasDerivAt (fun t : ℝ => t * deriv besselFn (t ^ 2)) (1 / 4) (0 : ℝ) := by
        have h0 := (hasDerivAt_id (0 : ℝ)).mul hcomp
        convert h0 using 1
        · rfl
        · change (1 / 4 : ℝ) = 1 * deriv besselFn ((0 : ℝ) ^ 2) + (0 : ℝ) * (deriv (deriv besselFn) 0 * 0)
          rw [show (0 : ℝ) ^ 2 = 0 by norm_num, besselFn_deriv_zero]; ring
      convert hprod.const_mul (2 / besselFn 1) using 1
      field_simp [h1_pos.ne']; ring
    have hxx : dx (fun z : ℂ => 2 * z.re * deriv besselFn (z.re ^ 2 + z.im ^ 2) / besselFn 1) 0 =
        1 / (2 * besselFn 1) := by
      unfold dx
      have : (fun t : ℝ => 2 * ((0 : ℂ) + (t : ℂ)).re * deriv besselFn (((0 : ℂ) + (t : ℂ)).re ^ 2 + ((0 : ℂ) + (t : ℂ)).im ^ 2) / besselFn 1) =
          fun t : ℝ => (2 / besselFn 1) * (t * deriv besselFn (t ^ 2)) := by funext t; simp; ring
      rw [this]; exact hline.deriv
    have hyy : dy (fun z : ℂ => 2 * z.im * deriv besselFn (z.re ^ 2 + z.im ^ 2) / besselFn 1) 0 =
        1 / (2 * besselFn 1) := by
      unfold dy
      have : (fun t : ℝ => 2 * ((0 : ℂ) + Complex.I * (t : ℂ)).im * deriv besselFn (((0 : ℂ) + Complex.I * (t : ℂ)).re ^ 2 + ((0 : ℂ) + Complex.I * (t : ℂ)).im ^ 2) / besselFn 1) =
          fun t : ℝ => (2 / besselFn 1) * (t * deriv besselFn (t ^ 2)) := by funext t; simp; ring
      rw [this]; exact hline.deriv
    have hxy : dx (fun z : ℂ => 2 * z.im * deriv besselFn (z.re ^ 2 + z.im ^ 2) / besselFn 1) 0 = 0 := by
      unfold dx
      have : (fun t : ℝ => 2 * ((0 : ℂ) + (t : ℂ)).im * deriv besselFn (((0 : ℂ) + (t : ℂ)).re ^ 2 + ((0 : ℂ) + (t : ℂ)).im ^ 2) / besselFn 1) =
          fun _ => 0 := by funext t; simp
      rw [this]; simp
    rw [hxx, hyy, hxy]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, gt_iff_lt]
    positivity

end SingleWellRefute
