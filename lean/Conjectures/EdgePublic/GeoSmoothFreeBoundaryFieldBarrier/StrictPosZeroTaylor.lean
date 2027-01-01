import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1Aux

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace StrictPos

/-! ### 1D Taylor theorem with integral remainder & 2D directional derivatives -/

/-- Recursive mixed directional derivative `∂_x^i ∂_y^j f`. -/
noncomputable def dxy (i j : ℕ) (f : ℂ → ℝ) : ℂ → ℝ :=
  dx^[i] (dy^[j] f)

lemma contDiff_dx_iter : ∀ (i : ℕ) {f : ℂ → ℝ}, ContDiff ℝ smTop f → ContDiff ℝ smTop (dx^[i] f)
  | 0, _, hf => hf
  | i + 1, _, hf => by rw [Function.iterate_succ_apply']; exact contDiff_dx (contDiff_dx_iter i hf)

lemma contDiff_dy_iter : ∀ (j : ℕ) {f : ℂ → ℝ}, ContDiff ℝ smTop f → ContDiff ℝ smTop (dy^[j] f)
  | 0, _, hf => hf
  | j + 1, _, hf => by rw [Function.iterate_succ_apply']; exact contDiff_dy (contDiff_dy_iter j hf)

lemma contDiff_dxy (i j : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) : ContDiff ℝ smTop (dxy i j f) :=
  contDiff_dx_iter i (contDiff_dy_iter j hf)

lemma dx_dy_iter_comm : ∀ (j : ℕ) {f : ℂ → ℝ}, ContDiff ℝ smTop f → dx (dy^[j] f) = dy^[j] (dx f)
  | 0, _, _ => rfl
  | j + 1, _, hf => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        show dx (dy (dy^[j] _)) = dy (dx (dy^[j] _)) from funext fun z => IntProj.dx_dy_comm (contDiff_dy_iter j hf) z,
        dx_dy_iter_comm j hf]

lemma dxy_dx_comm {f : ℂ → ℝ} (_hf : ContDiff ℝ smTop f) (i j : ℕ) :
    dxy i j (dx f) = dxy (i + 1) j f := by
  unfold dxy
  rw [← dx_dy_iter_comm j _hf, ← Function.iterate_succ_apply dx i (dy^[j] f), Function.iterate_succ_apply']

lemma dxy_dy_comm {f : ℂ → ℝ} (_hf : ContDiff ℝ smTop f) (i j : ℕ) :
    dxy i j (dy f) = dxy i (j + 1) f := by
  unfold dxy; rw [Function.iterate_succ_apply]

lemma dxy_succ_left (i j : ℕ) (f : ℂ → ℝ) : dxy (i + 1) j f = dx (dxy i j f) := by
  unfold dxy; rw [Function.iterate_succ_apply']

lemma dxy_succ_right {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (i j : ℕ) :
    dxy i (j + 1) f = dy (dxy i j f) := by
  rw [← dxy_dy_comm hf i j]
  unfold dxy
  induction i with
  | zero => simp only [Function.iterate_zero, id_eq]; rw [← Function.iterate_succ_apply dy j f, Function.iterate_succ_apply']
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        show dx (dy (dx^[i] (dy^[j] f))) = dy (dx (dx^[i] (dy^[j] f))) from
          funext fun z => IntProj.dx_dy_comm (contDiff_dx_iter i (contDiff_dy_iter j hf)) z]

lemma dxy_add {g₁ g₂ : ℂ → ℝ} (hg1 : ContDiff ℝ smTop g₁) (hg2 : ContDiff ℝ smTop g₂) (i j : ℕ) :
    dxy i j (fun z => g₁ z + g₂ z) = fun z => dxy i j g₁ z + dxy i j g₂ z := by
  have hdx_add : ∀ {u v : ℂ → ℝ}, ContDiff ℝ smTop u → ContDiff ℝ smTop v →
      dx (fun z => u z + v z) = fun z => dx u z + dx v z := fun {u v} hu hv => funext fun z => by
    have hfd := (hu.differentiable smTop_ne_zero z).hasFDerivAt.add (hv.differentiable smTop_ne_zero z).hasFDerivAt
    rw [show dx (fun w => u w + v w) z = fderiv ℝ (u + v) z 1 from dx_eq_fderiv hfd.differentiableAt,
        hfd.fderiv, add_apply, ← dx_eq_fderiv (hu.differentiable smTop_ne_zero z),
        ← dx_eq_fderiv (hv.differentiable smTop_ne_zero z)]
  have hdy_add : ∀ {u v : ℂ → ℝ}, ContDiff ℝ smTop u → ContDiff ℝ smTop v →
      dy (fun z => u z + v z) = fun z => dy u z + dy v z := fun {u v} hu hv => funext fun z => by
    have hfd := (hu.differentiable smTop_ne_zero z).hasFDerivAt.add (hv.differentiable smTop_ne_zero z).hasFDerivAt
    rw [show dy (fun w => u w + v w) z = fderiv ℝ (u + v) z Complex.I from dy_eq_fderiv hfd.differentiableAt,
        hfd.fderiv, add_apply, ← dy_eq_fderiv (hu.differentiable smTop_ne_zero z),
        ← dy_eq_fderiv (hv.differentiable smTop_ne_zero z)]
  have hdy_i : dy^[j] (fun z => g₁ z + g₂ z) = fun z => dy^[j] g₁ z + dy^[j] g₂ z := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          hdy_add (contDiff_dy_iter j hg1) (contDiff_dy_iter j hg2)]
  unfold dxy; rw [hdy_i]
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        hdx_add (contDiff_dx_iter i (contDiff_dy_iter j hg1)) (contDiff_dx_iter i (contDiff_dy_iter j hg2))]

/-- Linear helpers for `dx`/`dy` over finite sums and scalar multiples. -/
private lemma dx_sum_eq (S : Finset ℕ) (g : ℕ → ℂ → ℝ) (z : ℂ) (hg : ∀ j ∈ S, ContDiff ℝ smTop (g j)) :
    dx (fun p => ∑ j ∈ S, g j p) z = ∑ j ∈ S, dx (g j) z := by
  induction S using Finset.induction with
  | empty =>
    rw [show (fun p : ℂ => ∑ j ∈ (∅ : Finset ℕ), g j p) = fun _ => 0 by ext; simp,
        dx_eq_fderiv (differentiableAt_const _)]; simp
  | @insert a S ha ih =>
    have h1 := hg a (Finset.mem_insert_self a S)
    have h2 : ContDiff ℝ smTop (fun p => ∑ j ∈ S, g j p) :=
      ContDiff.sum fun j hj => hg j (Finset.mem_insert_of_mem hj)
    rw [show (fun p => ∑ j ∈ insert a S, g j p) = fun p => g a p + ∑ j ∈ S, g j p from
          funext fun p => Finset.sum_insert ha,
        Finset.sum_insert ha, ← ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))]
    have hfd := (h1.differentiable smTop_ne_zero z).hasFDerivAt.add (h2.differentiable smTop_ne_zero z).hasFDerivAt
    rw [show dx (fun p => g a p + ∑ j ∈ S, g j p) z = fderiv ℝ (g a + fun p => ∑ j ∈ S, g j p) z 1 from
      dx_eq_fderiv hfd.differentiableAt, hfd.fderiv, add_apply,
      ← dx_eq_fderiv (h1.differentiable smTop_ne_zero z),
      ← dx_eq_fderiv (h2.differentiable smTop_ne_zero z)]

private lemma dy_sum_eq (S : Finset ℕ) (g : ℕ → ℂ → ℝ) (z : ℂ) (hg : ∀ j ∈ S, ContDiff ℝ smTop (g j)) :
    dy (fun p => ∑ j ∈ S, g j p) z = ∑ j ∈ S, dy (g j) z := by
  induction S using Finset.induction with
  | empty =>
    rw [show (fun p : ℂ => ∑ j ∈ (∅ : Finset ℕ), g j p) = fun _ => 0 by ext; simp,
        dy_eq_fderiv (differentiableAt_const _)]; simp
  | @insert a S ha ih =>
    have h1 := hg a (Finset.mem_insert_self a S)
    have h2 : ContDiff ℝ smTop (fun p => ∑ j ∈ S, g j p) :=
      ContDiff.sum fun j hj => hg j (Finset.mem_insert_of_mem hj)
    rw [show (fun p => ∑ j ∈ insert a S, g j p) = fun p => g a p + ∑ j ∈ S, g j p from
          funext fun p => Finset.sum_insert ha,
        Finset.sum_insert ha, ← ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))]
    have hfd := (h1.differentiable smTop_ne_zero z).hasFDerivAt.add (h2.differentiable smTop_ne_zero z).hasFDerivAt
    rw [show dy (fun p => g a p + ∑ j ∈ S, g j p) z = fderiv ℝ (g a + fun p => ∑ j ∈ S, g j p) z Complex.I from
      dy_eq_fderiv hfd.differentiableAt, hfd.fderiv, add_apply,
      ← dy_eq_fderiv (h1.differentiable smTop_ne_zero z),
      ← dy_eq_fderiv (h2.differentiable smTop_ne_zero z)]

private lemma dx_const_mul_eq (c : ℝ) {g : ℂ → ℝ} (hg : ContDiff ℝ smTop g) (z : ℂ) :
    dx (fun p => c * g p) z = c * dx g z := by
  have hfd := (hg.differentiable smTop_ne_zero z).hasFDerivAt.const_mul c
  rw [dx_eq_fderiv hfd.differentiableAt, hfd.fderiv, smul_apply, smul_eq_mul,
      ← dx_eq_fderiv (hg.differentiable smTop_ne_zero z)]

private lemma dy_const_mul_eq (c : ℝ) {g : ℂ → ℝ} (hg : ContDiff ℝ smTop g) (z : ℂ) :
    dy (fun p => c * g p) z = c * dy g z := by
  have hfd := (hg.differentiable smTop_ne_zero z).hasFDerivAt.const_mul c
  rw [dy_eq_fderiv hfd.differentiableAt, hfd.fderiv, smul_apply, smul_eq_mul,
      ← dy_eq_fderiv (hg.differentiable smTop_ne_zero z)]

/-- Directional derivative along a vector `w : ℂ` expressed via `dx` and `dy`. -/
lemma dir_deriv_line {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (z₀ w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (z₀ + (s : ℂ) * w))
      (w.re * dx f (z₀ + (t : ℂ) * w) + w.im * dy f (z₀ + (t : ℂ) * w)) t := by
  have hlin : HasDerivAt (fun s : ℝ => z₀ + (s : ℂ) * w) w t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w).const_add z₀
  have hfd := (hf.differentiable smTop_ne_zero (z₀ + (t : ℂ) * w)).hasFDerivAt.comp_hasDerivAt t hlin
  refine hfd.congr_deriv ?_
  let p : ℂ := z₀ + (t : ℂ) * w
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
  calc fderiv ℝ f p w = fderiv ℝ f p (w.re • (1 : ℂ) + w.im • Complex.I) := congrArg _ hw
    _ = w.re * fderiv ℝ f p 1 + w.im * fderiv ℝ f p Complex.I := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = w.re * dx f p + w.im * dy f p := by
        rw [← dx_eq_fderiv (hf.differentiable smTop_ne_zero p),
            ← dy_eq_fderiv (hf.differentiable smTop_ne_zero p)]

/-- Homogeneous degree-`k` directional Taylor coefficient `D_w^k f(z)`. -/
noncomputable def dirPow (k : ℕ) (f : ℂ → ℝ) (w z : ℂ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℝ) * w.re ^ j * w.im ^ (k - j) * dxy j (k - j) f z

lemma contDiff_dirPow (k : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (w : ℂ) :
    ContDiff ℝ smTop (dirPow k f w) :=
  ContDiff.sum fun j _ => contDiff_const.mul (contDiff_dxy j (k - j) hf)

lemma dirPow_zero (f : ℂ → ℝ) (w z : ℂ) : dirPow 0 f w z = f z := by
  simp [dirPow, dxy]

lemma dirPow_succ (k : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (w z : ℂ) :
    w.re * dx (dirPow k f w) z + w.im * dy (dirPow k f w) z = dirPow (k + 1) f w z := by
  have hdx_dp : dx (dirPow k f w) z = ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * w.re ^ j * w.im ^ (k - j) * dxy (j + 1) (k - j) f z := by
    unfold dirPow
    rw [dx_sum_eq _ _ z (fun j _ => contDiff_const.mul (contDiff_dxy j (k - j) hf))]
    exact Finset.sum_congr rfl fun j _ => by
      rw [dx_const_mul_eq _ (contDiff_dxy j (k - j) hf), ← dxy_succ_left j (k - j) f]
  have hdy_dp : dy (dirPow k f w) z = ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * w.re ^ j * w.im ^ (k - j) * dxy j (k - j + 1) f z := by
    unfold dirPow
    rw [dy_sum_eq _ _ z (fun j _ => contDiff_const.mul (contDiff_dxy j (k - j) hf))]
    exact Finset.sum_congr rfl fun j _ => by
      rw [dy_const_mul_eq _ (contDiff_dxy j (k - j) hf), ← dxy_succ_right hf j (k - j)]
  rw [hdx_dp, hdy_dp, Finset.mul_sum, Finset.mul_sum]
  have htx : ∑ j ∈ Finset.range (k + 1), w.re * ((Nat.choose k j : ℝ) * w.re ^ j * w.im ^ (k - j) * dxy (j + 1) (k - j) f z) =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * w.re ^ (j + 1) * w.im ^ (k - j) * dxy (j + 1) (k - j) f z :=
    Finset.sum_congr rfl fun _ _ => by ring
  have hty : ∑ j ∈ Finset.range (k + 1), w.im * ((Nat.choose k j : ℝ) * w.re ^ j * w.im ^ (k - j) * dxy j (k - j + 1) f z) =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * w.re ^ j * w.im ^ (k + 1 - j) * dxy j (k + 1 - j) f z :=
    Finset.sum_congr rfl fun j hj => by
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have heq1 : k - j + 1 = k + 1 - j := by omega
      rw [heq1, ← heq1, pow_succ]; ring
  rw [htx, hty]
  let F : ℕ → ℝ := fun j => (Nat.choose (k + 1) j : ℝ) * w.re ^ j * w.im ^ (k + 1 - j) * dxy j (k + 1 - j) f z
  change (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * w.re ^ (j + 1) * w.im ^ (k - j) * dxy (j + 1) (k - j) f z) +
    (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * w.re ^ j * w.im ^ (k + 1 - j) * dxy j (k + 1 - j) f z) =
    ∑ j ∈ Finset.range (k + 2), F j
  rw [show k + 2 = (k + 1) + 1 from rfl, Finset.sum_range_succ F (k + 1), Finset.sum_range_succ' F k]
  rw [Finset.sum_range_succ (fun j => (Nat.choose k j : ℝ) * w.re ^ (j + 1) * w.im ^ (k - j) * dxy (j + 1) (k - j) f z) k]
  rw [Finset.sum_range_succ' (fun j => (Nat.choose k j : ℝ) * w.re ^ j * w.im ^ (k + 1 - j) * dxy j (k + 1 - j) f z) k]
  have hmid : (∑ j ∈ Finset.range k, (Nat.choose k j : ℝ) * w.re ^ (j + 1) * w.im ^ (k - j) * dxy (j + 1) (k - j) f z) +
      (∑ j ∈ Finset.range k, (Nat.choose k (j + 1) : ℝ) * w.re ^ (j + 1) * w.im ^ (k + 1 - (j + 1)) * dxy (j + 1) (k + 1 - (j + 1)) f z) =
      ∑ j ∈ Finset.range k, F (j + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [F]; rw [show k + 1 - (j + 1) = k - j by omega, Nat.choose_succ_succ]; push_cast; ring
  have h0 : (Nat.choose k 0 : ℝ) * w.re ^ 0 * w.im ^ (k + 1 - 0) * dxy 0 (k + 1 - 0) f z = F 0 := by simp [F]
  have htop : (Nat.choose k k : ℝ) * w.re ^ (k + 1) * w.im ^ (k - k) * dxy (k + 1) (k - k) f z = F (k + 1) := by simp [F]
  linarith only [hmid, h0, htop]

lemma dirPow_homog (k : ℕ) (f : ℂ → ℝ) (t : ℝ) (w z : ℂ) :
    dirPow k f ((t : ℂ) * w) z = t ^ k * dirPow k f w z := by
  dsimp [dirPow]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, mul_pow]
  have ht : t ^ j * t ^ (k - j) = t ^ k := by rw [← pow_add, Nat.add_sub_cancel' hjk]
  calc _ = (t ^ j * t ^ (k - j)) * ((Nat.choose k j : ℝ) * w.re ^ j * w.im ^ (k - j) * dxy j (k - j) f z) := by ring
    _ = _ := by rw [ht]

lemma dirPow_dx (k : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (w z : ℂ) :
    dx (dirPow k f w) z = dirPow k (dx f) w z := by
  unfold dirPow
  rw [dx_sum_eq _ _ z (fun j _ => contDiff_const.mul (contDiff_dxy j (k - j) hf))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dx_const_mul_eq _ (contDiff_dxy j (k - j) hf), dxy_dx_comm hf j (k - j), ← dxy_succ_left j (k - j) f]

lemma dirPow_dy (k : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (w z : ℂ) :
    dy (dirPow k f w) z = dirPow k (dy f) w z := by
  unfold dirPow
  rw [dy_sum_eq _ _ z (fun j _ => contDiff_const.mul (contDiff_dxy j (k - j) hf))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dy_const_mul_eq _ (contDiff_dxy j (k - j) hf), dxy_dy_comm hf j (k - j), dxy_succ_right hf j (k - j)]

/-- Exact 1D Taylor formula with integral remainder for smooth `f` along a segment `z₀ + t w`. -/
lemma taylor_2d_exact (n : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (z₀ w : ℂ) :
    f (z₀ + w) = (∑ k ∈ Finset.range (n + 1), dirPow k f w z₀ / (Nat.factorial k : ℝ)) +
      ∫ t in (0 : ℝ)..1,
        ((1 - t) ^ n / (Nat.factorial n : ℝ)) * dirPow (n + 1) f w (z₀ + (t : ℂ) * w) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_mul, dirPow_zero]
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => f (z₀ + (s : ℂ) * w)) (dirPow 1 f w (z₀ + (t : ℂ) * w)) t :=
      fun t _ => (dir_deriv_line hf z₀ w t).congr_deriv (by
        have h1 := dirPow_succ 0 hf w (z₀ + (t : ℂ) * w)
        rwa [show dirPow 0 f w = f from funext fun z => dirPow_zero f w z] at h1)
    have hc : Continuous (fun t : ℝ => dirPow 1 f w (z₀ + (t : ℂ) * w)) :=
      (contDiff_dirPow 1 hf w).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable 0 1)
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hftc
    rw [hftc]; ring
  | succ n ih =>
    rw [ih, Finset.sum_range_succ _ (n + 1)]
    let g : ℝ → ℝ := fun t => -((1 - t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
    let h : ℝ → ℝ := fun t => dirPow (n + 1) f w (z₀ + (t : ℂ) * w)
    let g' : ℝ → ℝ := fun t => (1 - t) ^ n / (Nat.factorial n : ℝ)
    let h' : ℝ → ℝ := fun t => dirPow (n + 2) f w (z₀ + (t : ℂ) * w)
    have hdg : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => (1 - s) ^ (n + 1)) (-((n + 1 : ℕ) : ℝ) * (1 - t) ^ n) t :=
        (((hasDerivAt_id t).const_sub 1).pow (n + 1)).congr_deriv (by simp [id_eq]; ring)
      exact ((h1.div_const (Nat.factorial (n + 1) : ℝ)).neg).congr_deriv (by
        dsimp [g']; rw [Nat.factorial_succ]; push_cast
        have hne1 : (n + 1 : ℝ) ≠ 0 := by positivity
        have hne2 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hne1, hne2])
    have hdh : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t =>
      (dir_deriv_line (contDiff_dirPow (n + 1) hf w) z₀ w t).congr_deriv
        (dirPow_succ (n + 1) hf w (z₀ + (t : ℂ) * w))
    have hc_g : Continuous g := by dsimp [g]; fun_prop
    have hc_g' : Continuous g' := by dsimp [g']; fun_prop
    have hc_h : Continuous h := (contDiff_dirPow (n + 1) hf w).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hc_h' : Continuous h' := (contDiff_dirPow (n + 2) hf w).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hdg t).mul (hdh t))
      (((hc_g'.mul hc_h).add (hc_g.mul hc_h')).intervalIntegrable 0 1)
    have hadd := intervalIntegral.integral_add (μ := volume) (f := fun t => g' t * h t) (g := fun t => g t * h' t)
      ((hc_g'.mul hc_h).intervalIntegrable 0 1) ((hc_g.mul hc_h').intervalIntegrable 0 1)
    have hneg : ∫ t in (0 : ℝ)..1, g t * h' t =
        -(∫ t in (0 : ℝ)..1, ((1 - t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * h' t) := by
      have heq : (fun t : ℝ => g t * h' t) = fun t => -(((1 - t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * h' t) :=
        funext fun t => by dsimp [g]; ring
      rw [heq, intervalIntegral.integral_neg]
    have hbdry : g 1 * h 1 - g 0 * h 0 = dirPow (n + 1) f w z₀ / (Nat.factorial (n + 1) : ℝ) := by
      dsimp [g, h]
      simp only [sub_self, zero_pow (Nat.succ_ne_zero n), zero_div, neg_zero, zero_mul,
        sub_zero, one_pow, add_zero]
      ring
    have hftc' : (∫ y in (0 : ℝ)..1, g' y * h y + g y * h' y) = g 1 * h 1 - g 0 * h 0 := hftc
    change (∑ k ∈ Finset.range (n + 1), dirPow k f w z₀ / ↑k.factorial) +
        (∫ t in (0 : ℝ)..1, g' t * h t) =
      (∑ x ∈ Finset.range (n + 1), dirPow x f w z₀ / ↑x.factorial) +
        dirPow (n + 1) f w z₀ / ↑(n + 1).factorial +
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (n + 1) / ↑(n + 1).factorial * h' t
    linarith only [hftc', hadd, hneg, hbdry]

/-- Remainder bound: if `f` vanishes to order `≥ m`, then `|f(z₀ + w) - dirPow m f w z₀ / m!| ≤ K * ‖w‖^(m + 1)`. -/
lemma taylor_leading_bound (m : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (z₀ : ℂ) {R : ℝ} (_hR : 0 < R)
    (hvan : ∀ k < m, ∀ w : ℂ, dirPow k f w z₀ = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℂ, ‖w‖ ≤ R →
      |f (z₀ + w) - dirPow m f w z₀ / (Nat.factorial m : ℝ)| ≤ K * ‖w‖ ^ (m + 1) := by
  have hbd_each : ∀ j : ℕ, ∃ M ≥ 0, ∀ z ∈ Metric.closedBall z₀ R, |dxy j (m + 1 - j) f z| ≤ M := fun j => by
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn
      (contDiff_dxy j (m + 1 - j) hf).continuous.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun z hz =>
      (by simpa [Real.norm_eq_abs] using hM z hz : |dxy j (m + 1 - j) f z| ≤ M).trans (le_max_left _ _)⟩
  choose M hM_nn hM using hbd_each
  let C_sum : ℝ := ∑ j ∈ Finset.range (m + 2), (Nat.choose (m + 1) j : ℝ) * M j
  have hC_nn : 0 ≤ C_sum := Finset.sum_nonneg fun j _ => by positivity [hM_nn j]
  refine ⟨C_sum / (Nat.factorial m : ℝ), by positivity, fun w hw => ?_⟩
  rw [taylor_2d_exact m hf z₀ w, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun k hk => by rw [hvan k (Finset.mem_range.mp hk) w, zero_div]), zero_add, add_sub_cancel_left]
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |((1 - t) ^ m / (Nat.factorial m : ℝ)) * dirPow (m + 1) f w (z₀ + (t : ℂ) * w)| ≤
      (C_sum / (Nat.factorial m : ℝ)) * ‖w‖ ^ (m + 1) := fun t ht => by
    have hmem : z₀ + (t : ℂ) * w ∈ Metric.closedBall z₀ R := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans hw
    have hdp : |dirPow (m + 1) f w (z₀ + (t : ℂ) * w)| ≤ C_sum * ‖w‖ ^ (m + 1) := by
      dsimp [dirPow, C_sum]; rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hjm : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow]
      have hwr : |w.re| ^ j ≤ ‖w‖ ^ j := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm w) j
      have hwi : |w.im| ^ (m + 1 - j) ≤ ‖w‖ ^ (m + 1 - j) := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm w) _
      have hpow : ‖w‖ ^ j * ‖w‖ ^ (m + 1 - j) = ‖w‖ ^ (m + 1) := by rw [← pow_add, Nat.add_sub_cancel' hjm]
      have h1 : (Nat.choose (m + 1) j : ℝ) * |w.re| ^ j ≤ (Nat.choose (m + 1) j : ℝ) * ‖w‖ ^ j :=
        mul_le_mul_of_nonneg_left hwr (Nat.cast_nonneg _)
      have h2 := mul_le_mul h1 hwi (pow_nonneg (abs_nonneg _) _) (by positivity)
      calc _ ≤ (Nat.choose (m + 1) j : ℝ) * ‖w‖ ^ j * ‖w‖ ^ (m + 1 - j) * M j :=
            mul_le_mul h2 (hM j _ hmem) (abs_nonneg _) (by positivity)
        _ = (Nat.choose (m + 1) j : ℝ) * M j * (‖w‖ ^ j * ‖w‖ ^ (m + 1 - j)) := by ring
        _ = (Nat.choose (m + 1) j : ℝ) * M j * ‖w‖ ^ (m + 1) := by rw [hpow]
    have ht_le : (1 - t) ^ m ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
    rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg (by linarith [ht.2]) m) (Nat.cast_nonneg _))]
    calc _ ≤ (1 / (Nat.factorial m : ℝ)) * (C_sum * ‖w‖ ^ (m + 1)) :=
          mul_le_mul (div_le_div_of_nonneg_right ht_le (Nat.cast_nonneg _)) hdp (abs_nonneg _) (by positivity)
      _ = (C_sum / (Nat.factorial m : ℝ)) * ‖w‖ ^ (m + 1) := by ring
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun t : ℝ => ((1 - t) ^ m / (Nat.factorial m : ℝ)) * dirPow (m + 1) f w (z₀ + (t : ℂ) * w)) zero_le_one
  have hc : Continuous (fun t : ℝ => ((1 - t) ^ m / (Nat.factorial m : ℝ)) * dirPow (m + 1) f w (z₀ + (t : ℂ) * w)) :=
    (((continuous_const.sub continuous_id).pow m).div_const _).mul
      ((contDiff_dirPow (m + 1) hf w).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
  have h2 := intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
    (hc.abs.intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h2
  exact h1.trans h2

/-- If `dirPow k f w z₀ = 0` for all `k < m` and all `w`, then `f(z₀ + w) = O(‖w‖^m)` on `‖w‖ ≤ R`. -/
lemma taylor_big_O (m : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (z₀ : ℂ) {R : ℝ} (hR : 0 < R)
    (hvan : ∀ k < m, ∀ w : ℂ, dirPow k f w z₀ = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℂ, ‖w‖ ≤ R → |f (z₀ + w)| ≤ K * ‖w‖ ^ m := by
  cases m with
  | zero =>
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hf.continuous.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun w hw => by
      simp only [pow_zero, mul_one]
      exact (by simpa [Real.norm_eq_abs] using hM (z₀ + w) (by rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]) :
        |f (z₀ + w)| ≤ M).trans (le_max_left _ _)⟩
  | succ m =>
    obtain ⟨K₁, hK₁, h1⟩ := taylor_leading_bound (m + 1) hf z₀ hR hvan
    let C_s : ℝ := ∑ j ∈ Finset.range (m + 2), (Nat.choose (m + 1) j : ℝ) * |dxy j (m + 1 - j) f z₀|
    have hK₂ : ∀ w : ℂ, |dirPow (m + 1) f w z₀ / (Nat.factorial (m + 1) : ℝ)| ≤
        (C_s / (Nat.factorial (m + 1) : ℝ)) * ‖w‖ ^ (m + 1) := fun w => by
      rw [abs_div, abs_of_nonneg (a := (Nat.factorial (m + 1) : ℝ)) (Nat.cast_nonneg _), div_mul_eq_mul_div,
          div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      dsimp [dirPow, C_s]; rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hjm : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow]
      have hwr : |w.re| ^ j ≤ ‖w‖ ^ j := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm w) j
      have hwi : |w.im| ^ (m + 1 - j) ≤ ‖w‖ ^ (m + 1 - j) := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm w) _
      have hpow : ‖w‖ ^ j * ‖w‖ ^ (m + 1 - j) = ‖w‖ ^ (m + 1) := by rw [← pow_add, Nat.add_sub_cancel' hjm]
      have ha := mul_le_mul_of_nonneg_left hwr (Nat.cast_nonneg (Nat.choose (m + 1) j))
      calc _ ≤ (Nat.choose (m + 1) j : ℝ) * ‖w‖ ^ j * ‖w‖ ^ (m + 1 - j) * |dxy j (m + 1 - j) f z₀| :=
            mul_le_mul_of_nonneg_right (mul_le_mul ha hwi (pow_nonneg (abs_nonneg _) _) (by positivity)) (abs_nonneg _)
        _ = (Nat.choose (m + 1) j : ℝ) * |dxy j (m + 1 - j) f z₀| * ‖w‖ ^ (m + 1) := by rw [← hpow]; ring
    refine ⟨K₁ * R + C_s / (Nat.factorial (m + 1) : ℝ), by positivity, fun w hw => ?_⟩
    have htri : |f (z₀ + w)| ≤ |f (z₀ + w) - dirPow (m + 1) f w z₀ / (Nat.factorial (m + 1) : ℝ)| +
        |dirPow (m + 1) f w z₀ / (Nat.factorial (m + 1) : ℝ)| := by
      simpa using abs_add_le (f (z₀ + w) - dirPow (m + 1) f w z₀ / (Nat.factorial (m + 1) : ℝ))
        (dirPow (m + 1) f w z₀ / (Nat.factorial (m + 1) : ℝ))
    have hpow : ‖w‖ ^ (m + 2) ≤ R * ‖w‖ ^ (m + 1) := by
      rw [show m + 2 = 1 + (m + 1) by omega, pow_add, pow_one]
      exact mul_le_mul_of_nonneg_right hw (pow_nonneg (norm_nonneg w) _)
    calc _ ≤ K₁ * ‖w‖ ^ (m + 2) + (C_s / (Nat.factorial (m + 1) : ℝ)) * ‖w‖ ^ (m + 1) :=
          htri.trans (add_le_add (h1 w hw) (hK₂ w))
      _ ≤ K₁ * (R * ‖w‖ ^ (m + 1)) + (C_s / (Nat.factorial (m + 1) : ℝ)) * ‖w‖ ^ (m + 1) := by
          linarith only [mul_le_mul_of_nonneg_left hpow hK₁]
      _ = _ := by ring

lemma dirPow_van_dx {m : ℕ} {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) {z₀ : ℂ}
    (hvan : ∀ i j : ℕ, i + j < m → dxy i j f z₀ = 0) :
    ∀ k < m - 1, ∀ w : ℂ, dirPow k (dx f) w z₀ = 0 := fun k hk w =>
  Finset.sum_eq_zero fun j hj => by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [dxy_dx_comm hf j (k - j), hvan (j + 1) (k - j) (by omega), mul_zero]

lemma dirPow_van_dy {m : ℕ} {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) {z₀ : ℂ}
    (hvan : ∀ i j : ℕ, i + j < m → dxy i j f z₀ = 0) :
    ∀ k < m - 1, ∀ w : ℂ, dirPow k (dy f) w z₀ = 0 := fun k hk w =>
  Finset.sum_eq_zero fun j hj => by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [dxy_dy_comm hf j (k - j), hvan j (k - j + 1) (by omega), mul_zero]

lemma dirPow_van_lap {m : ℕ} {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) {z₀ : ℂ}
    (hvan : ∀ i j : ℕ, i + j < m → dxy i j f z₀ = 0) :
    ∀ k < m - 2, ∀ w : ℂ, dirPow k (fun z => dx (dx f) z + dy (dy f) z) w z₀ = 0 := fun k hk w =>
  Finset.sum_eq_zero fun j hj => by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [congrFun (dxy_add (contDiff_dx (contDiff_dx hf)) (contDiff_dy (contDiff_dy hf)) j (k - j)) z₀,
        dxy_dx_comm (contDiff_dx hf), dxy_dx_comm hf, dxy_dy_comm (contDiff_dy hf), dxy_dy_comm hf,
        hvan (j + 2) (k - j) (by omega), hvan j (k - j + 2) (by omega), add_zero, mul_zero]

lemma dirPow_van_all {m : ℕ} {f : ℂ → ℝ} {z₀ : ℂ}
    (hvan : ∀ i j : ℕ, i + j < m → dxy i j f z₀ = 0) :
    ∀ k < m, ∀ w : ℂ, dirPow k f w z₀ = 0 := fun k hk w =>
  Finset.sum_eq_zero fun j hj => by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hvan j (k - j) (by omega), mul_zero]

/-! ### Harmonic homogeneous polynomial classification: `Δ p_m = 0 ⇒ p_m(w) = (c * w^m).re` -/

lemma harmonic_leading_complex {m : ℕ} {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) {z₀ : ℂ}
    (hvan : ∀ i j : ℕ, i + j < m → dxy i j f z₀ = 0)
    (hlap_O : ∃ K R : ℝ, 0 ≤ K ∧ 0 < R ∧ ∀ w : ℂ, ‖w‖ ≤ R →
      |dx (dx f) (z₀ + w) + dy (dy f) (z₀ + w)| ≤ K * ‖w‖ ^ (m - 1)) :
    ∃ c : ℂ, ∀ w : ℂ, dirPow m f w z₀ / (Nat.factorial m : ℝ) = (c * w ^ m).re := by
  have hpoly_zero : ∀ (d : ℕ) (a : ℕ → ℝ),
      (∀ x : ℝ, ∑ j ∈ Finset.range (d + 1), a j * x ^ j = 0) → ∀ j ≤ d, a j = 0 := by
    intro d a ha
    let P : Polynomial ℝ := ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (a j)
    have hP0 : P = 0 := Polynomial.funext fun x => by
      dsimp only [P]
      rw [show Polynomial.eval x (∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (a j)) =
            ∑ j ∈ Finset.range (d + 1), Polynomial.eval x (Polynomial.monomial j (a j)) from
            map_sum (Polynomial.evalRingHom x) _ _, Polynomial.eval_zero]
      exact (Finset.sum_congr rfl fun j _ => Polynomial.eval_monomial).trans (ha x)
    intro j hj
    have hc : P.coeff j = 0 := by rw [hP0, Polynomial.coeff_zero]
    rw [show P.coeff j = ∑ i ∈ Finset.range (d + 1), (Polynomial.monomial i (a i)).coeff j from
      map_sum (Polynomial.lcoeff ℝ j) _ _, Finset.sum_eq_single j] at hc
    · simpa [Polynomial.coeff_monomial] using hc
    · intro i _ hij; simp [Polynomial.coeff_monomial, hij]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  by_cases hm2 : m < 2
  · interval_cases m
    · exact ⟨(f z₀ : ℂ), fun w => by simp [dirPow, dxy]⟩
    · refine ⟨⟨dx f z₀, -dy f z₀⟩, fun w => ?_⟩
      simp [dirPow, Finset.sum_range_succ, dxy]; ring
  push Not at hm2
  obtain ⟨K_l, R, hKl, hR, hlo⟩ := hlap_O
  have hlap_cd : ContDiff ℝ smTop (fun z => dx (dx f) z + dy (dy f) z) :=
    (contDiff_dx (contDiff_dx hf)).add (contDiff_dy (contDiff_dy hf))
  obtain ⟨K_t, hKt, hlt⟩ := taylor_leading_bound (m - 2) hlap_cd z₀ hR (dirPow_van_lap hf hvan)
  have hdp_lap0_ne : ∀ w : ℂ, w ≠ 0 → dirPow (m - 2) (fun z => dx (dx f) z + dy (dy f) z) w z₀ = 0 := fun w hw0 => by
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hdiv0 : ∀ t : ℝ, 0 < t → t ≤ R / ‖w‖ →
        |dirPow (m - 2) (fun z => dx (dx f) z + dy (dy f) z) w z₀ / (Nat.factorial (m - 2) : ℝ)| ≤
        (K_l * ‖w‖ ^ (m - 1) + K_t * ‖w‖ ^ (m - 1)) * t := fun t ht htle => by
      have htw : ‖(t : ℂ) * w‖ ≤ R := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        calc t * ‖w‖ ≤ (R / ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right htle hwn.le
          _ = R := div_mul_cancel₀ _ hwn.ne'
      have h1 := hlo ((t : ℂ) * w) htw
      have h2 := hlt ((t : ℂ) * w) htw
      rw [dirPow_homog (m - 2) _ t w z₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_pow,
          show m - 2 + 1 = m - 1 by omega] at h2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_pow] at h1
      have htr := abs_sub_le (t ^ (m - 2) * dirPow (m - 2) (fun z => dx (dx f) z + dy (dy f) z) w z₀ / (Nat.factorial (m - 2) : ℝ))
        (dx (dx f) (z₀ + (t : ℂ) * w) + dy (dy f) (z₀ + (t : ℂ) * w)) 0
      have htri : |t ^ (m - 2) * dirPow (m - 2) (fun z => dx (dx f) z + dy (dy f) z) w z₀ / (Nat.factorial (m - 2) : ℝ)| ≤
          K_l * (t ^ (m - 1) * ‖w‖ ^ (m - 1)) + K_t * (t ^ (m - 1) * ‖w‖ ^ (m - 1)) := by
        rw [sub_zero, sub_zero, abs_sub_comm (t ^ (m - 2) * dirPow (m - 2) (fun z => dx (dx f) z + dy (dy f) z) w z₀ / (Nat.factorial (m - 2) : ℝ))] at htr
        linarith only [htr, h1, h2]
      rw [mul_div_assoc, abs_mul, abs_of_nonneg (pow_nonneg ht.le _)] at htri
      have heq_p : t ^ (m - 1) = t ^ (m - 2) * t := by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
      rw [heq_p] at htri
      have htp : 0 < t ^ (m - 2) := pow_pos ht _
      have hfac : t ^ (m - 2) * |dirPow (m - 2) (fun z => dx (dx f) z + dy (dy f) z) w z₀ / (Nat.factorial (m - 2) : ℝ)| ≤
          t ^ (m - 2) * ((K_l * ‖w‖ ^ (m - 1) + K_t * ‖w‖ ^ (m - 1)) * t) := by linarith only [htri]
      exact le_of_mul_le_mul_left hfac htp
    have hzero : |dirPow (m - 2) (fun z => dx (dx f) z + dy (dy f) z) w z₀ / (Nat.factorial (m - 2) : ℝ)| = 0 := by
      refine le_antisymm ?_ (abs_nonneg _)
      by_contra hpos; push Not at hpos
      let C0 : ℝ := K_l * ‖w‖ ^ (m - 1) + K_t * ‖w‖ ^ (m - 1) + 1
      have hC0 : 0 < C0 := by positivity
      let t := min (R / ‖w‖) (|dirPow (m - 2) (fun z => dx (dx f) z + dy (dy f) z) w z₀ / (Nat.factorial (m - 2) : ℝ)| / (2 * C0))
      have ht_pos : 0 < t := lt_min (div_pos hR hwn) (by positivity)
      have hbd := hdiv0 t ht_pos (min_le_left _ _)
      have htle := min_le_right (R / ‖w‖) (|dirPow (m - 2) (fun z => dx (dx f) z + dy (dy f) z) w z₀ / (Nat.factorial (m - 2) : ℝ)| / (2 * C0))
      have h1 := mul_le_mul_of_nonneg_right (show K_l * ‖w‖ ^ (m - 1) + K_t * ‖w‖ ^ (m - 1) ≤ C0 by dsimp [C0]; linarith only []) ht_pos.le
      have h2 : C0 * t ≤ |dirPow (m - 2) (fun z => dx (dx f) z + dy (dy f) z) w z₀ / (Nat.factorial (m - 2) : ℝ)| / 2 := by
        calc _ ≤ C0 * (_ / (2 * C0)) := mul_le_mul_of_nonneg_left htle hC0.le
          _ = _ := by field_simp [hC0.ne']
      linarith only [hbd, h1, h2, hpos]
    exact (div_eq_zero_iff.mp (abs_eq_zero.mp hzero)).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hrec : ∀ j ≤ m - 2, dxy (j + 2) (m - 2 - j) f z₀ = -dxy j (m - j) f z₀ := by
    have hsum0 : ∀ x : ℝ, ∑ j ∈ Finset.range (m - 2 + 1),
        ((Nat.choose (m - 2) j : ℝ) * (dxy (j + 2) (m - 2 - j) f z₀ + dxy j (m - j) f z₀)) * x ^ j = 0 := fun x => by
      have h := hdp_lap0_ne ⟨x, 1⟩ (fun he => by have := congrArg Complex.im he; norm_num at this)
      dsimp [dirPow] at h; rw [← h]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [congrFun (dxy_add (contDiff_dx (contDiff_dx hf)) (contDiff_dy (contDiff_dy hf)) j (m - 2 - j)) z₀,
          dxy_dx_comm (contDiff_dx hf), dxy_dx_comm hf, dxy_dy_comm (contDiff_dy hf), dxy_dy_comm hf,
          show m - 2 - j + 2 = m - j by omega]
      simp only [one_pow, mul_one]; ring
    intro j hj
    have hc := hpoly_zero (m - 2) _ hsum0 j hj
    have hch : (Nat.choose (m - 2) j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
    linarith only [(mul_eq_zero.mp hc).resolve_left hch]
  let c : ℂ := ⟨dxy m 0 f z₀ / (Nat.factorial m : ℝ), -(dxy (m - 1) 1 f z₀ / (Nat.factorial m : ℝ))⟩
  have hrec_I : ∀ q ≤ m, (c * Complex.I ^ q).re = dxy (m - q) q f z₀ / (Nat.factorial m : ℝ) := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro hqm
      match q with
      | 0 => simp [c]
      | 1 => simp [c]
      | q + 2 =>
        have hstep := hrec (m - (q + 2)) (by omega)
        rw [show m - (q + 2) + 2 = m - q by omega, show m - 2 - (m - (q + 2)) = q by omega] at hstep
        have hi := ih q (by omega) (by omega)
        rw [pow_add, Complex.I_sq, mul_neg_one, mul_neg, Complex.neg_re, hi, hstep,
            show m - (m - (q + 2)) = q + 2 by omega]; ring
  refine ⟨c, fun w => ?_⟩
  have hcw : c * w ^ m = ∑ j ∈ Finset.range (m + 1),
      ((Nat.choose m j : ℝ) * w.re ^ j * w.im ^ (m - j) : ℝ) • (c * Complex.I ^ (m - j)) := by
    have heq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [heq, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Complex.real_smul]; push_cast; ring
  have hre_sum : ∀ (S : Finset ℕ) (g : ℕ → ℂ), (∑ j ∈ S, g j).re = ∑ j ∈ S, (g j).re := fun S g => by
    induction S using Finset.induction with
    | empty => simp
    | @insert a S ha ih => simp [Finset.sum_insert ha, ih]
  rw [hcw, hre_sum, show dirPow m f w z₀ / (Nat.factorial m : ℝ) =
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * w.re ^ j * w.im ^ (m - j) *
        (dxy j (m - j) f z₀ / (Nat.factorial m : ℝ)) from by
    dsimp [dirPow]; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hrec_I (m - j) (by omega), show m - (m - j) = j by omega]

/-- Key trig sign-change lemma for ruling out `|C| = |D|` in `MK4`! -/
lemma trig_cross_sign_change {m p : ℕ} (hm : 1 ≤ m) (hmp : m < p) (φ₀ φ₁ : ℝ) :
    ∃ θ : ℝ, -(m : ℝ) * Real.cos (p * θ + φ₁) * Real.sin (m * θ + φ₀) +
      (p : ℝ) * Real.cos (m * θ + φ₀) * Real.sin (p * θ + φ₁) < 0 := by
  let W : ℝ → ℝ := fun θ => -(m : ℝ) * Real.cos (p * θ + φ₁) * Real.sin (m * θ + φ₀) +
    (p : ℝ) * Real.cos (m * θ + φ₀) * Real.sin (p * θ + φ₁)
  have hW_eq : ∀ θ : ℝ, W θ =
      ((p : ℝ) - (m : ℝ)) / 2 * Real.sin ((p + m : ℕ) * θ + (φ₁ + φ₀)) +
      ((p : ℝ) + (m : ℝ)) / 2 * Real.sin ((p - m : ℕ) * θ + (φ₁ - φ₀)) := fun θ => by
    dsimp [W]
    rw [show ((p + m : ℕ) : ℝ) * θ + (φ₁ + φ₀) = (p * θ + φ₁) + (m * θ + φ₀) by push_cast; ring,
        show ((p - m : ℕ) : ℝ) * θ + (φ₁ - φ₀) = (p * θ + φ₁) - (m * θ + φ₀) by
          rw [Nat.cast_sub hmp.le]; ring,
        Real.sin_add (p * θ + φ₁) (m * θ + φ₀), Real.sin_sub (p * θ + φ₁) (m * θ + φ₀)]
    ring
  have hsin_int : ∀ (k : ℕ) (α : ℝ), 0 < k → ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin (k * θ + α) = 0 :=
    fun k α hk => by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun s : ℝ => -Real.cos (k * s + α) / k) (Real.sin (k * θ + α)) θ := fun θ _ => by
        have h1 : HasDerivAt (fun s : ℝ => (k : ℝ) * s + α) k θ := by
          simpa using ((hasDerivAt_id θ).const_mul (k : ℝ)).add_const α
        exact (((Real.hasDerivAt_cos _).comp θ h1).neg.div_const k).congr_deriv (by field_simp [hk_ne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable _ _)]
      rw [show (k : ℝ) * (2 * Real.pi) + α = α + (k : ℕ) * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi]
      simp
  have hcos_int : ∀ (k : ℕ) (α : ℝ), 0 < k → ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (k * θ + α) = 0 :=
    fun k α hk => by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun s : ℝ => Real.sin (k * s + α) / k) (Real.cos (k * θ + α)) θ := fun θ _ => by
        have h1 : HasDerivAt (fun s : ℝ => (k : ℝ) * s + α) k θ := by
          simpa using ((hasDerivAt_id θ).const_mul (k : ℝ)).add_const α
        exact (((Real.hasDerivAt_sin _).comp θ h1).div_const k).congr_deriv (by field_simp [hk_ne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable _ _)]
      rw [show (k : ℝ) * (2 * Real.pi) + α = α + (k : ℕ) * (2 * Real.pi) by ring, Real.sin_add_nat_mul_two_pi]
      simp
  have hmean : ∫ θ in (0 : ℝ)..(2 * Real.pi), W θ = 0 := by
    have hs1 : Continuous (fun θ : ℝ => Real.sin ((p + m : ℕ) * θ + (φ₁ + φ₀))) :=
      Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const)
    have hs2 : Continuous (fun θ : ℝ => Real.sin ((p - m : ℕ) * θ + (φ₁ - φ₀))) :=
      Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const)
    rw [intervalIntegral.integral_congr (fun θ _ => hW_eq θ)]
    have hadd := intervalIntegral.integral_add (μ := volume)
      (f := fun θ : ℝ => ((p : ℝ) - m) / 2 * Real.sin ((p + m : ℕ) * θ + (φ₁ + φ₀)))
      (g := fun θ : ℝ => ((p : ℝ) + m) / 2 * Real.sin ((p - m : ℕ) * θ + (φ₁ - φ₀)))
      ((continuous_const (y := ((p : ℝ) - m) / 2) |>.mul hs1).intervalIntegrable (0 : ℝ) (2 * Real.pi))
      ((continuous_const (y := ((p : ℝ) + m) / 2) |>.mul hs2).intervalIntegrable (0 : ℝ) (2 * Real.pi))
    rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hsin_int (p + m) _ (by omega), hsin_int (p - m) _ (by omega)]
    ring
  have htest_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), W θ * Real.sin ((p - m : ℕ) * θ + (φ₁ - φ₀)) := by
    let α₁ : ℝ := φ₁ + φ₀; let α₂ : ℝ := φ₁ - φ₀
    have hpt : ∀ θ : ℝ, W θ * Real.sin ((p - m : ℕ) * θ + α₂) =
        ((p : ℝ) - m) / 4 * (Real.cos ((2 * m : ℕ) * θ + (α₁ - α₂)) - Real.cos ((2 * p : ℕ) * θ + (α₁ + α₂))) +
        ((p : ℝ) + m) / 4 * (1 - Real.cos ((2 * (p - m) : ℕ) * θ + (2 * α₂))) := fun θ => by
      rw [hW_eq θ]
      have h1 : Real.sin ((p + m : ℕ) * θ + α₁) * Real.sin ((p - m : ℕ) * θ + α₂) =
          (Real.cos ((2 * m : ℕ) * θ + (α₁ - α₂)) - Real.cos ((2 * p : ℕ) * θ + (α₁ + α₂))) / 2 := by
        let A : ℝ := ((p + m : ℕ) : ℝ) * θ + α₁
        let B : ℝ := ((p - m : ℕ) : ℝ) * θ + α₂
        have hAB : A - B = ((2 * m : ℕ) : ℝ) * θ + (α₁ - α₂) := by
          dsimp [A, B]; rw [Nat.cast_add, Nat.cast_sub hmp.le]; push_cast; ring
        have hApB : A + B = ((2 * p : ℕ) : ℝ) * θ + (α₁ + α₂) := by
          dsimp [A, B]; rw [Nat.cast_add, Nat.cast_sub hmp.le]; push_cast; ring
        rw [← hAB, ← hApB, Real.cos_sub A B, Real.cos_add A B]; ring
      have h2 : Real.sin ((p - m : ℕ) * θ + α₂) * Real.sin ((p - m : ℕ) * θ + α₂) =
          (1 - Real.cos ((2 * (p - m) : ℕ) * θ + 2 * α₂)) / 2 := by
        rw [show ((2 * (p - m) : ℕ) : ℝ) * θ + 2 * α₂ = 2 * (((p - m : ℕ) : ℝ) * θ + α₂) by push_cast; ring,
            Real.cos_two_mul']
        linarith only [Real.sin_sq_add_cos_sq ((p - m : ℕ) * θ + α₂)]
      calc _ = ((p : ℝ) - m) / 2 * (Real.sin ((p + m : ℕ) * θ + α₁) * Real.sin ((p - m : ℕ) * θ + α₂)) +
              ((p : ℝ) + m) / 2 * (Real.sin ((p - m : ℕ) * θ + α₂) * Real.sin ((p - m : ℕ) * θ + α₂)) := by ring
        _ = _ := by rw [h1, h2]; ring
    have hc1 : Continuous (fun θ : ℝ => Real.cos ((2 * m : ℕ) * θ + (α₁ - α₂))) :=
      Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)
    have hc2 : Continuous (fun θ : ℝ => Real.cos ((2 * p : ℕ) * θ + (α₁ + α₂))) :=
      Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)
    have hc3 : Continuous (fun θ : ℝ => Real.cos ((2 * (p - m) : ℕ) * θ + 2 * α₂)) :=
      Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)
    rw [intervalIntegral.integral_congr (fun θ _ => hpt θ)]
    have hadd := intervalIntegral.integral_add (μ := volume)
      (f := fun θ : ℝ => ((p : ℝ) - m) / 4 * (Real.cos ((2 * m : ℕ) * θ + (α₁ - α₂)) - Real.cos ((2 * p : ℕ) * θ + (α₁ + α₂))))
      (g := fun θ : ℝ => ((p : ℝ) + m) / 4 * (1 - Real.cos ((2 * (p - m) : ℕ) * θ + (2 * α₂))))
      ((continuous_const (y := ((p : ℝ) - m) / 4) |>.mul (hc1.sub hc2)).intervalIntegrable (0 : ℝ) (2 * Real.pi))
      ((continuous_const (y := ((p : ℝ) + m) / 4) |>.mul (continuous_const.sub hc3)).intervalIntegrable (0 : ℝ) (2 * Real.pi))
    rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume)) (hc3.intervalIntegrable _ _),
        hcos_int (2 * m) _ (by omega), hcos_int (2 * p) _ (by omega), hcos_int (2 * (p - m)) _ (by omega),
        intervalIntegral.integral_const, smul_eq_mul]
    have hpm : (0 : ℝ) < (p : ℝ) + m := by positivity
    nlinarith only [hpm, Real.pi_pos]
  by_contra hnn; push Not at hnn
  have hW_c : Continuous W := by dsimp [W]; fun_prop
  have h0 : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), W θ = 0 := fun θ hθ => by
    by_contra hne
    have hpos : 0 < W θ := lt_of_le_of_ne (hnn θ) (Ne.symm hne)
    obtain ⟨δ, hδ, hδb⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hW_c) θ
      (show θ ∈ {b : ℝ | 0 < W b} from hpos)
    let l := max 0 (θ - δ / 2); let r := min (2 * Real.pi) (θ + δ / 2)
    have hlr : l < r := lt_min (max_lt (by positivity) (by linarith only [hθ.2, hδ]))
      (max_lt (by linarith only [hθ.1, hδ]) (by linarith only [hδ]))
    obtain ⟨xm, hxm_m, hxm_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hlr.le) hW_c.continuousOn
    have hxm_pos : 0 < W xm := hδb (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith only [hxm_m.1, le_max_right 0 (θ - δ / 2), hδ],
             by linarith only [hxm_m.2, min_le_right (2 * Real.pi) (θ + δ / 2), hδ]⟩)
    have hge := intervalIntegral.integral_mono_on hlr.le (intervalIntegrable_const (μ := volume))
      (hW_c.intervalIntegrable l r) fun s hs => hxm_min hs
    rw [intervalIntegral.integral_const, smul_eq_mul] at hge
    have ha1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hW_c.intervalIntegrable 0 l) (hW_c.intervalIntegrable l r)
    have ha2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hW_c.intervalIntegrable 0 r) (hW_c.intervalIntegrable r (2 * Real.pi))
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..l, W s := intervalIntegral.integral_nonneg (le_max_left _ _) fun s _ => hnn s
    have h2 : 0 ≤ ∫ s in r..(2 * Real.pi), W s := intervalIntegral.integral_nonneg (min_le_left _ _) fun s _ => hnn s
    have hpos_m : 0 < (r - l) * W xm := mul_pos (by linarith only [hlr]) hxm_pos
    linarith only [hge, ha1, ha2, h1, h2, hmean, hpos_m]
  have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi), W θ * Real.sin ((p - m : ℕ) * θ + (φ₁ - φ₀)) = 0 := by
    have hc := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun θ => W θ * Real.sin ((p - m : ℕ) * θ + (φ₁ - φ₀))) (g := fun _ => (0 : ℝ)) fun θ hθ => by
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
        dsimp only; rw [h0 θ hθ, zero_mul]
    rw [hc, intervalIntegral.integral_zero]
  linarith only [htest_pos, hzero]

end StrictPos
end GeoFreeBdy
