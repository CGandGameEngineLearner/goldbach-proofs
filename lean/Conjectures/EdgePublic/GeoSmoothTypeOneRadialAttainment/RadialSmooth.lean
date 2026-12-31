import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.SmoothTrunc
import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.RadialRelaxed

/-!
  Real-analytic Gaussian smoothing of a compactly-supported `C^1` radial profile `(f, a)`
  on `[r₀, r₁]` (V01/paper.md section JT3):
  Given `0 < ell < 1`, `n : ℕ` (`n > 0`), `0 < r₀ < r₁`, and `C^1` `(f, a)` with
  `f r₀ = 0, f r₁ = 1, a r₀ = 0, a r₁ = n`, `0 ≤ f ≤ 1`, `0 ≤ a ≤ n`, proves:
    `radInf ell (n : ℤ) ≤ Real.pi * (radEnergy ell (n : ℝ) r₀ r₁ vc uc + ell * r₀ ^ 2 / 8)`.
  Uses `gaussConv_contDiff_top` on `q₀(r^2)` and `p₀(r^2)` multiplied by the exact
  analytic factor `r^n (1 + r^2)^{-n/2}` / `r^2 (1 + r^2)^{-1}`, so every `U_ε`
  satisfies `ok U_ε ∧ radial n U_ε`, super-exponential decay to `stdWitness`,
  and `deg U_ε = n` via `smooth_trunc_green_disc`.
-/

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical ENNReal

/-! ### 1. Exact formula for a smooth radial field's energy density and norm -/

private lemma contDiff_top_rpow_one_add_sq' (α : ℝ) :
    ContDiff ℝ ⊤ (fun r : ℝ => (1 + r ^ 2) ^ α) := by
  rw [contDiff_iff_contDiffAt]; intro r
  exact (Real.contDiffAt_rpow_const_of_ne (by positivity : (1 + r ^ 2 : ℝ) ≠ 0)).comp r
    (contDiff_const.add (contDiff_id.pow 2)).contDiffAt

private lemma contDiff_top_rpow_one_add_norm_sq' (α : ℝ) :
    ContDiff ℝ ⊤ (fun z : ℂ => (1 + ‖z‖ ^ 2) ^ α) := by
  have heq : (fun z : ℂ => 1 + ‖z‖ ^ 2) = fun z : ℂ => 1 + z.re ^ 2 + z.im ^ 2 := by
    funext z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [contDiff_iff_contDiffAt]; intro z
  have hp : ContDiffAt ℝ ⊤ (fun w : ℂ => 1 + ‖w‖ ^ 2) z := by
    rw [heq]; exact ((contDiff_const.add (Complex.reCLM.contDiff.pow 2)).add (Complex.imCLM.contDiff.pow 2)).contDiffAt
  exact (Real.contDiffAt_rpow_const_of_ne (by positivity : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0)).comp z hp

/-- Construct a real-analytic radial field of degree `k` from real-analytic `q, p : ℝ → ℝ`:
    `U.1 z = z^k (1 + ‖z‖^2)^{-k/2} (1 + q ‖z‖^2)`,
    `A(z) = (1 + ‖z‖^2)^{-1} (k + p ‖z‖^2) (-y, x)`. -/
def radFieldOf (k : ℕ) (q p : ℝ → ℝ) : Field :=
  (fun z => z ^ k * (((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2) * (1 + q (‖z‖ ^ 2)) : ℝ) : ℂ),
   fun z => -z.im * ((k : ℝ) + p (‖z‖ ^ 2)) / (1 + ‖z‖ ^ 2),
   fun z => z.re * ((k : ℝ) + p (‖z‖ ^ 2)) / (1 + ‖z‖ ^ 2))

lemma radFieldOf_ok (k : ℕ) {q p : ℝ → ℝ} (hq : ContDiff ℝ ⊤ q) (hp : ContDiff ℝ ⊤ p) :
    ok (radFieldOf k q p) := by
  have hns : ContDiff ℝ ⊤ (fun z : ℂ => ‖z‖ ^ 2) := by
    have heq : (fun z : ℂ => ‖z‖ ^ 2) = fun z => z.re ^ 2 + z.im ^ 2 := by
      funext z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq]; exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  have h1ns : ContDiff ℝ ⊤ (fun z : ℂ => 1 + ‖z‖ ^ 2) := contDiff_const.add hns
  have hpos : ∀ z : ℂ, (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := fun z => by positivity
  refine ⟨?_, ?_, ?_⟩
  · exact (contDiff_id.pow k).mul (Complex.ofRealCLM.contDiff.comp
      ((contDiff_top_rpow_one_add_norm_sq' (-(k : ℝ) / 2)).mul (contDiff_const.add (hq.comp hns))))
  · exact (Complex.imCLM.contDiff.neg.mul (contDiff_const.add (hp.comp hns))).div h1ns hpos
  · exact (Complex.reCLM.contDiff.mul (contDiff_const.add (hp.comp hns))).div h1ns hpos

lemma radFieldOf_radial (k : ℕ) {q p : ℝ → ℝ} (hq : ContDiff ℝ ⊤ q) (hp : ContDiff ℝ ⊤ p) :
    radial (k : ℤ) (radFieldOf k q p) := by
  let f : ℝ → ℝ := fun r => r ^ k * (1 + r ^ 2) ^ (-(k : ℝ) / 2) * (1 + q (r ^ 2))
  let a : ℝ → ℝ := fun r => r ^ 2 * ((k : ℝ) + p (r ^ 2)) / (1 + r ^ 2)
  refine ⟨f, a, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_id.pow k).mul (contDiff_top_rpow_one_add_sq' (-(k : ℝ) / 2))).mul
      (contDiff_const.add (hq.comp (contDiff_id.pow 2)))
  · exact ((contDiff_id.pow 2).mul (contDiff_const.add (hp.comp (contDiff_id.pow 2)))).div
      (contDiff_const.add (contDiff_id.pow 2)) (fun r => by positivity)
  · intro z
    dsimp only [radFieldOf, f]
    have hz : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
      simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I z).symm
    conv_lhs => arg 1; rw [hz, mul_pow, ← Complex.exp_nat_mul]
    push_cast; ring_nf
  · intro z hz
    have hnr : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    dsimp only [radFieldOf, a]; constructor <;> field_simp [hnr]

/-- Exact polar energy density of `radFieldOf k q p` at radius `r > 0`:
    `dens ell (radFieldOf k q p) (r e^{iθ}) = radDens ell k r (f r) (f' r) (a r) (a' r) / (2 * r)`. -/
lemma radFieldOf_dens_eq {ell : ℝ} {k : ℕ} (hk : 0 < k) {q p : ℝ → ℝ}
    (hq : ContDiff ℝ ⊤ q) (hp : ContDiff ℝ ⊤ p) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    let f : ℝ → ℝ := fun t => t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2) * (1 + q (t ^ 2))
    let a : ℝ → ℝ := fun t => t ^ 2 * ((k : ℝ) + p (t ^ 2)) / (1 + t ^ 2)
    r * dens ell (radFieldOf k q p) ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      radDens ell (k : ℝ) r (f r) (deriv f r) (a r) (deriv a r) / 2 := by
  intro f a
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hnz : ‖z‖ = r := by
    simp [z, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
  have hzr : z.re = r * Real.cos θ := by
    dsimp [z]; rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, Complex.mul_re]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hzi : z.im = r * Real.sin θ := by
    dsimp [z]; rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, Complex.mul_im]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  set U := radFieldOf k q p
  have hok := radFieldOf_ok k hq hp
  -- Radial derivative of `f` and `a` at `r`
  have hf_at : HasDerivAt f (deriv f r) r :=
    (((contDiff_id.pow k).mul (contDiff_top_rpow_one_add_sq' (-(k : ℝ) / 2))).mul
      (contDiff_const.add (hq.comp (contDiff_id.pow 2))) |>.differentiable (by simp) r).hasDerivAt
  have ha_at : HasDerivAt a (deriv a r) r :=
    (((contDiff_id.pow 2).mul (contDiff_const.add (hp.comp (contDiff_id.pow 2)))).div
      (contDiff_const.add (contDiff_id.pow 2)) (fun t => by positivity) |>.differentiable (by simp) r).hasDerivAt
  -- Compute `magB U z = deriv a r / r`!
  have hmagB : magB U z = deriv a r / r := by
    let α : ℝ → ℝ := fun s => ((k : ℝ) + p s) / (1 + s)
    have ha_eq : a = fun t => t ^ 2 * α (t ^ 2) := funext fun t => by dsimp [a, α]; ring
    have hα_at : HasDerivAt α (deriv α (r ^ 2)) (r ^ 2) := by
      have : DifferentiableAt ℝ α (r ^ 2) :=
        ((hp.differentiable (by simp) (r ^ 2)).const_add (k : ℝ)).div
          ((differentiableAt_id).const_add 1) (by positivity)
      exact this.hasDerivAt
    have hda_eq : deriv a r = 2 * r * α (r ^ 2) + 2 * r ^ 3 * deriv α (r ^ 2) := by
      have hsq_d : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      have hd := (hsq_d.mul (hα_at.comp r hsq_d)).congr_deriv (show (2 * r) * α (r ^ 2) + r ^ 2 * (deriv α (r ^ 2) * (2 * r)) =
        2 * r * α (r ^ 2) + 2 * r ^ 3 * deriv α (r ^ 2) by ring)
      rw [ha_eq]; exact hd.deriv
    have hns_z : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
      have h := Complex.normSq_apply z
      rw [← Complex.sq_norm, hnz] at h; rw [sq, sq]; exact h.symm
    have hdx_r : dx U.2.2 z = α (r ^ 2) + 2 * z.re ^ 2 * deriv α (r ^ 2) := by
      unfold dx; have heq : (fun t : ℝ => U.2.2 (z + (t : ℂ))) = fun t => (z.re + t) * α ((z.re + t) ^ 2 + z.im ^ 2) :=
        funext fun t => by dsimp [U, radFieldOf, α]; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]; ring
      rw [heq]
      have h1 : HasDerivAt (fun t : ℝ => z.re + t) 1 0 := (hasDerivAt_id 0).const_add z.re
      have h2 : HasDerivAt (fun t : ℝ => (z.re + t) ^ 2 + z.im ^ 2) (2 * z.re) 0 := by
        have hm := (h1.mul h1).congr_deriv (show 1 * (z.re + 0) + (z.re + 0) * 1 = 2 * z.re by ring)
        exact ((hm.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [Pi.mul_apply, sq])).add_const (z.im ^ 2))
      have hα_z : HasDerivAt α (deriv α (r ^ 2)) (z.re ^ 2 + z.im ^ 2) := by rwa [hns_z]
      have h2' : HasDerivAt (fun t : ℝ => (z.re + t) ^ 2 + z.im ^ 2) (2 * z.re) 0 := h2
      have hcomp := HasDerivAt.comp (0 : ℝ) (by simpa only [add_zero] using hα_z) h2'
      have hd : HasDerivAt (fun t : ℝ => (z.re + t) * α ((z.re + t) ^ 2 + z.im ^ 2)) _ 0 := h1.mul hcomp
      rw [hd.deriv]; simp only [add_zero, hns_z]; ring
    have hdy_r : dy U.2.1 z = -(α (r ^ 2) + 2 * z.im ^ 2 * deriv α (r ^ 2)) := by
      unfold dy; have heq : (fun t : ℝ => U.2.1 (z + Complex.I * (t : ℂ))) = fun t => -(z.im + t) * α (z.re ^ 2 + (z.im + t) ^ 2) :=
        funext fun t => by dsimp [U, radFieldOf, α]; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]; ring
      rw [heq]
      have h1 : HasDerivAt (fun t : ℝ => z.im + t) 1 0 := (hasDerivAt_id 0).const_add z.im
      have h2 : HasDerivAt (fun t : ℝ => z.re ^ 2 + (z.im + t) ^ 2) (2 * z.im) 0 := by
        have hm := (h1.mul h1).congr_deriv (show 1 * (z.im + 0) + (z.im + 0) * 1 = 2 * z.im by ring)
        exact ((hm.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [Pi.mul_apply, sq])).const_add (z.re ^ 2))
      have hα_z : HasDerivAt α (deriv α (r ^ 2)) (z.re ^ 2 + z.im ^ 2) := by rwa [hns_z]
      have hcomp := HasDerivAt.comp (0 : ℝ) (by simpa only [add_zero] using hα_z) h2
      have hd : HasDerivAt (fun t : ℝ => -(z.im + t) * α (z.re ^ 2 + (z.im + t) ^ 2)) _ 0 := h1.neg.mul hcomp
      rw [hd.deriv]; simp only [Pi.neg_apply, add_zero, hns_z]; ring
    unfold magB; rw [hdx_r, hdy_r, hda_eq]
    field_simp [hr.ne']; linear_combination 2 * deriv α (r ^ 2) * hns_z
  -- Compute `‖covX U z‖^2 + ‖covY U z‖^2 = (deriv f r)^2 + ((k - a r) * f r / r)^2`!
  have hcov_sum : ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 =
      deriv f r ^ 2 + ((k : ℝ) - a r) ^ 2 * f r ^ 2 / r ^ 2 := by
    let ψ : ℝ → ℝ := fun t => f t * t⁻¹ ^ k
    -- Actually write `U.1 w = w^k * β (‖w‖^2)` where `β s = (1 + s)^{-k/2} * (1 + q s)`!
    let β : ℝ → ℝ := fun s => (1 + s) ^ (-(k : ℝ) / 2) * (1 + q s)
    have hβ_at : HasDerivAt β (deriv β (r ^ 2)) (r ^ 2) := by
      have hd1 : DifferentiableAt ℝ (fun s : ℝ => (1 + s) ^ (-(k : ℝ) / 2)) (r ^ 2) :=
        (((Real.contDiffAt_rpow_const_of_ne (n := (1 : ℕ)) (by positivity : (1 + r ^ 2 : ℝ) ≠ 0)).comp (r ^ 2)
          ((contDiff_const.add contDiff_id).contDiffAt)).differentiableAt one_ne_zero)
      exact (hd1.mul ((hq.differentiable (by decide) (r ^ 2)).const_add 1)).hasDerivAt
    have hf_eq : f = fun t => t ^ k * β (t ^ 2) := funext fun t => by dsimp [f, β]; ring
    have hdf_eq : deriv f r = (k : ℝ) * r ^ (k - 1) * β (r ^ 2) + 2 * r ^ (k + 1) * deriv β (r ^ 2) := by
      have hp1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * r ^ (k - 1)) r := by simpa using hasDerivAt_pow k r
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      have hcomp : HasDerivAt (β ∘ fun t : ℝ => t ^ 2) (deriv β (r ^ 2) * (2 * r)) r := hβ_at.comp r hsq
      have hd : HasDerivAt (fun t : ℝ => t ^ k * β (t ^ 2))
          ((k : ℝ) * r ^ (k - 1) * β (r ^ 2) + r ^ k * (deriv β (r ^ 2) * (2 * r))) r := hp1.mul hcomp
      have hder : HasDerivAt (fun t : ℝ => t ^ k * β (t ^ 2))
          ((k : ℝ) * r ^ (k - 1) * β (r ^ 2) + 2 * r ^ (k + 1) * deriv β (r ^ 2)) r :=
        hd.congr_deriv (by
          have hpow : r ^ k * r = r ^ (k + 1) := (pow_succ r k).symm
          linear_combination 2 * deriv β (r ^ 2) * hpow)
      rw [hf_eq]; exact hder.deriv
    have hns_eq : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
      have h := Complex.normSq_apply z
      rw [← Complex.sq_norm, hnz] at h; rw [sq, sq]; exact h.symm
    have hcov_pt : ∀ (d : ℂ) (a_d : ℝ) (hd_re : ∀ t : ℝ, (z + d * (t : ℂ)).re = z.re + d.re * t)
        (hd_im : ∀ t : ℝ, (z + d * (t : ℂ)).im = z.im + d.im * t),
        deriv (fun t : ℝ => U.1 (z + d * (t : ℂ))) 0 - Complex.I * (a_d : ℂ) * U.1 z =
        ((k : ℂ) * z ^ (k - 1) * d * (β (r ^ 2) : ℂ) +
          z ^ k * ((2 * (z.re * d.re + z.im * d.im) * deriv β (r ^ 2) : ℝ) : ℂ) -
          Complex.I * (a_d : ℂ) * z ^ k * (β (r ^ 2) : ℂ)) := by
      intro d a_d hd_re hd_im
      have h1 : HasDerivAt (fun t : ℝ => z + d * (t : ℂ)) d 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul d).const_add z
      have hpow : ∀ m : ℕ, HasDerivAt (fun t : ℝ => (z + d * (t : ℂ)) ^ m) ((m : ℂ) * z ^ (m - 1) * d) 0 := by
        intro m; induction m with
        | zero => simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
        | succ m ih =>
          rw [show (fun t : ℝ => (z + d * (t : ℂ)) ^ (m + 1)) = fun t : ℝ => (z + d * (t : ℂ)) ^ m * (z + d * (t : ℂ)) from funext fun _ => pow_succ _ m]
          refine (ih.mul h1).congr_deriv ?_
          simp only [Complex.ofReal_zero, mul_zero, add_zero, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          cases m with | zero => simp | succ m' => rw [Nat.add_sub_cancel, pow_succ]; ring
      have hns_t : HasDerivAt (fun t : ℝ => ‖z + d * (t : ℂ)‖ ^ 2) (2 * (z.re * d.re + z.im * d.im)) 0 := by
        rw [show (fun t : ℝ => ‖z + d * (t : ℂ)‖ ^ 2) = fun t => (z.re + d.re * t) ^ 2 + (z.im + d.im * t) ^ 2 from
          funext fun t => by rw [Complex.sq_norm, Complex.normSq_apply, hd_re, hd_im]; ring]
        have ha1 : HasDerivAt (fun t : ℝ => z.re + d.re * t) d.re 0 := by simpa using ((hasDerivAt_id 0).const_mul d.re).const_add z.re
        have hb1 : HasDerivAt (fun t : ℝ => z.im + d.im * t) d.im 0 := by simpa using ((hasDerivAt_id 0).const_mul d.im).const_add z.im
        have ha2 := (ha1.mul ha1).congr_deriv (show d.re * (z.re + d.re * 0) + (z.re + d.re * 0) * d.re = 2 * z.re * d.re by ring)
        have hb2 := (hb1.mul hb1).congr_deriv (show d.im * (z.im + d.im * 0) + (z.im + d.im * 0) * d.im = 2 * z.im * d.im by ring)
        exact ((ha2.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [Pi.mul_apply, sq])).add
          (hb2.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [Pi.mul_apply, sq]))).congr_deriv (by ring)
      have hβ_t : HasDerivAt (fun t : ℝ => (β (‖z + d * (t : ℂ)‖ ^ 2) : ℂ))
          ((2 * (z.re * d.re + z.im * d.im) * deriv β (r ^ 2) : ℝ) : ℂ) 0 := by
        have hβ_z : HasDerivAt β (deriv β (r ^ 2)) (‖z + d * ((0 : ℝ) : ℂ)‖ ^ 2) := by
          rw [Complex.ofReal_zero, mul_zero, add_zero, hnz]; exact hβ_at
        have h1 : HasDerivAt (β ∘ fun t : ℝ => ‖z + d * (t : ℂ)‖ ^ 2)
            (deriv β (r ^ 2) * (2 * (z.re * d.re + z.im * d.im))) 0 :=
          HasDerivAt.comp (0 : ℝ) hβ_z hns_t
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).congr_deriv (by
          change ((deriv β (r ^ 2) * (2 * (z.re * d.re + z.im * d.im)) : ℝ) : ℂ) = _
          rw [mul_comm])
      have hfeq : (fun t : ℝ => U.1 (z + d * (t : ℂ))) = fun t : ℝ => (z + d * (t : ℂ)) ^ k * (β (‖z + d * (t : ℂ)‖ ^ 2) : ℂ) := rfl
      have hmul : HasDerivAt (fun t : ℝ => (z + d * (t : ℂ)) ^ k * (β (‖z + d * (t : ℂ)‖ ^ 2) : ℂ))
          (((k : ℂ) * z ^ (k - 1) * d) * (β (‖z + d * ((0 : ℝ) : ℂ)‖ ^ 2) : ℂ) +
            (z + d * ((0 : ℝ) : ℂ)) ^ k * ((2 * (z.re * d.re + z.im * d.im) * deriv β (r ^ 2) : ℝ) : ℂ)) 0 :=
        (hpow k).mul hβ_t
      rw [hfeq, hmul.deriv]
      have hUz : U.1 z = z ^ k * (β (r ^ 2) : ℂ) := by dsimp only [U, radFieldOf, β]; rw [hnz]
      simp only [Complex.ofReal_zero, mul_zero, add_zero, hnz, hUz]; ring
    have hcx_val : covX U z = (k : ℂ) * z ^ (k - 1) * (β (r ^ 2) : ℂ) +
        z ^ k * ((2 * z.re * deriv β (r ^ 2) : ℝ) : ℂ) - Complex.I * (U.2.1 z : ℂ) * z ^ k * (β (r ^ 2) : ℂ) := by
      have h := hcov_pt 1 (U.2.1 z) (fun t => by simp) (fun t => by simp)
      unfold covX
      rw [show (fun t : ℝ => U.1 (z + (t : ℂ))) = fun t : ℝ => U.1 (z + 1 * (t : ℂ)) from funext fun t => by rw [one_mul], h]
      simp only [mul_one, Complex.one_re, Complex.one_im, mul_zero, add_zero]
    have hcy_val : covY U z = (k : ℂ) * z ^ (k - 1) * Complex.I * (β (r ^ 2) : ℂ) +
        z ^ k * ((2 * z.im * deriv β (r ^ 2) : ℝ) : ℂ) - Complex.I * (U.2.2 z : ℂ) * z ^ k * (β (r ^ 2) : ℂ) := by
      have h := hcov_pt Complex.I (U.2.2 z) (fun t => by simp) (fun t => by simp)
      unfold covY
      rw [h]
      simp only [Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
    -- Rotate by `e^{-i k θ}`: `D_r + i D_θ`!
    set w : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hzw : z = (r : ℂ) * w := rfl
    have hwk_norm : ‖w ^ k‖ = 1 := by
      rw [norm_pow]
      change ‖Complex.exp (Complex.I * (θ : ℂ))‖ ^ k = 1
      rw [mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_pow]
    have hAx : U.2.1 z = -a r * Real.sin θ / r := by
      dsimp [U, radFieldOf, a]; rw [hnz, hzi]; field_simp [hr.ne']
    have hAy : U.2.2 z = a r * Real.cos θ / r := by
      dsimp [U, radFieldOf, a]; rw [hnz, hzr]; field_simp [hr.ne']
    have hrot_r : (Real.cos θ : ℂ) * covX U z + (Real.sin θ : ℂ) * covY U z = ((deriv f r : ℝ) : ℂ) * w ^ k := by
      rw [hcx_val, hcy_val, hAx, hAy, hzr, hzi, hzw, hdf_eq]
      have hw_eq : w = Complex.cos (θ : ℂ) + Complex.I * Complex.sin (θ : ℂ) := by
        dsimp [w]; rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]; ring
      have hz_pow : ((r : ℂ) * w) ^ k = ((r : ℂ) * w) ^ (k - 1) * ((r : ℂ) * w) := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      have hwk_pow : w ^ k = w ^ (k - 1) * w := by rw [← pow_succ, Nat.sub_add_cancel hk]
      have hr_pow : (r : ℂ) ^ k = (r : ℂ) ^ (k - 1) * (r : ℂ) := by rw [← pow_succ, Nat.sub_add_cancel hk]
      have hr_pow2 : (r : ℂ) ^ (k + 1) = (r : ℂ) ^ (k - 1) * (r : ℂ) ^ 2 := by
        rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
      rw [hz_pow, mul_pow, hwk_pow]
      generalize w ^ (k - 1) = W
      push_cast; rw [hr_pow2, hw_eq]
      field_simp [hr.ne']
      have hcs : Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
      linear_combination (2 * (r : ℂ) ^ 2 * ((deriv β (r ^ 2) : ℝ) : ℂ) * W * (Complex.cos (θ : ℂ) + Complex.I * Complex.sin (θ : ℂ))) * hcs
    have hrot_θ : -(Real.sin θ : ℂ) * covX U z + (Real.cos θ : ℂ) * covY U z =
        Complex.I * ((((k : ℝ) - a r) * f r / r : ℝ) : ℂ) * w ^ k := by
      rw [hcx_val, hcy_val, hAx, hAy, hzr, hzi, hzw, hf_eq]
      have hw_eq : w = Complex.cos (θ : ℂ) + Complex.I * Complex.sin (θ : ℂ) := by
        dsimp [w]; rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]; ring
      have hz_pow : ((r : ℂ) * w) ^ k = ((r : ℂ) * w) ^ (k - 1) * ((r : ℂ) * w) := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      have hwk_pow : w ^ k = w ^ (k - 1) * w := by rw [← pow_succ, Nat.sub_add_cancel hk]
      have hr_pow : (r : ℂ) ^ k = (r : ℂ) ^ (k - 1) * (r : ℂ) := by rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [hz_pow, mul_pow, hwk_pow]; dsimp only
      generalize w ^ (k - 1) = W
      push_cast; rw [hr_pow, hw_eq]
      field_simp [hr.ne']
      have hcs : Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (-(a r : ℂ) * W * (β (r ^ 2) : ℂ) * (Complex.cos (θ : ℂ) + Complex.I * Complex.sin (θ : ℂ)) * Complex.I) * hcs +
        (-(k : ℂ) * W * (β (r ^ 2) : ℂ) * Complex.sin (θ : ℂ)) * hI2
    have horth_norm : ‖(Real.cos θ : ℂ) * covX U z + (Real.sin θ : ℂ) * covY U z‖ ^ 2 +
        ‖-(Real.sin θ : ℂ) * covX U z + (Real.cos θ : ℂ) * covY U z‖ ^ 2 =
        ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination ((covX U z).re ^ 2 + (covX U z).im ^ 2 + (covY U z).re ^ 2 + (covY U z).im ^ 2) *
        (Real.cos_sq_add_sin_sq θ)
    rw [← horth_norm, hrot_r, hrot_θ]
    simp only [norm_mul, hwk_norm, mul_one, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [div_pow, mul_pow]
  unfold dens
  have h1 : ‖U.1 z‖ ^ 2 = f r ^ 2 := by
    dsimp [U, radFieldOf, f]
    rw [norm_mul, norm_pow, hnz, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hcov_sum, hmagB, h1, radDens_eq ell (k : ℝ) r (f r) (deriv f r) (a r) (deriv a r) hr.ne']
  unfold wPot; field_simp [hr.ne']; ring

/-! ### 2. Gaussian convolution with normalized unit-mass kernel -/

def gConv (ε : ℝ) (q : ℝ → ℝ) (s : ℝ) : ℝ :=
  (Real.sqrt (Real.pi * ε))⁻¹ * ∫ t : ℝ, q t * Real.exp (-(s - t) ^ 2 / ε)

lemma gConv_contDiff_top {q : ℝ → ℝ} (hq_cont : Continuous q) {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) (hsupp : ∀ t : ℝ, M < |t| → q t = 0) :
    ContDiff ℝ ⊤ (gConv ε q) :=
  contDiff_const.mul (gaussConv_contDiff_top hq_cont hM hε hsupp)

lemma gConv_shift {q : ℝ → ℝ} {ε : ℝ} (s : ℝ) :
    gConv ε q s = (Real.sqrt (Real.pi * ε))⁻¹ * ∫ u : ℝ, q (s - u) * Real.exp (-u ^ 2 / ε) := by
  unfold gConv
  refine congr_arg ((Real.sqrt (Real.pi * ε))⁻¹ * ·) ?_
  have h : (∫ u : ℝ, q (s - u) * Real.exp (-(s - (s - u)) ^ 2 / ε)) =
      ∫ t : ℝ, q t * Real.exp (-(s - t) ^ 2 / ε) :=
    MeasureTheory.integral_sub_left_eq_self (μ := volume) (fun t => q t * Real.exp (-(s - t) ^ 2 / ε)) s
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hsq : -(s - (s - u)) ^ 2 / ε = -u ^ 2 / ε := by congr 1; ring
  dsimp only; rw [hsq]

lemma gConv_gauss_int {ε : ℝ} (hε : 0 < ε) :
    (Real.sqrt (Real.pi * ε))⁻¹ * ∫ u : ℝ, Real.exp (-u ^ 2 / ε) = 1 := by
  have heq : (fun u : ℝ => Real.exp (-u ^ 2 / ε)) = fun u => Real.exp (-(1 / ε) * u ^ 2) :=
    funext fun u => by congr 1; ring
  rw [heq, integral_gaussian (1 / ε), show Real.pi / (1 / ε) = Real.pi * ε by field_simp [hε.ne']]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hε)).ne'

lemma gConv_ge_of_ge {q : ℝ → ℝ} (hq_cont : Continuous q) {M ε c : ℝ}
    (hε : 0 < ε) (hsupp : ∀ t : ℝ, M < |t| → q t = 0) (hc : ∀ t : ℝ, c ≤ q t) (_hc0 : c ≤ 0) (s : ℝ) :
    c ≤ gConv ε q s := by
  rw [gConv_shift]
  have hg_int : Integrable (fun u : ℝ => Real.exp (-u ^ 2 / ε)) volume := by
    have heq : (fun u : ℝ => Real.exp (-u ^ 2 / ε)) = fun u => Real.exp (-(1 / ε) * u ^ 2) :=
      funext fun u => by congr 1; ring
    rw [heq]; exact integrable_exp_neg_mul_sq (by positivity)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hq_cont.continuousOn
  have hq_bd : ∀ t, |q t| ≤ max B 0 := fun t => by
    by_cases ht : |t| ≤ M
    · have := (hB t (abs_le.mp ht)).trans (le_max_left B 0); rwa [Real.norm_eq_abs] at this
    · rw [hsupp t (lt_of_not_ge ht), abs_zero]; exact le_max_right B 0
  have hi : Integrable (fun u : ℝ => q (s - u) * Real.exp (-u ^ 2 / ε)) volume :=
    (hg_int.const_mul (max B 0)).mono'
      ((hq_cont.comp (continuous_const.sub continuous_id)).mul (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (hq_bd _) (Real.exp_pos _).le)
  have hle : ∫ u : ℝ, c * Real.exp (-u ^ 2 / ε) ≤ ∫ u : ℝ, q (s - u) * Real.exp (-u ^ 2 / ε) :=
    integral_mono (hg_int.const_mul c) hi fun u => mul_le_mul_of_nonneg_right (hc _) (Real.exp_pos _).le
  rw [integral_const_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Real.sqrt_nonneg (Real.pi * ε)))
  rw [← mul_assoc, mul_comm (Real.sqrt (Real.pi * ε))⁻¹ c, mul_assoc, gConv_gauss_int hε, mul_one] at hmul
  exact hmul

lemma gConv_lip_bound {q : ℝ → ℝ} (hq_cont : Continuous q) {M ε L : ℝ}
    (hε : 0 < ε) (hL : 0 ≤ L) (hsupp : ∀ t : ℝ, M < |t| → q t = 0)
    (hlip : ∀ x y : ℝ, |q x - q y| ≤ L * |x - y|) (s : ℝ) :
    |deriv (gConv ε q) s| ≤ L := by
  have hlip_c : ∀ x y : ℝ, |gConv ε q x - gConv ε q y| ≤ L * |x - y| := by
    intro x y
    rw [gConv_shift x, gConv_shift y, ← mul_sub]
    have hg_int : Integrable (fun u : ℝ => Real.exp (-u ^ 2 / ε)) volume := by
      rw [show (fun u : ℝ => Real.exp (-u ^ 2 / ε)) = fun u => Real.exp (-(1 / ε) * u ^ 2) from funext fun u => by congr 1; ring]
      exact integrable_exp_neg_mul_sq (by positivity)
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hq_cont.continuousOn
    have hq_bd : ∀ t, |q t| ≤ max B 0 := fun t => by
      by_cases ht : |t| ≤ M
      · have := (hB t (abs_le.mp ht)).trans (le_max_left B 0); rwa [Real.norm_eq_abs] at this
      · rw [hsupp t (lt_of_not_ge ht), abs_zero]; exact le_max_right B 0
    have hi : ∀ z, Integrable (fun u : ℝ => q (z - u) * Real.exp (-u ^ 2 / ε)) volume := fun z =>
      (hg_int.const_mul (max B 0)).mono'
        ((hq_cont.comp (continuous_const.sub continuous_id)).mul (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun u => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_right (hq_bd _) (Real.exp_pos _).le)
    rw [← integral_sub (hi x) (hi y), abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hε)))]
    have h1 := (norm_integral_le_integral_norm _).trans (integral_mono ((hi x).sub (hi y)).norm (hg_int.const_mul (L * |x - y|)) fun u => by
      change |q (x - u) * Real.exp (-u ^ 2 / ε) - q (y - u) * Real.exp (-u ^ 2 / ε)| ≤ _
      rw [show q (x - u) * Real.exp (-u ^ 2 / ε) - q (y - u) * Real.exp (-u ^ 2 / ε) =
        (q (x - u) - q (y - u)) * Real.exp (-u ^ 2 / ε) by ring, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (by simpa [sub_sub_sub_cancel_right] using hlip (x - u) (y - u)) (Real.exp_pos _).le)
    rw [Real.norm_eq_abs, integral_const_mul] at h1
    change |∫ u, (q (x - u) * Real.exp (-u ^ 2 / ε) - q (y - u) * Real.exp (-u ^ 2 / ε))| ≤ _ at h1
    calc (Real.sqrt (Real.pi * ε))⁻¹ * |∫ u, _| ≤ (Real.sqrt (Real.pi * ε))⁻¹ * (L * |x - y| * ∫ u, Real.exp (-u ^ 2 / ε)) := by gcongr
      _ = L * |x - y| * ((Real.sqrt (Real.pi * ε))⁻¹ * ∫ u, Real.exp (-u ^ 2 / ε)) := by ring
      _ = L * |x - y| := by rw [gConv_gauss_int hε, mul_one]
  have hlip_nn : LipschitzWith ⟨L, hL⟩ (gConv ε q) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      change |gConv ε q x - gConv ε q y| ≤ L * |x - y|; exact hlip_c x y
  have h := norm_deriv_le_of_lipschitz (f := gConv ε q) (x₀ := s) hlip_nn
  rw [Real.norm_eq_abs] at h
  exact h

private lemma gauss_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun u : ℝ => Real.exp (-u ^ 2 / ε)) volume := by
  rw [show (fun u : ℝ => Real.exp (-u ^ 2 / ε)) = fun u => Real.exp (-(1 / ε) * u ^ 2) from
    funext fun u => by congr 1; ring]
  exact integrable_exp_neg_mul_sq (by positivity)

private lemma gauss_abs_mul_integral {ε : ℝ} (hε : 0 < ε) :
    ∫ u : ℝ, |u| * Real.exp (-u ^ 2 / ε) = ε := by
  have hpos : ∫ u in Ioi (0 : ℝ), u * Real.exp (-u ^ 2 / ε) = ε / 2 := by
    have hd : ∀ u : ℝ, HasDerivAt (fun t : ℝ => -(ε / 2) * Real.exp (-t ^ 2 / ε))
        (u * Real.exp (-u ^ 2 / ε)) u := fun u => by
      have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / ε) (-2 * u / ε) u := by
        simpa [pow_one] using ((hasDerivAt_pow 2 u).neg.div_const ε)
      exact (h1.exp.const_mul (-(ε / 2))).congr_deriv (by field_simp [hε.ne'])
    have htend : Tendsto (fun t : ℝ => -(ε / 2) * Real.exp (-t ^ 2 / ε)) atTop (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => -t ^ 2 / ε) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const hε)).congr
          fun t => (neg_div ε (t ^ 2)).symm
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(ε / 2))
    have hnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ u * Real.exp (-u ^ 2 / ε) := fun u hu => mul_nonneg (le_of_lt hu) (Real.exp_pos _).le
    have hi := integral_Ioi_of_hasDerivAt_of_nonneg' (fun u _ => hd u) hnn htend
    simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one, zero_sub, neg_neg] at hi
    exact hi
  have heven : ∫ u : ℝ, |u| * Real.exp (-u ^ 2 / ε) = 2 * ∫ u in Ioi (0 : ℝ), u * Real.exp (-u ^ 2 / ε) := by
    have hIoi_int : IntegrableOn (fun u : ℝ => u * Real.exp (-u ^ 2 / ε)) (Ioi 0) := by
      have hd : ∀ u : ℝ, HasDerivAt (fun t : ℝ => -(ε / 2) * Real.exp (-t ^ 2 / ε))
          (u * Real.exp (-u ^ 2 / ε)) u := fun u => by
        have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / ε) (-2 * u / ε) u := by
          simpa [pow_one] using ((hasDerivAt_pow 2 u).neg.div_const ε)
        exact (h1.exp.const_mul (-(ε / 2))).congr_deriv (by field_simp [hε.ne'])
      have htend : Tendsto (fun t : ℝ => -(ε / 2) * Real.exp (-t ^ 2 / ε)) atTop (nhds 0) := by
        have h1 : Tendsto (fun t : ℝ => -t ^ 2 / ε) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const hε)).congr
            fun t => (neg_div ε (t ^ 2)).symm
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(ε / 2))
      exact integrableOn_Ioi_deriv_of_nonneg' (fun u _ => hd u) (fun u hu => mul_nonneg (le_of_lt hu) (Real.exp_pos _).le) htend
    have hIoi_abs : IntegrableOn (fun u : ℝ => |u| * Real.exp (-u ^ 2 / ε)) (Ioi 0) :=
      hIoi_int.congr_fun (fun u hu => by rw [abs_of_pos hu]) measurableSet_Ioi
    have hIio_abs : IntegrableOn (fun u : ℝ => |u| * Real.exp (-u ^ 2 / ε)) (Iio 0) := by
      have h1 : IntegrableOn (fun u : ℝ => |(-u)| * Real.exp (-(-u) ^ 2 / ε)) (Iio 0) := by
        have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
        have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
        have h2 := hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ)) |>.mpr hIoi_abs
        rwa [hpre] at h2
      exact h1.congr_fun (fun u _ => by dsimp only; rw [abs_neg, neg_sq]) measurableSet_Iio
    have hall_int : Integrable (fun u : ℝ => |u| * Real.exp (-u ^ 2 / ε)) := by
      have hu_eq : (univ : Set ℝ) = Iio 0 ∪ ({0} ∪ Ioi 0) := by ext x; simp
      exact integrableOn_univ.mp (by rw [hu_eq]; exact hIio_abs.union ((integrableOn_singleton (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top)).union hIoi_abs))
    have hsplit : (∫ u : ℝ, |u| * Real.exp (-u ^ 2 / ε)) =
        (∫ u in Iic (0 : ℝ), |u| * Real.exp (-u ^ 2 / ε)) +
        (∫ u in Ioi (0 : ℝ), |u| * Real.exp (-u ^ 2 / ε)) := by
      rw [← setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge (mem_Iic.mp h1) (mem_Ioi.mp h2)) measurableSet_Ioi
        hall_int.integrableOn hIoi_abs, Iic_union_Ioi, setIntegral_univ]
    have hIoi : ∫ u in Ioi (0 : ℝ), |u| * Real.exp (-u ^ 2 / ε) = ∫ u in Ioi (0 : ℝ), u * Real.exp (-u ^ 2 / ε) :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [abs_of_pos hu]
    have hIic : ∫ u in Iic (0 : ℝ), |u| * Real.exp (-u ^ 2 / ε) = ∫ u in Ioi (0 : ℝ), u * Real.exp (-u ^ 2 / ε) := by
      have h1 : ∫ u in Iic (0 : ℝ), |u| * Real.exp (-u ^ 2 / ε) = ∫ u in Ioi (0 : ℝ), |(-u)| * Real.exp (-(-u) ^ 2 / ε) := by
        have h := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun u => |u| * Real.exp (-u ^ 2 / ε))
        rw [neg_zero] at h; exact h.symm
      rw [h1]
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [abs_neg, neg_sq, abs_of_pos hu]
    linarith
  rw [heven, hpos]; ring

lemma gConv_uniform_tendsto {q : ℝ → ℝ} (hq_cont : Continuous q) {M ε L : ℝ}
    (hε : 0 < ε) (hL : 0 ≤ L) (hsupp : ∀ t : ℝ, M < |t| → q t = 0)
    (hlip : ∀ x y : ℝ, |q x - q y| ≤ L * |x - y|) (s : ℝ) :
    |gConv ε q s - q s| ≤ L * Real.sqrt ε := by
  have hg := gauss_integrable hε
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hq_cont.continuousOn
  have hq_bd : ∀ t, |q t| ≤ max B 0 := fun t => by
    by_cases ht : |t| ≤ M
    · have := (hB t (abs_le.mp ht)).trans (le_max_left B 0); rwa [Real.norm_eq_abs] at this
    · rw [hsupp t (lt_of_not_ge ht), abs_zero]; exact le_max_right B 0
  have hi : Integrable (fun u : ℝ => q (s - u) * Real.exp (-u ^ 2 / ε)) volume :=
    (hg.const_mul (max B 0)).mono'
      ((hq_cont.comp (continuous_const.sub continuous_id)).mul (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun u => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_right (hq_bd _) (Real.exp_pos _).le)
  have hdiff : gConv ε q s - q s = (Real.sqrt (Real.pi * ε))⁻¹ * ∫ u : ℝ, (q (s - u) - q s) * Real.exp (-u ^ 2 / ε) := by
    rw [gConv_shift s]
    have hq_eq : q s = (Real.sqrt (Real.pi * ε))⁻¹ * ∫ u : ℝ, q s * Real.exp (-u ^ 2 / ε) := by
      rw [integral_const_mul, ← mul_assoc, mul_comm _ (q s), mul_assoc, gConv_gauss_int hε, mul_one]
    conv_lhs => rhs; rw [hq_eq]
    rw [← mul_sub, ← integral_sub hi (hg.const_mul (q s))]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun u => by ring)
  have hi_abs : Integrable (fun u : ℝ => |u| * Real.exp (-u ^ 2 / ε)) volume := by
    have heq : (fun u : ℝ => |u| * Real.exp (-u ^ 2 / ε)) = fun u => |u| * Real.exp (-(1 / ε) * u ^ 2) :=
      funext fun u => by congr 1; ring
    rw [heq]
    have : ∀ u : ℝ, |u| * Real.exp (-(1 / ε) * u ^ 2) ≤ Real.sqrt ε * Real.exp (-(1 / (2 * ε)) * u ^ 2) := fun u => by
      have hy : |u| / Real.sqrt ε ≤ Real.exp (u ^ 2 / (2 * ε)) := by
        have hexp := Real.add_one_le_exp (u ^ 2 / (2 * ε))
        have hsq : 0 ≤ (|u| / Real.sqrt ε - 1) ^ 2 := sq_nonneg _
        have h1 : (|u| / Real.sqrt ε) ^ 2 / 2 = u ^ 2 / (2 * ε) := by rw [div_pow, sq_abs, Real.sq_sqrt hε.le]; ring
        nlinarith only [hexp, hsq, h1]
      calc |u| * Real.exp (-(1 / ε) * u ^ 2)
          = Real.sqrt ε * (|u| / Real.sqrt ε * Real.exp (-(u ^ 2 / (2 * ε)))) * Real.exp (-(1 / (2 * ε)) * u ^ 2) := by
            have hne := (Real.sqrt_pos.mpr hε).ne'
            rw [mul_assoc, mul_assoc, ← Real.exp_add]
            have hsum_e : -(u ^ 2 / (2 * ε)) + -(1 / (2 * ε)) * u ^ 2 = -(1 / ε) * u ^ 2 := by field_simp [hε.ne']; ring
            rw [hsum_e]; field_simp [hne]
        _ ≤ Real.sqrt ε * 1 * Real.exp (-(1 / (2 * ε)) * u ^ 2) := by
            have h1 : |u| / Real.sqrt ε * Real.exp (-(u ^ 2 / (2 * ε))) ≤ 1 := by
              rw [Real.exp_neg]; exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by simpa using hy)
            gcongr
        _ = _ := by ring
    exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * ε))).const_mul (Real.sqrt ε)).mono'
      (continuous_abs.mul (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (by positivity)]; exact this u)
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hε)))]
  have hle : |∫ u : ℝ, (q (s - u) - q s) * Real.exp (-u ^ 2 / ε)| ≤ L * ∫ u : ℝ, |u| * Real.exp (-u ^ 2 / ε) := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    have hsub_int : Integrable (fun u : ℝ => (q (s - u) - q s) * Real.exp (-u ^ 2 / ε)) volume :=
      (hi.sub (hg.const_mul (q s))).congr (Eventually.of_forall fun u => by dsimp only [Pi.sub_apply]; ring)
    refine (norm_integral_le_integral_norm _).trans (integral_mono hsub_int.norm (hi_abs.const_mul L) ?_)
    intro u; change |(q (s - u) - q s) * Real.exp (-u ^ 2 / ε)| ≤ L * (|u| * Real.exp (-u ^ 2 / ε))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |q (s - u) - q s| ≤ L * |u| := by simpa [sub_sub_cancel_left] using hlip (s - u) s
    nlinarith [Real.exp_pos (-u ^ 2 / ε)]
  rw [gauss_abs_mul_integral hε] at hle
  calc (Real.sqrt (Real.pi * ε))⁻¹ * |∫ u, _|
      ≤ (Real.sqrt (Real.pi * ε))⁻¹ * (L * ε) := by gcongr
    _ = L * (Real.sqrt ε / Real.sqrt Real.pi) := by
        rw [Real.sqrt_mul Real.pi_pos.le, show ε = Real.sqrt ε * Real.sqrt ε from (Real.mul_self_sqrt hε.le).symm]
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hε).ne']
        rw [Real.sqrt_sq (Real.sqrt_nonneg ε)]
    _ ≤ L * Real.sqrt ε := by
        have h1 : 1 ≤ Real.sqrt Real.pi := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
        exact mul_le_mul_of_nonneg_left (div_le_self (Real.sqrt_nonneg ε) h1) hL

lemma gConv_deriv_eq {q : ℝ → ℝ} (hq_cont : Continuous q) {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) (hsupp : ∀ t : ℝ, M < |t| → q t = 0) (s : ℝ) :
    deriv (gConv ε q) s =
      (Real.sqrt (Real.pi * ε))⁻¹ * ∫ t : ℝ, q t * (-2 * (s - t) / ε) * Real.exp (-(s - t) ^ 2 / ε) := by
  have heq_gc : gConv ε q = fun x : ℝ => (Real.sqrt (Real.pi * ε))⁻¹ * ∫ t in Icc (-M) M, q t * Real.exp (-(x - t) ^ 2 / ε) := by
    funext x; unfold gConv; congr 1
    symm; rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Icc (-M) M
    · simp [Set.indicator, ht]
    · simp [Set.indicator, ht, hsupp t (by rw [lt_abs]; by_contra h; push Not at h; exact ht ⟨by linarith, by linarith⟩)]
  rw [heq_gc]
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hq_cont.continuousOn
  let Bd : ℝ := max B 0 * (2 * (|s| + 1 + M) / ε)
  have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => q t * Real.exp (-(x - t) ^ 2 / ε))
    (F' := fun x t => q t * (-2 * (x - t) / ε) * Real.exp (-(x - t) ^ 2 / ε))
    (μ := volume.restrict (Icc (-M) M))
    (x₀ := s) (s := Metric.ball s 1) (Metric.ball_mem_nhds s one_pos)
    (bound := fun _ => Bd)
    (Eventually.of_forall fun x => (hq_cont.mul (by fun_prop)).aestronglyMeasurable)
    ((hq_cont.mul (by fun_prop)).continuousOn.integrableOn_Icc)
    ((hq_cont.mul (by fun_prop) |>.mul (by fun_prop)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht x hx => by
      have hxs : |x - s| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
      have hxt : |x - t| ≤ |s| + 1 + M := by
        have ht' : |t| ≤ M := abs_le.mpr ht
        calc |x - t| = |(x - s) + (s - t)| := by ring_nf
          _ ≤ |x - s| + |s - t| := abs_add_le _ _
          _ ≤ |x - s| + (|s| + |t|) := add_le_add_right (abs_sub s t) _
          _ ≤ 1 + (|s| + M) := by linarith
          _ = |s| + 1 + M := by ring
      have hqt : |q t| ≤ max B 0 := by have := (hB t ht).trans (le_max_left B 0); rwa [Real.norm_eq_abs] at this
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hε,
        abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      have hexp : Real.exp (-(x - t) ^ 2 / ε) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hε.le)
      calc |q t| * (2 * |x - t| / ε) * Real.exp (-(x - t) ^ 2 / ε)
          ≤ max B 0 * (2 * (|s| + 1 + M) / ε) * 1 := by
            have h1 : |q t| * (2 * |x - t| / ε) ≤ max B 0 * (2 * (|s| + 1 + M) / ε) :=
              mul_le_mul hqt (div_le_div_of_nonneg_right (by linarith) hε.le) (by positivity) (le_max_right B 0)
            exact mul_le_mul h1 hexp (Real.exp_pos _).le (mul_nonneg (le_max_right B 0) (by positivity))
        _ = Bd := mul_one _)
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    (ae_restrict_of_forall_mem measurableSet_Icc fun t _ x _ => by
      have h1 : HasDerivAt (fun y : ℝ => -(y - t) ^ 2 / ε) (-2 * (x - t) / ε) x := by
        simpa [pow_one] using (((hasDerivAt_id x).sub_const t).pow 2).neg.div_const ε
      exact (h1.exp.const_mul (q t)).congr_deriv (by ring))
  rw [(hhd.2.const_mul (Real.sqrt (Real.pi * ε))⁻¹).deriv]
  congr 1; rw [← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Icc (-M) M
  · simp [Set.indicator, ht]
  · simp [Set.indicator, ht, hsupp t (by rw [lt_abs]; by_contra h; push Not at h; exact ht ⟨by linarith, by linarith⟩)]

lemma gConv_tail_bounds {q : ℝ → ℝ} (hq_cont : Continuous q) {M B ε s : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsupp : ∀ t : ℝ, M < |t| → q t = 0) (hq_bd : ∀ t : ℝ, |q t| ≤ B) (hs : M + 1 ≤ s) :
    |gConv ε q s| ≤ 2 * M * B * Real.exp (-(s - M) ^ 2 / 2) ∧
    |deriv (gConv ε q) s| ≤ 32 * M * B * (s + M) * Real.exp (-(s - M) ^ 2 / 2) := by
  have hu : 1 ≤ s - M := by linarith
  have hy_ge : 1 ≤ (s - M) / Real.sqrt ε := by
    rw [one_le_div (Real.sqrt_pos.mpr hε0)]
    exact (Real.sqrt_le_one.mpr hε1).trans hu
  have hexp_u : Real.exp ((s - M) ^ 2 / (2 * ε)) ≥ (s - M) ^ 4 / (8 * ε ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (s - M) ^ 2 / (2 * ε) by positivity) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at hsum
    have hterm : ((s - M) ^ 2 / (2 * ε)) ^ 2 / ((Nat.succ 1 * (Nat.succ 0 * 1) : ℕ) : ℝ) = (s - M) ^ 4 / (8 * ε ^ 2) := by
      norm_num; field_simp [hε0.ne']; ring
    rw [hterm] at hsum; linarith [show 0 ≤ (s - M) ^ 2 / (2 * ε) / ((Nat.succ 0 * 1 : ℕ) : ℝ) by positivity]
  have hk0 : ∀ t ∈ Icc (-M) M,
      (Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(s - t) ^ 2 / ε) ≤ Real.exp (-(s - M) ^ 2 / 2) := fun t ht => by
    have hst : s - M ≤ s - t := by linarith [ht.2]
    have hpi : 1 ≤ Real.sqrt Real.pi := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    have hy1 : (s - M) / Real.sqrt ε ≤ Real.exp ((s - M) ^ 2 / (2 * ε)) := by
      have hexp := Real.add_one_le_exp ((s - M) ^ 2 / (2 * ε))
      have hsq : 0 ≤ ((s - M) / Real.sqrt ε - 1) ^ 2 := sq_nonneg _
      have h1 : ((s - M) / Real.sqrt ε) ^ 2 / 2 = (s - M) ^ 2 / (2 * ε) := by rw [div_pow, Real.sq_sqrt hε0.le]; ring
      nlinarith only [hexp, hsq, h1]
    have hfrac : (Real.sqrt ε)⁻¹ * Real.exp (-(s - M) ^ 2 / (2 * ε)) ≤ 1 := by
      have hne := (Real.sqrt_pos.mpr hε0).ne'
      have h1 : (s - M) / Real.sqrt ε * Real.exp (-(s - M) ^ 2 / (2 * ε)) ≤ 1 := by
        rw [show -(s - M) ^ 2 / (2 * ε) = -((s - M) ^ 2 / (2 * ε)) by ring, Real.exp_neg]
        exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by simpa using hy1)
      have h2 : (Real.sqrt ε)⁻¹ * Real.exp (-(s - M) ^ 2 / (2 * ε)) ≤
          (s - M) / Real.sqrt ε * Real.exp (-(s - M) ^ 2 / (2 * ε)) := by
        rw [div_eq_mul_inv]; gcongr; exact le_mul_of_one_le_left (by positivity) hu
      exact h2.trans h1
    calc (Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(s - t) ^ 2 / ε)
        ≤ (Real.sqrt ε)⁻¹ * Real.exp (-(s - M) ^ 2 / ε) := by
          rw [Real.sqrt_mul Real.pi_pos.le, mul_inv]
          refine mul_le_mul (mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg ε)) (inv_le_one_of_one_le₀ hpi))
            (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith only [ht.2, hu]) hε0.le))
            (Real.exp_pos _).le (inv_nonneg.mpr (Real.sqrt_nonneg ε))
      _ = ((Real.sqrt ε)⁻¹ * Real.exp (-(s - M) ^ 2 / (2 * ε))) * Real.exp (-(s - M) ^ 2 / (2 * ε)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 1 * Real.exp (-(s - M) ^ 2 / 2) := by
          refine mul_le_mul hfrac (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le zero_le_one
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hε1])
      _ = _ := one_mul _
  have hk1 : ∀ t ∈ Icc (-M) M,
      (Real.sqrt (Real.pi * ε))⁻¹ * (2 * (s - t) / ε) * Real.exp (-(s - t) ^ 2 / ε) ≤
        16 * (s + M) * Real.exp (-(s - M) ^ 2 / 2) := fun t ht => by
    have hst1 : s - M ≤ s - t := by linarith [ht.2]
    have hst2 : s - t ≤ s + M := by linarith [ht.1]
    have hpi : 1 ≤ Real.sqrt Real.pi := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    have hy3 : ((s - M) / Real.sqrt ε) ^ 3 ≤ 8 * Real.exp ((s - M) ^ 2 / (2 * ε)) := by
      have h4 : ((s - M) / Real.sqrt ε) ^ 3 ≤ ((s - M) / Real.sqrt ε) ^ 4 := by
        rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hy_ge
      have heq4 : ((s - M) / Real.sqrt ε) ^ 4 = (s - M) ^ 4 / ε ^ 2 := by
        rw [div_pow, show Real.sqrt ε ^ 4 = (Real.sqrt ε ^ 2) ^ 2 by ring, Real.sq_sqrt hε0.le]
      rw [heq4] at h4
      have : (s - M) ^ 4 / ε ^ 2 ≤ 8 * Real.exp ((s - M) ^ 2 / (2 * ε)) := by
        have := mul_le_mul_of_nonneg_left hexp_u (show 0 ≤ (8 : ℝ) by norm_num)
        convert this using 1; field_simp [hε0.ne']
      exact h4.trans this
    have hfrac : (Real.sqrt ε)⁻¹ * (1 / ε) * Real.exp (-(s - M) ^ 2 / (2 * ε)) ≤ 8 := by
      have h1 : ((s - M) / Real.sqrt ε) ^ 3 * Real.exp (-(s - M) ^ 2 / (2 * ε)) ≤ 8 := by
        rw [show -(s - M) ^ 2 / (2 * ε) = -((s - M) ^ 2 / (2 * ε)) by ring, Real.exp_neg]
        exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by simpa using hy3)
      have h2 : (Real.sqrt ε)⁻¹ * (1 / ε) ≤ ((s - M) / Real.sqrt ε) ^ 3 := by
        have hsq : Real.sqrt ε ^ 3 = ε * Real.sqrt ε := by
          rw [pow_succ, Real.sq_sqrt hε0.le]
        rw [div_pow, hsq]
        have hu3 : 1 ≤ (s - M) ^ 3 := one_le_pow₀ hu
        rw [show (Real.sqrt ε)⁻¹ * (1 / ε) = 1 / (ε * Real.sqrt ε) by field_simp [(Real.sqrt_pos.mpr hε0).ne', hε0.ne']]
        gcongr
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans h1
    calc (Real.sqrt (Real.pi * ε))⁻¹ * (2 * (s - t) / ε) * Real.exp (-(s - t) ^ 2 / ε)
        ≤ (Real.sqrt ε)⁻¹ * (2 * (s + M) / ε) * Real.exp (-(s - M) ^ 2 / ε) := by
          rw [Real.sqrt_mul Real.pi_pos.le, mul_inv]
          refine mul_le_mul
            (mul_le_mul (mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg ε)) (inv_le_one_of_one_le₀ hpi))
              (div_le_div_of_nonneg_right (by linarith only [ht.1]) hε0.le)
              (div_nonneg (by linarith only [ht.2, hu]) hε0.le) (inv_nonneg.mpr (Real.sqrt_nonneg ε)))
            (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith only [ht.2, hu]) hε0.le))
            (Real.exp_pos _).le (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg ε)) (div_nonneg (by linarith only [ht.1, ht.2, hu]) hε0.le))
      _ = 2 * (s + M) * ((Real.sqrt ε)⁻¹ * (1 / ε) * Real.exp (-(s - M) ^ 2 / (2 * ε))) * Real.exp (-(s - M) ^ 2 / (2 * ε)) := by
          rw [mul_assoc (2 * (s + M)), mul_assoc _ (Real.exp _), ← Real.exp_add]
          have hsum_e : -(s - M) ^ 2 / (2 * ε) + -(s - M) ^ 2 / (2 * ε) = -(s - M) ^ 2 / ε := by ring
          rw [hsum_e]; ring
      _ ≤ 2 * (s + M) * 8 * Real.exp (-(s - M) ^ 2 / 2) := by
          have hsM : 0 ≤ s + M := by linarith
          refine mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by linarith)) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by linarith)
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hε1])
      _ = _ := by ring
  constructor
  · unfold gConv
    have heq : (∫ t : ℝ, q t * Real.exp (-(s - t) ^ 2 / ε)) = ∫ t in Icc (-M) M, q t * Real.exp (-(s - t) ^ 2 / ε) := by
      symm; rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Icc (-M) M
      · simp [Set.indicator, ht]
      · simp [Set.indicator, ht, hsupp t (by rw [lt_abs]; by_contra h; push Not at h; exact ht ⟨by linarith, by linarith⟩)]
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hε0)))]
    calc (Real.sqrt (Real.pi * ε))⁻¹ * |∫ t in Icc (-M) M, q t * Real.exp (-(s - t) ^ 2 / ε)|
        ≤ (Real.sqrt (Real.pi * ε))⁻¹ * ∫ t in Icc (-M) M, |q t * Real.exp (-(s - t) ^ 2 / ε)| :=
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Icc (-M) M)) (fun t => q t * Real.exp (-(s - t) ^ 2 / ε))) (by positivity)
      _ = ∫ t in Icc (-M) M, (Real.sqrt (Real.pi * ε))⁻¹ * (|q t| * Real.exp (-(s - t) ^ 2 / ε)) := by
          rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ ∫ _ in Icc (-M) M, B * Real.exp (-(s - M) ^ 2 / 2) :=
          setIntegral_mono_on (((continuous_const.mul (hq_cont.abs.mul (by fun_prop))).continuousOn).integrableOn_Icc)
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc fun t ht => by
              calc (Real.sqrt (Real.pi * ε))⁻¹ * (|q t| * Real.exp (-(s - t) ^ 2 / ε))
                  = |q t| * ((Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(s - t) ^ 2 / ε)) := by ring
                _ ≤ B * Real.exp (-(s - M) ^ 2 / 2) :=
                  mul_le_mul (hq_bd t) (hk0 t ht) (by positivity) hB
      _ = 2 * M * B * Real.exp (-(s - M) ^ 2 / 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  · rw [gConv_deriv_eq hq_cont hM hε0 hsupp s]
    have heq : (∫ t : ℝ, q t * (-2 * (s - t) / ε) * Real.exp (-(s - t) ^ 2 / ε)) =
        ∫ t in Icc (-M) M, q t * (-2 * (s - t) / ε) * Real.exp (-(s - t) ^ 2 / ε) := by
      symm; rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Icc (-M) M
      · simp [Set.indicator, ht]
      · simp [Set.indicator, ht, hsupp t (by rw [lt_abs]; by_contra h; push Not at h; exact ht ⟨by linarith, by linarith⟩)]
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hε0)))]
    calc (Real.sqrt (Real.pi * ε))⁻¹ * |∫ t in Icc (-M) M, q t * (-2 * (s - t) / ε) * Real.exp (-(s - t) ^ 2 / ε)|
        ≤ (Real.sqrt (Real.pi * ε))⁻¹ * ∫ t in Icc (-M) M, |q t * (-2 * (s - t) / ε) * Real.exp (-(s - t) ^ 2 / ε)| := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := volume.restrict (Icc (-M) M))
              (fun t => q t * (-2 * (s - t) / ε) * Real.exp (-(s - t) ^ 2 / ε))
      _ = ∫ t in Icc (-M) M, (Real.sqrt (Real.pi * ε))⁻¹ * (|q t| * (2 * (s - t) / ε) * Real.exp (-(s - t) ^ 2 / ε)) := by
          rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hε0,
            abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg (show 0 ≤ s - t by linarith [ht.2])]
      _ ≤ ∫ _ in Icc (-M) M, B * (16 * (s + M) * Real.exp (-(s - M) ^ 2 / 2)) :=
          setIntegral_mono_on (((continuous_const.mul ((hq_cont.abs.mul (by fun_prop)).mul (by fun_prop))).continuousOn).integrableOn_Icc)
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc fun t ht => by
              have hst_nn : 0 ≤ s - t := by linarith [ht.2]
              calc (Real.sqrt (Real.pi * ε))⁻¹ * (|q t| * (2 * (s - t) / ε) * Real.exp (-(s - t) ^ 2 / ε))
                  = |q t| * ((Real.sqrt (Real.pi * ε))⁻¹ * (2 * (s - t) / ε) * Real.exp (-(s - t) ^ 2 / ε)) := by ring
                _ ≤ B * (16 * (s + M) * Real.exp (-(s - M) ^ 2 / 2)) :=
                  mul_le_mul (hq_bd t) (hk1 t ht) (by positivity) hB
      _ = 32 * M * B * (s + M) * Real.exp (-(s - M) ^ 2 / 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring

private lemma gauss_sq_integral {ε : ℝ} (hε : 0 < ε) :
    ∫ u : ℝ, (2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / ε) = Real.sqrt (Real.pi * ε) := by
  have hg := gauss_integrable hε
  have hhd : ∀ u : ℝ, HasDerivAt (fun t : ℝ => -t * Real.exp (-t ^ 2 / ε))
      ((2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / ε) - Real.exp (-u ^ 2 / ε)) u := fun u => by
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / ε) (-2 * u / ε) u := by
      simpa [pow_one] using ((hasDerivAt_pow 2 u).neg.div_const ε)
    exact ((hasDerivAt_id u).neg.mul h1.exp).congr_deriv (by dsimp only [Pi.neg_apply, id_eq]; field_simp [hε.ne']; ring)
  have htop : Tendsto (fun t : ℝ => -t * Real.exp (-t ^ 2 / ε)) atTop (nhds 0) := by
    have hbd : ∀ t ≥ 1, |-t * Real.exp (-t ^ 2 / ε)| ≤ (ε / t) := fun t ht => by
      rw [abs_mul, abs_neg, abs_of_pos (by linarith), abs_of_pos (Real.exp_pos _),
        show -t ^ 2 / ε = -(t ^ 2 / ε) by ring, Real.exp_neg]
      have := Real.add_one_le_exp (t ^ 2 / ε)
      have hpos : 0 < t ^ 2 / ε := by positivity
      calc t * (Real.exp (t ^ 2 / ε))⁻¹ ≤ t * (t ^ 2 / ε)⁻¹ := by gcongr; linarith
        _ = ε / t := by field_simp [hε.ne', (by linarith : t ≠ 0)]
    refine squeeze_zero_norm' (a := fun t => ε / t) ?_ (by simpa using tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht; simpa [Real.norm_eq_abs] using hbd t ht
  have hbot : Tendsto (fun t : ℝ => -t * Real.exp (-t ^ 2 / ε)) atBot (nhds 0) := by
    have h1 := htop.comp tendsto_neg_atBot_atTop
    have h2 : Tendsto (fun t : ℝ => -(-(-t) * Real.exp (-(-t) ^ 2 / ε))) atBot (nhds (-0)) := h1.neg
    rw [neg_zero] at h2
    exact h2.congr fun t => by rw [neg_sq]; ring
  have hi : Integrable (fun u : ℝ => (2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / ε) - Real.exp (-u ^ 2 / ε)) := by
    have hsub_int : Integrable (fun u : ℝ => (2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / ε)) := by
      have heq : ∀ u : ℝ, (2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / ε) ≤ 4 * Real.exp (-(1 / (2 * ε)) * u ^ 2) := fun u => by
        have h1 := Real.add_one_le_exp (u ^ 2 / (2 * ε))
        calc (2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / ε)
            = 4 * ((u ^ 2 / (2 * ε)) * Real.exp (-(u ^ 2 / (2 * ε)))) * Real.exp (-(1 / (2 * ε)) * u ^ 2) := by
              rw [mul_assoc, mul_assoc, ← Real.exp_add]
              have hsum_e : -(u ^ 2 / (2 * ε)) + -(1 / (2 * ε)) * u ^ 2 = -u ^ 2 / ε := by field_simp [hε.ne']; ring
              rw [hsum_e]; field_simp [hε.ne']; ring
          _ ≤ 4 * 1 * Real.exp (-(1 / (2 * ε)) * u ^ 2) := by
              have hle1 : (u ^ 2 / (2 * ε)) * Real.exp (-(u ^ 2 / (2 * ε))) ≤ 1 := by
                rw [Real.exp_neg]; exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
              gcongr
          _ = _ := by ring
      exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * ε))).const_mul 4).mono'
        (by fun_prop) (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (by positivity)]; exact heq u)
    exact hsub_int.sub hg
  have hzero := integral_of_hasDerivAt_of_tendsto hhd hi hbot htop
  rw [sub_zero] at hzero
  have hsq_int : Integrable (fun u : ℝ => (2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / ε)) :=
    (hi.add hg).congr (Eventually.of_forall fun u => by dsimp only [Pi.add_apply]; ring)
  rw [integral_sub hsq_int hg] at hzero
  have hg_val : ∫ u : ℝ, Real.exp (-u ^ 2 / ε) = Real.sqrt (Real.pi * ε) := by
    have := gConv_gauss_int hε
    have hpos := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hε)).ne'
    have h1 := congr_arg (Real.sqrt (Real.pi * ε) * ·) this
    rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul, mul_one] at h1; exact h1
  linarith

lemma gConv_deriv_tendsto_of_hasDerivAt {q : ℝ → ℝ} (hq_cont : Continuous q) {M L s d : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hsupp : ∀ t : ℝ, M < |t| → q t = 0)
    (hlip : ∀ x y : ℝ, |q x - q y| ≤ L * |x - y|) (hd : HasDerivAt q d s) :
    Tendsto (fun ε : ℝ => deriv (gConv ε q) s) (nhdsWithin 0 (Ioi 0)) (nhds d) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hrem := (hasDerivAt_iff_isLittleO_nhds_zero.mp hd).bound (half_pos hη)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hrem
  have htend_tail : Tendsto (fun ε : ℝ => 4 * (L + |d|) * Real.exp (-δ ^ 2 / (2 * ε))) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h1 : Tendsto (fun ε : ℝ => -δ ^ 2 / (2 * ε)) (nhdsWithin 0 (Ioi 0)) atBot := by
      have hmul : Tendsto (fun ε : ℝ => 2 * ε) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa only [mul_zero] using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
          (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact mul_pos two_pos hε)
      have hinv : Tendsto (fun ε : ℝ => (2 * ε)⁻¹) (nhdsWithin 0 (Ioi 0)) atTop :=
        (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp hmul
      exact (tendsto_neg_atTop_atBot.comp (hinv.const_mul_atTop (sq_pos_of_pos hδ))).congr fun ε => by
        dsimp only [Function.comp_def]; ring
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (4 * (L + |d|))
  obtain ⟨ε₀, hε₀, hε₀_prop⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp (htend_tail.eventually (gt_mem_nhds (half_pos hη)))
  refine ⟨ε₀, hε₀, fun ε hε_mem hε_dist => ?_⟩
  have hε : 0 < ε := hε_mem
  have htail_lt : 4 * (L + |d|) * Real.exp (-δ ^ 2 / (2 * ε)) < η / 2 := hε₀_prop ⟨hε_dist, hε_mem⟩
  rw [gConv_deriv_eq hq_cont hM hε hsupp s]
  have hshift : ∫ t : ℝ, q t * (-2 * (s - t) / ε) * Real.exp (-(s - t) ^ 2 / ε) =
      ∫ u : ℝ, q (s - u) * (-2 * u / ε) * Real.exp (-u ^ 2 / ε) := by
    have := integral_sub_left_eq_self (fun t => q t * (-2 * (s - t) / ε) * Real.exp (-(s - t) ^ 2 / ε)) volume s
    convert this.symm using 1; congr 1; funext u; ring_nf
  rw [hshift]
  have hsq_int : Integrable (fun u : ℝ => (2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / ε)) := by
    have heq : ∀ u : ℝ, (2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / ε) ≤ 4 * Real.exp (-(1 / (2 * ε)) * u ^ 2) := fun u => by
      have h1 := Real.add_one_le_exp (u ^ 2 / (2 * ε))
      calc (2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / ε)
          = 4 * ((u ^ 2 / (2 * ε)) * Real.exp (-(u ^ 2 / (2 * ε)))) * Real.exp (-(1 / (2 * ε)) * u ^ 2) := by
            rw [mul_assoc, mul_assoc, ← Real.exp_add]
            have hsum_e : -(u ^ 2 / (2 * ε)) + -(1 / (2 * ε)) * u ^ 2 = -u ^ 2 / ε := by field_simp [hε.ne']; ring
            rw [hsum_e]; field_simp [hε.ne']; ring
        _ ≤ 4 * 1 * Real.exp (-(1 / (2 * ε)) * u ^ 2) := by
            have hle1 : (u ^ 2 / (2 * ε)) * Real.exp (-(u ^ 2 / (2 * ε))) ≤ 1 := by
              rw [Real.exp_neg]; exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
            gcongr
        _ = _ := by ring
    exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * ε))).const_mul 4).mono'
      (by fun_prop) (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (by positivity)]; exact heq u)
  have hsq2_int : Integrable (fun u : ℝ => (2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / (2 * ε))) := by
    have := (show Integrable (fun u : ℝ => (2 * u ^ 2 / (2 * ε)) * Real.exp (-u ^ 2 / (2 * ε))) from by
      have heq : ∀ u : ℝ, (2 * u ^ 2 / (2 * ε)) * Real.exp (-u ^ 2 / (2 * ε)) ≤ 4 * Real.exp (-(1 / (4 * ε)) * u ^ 2) := fun u => by
        have h1 := Real.add_one_le_exp (u ^ 2 / (4 * ε))
        calc (2 * u ^ 2 / (2 * ε)) * Real.exp (-u ^ 2 / (2 * ε))
            = 4 * ((u ^ 2 / (4 * ε)) * Real.exp (-(u ^ 2 / (4 * ε)))) * Real.exp (-(1 / (4 * ε)) * u ^ 2) := by
              rw [mul_assoc, mul_assoc, ← Real.exp_add]
              have hsum_e : -(u ^ 2 / (4 * ε)) + -(1 / (4 * ε)) * u ^ 2 = -u ^ 2 / (2 * ε) := by field_simp [hε.ne']; ring
              rw [hsum_e]; field_simp [hε.ne']
          _ ≤ 4 * 1 * Real.exp (-(1 / (4 * ε)) * u ^ 2) := by
              have hle1 : (u ^ 2 / (4 * ε)) * Real.exp (-(u ^ 2 / (4 * ε))) ≤ 1 := by
                rw [Real.exp_neg]; exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
              gcongr
          _ = _ := by ring
      exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * ε))).const_mul 4).mono'
        (by fun_prop) (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (by positivity)]; exact heq u)).const_mul 2
    exact this.congr (Eventually.of_forall fun u => by ring)
  have hodd_int : Integrable (fun u : ℝ => (-2 * u / ε) * Real.exp (-u ^ 2 / ε)) := by
    have heq : ∀ u : ℝ, |(-2 * u / ε) * Real.exp (-u ^ 2 / ε)| ≤ (2 / ε) * Real.sqrt ε * Real.exp (-(1 / (2 * ε)) * u ^ 2) := fun u => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hε, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      have hy : |u| / Real.sqrt ε ≤ Real.exp (u ^ 2 / (2 * ε)) := by
        have hexp := Real.add_one_le_exp (u ^ 2 / (2 * ε))
        have hsq : 0 ≤ (|u| / Real.sqrt ε - 1) ^ 2 := sq_nonneg _
        have h1 : (|u| / Real.sqrt ε) ^ 2 / 2 = u ^ 2 / (2 * ε) := by rw [div_pow, sq_abs, Real.sq_sqrt hε.le]; ring
        nlinarith only [hexp, hsq, h1]
      calc (2 * |u| / ε) * Real.exp (-u ^ 2 / ε)
          = (2 / ε) * Real.sqrt ε * (|u| / Real.sqrt ε * Real.exp (-(u ^ 2 / (2 * ε)))) * Real.exp (-(1 / (2 * ε)) * u ^ 2) := by
            rw [mul_assoc, mul_assoc, mul_assoc, ← Real.exp_add]
            have hsum_e : -(u ^ 2 / (2 * ε)) + -(1 / (2 * ε)) * u ^ 2 = -u ^ 2 / ε := by field_simp [hε.ne']; ring
            rw [hsum_e]; field_simp [(Real.sqrt_pos.mpr hε).ne', hε.ne']
        _ ≤ (2 / ε) * Real.sqrt ε * 1 * Real.exp (-(1 / (2 * ε)) * u ^ 2) := by
            have h1 : |u| / Real.sqrt ε * Real.exp (-(u ^ 2 / (2 * ε))) ≤ 1 := by
              rw [Real.exp_neg]; exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by simpa using hy)
            gcongr
        _ = _ := by ring
    exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * ε))).const_mul ((2 / ε) * Real.sqrt ε)).mono'
      (by fun_prop) (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact heq u)
  have hodd_zero : ∫ u : ℝ, (-2 * u / ε) * Real.exp (-u ^ 2 / ε) = 0 := by
    have hneg := integral_neg_eq_self (fun u : ℝ => (-2 * u / ε) * Real.exp (-u ^ 2 / ε)) volume
    have heq : (fun u : ℝ => (-2 * -u / ε) * Real.exp (-(-u) ^ 2 / ε)) =
        fun u => -((-2 * u / ε) * Real.exp (-u ^ 2 / ε)) := funext fun u => by ring_nf
    rw [heq, integral_neg] at hneg; linarith
  have hlin_val : (Real.sqrt (Real.pi * ε))⁻¹ * ∫ u : ℝ, (q s - d * u) * (-2 * u / ε) * Real.exp (-u ^ 2 / ε) = d := by
    have h1 : (fun u : ℝ => (q s - d * u) * (-2 * u / ε) * Real.exp (-u ^ 2 / ε)) =
        fun u => q s * ((-2 * u / ε) * Real.exp (-u ^ 2 / ε)) + d * ((2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / ε)) :=
      funext fun u => by ring
    rw [h1, integral_add (hodd_int.const_mul (q s)) (hsq_int.const_mul d), integral_const_mul, integral_const_mul,
      hodd_zero, mul_zero, zero_add, gauss_sq_integral hε, ← mul_assoc, mul_comm _ d, mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hε)).ne', mul_one]
  have hlin_int : Integrable (fun u : ℝ => (q s - d * u) * (-2 * u / ε) * Real.exp (-u ^ 2 / ε)) := by
    have h1 : (fun u : ℝ => (q s - d * u) * (-2 * u / ε) * Real.exp (-u ^ 2 / ε)) =
        fun u => q s * ((-2 * u / ε) * Real.exp (-u ^ 2 / ε)) + d * ((2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / ε)) :=
      funext fun u => by ring
    rw [h1]; exact (hodd_int.const_mul (q s)).add (hsq_int.const_mul d)
  have hq_int : Integrable (fun u : ℝ => q (s - u) * (-2 * u / ε) * Real.exp (-u ^ 2 / ε)) := by
    have : ∀ u : ℝ, |q (s - u) * (-2 * u / ε) * Real.exp (-u ^ 2 / ε)| ≤
        |q s| * |(-2 * u / ε) * Real.exp (-u ^ 2 / ε)| + L * ((2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / ε)) := fun u => by
      have h1 : |q (s - u)| ≤ |q s| + L * |u| := by
        have := hlip (s - u) s; simp only [sub_sub_cancel_left, abs_neg] at this
        linarith [abs_sub_abs_le_abs_sub (q (s - u)) (q s)]
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hε, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hε, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2 * |u| / ε) * Real.exp (-u ^ 2 / ε))
      have hu2 : |u| * |u| = u ^ 2 := by rw [← sq, sq_abs]
      linarith [show L * |u| * (2 * |u| / ε * Real.exp (-u ^ 2 / ε)) = L * (2 * u ^ 2 / ε * Real.exp (-u ^ 2 / ε)) by rw [← hu2]; ring]
    exact ((hodd_int.norm.const_mul |q s|).add (hsq_int.const_mul L)).mono'
      (((hq_cont.comp (continuous_const.sub continuous_id)).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
        have h := this u; rwa [Real.norm_eq_abs])
  rw [Real.dist_eq, ← hlin_val, ← mul_sub, ← integral_sub hq_int hlin_int,
    abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hε)))]
  have hpt : ∀ u : ℝ, |(q (s - u) - (q s - d * u)) * (-2 * u / ε) * Real.exp (-u ^ 2 / ε)| ≤
      (η / 2) * ((2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / ε)) +
      (L + |d|) * Real.exp (-δ ^ 2 / (2 * ε)) * ((2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / (2 * ε))) := fun u => by
    have hrew : |(q (s - u) - (q s - d * u)) * (-2 * u / ε) * Real.exp (-u ^ 2 / ε)| =
        |q (s - u) - q s - d * (-u)| * (2 * |u| / ε) * Real.exp (-u ^ 2 / ε) := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hε,
        abs_mul, show |(-2 : ℝ)| = 2 by norm_num, show q (s - u) - (q s - d * u) = q (s - u) - q s - d * (-u) by ring]
    rw [hrew]
    by_cases hu : |u| < δ
    · have hbd := hδ_prop (y := -u) (by simpa [Real.dist_eq] using hu)
      simp only [Real.norm_eq_abs, smul_eq_mul, abs_neg] at hbd
      have h1 : |q (s - u) - q s - d * (-u)| * (2 * |u| / ε) * Real.exp (-u ^ 2 / ε) ≤
          (η / 2) * ((2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / ε)) := by
        have hbd' : |q (s - u) - q s - d * (-u)| ≤ η / 2 * |u| := by
          simpa only [sub_eq_add_neg, mul_comm d (-u)] using hbd
        have h2 := mul_le_mul_of_nonneg_right hbd'
          (by positivity : 0 ≤ (2 * |u| / ε) * Real.exp (-u ^ 2 / ε))
        have hu2 : |u| * |u| = u ^ 2 := by rw [← sq, sq_abs]
        calc |q (s - u) - q s - d * (-u)| * (2 * |u| / ε) * Real.exp (-u ^ 2 / ε)
            = |q (s - u) - q s - d * (-u)| * ((2 * |u| / ε) * Real.exp (-u ^ 2 / ε)) := by ring
          _ ≤ (η / 2 * |u|) * ((2 * |u| / ε) * Real.exp (-u ^ 2 / ε)) := h2
          _ = η / 2 * (2 * (|u| * |u|) / ε * Real.exp (-u ^ 2 / ε)) := by ring
          _ = η / 2 * (2 * u ^ 2 / ε * Real.exp (-u ^ 2 / ε)) := by rw [hu2]
      exact h1.trans (le_add_of_nonneg_right (by positivity))
    · push Not at hu
      have hbd : |q (s - u) - q s - d * (-u)| ≤ (L + |d|) * |u| := by
        have h1 := hlip (s - u) s; simp only [sub_sub_cancel_left, abs_neg] at h1
        have h2 := abs_sub (q (s - u) - q s) (d * (-u))
        rw [abs_mul, abs_neg] at h2; linarith
      have hexp : Real.exp (-u ^ 2 / ε) ≤ Real.exp (-δ ^ 2 / (2 * ε)) * Real.exp (-u ^ 2 / (2 * ε)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hsq : δ ^ 2 ≤ u ^ 2 := by rw [← sq_abs u]; nlinarith only [hu, hδ]
        have hsum_e : -δ ^ 2 / (2 * ε) + -u ^ 2 / (2 * ε) = -(δ ^ 2 + u ^ 2) / (2 * ε) := by ring
        rw [hsum_e, show -u ^ 2 / ε = -(2 * u ^ 2) / (2 * ε) by ring]
        exact div_le_div_of_nonneg_right (by linarith only [hsq]) (by positivity)
      have h2 : |q (s - u) - q s - d * (-u)| * (2 * |u| / ε) * Real.exp (-u ^ 2 / ε) ≤
          (L + |d|) * Real.exp (-δ ^ 2 / (2 * ε)) * ((2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / (2 * ε))) := by
        have hu2 : |u| * |u| = u ^ 2 := by rw [← sq, sq_abs]
        calc |q (s - u) - q s - d * (-u)| * (2 * |u| / ε) * Real.exp (-u ^ 2 / ε)
            ≤ (L + |d|) * |u| * (2 * |u| / ε) * (Real.exp (-δ ^ 2 / (2 * ε)) * Real.exp (-u ^ 2 / (2 * ε))) := by gcongr
          _ = _ := by rw [← hu2]; ring
      exact h2.trans (le_add_of_nonneg_left (by positivity))
  have hsub_eq : (∫ u : ℝ, (q (s - u) * (-2 * u / ε) * Real.exp (-u ^ 2 / ε) - (q s - d * u) * (-2 * u / ε) * Real.exp (-u ^ 2 / ε))) =
      ∫ u : ℝ, (q (s - u) - (q s - d * u)) * (-2 * u / ε) * Real.exp (-u ^ 2 / ε) :=
    integral_congr_ae (Eventually.of_forall fun u => by ring)
  rw [hsub_eq, ← Real.norm_eq_abs]
  have hsq2_val : ∫ u : ℝ, (2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / (2 * ε)) = 2 * Real.sqrt (2 * Real.pi * ε) := by
    have := gauss_sq_integral (show 0 < 2 * ε by positivity)
    rw [show ∫ u : ℝ, (2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / (2 * ε)) =
        2 * ∫ u : ℝ, (2 * u ^ 2 / (2 * ε)) * Real.exp (-u ^ 2 / (2 * ε)) by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun u => by ring), this]
    ring_nf
  have hle_int' : ‖∫ u : ℝ, (q (s - u) - (q s - d * u)) * (-2 * u / ε) * Real.exp (-u ^ 2 / ε)‖ ≤
      (η / 2) * Real.sqrt (Real.pi * ε) +
        (L + |d|) * Real.exp (-δ ^ 2 / (2 * ε)) * (2 * Real.sqrt (2 * Real.pi * ε)) := by
    have hrhs_int : Integrable (fun u : ℝ =>
        η / 2 * ((2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / ε)) +
        (L + |d|) * Real.exp (-δ ^ 2 / (2 * ε)) * ((2 * u ^ 2 / ε) * Real.exp (-u ^ 2 / (2 * ε)))) :=
      (hsq_int.const_mul _).add (hsq2_int.const_mul _)
    have hdiff_int : Integrable (fun u : ℝ => (q (s - u) - (q s - d * u)) * (-2 * u / ε) * Real.exp (-u ^ 2 / ε)) :=
      (hq_int.sub hlin_int).congr (Eventually.of_forall fun u => by dsimp only [Pi.sub_apply]; ring)
    have h1 := (norm_integral_le_integral_norm _).trans
      (integral_mono hdiff_int.norm hrhs_int fun u => by rw [Real.norm_eq_abs]; exact hpt u)
    rw [integral_add (hsq_int.const_mul _) (hsq2_int.const_mul _), integral_const_mul, integral_const_mul,
      gauss_sq_integral hε, hsq2_val] at h1
    exact h1
  have hsqrt2 : Real.sqrt (2 * Real.pi * ε) ≤ 2 * Real.sqrt (Real.pi * ε) := by
    rw [show (2 : ℝ) * Real.sqrt (Real.pi * ε) = Real.sqrt 4 * Real.sqrt (Real.pi * ε) by norm_num,
      ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, hε])
  calc (Real.sqrt (Real.pi * ε))⁻¹ * ‖∫ u, _‖
      ≤ (Real.sqrt (Real.pi * ε))⁻¹ * ((η / 2) * Real.sqrt (Real.pi * ε) +
          (L + |d|) * Real.exp (-δ ^ 2 / (2 * ε)) * (2 * Real.sqrt (2 * Real.pi * ε))) :=
        mul_le_mul_of_nonneg_left hle_int' (by positivity)
    _ ≤ (Real.sqrt (Real.pi * ε))⁻¹ * ((η / 2) * Real.sqrt (Real.pi * ε) +
          (L + |d|) * Real.exp (-δ ^ 2 / (2 * ε)) * (4 * Real.sqrt (Real.pi * ε))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (show 2 * Real.sqrt (2 * Real.pi * ε) ≤ 4 * Real.sqrt (Real.pi * ε) by linarith only [hsqrt2])
            (by positivity)))
          (by positivity)
    _ = η / 2 + 4 * (L + |d|) * Real.exp (-δ ^ 2 / (2 * ε)) := by
        field_simp [(Real.sqrt_pos.mpr (mul_pos Real.pi_pos hε)).ne']
    _ < η / 2 + η / 2 := by linarith
    _ = η := by ring

end GeoSmoothTypeOne
