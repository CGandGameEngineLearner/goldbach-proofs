-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Statement

noncomputable section
namespace Maass.Automorphic.Series
open Statement MeasureTheory Finset
open UpperHalfPlane hiding I
open scoped Real

def ex (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

@[simp] theorem ex_zero : ex 0 = 1 := by simp [ex]
@[simp] theorem norm_ex (x : ℝ) : ‖ex x‖ = 1 := by simp [ex, Complex.norm_exp]
@[fun_prop] theorem continuous_ex : Continuous ex := by unfold ex; fun_prop

def pt (x y : ℝ) : ℍ := x +ᵥ ofComplex (y * Complex.I)

variable {f g : ℍ → ℂ} {x y : ℝ}

theorem coe_pt (h : 0 < y) : (pt x y : ℂ) = x + y * Complex.I := by
  rw [pt, coe_vadd, ofComplex_apply_of_im_pos (by simpa)]

theorem im_pt (h : 0 < y) : (pt x y).im = y := by rw [← coe_im, coe_pt h]; simp
@[simp] theorem pt_re_im (z : ℍ) : pt z.re z.im = z := UpperHalfPlane.ext (by rw [coe_pt z.im_pos, re_add_im])
theorem vadd_pt (t x y : ℝ) : t +ᵥ pt x y = pt (t + x) y := vadd_vadd ..
theorem ofComplex_eq_pt {z : ℂ} (h : 0 < y) (e : z = x + y * Complex.I) : ofComplex z = pt x y := by
  rw [e, ← coe_pt h, ofComplex_apply]

@[fun_prop] theorem continuous_shift {X : Type*} [TopologicalSpace X] {u : X → ℝ} {v : X → ℍ} (a : Continuous u) (b : Continuous v) :
    Continuous fun x => u x +ᵥ v x :=
  isEmbedding_coe.continuous_iff.2 (by simp only [Function.comp_def, coe_vadd]; fun_prop)

@[fun_prop] theorem continuous_pt {X : Type*} [TopologicalSpace X] {u : X → ℝ} (a : Continuous u) (y : ℝ) : Continuous fun x => pt (u x) y :=
  continuous_shift a continuous_const

structure IsPeriodic (f : ℍ → ℂ) : Prop where
  continuous : Continuous f
  shift (z : ℍ) : f ((1 : ℝ) +ᵥ z) = f z

theorem IsPeriodic.periodic (h : IsPeriodic f) (y : ℝ) : Function.Periodic (fun x => f (pt x y)) 1 := fun x => by
  simpa [vadd_pt, add_comm] using h.shift (pt x y)

def co (φ : ℝ → ℂ) (n : ℤ) : ℂ := ∫ x in (0 : ℝ)..1, ex (-(n * x)) * φ x

def coeff (f : ℍ → ℂ) (n : ℤ) (y : ℝ) : ℂ := co (fun x => f (pt x y)) n

section line
variable {φ ψ : ℝ → ℂ} {d : ℕ}

theorem fourierCoeff_lift (p : Function.Periodic φ 1) : fourierCoeff (T := 1) p.lift = co φ := by
  ext n
  rw [fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [fourier_coe_apply]
  simp [co, ex, mul_assoc]

end line

namespace IsPeriodic

theorem hasSum (h : IsPeriodic f) (s : Summable (coeff f · y)) (x : ℝ) : HasSum (fun n : ℤ => coeff f n y * ex (n * x)) (f (pt x y)) := by
  have := h.continuous
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨(h.periodic y).lift, continuous_coinduced_dom.2 (show Continuous fun x => f (pt x y) by fun_prop)⟩
  have e : fourierCoeff F = (coeff f · y) := fourierCoeff_lift (h.periodic y)
  have k := has_pointwise_sum_fourier_series_of_summable (e ▸ s) (x : AddCircle (1 : ℝ))
  refine k.congr_fun fun n => ?_
  rw [e, fourier_coe_apply]; simp [ex, mul_assoc]

theorem eq_zero (h : IsPeriodic f) (k : ∀ n, ∀ y > 0, coeff f n y = 0) : f = 0 := by
  ext z
  have e := h.hasSum (y := z.im) (by simp [k _ _ z.im_pos]) z.re
  simpa [k _ _ z.im_pos] using e.tsum_eq.symm

end IsPeriodic

end Maass.Automorphic.Series
