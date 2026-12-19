module

public import EHP.Deformation.UniformExistence
public import EHP.Deformation.LinearODE
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

noncomputable section

open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

/-- An entire two-dimensional vector field realizes a rational scalar
field on the invariant hypersurface `D(z) * y = 1`. -/
def rationalLiftVectorField (N D : ℂ[X]) (x : ℂ × ℂ) : ℂ × ℂ :=
  (N.eval x.1 * x.2, -D.derivative.eval x.1 * N.eval x.1 * x.2 ^ 3)

theorem analytic_rationalLiftVectorField (N D : ℂ[X]) :
    AnalyticOnNhd ℂ (rationalLiftVectorField N D) univ := by
  intro x _
  have hz := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x
  have hy := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x
  have hN := hz.aeval_polynomial N
  have hD := hz.aeval_polynomial D.derivative
  exact (hN.mul hy).prod (((hD.neg).mul hN).mul (hy.pow 3))

theorem rationalLift_invariant (N D : ℂ[X]) (f : ℂ → ℂ × ℂ)
    (R : ℝ) (hR : 0 < R)
    (hf : ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt f (rationalLiftVectorField N D (f t)) t)
    (h0 : D.eval (f 0).1 * (f 0).2 = 1) :
    ∀ t ∈ ball (0 : ℂ) R, D.eval (f t).1 * (f t).2 = 1 := by
  let A : ℂ → ℂ := fun t =>
    -D.derivative.eval (f t).1 * N.eval (f t).1 * (f t).2 ^ 2
  let u : ℂ → ℂ := fun t => D.eval (f t).1 * (f t).2 - 1
  have hfa : AnalyticOnNhd ℂ f (ball (0 : ℂ) R) :=
    (show DifferentiableOn ℂ f (ball (0 : ℂ) R) from
      fun t ht => (hf t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  have hf0 := hfa 0 (mem_ball_self hR)
  have hz : AnalyticAt ℂ (fun t => (f t).1) 0 :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (f 0)).comp hf0
  have hy : AnalyticAt ℂ (fun t => (f t).2) 0 :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (f 0)).comp hf0
  have hA : AnalyticAt ℂ A 0 :=
    (((hz.aeval_polynomial D.derivative).neg).mul (hz.aeval_polynomial N)).mul (hy.pow 2)
  have hu (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : HasDerivAt u (A t * u t) t := by
    have hz' := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
    have hy' := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
    have hd := ((D.hasDerivAt (f t).1).comp t hz').mul hy'
    convert hd.sub_const 1 using 1 <;> dsimp [u, A, rationalLiftVectorField]
    ring
  have H := holomorphic_linear_ode_zero A u (ball (0 : ℂ) R) isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR) hA hu
    (by simp only [u, h0, sub_self])
  intro t ht
  exact sub_eq_zero.mp (H t ht)

theorem rationalLift_scalar_equation (N D : ℂ[X]) (f : ℂ → ℂ × ℂ)
    (R : ℝ) (hR : 0 < R)
    (hf : ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt f (rationalLiftVectorField N D (f t)) t)
    (h0 : D.eval (f 0).1 * (f 0).2 = 1) :
    ∀ t ∈ ball (0 : ℂ) R,
      D.eval (f t).1 ≠ 0 ∧ (f t).2 = (D.eval (f t).1)⁻¹ ∧
      HasDerivAt (fun s => (f s).1) (N.eval (f t).1 / D.eval (f t).1) t := by
  intro t ht
  have H := rationalLift_invariant N D f R hR hf h0 t ht
  have hD : D.eval (f t).1 ≠ 0 := by
    intro h
    simp only [h, zero_mul, zero_ne_one] at H
  have hy : (f t).2 = (D.eval (f t).1)⁻¹ := by
    apply (mul_left_cancel₀ hD)
    rw [H, mul_inv_cancel₀ hD]
  refine ⟨hD, hy, ?_⟩
  simpa only [rationalLiftVectorField, hy, div_eq_mul_inv]
    using! (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)

/-- Uniform local existence for a rational field when the lifted initial
states are bounded. This avoids assuming the rational field is entire. -/
theorem exists_uniform_rational_flow (N D : ℂ[X]) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∀ z : ℂ, D.eval z ≠ 0 → ‖(z, (D.eval z)⁻¹)‖ ≤ B →
      ∃ f : ℂ → ℂ, f 0 = z ∧
        ∀ t ∈ ball (0 : ℂ) r, D.eval (f t) ≠ 0 ∧
          HasDerivAt f (N.eval (f t) / D.eval (f t)) t := by
  obtain ⟨r, hr, h⟩ := exists_uniform_holomorphic_ode_radius
    (rationalLiftVectorField N D) (analytic_rationalLiftVectorField N D) B hB
  refine ⟨r, hr, fun z hz hbound => ?_⟩
  obtain ⟨γ, hγ0, hγ⟩ := h (z, (D.eval z)⁻¹) hbound
  have hinit : D.eval (γ 0).1 * (γ 0).2 = 1 := by
    simpa only [hγ0] using mul_inv_cancel₀ hz
  refine ⟨fun t => (γ t).1, by simp only [hγ0], fun t ht => ?_⟩
  have H := rationalLift_scalar_equation N D γ r hr hγ hinit t ht
  exact ⟨H.1, H.2.2⟩

end EHP
