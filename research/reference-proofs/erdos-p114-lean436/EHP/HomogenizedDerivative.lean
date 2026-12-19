module

public import EHP.ExteriorQuotientIdentity

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set
open scoped Topology

namespace EHP

theorem homogenizedAlong_derivative
    (Q : ℂ[X]) (hQ : 0 < Q.natDegree) (g : ℂ → ℂ)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) (ht0 : t ≠ 0) :
    t * deriv (fun s => bivariateEval (homogenizedPolynomial Q) s (g s)) t =
      (Q.natDegree : ℂ) * bivariateEval (homogenizedPolynomial Q) t (g t) -
        bivariateEval (homogenizedPolynomial Q.derivative) t (g t) * exteriorJacobian g t := by
  have he : (fun s => bivariateEval (homogenizedPolynomial Q) s (g s)) =ᶠ[𝓝 t]
      (fun s => s ^ Q.natDegree * Q.eval (g s / s)) := by
    filter_upwards [eventually_ne_nhds ht0] with s hs
    exact homogenizedPolynomial_eval_nonzero Q s (g s) hs
  have hf : HasDerivAt (fun s : ℂ => g s / s) ((deriv g t * t - g t) / t ^ 2) t := by
    simpa only [Pi.div_apply, id_eq, mul_one] using!
      ((hga t ht).differentiableAt.hasDerivAt.div (hasDerivAt_id t) ht0)
  have hd := ((hasDerivAt_id t).pow Q.natDegree).mul
    ((Q.hasDerivAt (g t / t)).comp (h := fun s : ℂ => g s / s) t hf)
  have hder := (hd.congr_of_eventuallyEq he).deriv
  rw [hder, homogenizedPolynomial_eval_nonzero Q t (g t) ht0,
    homogenizedPolynomial_eval_nonzero Q.derivative t (g t) ht0, natDegree_derivative]
  simp only [Function.comp_def, Pi.pow_apply, id_eq, mul_one, exteriorJacobian]
  have htp : t ^ Q.natDegree = t ^ (Q.natDegree - 1) * t := by
    conv_lhs => rw [← Nat.sub_add_cancel hQ, pow_succ]
  rw [htp]
  field_simp [ht0]
  ring

theorem homogenized_C_mul (Q : ℂ[X]) (c t y : ℂ) :
    bivariateEval (homogenizedPolynomial (C c * Q)) t y =
      c * bivariateEval (homogenizedPolynomial Q) t y := by
  simp only [homogenizedPolynomial_eval, mul_scaleRoots_of_noZeroDivisors,
    scaleRoots_C, eval_mul, eval_C]

theorem weighted_first_coefficient_eq (p : ℂ[X]) (g H : ℂ → ℂ) (t : ℂ) :
    weightedExteriorFunction (C (1 / 2 : ℂ) * (deformationQuotient p).derivative) g H t =
      bivariateEval (homogenizedPolynomial (deformationQuotient p).derivative) t (g t) * H t / 2 := by
  rw [weightedExteriorFunction, homogenized_C_mul]
  ring

end EHP
