module

public import EHP.WeightedSampledFourier
public import EHP.ExteriorModeContinuity

@[expose] public section

noncomputable section

open Polynomial Complex Real MeasureTheory Set Metric Filter
open scoped Topology ComplexConjugate

namespace EHP

theorem shifted_exponential_real (a ψ t : ℝ) (q : ℕ) :
    (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      ((a:ℂ)*Complex.exp (2*(q:ℂ)*(t:ℂ)*Complex.I))).re =
        a*Real.cos (2*(q:ℝ)*(ψ+t)) := by
  rw [show Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
    ((a:ℂ)*Complex.exp (2*(q:ℂ)*(t:ℂ)*Complex.I))=
    (a:ℂ)*(Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      Complex.exp (2*(q:ℂ)*(t:ℂ)*Complex.I)) by ring,
    ← Complex.exp_add,Complex.re_ofReal_mul,Complex.exp_re]
  norm_num [Complex.mul_re,Complex.mul_im]
  ring_nf
  simp

theorem polynomialExteriorMode_shifted_real (p : ℂ[X]) (k q : ℕ) (ψ : ℝ) (z : ℂ) :
    (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*polynomialExteriorMode p k q z).re =
      ‖p.derivative.eval z/p.eval z‖ * Real.cos (2*(q:ℝ)*
        (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  rw [polynomialExteriorMode,shifted_exponential_real]
  congr 2
  ring

theorem polynomialExteriorMode_cosine_average (p : ℂ[X]) (k q : ℕ) (ψ r : ℝ)
    (hi : CircleIntegrable (polynomialExteriorMode p k q) 0 r) :
    circleAverage (fun z => ‖p.derivative.eval z/p.eval z‖ * Real.cos (2*(q:ℝ)*
      (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r =
    (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      circleAverage (polynomialExteriorMode p k q) 0 r).re := by
  simp_rw [← polynomialExteriorMode_shifted_real p k q ψ]
  have hc : CircleIntegrable (fun z => Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      polynomialExteriorMode p k q z) 0 r := by
    simpa only [Pi.smul_apply,smul_eq_mul] using!
      (hi.const_smul (a := Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)))
  have he := Complex.reCLM.circleAverage_comp_comm hc
  have hs := circleAverage_fun_smul (a := Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I))
    (f := polynomialExteriorMode p k q) (c := 0) (R := r)
  simp only [Function.comp_def,Complex.reCLM_apply] at he
  rw [he]
  simpa only [smul_eq_mul] using congrArg Complex.re hs

theorem polynomial_sampled_circle_fourier (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k : ℕ) (hk : 0 < k) (ψ r : ℝ) (hr : 1 < r) :
    HasSum (fun q : ℕ => (4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))*
      (Complex.exp (2*(q+1:ℕ)*(ψ:ℂ)*Complex.I)*
        circleAverage (polynomialExteriorMode p k (q+1)) 0 r).re)
      (circleAverage (fun z => ‖p.derivative.eval z/p.eval z‖ *
        (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
          (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r) := by
  have hnone (z : ℂ) (hz : z ∈ sphere 0 r) : p.eval z≠0 ∧ p.derivative.eval z≠0 :=
    polynomial_exterior_nonzero p hp hn ξ hξ hunit z
      (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hr)
  have hv : ContinuousOn (fun z => ‖p.derivative.eval z/p.eval z‖) (sphere 0 r) := by
    intro z hz
    exact ((p.derivative.continuous.continuousAt.div p.continuous.continuousAt
      (hnone z hz).1).norm).continuousWithinAt
  have hw : CircleIntegrable (fun z => ‖p.derivative.eval z/p.eval z‖) 0 r :=
    ContinuousOn.circleIntegrable (by linarith) hv
  have hθ : Measurable (fun z : ℂ => ψ-(p.eval z).arg+
      (k:ℝ)*(p.derivative.eval z/p.eval z).arg) := by fun_prop
  have h := weighted_sampled_fourier_circle k hk _ _ 0 r hw hθ
  convert h using 1
  funext q
  have hi : CircleIntegrable (polynomialExteriorMode p k (q+1)) 0 r :=
    ContinuousOn.circleIntegrable (by linarith) ((polynomialExteriorMode_continuous p k (q+1)).mono hnone)
  rw [← polynomialExteriorMode_cosine_average p k (q+1) ψ r hi]
  have hs := circleAverage_fun_smul
    (a := 4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))
    (f := fun z => ‖p.derivative.eval z/p.eval z‖ * Real.cos (2*(q+1:ℕ)*
      (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))) (c := 0) (R := r)
  simp only [smul_eq_mul] at hs
  rw [← hs]
  congr 1
  funext z
  push_cast
  ring

end EHP
