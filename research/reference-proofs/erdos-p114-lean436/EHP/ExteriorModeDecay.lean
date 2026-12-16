module

public import EHP.ExteriorModeIdentity

@[expose] public section

noncomputable section

open Polynomial Complex Real MeasureTheory Set Metric
open scoped ComplexConjugate

namespace EHP

theorem polynomialExteriorMode_average_kernel (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (H : ℂ → ℂ) (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 1 < r) :
    circleAverage (polynomialExteriorMode p k q) 0 r=
      ((p.natDegree:ℂ)/(r:ℂ))*circleAverage (exteriorModeKernel ξ H k q r) 0 1 := by
  calc
    _ = circleAverage (fun w : ℂ => ((p.natDegree:ℂ)/(r:ℂ))*
        exteriorModeKernel ξ H k q r w) 0 1 := by
      rw [circleAverage_eq_circleAverage_zero_one]
      apply circleAverage_congr_sphere
      intro w hw
      have hwn : ‖w‖=1 := by simpa only [abs_one,mem_sphere_zero_iff_norm] using hw
      simpa only [add_zero] using polynomialExteriorMode_kernel p hp hn ξ hξ hunit H hH k q r hr w hwn
    _ = _ := by simpa only [smul_eq_mul] using
        (circleAverage_fun_smul (a := (p.natDegree:ℂ)/(r:ℂ))
          (f := exteriorModeKernel ξ H k q r) (c := 0) (R := 1))

theorem polynomialExteriorMode_decay (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k q : ℕ) (r : ℝ) (hr : 2 ≤ r) :
    ‖circleAverage (polynomialExteriorMode p k q) 0 r‖ ≤
      4*(p.natDegree:ℝ)/r*((95/117:ℝ)*(2/r)^2)^((p.natDegree+k)*q) := by
  obtain ⟨H,hH0,hHa,hH⟩ := rootResolvent_square_root hn ξ hunit
  have hHnorm : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖ :=
    fun t ht => (hH t ht).2.2
  rw [polynomialExteriorMode_average_kernel p hp hn ξ hξ hunit H hHnorm k q r (by linarith),
    norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ r)]
  calc
    _ ≤ ((p.natDegree:ℝ)/r)*(4*((95/117:ℝ)*(2/r)^2)^((p.natDegree+k)*q)) :=
      mul_le_mul_of_nonneg_left (exteriorModeKernel_average_decay hn ξ hunit H hHa hHnorm k q r hr)
        (by positivity)
    _ = _ := by ring

end EHP
