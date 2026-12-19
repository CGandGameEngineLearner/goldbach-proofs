module

public import EHP.CubicFibers
public import EHP.CubicJoukowskiBranches

@[expose] public section

noncomputable section

open Polynomial Complex Set
open scoped ENNReal NNReal BigOperators

namespace EHP

theorem cubic_root_branch_sum_bound (u : ℂ) (hu : 1≤‖u‖) :
    (∑ j : Fin 3,
      ‖u*Complex.exp (2*Real.pi*I/3)^(j:ℕ)-
        (u*Complex.exp (2*Real.pi*I/3)^(j:ℕ))⁻¹‖) ≤
      3*‖u‖+‖u‖⁻¹^3 := by
  let ρ := ‖u‖
  let θ := u.arg
  have hρ : 1≤ρ := hu
  have hpolar : u=(ρ:ℂ)*Complex.exp ((θ:ℂ)*I) :=
    (Complex.norm_mul_exp_arg_mul_I u).symm
  have he (j : Fin 3) :
      u*Complex.exp (2*Real.pi*I/3)^(j:ℕ)=
      (ρ:ℂ)*Complex.exp (((θ+2*Real.pi*(j:ℕ)/3:ℝ):ℂ)*I) := by
    rw [hpolar,←Complex.exp_nat_mul,mul_assoc,←Complex.exp_add]
    congr 2
    push_cast
    ring
  have hi (t : ℝ) : ((ρ:ℂ)*Complex.exp ((t:ℂ)*I))⁻¹=
      (ρ⁻¹:ℝ)*Complex.exp (((-t:ℝ):ℂ)*I) := by
    rw [mul_inv_rev,←Complex.exp_neg]
    push_cast
    ring
  simp_rw [he,hi]
  rw [Fin.sum_univ_three]
  norm_num only [Fin.val_zero,Fin.val_one,Fin.val_two,Nat.cast_zero,Nat.cast_one,
    Nat.cast_ofNat,mul_zero,mul_one,zero_div,add_zero]
  have h2 : θ+2*Real.pi*2/3=θ+4*Real.pi/3 := by ring
  rw [h2]
  exact (joukowski_three_branch_sharp ρ θ hρ).trans (joukowski_radial_bound ρ hρ)

/-- A pointwise upper bound for the speed of the full cubic fibre.
All factors in the denominator are nonzero at a regular value. -/
theorem cubic_inverse_speed_bound (ζ b u : ℂ) (hζ : ζ≠0)
    (hu : 1≤‖u‖) (hu6 : u^6≠1) :
    inverseSpeed (cubicNormalPolynomial ζ b) (b+ζ^3*(u^3+u⁻¹^3)) ≤
      ENNReal.ofReal ((3*‖u‖+‖u‖⁻¹^3)/(3*‖ζ‖^2*‖u^3-u⁻¹^3‖)) := by
  have hu0 : u≠0 := norm_pos_iff.mp (by linarith)
  rw [cubic_joukowski_inverse_speed ζ b u (Complex.exp (2*Real.pi*I/3))
    hζ hu0 hu6 (Complex.isPrimitiveRoot_exp 3 (by norm_num))]
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right (cubic_root_branch_sum_bound u hu) (by positivity)

end EHP
