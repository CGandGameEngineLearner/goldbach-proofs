module

public import EHP.EllipticCoordinates
public import EHP.WeightedRootEnergy

@[expose] public section

noncomputable section

open Real MeasureTheory Set
open scoped Topology ENNReal

namespace EHP

theorem elliptic_derivative_norm (y θ : ℝ) (hy : 0 < y) :
    ‖Complex.sinh ((y : ℂ)+(θ : ℂ)*Complex.I)/2‖^2 =
      ‖ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I)‖ *
        ‖ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I)-1‖ := by
  rw [(ellipticMap_norms y θ hy).1, (ellipticMap_norms y θ hy).2,
    Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, norm_div, div_pow]
  norm_num only [Complex.norm_ofNat]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, mul_one, zero_add]
  have hc := Real.cosh_sq_sub_sinh_sq y
  have hs := Real.sin_sq_add_cos_sq θ
  linear_combination -(Real.cos θ)^2/4*hc + (Real.cosh y)^2/4*hs

theorem two_root_weighted_density (t : ℝ) (z : ℂ) (hz : z ≠ 0) (hz1 : z-1 ≠ 0) :
    ‖z‖*‖z-1‖*weightedRootDefect (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) z =
      ‖z‖+t*‖z-1‖-‖((t : ℂ)+1)*z-t‖ := by
  have he : z*(z-1)*((t : ℂ)/z+1/(z-1)) = ((t : ℂ)+1)*z-t := by
    field_simp
    ring
  have hn := congrArg norm he
  simp only [norm_mul] at hn
  simp only [weightedRootDefect, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero, norm_div, norm_one,
    Complex.real_smul, mul_one_div, Complex.ofReal_one]
  rw [mul_sub, hn]
  have hnr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hnq : ‖z-1‖ ≠ 0 := norm_ne_zero_iff.mpr hz1
  field_simp
  ring

theorem elliptic_weighted_norm_identity (t y θ : ℝ) (hy : 0 < y) :
    (‖ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I)‖ +
        t*‖ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I)-1‖)^2 -
      ‖((t : ℂ)+1)*ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I)-t‖^2 =
        t*(Real.sin θ)^2 := by
  rw [(ellipticMap_norms y θ hy).1, (ellipticMap_norms y θ hy).2,
    ellipticMap_coordinates, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
    mul_zero, zero_mul, mul_one, zero_add, add_zero, sub_zero]
  have hc := Real.cosh_sq_sub_sinh_sq y
  have hs := Real.sin_sq_add_cos_sq θ
  linear_combination -((t+1)^2)*((Real.cos θ)^2-1)/4*hc -
    (((t+1)^2)*(Real.sinh y)^2/4+t)*hs

theorem elliptic_weighted_density_lower (t y θ : ℝ) (ht : 0 < t)
    (hy : 0 < y) (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    t*(Real.sin θ)^2 / ((1+t)*Real.cosh y+(1-t)*Real.cos θ) ≤
      ‖Complex.sinh ((y : ℂ)+(θ : ℂ)*Complex.I)/2‖^2 *
        weightedRootDefect (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ)
          (ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I)) := by
  let z := ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I)
  have hzi : 0 < z.im := ellipticMap_im_pos (by simpa [ellipticStrip] using And.intro hy hθ)
  have hz : z ≠ 0 := by intro h; simp [h] at hzi
  have hz1 : z-1 ≠ 0 := by
    intro h
    have he : z = 1 := sub_eq_zero.mp h
    simp [he] at hzi
  let A : ℝ := ‖z‖+t*‖z-1‖
  let B : ℝ := ‖((t : ℂ)+1)*z-t‖
  have hA : 0 < A := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hz) (by positivity)
  have hid : A^2-B^2 = t*(Real.sin θ)^2 := elliptic_weighted_norm_identity t y θ hy
  have hB : 0 ≤ B := norm_nonneg _
  have hAB : B ≤ A := by nlinarith [mul_nonneg ht.le (sq_nonneg (Real.sin θ))]
  have hden : (1+t)*Real.cosh y+(1-t)*Real.cos θ = 2*A := by
    dsimp [A,z]
    rw [(ellipticMap_norms y θ hy).1, (ellipticMap_norms y θ hy).2]
    ring
  rw [elliptic_derivative_norm y θ hy]
  change _ ≤ ‖z‖*‖z-1‖*weightedRootDefect _ _ z
  rw [two_root_weighted_density t z hz hz1, hden]
  change t*(Real.sin θ)^2/(2*A) ≤ A-B
  apply (div_le_iff₀ (by positivity : 0 < 2*A)).mpr
  nlinarith [sq_nonneg (A-B)]

end EHP
