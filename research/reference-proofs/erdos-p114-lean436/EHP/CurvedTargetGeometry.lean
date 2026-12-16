module

public import EHP.CurvedRayEndpoints
public import EHP.Deformation.MobiusTargetIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

noncomputable section

open Real Complex Set
open scoped Topology ComplexConjugate

namespace EHP

def curvedTargetArm (τ ρ : ℝ) : ℂ :=
  ((ρ*Real.sqrt (1-(τ*ρ)^2) : ℝ) : ℂ) + ((τ*ρ^2 : ℝ) : ℂ)*I

theorem curvedTargetArm_norm (τ ρ : ℝ) (hρ : 0 ≤ ρ) (hτρ : |τ*ρ| ≤ 1) :
    ‖curvedTargetArm τ ρ‖ = ρ := by
  have hd : 0 ≤ 1-(τ*ρ)^2 := by nlinarith [sq_abs (τ*ρ), abs_nonneg (τ*ρ)]
  have hs := Real.sq_sqrt hd
  apply (sq_eq_sq₀ (norm_nonneg _) hρ).mp
  simp only [curvedTargetArm, Complex.sq_norm, Complex.normSq_apply,
    add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, add_zero, zero_add, sub_zero, mul_one]
  linear_combination ρ^2*hs

theorem curvedTargetArm_eq_polar (τ ρ : ℝ) (hτρ : |τ*ρ| ≤ 1) :
    curvedTargetArm τ ρ =
      (ρ : ℂ)*Complex.exp ((Real.arcsin (τ*ρ) : ℂ)*I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arcsin, Real.sin_arcsin (neg_le_of_abs_le hτρ) (le_of_abs_le hτρ)]
  unfold curvedTargetArm
  push_cast
  ring

theorem curvedTargetArm_negative_eq_polar (τ ρ : ℝ) (hτρ : |τ*ρ| ≤ 1) :
    -conj (curvedTargetArm τ ρ) =
      (ρ : ℂ)*Complex.exp (((Real.pi-Real.arcsin (τ*ρ) : ℝ) : ℂ)*I) := by
  rw [curvedTargetArm_eq_polar τ ρ hτρ]
  have he : (((Real.pi-Real.arcsin (τ*ρ) : ℝ) : ℂ)*I) =
      (Real.pi : ℂ)*I - (Real.arcsin (τ*ρ) : ℂ)*I := by push_cast; ring
  rw [he, sub_eq_add_neg, Complex.exp_add, Complex.exp_pi_mul_I,
    map_mul, ← Complex.exp_conj]
  simp only [Complex.conj_ofReal, map_mul, Complex.conj_I]
  ring_nf

theorem curvedTargetArm_hasDerivAt (τ ρ : ℝ)
    (hτ : 0 < τ) (hρ : 0 < ρ) (hρt : ρ < 1/τ) :
    HasDerivAt (curvedTargetArm τ)
      (((1-2*(τ*ρ)^2)/Real.sqrt (1-(τ*ρ)^2) : ℝ) + ((2*τ*ρ : ℝ) : ℂ)*I) ρ := by
  have hy : 0 ≤ τ*ρ := by positivity
  have hy1 : τ*ρ < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hρt]
  have hd : 0 < 1-(τ*ρ)^2 := by nlinarith
  have hg : Real.sqrt (1-(τ*ρ)^2) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hg2 := Real.sq_sqrt hd.le
  have hroot := ((hasDerivAt_const ρ (1 : ℝ)).sub
    (((hasDerivAt_id ρ).const_mul τ).pow 2)).sqrt hd.ne'
  have hreal : HasDerivAt (fun r : ℝ => r*Real.sqrt (1-(τ*r)^2))
      ((1-2*(τ*ρ)^2)/Real.sqrt (1-(τ*ρ)^2)) ρ := by
    have hh := (hasDerivAt_id ρ).mul hroot
    dsimp only [Pi.sub_apply, Pi.pow_apply, id_eq] at hh
    norm_num only [Nat.reduceSub, Nat.cast_ofNat, pow_one, zero_sub, mul_one, one_mul] at hh
    convert! hh using 1
    simp only [mul_pow] at hg hg2 ⊢
    field_simp [hg]
    nlinarith only [hg2]
  have himag : HasDerivAt (fun r : ℝ => τ*r^2) (2*τ*ρ) ρ := by
    convert! ((hasDerivAt_id ρ).pow 2).const_mul τ using 1; simp; ring
  exact hreal.ofReal_comp.add (himag.ofReal_comp.mul_const I)

theorem curvedTargetArm_speed (τ ρ : ℝ)
    (hτ : 0 < τ) (hρ : 0 < ρ) (hρt : ρ < 1/τ) :
    ‖deriv (curvedTargetArm τ) ρ‖ = 1/Real.sqrt (1-(τ*ρ)^2) := by
  have hy : 0 ≤ τ*ρ := by positivity
  have hy1 : τ*ρ < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hρt]
  have hd : 0 < 1-(τ*ρ)^2 := by nlinarith
  have hg := Real.sqrt_pos.mpr hd
  have hg2 := Real.sq_sqrt hd.le
  rw [(curvedTargetArm_hasDerivAt τ ρ hτ hρ hρt).deriv]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
    ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero,
    zero_add, sub_zero]
  simp only [← pow_two, div_pow, one_pow]
  simp only [mul_pow] at hg hg2 ⊢
  field_simp [hg.ne']
  rw [hg2]
  ring

/-- The radial parameter used by the scalar kernel describes the
actual Mobius image, not an unrelated comparison curve. -/
theorem curvedTargetArm_eq_mobius (τ ρ : ℝ)
    (hτ : 0 < τ) (hρ : 0 < ρ) (hρt : ρ < 1/τ) :
    mobius ((τ : ℂ)*I) ((ρ/Real.sqrt (1-(τ*ρ)^2) : ℝ) : ℂ) =
      curvedTargetArm τ ρ := by
  have hy : 0 ≤ τ*ρ := by positivity
  have hy1 : τ*ρ < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hρt]
  have hd : 0 < 1-(τ*ρ)^2 := by nlinarith
  have hg := Real.sqrt_pos.mpr hd
  have hg2 := Real.sq_sqrt hd.le
  unfold mobius
  apply (div_eq_iff (imaginary_mobius_real_no_pole τ _)).mpr
  unfold curvedTargetArm
  generalize hgdef : Real.sqrt (1-(τ*ρ)^2) = g at hg hg2 ⊢
  apply Complex.ext
  · simp only [add_re, add_im, mul_re, mul_im, sub_re, sub_im,
      ofReal_re, ofReal_im, I_re, I_im, one_re, one_im, mul_zero, zero_mul,
      sub_zero, zero_sub, add_zero, zero_add, mul_one]
    field_simp [hg.ne']
    nlinarith only [hg2]
  · simp only [add_re, add_im, mul_re, mul_im, sub_re, sub_im,
      ofReal_re, ofReal_im, I_re, I_im, one_re, one_im, mul_zero, zero_mul,
      sub_zero, zero_sub, add_zero, zero_add, mul_one]
    field_simp [hg.ne']
    ring

end EHP
