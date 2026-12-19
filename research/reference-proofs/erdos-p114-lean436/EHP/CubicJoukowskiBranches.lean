module

public import EHP.CubicJoukowskiBound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

noncomputable section

open Complex Real

namespace EHP

theorem cubic_cosine_moments (t : ℝ) :
    Real.cos t + Real.cos (t+2*Real.pi/3) + Real.cos (t+4*Real.pi/3) = 0 ∧
    (Real.cos t)^2+(Real.cos (t+2*Real.pi/3))^2+(Real.cos (t+4*Real.pi/3))^2=3/2 := by
  have ha : 2*Real.pi/3=Real.pi-Real.pi/3 := by ring
  have hb : 4*Real.pi/3=Real.pi/3+Real.pi := by ring
  rw [ha,hb, Real.cos_add,Real.cos_add,Real.cos_pi_sub,Real.sin_pi_sub,
    Real.cos_add_pi,Real.sin_add_pi,Real.cos_pi_div_three,Real.sin_pi_div_three]
  constructor
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq t, Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

theorem joukowski_branch_norm (ρ θ : ℝ) (hρ : 0<ρ) :
    ‖(ρ:ℂ)*Complex.exp ((θ:ℂ)*I) -
      (ρ⁻¹:ℝ)*Complex.exp (((-θ:ℝ):ℂ)*I)‖ =
      Real.sqrt (ρ^2+ρ⁻¹^2-2*Real.cos (2*θ)) := by
  have hs : ‖(ρ:ℂ)*Complex.exp ((θ:ℂ)*I) -
      (ρ⁻¹:ℝ)*Complex.exp (((-θ:ℝ):ℂ)*I)‖^2 =
      ρ^2+ρ⁻¹^2-2*Real.cos (2*θ) := by
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply, sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg,
      zero_mul,sub_zero,add_zero]
    rw [Real.cos_two_mul]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq θ,
      mul_nonneg (sq_nonneg (ρ^2-1)) (sq_nonneg (Real.sin θ))]
  rw [← hs,Real.sqrt_sq (norm_nonneg _)]

theorem joukowski_three_branch_sharp (ρ θ : ℝ) (hρ : 1≤ρ) :
    ‖(ρ:ℂ)*Complex.exp ((θ:ℂ)*I) -
      (ρ⁻¹:ℝ)*Complex.exp (((-θ:ℝ):ℂ)*I)‖ +
    ‖(ρ:ℂ)*Complex.exp (((θ+2*Real.pi/3:ℝ):ℂ)*I) -
      (ρ⁻¹:ℝ)*Complex.exp (((-(θ+2*Real.pi/3):ℝ):ℂ)*I)‖ +
    ‖(ρ:ℂ)*Complex.exp (((θ+4*Real.pi/3:ℝ):ℂ)*I) -
      (ρ⁻¹:ℝ)*Complex.exp (((-(θ+4*Real.pi/3):ℝ):ℂ)*I)‖ ≤
      ρ+ρ⁻¹+2*Real.sqrt (ρ^2+ρ⁻¹^2-1) := by
  have hρ0 : 0<ρ := by linarith
  let b := Real.sqrt (ρ^2+ρ⁻¹^2-1)
  have hv : 1≤ρ^2+ρ⁻¹^2-1 := by
    have hh := sq_nonneg (ρ-ρ⁻¹)
    have hprod := mul_inv_cancel₀ hρ0.ne'
    nlinarith
  have hb : 1≤b := by
    apply (Real.le_sqrt (by norm_num : (0:ℝ)≤1) (by linarith : 0≤ρ^2+ρ⁻¹^2-1)).mpr
    simpa using hv
  have hbq : b^2=ρ^2+ρ⁻¹^2-1 := Real.sq_sqrt (by linarith)
  have hab : (ρ+ρ⁻¹)^2=b^2+3 := by nlinarith [mul_inv_cancel₀ hρ0.ne']
  have hm := cubic_cosine_moments (2*θ)
  have hc (v : ℝ) : Real.cos v ∈ Set.Icc (-1:ℝ) 1 :=
    ⟨Real.neg_one_le_cos v,Real.cos_le_one v⟩
  have hh := cubic_three_square_roots_bound (ρ+ρ⁻¹) b
    (Real.cos (2*θ)) (Real.cos (2*θ+2*Real.pi/3)) (Real.cos (2*θ+4*Real.pi/3))
    (by positivity) hb hab (hc _) (hc _) (hc _) hm.1 hm.2
  rw [joukowski_branch_norm ρ θ hρ0, joukowski_branch_norm ρ _ hρ0,
    joukowski_branch_norm ρ _ hρ0]
  have he1 : 2*(θ+2*Real.pi/3)=2*θ+4*Real.pi/3 := by ring
  have he2 : 2*(θ+4*Real.pi/3)=(2*θ+2*Real.pi/3)+2*Real.pi := by ring
  rw [he1,he2,Real.cos_add_two_pi]
  rw [hbq] at hh
  convert hh using 1; ring

/-- Dahlke's simpler upper bound, used in the one-dimensional integrals. -/
theorem joukowski_radial_bound (ρ : ℝ) (hρ : 1≤ρ) :
    ρ+ρ⁻¹+2*Real.sqrt (ρ^2+ρ⁻¹^2-1) ≤ 3*ρ+ρ⁻¹^3 := by
  have hρ0 : 0<ρ := by linarith
  have hs : Real.sqrt (ρ^2+ρ⁻¹^2-1) ≤ ρ-ρ⁻¹/2+ρ⁻¹^3/2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · have hi : 0<ρ⁻¹ := inv_pos.mpr hρ0
      have hi1 : ρ⁻¹≤1 := (inv_le_one₀ hρ0).mpr hρ
      have hi3 : 0≤ρ⁻¹^3 := pow_nonneg hi.le 3
      linarith
    · have he : (ρ-ρ⁻¹/2+ρ⁻¹^3/2)^2-(ρ^2+ρ⁻¹^2-1) =
          (ρ^2-1)^2/(4*ρ^6) := by field_simp; ring
      have hh : 0≤(ρ^2-1)^2/(4*ρ^6) := by positivity
      linarith
  linarith

end EHP

