module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

noncomputable section

open Real MeasureTheory Set
open scoped ENNReal

namespace EHP

theorem lintegral_positive_square_parameter (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioi (0:ℝ), g x)=
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2*t)*g (t^2) := by
  have him : (fun t : ℝ => t^2) '' Ioi (0:ℝ)=Ioi (0:ℝ) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact sq_pos_of_pos ht
    · intro hx
      exact ⟨Real.sqrt x,Real.sqrt_pos.mpr hx,Real.sq_sqrt hx.le⟩
  have hi : InjOn (fun t : ℝ => t^2) (Ioi 0) := by
    intro s hs t ht he
    exact (sq_eq_sq₀ (le_of_lt hs) (le_of_lt ht)).mp he
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f:=fun t : ℝ => t^2) (f':=fun t : ℝ => 2*t)
    (fun t _ => by simpa only [Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one] using
      (hasDerivAt_pow 2 t).hasDerivWithinAt (s:=Ioi (0:ℝ)))
    hi g
  rw [him] at he
  rw [he]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [abs_of_pos (mul_pos (by norm_num) ht)]

theorem lintegral_negative_square_parameter (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Iio (0:ℝ), g x)=
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2*t)*g (-t^2) := by
  have him : (fun t : ℝ => -t^2) '' Ioi (0:ℝ)=Iio (0:ℝ) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact neg_neg_of_pos (sq_pos_of_pos ht)
    · intro hx
      refine ⟨Real.sqrt (-x),Real.sqrt_pos.mpr (neg_pos.mpr hx),?_⟩
      dsimp only
      rw [Real.sq_sqrt (neg_nonneg.mpr (le_of_lt hx)),neg_neg]
  have hi : InjOn (fun t : ℝ => -t^2) (Ioi 0) := by
    intro s hs t ht he
    exact (sq_eq_sq₀ (le_of_lt hs) (le_of_lt ht)).mp (neg_injective he)
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f:=fun t : ℝ => -t^2) (f':=fun t : ℝ => -(2*t))
    (fun t _ => by
      have hd : HasDerivAt (fun x : ℝ => -x^2) (-(2*t)) t := by
        convert (hasDerivAt_pow 2 t).neg using 1; simp
      exact hd.hasDerivWithinAt)
    hi g
  rw [him] at he
  rw [he]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [abs_neg,abs_of_pos (mul_pos (by norm_num) ht)]

theorem lintegral_real_square_halves (g : ℝ → ℝ≥0∞) :
    (∫⁻ x : ℝ, g x)=
      (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2*t)*g (t^2))+
      (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2*t)*g (-t^2)) := by
  have he := lintegral_add_compl (μ:=volume) g (measurableSet_Ioi (a:=(0:ℝ)))
  rw [compl_Ioi,←setLIntegral_congr (Iio_ae_eq_Iic (a:=(0:ℝ)))] at he
  rw [lintegral_positive_square_parameter,lintegral_negative_square_parameter] at he
  exact he.symm

theorem lintegral_reciprocal_tail (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioi (1:ℝ), g x)=
      ∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (t⁻¹^2)*g t⁻¹ := by
  have him : (fun t : ℝ => t⁻¹) '' Ioo (0:ℝ) 1=Ioi (1:ℝ) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact (one_lt_inv₀ ht.1).mpr ht.2
    · intro hx
      have hxp : 0<x := lt_trans zero_lt_one hx
      exact ⟨x⁻¹,⟨inv_pos.mpr hxp,(inv_lt_one₀ hxp).mpr hx⟩,inv_inv x⟩
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f:=fun t : ℝ => t⁻¹) (f':=fun t : ℝ => -(t⁻¹^2))
    (fun t ht => by simpa only [inv_pow] using
      (hasDerivAt_inv ht.1.ne').hasDerivWithinAt (s:=Ioo (0:ℝ) 1)) inv_injective.injOn g
  rw [him] at he
  simpa only [abs_neg,abs_sq] using he

theorem lintegral_positive_reciprocal_symmetry (g : ℝ → ℝ≥0∞)
    (hg : ∀ t ∈ Ioo (0:ℝ) 1, ENNReal.ofReal (t⁻¹^2)*g t⁻¹=g t) :
    (∫⁻ t in Ioi (0:ℝ), g t)=2*∫⁻ t in Ioo (0:ℝ) 1, g t := by
  have hu : Ioc (0:ℝ) 1 ∪ Ioi 1=Ioi (0:ℝ) := Ioc_union_Ioi_eq_Ioi (by norm_num)
  rw [←hu,lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    ←setLIntegral_congr (Ioo_ae_eq_Ioc (a:=(0:ℝ)) (b:=1)),lintegral_reciprocal_tail]
  rw [setLIntegral_congr_fun measurableSet_Ioo hg,two_mul]

end EHP
