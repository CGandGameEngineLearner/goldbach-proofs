module

public import EHP.UnitCircleRealParameter
public import EHP.InverseSpeedAffineTarget
public import EHP.PowerInverseSpeed
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

noncomputable section

open Polynomial Complex Real MeasureTheory Set
open scoped ENNReal NNReal

namespace EHP

theorem cubic_model_integrand_identity (D : ℝ) (hD : 0<D) :
    2/D*(2/Real.sqrt D)^(-(2/3:ℝ))=
      (2:ℝ)^(1/3:ℝ)*D^(-(2/3:ℝ)) := by
  have hs := Real.sqrt_pos.mpr hD
  rw [Real.div_rpow (by norm_num) hs.le,Real.sqrt_eq_rpow,←Real.rpow_mul hD.le]
  norm_num
  have h2 : (2:ℝ)*2^(-(2/3:ℝ))=2^(1/3:ℝ) := by
    calc (2:ℝ)*2^(-(2/3:ℝ))=2^(1:ℝ)*2^(-(2/3:ℝ)) := by rw [Real.rpow_one]
         _=2^((1:ℝ)-(2/3:ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
         _=_ := by norm_num
  have hpow : D⁻¹*(D^(-(1/3:ℝ)))⁻¹=D^(-(2/3:ℝ)) := by
    rw [←Real.rpow_neg hD.le,neg_neg,←Real.rpow_neg_one,←Real.rpow_add hD]
    norm_num
  calc
    2/D*(2^(-(2/3:ℝ))/D^(-(1/3:ℝ)))=
        (2*2^(-(2/3:ℝ)))*(D⁻¹*(D^(-(1/3:ℝ)))⁻¹) := by ring
    _=_ := by rw [h2,hpow]

theorem cubic_model_kernel_integrable :
    Integrable (fun t : ℝ => (1+t^2)^(-(2/3:ℝ))) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E:=ℝ) (μ:=volume) (r:=4/3)
    (by norm_num)
  convert h using 1
  funext t
  norm_num [Real.norm_eq_abs,sq_abs]

/-- A real-line integral for the actual Hausdorff length of the cubic
model, obtained from the full inverse-speed formula. -/
theorem cubic_model_length_real_integral :
    length (model 3)=ENNReal.ofReal ((2:ℝ)^(1/3:ℝ)*
      ∫ t : ℝ, (1+t^2)^(-(2/3:ℝ))) := by
  let P : ℂ[X] := C I*X^3+C (-I)
  have hP : P=C I*model 3 := by
    dsimp only [P,model]
    simp only [map_neg]
    ring
  have hlen : length P=length (model 3) := by
    rw [hP,length_mul_unit (model 3) Complex.norm_I]
  have hd : P.natDegree=3 := by
    dsimp only [P]
    rw [natDegree_add_C,natDegree_C_mul I_ne_zero,natDegree_X_pow]
  have he := length_eq_real_circle_parameter_integral P (by rw [hd]; norm_num)
    I Complex.norm_I (by simp)
  rw [hlen] at he
  have hint (t : ℝ) :
      ENNReal.ofReal (‖I^2-1‖/‖1-I*(t:ℂ)‖^2)*
        inverseSpeed P (unitCircleRealParameter I t)=
      ENNReal.ofReal ((2:ℝ)^(1/3:ℝ)*(1+t^2)^(-(2/3:ℝ))) := by
    have hden := unitCircleRealParameter_real_no_pole I (by simp) t
    have ht : (unitCircleRealParameter I t- -I)/I=2/(1-I*(t:ℂ)) := by
      unfold unitCircleRealParameter
      field_simp
      ring_nf
      simp
    have hn : ‖1-I*(t:ℂ)‖^2=1+t^2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply,pow_two]
    have hnorm : ‖1-I*(t:ℂ)‖=Real.sqrt (1+t^2) := by
      rw [←hn,Real.sqrt_sq (norm_nonneg _)]
    dsimp only [P]
    rw [inverseSpeed_affine_target_unit (X^3) I (-I) _ Complex.norm_I,ht,
      inverseSpeed_X_pow 3 (by norm_num) _ (div_ne_zero (by norm_num) hden),
      norm_div,Complex.norm_ofNat,hnorm]
    norm_num only [Complex.I_sq,show (-1:ℂ)-1= -2 by ring,norm_neg,Complex.norm_ofNat,
      Nat.cast_ofNat,show (3:ℝ)⁻¹-1= -(2/3:ℝ) by norm_num]
    rw [Real.sq_sqrt (by positivity : 0≤1+t^2),←ENNReal.ofReal_mul (by positivity : 0≤2/(1+t^2)),
      cubic_model_integrand_identity _ (by positivity)]
  rw [he]
  simp_rw [hint]
  rw [←ofReal_integral_eq_lintegral_ofReal
    (cubic_model_kernel_integrable.const_mul _) (Filter.Eventually.of_forall (fun _ => by positivity)),
    integral_const_mul]

theorem cubic_model_length_positive_integral :
    length (model 3)=ENNReal.ofReal ((2:ℝ)^(4/3:ℝ)*
      ∫ t in Ioi (0:ℝ), (1+t^2)^(-(2/3:ℝ))) := by
  have he : (∫ t : ℝ, (1+t^2)^(-(2/3:ℝ)))=
      2*∫ t in Ioi (0:ℝ), (1+t^2)^(-(2/3:ℝ)) := by
    calc
      (∫ t : ℝ, (1+t^2)^(-(2/3:ℝ)))=
          ∫ t : ℝ, (1+|t|^2)^(-(2/3:ℝ)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun t => by
          dsimp only
          congr 2
          exact (_root_.sq_abs t).symm)
      _=_ := integral_comp_abs (f:=fun t : ℝ => (1+t^2)^(-(2/3:ℝ)))
  rw [cubic_model_length_real_integral,he]
  congr 1
  rw [←mul_assoc,show (2:ℝ)^(1/3:ℝ)*2=2^(4/3:ℝ) by
    calc (2:ℝ)^(1/3:ℝ)*2=2^(1/3:ℝ)*2^(1:ℝ) := by rw [Real.rpow_one]
         _=2^((1/3:ℝ)+1) := (Real.rpow_add (by norm_num) _ _).symm
         _=_ := by norm_num]

end EHP
