module

public import EHP.CenteredBetaMoments
public import EHP.ElementaryMeanBound
public import EHP.ElementaryExpansion

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Set Filter Finset Complex
open scoped Topology ENNReal

namespace EHP

def centeredBetaProduct (m q:ℕ) (w:Fin m→ℂ) : ℂ :=
  (∫ x in (0:ℝ)..1, (1-(x:ℂ))^q*
    ∏ i, ((x:ℂ)-w i*((m:ℂ)/(m+q+1)-x)))/(natBetaIntegral m q:ℂ)

def centeredBetaGeneratingSum (m q:ℕ) (s:ℝ) : ℝ :=
  ∑ j∈range (m+1), (m.choose j:ℝ)*s^j*centeredBetaMoment m q j

theorem centeredBetaProduct_expansion (m q:ℕ) (w:Fin m→ℂ) :
    centeredBetaProduct m q w=
      ∑ j∈range (m+1),elementaryCoeff univ w j*(-1:ℂ)^j*(centeredBetaMoment m q j:ℂ) := by
  have hcoef : (m:ℂ)/(m+q+1)=((m:ℝ)/(m+q+1):ℝ) := by push_cast; rfl
  have he (x:ℝ) (hx:0<x) : (1-(x:ℂ))^q*
      (∏ i,((x:ℂ)-w i*((m:ℂ)/(m+q+1)-x)))=
      ∑ j∈range (m+1),elementaryCoeff univ w j*(-1:ℂ)^j*(centeredBetaKernel m q j x:ℂ) := by
    have hxC : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
    have hp := elementary_homogeneous_expansion (univ:Finset (Fin m)) w (x:ℂ)
      (-((m:ℂ)/(m+q+1)-x)) hxC
    simp only [card_univ,Fintype.card_fin,mul_neg,← sub_eq_add_neg] at hp
    rw [hp,mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [centeredBetaKernel,ofReal_mul,ofReal_pow,ofReal_sub,ofReal_one,ofReal_div,
      ofReal_add,ofReal_natCast]
    rw [neg_pow]
    ring
  have hi (j:ℕ) : IntervalIntegrable (fun x:ℝ => elementaryCoeff univ w j*(-1:ℂ)^j*
      (centeredBetaKernel m q j x:ℂ)) volume 0 1 :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (centeredBetaKernel_continuous m q j))).intervalIntegrable 0 1
  unfold centeredBetaProduct
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun x hx => he x hx.1),
    intervalIntegral.integral_finsetSum (fun j _ => hi j),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]
  simp only [centeredBetaMoment,ofReal_div]
  ring

theorem centeredBetaGeneratingSum_tail (m q:ℕ) (s:ℝ) :
    centeredBetaGeneratingSum m q s-1=
      ∑ j∈range m,(m.choose (j+1):ℝ)*s^(j+1)*centeredBetaMoment m q (j+1) := by
  unfold centeredBetaGeneratingSum
  rw [Finset.sum_range_succ']
  simp [centeredBetaMoment_zero]

theorem centeredBetaProduct_error_bound (m q:ℕ) (hm:0<m) (w:Fin m→ℂ)
    (W:ℝ) (hW:∑ i,‖w i‖≤W) :
    ‖centeredBetaProduct m q w-1‖≤centeredBetaGeneratingSum m q (W/(m:ℝ))-1 := by
  have he : centeredBetaProduct m q w-1=
      ∑ j∈range m,elementaryCoeff univ w (j+1)*(-1:ℂ)^(j+1)*(centeredBetaMoment m q (j+1):ℂ) := by
    rw [centeredBetaProduct_expansion,Finset.sum_range_succ']
    simp [elementaryCoeff_zero,centeredBetaMoment_zero]
  rw [he,centeredBetaGeneratingSum_tail]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have hj' : j+1≤m := Nat.succ_le_of_lt (mem_range.mp hj)
  have hM := centeredBetaMoment_nonneg m q (j+1) hj'
  have hc := elementaryCoeff_norm_mean_bound hm w (j+1) hj' W hW
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right hc hM

end EHP
