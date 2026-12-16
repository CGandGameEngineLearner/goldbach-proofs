module

public import EHP.InverseBetaMoments

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Set Filter Finset Complex
open scoped Topology ENNReal

namespace EHP

def betaRootIntegral (m q:ℕ) (ξ:Fin m→ℂ) (z:ℂ) : ℂ :=
  (∫ x in (0:ℝ)..1, (1-(x:ℂ))^q*∏ i,(z*(x:ℂ)-ξ i))/(natBetaIntegral m q:ℂ)

theorem betaRootIntegral_expansion (m q:ℕ) (ξ:Fin m→ℂ) (z:ℂ) (hz:z≠0) :
    betaRootIntegral m q ξ z=
      ∑ j∈range (m+1),(-1:ℂ)^j*elementaryCoeff univ ξ j*z^(m-j)*
        (((m+q+1).choose j:ℂ)/(m.choose j:ℂ)) := by
  have he (x:ℝ) (hx:0<x) : (1-(x:ℂ))^q*∏ i,(z*(x:ℂ)-ξ i)=
      ∑ j∈range (m+1),(-1:ℂ)^j*elementaryCoeff univ ξ j*z^(m-j)*
        ((x^(m-j)*(1-x)^q:ℝ):ℂ) := by
    have hxC:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
    have hh:=elementary_homogeneous_expansion (univ:Finset (Fin m)) ξ (z*x) (-1)
      (mul_ne_zero hz hxC)
    simp only [card_univ,Fintype.card_fin,mul_neg_one,← sub_eq_add_neg] at hh
    rw [hh,mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    rw [mul_pow]
    ring
  have hi (j:ℕ) : IntervalIntegrable (fun x:ℝ =>
      (-1:ℂ)^j*elementaryCoeff univ ξ j*z^(m-j)*((x^(m-j)*(1-x)^q:ℝ):ℂ)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  unfold betaRootIntegral
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun x hx => he x hx.1),
    intervalIntegral.integral_finsetSum (fun j _ => hi j),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hj':j≤m:=Nat.le_of_lt_succ (mem_range.mp hj)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]
  change _*(natBetaIntegral (m-j) q:ℂ)/(natBetaIntegral m q:ℂ)=_
  rw [mul_div_assoc]
  have hmom:=congrArg (fun x:ℝ => (x:ℂ)) (natBetaIntegral_raw_moment m q j hj')
  push_cast at hmom
  rw [hmom]

theorem betaRootIntegral_centered (m q:ℕ) (hm:0<m) (ξ:Fin m→ℂ) (z:ℂ)
    (hz:∀ i,z-((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i≠0) :
    betaRootIntegral m q ξ z=
      (∏ i,(z-((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i))*
        centeredBetaProduct m q (fun i =>
          (((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i)/(z-((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i)) := by
  have hmC:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
  have hN:(m:ℂ)+q+1≠0:=by
    have hr:(m:ℝ)+q+1≠0:=by positivity
    exact_mod_cast hr
  have he (x:ℝ) : (1-(x:ℂ))^q*∏ i,(z*(x:ℂ)-ξ i)=
      (∏ i,(z-((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i))*
      ((1-(x:ℂ))^q*∏ i,((x:ℂ)-
        ((((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i)/(z-((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i))*
        ((m:ℂ)/(m+q+1)-x))) := by
    have hp : (∏ i,(z*(x:ℂ)-ξ i))=
        (∏ i,(z-((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i))*
        ∏ i,((x:ℂ)-((((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i)/
          (z-((m+q+1:ℕ):ℂ)/(m:ℂ)*ξ i))*((m:ℂ)/(m+q+1)-x)) := by
      rw [← prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hab : (((m+q+1:ℕ):ℂ)/(m:ℂ))*((m:ℂ)/(m+q+1))=1 := by
        push_cast
        field_simp
      have hzi:=hz i
      rw [mul_sub,← mul_assoc, mul_div_cancel₀ _ hzi]
      linear_combination (ξ i)*hab
    rw [hp]
    ring
  unfold betaRootIntegral centeredBetaProduct
  rw [intervalIntegral.integral_congr (fun x _ => he x),intervalIntegral.integral_const_mul]
  ring

end EHP
