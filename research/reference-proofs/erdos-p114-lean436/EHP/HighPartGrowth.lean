module

public import EHP.IteratedCoefficientRatio
public import EHP.RootElementaryCoefficients
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

open Polynomial Finset Set Complex

namespace EHP

theorem high_coefficient_root_bound (F:ℂ[X]) (hF:F.Monic) (k:ℕ) (hk:k<F.natDegree)
    (ξ:Fin (monicIteratedDerivative F k).natDegree→ℂ)
    (hξ:(List.ofFn ξ:Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (j:ℕ) (hj:j≤F.natDegree-k) :
    ‖F.coeff (F.natDegree-j)‖≤(F.natDegree.choose j:ℝ)*
      ((∑ i,‖ξ i‖)/((F.natDegree-k:ℕ):ℝ))^j := by
  let G:=monicIteratedDerivative F k
  have hG:=monicIteratedDerivative_monic F hF k hk.le
  have hdeg:G.natDegree=F.natDegree-k:=monicIteratedDerivative_natDegree F hF k hk.le
  have hGn:0<G.natDegree:=by rw [hdeg]; omega
  have hGj:j≤G.natDegree:=by rw [hdeg]; exact hj
  have hb:=monic_coefficient_root_mean_bound G hG hGn ξ hξ j hGj
  rw [show G.natDegree-j=F.natDegree-k-j by rw [hdeg],
    show G.natDegree.choose j=(F.natDegree-k).choose j by rw [hdeg],
    show (G.natDegree:ℝ)=((F.natDegree-k:ℕ):ℝ) by exact_mod_cast hdeg] at hb
  have hchoose:0<((F.natDegree-k).choose j:ℝ):=by exact_mod_cast Nat.choose_pos hj
  rw [← monicIteratedDerivative_coefficient_ratio F k j hk.le hj,
    norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  calc
    _≤((F.natDegree.choose j:ℝ)/((F.natDegree-k).choose j:ℝ))*
        (((F.natDegree-k).choose j:ℝ)*((∑ i,‖ξ i‖)/((F.natDegree-k:ℕ):ℝ))^j) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _=_:=by field_simp

theorem polynomialHighPart_growth (F:ℂ[X]) (hF:F.Monic) (k:ℕ) (hk:k<F.natDegree)
    (ξ:Fin (monicIteratedDerivative F k).natDegree→ℂ)
    (hξ:(List.ofFn ξ:Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (ρ:ℝ) (hρ:0≤ρ) (z:ℂ) (hz:‖z‖≤ρ) :
    ‖(polynomialHighPart F k).eval z‖≤(ρ+(∑ i,‖ξ i‖)/((F.natDegree-k:ℕ):ℝ))^F.natDegree := by
  let S:=∑ i,‖ξ i‖
  have hS:0≤S:=Finset.sum_nonneg fun i _ => norm_nonneg _
  unfold polynomialHighPart
  rw [eval_finsetSum]
  calc
    _≤∑ j∈range (F.natDegree-k+1),
        ‖(C (F.coeff (F.natDegree-j))*X^(F.natDegree-j)).eval z‖:=by
      exact norm_sum_le (range (F.natDegree-k+1))
        (fun j => (C (F.coeff (F.natDegree-j))*X^(F.natDegree-j)).eval z)
    _≤∑ j∈range (F.natDegree-k+1),(F.natDegree.choose j:ℝ)*
        (S/((F.natDegree-k:ℕ):ℝ))^j*ρ^(F.natDegree-j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hbj:=high_coefficient_root_bound F hF k hk ξ hξ j (by have :=mem_range.mp hj; omega)
      simp only [eval_mul,eval_C,eval_pow,eval_X,norm_mul,norm_pow]
      exact mul_le_mul hbj (by gcongr) (by positivity) (by positivity)
    _≤∑ j∈range (F.natDegree+1),(F.natDegree.choose j:ℝ)*
        (S/((F.natDegree-k:ℕ):ℝ))^j*ρ^(F.natDegree-j) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intros
      positivity
    _=(ρ+S/((F.natDegree-k:ℕ):ℝ))^F.natDegree := by
      rw [add_comm ρ,add_pow]
      apply Finset.sum_congr rfl
      intros
      ring

theorem polynomialHighPart_exponential_growth (F:ℂ[X]) (hF:F.Monic) (k:ℕ) (hk:k<F.natDegree)
    (ξ:Fin (monicIteratedDerivative F k).natDegree→ℂ)
    (hξ:(List.ofFn ξ:Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (ρ:ℝ) (hρ:0<ρ) (z:ℂ) (hz:‖z‖≤ρ) :
    ‖(polynomialHighPart F k).eval z‖≤ρ^F.natDegree*
      Real.exp ((F.natDegree:ℝ)*(∑ i,‖ξ i‖)/(((F.natDegree-k:ℕ):ℝ)*ρ)) := by
  have h0:=polynomialHighPart_growth F hF k hk ξ hξ ρ hρ.le z hz
  let S:=∑ i,‖ξ i‖
  have hS:0≤S:=Finset.sum_nonneg fun i _ => norm_nonneg _
  have hm:0<((F.natDegree-k:ℕ):ℝ):=by exact_mod_cast (by omega:0<F.natDegree-k)
  have he:ρ+S/((F.natDegree-k:ℕ):ℝ)=ρ*(1+S/(((F.natDegree-k:ℕ):ℝ)*ρ)):=by field_simp
  change _≤(ρ+S/((F.natDegree-k:ℕ):ℝ))^F.natDegree at h0
  rw [he,mul_pow] at h0
  refine h0.trans ?_
  have hexp:=Real.add_one_le_exp (S/(((F.natDegree-k:ℕ):ℝ)*ρ))
  have hpow:(1+S/(((F.natDegree-k:ℕ):ℝ)*ρ))^F.natDegree≤
      Real.exp (S/(((F.natDegree-k:ℕ):ℝ)*ρ))^F.natDegree := by
    gcongr
    simpa only [add_comm] using hexp
  have hh:=mul_le_mul_of_nonneg_left hpow (pow_nonneg hρ.le F.natDegree)
  rw [← Real.exp_nat_mul] at hh
  simpa only [S, mul_div_assoc] using hh

theorem exp_six_lt_five_hundred : Real.exp 6<(500:ℝ) := by
  have h1:Real.exp 1<(11/4:ℝ):=Real.exp_one_lt_d9.trans (by norm_num)
  have h6:Real.exp 6=(Real.exp 1)^6:=by simp
  rw [h6]
  calc
    _≤(11/4:ℝ)^6:=by gcongr
    _<500:=by norm_num

theorem polynomialHighPart_large_growth (F:ℂ[X]) (hF:F.Monic)
    (hn:256≤F.natDegree) (k:ℕ) (hkn:256*k≤33*F.natDegree)
    (ξ:Fin (monicIteratedDerivative F k).natDegree→ℂ)
    (hξ:(List.ofFn ξ:Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (hS:∑ i,‖ξ i‖<(229/100:ℝ))
    (ρ:ℝ) (hρ:(23/48:ℝ)≤ρ) (z:ℂ) (hz:‖z‖≤ρ) :
    ‖(polynomialHighPart F k).eval z‖<500*ρ^F.natDegree := by
  have hk:k<F.natDegree:=by omega
  have hnR:0<(F.natDegree:ℝ):=by exact_mod_cast (by omega:0<F.natDegree)
  have hm:0<((F.natDegree-k:ℕ):ℝ):=by exact_mod_cast (by omega:0<F.natDegree-k)
  have hρ0:0<ρ:=lt_of_lt_of_le (by norm_num) hρ
  have hratio:(223:ℝ)*F.natDegree≤256*((F.natDegree-k:ℕ):ℝ):=by
    exact_mod_cast (by omega:223*F.natDegree≤256*(F.natDegree-k))
  have he:(F.natDegree:ℝ)*(∑ i,‖ξ i‖)/(((F.natDegree-k:ℕ):ℝ)*ρ)<6:=by
    apply (div_lt_iff₀ (mul_pos hm hρ0)).mpr
    have hs:=mul_lt_mul_of_pos_left hS hnR
    have hr:=mul_le_mul_of_nonneg_left hρ hm.le
    nlinarith
  have hb:=polynomialHighPart_exponential_growth F hF k hk ξ hξ ρ hρ0 z hz
  have hexp:Real.exp ((F.natDegree:ℝ)*(∑ i,‖ξ i‖)/(((F.natDegree-k:ℕ):ℝ)*ρ))<500:=
    (Real.exp_lt_exp.mpr he).trans exp_six_lt_five_hundred
  calc
    _≤_:=hb
    _<ρ^F.natDegree*500:=mul_lt_mul_of_pos_left hexp (pow_pos hρ0 F.natDegree)
    _=500*ρ^F.natDegree:=mul_comm _ _

end EHP
