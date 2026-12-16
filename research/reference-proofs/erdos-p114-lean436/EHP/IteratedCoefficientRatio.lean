module

public import EHP.MonicIteratedDerivative
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

noncomputable section

open Polynomial Finset

namespace EHP

theorem descFactorial_choose_comm (n k j:ℕ) :
    (n-j).descFactorial k*n.choose j=n.descFactorial k*(n-k).choose j := by
  have h1 := Nat.descFactorial_mul_descFactorial (k := j) (m := j+k) (n := n) (by omega)
  have h2 := Nat.descFactorial_mul_descFactorial (k := k) (m := j+k) (n := n) (by omega)
  simp only [Nat.add_sub_cancel_left,Nat.add_sub_cancel_right] at h1 h2
  rw [Nat.descFactorial_eq_factorial_mul_choose n j] at h1
  rw [Nat.descFactorial_eq_factorial_mul_choose (n-k) j] at h2
  apply Nat.mul_left_cancel (Nat.factorial_pos j)
  calc
    _=(n-j).descFactorial k*(j.factorial*n.choose j) := by ring
    _=n.descFactorial (j+k) := h1
    _=(j.factorial*(n-k).choose j)*n.descFactorial k := h2.symm
    _=_ := by ring

theorem monicIteratedDerivative_coefficient_ratio (F:ℂ[X]) (k j:ℕ)
    (hk:k≤F.natDegree) (hj:j≤F.natDegree-k) :
    ((F.natDegree.choose j:ℂ)/((F.natDegree-k).choose j:ℂ))*
      (monicIteratedDerivative F k).coeff (F.natDegree-k-j)=F.coeff (F.natDegree-j) := by
  have hdf : (F.natDegree.descFactorial k:ℂ)≠0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  have hchoose : ((F.natDegree-k).choose j:ℂ)≠0 := by
    exact_mod_cast (Nat.choose_pos hj).ne'
  have hindex : F.natDegree-k-j+k=F.natDegree-j := by omega
  have he : ((F.natDegree-j).descFactorial k:ℂ)*(F.natDegree.choose j:ℂ)=
      (F.natDegree.descFactorial k:ℂ)*((F.natDegree-k).choose j:ℂ) := by
    exact_mod_cast descFactorial_choose_comm F.natDegree k j
  rw [monicIteratedDerivative,coeff_C_mul,coeff_iterate_derivative,hindex,nsmul_eq_mul]
  field_simp
  linear_combination F.coeff (F.natDegree-j)*he

def polynomialHighPart (F:ℂ[X]) (k:ℕ) : ℂ[X] :=
  ∑ j∈range (F.natDegree-k+1),C (F.coeff (F.natDegree-j))*X^(F.natDegree-j)

theorem polynomialHighPart_reconstruction (F:ℂ[X]) (k:ℕ) (hk:k≤F.natDegree) :
    polynomialHighPart F k=
      ∑ j∈range (F.natDegree-k+1),C (((F.natDegree.choose j:ℂ)/((F.natDegree-k).choose j:ℂ))*
        (monicIteratedDerivative F k).coeff (F.natDegree-k-j))*X^(F.natDegree-j) := by
  unfold polynomialHighPart
  apply Finset.sum_congr rfl
  intro j hj
  rw [monicIteratedDerivative_coefficient_ratio F k j hk (by have := mem_range.mp hj; omega)]

theorem polynomialHighPart_coeff (F:ℂ[X]) (k i:ℕ) (hk:k≤F.natDegree) :
    (polynomialHighPart F k).coeff i = (if k ≤ i then F.coeff i else 0) := by
  unfold polynomialHighPart
  simp only [finsetSum_coeff,coeff_C_mul_X_pow]
  by_cases hi : k ≤ i
  · rw [ite_eq_left hi]
    by_cases hin : i ≤ F.natDegree
    · rw [Finset.sum_eq_single_of_mem (F.natDegree-i) (mem_range.mpr (by omega))]
      · simp [Nat.sub_sub_self hin]
      · intro b hb hbi
        have hbn := mem_range.mp hb
        have hne : F.natDegree-b≠i := by omega
        simp [hne.symm]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      apply Finset.sum_eq_zero
      intro b hb
      have hne : F.natDegree-b≠i := by omega
      simp [hne.symm]
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro b hb
    have hbn := mem_range.mp hb
    have hne : F.natDegree-b≠i := by omega
    simp [hne.symm]

theorem polynomialHighPart_remainder_degree (F:ℂ[X]) (k:ℕ) (hk:k≤F.natDegree) :
    (F-polynomialHighPart F k).degree<k := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  rw [coeff_sub,polynomialHighPart_coeff F k i hk,ite_eq_left hi,sub_self]

end EHP
