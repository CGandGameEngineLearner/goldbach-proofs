module

public import EHP.HighPartGrowth
public import EHP.BetaRootIntegral

@[expose] public section

noncomputable section

open Polynomial Finset Complex

namespace EHP

theorem polynomialHighPart_derivative_beta (F:ℂ[X]) (hF:F.Monic)
    (k:ℕ) (hk:2≤k) (hkn:k≤F.natDegree)
    (ξ:Fin (monicIteratedDerivative F k).natDegree→ℂ)
    (hξ:(List.ofFn ξ:Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (z:ℂ) (hz:z≠0) :
    (polynomialHighPart F k).derivative.eval z=
      (F.natDegree:ℂ)*z^(k-1)*
        betaRootIntegral (monicIteratedDerivative F k).natDegree (k-2) ξ z := by
  let G:=monicIteratedDerivative F k
  have hG:=monicIteratedDerivative_monic F hF k hkn
  have hdeg:G.natDegree=F.natDegree-k:=monicIteratedDerivative_natDegree F hF k hkn
  have hN:G.natDegree+(k-2)+1=F.natDegree-1:=by omega
  rw [polynomialHighPart_reconstruction F k hkn,derivative_sum,eval_finsetSum,
    betaRootIntegral_expansion _ _ ξ z hz,mul_sum]
  simp only [derivative_C_mul_X_pow,eval_mul,eval_C,eval_pow,eval_X]
  rw [show range (F.natDegree-k+1)=range (G.natDegree+1) by rw [hdeg]]
  apply Finset.sum_congr rfl
  intro j hj
  have hj':j≤G.natDegree:=Nat.le_of_lt_succ (mem_range.mp hj)
  have hchoose:(G.natDegree.choose j:ℂ)≠0:=by exact_mod_cast (Nat.choose_pos hj').ne'
  have hbin:((F.natDegree-1).choose j:ℂ)*(F.natDegree:ℂ)=
      (F.natDegree.choose j:ℂ)*((F.natDegree-j:ℕ):ℂ) := by
    have hh:=Nat.choose_mul_succ_eq (F.natDegree-1) j
    rw [Nat.sub_add_cancel (by omega:1≤F.natDegree)] at hh
    exact_mod_cast hh
  change ((F.natDegree.choose j:ℂ)/((F.natDegree-k).choose j:ℂ))*
    G.coeff (F.natDegree-k-j)*((F.natDegree-j:ℕ):ℂ)*z^(F.natDegree-j-1)=_
  rw [show F.natDegree-k-j=G.natDegree-j by rw [hdeg],
    show (F.natDegree-k).choose j=G.natDegree.choose j by rw [hdeg],
    monic_root_elementary_coeff G hG ξ hξ j hj',
    show F.natDegree-j-1=(k-1)+(G.natDegree-j) by omega,pow_add]
  change _=(F.natDegree:ℂ)*z^(k-1)*
    ((-1:ℂ)^j*elementaryCoeff univ ξ j*z^(G.natDegree-j)*
      (((G.natDegree+(k-2)+1).choose j:ℂ)/(G.natDegree.choose j:ℂ)))
  rw [hN]
  field_simp
  linear_combination -(elementaryCoeff univ ξ j)*hbin

end EHP
