module

public import EHP.SeparatedRootProduct

@[expose] public section

noncomputable section

open Polynomial Finset Complex

namespace EHP

theorem betaRootIntegral_lower_bound (m q:ℕ) (hm:223≤m)
    (hmq:223*(q+1)≤33*m) (ξ:Fin m→ℂ)
    (hR:∀ i,‖ξ i‖≤(577/1000:ℝ)) (hS:∑ i,‖ξ i‖≤(229/100:ℝ))
    (z:ℂ) (hz:(19/20:ℝ)≤‖z‖) :
    (24/25:ℝ)*‖z‖^m*Real.exp (-(46/5:ℝ))≤‖betaRootIntegral m q ξ z‖ := by
  let a:ℝ:=((m+q+1:ℕ):ℝ)/(m:ℝ)
  have hmpos:0<m:=by omega
  have hmR:0<(m:ℝ):=by exact_mod_cast hmpos
  have ha:0≤a:=by dsimp [a]; positivity
  have hA:a≤(256/223:ℝ):=by
    dsimp [a]
    apply (div_le_iff₀ hmR).mpr
    have hmqR:(223:ℝ)*((q:ℝ)+1)≤33*(m:ℝ):=by exact_mod_cast hmq
    push_cast
    linarith
  have hsep:a*(577/1000:ℝ)<19/20:=by linarith
  have hD:0<(19/20:ℝ)-a*(577/1000):=by linarith
  have hW:a*(229/100:ℝ)/((19/20:ℝ)-a*(577/1000))<46/5:=by
    apply (div_lt_iff₀ hD).mpr
    linarith
  obtain ⟨hzero,hsum,hprod⟩:=separated_root_product_bounds m ξ a (577/1000) (19/20)
    (229/100) ha (by norm_num) hsep hR hS z hz
  let w:Fin m→ℂ:=fun i => ((a:ℂ)*ξ i)/(z-(a:ℂ)*ξ i)
  have hw:∑ i,‖w i‖≤(46/5:ℝ):=hsum.trans hW.le
  have herror:=centeredBetaProduct_small_error m q hm hmq w hw
  have hC:(24/25:ℝ)≤‖centeredBetaProduct m q w‖:=by
    have hh:=norm_sub_norm_le (1:ℂ) (centeredBetaProduct m q w)
    rw [norm_one,norm_sub_rev] at hh
    linarith
  have haC:(((m+q+1:ℕ):ℂ)/(m:ℂ))=(a:ℂ):=by dsimp [a]; push_cast; rfl
  have he:=betaRootIntegral_centered m q hmpos ξ z (by simpa only [haC] using hzero)
  simp only [haC] at he
  change betaRootIntegral m q ξ z=(∏ i,(z-(a:ℂ)*ξ i))*centeredBetaProduct m q w at he
  rw [he,norm_mul]
  have hlower:‖z‖^m*Real.exp (-(46/5:ℝ))≤‖∏ i,(z-(a:ℂ)*ξ i)‖:=by
    apply le_trans _ hprod
    gcongr
  calc
    _=(‖z‖^m*Real.exp (-(46/5:ℝ)))*(24/25:ℝ):=by ring
    _≤_:=mul_le_mul hlower hC (by norm_num) (norm_nonneg _)

theorem polynomialHighPart_derivative_lower_bound (F:ℂ[X]) (hF:F.Monic)
    (hn:256≤F.natDegree) (k:ℕ) (hk:2≤k) (hkn:256*k≤33*F.natDegree)
    (ξ:Fin (monicIteratedDerivative F k).natDegree→ℂ)
    (hξ:(List.ofFn ξ:Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (hR:∀ i,‖ξ i‖≤(577/1000:ℝ)) (hS:∑ i,‖ξ i‖≤(229/100:ℝ))
    (z:ℂ) (hz:(19/20:ℝ)≤‖z‖) :
    (24/25:ℝ)*(F.natDegree:ℝ)*‖z‖^(F.natDegree-1)*Real.exp (-(46/5:ℝ))≤
      ‖(polynomialHighPart F k).derivative.eval z‖ := by
  have hkn':k≤F.natDegree:=by omega
  have hdeg: (monicIteratedDerivative F k).natDegree=F.natDegree-k:=
    monicIteratedDerivative_natDegree F hF k hkn'
  have hm:223≤(monicIteratedDerivative F k).natDegree:=by rw [hdeg]; omega
  have hmq:223*((k-2)+1)≤33*(monicIteratedDerivative F k).natDegree:=by rw [hdeg]; omega
  have hzpos:0<‖z‖:=lt_of_lt_of_le (by norm_num) hz
  have h0:=betaRootIntegral_lower_bound _ (k-2) hm hmq ξ hR hS z hz
  rw [polynomialHighPart_derivative_beta F hF k hk hkn' ξ hξ z (norm_pos_iff.mp hzpos),
    norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
  have hh:=mul_le_mul_of_nonneg_left h0
    (show 0≤(F.natDegree:ℝ)*‖z‖^(k-1) by positivity)
  refine le_trans ?_ hh
  rw [show F.natDegree-1=k-1+(monicIteratedDerivative F k).natDegree by omega,pow_add]
  ring_nf
  exact le_rfl

theorem polynomialHighPart_derivative_ne_zero_outside (F:ℂ[X]) (hF:F.Monic)
    (hn:256≤F.natDegree) (k:ℕ) (hk:2≤k) (hkn:256*k≤33*F.natDegree)
    (ξ:Fin (monicIteratedDerivative F k).natDegree→ℂ)
    (hξ:(List.ofFn ξ:Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (hR:∀ i,‖ξ i‖≤(577/1000:ℝ)) (hS:∑ i,‖ξ i‖≤(229/100:ℝ))
    (z:ℂ) (hz:(19/20:ℝ)≤‖z‖) :
    (polynomialHighPart F k).derivative.eval z≠0 := by
  have hlower:=polynomialHighPart_derivative_lower_bound F hF hn k hk hkn ξ hξ hR hS z hz
  have hzpos:0<‖z‖:=lt_of_lt_of_le (by norm_num) hz
  have hnpos:0<(F.natDegree:ℝ):=by exact_mod_cast (by omega:0<F.natDegree)
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hlower)

end EHP
