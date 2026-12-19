module

public import EHP.BivariateDividedDifference
public import EHP.ExteriorGermVariation
public import EHP.ExteriorMultiplierNormalization

@[expose] public section
noncomputable section

open Complex Polynomial Filter Metric Set
open scoped Topology

namespace EHP

/-- The change in the nth inverse coefficient under target translation
and scaling. The square roots are normalized by their value at zero. -/
theorem affine_exterior_nth_coefficient (n : ℕ) (hn : 0<n)
    (p q : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=n) (hdq : q.natDegree=n)
    (a c : ℂ) (ha : a≠0) (has : ‖a‖≤1)
    (hq : ∀ z, q.eval z=(a^n)⁻¹*(p.eval (a*z)-c))
    (g H gq Hq : ℂ → ℂ)
    (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t)
    (hgq0 : gq 0=1) (hgqa : AnalyticOnNhd ℂ gq (ball (0:ℂ) 1))
    (hgq : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial q) t (gq t)=1)
    (hHq0 : Hq 0=1) (hHqa : AnalyticOnNhd ℂ Hq (ball (0:ℂ) 1))
    (hHq : ∀ t∈ball (0:ℂ) 1, Hq t^2=exteriorJacobian gq t) :
    iteratedDeriv n H 0/(n.factorial:ℂ) =
      ((1-(n:ℂ)⁻¹)/2)*c+a^n*(iteratedDeriv n Hq 0/(n.factorial:ℂ)) := by
  let k : ℂ → ℂ := fun t => gq (a*t)
  let J : ℂ → ℂ := fun t => Hq (a*t)
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hk0 : k 0=1 := by simp [k,hgq0]
  have hJ0 : J 0=1 := by simp [J,hHq0]
  have hka : AnalyticAt ℂ k 0 :=
    (hgqa _ (unit_disk_mul_mem has h0)).comp (analyticAt_const.mul analyticAt_id)
  have hJa : AnalyticAt ℂ J 0 :=
    (hHqa _ (unit_disk_mul_mem has h0)).comp (analyticAt_const.mul analyticAt_id)
  have hkp (t : ℂ) (ht : t∈ball 0 1) :
      bivariateEval (homogenizedPolynomial p) t (k t)=1+c*t^n := by
    by_cases ht₀ : t=0
    · simp [ht₀,hk0,homogenizedPolynomial_eval_zero p hp,hn.ne']
    have e := hgq (a*t) (unit_disk_mul_mem has ht)
    rw [homogenizedPolynomial_eval_nonzero _ _ _ (mul_ne_zero ha ht₀),hdq,hq,mul_pow] at e
    have e' : a*(gq (a*t)/(a*t))=k t/t := by dsimp only [k]; field_simp
    rw [e'] at e
    have he : t^n*(p.eval (k t/t)-c)=1 := by
      calc
        _ = (a^n*t^n)*((a^n)⁻¹*(p.eval (k t/t)-c)) := by field_simp
        _ = 1 := e
    rw [homogenizedPolynomial_eval_nonzero _ _ _ ht₀,hdp]
    linear_combination he
  have hsJ : (fun t => J t^2) =ᶠ[𝓝 0] exteriorJacobian k := by
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    have hqt := hHq (a*t) (unit_disk_mul_mem has ht)
    have hder : deriv k t=deriv gq (a*t)*a := by
      simpa only [k,Function.comp_def,id_eq,mul_one] using
        ((hgqa _ (unit_disk_mul_mem has ht)).differentiableAt.hasDerivAt.comp t
          ((hasDerivAt_id t).const_mul a)).deriv
    change Hq (a*t)^2=k t-t*deriv k t
    rw [hqt,exteriorJacobian,hder]
    dsimp only [k]
    ring
  obtain ⟨D,hDa,hD0,hD⟩ := bivariate_analytic_divided_difference (homogenizedPolynomial p)
    g k (hga 0 h0) hka (hg0.trans hk0.symm)
  rw [hg0,homogenizedPolynomial_partial_y_origin p hp,hdp] at hD0
  have hn₀ : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have hD₀ : D 0≠0 := hD0 ▸ hn₀
  let K : ℂ → ℂ := fun t => -c/D t
  have hKa : AnalyticAt ℂ K 0 := analyticAt_const.div hDa hD₀
  have he : (fun t => g t-k t) =ᶠ[𝓝 0] (fun t => t^n*K t) := by
    filter_upwards [isOpen_ball.mem_nhds h0,hDa.continuousAt.eventually_ne hD₀] with t ht hdt
    have hsub := hD t
    rw [hg t ht,hkp t ht] at hsub
    dsimp only [K]
    rw [←mul_div_assoc,eq_div_iff hdt]
    linear_combination -hsub
  have hc := exterior_sqrt_coefficient_of_contact n hn g k H J K
    (hga 0 h0) hka (hHa 0 h0) hJa hKa hH0 hJ0
    (Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hH) hsJ he
  dsimp only [J,K] at hc
  rw [iteratedDeriv_unit_disk_dilation Hq hHqa a has n,hD0] at hc
  have hfac : (1-(n:ℂ))*(-c/(n:ℂ))/2=((1-(n:ℂ)⁻¹)/2)*c := by field_simp; ring
  rw [hfac] at hc
  linear_combination hc

end EHP
