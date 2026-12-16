module

public import EHP.ExteriorTransportRemainder
public import EHP.AnalyticTaylorSeries

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set
open scoped Topology

namespace EHP

theorem weightedExteriorAtDegree_raise_coefficient (B:ℂ[X]) (m n:ℕ)
    (hB:B.natDegree≤m) (g H:ℂ→ℂ) (hg0:g 0=1) (hH0:H 0=1)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1)) :
    iteratedDeriv n (weightedExteriorAtDegree B (n+m) g H) 0/(n.factorial:ℂ)=
      B.coeff m := by
  rw [←analyticTaylorSeries_coeff,weightedExteriorAtDegree_raise B m n hB g H,
    analyticTaylorSeries_mul (fun t:ℂ=>t^n) (weightedExteriorAtDegree B m g H)
      (analyticAt_id.pow n)
      (weightedExteriorAtDegree_analytic B m g H hga hHa 0 (mem_ball_self zero_lt_one)),
    analyticTaylorSeries_pow (fun t:ℂ=>t) analyticAt_id n,analyticTaylorSeries_id,
    PowerSeries.coeff_X_pow_mul']
  simp only [le_refl,ite_true,Nat.sub_self,analyticTaylorSeries_coeff_zero,
    weightedExteriorAtDegree_zero B m g H hg0 hH0]

theorem exterior_transport_coefficient (p B:ℂ[X]) (hn:2≤p.natDegree)
    (m:ℕ) (hB:B.natDegree≤m) (g H:ℂ→ℂ)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t) :
    iteratedDeriv p.natDegree
      (weightedExteriorAtDegree (sourceSqrtTransport (deformationQuotient p) B)
        (p.natDegree+m) g H) 0/(p.natDegree.factorial:ℂ)=
      ((m:ℂ)/p.natDegree+((p.natDegree:ℂ)+1)/(2*p.natDegree)-1)*
      (iteratedDeriv p.natDegree (weightedExteriorAtDegree B m g H) 0/
        (p.natDegree.factorial:ℂ)) := by
  obtain ⟨K,hKa,he⟩ := exterior_transport_remainder p B hn m hB g H hga hg hH0 hHa hH
  let W := weightedExteriorAtDegree B m g H
  let n := p.natDegree
  have hWa := weightedExteriorAtDegree_analytic B m g H hga hHa 0 (mem_ball_self zero_lt_one)
  have hmain : AnalyticAt ℂ (fun t=>
      ((m:ℂ)/n+((n:ℂ)+1)/(2*n))*W t-t*deriv W t/n) 0 := by
    simpa only [Pi.sub_apply,Pi.mul_apply,Pi.div_apply,id_eq] using!
      (analyticAt_const.mul hWa).sub ((analyticAt_id.mul hWa.deriv).div_const)
  have hc := coefficient_of_analytic_power_remainder n (n+2) (by omega)
    _ _ K hmain hKa he
  have hleft : AnalyticAt ℂ (fun t=>((m:ℂ)/n+((n:ℂ)+1)/(2*n))*W t) 0 :=
    analyticAt_const.mul hWa
  rw [hc,iteratedDeriv_fun_sub hleft.contDiffAt
    (show AnalyticAt ℂ (fun t=>t*deriv W t/n) 0 from
      (analyticAt_id.mul hWa.deriv).div_const).contDiffAt,
    iteratedDeriv_const_mul_field,iteratedDeriv_div_const,
    iteratedDeriv_id_mul_deriv_zero n W hWa]
  have hn0 : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr (by dsimp [n]; omega)
  change _=(((m:ℂ)/n+((n:ℂ)+1)/(2*n)-1)*
    (iteratedDeriv n W 0/(n.factorial:ℂ)))
  field_simp [hn0]
  ring

end EHP
