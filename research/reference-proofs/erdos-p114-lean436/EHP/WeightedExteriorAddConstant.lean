module

public import EHP.WeightedExteriorParseval
public import EHP.AnalyticTaylorSeries

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set Filter
open scoped Topology

namespace EHP

theorem weightedExteriorFunction_add_constant (B:ℂ[X]) (hd:0<B.natDegree)
    (c:ℂ) (g H:ℂ→ℂ) :
    weightedExteriorFunction (B+C c) g H =
      fun t=>weightedExteriorFunction B g H t+c*t^B.natDegree*H t := by
  have hl : (B+C c).leadingCoeff=B.leadingCoeff :=
    leadingCoeff_add_of_degree_lt' (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hd))
  funext t
  by_cases ht : t=0
  · subst t
    simp only [weightedExteriorFunction,homogenizedPolynomial_eval,scaleRoots_zero,
      natDegree_add_C,hl,eval_smul,eval_pow,eval_X,smul_eq_mul,zero_pow hd.ne',
      mul_zero,zero_mul,add_zero]
  · simp only [weightedExteriorFunction,homogenizedPolynomial_eval_nonzero _ _ _ ht,
      natDegree_add_C,eval_add,eval_C]
    ring

theorem weightedExteriorFunction_add_constant_coefficient (B:ℂ[X])
    (hd:0<B.natDegree) (c:ℂ) (g H:ℂ→ℂ)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1)) (hH0:H 0=1) :
    iteratedDeriv B.natDegree (weightedExteriorFunction (B+C c) g H) 0 /
      (B.natDegree.factorial:ℂ)=
    iteratedDeriv B.natDegree (weightedExteriorFunction B g H) 0 /
      (B.natDegree.factorial:ℂ)+c := by
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hWa := weightedExteriorFunction_analytic B g H hga hHa 0 h0
  have hTa : AnalyticAt ℂ (fun t:ℂ=>c*t^B.natDegree) 0 :=
    analyticAt_const.mul (analyticAt_id.pow _)
  have hTHa : AnalyticAt ℂ (fun t:ℂ=>c*t^B.natDegree*H t) 0 := by
    simpa only [Pi.mul_apply] using! hTa.mul (hHa 0 h0)
  have he := congrArg (fun f:ℂ→ℂ=>analyticTaylorSeries f)
    (weightedExteriorFunction_add_constant B hd c g H)
  rw [analyticTaylorSeries_add (weightedExteriorFunction B g H)
      (fun t=>c*t^B.natDegree*H t) hWa hTHa,
    analyticTaylorSeries_mul (fun t=>c*t^B.natDegree) H hTa (hHa 0 h0),
    analyticTaylorSeries_mul (fun _=>c) (fun t:ℂ=>t^B.natDegree)
      analyticAt_const (analyticAt_id.pow B.natDegree),
    analyticTaylorSeries_const,analyticTaylorSeries_pow (fun t:ℂ=>t) analyticAt_id B.natDegree,
    analyticTaylorSeries_id] at he
  have hc := congrArg (PowerSeries.coeff B.natDegree) he
  rw [map_add,mul_assoc,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul'] at hc
  simpa only [le_refl,ite_true,Nat.sub_self,analyticTaylorSeries_coeff_zero,hH0,
    mul_one,analyticTaylorSeries_coeff,iteratedDeriv_zero,Nat.factorial_zero,
    Nat.cast_one,div_one,hH0,mul_one] using hc

end EHP
