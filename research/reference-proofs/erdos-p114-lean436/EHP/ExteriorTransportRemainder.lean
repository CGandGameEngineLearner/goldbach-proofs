module

public import EHP.WeightedExteriorDerivative
public import EHP.ExteriorFirstCoefficient
public import EHP.Deformation.SqrtJetAlgebra

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set
open scoped Topology

namespace EHP

theorem exterior_transport_identity (p B:ℂ[X]) (hn:2≤p.natDegree)
    (m:ℕ) (hB:B.natDegree≤m) (g H:ℂ→ℂ)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t)
    (t:ℂ) (ht:t∈ball (0:ℂ) 1) (ht0:t≠0) (hHt:H t≠0) :
    weightedExteriorAtDegree (sourceSqrtTransport (deformationQuotient p) B)
      (p.natDegree+m) g H t =
    bivariateEval (homogenizedPolynomial (deformationQuotient p)) t (g t)/H t^2 *
      ((m:ℂ)*weightedExteriorAtDegree B m g H t-
        t*deriv (weightedExteriorAtDegree B m g H) t+
        t*weightedExteriorAtDegree B m g H t*deriv H t/H t) +
    weightedExteriorFunction (C (1/2:ℂ)*(deformationQuotient p).derivative) g H t *
      weightedExteriorAtDegree B m g H t/H t := by
  have hd := weightedExteriorAtDegree_derivative B m hB g H hga hHa t ht ht0
  have hD : (m:ℂ)*weightedExteriorAtDegree B m g H t-
      t*deriv (weightedExteriorAtDegree B m g H) t+
      t*weightedExteriorAtDegree B m g H t*deriv H t/H t =
      t^m*B.derivative.eval (g t/t)*H t^3/t := by
    rw [hd,←hH t ht,weightedExteriorAtDegree_nonzero B m hB g H t ht0,pow_succ]
    field_simp [ht0,hHt]
    ring
  rw [hD,weightedExteriorAtDegree_nonzero _ _
    (sourceSqrtTransport_natDegree _ _ p.natDegree m
      (deformationQuotient_natDegree p (by omega)).le hB) g H t ht0,
    homogenizedPolynomial_eval_nonzero _ t (g t) ht0,
    deformationQuotient_natDegree p (by omega),
    weightedExteriorFunction,homogenizedPolynomial_eval_nonzero _ t (g t) ht0,
    natDegree_C_mul (by norm_num : (1/2:ℂ)≠0),natDegree_derivative,
    deformationQuotient_natDegree p (by omega),Nat.add_sub_cancel,
    weightedExteriorAtDegree_nonzero B m hB g H t ht0]
  simp only [sourceSqrtTransport,eval_add,eval_mul,eval_C,pow_add,pow_one]
  field_simp [ht0,hHt]


/-- The exterior transport acts diagonally on all coefficients through
order n; the discarded remainder vanishes to order n+2. -/
theorem exterior_transport_remainder (p B:ℂ[X]) (hn:2≤p.natDegree)
    (m:ℕ) (hB:B.natDegree≤m) (g H:ℂ→ℂ)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t) :
    ∃ K:ℂ→ℂ,AnalyticAt ℂ K 0 ∧
      weightedExteriorAtDegree (sourceSqrtTransport (deformationQuotient p) B)
        (p.natDegree+m) g H =ᶠ[𝓝 (0:ℂ)]
      (fun t=>((m:ℂ)/p.natDegree+((p.natDegree:ℂ)+1)/(2*p.natDegree))*
        weightedExteriorAtDegree B m g H t-
        t*deriv (weightedExteriorAtDegree B m g H) t/p.natDegree+
        t^(p.natDegree+2)*K t) := by
  let W := weightedExteriorAtDegree B m g H
  let n := p.natDegree
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hHne : H 0≠0 := by simp [hH0]
  have hWa := weightedExteriorAtDegree_analytic B m g H hga hHa 0 h0
  obtain ⟨V,hVa,hV⟩ := exterior_quotient_remainder p hn g hga hg
  obtain ⟨K₁,hK₁a,hK₁⟩ := exterior_first_weight_remainder p hn g H hga hg hH0 hHa hH
  let D : ℂ→ℂ := fun t=>(m:ℂ)*W t-t*deriv W t+t*W t*deriv H t/H t
  have hDa : AnalyticAt ℂ D 0 := by
    simpa only [D,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,id_eq] using!
      ((analyticAt_const.mul hWa).sub (analyticAt_id.mul hWa.deriv)).add
        (((analyticAt_id.mul hWa).mul (hHa 0 h0).deriv).div (hHa 0 h0) hHne)
  let K : ℂ→ℂ := fun t=>K₁ t*W t/H t-V t/H t^2*D t
  have hKa : AnalyticAt ℂ K 0 := by
    simpa only [K,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Pi.pow_apply] using!
      ((hK₁a.mul hWa).div (hHa 0 h0) hHne).sub
        ((hVa.div ((hHa 0 h0).pow 2) (pow_ne_zero _ hHne)).mul hDa)
  refine ⟨K,hKa,?_⟩
  have hright : AnalyticAt ℂ (fun t=>
      ((m:ℂ)/n+((n:ℂ)+1)/(2*n))*W t-t*deriv W t/n+t^(n+2)*K t) 0 := by
    simpa only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Pi.pow_apply,id_eq] using!
      ((analyticAt_const.mul hWa).sub ((analyticAt_id.mul hWa.deriv).div_const)).add
        ((analyticAt_id.pow (n+2)).mul hKa)
  apply continuousAt_eventuallyEq_of_punctured _ _
    (weightedExteriorAtDegree_analytic _ _ g H hga hHa 0 h0).continuousAt hright.continuousAt
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0),
    hV.filter_mono nhdsWithin_le_nhds,hK₁.filter_mono nhdsWithin_le_nhds,
    ((hHa 0 h0).continuousAt.eventually_ne hHne).filter_mono nhdsWithin_le_nhds]
    with t ht0 ht hVt hK₁t hHt
  have htne : t≠0 := by simpa using ht0
  rw [exterior_transport_identity p B hn m hB g H hga hHa hH t ht htne hHt,
    hVt,hK₁t,←hH t ht]
  change (H t^2/(n:ℂ)-t^(n+2)*V t)/H t^2*D t+
    ((((n:ℂ)+1)/(2*n))*H t-t*deriv H t/n+t^(n+2)*K₁ t)*W t/H t = _
  dsimp only [K,D]
  have hnc : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr (by dsimp [n]; omega)
  field_simp [hnc,hHt]
  ring

end EHP
