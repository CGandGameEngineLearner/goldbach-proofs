module

public import EHP.ExteriorTransportCoefficient
public import EHP.Deformation.SqrtJetEvaluation

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set
open scoped Topology

namespace EHP

theorem sourceSqrtJet_exterior_selected_coefficient
    (p:ℂ[X]) (hn:2≤p.natDegree) (Q:ℂ→ℂ[X]) (hQ0:Q 0=deformationQuotient p)
    (U:Set ℂ) (hU:IsOpen U) (h0:0∈U)
    (hdeg:∀ t∈U,(Q t).natDegree≤p.natDegree+1)
    (hlead:∀ t∈U,(Q t).coeff (p.natDegree+1)=(p.natDegree:ℂ)⁻¹)
    (g H:ℂ→ℂ) (hg0:g 0=1)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t) (k:ℕ) :
    iteratedDeriv p.natDegree
      (weightedExteriorAtDegree (sourceSqrtJet p.natDegree Q k 0) (p.natDegree*k) g H) 0 /
        (p.natDegree.factorial:ℂ)=
      (ascPochhammer ℂ k).eval (-((1-(p.natDegree:ℂ)⁻¹)/2))*
        (iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)) := by
  have hn0 : 0<p.natDegree := by omega
  have hz : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  induction k with
  | zero =>
    have he : weightedExteriorAtDegree (1:ℂ[X]) 0 g H=H := by
      funext t
      simp [weightedExteriorAtDegree]
    simp only [sourceSqrtJet,Nat.mul_zero,he,ascPochhammer_zero,eval_one,one_mul]
  | succ k ih =>
    let n := p.natDegree
    let B := sourceSqrtJet n Q k 0
    let D := polynomialFamilyDeriv (n*k) (sourceSqrtJet n Q k) 0
    have hB : B.natDegree≤n*k := sourceSqrtJet_natDegree n Q U hdeg k 0 h0
    have hD : D.natDegree≤n*k := polynomialFamilyDeriv_natDegree (n*k) _ 0
    have hDzero : D.coeff (n*k)=0 := by
      rw [polynomialFamilyDeriv_coeff]
      simp only [le_refl,ite_true]
      have he : (fun t=>(sourceSqrtJet n Q k t).coeff (n*k)) =ᶠ[𝓝 (0:ℂ)]
          (fun _=>(ascPochhammer ℂ k).eval (((n:ℂ)+1)/(2*n))) := by
        filter_upwards [hU.mem_nhds h0] with t ht
        exact sourceSqrtJet_top_coeff n hn0 Q U hdeg hlead k t ht
      exact he.deriv_eq.trans (deriv_const _ _)
    have hshift := weightedExteriorAtDegree_raise_coefficient D (n*k) n hD g H hg0 hH0 hga hHa
    rw [hDzero] at hshift
    have ht := exterior_transport_coefficient p B hn (n*k) hB g H hga hg hH0 hHa hH
    change _=(_ * (iteratedDeriv n (weightedExteriorAtDegree B (n*k) g H) 0 /
      (n.factorial:ℂ))) at ht
    change iteratedDeriv n
      (weightedExteriorAtDegree (D+sourceSqrtTransport (Q 0) B) (n*(k+1)) g H) 0 /
        (n.factorial:ℂ)=_
    rw [hQ0,show n*(k+1)=n+n*k by ring,weightedExteriorAtDegree_add,
      iteratedDeriv_fun_add
        (weightedExteriorAtDegree_analytic D (n+n*k) g H hga hHa 0 hz).contDiffAt
        (weightedExteriorAtDegree_analytic _ (n+n*k) g H hga hHa 0 hz).contDiffAt,
      add_div,hshift,zero_add,ht,ih,ascPochhammer_succ_eval]
    have hfactor : ((n*k:ℕ):ℂ)/n+((n:ℂ)+1)/(2*n)-1=
        -((1-(n:ℂ)⁻¹)/2)+k := by
      have hnc : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn0.ne'
      push_cast
      field_simp [hnc]
      ring
    rw [hfactor]
    ring

/-- The full family of selected Laurent coefficients, obtained from the
polynomial transport recurrence rather than a two-variable coefficient swap. -/
theorem sourceSqrtCoefficient_exterior_selected_coefficient
    (p:ℂ[X]) (hn:2≤p.natDegree) (Q:ℂ→ℂ[X]) (hQ0:Q 0=deformationQuotient p)
    (U:Set ℂ) (hU:IsOpen U) (h0:0∈U)
    (hdeg:∀ t∈U,(Q t).natDegree≤p.natDegree+1)
    (hlead:∀ t∈U,(Q t).coeff (p.natDegree+1)=(p.natDegree:ℂ)⁻¹)
    (g H:ℂ→ℂ) (hg0:g 0=1)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t) (k:ℕ) :
    iteratedDeriv p.natDegree
      (weightedExteriorFunction (sourceSqrtCoefficient p.natDegree Q k) g H) 0 /
        (p.natDegree.factorial:ℂ)=
      ((ascPochhammer ℂ k).eval (-((1-(p.natDegree:ℂ)⁻¹)/2))/(k.factorial:ℂ))*
        (iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)) := by
  rw [←weightedExteriorAtDegree_eq,sourceSqrtCoefficient_natDegree p.natDegree
    (by omega) Q U h0 hdeg hlead k,sourceSqrtCoefficient,weightedExteriorAtDegree_C_mul,
    iteratedDeriv_const_mul_field]
  have he := sourceSqrtJet_exterior_selected_coefficient p hn Q hQ0 U hU h0 hdeg hlead
    g H hg0 hga hg hH0 hHa hH k
  rw [mul_div_assoc,he]
  ring

end EHP
