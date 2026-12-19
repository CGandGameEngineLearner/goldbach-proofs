module

public import EHP.SelectedExteriorEnergy

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal BigOperators

namespace EHP

theorem sourceCoefficientExcess_second_bound
    (p:ℂ[X]) (hp:p.Monic) (hn:2≤p.natDegree)
    (hcv:∀ ζ,IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (Q:ℂ→ℂ[X]) (hQ0:Q 0=deformationQuotient p)
    (U:Set ℂ) (hU:IsOpen U) (h0:0∈U)
    (hdeg:∀ t∈U,(Q t).natDegree≤p.natDegree+1)
    (hlead:∀ t∈U,(Q t).coeff (p.natDegree+1)=(p.natDegree:ℂ)⁻¹)
    (g H:ℂ→ℂ) (hg0:g 0=1)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t) :
    2*Real.pi*selectedSourceCoefficient p.natDegree 2^2*
      ‖iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)‖^2 +
    2*Real.pi*‖iteratedDeriv (2*p.natDegree)
      (weightedExteriorFunction (sourceSqrtCoefficient p.natDegree Q 2) g H) 0 /
        ((2*p.natDegree).factorial:ℂ)‖^2 ≤
      sourceCoefficientExcess p p.natDegree Q 2 := by
  have hn0 : 0<p.natDegree := by omega
  let B := sourceSqrtCoefficient p.natDegree Q 2
  have hs := weighted_exterior_finset_coefficients p B hp hn0 hcv g H hg0 hga hg hHa hH
    ({0,p.natDegree,2*p.natDegree}:Finset ℕ)
  have h₀ : (0:ℕ)∉({p.natDegree,2*p.natDegree}:Finset ℕ) := by simp; omega
  have h₁ : p.natDegree∉({2*p.natDegree}:Finset ℕ) := by simp; omega
  simp only [Finset.sum_insert h₀,Finset.sum_insert h₁,Finset.sum_singleton,
    iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    weightedExteriorFunction_zero B g H hg0 hH0] at hs
  dsimp only [B] at hs
  rw [sourceSqrtCoefficient_leadingCoeff p.natDegree hn0 Q U h0 hdeg hlead 2,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,
    sourceSqrtCoefficient_exterior_selected_coefficient p hn Q hQ0 U hU h0 hdeg hlead
      g H hg0 hga hg hH0 hHa hH 2,selectedSourceCoefficient_ofReal,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hs
  rw [sourceCoefficientExcess]
  nlinarith

end EHP
