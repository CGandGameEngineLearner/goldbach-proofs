module

public import EHP.ExteriorSelectedCoefficient
public import EHP.Deformation.CoefficientEnergy
public import EHP.HypergeometricEuler

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal BigOperators

namespace EHP

theorem weighted_exterior_finset_coefficients
    (p B:ℂ[X]) (hp:p.Monic) (hn:0<p.natDegree)
    (hcv:∀ ζ,IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (g H:ℂ→ℂ) (hg0:g 0=1) (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t) (s:Finset ℕ) :
    (∑ j∈s,2*Real.pi*‖iteratedDeriv j (weightedExteriorFunction B g H) 0 /
        (j.factorial:ℂ)‖^2) ≤
    (∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖^2) ∂(μH[1]:Measure ℂ)).toReal := by
  have hs := weighted_exterior_parseval p B hp hn hcv g hg0 hga hg H hHa hH
  have hh := sum_le_tsum (f:=fun j:ℕ=>ENNReal.ofReal
    (2*Real.pi*‖iteratedDeriv j (weightedExteriorFunction B g H) 0/(j.factorial:ℂ)‖^2)) s
  rw [←hs,←ENNReal.ofReal_sum_of_nonneg (fun j hj=>by positivity)] at hh
  have hr := ENNReal.toReal_mono (polynomial_weighted_length_lt_top p B hn).ne hh
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun j hj=>by positivity))] at hr

def selectedSourceCoefficient (n k:ℕ) : ℝ :=
  pochhammerCoefficient (-((1-(n:ℝ)⁻¹)/2)) k

theorem selectedSourceCoefficient_ofReal (n k:ℕ) :
    ((ascPochhammer ℂ k).eval (-((1-(n:ℂ)⁻¹)/2)))/(k.factorial:ℂ)=
      (selectedSourceCoefficient n k:ℂ) := by
  have he : -((1-(n:ℂ)⁻¹)/2)=((-((1-(n:ℝ)⁻¹)/2):ℝ):ℂ) := by push_cast; rfl
  rw [he,ascPochhammer_complex_ofReal]
  simp only [selectedSourceCoefficient,pochhammerCoefficient,ofReal_div,ofReal_natCast]

theorem sourceCoefficientExcess_selected_bound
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
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t) (k:ℕ) (_hk:1≤k) :
    2*Real.pi*selectedSourceCoefficient p.natDegree k^2*
      ‖iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)‖^2 ≤
      sourceCoefficientExcess p p.natDegree Q k := by
  have hn0 : 0<p.natDegree := by omega
  let B := sourceSqrtCoefficient p.natDegree Q k
  have hs := weighted_exterior_finset_coefficients p B hp hn0 hcv g H hg0 hga hg hHa hH
    ({0,p.natDegree}:Finset ℕ)
  simp only [Finset.sum_insert (show (0:ℕ)∉({p.natDegree}:Finset ℕ) by simp; omega),
    Finset.sum_singleton,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    weightedExteriorFunction_zero B g H hg0 hH0] at hs
  dsimp only [B] at hs
  rw [sourceSqrtCoefficient_leadingCoeff p.natDegree hn0 Q U h0 hdeg hlead k,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,
    sourceSqrtCoefficient_exterior_selected_coefficient p hn Q hQ0 U hU h0 hdeg hlead
      g H hg0 hga hg hH0 hHa hH k,selectedSourceCoefficient_ofReal,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hs
  rw [sourceCoefficientExcess]
  nlinarith

theorem sourceCoefficientExcess_selected_sum_bound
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
    (∑' k:ℕ,ENNReal.ofReal (2*Real.pi*selectedSourceCoefficient p.natDegree (k+1)^2*
      ‖iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)‖^2)) ≤
    ∑' k:ℕ,ENNReal.ofReal (sourceCoefficientExcess p p.natDegree Q (k+1)) := by
  apply tsum_le_tsum
  intro k
  exact ENNReal.ofReal_le_ofReal (sourceCoefficientExcess_selected_bound p hp hn hcv Q hQ0
    U hU h0 hdeg hlead g H hg0 hga hg hH0 hHa hH (k+1) (by omega))

end EHP
