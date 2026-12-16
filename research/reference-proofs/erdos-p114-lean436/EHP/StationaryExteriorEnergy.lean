module

public import EHP.WeightedExteriorAddConstant
public import EHP.MeanZeroEnergy
public import EHP.PolynomialWeightFiniteness
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal BigOperators

namespace EHP

theorem weighted_exterior_two_coefficients
    (p B:ℂ[X]) (hp:p.Monic) (hn:0<p.natDegree) (hd:0<B.natDegree)
    (hcv:∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (g H:ℂ→ℂ) (hg0:g 0=1) (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t) :
    2*Real.pi*(‖B.leadingCoeff‖^2+
      ‖iteratedDeriv B.natDegree (weightedExteriorFunction B g H) 0 /
        (B.natDegree.factorial:ℂ)‖^2) ≤
    (∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖^2) ∂(μH[1]:Measure ℂ)).toReal := by
  have hsum := weighted_exterior_parseval p B hp hn hcv g hg0 hga hg H hHa hH
  have hh := sum_le_tsum (f:=fun k:ℕ=>ENNReal.ofReal
    (2*Real.pi*‖iteratedDeriv k (weightedExteriorFunction B g H) 0 /
      (k.factorial:ℂ)‖^2)) ({0,B.natDegree}:Finset ℕ)
  simp only [Finset.sum_insert (show (0:ℕ)∉({B.natDegree}:Finset ℕ) by simp; omega),
    Finset.sum_singleton,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    weightedExteriorFunction_zero B g H hg0 hH0] at hh
  rw [←hsum] at hh
  have hr := ENNReal.toReal_mono (polynomial_weighted_length_lt_top p B hn).ne hh
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at hr
  nlinarith

/-- A zero arclength mean strengthens the selected exterior coefficient
bound. The proof optimizes over constant shifts of the polynomial weight. -/
theorem stationary_exterior_coefficient_energy
    (p B:ℂ[X]) (hp:p.Monic) (hn:0<p.natDegree) (hd:0<B.natDegree)
    (hcv:∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (g H:ℂ→ℂ) (hg0:g 0=1) (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t)
    (hmean:(∫ z in lemniscate p, B.eval z ∂(μH[1]:Measure ℂ))=0)
    (E:ℝ) (hE:0<E) (hupper:(length p).toReal≤2*Real.pi*(1+E)) :
    2*Real.pi*(1+1/E)*
      ‖iteratedDeriv B.natDegree (weightedExteriorFunction B g H) 0 /
        (B.natDegree.factorial:ℂ)‖^2 ≤
    (∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖^2) ∂(μH[1]:Measure ℂ)).toReal -
      2*Real.pi*‖B.leadingCoeff‖^2 := by
  let μ := (μH[1]:Measure ℂ).restrict (lemniscate p)
  have hfinite : (μH[1]:Measure ℂ) (lemniscate p)≠∞ := (length_lt_top p hn).ne
  let : IsFiniteMeasure μ := ⟨by simpa [μ,length] using length_lt_top p hn⟩
  have hK := isCompact_lemniscate p hn
  have hi : Integrable B.eval μ :=
    B.continuous.continuousOn.integrableOn_of_subset_isCompact hK hK.measurableSet
      (Subset.refl _) hfinite
  have hisq : Integrable (fun z=>‖B.eval z‖^2) μ :=
    (B.continuous.norm.pow 2).continuousOn.integrableOn_of_subset_isCompact
      hK hK.measurableSet (Subset.refl _) hfinite
  have hreal (A:ℂ[X]) : (∫ z,‖A.eval z‖^2 ∂μ)=
      (∫⁻ z in lemniscate p,ENNReal.ofReal (‖A.eval z‖^2) ∂(μH[1]:Measure ℂ)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun z=>sq_nonneg _))
      (A.continuous.norm.pow 2).measurable.aestronglyMeasurable
  apply constant_shift_energy_bound (2*Real.pi) E _ (length p).toReal _
    (by positivity) hE hupper
  intro c
  have hb := weighted_exterior_two_coefficients p (B+C c) hp hn
    (by simpa only [natDegree_add_C] using hd) hcv g H hg0 hga hg hH0 hHa hH
  have hl : (B+C c).leadingCoeff=B.leadingCoeff :=
    leadingCoeff_add_of_degree_lt' (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hd))
  rw [natDegree_add_C,hl,weightedExteriorFunction_add_constant_coefficient B hd c g H
    hga hHa hH0,←hreal (B+C c)] at hb
  have he := mean_zero_energy_add_constant μ B.eval hi hisq hmean c
  have hmass : μ.real univ=(length p).toReal := by simp [μ,Measure.real,length]
  simp only [eval_add,eval_C] at hb
  rw [he,hreal B,hmass] at hb
  nlinarith

end EHP
