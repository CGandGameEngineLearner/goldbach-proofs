module

public import EHP.ChordBoundaryMass
public import EHP.StationarySelectedSum
public import EHP.Deformation.QuotientCoefficientFamily
public import EHP.ExteriorEnergyBound

@[expose] public section
noncomputable section

open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal BigOperators Topology

namespace EHP

/-- Contribution from the first J selected modes and the stationary
improvement in the first mode, after factoring out the exterior
coefficient and the circumference of the unit circle. -/
def selectedCircleWeight (n J : ℕ) (T : ℝ) : ℝ :=
  (∑ k ∈ Finset.range J, selectedSourceCoefficient n (k+1)^2) +
    ((1-(n:ℝ)⁻¹)/2)^2/T

theorem selectedCircleWeight_nonneg (n J : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ selectedCircleWeight n J T :=
  add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (div_nonneg (sq_nonneg _) hT)

/-- Keep the contribution of the second constant Laurent coefficient together
with the selected modes, the first stationary improvement and the line deficit. -/
theorem collinear_selected_circle_mass_with_second (n : ℕ) (hn : 2 ≤ n) (J : ℕ)
    (L : ℝ) (hL : 0 ≤ L) (hline : CollinearLineBound n L)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p)
    (hpos : 0 < diam (criticalValues p)) (m : ℝ) (hm₀ : 0≤m)
    (hpair : PairMeanLowerAt n (diam (criticalValues p)) m)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t ∈ ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t ∈ ball (0:ℂ) 1, H t^2 = exteriorJacobian g t)
    (T : ℝ) (hT : 0 < T) (hlen : (length p).toReal ≤ 2*Real.pi*(1+T))
    (v : ℝ) (hv : 0≤v)
    (hsecond : ∀ F : ℂ → ℂ[X], F 0=p →
      (∀ t∈ball (0:ℂ) 1, (F t).Monic ∧ (F t).natDegree=n ∧ IsCentered (F t)) →
      (∀ j t, t∈ball (0:ℂ) 1 → HasDerivAt (fun u => (F u).coeff j)
        ((deformationRemainder (F t)).coeff j) t) →
      v ≤ ‖iteratedDeriv (2*n) (weightedExteriorFunction
        (sourceSqrtCoefficient n (fun t => deformationQuotient (F t)) 2) g H) 0 /
          ((2*n).factorial:ℂ)‖) :
    (length p).toReal + (2*Real.pi*selectedCircleWeight n J T*
      ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2 + 2*Real.pi*v^2) +
      L*(diam (criticalValues p)/2)^(n:ℝ)⁻¹*m ≤
        mobiusUniversalBound n := by
  subst n
  let n := p.natDegree
  have hnp : 0 < p.natDegree := by omega
  have hunit := critical_values_on_unit_circle_of_maximal p.natDegree hn p hp rfl hm
  have hcv (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ = 1 := hunit _ ⟨ζ,hζ,rfl⟩
  obtain ⟨F,hF0,hF,hder⟩ := exists_global_mobius_polynomial_flow n hn p hp rfl hc
    (fun ζ hζ => (hcv ζ hζ).le)
  have hcvF : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1 := by
    simpa only [hF0] using hcv
  let U := ball (0:ℂ) 1
  let Q := fun t => deformationQuotient (F t)
  have hbase (t : ℂ) (ht : t ∈ U) : (F t).Monic ∧ (F t).natDegree = n :=
    ⟨(hF t ht).1,(hF t ht).2.1⟩
  have hstat := stationary_selected_sum_bound p hp hn hc hm Q (by simp [Q,hF0])
    U isOpen_ball (mem_ball_self zero_lt_one)
    (fun t ht => (deformationQuotient_family_degree n hnp F U hbase t ht).le)
    (deformationQuotient_family_top_coeff n hnp F U hbase) g H hg0 hga hg hH0 hHa hH T hT hlen
  let s := ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2
  let a := fun k : ℕ => 2*Real.pi*selectedSourceCoefficient n (k+1)^2*s
  have hs : 0 ≤ s := sq_nonneg _
  have ha (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
  have htrunc := sum_le_tsum (f:=fun k : ℕ => ENNReal.ofReal (a k)) (Finset.range J)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => ha k)] at htrunc
  have hident : 2*Real.pi*selectedCircleWeight n J T*s =
      (∑ k ∈ Finset.range J, a k) + 2*Real.pi/T*((1-(n:ℝ)⁻¹)/2)^2*s := by
    simp only [selectedCircleWeight,a,← Finset.sum_mul,← Finset.mul_sum]
    ring
  have hcpos := selectedCircleWeight_nonneg n J hT.le
  have hsecond' := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hv (hsecond F hF0 hF hder) 2) Real.two_pi_pos.le
  have hcoeff : ENNReal.ofReal (2*Real.pi*selectedCircleWeight n J T*s + 2*Real.pi*v^2) ≤
      ∑' k : ℕ, ENNReal.ofReal (sourceCoefficientExcess p n Q (k+1)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),hident, ENNReal.ofReal_add (Finset.sum_nonneg (fun k _ => ha k)) (by positivity)]
    exact (add_le_add (add_le_add htrunc le_rfl) (ENNReal.ofReal_le_ofReal hsecond')).trans hstat
  have hposF : 0 < diam (criticalValues (F 0)) := by simpa only [hF0] using hpos
  have hmean := mean_collinear_boundary_deficit_of_pair_bound n hn L hL hline F hF hder hcvF hposF m (by simpa only [hF0] using hpair)
  dsimp only at hmean
  rw [hF0] at hmean
  have hmass := mobius_boundary_mass_bound n hn F hF hder hcvF
  rw [hF0] at hmass
  have total := ((add_le_add (add_le_add (le_refl (length p)) hcoeff) hmean).trans hmass)
  have hfin := (length_lt_top p hnp).ne
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top total
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hL (Real.rpow_nonneg (half_pos hpos).le _))
      hm₀),
    ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg n hn)] at hr
  exact hr

/-- The selected modes alone give a bound without a second-coefficient input. -/
theorem collinear_selected_circle_mass_of_pair_bound (n : ℕ) (hn : 2 ≤ n) (J : ℕ)
    (L : ℝ) (hL : 0 ≤ L) (hline : CollinearLineBound n L)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p)
    (hpos : 0 < diam (criticalValues p)) (m : ℝ) (hm₀ : 0≤m)
    (hpair : PairMeanLowerAt n (diam (criticalValues p)) m)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t ∈ ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t ∈ ball (0:ℂ) 1, H t^2 = exteriorJacobian g t)
    (T : ℝ) (hT : 0 < T) (hlen : (length p).toReal ≤ 2*Real.pi*(1+T)) :
    (length p).toReal + 2*Real.pi*selectedCircleWeight n J T*
      ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2 +
      L*(diam (criticalValues p)/2)^(n:ℝ)⁻¹*m ≤
        mobiusUniversalBound n := by
  have h := collinear_selected_circle_mass_with_second n hn J L hL hline p hp hd hc hm hpos m
    hm₀ hpair g H hg0 hga hg hH0 hHa hH T hT hlen 0 le_rfl
    (fun _ _ _ _ => norm_nonneg _)
  simpa only [zero_pow (by decide : 2≠0),mul_zero,add_zero] using h

theorem collinear_selected_circle_mass_with_chord (n : ℕ) (hn : 2 ≤ n) (J : ℕ)
    (L : ℝ) (hL : 0 ≤ L) (hline : CollinearLineBound n L)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p)
    (hpos : 0 < diam (criticalValues p))
    (g H : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t ∈ ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t ∈ ball (0:ℂ) 1, H t^2 = exteriorJacobian g t)
    (T : ℝ) (hT : 0 < T) (hlen : (length p).toReal ≤ 2*Real.pi*(1+T)) :
    (length p).toReal + 2*Real.pi*selectedCircleWeight n J T*
      ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2 +
      L*(diam (criticalValues p)/2)^(n:ℝ)⁻¹*chordMeanFactor n (diam (criticalValues p)/2) ≤
        mobiusUniversalBound n := by
  have hu := critical_values_on_unit_circle_of_maximal n hn p hp hd hm
  have hfac := one_le_chordMeanFactor n (half_pos hpos).le
    (half_diam_unit_criticalValues_le_one p (fun ζ hζ => hu _ ⟨ζ,hζ,rfl⟩))
  exact collinear_selected_circle_mass_of_pair_bound n hn J L hL hline p hp hd hc hm hpos _
    (zero_le_one.trans hfac) (pairMeanLowerAt_first n _) g H hg0 hga hg hH0 hHa hH T hT hlen

theorem collinear_selected_circle_mass (n : ℕ) (hn : 2 ≤ n) (J : ℕ)
    (L : ℝ) (hL : 0 ≤ L) (hline : CollinearLineBound n L)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p)
    (hpos : 0 < diam (criticalValues p))
    (g H : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t ∈ ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t ∈ ball (0:ℂ) 1, H t^2 = exteriorJacobian g t)
    (T : ℝ) (hT : 0 < T) (hlen : (length p).toReal ≤ 2*Real.pi*(1+T)) :
    (length p).toReal + 2*Real.pi*selectedCircleWeight n J T*
      ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2 +
      L*(diam (criticalValues p)/2)^(n:ℝ)⁻¹ ≤ mobiusUniversalBound n := by
  have hu := critical_values_on_unit_circle_of_maximal n hn p hp hd hm
  have hfac := one_le_chordMeanFactor n (half_pos hpos).le
    (half_diam_unit_criticalValues_le_one p (fun ζ hζ => hu _ ⟨ζ,hζ,rfl⟩))
  have hdrop := le_mul_of_one_le_right
    (mul_nonneg hL (Real.rpow_nonneg (half_pos hpos).le (n:ℝ)⁻¹)) hfac
  exact (add_le_add le_rfl hdrop).trans
    (collinear_selected_circle_mass_with_chord n hn J L hL hline p hp hd hc hm hpos
      g H hg0 hga hg hH0 hHa hH T hT hlen)

end EHP
