module

public import EHP.SecondExteriorEnergy
public import EHP.StationaryFirstExteriorEnergy

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal BigOperators

namespace EHP

theorem ennreal_series_with_two_improvements (a e:ℕ→ℝ≥0∞) (v w:ℝ≥0∞)
    (h:∀ k,a k≤e k) (hv:a 0+v≤e 0) (hw:a 1+w≤e 1) :
    (∑' k,a k)+v+w≤∑' k,e k := by
  have hh : ∀ k,a k+(if k=0 then v else 0)+(if k=1 then w else 0)≤e k := by
    intro k
    by_cases hk0:k=0
    · subst k; simpa using hv
    by_cases hk1:k=1
    · subst k; simpa using hw
    simpa [hk0,hk1] using h k
  have hs := tsum_le_tsum hh
  simpa only [tsum_add,tsum_ite_eq] using hs

/-- The entire selected-mode series, the first stationary improvement,
and the second constant coefficient contribute disjointly. -/
theorem stationary_selected_sum_bound
    (p:ℂ[X]) (hp:p.Monic) (hn:2≤p.natDegree) (hc:IsCentered p)
    (hm:∀ q:ℂ[X],q.Monic → q.natDegree=p.natDegree → length q≤length p)
    (Q:ℂ→ℂ[X]) (hQ0:Q 0=deformationQuotient p)
    (U:Set ℂ) (hU:IsOpen U) (h0:0∈U)
    (hdeg:∀ t∈U,(Q t).natDegree≤p.natDegree+1)
    (hlead:∀ t∈U,(Q t).coeff (p.natDegree+1)=(p.natDegree:ℂ)⁻¹)
    (g H:ℂ→ℂ) (hg0:g 0=1)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t)
    (E:ℝ) (hE:0<E) (hupper:(length p).toReal≤2*Real.pi*(1+E)) :
    (∑' k:ℕ,ENNReal.ofReal (2*Real.pi*selectedSourceCoefficient p.natDegree (k+1)^2*
      ‖iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)‖^2)) +
    ENNReal.ofReal (2*Real.pi/E*((1-(p.natDegree:ℝ)⁻¹)/2)^2*
      ‖iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)‖^2) +
    ENNReal.ofReal (2*Real.pi*‖iteratedDeriv (2*p.natDegree)
      (weightedExteriorFunction (sourceSqrtCoefficient p.natDegree Q 2) g H) 0 /
        ((2*p.natDegree).factorial:ℂ)‖^2) ≤
    ∑' k:ℕ,ENNReal.ofReal (sourceCoefficientExcess p p.natDegree Q (k+1)) := by
  have hunit := critical_values_on_unit_circle_of_maximal p.natDegree hn p hp rfl hm
  have hcv (ζ:ℂ) (hζ:IsCriticalPoint p ζ) : ‖p.eval ζ‖≤1 :=
    (hunit _ ⟨ζ,hζ,rfl⟩).le
  apply ennreal_series_with_two_improvements
  · intro k
    exact ENNReal.ofReal_le_ofReal (sourceCoefficientExcess_selected_bound p hp hn hcv Q hQ0
      U hU h0 hdeg hlead g H hg0 hga hg hH0 hHa hH (k+1) (by omega))
  · have hs := maximizer_first_exterior_coefficient_energy p hp hn hc hm
      g H hg0 hga hg hH0 hHa hH E hE hupper
    have he : sourceCoefficientExcess p p.natDegree Q 1=
        sourceCoefficientExcess p p.natDegree (fun _=>deformationQuotient p) 1 :=
      sourceCoefficientExcess_one_congr p p.natDegree Q _ hQ0
    have hcoeff : selectedSourceCoefficient p.natDegree 1^2=((1-(p.natDegree:ℝ)⁻¹)/2)^2 := by
      simp [selectedSourceCoefficient,pochhammerCoefficient]
    simp only [Nat.zero_add,hcoeff,he]
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = 2*Real.pi*(1+1/E)*((1-(p.natDegree:ℝ)⁻¹)/2)^2*
          ‖iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)‖^2 := by ring
      _ ≤ _ := hs
  · have hs := sourceCoefficientExcess_second_bound p hp hn hcv Q hQ0 U hU h0 hdeg hlead
      g H hg0 hga hg hH0 hHa hH
    simp only [Nat.reduceAdd]
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hs

end EHP
