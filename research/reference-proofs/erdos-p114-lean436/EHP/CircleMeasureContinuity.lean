module

public import EHP.CircleMeasureLowerSemicontinuity
public import EHP.RationalVelocityEnergy

@[expose] public section

noncomputable section

open Polynomial Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Classical

namespace EHP

/-- The actual arclength measure, with its finite-measure topology. -/
def circleArclengthMeasure (p : ℂ[X]) (hn : 0 < p.natDegree) : FiniteMeasure ℂ :=
  ⟨(μH[1] : Measure ℂ).restrict (lemniscate p), ⟨by
    simpa only [Measure.restrict_apply_univ, length] using length_lt_top p hn⟩⟩

theorem circleArclengthMeasure_mass (p : ℂ[X]) (hn : 0 < p.natDegree) :
    ((circleArclengthMeasure p hn).mass : ℝ≥0∞) = length p := by
  rw [FiniteMeasure.ennreal_mass]
  exact Measure.restrict_apply_univ (lemniscate p)

theorem circleArclengthMeasure_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree) :
    circleArclengthMeasure p hn ≠ 0 := by
  intro he
  have h := circleArclengthMeasure_mass p hn
  rw [he] at h
  simpa using (length_pos p hn).ne' h.symm

theorem finiteMeasure_normalize_apply (μ : FiniteMeasure ℂ) (hμ : μ ≠ 0) (U : Set ℂ) :
    (μ.normalize : Measure ℂ) U = ((μ : Measure ℂ) univ)⁻¹ * (μ : Measure ℂ) U := by
  rw [μ.toMeasure_normalize_eq_of_ne_zero hμ]
  change (↑(μ.mass⁻¹) : ℝ≥0∞) * (μ : Measure ℂ) U = _
  rw [ENNReal.coe_inv (μ.mass_ne_zero_iff.mpr hμ), FiniteMeasure.ennreal_mass]

/-- Weak convergence includes singular levels and coincident critical points. -/
theorem tendsto_circleArclengthMeasure_of_coeff_tendsto
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
    Tendsto (fun k => circleArclengthMeasure (P k) (by rw [hd k]; exact hn)) atTop
      (𝓝 (circleArclengthMeasure p hn)) := by
  let μ := circleArclengthMeasure p hn
  let ν : ℕ → FiniteMeasure ℂ := fun k => circleArclengthMeasure (P k) (by rw [hd k]; exact hn)
  have hmass : Tendsto (fun k => ((ν k).mass : ℝ≥0∞)) atTop (𝓝 (μ.mass : ℝ≥0∞)) := by
    simp only [ν, μ, circleArclengthMeasure_mass]
    exact tendsto_length_of_coeff_tendsto P p hp hn hP hd hc
  have hmassNN : Tendsto (fun k => (ν k).mass) atTop (𝓝 μ.mass) :=
    ENNReal.tendsto_coe.mp hmass
  have hnorm : Tendsto (fun k => (ν k).normalize) atTop (𝓝 μ.normalize) := by
    apply tendsto_of_forall_isOpen_le_liminf_nat'
    intro U hU
    have hbase : (μ : Measure ℂ) U ≤ liminf (fun k => (ν k : Measure ℂ) U) atTop := by
      simpa only [μ, ν, circleArclengthMeasure, FiniteMeasure.toMeasure,
        Measure.restrict_apply hU.measurableSet] using
        circle_measure_open_le_liminf P p hp hn hP hd hc U hU
    have hinv : Tendsto (fun k => ((ν k : Measure ℂ) univ)⁻¹) atTop
        (𝓝 ((μ : Measure ℂ) univ)⁻¹) := by
      simp only [← FiniteMeasure.ennreal_mass]
      exact tendsto_inv_iff.mpr hmass
    rw [finiteMeasure_normalize_apply μ (circleArclengthMeasure_ne_zero p hn)]
    simp_rw [finiteMeasure_normalize_apply (ν _) (circleArclengthMeasure_ne_zero _ _)]
    calc
      ((μ : Measure ℂ) univ)⁻¹ * (μ : Measure ℂ) U
          ≤ ((μ : Measure ℂ) univ)⁻¹ * liminf (fun k => (ν k : Measure ℂ) U) atTop :=
            mul_le_mul_of_nonneg_left hbase zero_le
      _ = liminf (fun k => ((ν k : Measure ℂ) univ)⁻¹) atTop *
          liminf (fun k => (ν k : Measure ℂ) U) atTop := by rw [hinv.liminf_eq]
      _ ≤ liminf (fun k => ((ν k : Measure ℂ) univ)⁻¹ * (ν k : Measure ℂ) U) atTop :=
        ENNReal.le_liminf_mul
  exact FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass hnorm hmassNN

end EHP
