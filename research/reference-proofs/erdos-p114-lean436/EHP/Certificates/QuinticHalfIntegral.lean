module

public import EHP.Certificates.QuinticHalfGeometry

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace EHP.Certificates.QuinticHalf
open QuinticQuarter (height)

/-- An integer minimum over each radial bin contributes its full angular
mass. This includes both angular endpoints and every second phase. -/
theorem area_from_rows (v : ℕ → ℕ) (rows : ∀ i < 64, Covered i (v i) root)
    (α β f : ℝ) (hf : f ∈ Icc (0:ℝ) (1/2)) :
    ENNReal.ofReal (((∑ i ∈ Finset.range 64, v i : ℕ):ℝ)/512 * (Real.pi/128)) ≤
      quinticPhaseArea α β f 1 := by
  let mass (i : ℕ) := ENNReal.ofReal (height (v i))
  have H := quintic_radial_weights_lower α β f (fun _ => 0) mass 0 measurable_const (by
    intro t _ i hi r hr hb
    simpa only [zero_add,add_zero,mass] using (rows i hi).paired_width hi α t f r hf hr hb)
  simp only [lintegral_zero,zero_add,zero_mul,add_zero] at H
  have he : (∑ i ∈ Finset.range 64, mass i) =
      ENNReal.ofReal (((∑ i ∈ Finset.range 64, v i : ℕ):ℝ)/512) := by
    simp only [mass,height,Nat.cast_sum]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),Finset.sum_div]
  rw [he,←ENNReal.ofReal_mul (by positivity)] at H
  exact H

end EHP.Certificates.QuinticHalf
