-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Lattices.RandomPoints
import GaussianModel.RankTwo.Lattices.Hecke

noncomputable section
namespace RankTwoForms.Lattices
open Matrix MeasureTheory ProbabilityTheory Set Metric
variable {φ : Lat → ℝ} {A ε R : ℝ} {y z : Plane}

def horoMean (φ : Lat → ℝ) (y : Plane) : ℝ := ∫ θ in Adele.cell 1, φ (horo y θ)
theorem horo_lift (y) (θ : Adele) : (horo y (Angle.lift θ) : Lat) = horo y θ := Angle.lift_coe θ ▸ (periodic_horo y _).sub_eq θ
theorem horoMean_eq (φ y) : horoMean φ y = ∫ z, φ (horo y (Angle.lift z)) := by simp only [← Angle.integral_cell, horo_lift, horoMean]
theorem horoMean_mark_mul (φ) (g : G) (u : FldIntˣ) : horoMean φ (mark g) = ∫ θ in Adele.cell 1, φ (g * slide (toAdele u * θ) : G) := by
  rw [horoMean_eq, ← integral_add_left_eq_self _ (angle g : Angle), ← (Angle.preserving_smul u.ne_zero).integral_comp (measurableEmbedding_const_smul u), ← Angle.integral_cell]
  simp only [← Angle.coe_mul, ← Angle.coe_add, horo_lift, horo_add, horo_mark]
theorem horoMean_mark (φ) (g : G) : horoMean φ (mark g) = ∫ θ in Adele.cell 1, φ (g * slide θ : G) := by simpa using horoMean_mark_mul φ g 1
end RankTwoForms.Lattices
