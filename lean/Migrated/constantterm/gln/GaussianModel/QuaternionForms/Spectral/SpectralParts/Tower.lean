-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.Spectral.SpectralParts.TensorPowers
import GaussianModel.QuaternionForms.Spectral.Potential.Laws

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Parts
open scoped ENNReal

variable {E E' R R' : Type} [VField E] [VField E'] [NRing R] [NRing R'] {a b : R} {s c : ℝ}

namespace Parts
open ScalarPolynomialRing
variable {ρ : Act R (𝒪 E)} {ϖ : 𝒪 E} (f : ∀ g : 𝔖, g • ϖ = ϖ) (w : Within s s (ϖ : E))
include f w

end Parts

namespace Act
variable (ρ : Act R R')

instance regular_measureAt (y : Pt R') : (ρ.measureAt y).Regular := regular_measure _
instance finite_measureAt (y : Pt R') : IsFiniteMeasure (ρ.measureAt y) := finite_measure _
instance probability_measureAt [ρ.Unital] (y : Pt R') : IsProbabilityMeasure (ρ.measureAt y) := probability_measure _
variable [HasConst R]

theorem measureAt_of_rks {x : Pt R'} {y : R' →ᵣ 𝒪 E} (e : ∀ s a, rks s (x a) = rks s (y a : E)) : ρ.measureAt x = (y.toAct.comp ρ).measure :=
  (measure_eq_of_rks (z := ()) (ρ := y.toAct.comp ρ) zero_le_one (by simp [e])).trans (by simp)

theorem measureAt_pt (y : R' →ᵣ 𝒪 E) : ρ.measureAt y.pt = (y.toAct.comp ρ).measure := ρ.measureAt_of_rks (by simp)

theorem measureAt_scale (p : 0 < c) (y : Pt R') : ρ.measureAt (y.scale c) = (ρ.measureAt y).map (Pt.scale c) :=
  (measure_eq_of_rks_scale (z := ()) (ρ := y.hom.toAct.comp ρ) zero_le_one p (by simp [Pt.rks_scale p])).trans (by simp [measureAt])

end Act
end QuaternionForms
