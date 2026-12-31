-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.Zeros.Series.Model
import GaussianModel.QuaternionForms.Zeros.Series.Defs
import GaussianModel.QuaternionForms.ValuedField.Row.RowLaw
import GaussianModel.QuaternionForms.ValuedField.Depth.Main
import GaussianModel.QuaternionForms.Zeros.Basic.ProperFunctions
import GaussianModel.QuaternionForms.Zeros.Limit.DelignePairing
import GaussianModel.QuaternionForms.Zeros.Limit.Walls
import GaussianModel.QuaternionForms.Length.Packing.Main
import GaussianModel.QuaternionForms.Length.Rank.Main
import GaussianModel.QuaternionForms.Length.Level.SmithForm

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Products SeriesFamily
open scoped ENNReal NNReal

variable {E R ι κ α : Type} [VField E] [NRing R] [Fintype ι] [Countable κ]

instance SeriesFamily.hasConst_int : HasConst (𝒪 E) := ⟨_, _, _, VField.serves E⟩

namespace Products

section
variable {Z : Variety (𝒪 E) R ι} {i : ι} {t : R} {a : ι → R} {s n : ℝ≥0} {c : 𝒪 E}

end

variable [VComplete E] (F : SeriesFamily (𝒪 E) ι κ) {z : ι → Scalar E}

end Products

variable [VComplete E] (F : SeriesFamily (𝒪 E) ι κ) {s : ι → ℝ≥0} {Λ : ι → Set (Scalar E)}

end QuaternionForms
