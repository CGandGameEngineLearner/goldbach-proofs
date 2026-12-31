-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.Spectral.Quotient.PowerSeriesLattices
import GaussianModel.QuaternionForms.Disc.PowerSeries.OneVariable.BaseChange
import GaussianModel.QuaternionForms.Disc.PowerSeries.OneVariable.Main
import GaussianModel.QuaternionForms.Disc.PowerSeries.Order.OrderFiltration
import GaussianModel.QuaternionForms.Disc.PowerSeries.Order.ChangeOfVariable

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MulOpposite
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries

variable {F κ : Type} [VField F] [Fintype κ]

namespace SeriesMeasure

variable {K J : RIdeal (𝒪 F)⟦X⟧} {p : κ → 𝒪 F} {b : κ → (𝒪 F)⟦X⟧} {f g : (𝒪 F)⟦X⟧} {r : ℝ}

theorem rk_basis {A : Type} [NRing A] [HasRank A] [Bezout A] {I : RIdeal A⟦X⟧} {p : κ → A} {b} (B : IsBasisMod C I p b) :
    SRk ⊤ I = ∑ i, .ofReal (rkOf (p i)) := by
  refine (DiscSeries.along_eq Rk B.rem (fun f a => funext (B.rem_mul f a)) (Y := .pi univ fun i => img (p i)) (Y' := ⊥) (fun y => ?_)
    fun _ => B.rem_eq_zero.symm).trans (by rw [← Submodule.pi_univ_bot, Gauge.pi]; simp)
  simp only [Submodule.mem_pi, mem_img_idem (B.idem _)]
  exact ⟨fun k => ⟨_, trivial, funext fun i => (DiscSeries.rem_sum B y i).trans (k i trivial)⟩, fun ⟨f, _, e⟩ i _ => e ▸ B.idem_rem f i⟩

end SeriesMeasure

open SeriesMeasure

end QuaternionForms
