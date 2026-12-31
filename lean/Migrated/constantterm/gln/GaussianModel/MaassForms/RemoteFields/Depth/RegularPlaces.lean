-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.Reductions.Order

namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Integers GaussianFoundations.Motives Filter MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes)

theorem ae_regular (p) : ∀ᵐ v ∂placesOver D p, RegularPlace v ∧ 0 < order (D.div p) v := (ae_liesOver D p).mono fun _ h => ⟨h.regular, h.pos⟩

end Maass.Remote
