-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Statement.FieldOfIntegers

namespace Maass
open GaussianFoundations GaussianFoundations.Integers Filter Topology

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow}

def FrobeniusObeys (N : Cover Θ Z) (Q : ℕ → Z → Prop) : Prop :=
  Tendsto (fun p : Nat.Primes => placesOver Θ.primes p {v | ¬∃ u ∈ N.act.periods v, Z.pos u = Real.log p ∧ Q p u}) cofinite (𝓝 0)

variable (Θ)

end Maass
