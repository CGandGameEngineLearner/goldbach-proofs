-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Integers.Main

namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Places MeasureTheory Set

section
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

theorem exists_full (D : PrimeDivisors L Nat.Primes) (f : Nat.Primes → Z) (pos : ∀ p, Z.pos (f p) = Real.log p) :
    ∃ θ : Classes D Z, θ.Full ∧ ∀ x, θ.cls x = f x.1 :=
  ⟨⟨univ, fun x => f x.1, .univ, (measurable_from_top (f := f)).comp measurable_fst, fun _ => pos _, 1, exists_pos_eventually_le_window_univ _ one_pos⟩,
    most_iff.2 (by simp), fun _ => rfl⟩

end

end GaussianFoundations.Integers
