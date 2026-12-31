-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.LanglandsGroup.PrimeLabels.Transfer
import GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.Induction

namespace FormsAsCovers.Close
open GaussianFoundations Filter LanglandsGroupTheory LanglandsGroupTheory.Forms Matrix
open GaussianFoundations.Ideles (Place)
open Automorphic (IsChar)
variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} {d n : ℕ}
  {α : Place F → Multiset ℂ}

variable [Integers.Large L]

theorem exists_represents (Λ : Labels N F) {χ : Λ.group → ℂ} (c : IsChar d χ) :
    ∃ α, Represents Θ α ∧ ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → ∀ j : ℕ, χ (u ^ j) = powerSum (α v) j := by
  obtain ⟨ρ, cont, unit, e⟩ := c
  let σ : Λ.group →ₜ* unitaryGroup (Fin d) ℂ := ⟨ρ.codRestrict _ unit, cont.subtype_mk _⟩
  obtain ⟨Fr, h⟩ := Λ.eventually_exists.choice
  refine ⟨fun v => (ρ (Fr v)).charpoly.roots, ⟨Z, N, Λ, Labels.represents_of_exists σ (h.mono fun v h => ⟨_, h, rfl⟩)⟩, ?_⟩
  filter_upwards [h, Λ.eventually_conj σ Motives.Local.noSmall_unitary] with v h conj u k j
  obtain ⟨g, eq⟩ := conj _ u h k
  rw [← e, ← Forms.trace_pow, map_pow, show ρ u = ρ _ from congrArg Subtype.val eq, ← map_pow, conj_pow, map_mul, trace_mul_comm, ← map_mul, inv_mul_cancel_left]

end FormsAsCovers.Close
