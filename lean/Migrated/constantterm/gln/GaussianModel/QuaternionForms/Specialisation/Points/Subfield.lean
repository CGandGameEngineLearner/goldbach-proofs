-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.Specialisation.Points.ValueFieldFactor
import GaussianModel.QuaternionForms.Specialisation.Subfield.TwoValuations
import GaussianModel.QuaternionForms.Specialisation.Subfield.LeastField

namespace QuaternionForms
open GaussianFoundations GaussianFoundations.Laurent Function Set

variable {L : Type} [CField L]

theorem ConstSubfield.isOpSubfield (K : ConstSubfield L) : IsOpSubfield (K : Set L) := K.range_incl ▸ .range K.incl

theorem ConstSubfield.exists_of_isOpSubfield {S : Set L} (h : IsOpSubfield S) (l : ↑(consts L) ⊆ S) : ∃ K : ConstSubfield L, ↑K = S := by
  obtain ⟨E, _, -, j, -, rfl⟩ := h.exists_field (SpecialPoints.sameConstants L) fun c => l c.mem
  exact ⟨ofRange j l, Set.ext fun _ => mem_ofRange⟩

end QuaternionForms
