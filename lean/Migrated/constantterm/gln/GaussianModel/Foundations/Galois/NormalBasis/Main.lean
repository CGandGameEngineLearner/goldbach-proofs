-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Galois.NormalBasis.CauchyFrames
import GaussianModel.Foundations.Galois.Label.Extension

namespace GaussianFoundations.Galois.Action
open Galois.Normal
variable {L : Lin} [Tensor L] [Complete L] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (ρ : Action G L)

theorem exists_normal (f : ρ.Faithful) (r : ρ.fixed.Rich) : ∃ u, ρ.Normal u := by
  obtain ⟨μ, _, _, _⟩ := exists_haar G
  obtain ⟨_, rfl, _, _⟩ := exists_metric G
  obtain ⟨E, h⟩ := exists_events μ f r
  obtain ⟨u, -, e⟩ := Label.exists_of_algebra (𝒜 := {V | Cell μ V}) μ ⟨Cell.empty, fun _ => Cell.compl, fun _ _ => Cell.union⟩
    (generateFrom_cell μ) E (fun V c => (h V c).2.1) fun V c => (h V c).1
  refine ⟨u, fun g V m => ?_⟩
  have k V (c : Cell μ V) : u.image (ρ g).toEmb V = u.map (· * g⁻¹) (by fun_prop) V := by
    rw [Label.image_apply, Label.map_apply _ c.1, e V c, e _ (c.mul _), (h V c).2.2]
  exact congr($(Label.ext_of_generators (generateFrom_cell μ) fun V c => ⟨k V c, k _ (Cell.compl c)⟩) V).trans (u.map_apply m)

end GaussianFoundations.Galois.Action
