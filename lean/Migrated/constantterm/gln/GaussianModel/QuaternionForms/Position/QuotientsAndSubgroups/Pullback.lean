-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.ContinuousFrobenius
import GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.Quotient
import GaussianModel.QuaternionForms.Position.Charts

noncomputable section
namespace QuaternionForms.PreDisc.Obeys
open Set Function Filter Topology MeasureTheory Quaternion Supplement

variable {F F' E D D' ι : Type} [VField F] [VComplete F] [VField F'] [VComplete F'] [VField E]
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {S' : Scaling F' D'} {φ : 𝒪 F →ᵣ 𝒪 F'} {π : ScaledHom D' D} {c : Const F →ᵣ 𝒪 E} {c' : Const F' →ᵣ 𝒪 E}
  {Δ : Disc S} {Z : Shape D} {x : ι → Point c} {x' : ι → Point c'} {a : ι → ℍ}

theorem fills (h : Δ.Obeys Z) (e : Z.H = ⊥) : Δ.Fills Z := by
  obtain ⟨Z', k, f⟩ := Δ.exists_obeys
  obtain ⟨g, rfl⟩ := h.eq_conj k e
  intro ι a n
  obtain ⟨E, _, i, c, x, p⟩ := f (a · * g.1⁻¹) (by simp [n, ne_zero_of_mem_unit_sphere])
  exact ⟨E, _, i, c, x, p.of_density (by simp) fun _ _ => (Z.density_conj ..).symm⟩

theorem exists_configuration_of_positions (h : Δ.Obeys Z) (l : Scaled.Line D) (n : Z.image (inertia D) ≠ ⊤) (r : Z.Rigid) (ι : Type) :
    ∃ f : (ι → ℍˣ) → Pt (ConfigurationRing F ι), Continuous f ∧ ∀ a, Δ.Places Z (fun i => (ConfigurationRing.var F i).map (f a).hom) fun i => (a i).1 := by
  have (a : ι → ℍˣ) : ∃ p, Δ.PlacesAt Z (ConfigurationRing.var F) p fun i => (a i).1 :=
    let ⟨_, _, _, _, _, p⟩ := h.fills r.bot _ fun i => (a i).ne_zero
    ⟨_, Disc.placesAt_lift.2 p⟩
  choose f p using this
  refine ⟨f, continuous_of_isClosed_graph ?_, p⟩
  convert (Δ.isClosed_places (ι := ι) Z).preimage continuous_swap
  ext ⟨a, q⟩
  exact ⟨by rintro (rfl : f a = q); exact p a, h.eq_of_rigid_of_placesAt l n r (p a)⟩

theorem pull (h : Δ.Obeys Z) (z : Z.H = ⊥) (Δ' : Disc S') (q : S'.NearQuot S φ π) : Δ'.Obeys (Z.pull π) := by
  obtain ⟨Z', k, -⟩ := Δ'.exists_obeys
  obtain ⟨g, e⟩ := h.pull_eq_conj k q z
  exact e ▸ k.conj g

end QuaternionForms.PreDisc.Obeys
