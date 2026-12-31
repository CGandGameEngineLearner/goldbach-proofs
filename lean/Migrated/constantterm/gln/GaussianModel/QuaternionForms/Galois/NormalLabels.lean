-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.Galois.DirectIntegral

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function MeasureTheory Filter Topology

variable {F L : Type} [OpField F] [OpField L]

namespace Label.Integrand
open Lin.Sub Op
variable {T : Type*} [MeasurableSpace T]

end Label.Integrand

namespace OpAction
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {ρ : OpAction G L} {u : Label L G} {a : L} {φ : F →ₒ L}

theorem Over.exists_isNormal (o : ρ.Over φ) (f : ρ.Faithful) {γ : Type*} [MulAction Sym γ] [Nominal γ] (z : γ) : ∃ u, ρ.IsNormal u ∧ u ⫫ z :=
  let ⟨u, m⟩ := o.exists_label f (.id G); let ⟨a, p⟩ := Frame.exists_fresh z; ⟨u a, fun g => m g a, p.hom u⟩

theorem IsNormal.law (n : ρ.IsNormal u) : u.law = haarLaw G := by
  have : u.law.IsMulRightInvariant := ⟨fun g => (congrArg Label.law (n g)).symm⟩
  have : IsProbabilityMeasure u.law.inv := ⟨by simp⟩
  rw [← u.law.inv_inv, eq_haarLaw_of_left u.law.inv, Measure.inv_eq_self]

theorem integrand_conj (ρ : OpAction G L) (h : a ⫫ u) : u.Integrand fun g => ρ g⁻¹ a :=
  ⟨((ρ.continuous a).comp continuous_inv).stronglyMeasurable, h.of (by simp +contextual [funext_iff, ← map_smul])⟩

theorem IsNormal.directIntegral_mem_range (n : ρ.IsNormal u) (o : ρ.Over φ) (h : a ⫫ u) : (u.directIntegral₂ fun g => ρ g⁻¹ a) ∈ range φ := o.mem_range.2 fun d => by
  have i := ρ.integrand_conj h
  rw [i.map_directIntegral, n d, Label.Integrand.directIntegral_map (i.image _).1 ((Label.image_apart_iff _).1 (i.image (ρ d)).2.symm).symm]
  simp [ρ.mul_apply]

end GaussianFoundations.Laurent.OpAction
