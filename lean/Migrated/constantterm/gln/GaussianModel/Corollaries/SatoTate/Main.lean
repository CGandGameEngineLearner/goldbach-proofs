-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Corollaries.Primes.Main
import GaussianModel.Corollaries.SatoTate.WeylCriterion

namespace ModelCorollaries.Statement

open GaussianFoundations Filter LanglandsGroupTheory Matrix ComplexConjugate
open GaussianFoundations.Ideles (Place)
open SteinbergRankThree.Full.Input (Mean)

variable {E : Type} [Field E] [NumberField E] {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {K : Integers.Cover Θ Z} {Λ : Labels K E}

namespace SatoTateLaw₂

variable {T : Type} [Group T] [TopologicalSpace T] {φ : Λ.group →ₜ* T}

variable (flow : ∀ (u : Λ.group) (t : ℝ), u = Z.real t → φ u = 1)
include flow

theorem sharp_of_surjective [Integers.Large L] (onto : Function.Surjective φ) {g : Place E → T}
    (h : ∀ᶠ v in cofinite, ∃ u, Λ.IsFrob v u ∧ φ u = g v) : Sharp g := fun d f m char mean => by
  obtain ⟨σ, trace⟩ : ∃ σ : Rep T d, ∀ x, (σ x).1.trace = f x :=
    have ⟨σ, c, unitary, trace⟩ := char; ⟨⟨σ.codRestrict _ unitary, c.subtype_mk _⟩, trace⟩
  obtain ⟨ρ, value⟩ : ∃ ρ : Rep Λ.group d, ∀ u, ρ u = σ (φ u) := ⟨σ.comp φ, fun _ => rfl⟩
  have same : (fixed fun x => (σ x).1) = fixed fun u => (ρ u).1 := by simp only [fixed, value, onto.forall]
  obtain ⟨α, k⟩ := exists_corresponds ρ
  have := mean_rep σ
  rw [funext trace, same] at this
  rw [mean.unique this]
  refine sharp_congr (k.hasSharpMean fun u t e => by rw [value, flow u t e, map_one]) ?_
  filter_upwards [h, k] with v ⟨u, frob, e⟩ k
  rw [← k.2 u frob, ← trace_eq_sum_roots_charpoly, value, e, trace]

theorem compactSpace_range : CompactSpace φ.range := isCompact_iff_compactSpace.1 <| by
  convert ((Λ.group.isClosed_of_isOpen Λ.isOpen).isClosedEmbedding_subtypeVal.isCompact_preimage Z.isCompact_ker).image φ.continuous
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun u => ?_) (Set.image_subset_range ..)
  refine ⟨⟨_, RayClassTheory.real_mem Λ.isOpen (-Z.pos u)⟩ * u, Z.pos_phase u, (map_mul φ ..).trans ?_⟩
  rw [flow _ _ rfl, one_mul]; rfl

theorem sharp [Integers.Large L] {g : Place E → φ.range} (h : ∀ᶠ v in cofinite, ∃ u, Λ.IsFrob v u ∧ φ u = g v) : Sharp g :=
  sharp_of_surjective (φ := ⟨φ.1.rangeRestrict, φ.continuous.subtype_mk _⟩) (fun u t e => Subtype.ext (flow u t e)) φ.1.rangeRestrict_surjective
    (h.mono fun _ ⟨u, frob, e⟩ => ⟨u, frob, Subtype.ext e⟩)

end SatoTateLaw₂
end ModelCorollaries.Statement
