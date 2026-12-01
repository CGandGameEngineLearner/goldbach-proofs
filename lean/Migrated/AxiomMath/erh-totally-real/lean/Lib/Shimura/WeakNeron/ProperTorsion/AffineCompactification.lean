import Lib.Shimura.WeakNeron.ProperModelPrereqs

/-! # A proper compactification of an affine finite-type scheme over an arbitrary ring -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace New.WeakNeron.ProperTorsion

/-- The scheme-theoretic image of a finite-type affine chart in its proper
ambient scheme is a compactification. -/
theorem exists_isOpenImmersion_isProper {k : Type} [CommRing k] {X : Scheme.{0}} [IsAffine X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    ∃ (P : Scheme.{0}) (q : P ⟶ Spec (.of k)) (j : X ⟶ P),
      IsProper q ∧ IsOpenImmersion j ∧ j ≫ q = f := by
  obtain ⟨P, z, a, _, _, hf⟩ := Prereqs.exists_affine_proper_ambient f
  have : QuasiCompact f := quasiCompact_of_compactSpace f
  have : QuasiCompact a := by
    have : QuasiCompact (a ≫ z) := hf ▸ inferInstance
    exact QuasiCompact.of_comp a z
  refine ⟨a.image, a.imageι ≫ z, a.toImage, inferInstance, inferInstance, ?_⟩
  rw [a.toImage_imageι_assoc, hf]

end New.WeakNeron.ProperTorsion
