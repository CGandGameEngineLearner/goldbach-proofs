/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.TorsorSectionRepresentation
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.TorsorOrdinaryEvaluation
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.TorsorOrdinaryEvaluationEquivariant

/-!
# Evaluation of torsor-trivialized sheaves in their sections over the cover

## Implementation details

The evaluation is assembled from the ordinary (non-equivariant) evaluation of
`TorsorOrdinaryEvaluation`, together with its deck equivariance proved in
`TorsorOrdinaryEvaluationEquivariant`.

## References

* [Stacks Project, Tags 0DV5 (3), 0DV6 and 0A3R]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

set_option autoImplicit false
universe u
open CategoryTheory Limits
namespace AlgebraicGeometry
open Etale

/-- There is a normalized evaluation morphism into equivariant locally constant functions.
This asserts existence and naturality of the evaluation map, not its bijectivity. -/
theorem Scheme.GaloisCover.exists_sectionEvaluation
    {V : Scheme.{u}} [ConnectedSpace V] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : Type u) [Group P] [Finite P]
    (c : Scheme.GaloisCover (ULift.{u + 1} P) V) [ConnectedSpace c.P]
    (F : Sheaf V.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod ℓ))))
    (A : ModuleCat.{u + 1} (ULift.{u + 1} (ZMod ℓ)))
    (h : Nonempty ((c.π)^*[ModuleCat.{u + 1} (ULift.{u + 1} (ZMod ℓ))].obj F ≅
      (constantSheaf c.P.smallEtaleTopology
        (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod ℓ)))).obj A)) :
    ∃ α : F.obj ⟶ c.sectionRepresentationPresheaf ℓ F,
      c.SectionEvaluationNormalized ℓ F α := by
  obtain ⟨β, hβ, hΔ⟩ := c.exists_ordinarySectionEvaluation ℓ P F A h
  have heq := c.ordinarySectionEvaluation_equivariant ℓ P F A h β hβ hΔ
  let α : F.obj ⟶ c.sectionRepresentationPresheaf ℓ F :=
    { app := fun W ↦ ModuleCat.ofHom
        { toFun := fun s ↦ ⟨β W s, heq W s⟩
          map_add' := by intro s t; apply Subtype.ext; exact map_add (β W) s t
          map_smul' := by intro r s; apply Subtype.ext; exact map_smul (β W) r s }
      naturality := by
        intro W W' f
        ext s
        apply Subtype.ext
        apply LocallyConstant.ext
        intro x
        exact hβ W W' f s x }
  exact ⟨α, hΔ⟩

end AlgebraicGeometry
