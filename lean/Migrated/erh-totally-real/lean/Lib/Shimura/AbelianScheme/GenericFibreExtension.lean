import Lib.General.Geometry.LineBundleExtension
import Lib.General.Algebra.RegularLocal.RegularUFD
import Lib.General.Algebra.RegularLocal.RegularSmooth
import Lib.Shimura.AbelianScheme.Basic

/-!
# Line bundles on the generic fibre of a smooth scheme over a Dedekind domain extend

Let `f : X ⟶ Spec R` be smooth and quasi-compact over a Dedekind domain `R` with fraction field
`K`, with `X` integral, and let `π : X' ⟶ X` be the generic fibre. Every class in the Picard group
of `X'` is the pull-back along `π` of a class in the Picard group of `X`.

## Main results

* `New.isIntegral_of_isPullback_fractionRing`: the generic fibre of an integral smooth scheme over
  a Dedekind domain is integral, if it is not empty.
* `New.Pic.pull_surjective_of_isPullback_dedekind`: surjectivity of the pull-back of Picard groups
  to the generic fibre.
* `New.exists_pic_pull_eq_of_isPullback_of_isIntegral`: the case of an abelian scheme with integral
  total space.

## Relation to the literature

Known: a scheme smooth over a regular scheme is regular, regular local rings are factorial
(Auslander–Buchsbaum), and on a Noetherian integral scheme with factorial local rings line bundles
extend from the generic fibre (EGA IV 21.6). This file uses no result outside Mathlib and `Lib`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace New

variable {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {X X' : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
  (π : X' ⟶ X) (p : X' ⟶ Spec (CommRingCat.of K))

omit [IsDedekindDomain R] in
/-- The generic fibre of a scheme over a domain is a flat pre-immersion. -/
lemma isPreimmersion_and_flat_of_isPullback_fractionRing
    (h : IsPullback π p f (Spec.map (CommRingCat.ofHom (algebraMap R K)))) :
    IsPreimmersion π ∧ Flat π := by
  have h1 : IsPreimmersion (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    IsPreimmersion.of_isLocalization (nonZeroDivisors R)
  have h2 : Flat (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.2 (IsLocalization.flat K (nonZeroDivisors R))
  exact ⟨MorphismProperty.of_isPullback (P := @IsPreimmersion) h.flip h1,
    MorphismProperty.of_isPullback (P := @Flat) h.flip h2⟩

/-- The local rings of a scheme smooth over a Dedekind domain are factorial. -/
lemma uniqueFactorizationMonoid_stalk_of_smooth [Smooth f] (x : X) :
    UniqueFactorizationMonoid (X.presheaf.stalk x) := by
  have := RegularLocal.isRegularLocalRing_stalk_of_smooth f x
  exact RegularLocal.IsRegularLocalRing.uniqueFactorizationMonoid _

omit [IsDedekindDomain R] in
/-- The generic fibre of an integral scheme smooth over a Dedekind domain is integral, if it is
not empty. -/
theorem isIntegral_of_isPullback_fractionRing [Smooth f] [IsIntegral X] [Nonempty X']
    (h : IsPullback π p f (Spec.map (CommRingCat.ofHom (algebraMap R K)))) : IsIntegral X' := by
  obtain ⟨_, _⟩ := isPreimmersion_and_flat_of_isPullback_fractionRing f π p h
  -- reduced: the generic fibre is smooth over a field, so its local rings are domains
  have : Smooth p := MorphismProperty.of_isPullback (P := @Smooth) h inferInstance
  have h_dom (x : X') : IsDomain (X'.presheaf.stalk x) := by
    have := RegularLocal.isRegularLocalRing_stalk_of_smooth p x
    exact RegularLocal.IsRegularLocalRing.isDomain
  have : ∀ x : X', _root_.IsReduced (X'.presheaf.stalk x) := fun x ↦ by
    have := h_dom x
    infer_instance
  have : IsReduced X' := isReduced_of_isReduced_stalk X'
  -- irreducible: the image of `π` contains the generic point of `X`
  obtain ⟨y₀⟩ := ‹Nonempty X'›
  obtain ⟨y, hy⟩ : genericPoint X ∈ Set.range π :=
    (Flat.generalizingMap π).stableUnderGeneralization_range (genericPoint_specializes (π y₀))
      ⟨y₀, rfl⟩
  have h_closure : closure ({y} : Set X') = Set.univ := by
    rw [π.isEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton, hy,
      (genericPoint_spec X).def, Set.preimage_univ]
  have h_irr : IsIrreducible (Set.univ : Set X') := h_closure ▸ isIrreducible_singleton.closure
  have : IrreducibleSpace X' := (irreducibleSpace_def X').2 h_irr
  exact isIntegral_of_irreducibleSpace_of_isReduced X'

/-- **Line bundles extend from the generic fibre.** Let `X` be integral, smooth and quasi-compact
over a Dedekind domain `R` with fraction field `K`, and `π : X' ⟶ X` its generic fibre, not empty.
The pull-back of Picard groups along `π` is surjective. -/
theorem Pic.pull_surjective_of_isPullback_dedekind [Smooth f] [QuasiCompact f] [IsIntegral X]
    [Nonempty X'] (h : IsPullback π p f (Spec.map (CommRingCat.ofHom (algebraMap R K)))) :
    Function.Surjective (Pic.pull π) := by
  obtain ⟨_, _⟩ := isPreimmersion_and_flat_of_isPullback_fractionRing f π p h
  have : IsIntegral X' := isIntegral_of_isPullback_fractionRing f π p h
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact Pic.pull_surjective_of_generalizing π (Flat.generalizingMap π)
    (uniqueFactorizationMonoid_stalk_of_smooth f)

/-! ### Abelian schemes -/

section AbelianScheme

open scoped MonoidalCategory

variable (A : Over (Spec (CommRingCat.of R))) [IsAbelianScheme A] {Y' : Scheme.{0}}
  (ρ : Y' ⟶ A.left) (r : Y' ⟶ Spec (CommRingCat.of K))

omit [IsDedekindDomain R] [IsFractionRing R K] in
/-- The generic fibre of a group scheme is not empty: it contains the zero section. -/
lemma nonempty_of_isPullback_zero
    (h : IsPullback ρ r A.hom (Spec.map (CommRingCat.ofHom (algebraMap R K)))) : Nonempty Y' := by
  let z : Spec (CommRingCat.of K) ⟶ A.left :=
    Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
      (0 : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A).left
  have hz : z ≫ A.hom = 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    rw [Category.assoc, Over.w, Category.id_comp]
    exact Category.comp_id _
  exact ⟨h.lift z (𝟙 _) hz (Classical.arbitrary _)⟩

/-- **Line bundles extend from the generic fibre of an abelian scheme.** Let `A` be an abelian
scheme over a Dedekind domain `R` with fraction field `K`, with integral total space, and `ρ` its
generic fibre. Every class in the Picard group of the generic fibre is the pull-back of a class in
the Picard group of `A`. -/
theorem exists_pic_pull_eq_of_isPullback_of_isIntegral [IsIntegral A.left]
    (h : IsPullback ρ r A.hom (Spec.map (CommRingCat.ofHom (algebraMap R K)))) (c' : Pic Y') :
    ∃ c : Pic A.left, Pic.pull ρ c = c' := by
  have := nonempty_of_isPullback_zero A ρ r h
  exact Pic.pull_surjective_of_isPullback_dedekind A.hom ρ r h c'

/-- **Rigidified extension.** In the situation of
`New.exists_pic_pull_eq_of_isPullback_of_isIntegral`, the class on `A` can be taken trivial along
the zero section. -/
theorem exists_pic_pull_eq_atPoint_zero_of_isPullback_of_isIntegral [IsIntegral A.left]
    (h : IsPullback ρ r A.hom (Spec.map (CommRingCat.ofHom (algebraMap R K)))) (c' : Pic Y') :
    ∃ c : Pic A.left, Pic.pull ρ c = c' ∧
      c.atPoint (0 : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ A) = 0 := by
  obtain ⟨c, rfl⟩ := exists_pic_pull_eq_of_isPullback_of_isIntegral A ρ r h c'
  let z : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ A := 0
  have hz : z.left ≫ A.hom = 𝟙 (Spec (CommRingCat.of R)) := Over.w z
  refine ⟨c - Pic.pull A.hom (c.atPoint z), ?_, ?_⟩
  · rw [map_sub, ← Pic.pull_comp, h.w, Pic.pull_comp, Pic.eq_zero_of_isLocalRing (Pic.pull _ _),
      map_zero, sub_zero]
  · change Pic.pull z.left (c - Pic.pull A.hom (Pic.pull z.left c)) = 0
    rw [map_sub, ← Pic.pull_comp, hz, Pic.pull_id, sub_self]

end AbelianScheme

end New
