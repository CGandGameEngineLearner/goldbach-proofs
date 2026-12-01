import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Lib.General.Geometry.GeometricPoints
import Lib.Shimura.AbelianScheme.Pairings

/-!
# Geometric connectedness, integrality, and products of abelian schemes

Derives `AlgebraicGeometry.GeometricallyIntegral A.hom`,
`AlgebraicGeometry.GeometricallyConnected A.hom`, and field-base global-section constancy
`Function.Bijective A.hom.appTop.hom` directly from the existing `New.Variety` instance that every
`New.IsAbelianScheme` over an algebraically closed field is integral (`GeometricPoints.lean:250`)
and pullback stability (`Pairings.lean:182`).

## Main results

* `New.IsAbelianScheme.geometricallyIntegral`: every `New.IsAbelianScheme` has
  `GeometricallyIntegral A.hom`.
* `New.IsAbelianScheme.geometricallyConnected`: every `New.IsAbelianScheme` has
  `GeometricallyConnected A.hom`.
* `New.IsAbelianScheme.isIntegral_over_field` & `New.IsAbelianScheme.bijective_appTop_over_field`:
  every abelian scheme over an arbitrary field is integral and has global sections equal to the
  base field.

## Next consumer

Consumed by the native `grh/src` Theorem of the Cube (`CubePerfAndSeesaw.lean`,
`CubeSmallExt.lean`, `CubeFromPerf.lean` → `CubeLaw.lean`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory

namespace New

/-- Every abelian scheme (`New.IsAbelianScheme`) has geometrically integral fibres. -/
theorem IsAbelianScheme.geometricallyIntegral {S : Scheme.{0}} (A : Over S)
    [IsAbelianScheme A] : GeometricallyIntegral A.hom := by
  refine ⟨fun k _ y Z a b hZ ↦ ?_⟩
  let L := AlgebraicClosure k
  let j : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k L))
  let t : Spec (CommRingCat.of L) ⟶ S := j ≫ y
  let H : Over (Spec (CommRingCat.of L)) := (Over.pullback t).obj A
  have : IsIntegral H.left := inferInstance
  have hj_surj : Surjective j :=
    ⟨fun _ ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  have hj_flat : Flat j := inferInstance
  have big : IsPullback (pullback.fst b j ≫ a) (pullback.snd b j) A.hom t :=
    (IsPullback.of_hasPullback b j).paste_horiz hZ
  let p : H.left ⟶ Z := big.isoPullback.inv ≫ pullback.fst b j
  have hp_surj : Surjective p := inferInstance
  have : Flat p := inferInstance
  have : IrreducibleSpace Z := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← Set.range_eq_univ.mpr hp_surj.surj, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ H.left).image p p.continuous.continuousOn
  have : ∀ z : Z, IsReduced (Z.presheaf.stalk z) := fun z ↦ by
    obtain ⟨w, rfl⟩ := hp_surj.surj z
    exact isReduced_of_injective (p.stalkMap w).hom (stalkMap_injective_of_flat p w)
  have : IsReduced Z := isReduced_of_isReduced_stalk Z
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

attribute [instance] IsAbelianScheme.geometricallyIntegral

/-- Every abelian scheme (`New.IsAbelianScheme`) has geometrically connected fibres. -/
theorem IsAbelianScheme.geometricallyConnected {S : Scheme.{0}} (A : Over S)
    [IsAbelianScheme A] : GeometricallyConnected A.hom := by
  refine ⟨fun k _ y Z a b hZ ↦ ?_⟩
  have : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral y a b hZ
  infer_instance

attribute [instance] IsAbelianScheme.geometricallyConnected

/-- An abelian scheme over an arbitrary field is integral. -/
theorem IsAbelianScheme.isIntegral_over_field {K : Type} [Field K]
    (A : Over (Spec (CommRingCat.of K))) [IsAbelianScheme A] : IsIntegral A.left :=
  GeometricallyIntegral.geometrically_isIntegral (𝟙 _) (𝟙 A.left) A.hom
    (IsPullback.of_id_fst (f := A.hom))

/-- The global sections of an abelian scheme over an arbitrary field coincide with the base field. -/
theorem IsAbelianScheme.bijective_appTop_over_field {K : Type} [Field K]
    (A : Over (Spec (CommRingCat.of K))) [IsAbelianScheme A] :
    Function.Bijective A.hom.appTop.hom := by
  have : IsIntegral A.left := IsAbelianScheme.isIntegral_over_field A
  let : Field Γ(A.left, ⊤) := (isField_of_universallyClosed K A.hom).toField
  have h_sec : (0 : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ A).left ≫ A.hom = 𝟙 _ := by simp
  have h_leftInv : ∀ x, (0 : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ A).left.appTop.hom
      (A.hom.appTop.hom x) = x := fun x ↦ by
    change ((A.hom.appTop ≫ (0 : 𝟙_ _ ⟶ A).left.appTop) x) = x
    rw [← Scheme.Hom.comp_appTop, h_sec]
    simp
  have : Nontrivial Γ((𝟙_ (Over (Spec (CommRingCat.of K)))).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.surjective.nontrivial
  have h_ret : Function.Injective (0 : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ A).left.appTop.hom :=
    RingHom.injective (0 : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ A).left.appTop.hom
  exact ⟨Function.LeftInverse.injective h_leftInv, fun a ↦
    ⟨(0 : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ A).left.appTop.hom a,
      h_ret (h_leftInv _)⟩⟩

end New
