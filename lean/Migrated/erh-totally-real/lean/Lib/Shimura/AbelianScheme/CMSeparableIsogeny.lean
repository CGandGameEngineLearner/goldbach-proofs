import Lib.General.Geometry.GeometricPoints
import Lib.Shimura.AbelianScheme.TangentCoordinates
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Separability of the isogeny to a marked CM variety

If a quasi-inverse composes with an isogeny to multiplication by an integer
invertible in the base field, the isogeny is étale. This applies to the
isogeny from the specialised number-field fibre to the prescribed complex
torus. Its ordinary kernel points therefore determine its entire kernel.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace New.Variety

variable {k : Type} [Field k] [IsAlgClosed k]
    {A B : Over (Spec (.of k))}

private theorem exists_relative_dimension (A : Over (Spec (.of k))) [AddObj A] [Smooth A.hom] :
    ∃ d : ℕ, SmoothOfRelativeDimension d A.hom := by
  let x := (0 : 𝟙_ (Over (Spec (.of k))) ⟶ A).left (IsLocalRing.closedPoint k)
  obtain ⟨U, hU, V, hV, hx, hVU, hstd⟩ := Smooth.exists_isStandardSmooth A.hom x
  obtain ⟨d, hd⟩ := exists_isStandardSmoothOfRelativeDimension hstd
  have hx' : x ∈ Set.range hV.fromSpec := hV.range_fromSpec.ge hx
  exact ⟨d, AddObj.property_of_isOpenImmersion A.hom (P := @SmoothOfRelativeDimension d)
    (inferInstanceAs (AddObj A)) hV.fromSpec ⟨hx'.choose⟩ (smoothOfRelativeDimension_fromSpec_comp hU hV hVU hd)⟩

/-- Test formal unramifiedness of a group homomorphism at the origin on
affine square-zero extensions. Translation handles every other point. -/
theorem formallyUnramified_of_infinitesimal_kernel {S : Scheme} {A B : Over S} [AddObj A] [AddObj B]
    (f : A ⟶ B) [IsAdditive f]
    (kill : ∀ {R R' : CommRingCat} (ψ : R ⟶ R') [IsSqZeroExt ψ] {t : Spec R ⟶ S}
      (x : Over.mk t ⟶ A), IsInfinitesimal ψ x → x ≫ f = 0 → x = 0) : FormallyUnramified f.left := by
  apply FormallyUnramified.of_hom_ext
  intro R S φ onto square u v red same
  let t := u ≫ A.hom
  have base : v ≫ A.hom = t := by
    change v ≫ A.hom = u ≫ A.hom
    simpa only [Category.assoc, Over.w f] using congrArg (· ≫ B.hom) same.symm
  let x : Over.mk t ⟶ A := Over.homMk u
  let y : Over.mk t ⟶ A := Over.homMk v base
  have : IsSqZeroExt φ := ⟨onto, fun {a b} ha hb ↦ by
    have h : a * b ∈ RingHom.ker φ.hom ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul ha hb
    simpa only [square, Submodule.mem_bot] using h⟩
  have tiny : IsInfinitesimal φ (x - y) := by
    rw [IsInfinitesimal, AddGrpObj.comp_sub, sub_eq_zero]
    exact Over.OverMorphism.ext red
  have eqn : x ≫ f = y ≫ f := Over.OverMorphism.ext same
  have hxy := kill φ (x - y) tiny (by rw [AddGrpObj.sub_comp, eqn, sub_self])
  have eqxy : x = y := sub_eq_zero.mp hxy
  exact congrArg CommaMorphism.left eqxy

/-- Multiplication by an integer invertible on the local base is formally unramified
on a smooth commutative group. The equality of two lifts is tested directly
on their difference over every square-zero extension. -/
theorem formallyUnramified_nsmul_of_unit {F : Type} [CommRing F] [IsLocalRing F] {A : Over (Spec (.of F))}
    [AddObj A] {d : ℕ} (hd : SmoothOfRelativeDimension d A.hom) {m : ℕ} (hm : IsUnit (m : F)) :
    FormallyUnramified (m • 𝟙 A).left := by
  have : IsAdditive (m • 𝟙 A) := isAdditive_of_universal (by simp [comp_nsmul, smul_add])
  apply formallyUnramified_of_infinitesimal_kernel
  intro R R' ψ _ t x tiny h
  obtain ⟨r, _⟩ := Spec.map_surjective t
  have unit : IsUnit (m : R) := by simpa using hm.map r.hom
  exact tiny.eq_zero_of_nsmul_eq_zero hd (B := .of F) (s := 𝟙 _) (toUnit _) unit (by simpa only [comp_nsmul, Category.comp_id] using h)

/-- Multiplication by an integer invertible in the field is formally unramified
on a smooth commutative group. The equality of two lifts is tested directly
on their difference over every square-zero extension. -/
theorem formallyUnramified_nsmul_of_dimension {F : Type} [Field F] {A : Over (Spec (.of F))}
    [AddObj A] {d : ℕ} (hd : SmoothOfRelativeDimension d A.hom) {m : ℕ} (hm : (m : F) ≠ 0) :
    FormallyUnramified (m • 𝟙 A).left :=
  formallyUnramified_nsmul_of_unit hd hm.isUnit

/-- Over an algebraically closed field the relative dimension is constant
on a smooth group and need not be supplied. -/
theorem formallyUnramified_nsmul [AddObj A] [Smooth A.hom] {m : ℕ} (hm : (m : k) ≠ 0) :
    FormallyUnramified (m • 𝟙 A).left := by
  obtain ⟨d, hd⟩ := exists_relative_dimension A
  exact formallyUnramified_nsmul_of_dimension hd hm

/-- A quasi-inverse giving a prime-to-characteristic multiple makes a finite
flat isogeny étale. The assertion applies in characteristic zero to the
integer supplied by the comparison of the two period ideals. -/
theorem etale_of_comp_eq_nsmul [IsAbelianScheme A] [IsAbelianScheme B]
    (f : A ⟶ B) [IsIsogeny f] (j : B ⟶ A) {m : ℕ} (hm : (m : k) ≠ 0)
    (comp : f ≫ j = m • 𝟙 A) : Etale f.left := by
  have : FormallyUnramified (f.left ≫ j.left) := by
    rw [← Over.comp_left, comp]
    exact formallyUnramified_nsmul hm
  have := FormallyUnramified.of_comp f.left j.left
  have : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  apply Etale.of_formallyUnramified_of_flat

end New.Variety
