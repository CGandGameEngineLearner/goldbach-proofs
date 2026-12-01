import Lib.Shimura.AbelianScheme.CMRationalDivisionPoints
import Lib.General.Geometry.MorphismCoefficients
import Mathlib.FieldTheory.KrullTopology

/-! # Division points over an algebraic closure of the field of definition -/

noncomputable section
open AlgebraicGeometry CategoryTheory New.ModelDescent Filter
open scoped Topology
namespace New.Variety

variable {K : Type} [Field K] {O : Type} [CommRing O]
variable (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj O X]

/-- Geometric division points as morphisms to the specified group. -/
abbrev divisionPoints (L : Type) [Field L] [Algebra K L] (m : ℕ) :=
  Submodule.torsionBy O (Over.mk (specMap (algebraMap K L)) ⟶ X) (m : O)

variable {L M : Type} [Field L] [Field M] [Algebra K L] [Algebra K M]

/-- Extension of the field of a division point is precomposition on its scheme map. -/
def divisionMap (j : L →ₐ[K] M) (m : ℕ) :
    divisionPoints (O := O) X L m →ₗ[O] divisionPoints X M m := by
  let t : Over.mk (specMap (algebraMap K M)) ⟶ Over.mk (specMap (algebraMap K L)) :=
    Over.homMk (specMap j.toRingHom) (spMap_algHom_comp j)
  exact {
    toFun := fun x ↦ ⟨t ≫ x.1, by
      change (m : O) • (t ≫ x.1) = 0
      rw [← ModuleObj.comp_smul, show (m : O) • x.1 = 0 from x.property, comp_zero]⟩
    map_add' := fun _ _ ↦ Subtype.ext (comp_add ..)
    map_smul' := fun _ _ ↦ Subtype.ext (ModuleObj.comp_smul ..) }

theorem divisionMap_injective (j : L →ₐ[K] M) (m : ℕ) :
    Function.Injective (divisionMap (O := O) X j m) := by
  let b := specMap j.toRingHom
  have : Flat b := Flat.SpecMap_iff.mpr (by
    let _ := j.toRingHom.toAlgebra
    exact RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat L M)))
  have : Surjective b := ⟨fun y ↦ ⟨IsLocalRing.closedPoint M, Subsingleton.elim _ _⟩⟩
  have : Epi b := Flat.epi_of_flat_of_surjective _
  exact fun x y h ↦ Subtype.ext (Over.OverMorphism.ext ((cancel_epi b).mp
    (congrArg (fun z : divisionPoints (O := O) X M m ↦ z.1.left) h)))

/-- The action of field automorphisms is the functorial action on the actual points. -/
def divisionGalois (m : ℕ) : Gal(L/K) →* Module.End O (divisionPoints X L m) where
  toFun σ := divisionMap X σ.toAlgHom m
  map_one' := by
    ext x : 1
    apply Subtype.ext
    apply Over.OverMorphism.ext
    change specMap (RingHom.id L) ≫ _ = _
    simp [specMap]
  map_mul' σ τ := by
    ext x : 1
    apply Subtype.ext
    apply Over.OverMorphism.ext
    change specMap (σ.toRingHom.comp τ.toRingHom) ≫ _ =
      specMap σ.toRingHom ≫ specMap τ.toRingHom ≫ _
    rw [← Category.assoc, spMap_comp_eq rfl]

section NumberField
variable {F : IntermediateField ℚ ℂ} [NumberField F] {L : Type} [Field L]
    [Algebra F L] [IsAlgClosure F L]
variable (Y : Over (Spec (.of F))) [IsAbelianScheme Y] [ModuleObj O Y]

/-- Over any chosen algebraic closure, the full finite division module agrees
with the one over the complex numbers. The open kernel is for the scheme action. -/
theorem division_embedding_and_open_kernel {g : ℕ} (dim : SmoothOfRelativeDimension g Y.hom)
    (m : ℕ) (hm : 0 < m) :
    ∃ j : L →ₐ[F] ℂ, Function.Bijective (divisionMap (O := O) Y j m) ∧
      ∀ᶠ σ : Gal(L/F) in 𝓝 1, divisionGalois (O := O) Y m σ = 1 := by
  let _ : Module.IsTorsionFree F (algebraicClosure F ℂ) := DivisionSemiring.to_moduleIsTorsionFree
  let e := IsAlgClosure.equiv F L (algebraicClosure F ℂ)
  let j := (algebraicClosure F ℂ).val.comp e.toAlgHom
  obtain ⟨T,hT,fin,_,defined⟩ := exists_field_for_division_points Y dim m hm
  let _ := (IntermediateField.inclusion hT).toRingHom.toAlgebra
  have tower : IsScalarTower ℚ F T := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional F T := Module.Finite.right ℚ F T
  let ι : T →ₐ[F] ℂ := { toRingHom := T.val.toRingHom, commutes' := fun _ ↦ rfl }
  let d : T →ₐ[F] algebraicClosure F ℂ :=
    ι.codRestrict _ fun x ↦ mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic (R := F) x).algHom ι)
  let a := e.symm.toAlgHom.comp d
  have eqn : j.toRingHom.comp a.toRingHom = T.val.toRingHom := by
    ext x
    exact congrArg Subtype.val (e.apply_symm_apply (d x))
  have factor (x : divisionPoints (O := O) Y ℂ m) :
      ∃ y : divisionPoints (O := O) Y T m,
        divisionMap Y j m (divisionMap Y a m y) = x := by
    have killed : (m : O) • x.1 = 0 := x.property
    obtain ⟨z,hz,hzx⟩ := defined x.1 (by simpa only [Nat.cast_smul_eq_nsmul] using killed)
    refine ⟨⟨z, by change (m : O) • z = 0; rwa [Nat.cast_smul_eq_nsmul]⟩, Subtype.ext (Over.OverMorphism.ext ?_)⟩
    change specMap j.toRingHom ≫ specMap a.toRingHom ≫ z.left = x.1.left
    rw [← Category.assoc, spMap_comp_eq eqn]
    exact hzx
  refine ⟨j, ⟨divisionMap_injective Y j m, fun x ↦ ?_⟩, ?_⟩
  · obtain ⟨y,hy⟩ := factor x
    exact ⟨_,hy⟩
  · let D := a.fieldRange
    have : FiniteDimensional F D := a.equivFieldRange.toLinearEquiv.finiteDimensional
    filter_upwards [D.fixingSubgroup_isOpen.mem_nhds D.fixingSubgroup.one_mem] with σ hσ
    have fixed : σ.toRingHom.comp a.toRingHom = a.toRingHom :=
      RingHom.ext fun x ↦ (D.mem_fixingSubgroup_iff σ).mp hσ _ ⟨x,rfl⟩
    apply LinearMap.ext
    intro x
    obtain ⟨y,hy⟩ := factor (divisionMap Y j m x)
    rw [← divisionMap_injective Y j m hy]
    apply Subtype.ext
    apply Over.OverMorphism.ext
    change specMap σ.toRingHom ≫ specMap a.toRingHom ≫ _ = specMap a.toRingHom ≫ _
    rw [← Category.assoc, spMap_comp_eq fixed]

end NumberField
end New.Variety
