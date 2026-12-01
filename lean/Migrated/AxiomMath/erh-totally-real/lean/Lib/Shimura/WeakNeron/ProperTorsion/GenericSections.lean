import Lib.General.Geometry.LineBundleExtension
import Lib.Shimura.WeakNeron.ProperTorsion.FiniteKernel

/-! # Coordinates and scalar action on the function field -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace New.WeakNeron.ProperTorsion.GenericDegree

variable {k : Type} [Field k] {B : Over (Spec (.of k))} [IsIntegral B.left]

def baseMap (B : Over (Spec (.of k))) [IsIntegral B.left] : k →+* B.left.functionField :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ B.hom.appTop ≫ B.left.presheaf.germ ⊤ (genericPoint B.left) trivial).hom

theorem generic_over (B : Over (Spec (.of k))) [IsIntegral B.left] :
    B.left.fromSpecStalk (genericPoint B.left) ≫ B.hom = Spec.map (CommRingCat.ofHom (baseMap B)) := by
  change _ = Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ B.hom.appTop ≫ B.left.presheaf.germ ⊤ _ _)
  rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ, Category.assoc,
    Category.assoc, ← Scheme.toSpecΓ_naturality_assoc]
  simp

theorem generic_eq_of_surjective {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [Surjective f] : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.surjective.range_eq, closure_univ] at h
  exact h.eq (genericPoint_spec Y)

theorem specMap_fieldMap {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    (h : f (genericPoint X) ⤳ genericPoint Y) :
    Spec.map (CommRingCat.ofHom (RationalUnits.fieldMap f h)) ≫ Y.fromSpecStalk (genericPoint Y) =
      X.fromSpecStalk (genericPoint X) ≫ f := by
  refine (congrArg (· ≫ Y.fromSpecStalk (genericPoint Y)) (Spec.map_comp _ _)).trans ?_
  rw [Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

def endMap (f : B ⟶ B) (hf : f.left (genericPoint B.left) = genericPoint B.left) :
    letI := (baseMap B).toAlgebra
    B.left.functionField →ₐ[k] B.left.functionField := by
  let := (baseMap B).toAlgebra
  let g := RationalUnits.fieldMap f.left (specializes_of_eq hf)
  refine ⟨g, fun a => ?_⟩
  have h : Spec.map (CommRingCat.ofHom (baseMap B)) = Spec.map (CommRingCat.ofHom (baseMap B) ≫ CommRingCat.ofHom g) := by
    rw [Spec.map_comp, ← generic_over, ← Category.assoc, specMap_fieldMap, Category.assoc, Over.w]
  exact congr(($(Spec.map_injective h).hom a)).symm

/-- The ground-field action on a nonempty affine chart is compatible with
its embedding into the function field. -/
theorem chart_comp (B : Over (Spec (.of k))) [IsIntegral B.left] {U : B.left.Opens}
    (hU : IsAffineOpen U) (hu : genericPoint B.left ∈ U) :
    letI : Nonempty U := ⟨⟨_, hu⟩⟩
    CommRingCat.ofHom (baseMap B) =
      Spec.preimage (hU.fromSpec ≫ B.hom) ≫ B.left.germToFunctionField U := by
  let : Nonempty U := ⟨⟨_, hu⟩⟩
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_preimage, ← generic_over, ← hU.fromSpecStalk_eq_fromSpecStalk hu,
    IsAffineOpen.fromSpecStalk, Category.assoc]

theorem trdeg_functionField (B : Over (Spec (.of k))) [IsIntegral B.left] {g : ℕ}
    (hg : SmoothOfRelativeDimension g B.hom) :
    letI := (baseMap B).toAlgebra
    Algebra.trdeg k B.left.functionField = g := by
  let := (baseMap B).toAlgebra
  obtain ⟨U,hU,hu,-⟩ := exists_isAffineOpen_mem_and_subset (X := B.left)
    (U := ⊤) (x := genericPoint B.left) trivial
  have : Nonempty U := ⟨⟨_, hu⟩⟩
  let α := Spec.preimage (hU.fromSpec ≫ B.hom)
  let := α.hom.toAlgebra
  have : IsScalarTower k Γ(B.left,U) B.left.functionField :=
    IsScalarTower.of_algebraMap_eq' congr($(chart_comp B hU hu).hom)
  have := functionField_isFractionRing_of_isAffineOpen B.left U hU
  have : FaithfulSMul k Γ(B.left,U) := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k Γ(B.left,U)).injective
  have : FaithfulSMul Γ(B.left,U) B.left.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective Γ(B.left,U) B.left.functionField)
  have : Algebra.IsAlgebraic Γ(B.left,U) B.left.functionField :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors Γ(B.left,U))
  rw [trdeg_eq_of_isAlgebraic_top k Γ(B.left,U) B.left.functionField]
  exact trdeg_eq_of_smoothOfRelativeDimension k _ B.hom g hg Γ(B.left,U) hU.fromSpec inferInstance
    (Spec.map_preimage _).symm

theorem endMap_germ (f : B ⟶ B) (hf : f.left (genericPoint B.left) = genericPoint B.left)
    {U : B.left.Opens} (h : genericPoint B.left ∈ U) (h' : genericPoint B.left ∈ f.left ⁻¹ᵁ U)
    (a : Γ(B.left, U)) :
    letI := (baseMap B).toAlgebra
    endMap f hf (B.left.presheaf.germ U _ h a) =
      B.left.presheaf.germ (f.left ⁻¹ᵁ U) _ h' (f.left.app U a) :=
  RationalUnits.fieldMap_germ _ _ h h' a

end New.WeakNeron.ProperTorsion.GenericDegree
