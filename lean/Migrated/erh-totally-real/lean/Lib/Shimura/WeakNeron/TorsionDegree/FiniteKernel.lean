import Lib.Shimura.AbelianScheme.CMSeparableIsogeny
import Lib.General.Geometry.PointsOfProperSchemes
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Etale.Field

/-! # Prime-to-characteristic torsion on a proper smooth commutative group

Multiplication by an invertible integer has a finite scheme-theoretic kernel.
Its rational points inject into the dual of the kernel algebra by evaluation.
The group need not come equipped with surjectivity of all integer multiples.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace New.WeakNeron.TorsionDegree

open scoped CategoryTheory.Obj

/-- Evaluate rational points of a finite kernel on its representing algebra. -/
def kernelPointsEquiv {k : Type} [Field k] {A B : Over (Spec (.of k))} [AddObj B]
    {f : A ⟶ B} {D : CommAlgCat k} {j : specOver k D ⟶ A}
    (h : Variety.IsFiniteKernelRing f D j) : (D →ₐ[k] k) ≃ {x : 𝟙_ _ ⟶ A // x ≫ f = 0} := by
  let base : specOver k k ≅ 𝟙_ (Over (Spec (.of k))) := Over.isoMk (Iso.refl _) (by simp [specOver])
  let e := Equiv.ofBijective _ (specOver.map_bijective (R := k) (C := D) (D := k))
  let toPoint (a : D →ₐ[k] k) : {x : 𝟙_ _ ⟶ A // x ≫ f = 0} :=
    ⟨base.inv ≫ e a ≫ j, by rw [Category.assoc, Category.assoc,h.comp_eq_zero,comp_zero,comp_zero]⟩
  have := h.isClosedImmersion
  have : Mono j := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono j.left))
  apply Equiv.ofBijective toPoint
  refine ⟨fun a b eq ↦ e.injective ((cancel_mono j).mp ((cancel_epi base.inv).mp (congrArg Subtype.val eq))),?_⟩
  intro x
  obtain ⟨y,hy⟩ := h.exists_comp_eq x.1 x.2
  refine ⟨e.symm (base.hom ≫ y), Subtype.ext ?_⟩
  change base.inv ≫ e (e.symm _) ≫ j = x.1
  rw [e.apply_symm_apply, Category.assoc, base.inv_hom_id_assoc,hy]

/-- A finite morphism kernel has at most as many rational points as its algebra has rank. -/
theorem finiteKernel_card_le {k : Type} [Field k] {A B : Over (Spec (.of k))} [AddObj B]
    {f : A ⟶ B} {D : CommAlgCat k} {j : specOver k D ⟶ A}
    (h : Variety.IsFiniteKernelRing f D j) :
    Finite {x : 𝟙_ _ ⟶ A // x ≫ f = 0} ∧
      Nat.card {x : 𝟙_ _ ⟶ A // x ≫ f = 0} ≤ Module.finrank k D := by
  have := h.finite
  exact ⟨Finite.of_equiv _ (kernelPointsEquiv h),
    (Nat.card_congr (kernelPointsEquiv h).symm).le.trans (card_algHom_le_finrank k D k)⟩

/-- In the unramified case the algebra of the kernel is a product of copies of the
ground field, and the number of rational points equals its rank. -/
theorem finiteKernel_card_eq {k : Type} [Field k] [IsSepClosed k] {A B : Over (Spec (.of k))} [AddObj B]
    {f : A ⟶ B} {D : CommAlgCat k} {j : specOver k D ⟶ A}
    (h : Variety.IsFiniteKernelRing f D j) [FormallyUnramified f.left] :
    Nat.card {x : 𝟙_ _ ⟶ A // x ≫ f = 0} = Module.finrank k D := by
  have := h.isClosedImmersion
  have : Mono j := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono j.left))
  have pb : IsPullback j (toUnit _) f (AddMonObj.zero : 𝟙_ _ ⟶ B) := by
    refine .mk' h.comp_eq_zero (fun _ _ _ eq _ ↦ (cancel_mono j).mp eq) ?_
    intro T x y e
    obtain ⟨z,hz⟩ := h.exists_comp_eq x (by rwa [toUnit_unique y (toUnit T)] at e)
    exact ⟨z,hz,toUnit_unique _ _⟩
  have : FormallyUnramified (specOver k D).hom :=
    MorphismProperty.of_isPullback (P := @FormallyUnramified) (pb.map (Over.forget _)) (inferInstance : FormallyUnramified f.left)
  have : Algebra.FormallyUnramified k D := RingHom.formallyUnramified_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mp this)
  have := h.finite
  have : Algebra.FormallyEtale k D := .of_formallyUnramified_of_field k D
  have : IsArtinianRing D := .of_finite k D
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed k D
  classical
  let _ := Fintype.ofFinite (PrimeSpectrum D)
  let ev (x : PrimeSpectrum D) := (Pi.evalAlgHom k (fun _ : PrimeSpectrum D ↦ k) x).comp e.toAlgHom
  have hi : Function.Injective ev := by
    intro x y eq
    by_contra hxy
    have h₁ := DFunLike.congr_fun eq (e.symm (Pi.single x 1))
    simp [ev,Ne.symm hxy] at h₁
  refine le_antisymm (finiteKernel_card_le h).2 ?_
  rw [e.toLinearEquiv.finrank_eq,Module.finrank_pi, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr (kernelPointsEquiv h)]
  exact Nat.card_le_card_of_injective ev hi

/-- Finiteness follows from properness of multiplication and its unramified tangent map. -/
theorem isFinite_nsmul {k : Type} [Field k] {B : Over (Spec (.of k))} [AddObj B]
    [IsProper B.hom] {g m : ℕ} (hd : SmoothOfRelativeDimension g B.hom) (hm : (m : k) ≠ 0) :
    IsFinite (m • 𝟙 B).left := by
  let f := m • 𝟙 B
  have : FormallyUnramified f.left := Variety.formallyUnramified_nsmul_of_dimension hd hm
  have : IsProper f.left := inferInstance
  have : LocallyQuasiFinite f.left := by
    refine ⟨fun {U} hU {V} hV e ↦ ?_⟩
    have := f.left.formallyUnramified_appLE hU hV e
    have := f.left.finiteType_appLE hU hV e
    algebraize [(f.left.appLE U V e).hom]
    exact inferInstanceAs (Algebra.QuasiFinite _ _)
  exact IsFinite.of_isProper_of_locallyQuasiFinite f.left

/-- The actual torsion subgroup, including its cardinal bound in terms of the finite kernel ring. -/
theorem exists_finite_torsion_ring {k : Type} [Field k] {B : Over (Spec (.of k))} [AddObj B]
    [IsProper B.hom] {g m : ℕ} (hd : SmoothOfRelativeDimension g B.hom) (hm : (m : k) ≠ 0) :
    ∃ (D : CommAlgCat k) (j : specOver k D ⟶ B), Variety.IsFiniteKernelRing (m • 𝟙 B) D j ∧
      Finite {x : 𝟙_ _ ⟶ B // m • x = 0} ∧
      Nat.card {x : 𝟙_ _ ⟶ B // m • x = 0} ≤ Module.finrank k D := by
  obtain ⟨D,j,h⟩ := Variety.exists_finite_kernel_ring (f := m • 𝟙 B) (isFinite_nsmul hd hm)
  refine ⟨D,j,h,?_⟩
  simpa only [comp_nsmul, Category.comp_id] using finiteKernel_card_le h

end New.WeakNeron.TorsionDegree
