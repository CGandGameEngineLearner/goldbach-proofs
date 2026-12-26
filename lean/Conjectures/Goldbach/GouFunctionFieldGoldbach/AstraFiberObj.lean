import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.AlgebraicGeometry.Sites.Etale
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Coefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.Proper
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChange
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerShriekComposition
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sites.PointConstantSheaf
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.UpperLowerStar.ConstantSheaf
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Finite.Exact
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.Affine
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.HasDerivedCategory
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.ConcreteCoefficients
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Sites.SheafComposeMonoidal
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.UpperLowerStar.ExtendScalars
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sites.ModulePointFunctions
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerShriek
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.DenseCompactification
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.FieldBaseChangeDimension
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Finiteness.CohomologicalDimension
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerShriekToLowerStar

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3NarrowBC
section
section
universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

variable (Λ : Type (u + 1)) [CommRing Λ] {X Y : Scheme.{u}}

section Exchange

variable {X' Y' : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}














theorem wave3_narrow_isIso_rightDerivedLowerShriekOfCompactificationBaseChangeMap_of_finite [Finite Λ]
    (sq : IsPullback g' f' f g) (c : Compactification f) :
    IsIso (rightDerivedLowerShriekOfCompactificationBaseChangeMap (ModuleCat.{u + 1} Λ) sq c) :=
  have := isIso_derivedBaseChangeMap_of_isProper_of_isAddTorsion_ring Λ isAddTorsion_of_finite
    (IsPullback.of_hasPullback c.g g)
  isIso_rightDerivedLowerShriekOfCompactificationBaseChangeMap _ sq c

















theorem wave3_narrow_isIso_rightDerivedLowerShriekBaseChangeMap [Finite Λ] [HasCompactification f]
    [HasCompactification f'] [QuasiCompact f'] (sq : IsPullback g' f' f g) :
    IsIso (rightDerivedLowerShriekBaseChangeMap Λ sq) := by
  have h₁ := wave3_narrow_isIso_rightDerivedLowerShriekOfCompactificationBaseChangeMap_of_finite Λ sq
    (HasCompactification.compactification f)
  let e := Functor.isoWhiskerLeft L((g')^*[ModuleCat.{u + 1} Λ])
    (rightDerivedLowerShriekIso Λ (Compactification.ofIsPullback sq
      (HasCompactification.compactification f)))
  unfold rightDerivedLowerShriekBaseChangeMap
  exact IsIso.comp_isIso' h₁ e.isIso_hom

end Exchange

end Etale
end AlgebraicGeometry

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBCNarrow
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
namespace AstraGWX
noncomputable section
universe u
variable (Λ : Type (u+1)) [CommRing Λ] {k : Type u} [Field k] [IsSepClosed k]
    {X Y V : Scheme.{u}} (g : V ⟶ Spec (.of k))

set_option maxHeartbeats 1000000 in
lemma pointConstant (K : DerivedCategory (Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u+1} Λ))) (q : ℤ) :
    Sheaf.IsConstant V.smallEtaleTopology ((DerivedCategory.homologyFunctor _ q).obj
      (L((g)^*[ModuleCat.{u+1} Λ]).obj K)) := by
  let E := (constantSheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u+1} Λ)).asEquivalence
  let F := (DerivedCategory.homologyFunctor _ q).obj K
  refine ⟨E.inverse.obj F, ⟨?_⟩⟩
  exact ((constantSheafCompUpperStarIso Λ g).app (E.inverse.obj F)).symm ≪≫
    ((g)^*[ModuleCat.{u+1} Λ]).mapIso (E.counitIso.app F) ≪≫
    (((g)^*[ModuleCat.{u+1} Λ]).mapDerivedCategoryHomologyFunctorIso q).app K ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso
      ((leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u+1} Λ) g).app K).symm

set_option maxHeartbeats 1000000 in
lemma cartesianConstant [Finite Λ] {g' : X ⟶ Y} {p : X ⟶ V} {f : Y ⟶ Spec (.of k)}
    [HasCompactification p] [HasCompactification f] [QuasiCompact p]
    (sq : IsPullback g' p f g) (K : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u+1} Λ))) (q : ℤ) :
    Sheaf.IsConstant V.smallEtaleTopology ((DerivedCategory.homologyFunctor _ q).obj
      (R(p)_![ModuleCat.{u+1} Λ].obj (L((g')^*[ModuleCat.{u+1} Λ]).obj K))) := by
  have := wave3_narrow_isIso_rightDerivedLowerShriekBaseChangeMap Λ sq
  let e := (asIso (rightDerivedLowerShriekBaseChangeMap Λ sq)).app K
  have h := pointConstant Λ g (R(f)_![ModuleCat.{u+1} Λ].obj K) q
  obtain ⟨M, ⟨i⟩⟩ := h.mem_essImage
  exact ⟨M,⟨i ≪≫ (DerivedCategory.homologyFunctor _ q).mapIso e⟩⟩

end
end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCompose
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
namespace AstraGWX
noncomputable section
universe u
variable (Λ : Type (u+1)) [CommRing Λ] [Finite Λ] {k : Type u} [Field k] [IsSepClosed k]
    {I Z X Y V : Scheme.{u}} (g : V ⟶ Spec (.of k))

set_option maxHeartbeats 1000000 in
abbrev CF (A : Type (u+1)) [CommRing A] (S : Scheme.{u}) (M : ModuleCat.{u+1} A) :=
  (constantSheaf S.smallEtaleTopology (ModuleCat.{u+1} A)).obj M
set_option maxHeartbeats 1000000 in
abbrev sing (A : Type (u+1)) [CommRing A] (S : Scheme.{u}) :=
  DerivedCategory.singleFunctor (Sheaf S.smallEtaleTopology (ModuleCat.{u+1} A)) 0
set_option maxHeartbeats 1000000 in
def pullCF (h : I ⟶ Y) (M : ModuleCat.{u+1} Λ) :
    L((h)^*[ModuleCat.{u+1} Λ]).obj ((sing Λ Y).obj (CF Λ Y M)) ≅
      (sing Λ I).obj (CF Λ I M) :=
  (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u+1} Λ) h).app _ ≪≫
    (((h)^*[ModuleCat.{u+1} Λ]).mapDerivedCategorySingleFunctor 0).app _ ≪≫
      (sing Λ I).mapIso ((constantSheafCompUpperStarIso Λ h).app M)

set_option maxHeartbeats 1000000 in
lemma cartesianCF {g' : I ⟶ Y} {p : I ⟶ V} {f : Y ⟶ Spec (.of k)}
    [HasCompactification p] [HasCompactification f] [QuasiCompact p]
    (sq : IsPullback g' p f g) (M : ModuleCat.{u+1} Λ) (q : ℤ) :
    Sheaf.IsConstant V.smallEtaleTopology ((DerivedCategory.homologyFunctor _ q).obj
      (R(p)_![ModuleCat.{u+1} Λ].obj ((sing Λ I).obj (CF Λ I M)))) := by
  obtain ⟨N, ⟨e⟩⟩ := (cartesianConstant Λ g sq ((sing Λ Y).obj (CF Λ Y M)) q).mem_essImage
  exact ⟨N,⟨e ≪≫ (DerivedCategory.homologyFunctor _ q).mapIso
    (R(p)_![ModuleCat.{u+1} Λ].mapIso (pullCF Λ g' M))⟩⟩

variable (i : I ⟶ Z) [IsOpenImmersion i] (b : Z ⟶ X) [IsFinite b]
set_option maxHeartbeats 1000000 in
def finCompact : Compactification (i ≫ b) := ⟨Z,b,i,rfl,inferInstance,inferInstance⟩
set_option maxHeartbeats 1000000 in
def finPush (F : Sheaf I.smallEtaleTopology (ModuleCat.{u+1} Λ))
    [HasCompactification (i ≫ b)] [QuasiCompact (i ≫ b)] :
    R(i ≫ b)_![ModuleCat.{u+1} Λ].obj ((sing Λ I).obj F) ≅
      (sing Λ X).obj ((b)_*[ModuleCat.{u+1} Λ].obj ((i)_!open[ModuleCat.{u+1} Λ].obj F)) :=
  ((rightDerivedLowerShriekIso Λ (finCompact i b)).app _).symm ≪≫
    (rightDerivedFunctorLowerStarIsoMapDerivedCategory (ModuleCat.{u+1} Λ) b).app _ ≪≫
    D((b)_*[ModuleCat.{u+1} Λ]).mapIso ((((i)_!open[ModuleCat.{u+1} Λ]).mapDerivedCategorySingleFunctor 0).app F) ≪≫
    (((b)_*[ModuleCat.{u+1} Λ]).mapDerivedCategorySingleFunctor 0).app _

set_option maxHeartbeats 1000000 in
lemma stratumCF {g' : I ⟶ Y} (p : X ⟶ V) {f : Y ⟶ Spec (.of k)}
    [HasCompactification p] [HasCompactification f]
    [HasCompactification (i ≫ b)] [QuasiCompact (i ≫ b)]
    [HasCompactification ((i ≫ b) ≫ p)] [QuasiCompact ((i ≫ b) ≫ p)]
    (sq : IsPullback g' (i ≫ b ≫ p) f g) (M : ModuleCat.{u+1} Λ) (q : ℤ) :
    Sheaf.IsConstant V.smallEtaleTopology ((DerivedCategory.homologyFunctor _ q).obj
      (R(p)_![ModuleCat.{u+1} Λ].obj ((sing Λ X).obj
        ((b)_*[ModuleCat.{u+1} Λ].obj ((i)_!open[ModuleCat.{u+1} Λ].obj (CF Λ I M)))))) := by
  rw [← Category.assoc] at sq
  obtain ⟨N, ⟨e⟩⟩ := (cartesianCF Λ g sq M q).mem_essImage
  obtain ⟨t⟩ := nonempty_iso_rightDerivedLowerShriek_comp Λ (i ≫ b) p
  exact ⟨N,⟨e ≪≫ (DerivedCategory.homologyFunctor _ q).mapIso
    (t.app _ ≪≫ R(p)_![ModuleCat.{u+1} Λ].mapIso (finPush Λ i b (CF Λ I M)))⟩⟩

end
end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraUnit
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
namespace AstraGWX
noncomputable section

variable (k : Type) [Field k] (L r : ℕ)
set_option maxHeartbeats 800000 in
theorem ftC (ι : Type) [Finite ι] :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial ι k))) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 (inferInstance : Algebra.FiniteType k (MvPolynomial ι k))
set_option maxHeartbeats 800000 in
theorem ftV : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
    (MvPolynomial.rename (Sum.inr : Fin r → Fin L ⊕ Fin r) (R := k)).toRingHom)) := by
  let p := Spec.map (CommRingCat.ofHom
    (MvPolynomial.rename (Sum.inr : Fin r → Fin L ⊕ Fin r) (R := k)).toRingHom)
  let g := Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin r) k))
  have e : p ≫ g = Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : k →+* MvPolynomial (Fin L ⊕ Fin r) k)) := by
    unfold p g
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact MvPolynomial.rename_C _ _
  have : LocallyOfFiniteType (p ≫ g) := e ▸ ftC k _
  exact locallyOfFiniteType_of_comp p g

universe u
variable (Λ : Type (u+1)) [CommRing Λ] [Finite Λ]
    {K : Type u} [Field K] [IsSepClosed K] {I Z X Y V : Scheme.{u}} (g : V ⟶ Spec (.of K))
set_option maxHeartbeats 800000 in
def unitConst (S : Scheme.{u}) :
    𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u+1} Λ)) ≅ CF Λ S (ModuleCat.of Λ Λ) :=
  Functor.Monoidal.εIso (presheafToSheaf S.smallEtaleTopology (ModuleCat.{u+1} Λ))

set_option maxHeartbeats 800000 in
lemma stratumUnit (i : I ⟶ Z) [IsOpenImmersion i] (b : Z ⟶ X) [IsFinite b]
    {g' : I ⟶ Y} (p : X ⟶ V) {f : Y ⟶ Spec (.of K)}
    [IsAffine Y] [IsAffine I] [IsAffine X] [IsAffine V]
    [LocallyOfFiniteType p] [LocallyOfFiniteType f] [HasCompactification p]
    (sq : IsPullback g' (i ≫ b ≫ p) f g) (q : ℤ) :
    Sheaf.IsConstant V.smallEtaleTopology ((DerivedCategory.homologyFunctor _ q).obj
      (R(p)_![ModuleCat.{u+1} Λ].obj ((sing Λ X).obj
        ((b)_*[ModuleCat.{u+1} Λ].obj ((i)_!open[ModuleCat.{u+1} Λ].obj (𝟙_ _)))))) := by
  have : HasCompactification f := HasCompactification.of_isQuasiAffine f
  have : HasCompactification (i ≫ b) := (finCompact i b).hasCompactification
  have : HasCompactification ((i ≫ b) ≫ p) := HasCompactification.of_isQuasiAffine _
  obtain ⟨N, ⟨e⟩⟩ := (stratumCF Λ g i b p sq (ModuleCat.of Λ Λ) q).mem_essImage
  exact ⟨N, ⟨e ≪≫ (DerivedCategory.homologyFunctor _ q).mapIso
    (R(p)_![ModuleCat.{u+1} Λ].mapIso ((sing Λ X).mapIso
      ((b)_*[ModuleCat.{u+1} Λ].mapIso ((i)_!open[ModuleCat.{u+1} Λ].mapIso (unitConst Λ I).symm))))⟩⟩


end
end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBase
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraHermite
noncomputable section

set_option maxHeartbeats 800000 in
lemma basePush {k A : Type} [CommRing k] [CommRing A] (φ : k →+* A) (r : ℕ) :
    IsPushout (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin r) k))
      (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin r) A))
      (CommRingCat.ofHom (MvPolynomial.map φ)) := by
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun t => CommRingCat.ofHom (MvPolynomial.eval₂Hom t.inl.hom
      (fun i => t.inr.hom (MvPolynomial.X i)))) ?_ ?_ ?_⟩⟩
  · apply CommRingCat.hom_ext
    apply RingHom.ext; intro c
    exact (MvPolynomial.map_C φ c).symm
  · intro t
    apply CommRingCat.hom_ext
    ext c
    exact MvPolynomial.eval₂Hom_C _ _ _
  · intro t
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.eval₂Hom t.inl.hom _ (MvPolynomial.map φ (MvPolynomial.C c)) = _
      rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
      exact congrArg (fun f => CommRingCat.Hom.hom f c) t.condition
    · intro i
      change MvPolynomial.eval₂Hom t.inl.hom _ (MvPolynomial.map φ (MvPolynomial.X i)) = _
      rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
  · intro t m h₁ h₂
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change m.hom (MvPolynomial.C c) = MvPolynomial.eval₂Hom t.inl.hom _ (MvPolynomial.C c)
      rw [MvPolynomial.eval₂Hom_C]
      exact congrArg (fun f => CommRingCat.Hom.hom f c) h₁
    · intro i
      change m.hom (MvPolynomial.X i) = MvPolynomial.eval₂Hom t.inl.hom _ (MvPolynomial.X i)
      rw [MvPolynomial.eval₂Hom_X']
      have h := congrArg (fun f => CommRingCat.Hom.hom f (MvPolynomial.X i)) h₂
      change m.hom (MvPolynomial.map φ (MvPolynomial.X i)) = _ at h
      rw [MvPolynomial.map_X] at h
      exact h


variable (k : Type) [Field k] (L r : ℕ)
set_option maxHeartbeats 800000 in
abbrev aff (k : Type) [Field k] (ι : Type) := Spec (.of (MvPolynomial ι k))
set_option maxHeartbeats 800000 in
abbrev aC (k : Type) [Field k] (ι : Type) := Spec.map
  (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial ι k))
set_option maxHeartbeats 800000 in
abbrev pW := Spec.map (CommRingCat.ofHom
  (MvPolynomial.rename (Sum.inl : Fin L → Fin L ⊕ Fin r) (R := k)).toRingHom)
set_option maxHeartbeats 800000 in
abbrev pV := Spec.map (CommRingCat.ofHom
  (MvPolynomial.rename (Sum.inr : Fin r → Fin L ⊕ Fin r) (R := k)).toRingHom)
set_option maxHeartbeats 800000 in
theorem affineCartesian :
    IsPullback (pW k L r) (pV k L r) (aC k (Fin L)) (aC k (Fin r)) := by
  apply IsPullback.flip
  apply isPullback_SpecMap_of_isPushout
  refine (basePush (MvPolynomial.C : k →+* MvPolynomial (Fin r) k) L).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (MvPolynomial.sumRingEquiv k (Fin L) (Fin r)).symm.toCommRingCatIso
    (by simp) (by simp) ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      exact (MvPolynomial.sumRingEquiv_symm_C_C k (Fin L) (Fin r) c).trans
        (MvPolynomial.rename_C _ _).symm
    · intro i
      exact (MvPolynomial.sumRingEquiv_symm_C_X k (Fin L) (Fin r) i).trans
        (MvPolynomial.rename_X _ _).symm
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change (MvPolynomial.sumRingEquiv k (Fin L) (Fin r)).symm
        (MvPolynomial.map MvPolynomial.C (MvPolynomial.C c)) =
        MvPolynomial.rename Sum.inl (MvPolynomial.C c)
      rw [MvPolynomial.map_C, MvPolynomial.sumRingEquiv_symm_C_C, MvPolynomial.rename_C]
    · intro i
      change (MvPolynomial.sumRingEquiv k (Fin L) (Fin r)).symm
        (MvPolynomial.map MvPolynomial.C (MvPolynomial.X i)) =
        MvPolynomial.rename Sum.inl (MvPolynomial.X i)
      rw [MvPolynomial.map_X, MvPolynomial.sumRingEquiv_symm_X, MvPolynomial.rename_X]

set_option maxHeartbeats 800000 in
instance compactV : HasCompactification (pV k L r) := by
  have := ftV k L r
  exact HasCompactification.of_isQuasiAffine _

set_option maxHeartbeats 800000 in
lemma baseConstant [IsSepClosed k] (Λ : Type 1) [CommRing Λ] [Finite Λ] (q : ℤ) :
    Sheaf.IsConstant (aff k (Fin r)).smallEtaleTopology
      ((DerivedCategory.homologyFunctor _ q).obj
        (R(pV k L r)_![ModuleCat.{1} Λ].obj ((sing Λ (aff k (Fin L ⊕ Fin r))).obj (𝟙_ _)))) := by
  have : LocallyOfFiniteType (aC k (Fin L)) := ftC k _
  have : HasCompactification (aC k (Fin L)) := HasCompactification.of_isQuasiAffine _
  obtain ⟨N, ⟨e⟩⟩ := (cartesianCF Λ (aC k (Fin r)) (affineCartesian k L r)
    (ModuleCat.of Λ Λ) q).mem_essImage
  exact ⟨N,⟨e ≪≫ (DerivedCategory.homologyFunctor _ q).mapIso
    (R(pV k L r)_![ModuleCat.{1} Λ].mapIso ((sing Λ _).mapIso (unitConst Λ _).symm))⟩⟩

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraRelativeSES
section
open CategoryTheory CategoryTheory.Limits
namespace AstraGWX
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]



structure Closed (P : C → Prop) : Prop where
  ker : ∀ {X Y : C} (f : X ⟶ Y), P X → P Y → P (kernel f)
  coker : ∀ {X Y : C} (f : X ⟶ Y), P X → P Y → P (cokernel f)
  ext : ∀ (S : ShortComplex C), S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂

variable {P : C → Prop}


theorem middle (cl : Closed P) {A B M D E : C}
    (f : A ⟶ B) (g : B ⟶ M) (h : M ⟶ D) (i : D ⟶ E)
    (fg : f ≫ g = 0) (gh : g ≫ h = 0) (hi : h ≫ i = 0)
    (l : (ShortComplex.mk f g fg).Exact)
    (m : (ShortComplex.mk g h gh).Exact)
    (r : (ShortComplex.mk h i hi).Exact)
    (a : P A) (b : P B) (d : P D) (e : P E) : P M := by
  let u := cokernel.desc f g fg
  let w := kernel.lift i h hi
  have hu : cokernel.π f ≫ u = g := cokernel.π_desc _ _ _
  have hw : w ≫ kernel.ι i = h := kernel.lift_ι _ _ _
  have z : u ≫ w = 0 := by
    rw [← cancel_epi (cokernel.π f), ← cancel_mono (kernel.ι i),
      ← Category.assoc, hu, Category.assoc, hw, gh, comp_zero, zero_comp]
  have mid : (ShortComplex.mk u w z).Exact := by
    apply (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).2
    change kernel.ι w ≫ cokernel.π u = 0
    apply m.comp_eq_zero
    · change kernel.ι w ≫ h = 0
      rw [← hw, ← Category.assoc, kernel.condition, zero_comp]
    · change g ≫ cokernel.π u = 0
      rw [← hu, Category.assoc, cokernel.condition, comp_zero]
  exact cl.ext _ (ShortComplex.ShortExact.mk' mid l.mono_cokernelDesc r.epi_kernelLift)
    (cl.coker f a b) (cl.ker i d e)


def Window (A B M D E : C) : Prop :=
  ∃ (f : A ⟶ B) (g : B ⟶ M) (h : M ⟶ D) (i : D ⟶ E)
    (fg : f ≫ g = 0) (gh : g ≫ h = 0) (hi : h ≫ i = 0),
    (ShortComplex.mk f g fg).Exact ∧ (ShortComplex.mk g h gh).Exact ∧
    (ShortComplex.mk h i hi).Exact

theorem Window.center {A B M D E : C} (win : Window A B M D E) (cl : Closed P)
    (a : P A) (b : P B) (d : P D) (e : P E) : P M := by
  obtain ⟨f,g,h,i,fg,gh,hi,l,m,r⟩ := win
  exact middle cl f g h i fg gh hi l m r a b d e


theorem descend (cl : Closed P) (B F : ℕ → ℤ → C) (t : ℤ) (N : ℕ)
    (les : ∀ i < N, ∀ q : ℤ,
      Window (F i (q-1)) (B (i+1) (q-1)) (B i q) (F i q) (B (i+1) q))
    (strata : ∀ i < N, ∀ q : ℤ, P (F i q))
    (top : ∀ q : ℤ, t - N ≤ q → P (B N q)) :
    ∀ q : ℤ, t ≤ q → P (B 0 q) := by
  induction N with
  | zero => simpa using top
  | succ n ih =>
    refine ih (fun i hi => les i (by omega)) (fun i hi => strata i (by omega)) ?_
    intro q hq
    exact (les n (by omega) q).center cl (strata n (by omega) _)
      (top _ (by omega)) (strata n (by omega) _) (top _ (by omega))



theorem liftTower (cl : Closed P) (E : ℕ → ℤ → C) (t : ℤ)
    (les : ∀ m, ∀ q : ℤ,
      Window (E 0 (q-1)) (E m q) (E (m+1) q) (E 0 q) (E m (q+1)))
    (base : ∀ q : ℤ, t ≤ q → P (E 0 q)) :
    ∀ m, ∀ q : ℤ, t < q → P (E m q) := by
  intro m
  induction m with
  | zero => exact fun q hq => base q (by omega)
  | succ m ih =>
    intro q hq
    exact (les m q).center cl (base _ (by omega)) (ih _ hq)
      (base _ (by omega)) (ih _ (by omega))
end AstraGWX

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraConstants
section
open CategoryTheory CategoryTheory.Limits
namespace AstraGWX
universe u v w z
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D] [Abelian D]
variable (J : GrothendieckTopology C) [HasSheafify J D]
  [HasTerminal C] [(constantSheaf J D).Full] [(constantSheaf J D).Faithful]
  [(constantSheaf J D).PreservesZeroMorphisms] [PreservesFiniteLimits (constantSheaf J D)]
  [PreservesFiniteColimits (constantSheaf J D)]

set_option maxHeartbeats 1000000 in
theorem closedConstant
    (lift : ∀ (S : ShortComplex (Sheaf J D)), S.ShortExact →
      Sheaf.IsConstant J S.X₁ → Sheaf.IsConstant J S.X₃ →
      Epi (((sheafSections J D).obj (Opposite.op (⊤_ C))).map S.g)) :
    Closed (Sheaf.IsConstant J : Sheaf J D → Prop) := by
  let F := constantSheaf J D
  let R := (sheafSections J D).obj (Opposite.op (⊤_ C))
  let adj : F ⊣ R := constantSheafAdj J D terminalIsTerminal
  have : R.IsRightAdjoint := ⟨F, ⟨adj⟩⟩
  have : F.IsLeftAdjoint := ⟨R, ⟨adj⟩⟩
  constructor
  · intro X Y f hx hy
    obtain ⟨A, ⟨e⟩⟩ := hx.mem_essImage
    obtain ⟨B, ⟨i⟩⟩ := hy.mem_essImage
    let g := F.preimage (e.hom ≫ f ≫ i.inv)
    have eq : F.map g ≫ i.hom = e.hom ≫ f := by simp [g]
    exact ⟨kernel g, ⟨PreservesKernel.iso F g ≪≫ kernel.mapIso _ f e i eq⟩⟩
  · intro X Y f hx hy
    obtain ⟨A, ⟨e⟩⟩ := hx.mem_essImage
    obtain ⟨B, ⟨i⟩⟩ := hy.mem_essImage
    let g := F.preimage (e.hom ≫ f ≫ i.inv)
    have eq : F.map g ≫ i.hom = e.hom ≫ f := by simp [g]
    exact ⟨cokernel g, ⟨PreservesCokernel.iso F g ≪≫ cokernel.mapIso _ f e i eq⟩⟩
  · intro S ex hx hz
    have : Mono S.f := ex.mono_f
    have : Epi (R.map S.g) := lift S ex hx hz
    have he : (S.map (R ⋙ F)).ShortExact :=
      ShortComplex.ShortExact.mk'
        (ex.exact.map_of_mono_of_preservesKernel (R ⋙ F) ex.mono_f (by infer_instance))
        (inferInstance : Mono (F.map (R.map S.f)))
        (inferInstance : Epi (F.map (R.map S.g)))
    have iso : IsIso (adj.counit.app S.X₂) :=
      ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' (S.mapNatTrans adj.counit) he ex
        ((Sheaf.isConstant_iff_isIso_counit_app J S.X₁ terminalIsTerminal).mp hx)
        ((Sheaf.isConstant_iff_isIso_counit_app J S.X₃ terminalIsTerminal).mp hz)
    exact ⟨R.obj S.X₂, ⟨asIso (adj.counit.app S.X₂)⟩⟩
end AstraGWX


end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraEtale
section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Etale
namespace AstraGWX
universe u v w w'
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]

theorem liftSection {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (ex : S.ShortExact)
    (h : Subsingleton (Sheaf.H S.X₁ 1)) {T : C} (ht : IsTerminal T)
    (x : S.X₃.obj.obj (op T)) :
    ∃ y : S.X₂.obj.obj (op T), S.g.hom.app (op T) y = x := by
  let a := (Sheaf.H.equiv₀ S.X₃ ht).symm x
  have ha : (ex.extClass.postcomp _ (show 0+1=1 by rfl)) a = 0 := h.elim _ _
  have hx : ∃ y : Sheaf.H S.X₂ 0, Sheaf.H.map S.g 0 y = a :=
    Abelian.Ext.covariant_sequence_exact₃ _ ex a rfl ha
  obtain ⟨y,hy⟩ := hx
  exact ⟨Sheaf.H.equiv₀ S.X₂ ht y, by simp [Sheaf.H.equiv₀_naturality, hy, a]⟩

section
variable (Λ : Type (u + 1)) [CommRing Λ] (X : Scheme.{u})


noncomputable abbrev astraForget :
    Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ) ⥤
      Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})

instance : (astraForget Λ X).Additive where
  map_add {_ _ _ _} := by
    apply Sheaf.hom_ext
    ext U x
    rfl

instance preservesFiniteLimits_astraForget : PreservesFiniteLimits (astraForget Λ X) := by
  have : PreservesFiniteLimits (astraForget Λ X ⋙ sheafToPresheaf _ AddCommGrpCat.{u + 1}) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf _ _ ⋙
      (Functor.whiskeringRight X.Etaleᵒᵖ _ _).obj
        (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)

instance preservesFiniteColimits_astraForget : PreservesFiniteColimits (astraForget Λ X) := by
  have hadj := ModuleCat.forget₂CoinduceAdj.{u + 1} Λ
  have : PreservesLimitsOfSize.{u, u + 1} (ModuleCat.coinduce.{u + 1} Λ) :=
    hadj.rightAdjoint_preservesLimits
  have : X.smallEtaleTopology.HasSheafCompose (ModuleCat.coinduce.{u + 1} Λ) :=
    hasSheafCompose_of_preservesLimitsOfSize _
  have := (Sheaf.adjunction X.smallEtaleTopology hadj).isLeftAdjoint
  exact preservesFiniteColimits_of_natIso
    (sheafToPresheafCompWhiskeringRightCompPresheafToSheafIso _ _)


end

variable (X : Scheme.{u}) [ConnectedSpace X] (Λ : Type (u + 1)) [CommRing Λ]
variable [HasExt.{u+1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u+1})]
set_option maxHeartbeats 1600000 in
theorem closedEtale
    (h1 : ∀ F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ),
      Sheaf.IsConstant X.smallEtaleTopology F →
      Subsingleton (Sheaf.H ((astraForget Λ X).obj F) 1)) :
    Closed (Sheaf.IsConstant X.smallEtaleTopology :
      Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ) → Prop) := by
  have : MorphismProperty.ContainsIdentities @AlgebraicGeometry.Etale.{u} := ⟨fun Z => (inferInstance : AlgebraicGeometry.Etale (𝟙 Z))⟩
  let et : IsTerminal (Scheme.Etale.mk (𝟙 X)) := MorphismProperty.Over.mkIdTerminal @AlgebraicGeometry.Etale.{u} X
  have : HasTerminal X.Etale := et.hasTerminal
  have : PreservesFiniteLimits (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
    comp_preservesFiniteLimits (Functor.const _) (presheafToSheaf _ _)
  have : PreservesFiniteColimits (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
    comp_preservesFiniteColimits (Functor.const _) (presheafToSheaf _ _)
  refine closedConstant (D := ModuleCat.{u+1} Λ) X.smallEtaleTopology ?_
  intro S ex hx _
  apply (ModuleCat.epi_iff_surjective _).2
  intro x
  exact liftSection (ex.map_of_exact (astraForget Λ X)) (h1 _ hx) terminalIsTerminal x
end AstraGWX


end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraShriek
section
open CategoryTheory
open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale
universe u' u
variable (A : Type u') [Category.{u + 1} A] [Abelian A]
  [IsGrothendieckAbelian.{u + 1} A]

noncomputable local instance astraRStarShift {Z Y : Scheme.{u}} (g : Z ⟶ Y) :
    (R((g)_*[A])).CommShift ℤ :=
  (mapDerivedUpperStarLowerStarAdjunction A g).rightAdjointCommShift ℤ

noncomputable local instance astraRShriekShift {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasCompactification f] : (R(f)_![A]).CommShift ℤ :=
  inferInstanceAs ((D(((HasCompactification.compactification f).i)_!open[A]) ⋙
    R(((HasCompactification.compactification f).g)_*[A])).CommShift ℤ)

local instance astraRStarTriangulated {Z Y : Scheme.{u}} (g : Z ⟶ Y) :
    (R((g)_*[A])).IsTriangulated :=
  have := (mapDerivedUpperStarLowerStarAdjunction A g).commShift_of_leftAdjoint ℤ
  (mapDerivedUpperStarLowerStarAdjunction A g).isTriangulated_rightAdjoint

local instance astraRShriekTriangulated {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasCompactification f] : (R(f)_![A]).IsTriangulated :=
  inferInstanceAs ((D(((HasCompactification.compactification f).i)_!open[A]) ⋙
    R(((HasCompactification.compactification f).g)_*[A])).IsTriangulated)


open Pretriangulated AstraGWX
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [HasCompactification f]
variable {S : ShortComplex (Sheaf X.smallEtaleTopology A)}
noncomputable def astraH (q : ℤ) :=
  DerivedCategory.singleFunctor (Sheaf X.smallEtaleTopology A) 0 ⋙
    R(f)_![A] ⋙ DerivedCategory.homologyFunctor (Sheaf Y.smallEtaleTopology A) q

set_option maxHeartbeats 800000 in
theorem astraFront (hS : S.ShortExact) (q : ℤ) :
    Window ((astraH A f (q-1)).obj S.X₂) ((astraH A f (q-1)).obj S.X₃)
      ((astraH A f q).obj S.X₁) ((astraH A f q).obj S.X₂) ((astraH A f q).obj S.X₃) := by
  let T := (R(f)_![A]).mapTriangle.obj hS.singleTriangle
  have ht : T ∈ distTriang _ := (R(f)_![A]).map_distinguished _ hS.singleTriangle_distinguished
  have hq : q-1+1=q := by omega
  refine ⟨(DerivedCategory.homologyFunctor _ (q-1)).map T.mor₂,
    DerivedCategory.HomologySequence.δ T (q-1) q hq,
    (DerivedCategory.homologyFunctor _ q).map T.mor₁,
    (DerivedCategory.homologyFunctor _ q).map T.mor₂,
    DerivedCategory.HomologySequence.comp_δ T ht (q-1) q hq,
    DerivedCategory.HomologySequence.δ_comp T ht (q-1) q hq, ?_,
    DerivedCategory.HomologySequence.exact₃ _ ht (q-1) q hq,
    DerivedCategory.HomologySequence.exact₁ _ ht (q-1) q hq,
    DerivedCategory.HomologySequence.exact₂ _ ht q⟩
  have hz : (DerivedCategory.homologyFunctor (Sheaf Y.smallEtaleTopology A) q).map T.mor₁ ≫ (DerivedCategory.homologyFunctor _ q).map T.mor₂ = 0 := by
    rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ T ht, Functor.map_zero]
  exact hz

set_option maxHeartbeats 800000 in
theorem astraCenter (hS : S.ShortExact) (q : ℤ) :
    Window ((astraH A f (q-1)).obj S.X₃) ((astraH A f q).obj S.X₁)
      ((astraH A f q).obj S.X₂) ((astraH A f q).obj S.X₃) ((astraH A f (q+1)).obj S.X₁) := by
  let T := (R(f)_![A]).mapTriangle.obj hS.singleTriangle
  have ht : T ∈ distTriang _ := (R(f)_![A]).map_distinguished _ hS.singleTriangle_distinguished
  have hq : q-1+1=q := by omega
  refine ⟨DerivedCategory.HomologySequence.δ T (q-1) q hq,
    (DerivedCategory.homologyFunctor _ q).map T.mor₁,
    (DerivedCategory.homologyFunctor _ q).map T.mor₂,
    DerivedCategory.HomologySequence.δ T q (q+1) rfl,
    DerivedCategory.HomologySequence.δ_comp T ht (q-1) q hq, ?_,
    DerivedCategory.HomologySequence.comp_δ T ht q (q+1) rfl,
    DerivedCategory.HomologySequence.exact₁ _ ht (q-1) q hq,
    DerivedCategory.HomologySequence.exact₂ _ ht q,
    DerivedCategory.HomologySequence.exact₃ _ ht q (q+1) rfl⟩
  have hz : (DerivedCategory.homologyFunctor (Sheaf Y.smallEtaleTopology A) q).map T.mor₁ ≫ (DerivedCategory.homologyFunctor _ q).map T.mor₂ = 0 := by
    rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ T ht, Functor.map_zero]
  exact hz
end AlgebraicGeometry.Etale

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraClosure
section
section
noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale

namespace AstraClosure





theorem topologicalKrullDim_le_of_isFinite_surjective
    {Z' Z : Scheme.{u}} [IsAffine Z'] [IsAffine Z]
    (g : Z' ⟶ Z) [IsFinite g] (hsurj : Function.Surjective g.base) :
    topologicalKrullDim Z ≤ topologicalKrullDim Z' := by
  let R := Γ(Z, ⊤)
  let S := Γ(Z', ⊤)
  let φ : R →+* S := g.appTop.hom
  have hInt : φ.IsIntegral := by
    have hfin : (g.app ⊤).hom.Finite := IsFinite.finite_app g ⊤ (isAffineOpen_top Z)
    exact RingHom.IsIntegral.of_finite (by exact hfin)
  let I := RingHom.ker φ
  let Q := R ⧸ I
  let ψ : Q →+* S := RingHom.kerLift φ
  have hψ_inj : Function.Injective ψ := RingHom.kerLift_injective φ
  let _ : Algebra Q S := ψ.toAlgebra
  have : FaithfulSMul Q S := (faithfulSMul_iff_algebraMap_injective Q S).mpr hψ_inj
  have : Algebra.IsIntegral Q S := by
    constructor
    intro s
    obtain ⟨p, hp_monic, hp_eval⟩ := hInt s
    refine ⟨p.map (Ideal.Quotient.mk I), hp_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap Q S).comp (Ideal.Quotient.mk I) = φ := by
      ext r
      rfl
    simpa [hcomp] using hp_eval
  have hdim_eq : ringKrullDim S = ringKrullDim Q := ringKrullDim_eq_of_isIntegral Q S
  have hcomap_surj : Function.Surjective (PrimeSpectrum.comap φ) := by
    have hcomm : g ≫ Z.isoSpec.hom = Z'.isoSpec.hom ≫ Spec.map g.appTop :=
      (Scheme.isoSpec_hom_naturality g).symm
    intro p
    obtain ⟨z', hz'⟩ := hsurj (Z.isoSpec.inv.base p)
    refine ⟨Z'.isoSpec.hom.base z', ?_⟩
    have h1 := congrArg (fun f : Z' ⟶ Spec Γ(Z, ⊤) ↦ f.base z') hcomm
    change Z.isoSpec.hom.base (g.base z') = (PrimeSpectrum.comap φ) (Z'.isoSpec.hom.base z') at h1
    rw [hz'] at h1
    have h2 : Z.isoSpec.hom.base (Z.isoSpec.inv.base p) = p :=
      congrArg (fun f : Spec Γ(Z, ⊤) ⟶ Spec Γ(Z, ⊤) ↦ f.base p) Z.isoSpec.inv_hom_id
    rw [h2] at h1
    exact h1.symm
  have hquot_surj : Function.Surjective (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
    intro p
    obtain ⟨q, rfl⟩ := hcomap_surj p
    refine ⟨PrimeSpectrum.comap ψ q, ?_⟩
    ext r
    rfl
  have hquot_emb : Topology.IsClosedEmbedding (PrimeSpectrum.comap (Ideal.Quotient.mk I)) :=
    PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective
  have hquot_homeo : IsHomeomorph (PrimeSpectrum.comap (Ideal.Quotient.mk I)) :=
    (isHomeomorph_iff_isEmbedding_surjective).mpr ⟨hquot_emb.isEmbedding, hquot_surj⟩
  have hdim_R_Q : topologicalKrullDim (PrimeSpectrum R) = topologicalKrullDim (PrimeSpectrum Q) :=
    (hquot_homeo.topologicalKrullDim_eq _).symm
  have hdim_Z : topologicalKrullDim Z = topologicalKrullDim (PrimeSpectrum R) :=
    Z.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _
  have hdim_Z' : topologicalKrullDim Z' = topologicalKrullDim (PrimeSpectrum S) :=
    Z'.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _
  rw [hdim_Z, hdim_Z', hdim_R_Q, PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Q,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim S, hdim_eq]



theorem topologicalKrullDim_vanishingIdeal_closure_range_comp_le
    {k : Type u} [Field k] {I P Y : Scheme.{u}}
    (jI : I ⟶ P) (qbar : P ⟶ Y) (aY : Y ⟶ Spec (.of k))
    [IsOpenImmersion jI] [IsFinite qbar] [IsAffine Y]
    [LocallyOfFiniteType aY] [QuasiCompact aY] :
    topologicalKrullDim
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨closure (Set.range (jI ≫ qbar).base), isClosed_closure⟩ : TopologicalSpace.Closeds Y)).subscheme ≤
      topologicalKrullDim I := by
  let S_Y : TopologicalSpace.Closeds Y := ⟨closure (Set.range (jI ≫ qbar).base), isClosed_closure⟩
  let I_Y := Scheme.IdealSheafData.vanishingIdeal S_Y
  let Z : Scheme.{u} := I_Y.subscheme
  let ι_Y : Z ⟶ Y := I_Y.subschemeι
  let S' : TopologicalSpace.Closeds P := ⟨closure (Set.range jI.base), isClosed_closure⟩
  let I' := Scheme.IdealSheafData.vanishingIdeal S'
  let Z' : Scheme.{u} := I'.subscheme
  let ι' : Z' ⟶ P := I'.subschemeι
  have hrange' : Set.range ι'.base = closure (Set.range jI.base) := by
    change Set.range I'.subschemeι.base = (S' : Set P)
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]

  let W : Z'.Opens := ι' ⁻¹ᵁ jI.opensRange
  have hW_dense : Dense (W : Set Z') := by
    rw [dense_iff_closure_eq]
    apply ι'.isClosedEmbedding.injective.image_injective
    rw [Set.image_univ, ← ι'.isClosedEmbedding.closure_image_eq, hrange']
    have himg : ι'.base '' (W : Set Z') = Set.range jI.base := by
      ext y
      constructor
      · rintro ⟨z', hz', rfl⟩
        exact hz'
      · intro hy
        have hy' : y ∈ Set.range ι'.base := hrange' ▸ subset_closure hy
        obtain ⟨z', rfl⟩ := hy'
        exact ⟨z', hy, rfl⟩
    rw [himg]
  have hZ'_le_W : topologicalKrullDim Z' ≤ topologicalKrullDim (W : Set Z') := by
    let aZ' : Z' ⟶ Spec (.of k) := ι' ≫ qbar ≫ aY
    have : LocallyOfFiniteType aZ' := by
      dsimp only [aZ']
      infer_instance
    have : QuasiCompact aZ' := by
      dsimp only [aZ']
      infer_instance
    exact topologicalKrullDim_le_of_dense aZ' W hW_dense
  have hW_le_I : topologicalKrullDim (W : Set Z') ≤ topologicalKrullDim I := by
    have hemb : Topology.IsInducing
        (fun z : (W : Set Z') ↦ (⟨ι'.base z.1, z.2⟩ : Set.range jI.base)) :=
      (Topology.IsInducing.subtypeVal.of_comp_iff).mp
        (ι'.isClosedEmbedding.isInducing.comp Topology.IsInducing.subtypeVal)
    calc topologicalKrullDim (W : Set Z')
        ≤ topologicalKrullDim (Set.range jI.base) := hemb.topologicalKrullDim_le
      _ = topologicalKrullDim I :=
          (jI.isOpenEmbedding.isEmbedding.topologicalKrullDim_eq_range).symm

  have hclosed_qbar : IsClosedMap qbar.base := qbar.isClosedMap
  have hrange_comp : Set.range (ι' ≫ qbar).base = Set.range ι_Y.base := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hrange']
    have hcl : qbar.base '' closure (Set.range jI.base) =
        closure (qbar.base '' Set.range jI.base) :=
      Set.Subset.antisymm
        (image_closure_subset_closure_image qbar.continuous)
        (closure_minimal (Set.image_mono subset_closure) (hclosed_qbar _ isClosed_closure))
    rw [hcl, ← Set.range_comp]
    change (S_Y : Set Y) = Set.range I_Y.subschemeι.base
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have : IsReduced Z' := by
    dsimp only [Z', I']
    infer_instance
  let g : Z' ⟶ Z :=
    IsClosedImmersion.lift ι_Y (ι' ≫ qbar) (by
      change I_Y.subschemeι.ker ≤ (ι' ≫ qbar).ker
      rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_eq_vanishingIdeal]
      apply le_of_eq
      dsimp only [I_Y]
      congr 1
      apply TopologicalSpace.Closeds.ext
      change (S_Y : Set Y) = closure (Set.range (ι' ≫ qbar).base)
      rw [hrange_comp]
      change (S_Y : Set Y) = closure (Set.range I_Y.subschemeι.base)
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact (S_Y.isClosed.closure_eq).symm)
  have hg_fac : g ≫ ι_Y = ι' ≫ qbar := IsClosedImmersion.lift_fac _ _ _
  have hg_surj : Function.Surjective g.base := by
    intro z
    have hz : ι_Y.base z ∈ Set.range (ι' ≫ qbar).base := by
      rw [hrange_comp]
      exact ⟨z, rfl⟩
    obtain ⟨z', hz'⟩ := hz
    refine ⟨z', ι_Y.isClosedEmbedding.injective ?_⟩
    have h1 := congrArg (fun f : Z' ⟶ Y ↦ f.base z') hg_fac
    dsimp [Scheme.Hom.comp_base] at h1
    exact h1.trans hz'
  have : IsAffine P := isAffine_of_isAffineHom qbar
  have : IsAffine Z' := isAffine_of_isAffineHom ι'
  have : IsAffine Z := isAffine_of_isAffineHom ι_Y
  have : IsFinite g := by
    have : IsFinite (g ≫ ι_Y) := by
      rw [hg_fac]
      infer_instance
    exact IsFinite.of_comp g ι_Y
  have hZ_le_Z' : topologicalKrullDim Z ≤ topologicalKrullDim Z' :=
    topologicalKrullDim_le_of_isFinite_surjective g hg_surj
  exact hZ_le_Z'.trans (hZ'_le_W.trans hW_le_I)


end AstraClosure

end
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberDim
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace AstraGWX
universe u
variable {k Ω : Type u} [Field k] [Field Ω] {I P X V Y : Scheme.{u}}
    (i : I ⟶ P) [IsOpenImmersion i] (b : P ⟶ X) [IsFinite b]
    (f : X ⟶ V) [IsAffine X] [IsAffine V] [LocallyOfFiniteType f]
    (x : Spec (.of Ω) ⟶ V)

set_option maxHeartbeats 1200000 in
noncomputable abbrev fiberI :=
  pullback.snd i (pullback.fst b (pullback.fst f x)) ≫ pullback.snd b (pullback.fst f x)
set_option maxHeartbeats 1200000 in
theorem fiberDim {u₀ : I ⟶ Y} {a : Y ⟶ Spec (.of k)} [LocallyOfFiniteType a]
    {g : V ⟶ Spec (.of k)} (sq : IsPullback u₀ (i ≫ b ≫ f) a g) :
    topologicalKrullDim
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨closure (Set.range (fiberI i b f x).base), isClosed_closure⟩ :
        TopologicalSpace.Closeds (pullback f x : Scheme.{u}))).subscheme ≤
      topologicalKrullDim Y := by
  let r := pullback.fst f x
  let t := pullback.fst b r
  have h := ((IsPullback.of_hasPullback i t).paste_vert
    ((IsPullback.of_hasPullback b r).paste_vert (IsPullback.of_hasPullback f x))).paste_horiz sq
  refine (AstraClosure.topologicalKrullDim_vanishingIdeal_closure_range_comp_le
    (pullback.snd i t) (pullback.snd b r) (pullback.snd f x)).trans ?_
  rw [IsHomeomorph.topologicalKrullDim_eq _ h.isoPullback.hom.homeomorph.isHomeomorph]
  exact topologicalKrullDim_pullback_le_of_field a (x ≫ g)

end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiber
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
namespace AstraGWX
noncomputable section
universe u
variable (Λ : Type (u+1)) [CommRing Λ] [Finite Λ]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [HasCompactification f] [QuasiCompact f]

set_option maxHeartbeats 1200000 in
lemma zeroOfFibers (F : Sheaf X.smallEtaleTopology (ModuleCat.{u+1} Λ)) (q : ℤ)
    (h : ∀ t : Y, let x := Y.algClosurePoint t
      ∀ [HasCompactification (pullback.snd f x)], IsZero
        ((DerivedCategory.homologyFunctor _ q).obj
        (R(pullback.snd f x)_![ModuleCat.{u+1} Λ].obj
          ((sing Λ _).obj ((pullback.fst f x)^*[ModuleCat.{u+1} Λ].obj F))))) :
    IsZero ((DerivedCategory.homologyFunctor _ q).obj
      (R(f)_![ModuleCat.{u+1} Λ].obj ((sing Λ X).obj F))) := by
  refine isZero_of_forall_isZero_upperStar_algClosurePoint Λ _ fun t => ?_
  let x := Y.algClosurePoint t
  let g := pullback.fst f x
  let p := pullback.snd f x
  let sq := IsPullback.of_hasPullback f x
  have := wave3_narrow_isIso_rightDerivedLowerShriekBaseChangeMap Λ sq
  let e := (asIso (rightDerivedLowerShriekBaseChangeMap Λ sq)).app ((sing Λ X).obj F)
  let K := R(f)_![ModuleCat.{u+1} Λ].obj ((sing Λ X).obj F)
  refine IsZero.of_iso (h t) ((((x)^*[ModuleCat.{u+1} Λ]).mapDerivedCategoryHomologyFunctorIso q).app K ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso
      ((leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u+1} Λ) x).app K).symm ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso e ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso
      (R(p)_![ModuleCat.{u+1} Λ].mapIso
        ((leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u+1} Λ) g).app _ ≪≫
         (((g)^*[ModuleCat.{u+1} Λ]).mapDerivedCategorySingleFunctor 0).app _)))

end
end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCD
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSupported
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
namespace AstraGWX
noncomputable section
universe u
variable (Λ : Type (u+1)) [CommRing Λ] [Finite Λ]
    {k : Type u} [Field k] {X : Scheme.{u}} [IsAffine X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [HasCompactification f]

set_option maxHeartbeats 1800000 in
theorem supportedZero (F : Sheaf X.smallEtaleTopology (ModuleCat.{u+1} Λ))
    (S : Set X) (d : ℕ)
    (hd : topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal
      (⟨closure S, isClosed_closure⟩ : TopologicalSpace.Closeds X)).subscheme ≤ (d : WithBot ℕ∞))
    (hF : IsZero ((Scheme.Opens.ι ⟨(closure S)ᶜ, isClosed_closure.isOpen_compl⟩)^*[ModuleCat.{u+1} Λ].obj F))
    (q : ℤ) (hq : 2*(d:ℤ) < q) :
    IsZero ((DerivedCategory.homologyFunctor _ q).obj
      (R(f)_![ModuleCat.{u+1} Λ].obj ((sing Λ X).obj F))) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨closure S, isClosed_closure⟩ : TopologicalSpace.Closeds X)
  let i := I.subschemeι
  have hij : Set.range i.base = (Set.range (Scheme.Opens.ι
      ⟨(closure S)ᶜ, isClosed_closure.isOpen_compl⟩).base)ᶜ := by
    simp [i, I, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal, Scheme.Opens.range_ι]
  obtain ⟨H, ⟨e⟩⟩ := mem_essImage_lowerStar_of_isZero_upperStar (i := i) hij hF
  have : IsAffine I.subscheme := isAffine_of_isAffineHom i
  have : HasCompactification (i ≫ f) := HasCompactification.of_isQuasiAffine _
  have h := isZero_homology_rightDerivedLowerShriek_singleFunctor_of_two_mul_lt Λ
    (i ≫ f) (i ≫ f) (𝟙 _) (Category.comp_id _) d
    (fun Ω _ _ x => (topologicalKrullDim_pullback_le_of_field (i ≫ f) x).trans hd) H q hq
  obtain ⟨t⟩ := nonempty_iso_rightDerivedLowerShriek_comp Λ i f
  let u : R(i)_![ModuleCat.{u+1} Λ].obj ((sing Λ _).obj H) ≅ (sing Λ X).obj F :=
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u+1} Λ) i).app _ ≪≫
    (rightDerivedFunctorLowerStarIsoMapDerivedCategory (ModuleCat.{u+1} Λ) i).app _ ≪≫
    (((i)_*[ModuleCat.{u+1} Λ]).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (sing Λ X).mapIso e
  exact h.of_iso ((DerivedCategory.homologyFunctor _ q).mapIso
    (t.app _ ≪≫ R(f)_![ModuleCat.{u+1} Λ].mapIso u)).symm

end
end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraRelativeZero
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
namespace AstraGWX
noncomputable section
universe u
variable (Λ : Type (u+1)) [CommRing Λ] [Finite Λ]
    {k : Type u} [Field k] {I P X V Y : Scheme.{u}}
    (i : I ⟶ P) [IsOpenImmersion i] (b : P ⟶ X) [IsFinite b]
    (f : X ⟶ V) [IsAffine X] [IsAffine V] [LocallyOfFiniteType f] [HasCompactification f]

set_option maxHeartbeats 2000000 in
theorem relativeSupportZero {u₀ : I ⟶ Y} {a : Y ⟶ Spec (.of k)} [LocallyOfFiniteType a]
    {g : V ⟶ Spec (.of k)} (sq : IsPullback u₀ (i ≫ b ≫ f) a g)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u+1} Λ))
    (d : ℕ) (hd : topologicalKrullDim Y ≤ (d : WithBot ℕ∞))
    (hoff : ∀ {W : Scheme.{u}} (u : W ⟶ X), (∀ z : W, u z ∉ Set.range (i ≫ b)) →
      IsZero ((u)^*[ModuleCat.{u+1} Λ].obj F))
    (q : ℤ) (hq : 2*(d:ℤ) < q) :
    IsZero ((DerivedCategory.homologyFunctor _ q).obj
      (R(f)_![ModuleCat.{u+1} Λ].obj ((sing Λ X).obj F))) := by
  refine zeroOfFibers Λ f F q ?_
  intro t x hc
  let r := pullback.fst f x
  let S := Set.range (fiberI i b f x).base
  let U : (pullback f x : Scheme.{u}).Opens := ⟨(closure S)ᶜ, isClosed_closure.isOpen_compl⟩
  refine supportedZero Λ (pullback.snd f x) _ S d ((fiberDim i b f x sq).trans hd) ?_ q hq
  refine IsZero.of_iso (hoff (U.ι ≫ r) ?_) ((Etale.upperStarComp (ModuleCat.{u+1} Λ) U.ι r).app F).symm
  intro z hz
  apply z.2
  apply subset_closure
  obtain ⟨v,hv⟩ := hz
  have h : z.val ∈ Set.range (pullback.snd (i ≫ b) r) := by
    rw [Scheme.Pullback.range_snd]
    exact ⟨v,hv⟩
  obtain ⟨w, hw⟩ := h
  let sq' := (IsPullback.of_hasPullback i (pullback.fst b r)).paste_vert (IsPullback.of_hasPullback b r)
  refine ⟨sq'.isoPullback.inv w, ?_⟩
  change (sq'.isoPullback.inv ≫ fiberI i b f x) w = _
  rw [show sq'.isoPullback.inv ≫ fiberI i b f x = pullback.snd (i ≫ b) r from sq'.isoPullback_inv_snd]
  exact hw

end
end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberNat
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
namespace AstraGWX
noncomputable section

variable (Λ : Type 1) [CommRing Λ] [Finite Λ]
    {X Y Z T : Scheme} {f : X ⟶ Y} {p : T ⟶ Z} {g : T ⟶ X} {x : Z ⟶ Y}
    [HasCompactification f] [HasCompactification p] [QuasiCompact p]

set_option maxHeartbeats 1000000 in
theorem fiberNat (sq : IsPullback g p f x) (q : ℤ) :
    Nonempty ((astraH (ModuleCat.{1} Λ) f q ⋙ (x)^*[(ModuleCat.{1} Λ)]) ≅ ((g)^*[(ModuleCat.{1} Λ)] ⋙ astraH (ModuleCat.{1} Λ) p q)) := by
  have := wave3_narrow_isIso_rightDerivedLowerShriekBaseChangeMap Λ sq
  let b := asIso (rightDerivedLowerShriekBaseChangeMap Λ sq)
  let H := DerivedCategory.homologyFunctor (Sheaf Z.smallEtaleTopology (ModuleCat.{1} Λ)) q
  let i := Functor.isoWhiskerLeft (sing Λ X ⋙ R(f)_![(ModuleCat.{1} Λ)]) (((x)^*[(ModuleCat.{1} Λ)]).mapDerivedCategoryHomologyFunctorIso q)
  let j := Functor.isoWhiskerRight (Functor.isoWhiskerLeft (sing Λ X ⋙ R(f)_![(ModuleCat.{1} Λ)])
    (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{1} Λ) x).symm) H
  let l := Functor.isoWhiskerRight (Functor.isoWhiskerLeft (sing Λ X) b) H
  let u := Functor.isoWhiskerLeft (sing Λ X) (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{1} Λ) g) ≪≫
    (((g)^*[(ModuleCat.{1} Λ)]).mapDerivedCategorySingleFunctor 0)
  exact ⟨i ≪≫ j ≪≫ l ≪≫ Functor.isoWhiskerRight u (R(p)_![(ModuleCat.{1} Λ)] ⋙ H)⟩

end
end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSection
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
namespace AstraGWX
noncomputable section

variable (Λ : Type 1) [CommRing Λ] [Finite Λ] {X Y Z : Scheme}
    (f : X ⟶ Y) [IsFinite f] (g : Y ⟶ Z) [HasCompactification g] [QuasiCompact g]

set_option maxHeartbeats 1200000 in
def propPush (M : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)) :
    R(f)_![(ModuleCat.{1} Λ)].obj ((sing Λ X).obj M) ≅ (sing Λ Y).obj ((f)_*[(ModuleCat.{1} Λ)].obj M) :=
  (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{1} Λ) f).app _ ≪≫
    (rightDerivedFunctorLowerStarIsoMapDerivedCategory (ModuleCat.{1} Λ) f).app _ ≪≫
    (((f)_*[(ModuleCat.{1} Λ)]).mapDerivedCategorySingleFunctor 0).app M
set_option maxHeartbeats 1200000 in
theorem finTotal [HasCompactification (f ≫ g)] (M : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)) :
    Nonempty (R(f ≫ g)_![(ModuleCat.{1} Λ)].obj ((sing Λ X).obj M) ≅
      R(g)_![(ModuleCat.{1} Λ)].obj ((sing Λ Y).obj ((f)_*[(ModuleCat.{1} Λ)].obj M))) := by
  obtain ⟨e⟩ := nonempty_iso_rightDerivedLowerShriek_comp Λ f g
  exact ⟨e.app _ ≪≫ R(g)_![(ModuleCat.{1} Λ)].mapIso (propPush Λ f M)⟩
set_option maxHeartbeats 1200000 in
theorem pointPush (b : Z ⟶ Y) [IsFinite b] (h : b ≫ g = 𝟙 Z)
    (M : Sheaf Z.smallEtaleTopology (ModuleCat.{1} Λ)) :
    Nonempty (R(g)_![(ModuleCat.{1} Λ)].obj ((sing Λ Y).obj ((b)_*[(ModuleCat.{1} Λ)].obj M)) ≅ (sing Λ Z).obj M) := by
  have : HasCompactification (b ≫ g) := by rw [h]; infer_instance
  obtain ⟨e⟩ := finTotal Λ b g M
  refine ⟨e.symm ≪≫ ?_⟩
  have r : ∀ z : Z ⟶ Z, ∀ [t : HasCompactification z], z = 𝟙 Z →
      Nonempty (R(z)_![(ModuleCat.{1} Λ)].obj ((sing Λ Z).obj M) ≅ (sing Λ Z).obj M) := by
    intro z t hz
    subst z
    exact ⟨propPush Λ (𝟙 Z) M ≪≫ (sing Λ Z).mapIso ((lowerStarId (ModuleCat.{1} Λ) Z).app M)⟩
  exact (r _ h).some

end
end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberObj
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
namespace AstraGWX
noncomputable section

variable (Λ : Type 1) [CommRing Λ] [Finite Λ]
    {X Y Z T : Scheme} {f : X ⟶ Y} {p : T ⟶ Z} {g : T ⟶ X} {x : Z ⟶ Y}
    [HasCompactification f] [HasCompactification p] [QuasiCompact p]

set_option maxHeartbeats 1000000 in
theorem fiberObj (sq : IsPullback g p f x) (F : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)) (q : ℤ) :
    Nonempty ((x)^*[(ModuleCat.{1} Λ)].obj ((astraH (ModuleCat.{1} Λ) f q).obj F) ≅ (astraH (ModuleCat.{1} Λ) p q).obj ((g)^*[(ModuleCat.{1} Λ)].obj F)) := by
  have := wave3_narrow_isIso_rightDerivedLowerShriekBaseChangeMap Λ sq
  let e := (asIso (rightDerivedLowerShriekBaseChangeMap Λ sq)).app ((sing Λ X).obj F)
  let K := R(f)_![(ModuleCat.{1} Λ)].obj ((sing Λ X).obj F)
  exact ⟨(((x)^*[(ModuleCat.{1} Λ)]).mapDerivedCategoryHomologyFunctorIso q).app K ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso
      ((leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{1} Λ) x).app K).symm ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso e ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso
      (R(p)_![(ModuleCat.{1} Λ)].mapIso ((leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{1} Λ) g).app _ ≪≫
         (((g)^*[(ModuleCat.{1} Λ)]).mapDerivedCategorySingleFunctor 0).app _))⟩

end
end AstraGWX

end
end
