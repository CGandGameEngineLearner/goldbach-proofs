import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSTransfer
import Mathlib.Algebra.Category.ModuleCat.Projective
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.HomSingleProjective
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Adjunction
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Coefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Invertible
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGmH
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Dimension.Constructions
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.DerivedCategory.HomToInjective
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Module.ZModSelfInjective
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTracePower
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCompNil
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.UpperLowerStar.Coherence
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.UpperShriek
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRationalRetract
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.ConstantCohomologyExt
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Sites.ModuleCohomologyExt
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.ForgetModuleCohomology
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.GeometricPoint
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sites.ConstantSheafModule
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.AlgebraicGeometry.Sites.Etale
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.FiniteAdicEtale
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.FiniteCoefficientEtaleComparison
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIntegralBCReal
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiniteLayers
import Mathlib.LinearAlgebra.Dimension.Localization
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerShriekToLowerStar
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.UpperLowerStar
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Coinduce
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.LowerShriek.Open.Defs
import Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXMain
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Sites.SheafSmul
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceResidual
import Mathlib.LinearAlgebra.PerfectPairing.Basic

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG12Hom
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraHermite AstraPower
namespace AstraDiff
noncomputable section


variable (Λ : Type 1) [CommRing Λ]
set_option maxHeartbeats 1350000 in
def homEq (M : ModuleCat.{1} Λ) : (ModuleCat.of Λ Λ ⟶ M) ≃ M where
  toFun f := f.hom (1 : Λ)
  invFun m := ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m)
  left_inv f := by ext; simp
  right_inv m := by simp

set_option maxHeartbeats 1350000 in
def homCoh (X : Scheme.{0}) (K : DerivedCategoryModule Λ X) (n : ℤ) :
    (constantComplex Λ X ⟶ K⟦n⟧) ≃ (cohomology (ModuleCat.{1} Λ) X n).obj K := by
  let C := constantSheaf X.smallEtaleTopology (ModuleCat.{1} Λ)
  let adj := (constantSheafΓAdj X.smallEtaleTopology
    (ModuleCat.{1} Λ)).mapDerivedCategoryRightDerivedAdjunction
  let M := ModuleCat.of Λ Λ
  have : Projective M := ModuleCat.projective_of_free (Module.Basis.singleton PUnit.{1} Λ)
  let RΓ := rightDerivedGlobalSections (ModuleCat.{1} Λ) X
  let e : C.mapDerivedCategory.obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅ constantComplex Λ X :=
    (C.mapDerivedCategorySingleFunctor 0).app M ≪≫ singleFunctorObjUnitIso (ModuleCat.{1} Λ) X
  let j := (DerivedCategory.homologyFunctor _ 0).mapIso ((RΓ.commShiftIso n).app K) ≪≫
       ((DerivedCategory.homologyFunctor (ModuleCat.{1} Λ) 0).shiftIso n 0 n (by simp)).app (RΓ.obj K)
  exact (e.homCongr (Iso.refl (K⟦n⟧))).symm.trans
    ((adj.homEquiv _ _).trans ((DerivedCategory.homSingleEquivOfProjective M 0 (RΓ.obj (K⟦n⟧))).trans
      ((homEq Λ _).trans j.toLinearEquiv.toEquiv)))


variable (k : Type) [Field k] [IsAlgClosed k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) [HasCompactification f] (q : ℤ) (m : ℕ)
set_option maxHeartbeats 1350000 in
def homCpt :
    (constantComplex (R m) (Spec (.of k)) ⟶
      (R(f)_![A m].obj (constantComplex (R m) X))⟦q⟧) ≃ finiteHc k f q m :=
  (homCoh (R m) (Spec (.of k)) _ q).trans
    ((H_c(f)[A m](q)).mapIso (singleFunctorObjUnitIso (A m) X).symm).toLinearEquiv.toEquiv

end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG12PairCard
section
section
namespace AstraDiff
noncomputable section
variable {R M N T : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup T] [Module R M] [Module R N] [Module R T]
    {m : ℕ} [NeZero m] (a : T →+ ZMod m) (ha : Function.Injective a)
    (e : M →ₗ[R] N →ₗ[R] T)

include ha in
theorem finiteBound [Finite N] (he : Function.Injective e) :
    Finite M ∧ Nat.card M ≤ Nat.card N := by
  classical
  let c : M → (Multiplicative N →* ℂ) := fun x =>
    { toFun := fun y => ZMod.stdAddChar (a (e x y.toAdd))
      map_one' := by change ZMod.stdAddChar (a (e x 0)) = _; simp
      map_mul' := fun y z => by
        change ZMod.stdAddChar (a (e x (y.toAdd + z.toAdd))) = _
        rw [map_add,map_add,AddChar.map_add_eq_mul] }
  have hc : Function.Injective c := by
    intro x y h
    apply he
    apply LinearMap.ext
    intro z
    exact ha (ZMod.injective_stdAddChar (DFunLike.congr_fun h (Multiplicative.ofAdd z)))
  letI := Fintype.ofFinite N
  have hl := (linearIndependent_monoidHom (Multiplicative N) ℂ).comp c hc
  have hf : Finite M := hl.finite
  letI := Fintype.ofFinite M
  exact ⟨hf,by simpa only [Nat.card_eq_fintype_card,Module.finrank_fintype_fun_eq_card,
      Fintype.card_multiplicative] using hl.fintype_card_le_finrank⟩

include ha in


theorem pairedCard [Finite N] (he : Function.Injective e) (hf : Function.Injective e.flip) :
    Nat.card M = Nat.card N := by
  obtain ⟨u,w⟩ := finiteBound a ha e he
  exact w.antisymm (finiteBound a ha e.flip hf).2

end
end AstraDiff


namespace AstraDiff
noncomputable section
variable {M N T : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
    {m : ℕ} [NeZero m] (a : T →+ ZMod m) (ha : Function.Injective a)
    (P : M →+ N →+ T)
include ha in

theorem cardAdd [Finite N]
    (hl : ∀ x, (∀ y, P x y = 0) → x = 0)
    (hr : ∀ y, (∀ x, P x y = 0) → y = 0) : Nat.card M = Nat.card N := by
  let B : M →ₗ[ℤ] N →ₗ[ℤ] T :=
    (AddMonoidHom.mk' (fun x => (P x).toIntLinearMap)
      (by intro x y; ext t; simp)).toIntLinearMap
  apply pairedCard a ha B
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact hl x fun y => DFunLike.congr_fun hx y
  · apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    exact hr y fun x => DFunLike.congr_fun hy x

end
end AstraDiff


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraPower
namespace AstraDiff
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) [HasCompactification f] (i : ℤ) (n m : ℕ)
set_option maxHeartbeats 950000 in
abbrev cptHom := (constantComplex (R m) (Spec (.of k)) ⟶
      (R(f)_![A m].obj (constantComplex (R m) X))⟦i⟧)
set_option maxHeartbeats 950000 in
abbrev plainHom (X : Scheme.{0}) (n m : ℕ) :=
    (constantComplex (R m) X ⟶ (constantComplex (R m) X)⟦(n : ℤ)⟧)
set_option maxHeartbeats 950000 in
def UnitPair : Prop :=
  ∃ P : cptHom k f i m →+ plainHom X n m →+ R m,
    (∀ x, (∀ y, P x y = 0) → x = 0) ∧ (∀ y, (∀ x, P x y = 0) → y = 0)
set_option maxHeartbeats 950000 in
lemma pairCard (hd : UnitPair k f i n m) [Finite (plainHom X n m)] :
    Nat.card (finiteHc k f i m) = Nat.card (plainHom X n m) := by
  obtain ⟨P,hl,hr⟩ := hd
  let χ := (ULift.ringEquiv : R m ≃+* ZMod (2^(m+1)))
  exact (Nat.card_congr (homCpt k f i m).symm).trans (cardAdd χ.toAddEquiv.toAddMonoidHom
    χ.injective P hl hr)

end
end AstraDiff


open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraPower AstraK2
namespace AstraDiff
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [HasCompactification f] (i : ℤ) (n m : ℕ)
set_option maxHeartbeats 1300000 in
theorem compactFinite (hn : (2:k) ≠ 0) : Finite (cptHom k f i m) := by
  have := powerExponent k hn m
  have : Finite (finiteHc k f i m) :=
    finiteByProper k (R m) f
      (hasConstructibleDirectImages_of_isProper (𝟙 (Spec (.of k))) _)
      (𝟙_ (Sheaf X.smallEtaleTopology (A m))) i
  exact Finite.of_equiv _ (homCpt k f i m).symm

set_option maxHeartbeats 1300000 in
theorem plainFinite (hn : (2:k) ≠ 0) (h : UnitPair k f i n m) :
    Finite (plainHom X n m) := by
  obtain ⟨P,_,hr⟩ := h
  have := compactFinite k f i m hn
  apply Finite.of_injective (fun y x => P x y)
  intro y z he
  apply sub_eq_zero.mp
  apply hr
  intro x
  rw [map_sub,sub_eq_zero]
  exact congrFun he x

end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG12PointCard
section
section
open CategoryTheory CategoryTheory.Limits
open AstraPower
namespace AstraDiff
noncomputable section


set_option maxHeartbeats 1100000 in
theorem detect (m : ℕ) {M : Type 1} [AddCommGroup M] [Module (R m) M]
    {x : M} (h : x ≠ 0) : ∃ χ : M →ₗ[R m] R m, χ x ≠ 0 := by
  let n : ℕ := 2^(m+1)
  have hn : 0 < n := Nat.pow_pos (by decide : 0 < (2:ℕ))
  exact ZModLike.exists_apply_ne_zero (R := R m) hn (show (((n : ℤ) : ULift.{1} (ZMod n))) = 0 from ULift.ext (by simp))
    (fun y ↦ ⟨(ZMod.intCast_surjective y.down).choose, ULift.ext (by
      simpa using (ZMod.intCast_surjective y.down).choose_spec)⟩)
    (fun z hz ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd z n).1 (by simpa using congrArg ULift.down hz)) h

set_option maxHeartbeats 1100000 in
theorem cardDual (m : ℕ) (M : ModuleCat.{1} (R m)) [Finite M] :
    Nat.card M = Nat.card (M →ₗ[R m] R m) := by
  let e := (ULift.ringEquiv : R m ≃+* ZMod (2^(m+1)))
  let p := (LinearMap.id : (M →ₗ[R m] R m) →ₗ[R m] (M →ₗ[R m] R m))
  have hinj : Function.Injective p.flip := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra h
    obtain ⟨χ,hχ⟩ := detect m h
    exact hχ (LinearMap.congr_fun hx χ)
  exact (pairedCard e.toAddEquiv.toAddMonoidHom e.injective p Function.injective_id hinj).symm

set_option maxHeartbeats 1100000 in
abbrev pointOne (m : ℕ) := (DerivedCategory.singleFunctor (A m) 0).obj (ModuleCat.of (R m) (R m))
variable (m : ℕ) (E : DerivedCategory (A m))

set_option maxHeartbeats 1100000 in
def homOut : (pointOne m ⟶ E) ≃ (DerivedCategory.homologyFunctor (A m) 0).obj E := by
  let T := ModuleCat.of (R m) (R m)
  have : Projective T := ModuleCat.projective_of_free (Module.Basis.singleton PUnit.{1} (R m))
  exact (DerivedCategory.homSingleEquivOfProjective T 0 E).trans (homEq (R m) _)

set_option maxHeartbeats 1100000 in
def homIn : (E ⟶ pointOne m) ≃
    (((DerivedCategory.homologyFunctor (A m) 0).obj E) →ₗ[R m] R m) := by
  let T := ModuleCat.of (R m) (R m)
  have : Injective T := Module.injective_object_of_injective_module (R m) (R m)
  let ε := (DerivedCategory.singleFunctorCompHomologyFunctorIso (A m) 0).app T
  let f := Equiv.ofBijective _ (DerivedCategory.bijective_homologyFunctor_map_singleFunctor_of_injective E T)
  exact f.trans (((Iso.refl _).homCongr ε).trans ModuleCat.homEquiv)

set_option maxHeartbeats 1100000 in
theorem cardAtPoint [Finite (pointOne m ⟶ E)] :
    Nat.card (pointOne m ⟶ E) = Nat.card (E ⟶ pointOne m) := by
  have : Finite ((DerivedCategory.homologyFunctor (A m) 0).obj E) := Finite.of_equiv _ (homOut m E)
  exact (Nat.card_congr (homOut m E)).trans ((cardDual m _).trans (Nat.card_congr (homIn m E)).symm)

end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG12FiniteGrowth
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory Padic
open AstraGWX AstraHermite AstraPower AstraUCT AstraMod AstraMod.Family AstraK2
namespace AstraDiff
noncomputable section

variable (k : Type) [Field k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) [HasCompactification f] (q : ℤ)

variable {Y B D : Scheme} (g : Y ⟶ Spec (.of k)) [HasCompactification g] [QuasiCompact g]
    (j : X ⟶ Y) [IsOpenImmersion j] [QuasiCompact j] [HasCompactification (j ≫ g)]
    (u : X ⟶ B) (p : D ⟶ B) [IsFinite p] (m : ℕ)


set_option maxHeartbeats 1100000 in
theorem openHc (E : Sheaf X.smallEtaleTopology (ModuleCat.{1} (R m))) :
    Nonempty (H_c(g)[(ModuleCat.{1} (R m))](q).obj ((sing (R m) _).obj ((j)_!open[(ModuleCat.{1} (R m))].obj E)) ≅
      H_c(j ≫ g)[(ModuleCat.{1} (R m))](q).obj ((sing (R m) _).obj E)) := by
  obtain ⟨e⟩ := openTotal (R m) j g E
  exact ⟨(cohomology (ModuleCat.{1} (R m)) (Spec (.of k)) q).mapIso e.symm⟩

set_option maxHeartbeats 1100000 in
theorem onBase :
    Nonempty ((H_c(g)[(ModuleCat.{1} (R m))](q).obj ((sing (R m) _).obj
      ((j)_!open[(ModuleCat.{1} (R m))].obj ((u)^*[(ModuleCat.{1} (R m))].obj (𝟙_ _)))) : Type 1) ≃ finiteHc k (j ≫ g) q m) := by
  obtain ⟨e⟩ := openHc k q g j m ((u)^*[(ModuleCat.{1} (R m))].obj (𝟙_ _))
  exact ⟨(e ≪≫ (H_c(j ≫ g)[(ModuleCat.{1} (R m))](q)).mapIso
    ((sing (R m) _).mapIso (Functor.Monoidal.εIso (u)^*[(ModuleCat.{1} (R m))]).symm)).toLinearEquiv.toEquiv⟩

set_option maxHeartbeats 1100000 in
theorem onCover {T : Scheme} (t : T ⟶ X) [IsFinite t] [HasCompactification (t ≫ j ≫ g)]
    {w : T ⟶ D} (sq : IsPullback w t p u) :
    Nonempty ((H_c(g)[(ModuleCat.{1} (R m))](q).obj ((sing (R m) _).obj
      ((j)_!open[(ModuleCat.{1} (R m))].obj ((u)^*[(ModuleCat.{1} (R m))].obj ((p)_*[(ModuleCat.{1} (R m))].obj (𝟙_ _))))) : Type 1) ≃
        finiteHc k (t ≫ j ≫ g) q m) := by
  obtain ⟨e⟩ := openHc k q g j m ((u)^*[(ModuleCat.{1} (R m))].obj ((p)_*[(ModuleCat.{1} (R m))].obj (𝟙_ _)))
  obtain ⟨a⟩ := finiteBC (R m) sq
  obtain ⟨b⟩ := finTotal (R m) t (j ≫ g) (𝟙_ _)
  exact ⟨(e ≪≫ (H_c(j ≫ g)[(ModuleCat.{1} (R m))](q)).mapIso ((sing (R m) _).mapIso a) ≪≫
    (cohomology (ModuleCat.{1} (R m)) (Spec (.of k)) q).mapIso b.symm).toLinearEquiv.toEquiv⟩


end
end AstraDiff


namespace AstraDiff
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (L r : ℕ)
    (P : (aff k (Fin L ⊕ Fin r)).Opens) (d : MvPolynomial (Fin L ⊕ Fin r) k)






set_option maxHeartbeats 950000 in
instance compactU : HasCompactification (((((zeroMap k L r ⁻¹ᵁ P).ι)) ≫ aC k (Fin L))) :=
  HasCompactification.comp_of_isOpenImmersion _ _

set_option maxHeartbeats 950000 in
instance compactZ : HasCompactification ((π d (((((zeroMap k L r ⁻¹ᵁ P).ι)) ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ P).ι)) ≫ aC k (Fin L))))) := by
  have : LocallyOfFiniteType (aC k (Fin L)) := ftC k _
  have : IsLocallyNoetherian (aff k (Fin L)) := LocallyOfFiniteType.isLocallyNoetherian (aC k (Fin L))
  have : QuasiCompact ((zeroMap k L r ⁻¹ᵁ P).ι) := inferInstance
  have : CompactSpace ((zeroMap k L r ⁻¹ᵁ P) : Scheme) := QuasiCompact.compactSpace_of_compactSpace ((zeroMap k L r ⁻¹ᵁ P).ι)
  have := Scheme.IsQuasiAffine.of_isImmersion ((zeroMap k L r ⁻¹ᵁ P).ι)
  have := Scheme.IsQuasiAffine.of_isAffineHom (π d (((((zeroMap k L r ⁻¹ᵁ P).ι)) ≫ zeroMap k L r)))
  exact HasCompactification.of_isQuasiAffine _

set_option maxHeartbeats 950000 in
theorem zeroBase (i : ℤ) (m : ℕ) :
    Nonempty (AstraMod.actual k (aC k (Fin L)) i (slice k L r P (unit (P : Scheme))).F m ≃ finiteHc k (((((zeroMap k L r ⁻¹ᵁ P).ι)) ≫ aC k (Fin L))) i m) := by
  have : LocallyOfFiniteType (aC k (Fin L)) := ftC k _
  have : IsLocallyNoetherian (aff k (Fin L)) := LocallyOfFiniteType.isLocallyNoetherian (aC k (Fin L))
  exact onBase k i (aC k (Fin L)) ((zeroMap k L r ⁻¹ᵁ P).ι) (zeroMap k L r ∣_ P) m

set_option maxHeartbeats 950000 in
theorem zeroCover (i : ℤ) (m : ℕ) :
    Nonempty (AstraMod.actual k (aC k (Fin L)) i (slice k L r P (cover (π d P.ι))).F m ≃ finiteHc k ((π d (((((zeroMap k L r ⁻¹ᵁ P).ι)) ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ P).ι)) ≫ aC k (Fin L))))) i m) := by
  have : LocallyOfFiniteType (aC k (Fin L)) := ftC k _
  have : IsLocallyNoetherian (aff k (Fin L)) := LocallyOfFiniteType.isLocallyNoetherian (aC k (Fin L))
  have sq : IsPullback (z d (((((zeroMap k L r ⁻¹ᵁ P).ι)) ≫ zeroMap k L r))) (π d (((((zeroMap k L r ⁻¹ᵁ P).ι)) ≫ zeroMap k L r))) (sm (ι d)) (((((zeroMap k L r ⁻¹ᵁ P).ι)) ≫ zeroMap k L r)) :=
    (IsPullback.of_hasPullback (((((zeroMap k L r ⁻¹ᵁ P).ι)) ≫ zeroMap k L r)) (sm (ι d))).flip
  have h : (zeroMap k L r ∣_ P) ≫ P.ι = (((((zeroMap k L r ⁻¹ᵁ P).ι)) ≫ zeroMap k L r)) := morphismRestrict_ι _ _
  have sq₂ : IsPullback (z d (((((zeroMap k L r ⁻¹ᵁ P).ι)) ≫ zeroMap k L r))) (π d (((((zeroMap k L r ⁻¹ᵁ P).ι)) ≫ zeroMap k L r))) (sm (ι d)) ((zeroMap k L r ∣_ P) ≫ P.ι) := by rw [h]; exact sq
  exact onCover k i (aC k (Fin L)) ((zeroMap k L r ⁻¹ᵁ P).ι) (zeroMap k L r ∣_ P) (π d P.ι) m
    (π d (((((zeroMap k L r ⁻¹ᵁ P).ι)) ≫ zeroMap k L r))) (sq₂.of_right' (IsPullback.of_hasPullback P.ι (sm (ι d))).flip)


set_option maxHeartbeats 950000 in
theorem rankFromCard {X Y : ℕ → Type 1} (R : Realizes X) (e : ∀ m, Nonempty (X m ≃ Y m)) :
    Growth Y (rationalDim R) := by
  apply transferGrowth (fun n => ⟨(e n).some.symm⟩)
  exact (growth_iff R _).mpr rfl

set_option maxHeartbeats 950000 in
theorem rankExact (i : ℤ) (u : SmallU k L r P (unit (P : Scheme)) i)
    (w : SmallU k L r P (cover (π d P.ι)) i) :
    Growth (finiteHc k (((((zeroMap k L r ⁻¹ᵁ P).ι)) ≫ aC k (Fin L))) i) (bU k L r P (unit (P : Scheme)) i u) ∧
    Growth (finiteHc k ((π d (((((zeroMap k L r ⁻¹ᵁ P).ι)) ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ P).ι)) ≫ aC k (Fin L))))) i) (bU k L r P (cover (π d P.ι)) i w) := by
  exact ⟨rankFromCard (realize k _ i _ u) (zeroBase k L r P i),
    rankFromCard (realize k _ i _ w) (zeroCover k L r P d i)⟩



end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG12Plain
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraPower
namespace AstraDiff
noncomputable section


variable {X Y : Scheme.{0}} (e : X ≅ Y) (n m : ℕ)
set_option maxHeartbeats 1250000 in
def plainIso : plainHom X n m ≃ plainHom Y n m := by
  let u := (e.inv)^*[A m]
  let F := u.mapDerivedCategory
  have : u.IsEquivalence := inferInstanceAs ((e.inv)^*[A m]).IsEquivalence
  have : F.IsEquivalence := Functor.isEquivalence_mapDerivedCategory u
  let h : F.obj (constantComplex (R m) X) ≅ constantComplex (R m) Y :=
    F.mapIso (singleFunctorObjUnitIso (A m) X |>.symm) ≪≫
      (u.mapDerivedCategorySingleFunctor 0).app _ ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso (Functor.Monoidal.εIso u).symm ≪≫
      singleFunctorObjUnitIso (A m) Y
  let j := ((F.commShiftIso (n:ℤ)).app (constantComplex (R m) X)) ≪≫
    (shiftFunctor _ (n:ℤ)).mapIso h
  exact (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.trans (h.homCongr j)



variable (k : Type) [Field k] [IsAlgClosed k] (f : X ⟶ Spec (.of k)) [HasCompactification f] (i : ℤ)
include e in
set_option maxHeartbeats 1250000 in
lemma plainCard (hn : (2:k) ≠ 0) (h : UnitPair k f i n m) :
    Nat.card (finiteHc k f i m) = Nat.card (plainHom Y n m) := by
  have := plainFinite k f i n m hn h
  exact (pairCard k f i n m h).trans (Nat.card_congr (plainIso e n m))

end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG12Duality
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraPower
namespace AstraDiff
noncomputable section


variable (k : Type) [Field k] [IsAlgClosed k] (m : ℕ)

set_option maxHeartbeats 1500000 in
lemma cardOnSpec (E : DerivedCategoryModule (R m) (Spec (.of k)))
    [Finite (constantComplex (R m) (Spec (.of k)) ⟶ E)] :
    Nat.card (constantComplex (R m) (Spec (.of k)) ⟶ E) =
      Nat.card (E ⟶ constantComplex (R m) (Spec (.of k))) := by
  let C := constantSheaf ((Spec (.of k))).smallEtaleTopology (A m)
  let F := C.mapDerivedCategory
  have : F.IsEquivalence := Functor.isEquivalence_mapDerivedCategory C
  let e : F.obj (pointOne m) ≅ constantComplex (R m) (Spec (.of k)) :=
    (C.mapDerivedCategorySingleFunctor 0).app _ ≪≫ singleFunctorObjUnitIso (A m) (Spec (.of k))
  let D := F.asEquivalence.inverse.obj E
  let h : F.obj D ≅ E := F.asEquivalence.counitIso.app E
  let u : (pointOne m ⟶ D) ≃ (constantComplex (R m) (Spec (.of k)) ⟶ E) :=
    (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.trans (e.homCongr h)
  let v : (D ⟶ pointOne m) ≃ (E ⟶ constantComplex (R m) (Spec (.of k))) :=
    (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.trans (h.homCongr e)
  have : Finite (pointOne m ⟶ D) := Finite.of_equiv _ u.symm
  exact (Nat.card_congr u).symm.trans ((cardAtPoint m D).trans (Nat.card_congr v))


variable {X : Scheme} (f : X ⟶ (Spec (.of k))) [HasCompactification f] (i : ℤ) (n : ℕ)


set_option maxHeartbeats 1500000 in
def UnitPurity (d : ℤ) : Prop :=
  Nonempty ((rightDerivedUpperShriek (R m) f).obj (constantComplex (R m) (Spec (.of k))) ≅ (constantComplex (R m) X)⟦d⟧)


set_option maxHeartbeats 1500000 in
theorem dualPlain (h : UnitPurity k m f (i + n)) : Nonempty
    (((R(f)_![A m].obj (constantComplex (R m) X))⟦i⟧ ⟶ constantComplex (R m) (Spec (.of k))) ≃
      plainHom X n m) := by
  let L := R(f)_![A m]
  let Y := constantComplex (R m) X
  let B := constantComplex (R m) (Spec (.of k))
  let F := shiftFunctor (DerivedCategoryModule (R m) X) i
  let u : L.obj (Y⟦i⟧) ≅ (L.obj Y)⟦i⟧ := (L.commShiftIso i).app Y
  let v : (rightDerivedUpperShriek (R m) f).obj B ≅ F.obj (Y⟦(n:ℤ)⟧) :=
    h.some ≪≫ (shiftFunctorAdd' _ (n:ℤ) i (i+n) (by omega)).app Y
  let w : (Y⟦i⟧ ⟶ F.obj (Y⟦(n:ℤ)⟧)) ≃ (Y ⟶ Y⟦(n:ℤ)⟧) :=
    (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.symm
  exact ⟨(u.symm.homCongr (Iso.refl B)).trans
    (((rightDerivedUpperShriekAdjunction (R m) f).homEquiv _ _).trans
      (((Iso.refl _).homCongr v).trans w))⟩


set_option maxHeartbeats 1500000 in
theorem cardFromPurity (hn : (2:k) ≠ 0) (h : UnitPurity k m f (i + n)) :
    Nat.card (finiteHc k f i m) = Nat.card (plainHom X n m) := by
  have := compactFinite k f i m hn
  exact (Nat.card_congr (homCpt k f i m).symm).trans
    ((cardOnSpec k m _).trans (Nat.card_congr (dualPlain k m f i n h).some))

end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG12OrdinaryGrowth
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT AstraMod AstraMod.Family AstraK2 Polynomial
namespace AstraDiff
noncomputable section



set_option maxHeartbeats 1700000 in
theorem cardOnIso {K : Type} [Field K] [IsAlgClosed K] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [HasCompactification f] (e : X ≅ Y)
    (hn : (2:K) ≠ 0) (L n m : ℕ) (h : UnitPurity K m f (2 * L)) :
    Nat.card (finiteHc K f (2*(L:ℤ) - n) m) = Nat.card (plainHom Y n m) := by
  have h' : UnitPurity K m f (2*(L:ℤ) - n + n) := by rw [sub_add_cancel]; exact h
  exact (cardFromPurity K m f _ n hn h').trans (Nat.card_congr (plainIso e n m))

set_option maxHeartbeats 1700000 in
theorem finiteOnIso {K : Type} [Field K] [IsAlgClosed K] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [HasCompactification f] (e : X ≅ Y)
    (hn : (2:K) ≠ 0) (L n m : ℕ) (h : UnitPurity K m f (2 * L)) :
    Finite (plainHom Y n m) := by
  let i := 2*(L:ℤ)-n
  have u : Finite (finiteHc K f i m) :=
    @Finite.of_equiv _ _ (compactFinite K f i m hn) (homCpt K f i m)
  have hu : 0 < Nat.card (finiteHc K f i m) := Nat.card_pos
  rw [show Nat.card (finiteHc K f i m) = _ from cardOnIso f e hn L n m h] at hu
  exact Nat.finite_of_card_ne_zero hu.ne'


set_option maxHeartbeats 1700000 in
lemma finiteGrowthIff {K : Type} [Field K] [IsAlgClosed K] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [HasCompactification f] (e : X ≅ Y)
    (hn : (2:K) ≠ 0) (L n : ℕ) (h : ∀ m, UnitPurity K m f (2 * L))
    {Z : ℕ → Type 1} (R : Realizes Z)
    (a : ∀ m, Nonempty (Z m ≃ finiteHc K f (2*(L:ℤ)-n) m)) (v : ℕ) :
    Growth (plainHom Y n) v ↔ v = rationalDim R := by
  rw [← growth_iff R]
  have b (m : ℕ) : Nat.card (Z m) = Nat.card (plainHom Y n m) :=
    (Nat.card_congr (a m).some).trans (cardOnIso f e hn L n m (h m))
  simp only [Growth,b]

variable {k : Type} [Field k]
variable {s : ℕ} (L r : ℕ) (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)
















set_option maxHeartbeats 1700000 in
theorem ordinaryGrowthIff (hn : (2:k) ≠ 0)
    (h : ∀ m, UnitPurity ((AlgebraicClosure k)) m (((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD))))).ι ≫ aC ((AlgebraicClosure k)) (Fin L))) (2 * L)) (c : ∀ m, UnitPurity ((AlgebraicClosure k)) m ((π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD))))).ι ≫ zeroMap ((AlgebraicClosure k)) L r)) ≫ (((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD))))).ι ≫ aC ((AlgebraicClosure k)) (Fin L)))) (2*L))
    (n : ℕ) (u : SmallU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD)) (unit ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD)) : Scheme)) (2*(L:ℤ)-n))
    (w : SmallU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD)) (cover (π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD))).ι)) (2*(L:ℤ)-n)) (v : ℕ) :
    (Growth (plainHom ((((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ aC k (Fin L)))).geometricFiber n) v ↔
      v = bU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD)) (unit ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD)) : Scheme)) (2*(L:ℤ)-n) u) ∧
    (Growth (plainHom ((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ aC k (Fin L)))).geometricFiber n) v ↔
      v = bU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD)) (cover (π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD))).ι)) (2*(L:ℤ)-n) w) := by
  have hn' : (2:((AlgebraicClosure k))) ≠ 0 := by simpa only [map_ofNat,map_zero] using (((algebraMap k ((AlgebraicClosure k))))).injective.ne hn
  obtain ⟨e,t,_⟩ := actualFibres L r a b D hs hb hd hD
  exact ⟨finiteGrowthIff (((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD))))).ι ≫ aC ((AlgebraicClosure k)) (Fin L))) e hn' L n h (realize ((AlgebraicClosure k)) _ _ _ u) (zeroBase ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD)) _) v,
    finiteGrowthIff ((π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD))))).ι ≫ zeroMap ((AlgebraicClosure k)) L r)) ≫ (((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD))))).ι ≫ aC ((AlgebraicClosure k)) (Fin L)))) t hn' L n c (realize ((AlgebraicClosure k)) _ _ _ w)
      (zeroCover ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD)) (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) _) v⟩



end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG12ConstantExt
section
section
universe u

open CategoryTheory Limits Opposite Abelian MonoidalCategory

namespace AlgebraicGeometry.Etale

variable (Λ : Type (u + 1)) [CommRing Λ] (X : Scheme.{u})

noncomputable def miniUnitIsoSingleFunctorConstantSheaf (X : Scheme.{u}) :
    𝟙_ (DerivedCategoryModule Λ X) ≅ (DerivedCategory.singleFunctor _ 0).obj
      ((constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj (ModuleCat.of Λ Λ)) :=
  constantComplexIsoSingleFunctor Λ X ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      (Functor.Monoidal.εIso (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

end AlgebraicGeometry.Etale

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG12FiniteAdicEtale
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG12FiniteAdicZero
section
section
open CategoryTheory Limits Opposite Abelian AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped Padic
open AstraUCT
namespace AstraDiff
noncomputable section

variable (X : Scheme.{0}) (n : ℕ)

set_option maxHeartbeats 950000 in
private theorem zeroBockstein (m : ℕ) :
    ∃ (f : IntegralAdicH X 2 n →+ FiniteAdicH X 2 m n)
      (g : FiniteAdicH X 2 m n →+ IntegralAdicH X 2 (n+1)),
      (∀ x, f x = 0 ↔ ∃ y : IntegralAdicH X 2 n, (2^m:ℕ) • y = x) ∧
      Function.Exact f g ∧ (∀ z, (2^m:ℕ) • z = 0 ↔ ∃ y, g y = z) := by
  let T := (constantSheaf (Scheme.ProEt.topology X) AddCommGrpCat.{1}).obj
    (AddCommGrpCat.of (ULift.{1} ℤ))
  have h := shortExact_bocksteinShortComplex X 2 m
  have eq (j : ℕ) (y : IntegralAdicH X 2 j) : (2^m:ℕ) • y = ((2:ℕ):ℤ_[2])^m • y := by
    rw [← Nat.cast_pow,Nat.cast_smul_eq_nsmul]
  refine ⟨(reduction X 2 m n).toAddMonoidHom, bocksteinδ X 2 m n,?_,?_,?_⟩
  · intro x
    simp only [eq]
    exact (ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₂' T h n) x
  · exact (ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₃' T h n (n+1) rfl)
  · intro z
    rw [eq]
    exact (ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₁' T h n (n+1) rfl) z

set_option maxHeartbeats 950000 in
theorem zeroFinite : Finite (FiniteAdicH X 2 0 n) := by
  obtain ⟨f,g,hf,hg,h⟩ := zeroBockstein X n 0
  have e (x : FiniteAdicH X 2 0 n) : x = 0 := by
    have he := (h _).mpr ⟨x,rfl⟩
    rw [pow_zero,one_smul] at he
    obtain ⟨y,rfl⟩ := (hg x).mp he
    exact (hf y).mpr ⟨y, by rw [pow_zero,one_smul]⟩
  have : Subsingleton (FiniteAdicH X 2 0 n) := ⟨fun x y => (e x).trans (e y).symm⟩
  infer_instance

end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG12QbarGrowthReal
section
section
open AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped Padic
namespace AstraDiff
noncomputable section

variable (X : Scheme.{0}) [CompactSpace X] [QuasiSeparatedSpace X] (n : ℕ)
    (H : ℕ → Type 1)
    (fin : ∀ m j, j ≤ n+1 → Finite (FiniteAdicH X 2 m j))
include fin in
set_option maxHeartbeats 950000 in
theorem qbarGrowth
    (pd : ∀ m, Nat.card (H m) = Nat.card (FiniteAdicH X 2 (m+1) n)) :
    Growth H (Module.finrank (PadicAlgCl 2) (AdicConstantH 2 X n)) := by
  rw [(isBaseChange_integralToAdicConstantH 2 X n).finrank_eq]
  exact fromIntegral X n H fin pd

end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG12Match
section
section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProEtale
namespace AstraDiff
noncomputable section





set_option maxHeartbeats 1400000 in
theorem discrete_compare (Y : Scheme.{0}) [CompactSpace Y] [QuasiSeparatedSpace Y] (m n : ℕ) :
    Nonempty (FiniteAdicH Y 2 (m+1) n ≃+ plainHom Y n m) :=
  nonempty_addEquiv_finiteAdicH_unitShift 2 Y (m+1) n


variable {K : Type} [Field K] [IsAlgClosed K] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [HasCompactification f] (e : X ≅ Y)
    [CompactSpace Y] [QuasiSeparatedSpace Y] (hn : (2:K) ≠ 0) (L : ℕ)
    (h : ∀ m, UnitPurity K m f (2*L))
include f e hn h in
set_option maxHeartbeats 1400000 in
theorem discrete_finite (m n : ℕ) : Finite (FiniteAdicH Y 2 m n) := by
  cases m with
  | zero => exact zeroFinite Y n
  | succ m =>
    have := finiteOnIso f e hn L n m (h m)
    exact Finite.of_equiv _ (discrete_compare Y m n).some.symm.toEquiv


include e hn h in
set_option maxHeartbeats 1400000 in
theorem ordinary_untwisted (n : ℕ) :
    Growth (finiteHc K f (2*(L:ℤ)-n))
      (Module.finrank (PadicAlgCl 2) (AdicConstantH 2 Y n)) := by
  apply qbarGrowth Y n _ (fun m j _ => discrete_finite f e hn L h m j)
  intro m
  exact (cardOnIso f e hn L n m (h m)).trans
    (Nat.card_congr (discrete_compare Y m n).some.symm.toEquiv)

end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXFiniteSheaf
section
section
open CategoryTheory Limits Abelian AlgebraicGeometry Scheme
open scoped CategoryTheory.Functor MonoidalCategory Padic
open AstraGWX AstraPower AstraK2 AstraDiff
namespace GWXCompact
noncomputable section

variable {S X : Scheme.{0}} (j : S ⟶ X) [IsOpenImmersion j]

set_option maxHeartbeats 1300000 in
abbrev supp := ProEtale.openImmersionLowerShriek (AddCommGrpCat.{1}) j

section
open AlgebraicGeometry.ProEtale

set_option maxHeartbeats 1300000 in
theorem compare (D : Type) [TopologicalSpace D] [DiscreteTopology D] [AddCommGroup D]
    [IsTopologicalAddGroup D] (n : ℕ) :
    Nonempty (Sheaf.H ((supp j).obj (continuousSheaf S D)) n ≃+
      Sheaf.H ((Etale.openImmersionLowerShriek (AddCommGrpCat.{1}) j).obj
        ((constantSheaf S.smallEtaleTopology (AddCommGrpCat.{1})).obj (AddCommGrpCat.of (ULift.{1} D)))) n) := by
  let M := AddCommGrpCat.of (ULift.{1} D)
  let N := (constantSheaf S.smallEtaleTopology (AddCommGrpCat.{1})).obj M
  let Cet := (Etale.openImmersionLowerShriek (AddCommGrpCat.{1}) j).obj N
  let Cproet := (supp j).obj (continuousSheaf S D)
  let e : Etale.openImmersionLowerShriek (AddCommGrpCat.{1}) j ⋙ comparisonUpperStar (AddCommGrpCat.{1}) X ≅
      comparisonUpperStar (AddCommGrpCat.{1}) S ⋙ supp j :=
    ((conjugateIsoEquiv
      ((Etale.openImmersionLowerShriekAdjunction (AddCommGrpCat.{1}) j).comp (comparisonAdjunction (AddCommGrpCat.{1}) X))
      ((comparisonAdjunction (AddCommGrpCat.{1}) S).comp (ProEtale.openImmersionLowerShriekAdjunction (AddCommGrpCat.{1}) j))).symm
        (Iso.refl _)).symm
  let c : (comparisonUpperStar (AddCommGrpCat.{1}) X).obj Cet ≅ Cproet :=
    e.app N ≪≫ (supp j).mapIso ((comparisonUpperStarConstantSheafIsoAddCommGrpCat S).app M ≪≫
      constantSheafIsoContinuousSheaf S D)
  obtain ⟨e₁⟩ := Sheaf.cohomology_nonempty_addEquiv_rightDerived_evaluation
    (ProEt.topology X) _ (ProEt.isTerminalMkId X) Cproet n
  obtain ⟨e₂⟩ := Sheaf.cohomology_nonempty_addEquiv_rightDerived_evaluation
    X.smallEtaleTopology _ (Etale.isTerminalMkId X) Cet n
  let e₃ : ((globalSectionsFunctor (AddCommGrpCat.{1}) X).rightDerived n).obj Cproet ≅
      ((Etale.sectionsFunctor (AddCommGrpCat.{1}) X).rightDerived n).obj Cet :=
    (((globalSectionsFunctor _ X).rightDerived n).mapIso c).symm ≪≫
      rightDerivedGlobalSectionsFunctorComparisonUpperStarObjIso _ X Cet n
  exact ⟨e₁.trans (e₃.addCommGroupIsoToAddEquiv.trans e₂.symm)⟩

end
open AlgebraicGeometry.Etale
open scoped AlgebraicGeometry.Etale

set_option maxHeartbeats 1300000 in
def forgetShriek (Λ : Type 1) [CommRing Λ] :
    (j)_!open[ModuleCat.{1} Λ] ⋙ sheafForget₂ Λ X ≅
      sheafForget₂ Λ S ⋙ (j)_!open[(AddCommGrpCat.{1})] :=
  ((openImmersionLowerShriekAdjunction _ j).comp
    (Sheaf.forget₂CoinduceAdj X.smallEtaleTopology Λ)).leftAdjointUniq
    (((Sheaf.forget₂CoinduceAdj S.smallEtaleTopology Λ).comp
      (openImmersionLowerShriekAdjunction _ j)).ofNatIsoRight (Iso.refl _))


end
end GWXCompact

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXFiniteSupport
section
section
open CategoryTheory Limits Abelian AlgebraicGeometry Scheme
open scoped CategoryTheory.Functor MonoidalCategory Padic
open AstraGWX AstraPower AstraK2 AstraDiff
namespace GWXCompact
noncomputable section

variable {S X : Scheme.{0}} (j : S ⟶ X) [IsOpenImmersion j]

open AlgebraicGeometry.Etale
open scoped AlgebraicGeometry.Etale
variable [CompactSpace X] [QuasiSeparatedSpace X]
set_option maxHeartbeats 1300000 in
def derivedToH (Λ : Type 1) [CommRing Λ] (Y : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ))
    (n : ℕ) :
    (constantComplex Λ X ⟶ ((sing Λ X).obj Y)⟦(n:ℤ)⟧) ≃
      Sheaf.H ((sheafForget₂ Λ X).obj Y) n :=
  ((miniUnitIsoSingleFunctorConstantSheaf Λ X).homCongr (Iso.refl _)).trans
    (Ext.homAddEquiv (C := Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ))).symm.toEquiv |>.trans
      (Equiv.ofBijective _ (bijective_mapExtComp_constantIntToRing Λ X Y n))

set_option maxHeartbeats 1300000 in
abbrev supportedE (j : S ⟶ X) [IsOpenImmersion j] (m : ℕ) :=
  (j)_!open[A m].obj (𝟙_ _)
set_option maxHeartbeats 1300000 in
theorem torsionHom (m n : ℕ) :
    Nonempty (torsion (supp j) (m+1) n ≃
      (constantComplex (R m) X ⟶ ((sing (R m) X).obj (supportedE j m))⟦(n:ℤ)⟧)) := by
  let D := ℤ_[2] ⧸ (PadicInt.powOpenAddSubgroup 2 (m+1) : AddSubgroup ℤ_[2])
  obtain ⟨e⟩ := compare j D n
  let eD : AddCommGrpCat.of (ULift.{1} D) ≅ AddCommGrpCat.of (R m) :=
    (AddEquiv.ulift.trans ((ProEtale.zmodAddEquivQuotientPowOpenAddSubgroup 2 (m+1)).symm.trans
      AddEquiv.ulift.symm)).toAddCommGrpIso
  let E : Sheaf.constantRing S.smallEtaleTopology (R m) ≅ 𝟙_ _ :=
    (Functor.Monoidal.εIso (presheafToSheaf S.smallEtaleTopology (A m))).symm
  let a := (constantSheaf S.smallEtaleTopology (AddCommGrpCat.{1})).mapIso eD ≪≫
    (sheafForget₂ConstantRingIso (R m) S).symm ≪≫ (sheafForget₂ (R m) S).mapIso E
  let b := ((j)_!open[(AddCommGrpCat.{1})]).mapIso a ≪≫ ((forgetShriek j (R m)).app (𝟙_ _)).symm
  let c := (Sheaf.functorH X.smallEtaleTopology n).mapIso b
  exact ⟨e.toEquiv.trans (c.addCommGroupIsoToAddEquiv.toEquiv.trans
    (derivedToH (R m) (supportedE j m) n).symm)⟩

variable {k : Type} [Field k] [IsAlgClosed k] (f : X ⟶ Spec (.of k))
    [IsProper f] [HasCompactification f] [QuasiCompact j] [HasCompactification (j ≫ f)]

set_option maxHeartbeats 1300000 in
theorem torsionHc (m n : ℕ) :
    Nonempty (torsion (supp j) (m+1) n ≃ finiteHc k (j ≫ f) n m) := by
  let u := (f)^*[A m]
  let v := R((f)_*[A m])
  let K := (sing (R m) X).obj (supportedE j m)
  let Z := constantComplex (R m) (Spec (.of k))
  let h : u.mapDerivedCategory.obj Z ≅ constantComplex (R m) X :=
    u.mapDerivedCategory.mapIso (singleFunctorObjUnitIso (A m) _ |>.symm) ≪≫
      (u.mapDerivedCategorySingleFunctor 0).app _ ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso (Functor.Monoidal.εIso u).symm ≪≫
      singleFunctorObjUnitIso (A m) X
  let E : (R(f)_![A m].obj K)⟦(n:ℤ)⟧ ≅ v.obj (K⟦(n:ℤ)⟧) :=
    (shiftFunctor _ (n:ℤ)).mapIso ((rightDerivedLowerShriekIsoRightDerivedLowerStar (A m) f).app K) ≪≫
    ((v.commShiftIso (n:ℤ)).app K).symm
  let a := ((Iso.refl Z).homCongr E).trans
    (((mapDerivedUpperStarLowerStarAdjunction (A m) f).homEquiv Z (K⟦(n:ℤ)⟧)).symm.trans
      (h.homCongr (Iso.refl _)))
  obtain ⟨e⟩ := openHc k (n:ℤ) f j m (𝟙_ _)
  exact ⟨(torsionHom j m n).some.trans <| a.symm.trans <|
    (homCoh (R m) _ _ (n:ℤ)).trans e.toLinearEquiv.toEquiv⟩

include f in
set_option maxHeartbeats 1300000 in
theorem torsionFinite (hn : (2:k) ≠ 0) (m n : ℕ) :
    Finite (torsion (supp j) m n) := by
  cases m with
  | zero =>
    have hs : Subsingleton (torsion (supp j) 0 n) := ⟨fun x y => by
      have h (z : torsion (supp j) 0 n) : z = 0 := by simpa using killed (supp j) 0 n z
      exact (h x).trans (h y).symm⟩
    infer_instance
  | succ m =>
    have := compactFinite k (j ≫ f) (n:ℤ) m hn
    exact Finite.of_equiv _ ((homCpt k (j ≫ f) (n:ℤ) m).trans (torsionHc j f m n).some.symm)


end
end GWXCompact

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXSupportGrowth
section
section
open CategoryTheory Limits Opposite AlgebraicGeometry Scheme AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Functor MonoidalCategory Padic
open AstraGWX AstraPower AstraK2 AstraDiff
namespace GWXCompact
noncomputable section



variable {k : Type} [Field k] [IsAlgClosed k]
  {S X Y : Scheme.{0}} (j : S ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
  (f : X ⟶ Spec (.of k)) [IsProper f] [HasCompactification f] [HasCompactification (j ≫ f)]
  [CompactSpace X] [QuasiSeparatedSpace X] [PreservesLimitsOfShape ℕᵒᵖ (supp j)]

include f in
set_option maxHeartbeats 1250000 in
set_option maxRecDepth 4500 in
theorem supportedFinite (hn : (2:k) ≠ 0) (n : ℕ) :
    FiniteDimensional (PadicAlgCl 2) (rational (supp j) n) := by
  have := torsionFinite j f hn 1 n
  have := finite_integral (supp j) n (fun m i _ => torsionFinite j f hn m i)
  exact Module.Finite.equiv (baseChange (supp j) n).equiv

set_option maxHeartbeats 1250000 in
set_option maxRecDepth 4500 in
theorem isoFiniteHc {g : Y ⟶ Spec (.of k)} [HasCompactification g] [QuasiCompact g]
    (e : Y ≅ S) (he : e.hom ≫ j ≫ f = g) (i : ℤ) (m : ℕ) :
    Nonempty (finiteHc k g i m ≃ finiteHc k (j ≫ f) i m) := by
  obtain ⟨s⟩ := isoTotal (R m) (j ≫ f) g e.hom he
  exact ⟨((Etale.cohomology (A m) (Spec (.of k)) i).mapIso s).toLinearEquiv.toEquiv⟩

include f in
set_option maxHeartbeats 1250000 in
set_option maxRecDepth 4500 in
theorem supportedGrowth {g : Y ⟶ Spec (.of k)} [HasCompactification g] [QuasiCompact g]
    (e : Y ≅ S) (he : e.hom ≫ j ≫ f = g) (hn : (2:k) ≠ 0) (n : ℕ) :
    Growth (finiteHc k g n) (Module.finrank (PadicAlgCl 2) (rational (supp j) n)) := by
  apply rational_growth (supp j) n _ (fun m i _ => torsionFinite j f hn m i)
  intro m
  exact (Nat.card_congr (isoFiniteHc j f e he n m).some).trans
    (Nat.card_congr (torsionHc j f m n).some.symm)


end
end GWXCompact

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXJScalar
section
universe uReassocGWXJScalar vReassocGWXJScalar
open CategoryTheory in
private theorem gouReassocGWXJScalarTwo {C : Type uReassocGWXJScalar} [Category.{vReassocGWXJScalar} C] {X Y Y' Z T : C}
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Y'} {d : Y' ⟶ Z}
    (e : a ≫ b = c ≫ d) (k : Z ⟶ T) :
    a ≫ b ≫ k = c ≫ d ≫ k := by
  simpa only [Category.assoc] using congrArg (fun m => m ≫ k) e


section
open CategoryTheory Limits Endofunctor AlgebraicGeometry Scheme AlgebraicGeometry.ProEtale
open AstraK2 AstraG12
open scoped AlgebraicGeometry.ProEtale
namespace GWXCompact
noncomputable section





variable {S X : Scheme.{0}} (j : S ⟶ X) [IsOpenImmersion j]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4200 in
def dropScalars :
    (j)_!open[(WeilCoefficients.{0} 2)] ⋙ sheafForget₂ (ULift.{1} (PadicAlgCl 2)) X ≅ sheafForget₂ (ULift.{1} (PadicAlgCl 2)) S ⋙ supp j :=
  ((openImmersionLowerShriekAdjunction _ j).comp
    (Sheaf.forget₂CoinduceAdj (ProEt.topology X) (ULift.{1} (PadicAlgCl 2)))).leftAdjointUniq
    (((Sheaf.forget₂CoinduceAdj (ProEt.topology S) (ULift.{1} (PadicAlgCl 2))).comp
      (openImmersionLowerShriekAdjunction _ j)).ofNatIsoRight (Iso.refl _))

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4200 in
lemma shriekScalar (M : Sheaf (ProEt.topology S) (WeilCoefficients.{0} 2)) (x : (ULift.{1} (PadicAlgCl 2))) :
    (j)_!open[(WeilCoefficients.{0} 2)].map (Sheaf.smulEnd M x) = Sheaf.smulEnd ((j)_!open[(WeilCoefficients.{0} 2)].obj M) x := by
  let a := openImmersionLowerShriekAdjunction (WeilCoefficients.{0} 2) j
  apply (a.homEquiv _ _).injective
  rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply]
  exact (a.unit.naturality (Sheaf.smulEnd M x)).symm.trans (Sheaf.smulEnd_comp x (a.unit.app M))

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4200 in
def shriekAbIso (M : AdicSheaf 2 S) :
    (supp j).obj ((sheafForget₂ (ULift.{1} (PadicAlgCl 2)) S).obj M.X) ≅
      (sheafForget₂ (ULift.{1} (PadicAlgCl 2)) X).obj (((j)_!ᵃ[2]).obj M).X :=
  ((dropScalars j).symm.app M.X) ≪≫
    (sheafForget₂ (ULift.{1} (PadicAlgCl 2)) X).mapIso ((asIso (adicOpenImmersionLowerShriekComparison 2 j)).app M)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4200 in
lemma shriekAbIso_scalar (M : AdicSheaf 2 S) (x : (ULift.{1} (PadicAlgCl 2))) :
    (supp j).map ((sheafForget₂ (ULift.{1} (PadicAlgCl 2)) S).map (Sheaf.smulEnd M.X x)) ≫ (shriekAbIso j M).hom =
      (shriekAbIso j M).hom ≫
        (sheafForget₂ (ULift.{1} (PadicAlgCl 2)) X).map (Sheaf.smulEnd (((j)_!ᵃ[2]).obj M).X x) := by
  let e := ((asIso (adicOpenImmersionLowerShriekComparison 2 j)).app M).hom
  have h := (dropScalars j).inv.naturality (Sheaf.smulEnd M.X x)
  simp only [Functor.comp_map, shriekScalar] at h
  change _ ≫ (dropScalars j).inv.app M.X ≫ (sheafForget₂ (ULift.{1} (PadicAlgCl 2)) X).map e =
    ((dropScalars j).inv.app M.X ≫ (sheafForget₂ (ULift.{1} (PadicAlgCl 2)) X).map e) ≫ _
  let L := sheafForget₂ (ULift.{1} (PadicAlgCl 2)) X
  have hm : L.map (Sheaf.smulEnd ((j)_!open[(WeilCoefficients.{0} 2)].obj M.X) x) ≫ L.map e =
      L.map e ≫ L.map (Sheaf.smulEnd (((j)_!ᵃ[2]).obj M).X x) :=
    (L.map_comp _ _).symm.trans ((congrArg L.map (Sheaf.smulEnd_comp x e)).trans (L.map_comp _ _))
  exact (((gouReassocGWXJScalarTwo h)) (L.map e)).trans ((congrArg ((dropScalars j).inv.app M.X ≫ ·) hm).trans
    (Category.assoc _ _ _).symm)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4200 in
lemma shriekAdicScalar (x : PadicAlgCl 2) :
    adicScalar 2 S x =
      (sheafForget₂ (ULift.{1} (PadicAlgCl 2)) S).map (Sheaf.smulEnd (AdicSheaf.unit 2 S).X (ULift.up x)) := by
  ext U z
  rfl


end
end GWXCompact

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXPairing
section
section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProEtale
open AstraDiff
namespace AstraG12
noncomputable section





variable {Y X : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K] {L : ℕ}




set_option maxHeartbeats 1250000 in
lemma paired_rank (M T O : ((FrobeniusModule.{1,0} (PadicAlgCl 2)))) (n : ℕ)
    (P : M.carrier →ₗ[((PadicAlgCl 2))] T.carrier →ₗ[((PadicAlgCl 2))] ((PadicAlgCl 2))) (hP : P.IsPerfPair)
    (e : T.carrier ≃ₗ[((PadicAlgCl 2))] O.carrier) (a : AdicConstantH 2 Y n ≃ₗ[((PadicAlgCl 2))] O.carrier) :
    AstraDiff.b M = Module.finrank ((PadicAlgCl 2)) (AdicConstantH 2 Y n) :=
  (Module.finrank_of_isPerfPair P).trans (e.finrank_eq.trans a.finrank_eq.symm)



set_option maxHeartbeats 1250000 in
theorem compact_growth_via_pair
    {f : X ⟶ Spec (.of K)} [HasCompactification f] (x : X ≅ Y)
    [CompactSpace Y] [QuasiSeparatedSpace Y] (hn : (2:K) ≠ 0)
    (purity : ∀ m, UnitPurity K m f (2*L)) (i : ℤ)
    (hi : i ∈ Finset.Icc (0:ℤ) (2*(L:ℤ)))
    (M : ((FrobeniusModule.{1,0} (PadicAlgCl 2))))
    (dual : ∀ (n : ℕ), i + (n:ℤ) = 2*(L:ℤ) →
      ∃ (T O : ((FrobeniusModule.{1,0} (PadicAlgCl 2)))) (P : M.carrier →ₗ[((PadicAlgCl 2))] T.carrier →ₗ[((PadicAlgCl 2))] ((PadicAlgCl 2))), P.IsPerfPair ∧
        Nonempty (T.carrier ≃ₗ[((PadicAlgCl 2))] O.carrier) ∧
        Nonempty (AdicConstantH 2 Y n ≃ₗ[((PadicAlgCl 2))] O.carrier)) :
    Growth (finiteHc K f i) (AstraDiff.b M) := by
  have hi' := Finset.mem_Icc.mp hi
  let n := (2*(L:ℤ)-i).toNat
  have h : i + (n:ℤ) = 2*(L:ℤ) := by dsimp [n]; omega
  obtain ⟨T,O,P,hP,⟨e⟩,⟨a⟩⟩ := dual n h
  rw [paired_rank M T O n P hP e a]
  have growth := ordinary_untwisted f x hn L purity n
  rw [show 2*(L:ℤ)-(n:ℤ)=i by omega] at growth
  exact growth

end
end AstraG12

end
end
