import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.Coefficients
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.Tower
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.EtaleExchange
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.Operations
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.SmallDerived
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.RecollementGluing
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.Frobenius


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open scoped LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open AlgebraicGeometry EtaleSheaves SixFunctors

open scoped Classical
/-! Finite levels live on the small étale site. Homs of sheaves here are large.
The rational, essentially small calculation below uses small Hom spaces. -/
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev Constructible (C : Coeff) (Y : Scheme.{0}) := LAdic.AdicSystem C.l Y

namespace Torsion
open EtaleOps LAdic
variable (C : Coeff) (m : ℕ) {X Y U V : Scheme.{0}} (j : U ⟶ X) [Etale j]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev ops : Operations (EtSh (coeff C.l m) U) (EtSh (coeff C.l m) X) :=
  etaleOps (coeff C.l m) j

variable {C j} {g : Y ⟶ X} {j' : V ⟶ Y} [Etale j'] {g' : V ⟶ U}

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def properBaseChange (sq : IsPullback g' j' j g) [IsProper g] (A : Constructible C Y) :
    (pull (coeff C.l m) j).obj ((push (coeff C.l m) g).obj (A.level m)) ≅
      (push (coeff C.l m) g').obj ((pull (coeff C.l m) j').obj (A.level m)) :=
  etaleLevelExchange sq A m

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def reduction (A : Constructible C Y) : reduce C.l Y m (A.F (m+1)) ≅ A.F m :=
  A.iso m
end Torsion

namespace Six
variable {D E D' E' : Type 1} [Category.{0} D] [Category.{0} E]
  [Category.{0} D'] [Category.{0} E']

section Heart
variable [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (t : TStructure D)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A bounded constructible representative of a heart object. The realization
functors are fixed before choosing the object or any of its level isomorphisms. -/
structure PerverseSheaf (C : Coeff) (Y : Scheme.{0})
    (realize : ℤ → ℕ → D ⥤ LAdic.AbSh Y) where
  A : Perverse t
  cohom : ℤ → Constructible C Y
  compare : ∀ i m, (realize i m).obj A.obj ≅ (cohom i).F m
  bounded : ∃ S : Finset ℤ, ∀ i ∉ S, ∀ m, IsZero ((cohom i).F m)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A bounded integral realization of a family of heart objects. The
index set and the objects are independent of any chosen tensor functor. -/
structure ICModel {I : Type} (ic : I → Perverse t) (C : Coeff) (Y : Scheme.{0})
    (R : ℤ → ℕ → D ⥤ LAdic.AbSh Y) where
  sheaf : I → PerverseSheaf t C Y R
  identify : ∀ i, (sheaf i).A ≅ ic i

variable {t} {I : Type} {ic : I → Perverse t} {C : Coeff} {Y : Scheme.{0}}
  {R : ℤ → ℕ → D ⥤ LAdic.AbSh Y}

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def ICModel.kernelIso (M : ICModel t ic C Y R) (d : ClosedFibre D)
    (f : Operations D E) (a : Operations D E') (i : I) (A : E') :
    (kernel d f a (M.sheaf i).A.obj).obj A ≅ (kernel d f a (ic i).obj).obj A :=
  f.shriek.mapIso ((d.tensor.mapIso (t.heart.ι.mapIso (M.identify i))).app (a.pull.obj A))
end Heart

open LAdic
namespace IntegralHeart
open LAdicTower
/- The complete integral line on a smooth curve. The heart belongs to
the coefficients, shifted by one. Its realization is on the small étale site. -/

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev Fg := FGModuleCat.{0} ℤ
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
local instance chosen : HasDerivedCategory.{0} Fg := smallDerived _

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev Derived : Type 1 := DerivedCategory.{0} Fg
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev t : TStructure Derived := PerverseIC.reindex DerivedCategory.TStructure.t 1
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev lattice : Six.Perverse t :=
  let B := (DerivedCategory.singleFunctor Fg (-1)).obj (FGModuleCat.of ℤ ℤ)
  have a : B.IsLE (-1) := by unfold B; infer_instance
  have b : B.IsGE (-1) := by unfold B; infer_instance
  ⟨B,a.le,b.ge⟩

variable (C : Coeff) (Y : Scheme.{0})

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev realizeModule : Fg ⥤ AbSh Y :=
  (ModuleCat.isFG ℤ).ι ⋙ forget₂ _ AddCommGrpCat.{0} ⋙
    constantSheaf Y.smallEtaleTopology _

open CategoryTheory.Preadditive
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def reduceF (m : ℕ) : AbSh Y ⥤ AbSh Y where
  obj F := reduce C.l Y m F
  map {F H} f := cokernel.map _ _ f f (by
    simp only [comp_nsmul,nsmul_comp,Category.comp_id,Category.id_comp])
  map_id F := cokernel.map_id _ _ _
  map_comp f g := by
    dsimp only [reduce,cokernel.map]
    rw [← cancel_epi (cokernel.π _),cokernel.π_desc,← Category.assoc,cokernel.π_desc,
      Category.assoc,Category.assoc,cokernel.π_desc]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev realize (i : ℤ) (m : ℕ) : Derived ⥤ AbSh Y :=
  DerivedCategory.homologyFunctor Fg i ⋙ realizeModule Y ⋙ reduceF C Y m

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev zeroGroup := AddCommGrpCat.of (Fin 0 → ℤ)
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev zeroSh := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj zeroGroup

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem vanishes : IsZero (zeroSh Y) := by
  apply (constantSheaf _ _).map_isZero
  rw [IsZero.iff_id_eq_zero]
  exact AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun _ =>
    Subsingleton.elim (α := Fin 0 → ℤ) _ _)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def zeroSystem : Constructible C Y where
  F _ := zeroSh Y
  killed _ := sectionKilled Y ((vanishes Y).eq_of_src _ _)
  constr _ := .inl ⟨zeroGroup,inferInstanceAs (Finite (Fin 0 → ℤ)),⟨Iso.refl _⟩⟩
  iso _ := cokernelIsoOfEq ((vanishes Y).eq_of_src _ _) ≪≫ cokernelZeroIsoTarget

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The lattice sits in degree -1. Realization in every degree is homology,
then the constant sheaf and the cokernel of multiplication by ℓ^(m+1). -/
def line : Six.PerverseSheaf t C Y (realize C Y) where
  A := lattice
  cohom i := if i = -1 then constant C.l Y else zeroSystem C Y
  compare i m := by
    split
    · subst i
      dsimp only [realize,Functor.comp_obj,constant,completion]
      let e := (DerivedCategory.singleFunctorCompHomologyFunctorIso Fg (-1)).app
        (FGModuleCat.of ℤ ℤ)
      let d := (realizeModule Y).mapIso e
      exact (reduceF C Y m).mapIso d
    next hi =>
      have hz : IsZero ((DerivedCategory.homologyFunctor Fg i).obj lattice.obj) := by
        rcases lt_or_gt_of_ne hi with h | h
        · exact (DerivedCategory.isGE_iff lattice.obj (-1)).mp
            (inferInstanceAs (((DerivedCategory.singleFunctor Fg (-1)).obj (FGModuleCat.of ℤ ℤ)).IsGE (-1))) _ h
        exact (DerivedCategory.isLE_iff lattice.obj (-1)).mp
          (inferInstanceAs (((DerivedCategory.singleFunctor Fg (-1)).obj (FGModuleCat.of ℤ ℤ)).IsLE (-1))) _ h
      have h := (realizeModule Y).map_isZero hz
      exact cokernelIsoOfEq (h.eq_of_src _ _) ≪≫ cokernelZeroIsoTarget ≪≫ h.iso (vanishes Y)
  bounded := by
    refine ⟨{-1},fun i hi m => ?_⟩
    rw [Finset.mem_singleton] at hi
    rw [ite_eq_right hi]
    exact vanishes Y

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem system : (line C Y).cohom (-1) = constant C.l Y := by
  change (if (-1 : ℤ) = -1 then constant C.l Y else zeroSystem C Y) = _
  rw [ite_eq_left rfl]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def rankOne (m : ℕ) :
    ((line C Y).cohom (-1)).F m ≅ residue (C.l ^ (m+1)) Y := by
  rw [system]
  exact constantIso _ _ _

end IntegralHeart

end Six

end LFInfra.StratifiedSixFunctors
