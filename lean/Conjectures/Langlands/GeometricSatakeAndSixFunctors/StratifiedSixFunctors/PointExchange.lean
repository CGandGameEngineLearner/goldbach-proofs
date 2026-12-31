import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.PointExtension


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open scoped LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open LAdic LAdicTower Six.IntegralHeart
open scoped Classical
namespace EtalePoint
open EtaleOps (site continuousSite)
open EtaleSheaves (etaleProperty siteContinuous)
open scoped LFInfra.StratifiedSixFunctors.EtaleOps LFInfra.StratifiedSixFunctors.EtaleSheaves
variable {X U Z : Scheme.{0}} (j : U ⟶ X)

open EtaleSheaves
open EtaleOps (pull push)
variable {p m : ℕ} [Fact p.Prime] {F G H : AbSh X}
  {s : ∀ U (x : F.obj.obj U), p^(m+1) • x = 0}
  {t : ∀ U (x : G.obj.obj U), p^(m+1) • x = 0}

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def torsionMap (f : F ⟶ G) :
    etaleLevel p X m F s ⟶ etaleLevel p X m G t := by
  letI : ∀ U, Module (coeff p m) (F.obj.obj U) := fun U => AddCommGroup.zmodModule (s U)
  letI : ∀ U, Module (coeff p m) (G.obj.obj U) := fun U => AddCommGroup.zmodModule (t U)
  refine ⟨⟨fun U => ModuleCat.ofHom ((f.hom.app U).hom.toZModLinearMap _),?_⟩⟩
  intro U V a
  exact ModuleCat.hom_ext (LinearMap.ext fun x =>
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (f.hom.naturality a)) x)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def torsionIso (f : F ≅ G) :
    etaleLevel p X m F s ≅ etaleLevel p X m G t where
  hom := torsionMap f.hom
  inv := torsionMap f.inv
  hom_inv_id := by
    ext U x
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (NatTrans.congr_app (congrArg (fun h => h.hom) f.hom_inv_id) U)) x
  inv_hom_id := by
    ext U x
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (NatTrans.congr_app (congrArg (fun h => h.hom) f.inv_hom_id) U)) x

variable [IsOpenImmersion j] [IsClosedImmersion j] (C : Coeff) (m : ℕ)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- At finite level the same integral IC is proper pushforward from its support. -/
def levelIso : (sky j C).level m ≅
    (push (coeff C.l m) j).obj ((constant C.l U).level m) :=
  torsionIso (s := (sky j C).killed m) (t := fun V =>
    (constant C.l U).killed m ((site j).op.obj V)) (directIso j C m)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def exchange {A : Scheme.{0}} (i : Z ⟶ X) [Etale i] {g : A ⟶ Z} {i' : A ⟶ U}
    [Etale i'] (sq : IsPullback g i' i j) :
    (pull (coeff C.l m) i).obj ((sky j C).level m) ≅
      (push (coeff C.l m) g).obj ((pull (coeff C.l m) i').obj ((constant C.l U).level m)) :=
  (pull _ i).mapIso (levelIso j C m) ≪≫
    Torsion.properBaseChange (C := C) m sq (constant C.l U)

end EtalePoint

end LFInfra.StratifiedSixFunctors
end
