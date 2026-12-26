import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRationalRetract
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTracePower

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraWeaveCore
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff
namespace AstraK2
noncomputable section


variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
variable (g : Y ⟶ Spec (.of k)) (p : X ⟶ Y)



set_option maxHeartbeats 450000 in
def rawOne : rawWeil g :=
  IsoAlgebra.mk (AdicSheaf.unit 2 g.geometricFiber)
    (adicLowerStarUnitIso 2 g.geometricGaloisFrobenius.asIso.symm)

set_option maxHeartbeats 450000 in
lemma rawOneInv :
    (rawOne g).str.inv.hom =
      adicConstantSheafToLowerStar 2 g.geometricGaloisFrobenius.asIso.inv := by
  unfold rawOne
  rw [IsoAlgebra.mk_str];rfl

set_option maxHeartbeats 450000 in
lemma congInv {f f' : X ⟶ Y} (h : f = f') (M : AdicSheaf 2 X) :
    ((adicLowerStarCongr 2 h).inv.app M).hom =
      (lowerStarCongr (WeilCoefficients.{0} 2) h.symm).hom.app M.X := by
  subst h
  rw [show adicLowerStarCongr 2 (rfl:f=f) = Iso.refl _ by
        apply Iso.ext
        apply NatTrans.ext
        funext K
        apply Mod.hom_ext
        rw [adicLowerStarCongr_hom_app_hom,lowerStarCongr_rfl]
        rfl,lowerStarCongr_rfl]
  rfl








set_option maxHeartbeats 450000 in
lemma unweave {C D : Type*} [Category C] [Category D] {F : C ⥤ C}
    {G : D ⥤ D} {J : C ⥤ D} (e : J ⋙ G ≅ F ⋙ J) (M : IsoAlgebra F) :
    ((IsoAlgebra.mapOfNatIso e).obj M).str.inv = J.map M.str.inv ≫ e.inv.app M.carrier := by
  rw [IsoAlgebra.mapOfNatIso_obj_str,Iso.trans_inv,Functor.mapIso_inv,Iso.app_inv]

set_option maxHeartbeats 1800000 in
lemma weaveComp {S T : Scheme.{0}} (q : S ⟶ T) (u : S ⟶ S) (v : T ⟶ T)
    (e : q ≫ v = u ≫ q) (M : AdicSheaf 2 S) :
    (((adicLowerStarComp 2 q v ≪≫ adicLowerStarCongr 2 e ≪≫ (adicLowerStarComp 2 u q).symm)).inv.app M).hom =
      (lowerStarComp (WeilCoefficients.{0} 2) u q).hom.app M.X ≫
      (lowerStarCongr (WeilCoefficients.{0} 2) e.symm).hom.app M.X ≫
      (lowerStarComp (WeilCoefficients.{0} 2) q v).inv.app M.X := by
  exact (congrArg Mod.Hom.hom
    (congrFun (congrArg NatTrans.app
      (Category.assoc (adicLowerStarComp 2 u q).hom (adicLowerStarCongr 2 e).inv
        (adicLowerStarComp 2 q v).inv)) M)).trans
    (congrArg (fun h =>
      (lowerStarComp (WeilCoefficients.{0} 2) u q).hom.app M.X ≫ h ≫
      (lowerStarComp (WeilCoefficients.{0} 2) q v).inv.app M.X) (congInv e M))

set_option maxHeartbeats 1800000 in
lemma pushInvBasic {S T : Scheme.{0}} (q : S ⟶ T) (u : S ⟶ S) (v : T ⟶ T)
    (e : q ≫ v = u ≫ q) (M : IsoAlgebra ((u)_*ᵃ[2]))
    :
    ((IsoAlgebra.mapOfNatIso
      (adicLowerStarComp 2 q v ≪≫ adicLowerStarCongr 2 e ≪≫ (adicLowerStarComp 2 u q).symm)).obj M).str.inv.hom =
      (q)_*[WeilCoefficients.{0} 2].map M.str.inv.hom ≫
      (lowerStarComp (WeilCoefficients.{0} 2) u q).hom.app M.carrier.X ≫
      (lowerStarCongr (WeilCoefficients.{0} 2) e.symm).hom.app M.carrier.X ≫
      (lowerStarComp (WeilCoefficients.{0} 2) q v).inv.app M.carrier.X := by
  let E := adicLowerStarComp 2 q v ≪≫ adicLowerStarCongr 2 e ≪≫
    (adicLowerStarComp 2 u q).symm
  exact (congrArg Mod.Hom.hom (unweave E M)).trans
    ((Mod.comp_hom' (((q)_*ᵃ[2]).map M.str.inv) (E.inv.app M.carrier)).trans
      ((congrArg (fun h => h ≫ (E.inv.app M.carrier).hom)
        (adicLowerStar_map_hom q M.str.inv)).trans
        (congrArg (fun h => (q)_*[WeilCoefficients.{0} 2].map M.str.inv.hom ≫ h)
          (weaveComp q u v e M.carrier))))


end
end AstraK2


end
end
