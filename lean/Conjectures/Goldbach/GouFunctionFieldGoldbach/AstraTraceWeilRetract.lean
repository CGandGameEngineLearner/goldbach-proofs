import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraWeaveCore

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceWeilRetract
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff
namespace AstraK2
noncomputable section


variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
variable (g : Y ⟶ Spec (.of k)) (p : X ⟶ Y)






set_option maxHeartbeats 2200000 in
lemma rawPushInv : (((rawPush g p).obj (rawOne (p ≫ g)))).str.inv.hom = exc (Hom.geometricFiberMap p (f:=p ≫ g) (g:=g) rfl) ((p ≫ g).geometricGaloisFrobenius.asIso.inv) (g.geometricGaloisFrobenius.asIso.inv) ((Hom.geometricFiberMap_comp_geometricGaloisFrobenius_inv p (f:=p ≫ g) (g:=g) rfl).symm) := by
  refine (pushInvBasic (Hom.geometricFiberMap p (f:=p ≫ g) (g:=g) rfl) ((p ≫ g).geometricGaloisFrobenius.asIso.inv) (g.geometricGaloisFrobenius.asIso.inv) (Eq.symm ((Hom.geometricFiberMap_comp_geometricGaloisFrobenius_inv p (f:=p ≫ g) (g:=g) rfl).symm)) (rawOne (p ≫ g))).trans ?_
  rw [rawOneInv]
  rfl

set_option maxHeartbeats 2200000 in
def rawHomInv {A : Type*} [Category A] {F : A ⥤ A} (M N : IsoAlgebra F)
    (u : M.carrier ⟶ N.carrier) (hu : M.str.inv ≫ F.map u = u ≫ N.str.inv) : M ⟶ N :=
  ⟨⟨u,by
    change F.map u ≫ N.str.hom = M.str.hom ≫ u
    apply (cancel_epi M.str.inv).mp
    rw [← Category.assoc,hu,Category.assoc,Iso.inv_hom_id,Category.comp_id,Iso.inv_hom_id_assoc]⟩⟩

set_option maxHeartbeats 2200000 in
def rawIn : rawOne g ⟶ ((rawPush g p).obj (rawOne (p ≫ g))) :=
  rawHomInv _ _ ((adicUpperStarLowerStarAdjunction 2 (Hom.geometricFiberMap p (f:=p ≫ g) (g:=g) rfl)).unit.app (AdicSheaf.unit 2 g.geometricFiber) ≫
    ((Hom.geometricFiberMap p (f:=p ≫ g) (g:=g) rfl))_*ᵃ[2].map (adicUpperStarUnitIso 2 (Hom.geometricFiberMap p (f:=p ≫ g) (g:=g) rfl)).hom) (by
    apply Mod.hom_ext
    rw [Mod.comp_hom',Mod.comp_hom',rawOneInv,rawPushInv,adicLowerStar_map_hom]
    let q := Hom.geometricFiberMap p (f:=p ≫ g) (g:=g) rfl
    let u := (p ≫ g).geometricGaloisFrobenius.asIso.inv
    let v := g.geometricGaloisFrobenius.asIso.inv
    let e := (Hom.geometricFiberMap_comp_geometricGaloisFrobenius_inv p
      (f:=p ≫ g) (g:=g) rfl).symm
    have hl := congrArg (fun z : adicConstantSheaf 2 g.geometricFiber ⟶
        (q)_*[WeilCoefficients.{0} 2].obj (adicConstantSheaf 2 (p ≫ g).geometricFiber) =>
      adicConstantSheafToLowerStar 2 v ≫ (v)_*[WeilCoefficients.{0} 2].map z) (unit_hom 2 q)
    have hr := congrArg (fun z : adicConstantSheaf 2 g.geometricFiber ⟶
        (q)_*[WeilCoefficients.{0} 2].obj (adicConstantSheaf 2 (p ≫ g).geometricFiber) =>
      z ≫ exc q u v e) (unit_hom 2 q)
    exact hl.trans ((exc_unit q u v e).symm.trans hr.symm))

set_option maxHeartbeats 2200000 in
lemma splitWithDeck [IsFinite ((Hom.geometricFiberMap p (f:=p ≫ g) (g:=g) rfl))] [Surjective ((Hom.geometricFiberMap p (f:=p ≫ g) (g:=g) rfl))] [Etale ((Hom.geometricFiberMap p (f:=p ≫ g) (g:=g) rfl))]
    (t : (p ≫ g).geometricFiber ⟶ (p ≫ g).geometricFiber) (ht : t ≫ (Hom.geometricFiberMap p (f:=p ≫ g) (g:=g) rfl) = (Hom.geometricFiberMap p (f:=p ≫ g) (g:=g) rfl))
    (hs : t ≫ t = 𝟙 _) (h : DeckOverFields (Hom.geometricFiberMap p (f:=p ≫ g) (g:=g) rfl) t) (hta : t ≫ ((p ≫ g).geometricGaloisFrobenius.asIso.inv) = ((p ≫ g).geometricGaloisFrobenius.asIso.inv) ≫ t) :
    IsSplitMono (rawIn g p) := by
  let r : ((rawPush g p).obj (rawOne (p ≫ g))) ⟶ rawOne g := rawHomInv _ _ (retAdic 2 (Hom.geometricFiberMap p (f:=p ≫ g) (g:=g) rfl) t ht hs h) (by
    apply Mod.hom_ext
    rw [Mod.comp_hom']
    let q := Hom.geometricFiberMap p (f:=p ≫ g) (g:=g) rfl
    let u := (p ≫ g).geometricGaloisFrobenius.asIso.inv
    let v := g.geometricGaloisFrobenius.asIso.inv
    let e := (Hom.geometricFiberMap_comp_geometricGaloisFrobenius_inv p
      (f:=p ≫ g) (g:=g) rfl).symm
    let w : ((rawPush g p).obj (rawOne (p ≫ g))).carrier ⟶ (rawOne g).carrier :=
      retAdic 2 q t ht hs h
    change ((rawPush g p).obj (rawOne (p ≫ g))).str.inv.hom ≫
      ((v)_*ᵃ[2].map w).hom = (w ≫ (rawOne g).str.inv).hom
    have hL := congrArg₂ (fun x y => x ≫ y) (rawPushInv g p) (adicLowerStar_map_hom v w)
    have hR := (Mod.comp_hom' w (rawOne g).str.inv).trans
      (congrArg (fun x => w.hom ≫ x) (rawOneInv g))
    exact hL.trans ((exc_ret q u v e t ht hs h hta).trans hR.symm))
  refine ⟨⟨⟨r,?_⟩⟩⟩
  apply (IsoAlgebra.forget _).map_injective
  change (rawIn g p).hom.f ≫ r.hom.f = 𝟙 _
  apply Mod.hom_ext
  rw [Mod.comp_hom']
  exact (congrArg (fun u => u ≫ retSheaf 2 (Hom.geometricFiberMap p (f:=p ≫ g) (g:=g) rfl) t ht hs h) (unit_hom 2 (Hom.geometricFiberMap p (f:=p ≫ g) (g:=g) rfl))).trans
    (retSheaf_id 2 (Hom.geometricFiberMap p (f:=p ≫ g) (g:=g) rfl) t ht hs h)

end
end AstraK2
end
end
