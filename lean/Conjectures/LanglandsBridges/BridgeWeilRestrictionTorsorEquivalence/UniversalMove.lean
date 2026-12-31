import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Points

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
namespace WRT

theorem translate {Y : Scheme.{0}} (P : Ps Y) (G : Gr Y)
    (a : Act G P) (ha : Tor (J Y) G P a) (A : Over Y)
    (e : (G ⋙ forget GrpCat.{0}) ≅ yoneda.obj A) {B C : Over Y}
    (t : C ⟶ B) (v : C ⟶ A) (b : P.obj (op B)) :
    ∃ x : P.obj (op C), ∀ (D : Over Y) (φ : D ⟶ B) (y : P.obj (op D)),
      ∃ s : D ⟶ A, ∀ k : D ⟶ C, k ≫ t = φ → (P.map k.op x = y ↔ k ≫ v = s) := by
  let c : G.obj (op C) := e.inv.app (op C) v
  refine ⟨a (op C) (P.map t.op b) c, fun D φ y => ?_⟩
  obtain ⟨d,hd,hu⟩ := ha.2.2.2.1 (op D) (P.map φ.op b) y
  refine ⟨e.hom.app (op D) d, fun k hk => ?_⟩
  rw [ha.2.2.2.2.1, ← Functor.map_comp_apply, ← op_comp, hk]
  have he : G.map k.op c = e.inv.app (op D) (k ≫ v) :=
    (NatTrans.naturality_apply e.inv k.op v).symm
  constructor
  · intro h
    have hc : e.inv.app (op D) (k ≫ v) = d := he.symm.trans (hu _ h)
    have ht : e.hom.app (op D) (e.inv.app (op D) (k ≫ v)) = k ≫ v :=
      congrArg (fun m : (D ⟶ A) ⟶ (D ⟶ A) => m (k ≫ v)) (e.app (op D)).inv_hom_id
    exact ht.symm.trans (congrArg (e.hom.app (op D)) hc)
  · intro h
    have hc : G.map k.op c = d := he.trans (by rw [h]; exact (e.app (op D)).hom_inv_id_apply d)
    rw [hc]
    exact hd

end WRT
