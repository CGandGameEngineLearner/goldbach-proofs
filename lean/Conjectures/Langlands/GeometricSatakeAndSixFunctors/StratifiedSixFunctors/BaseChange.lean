import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.ClosedDerived


noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
namespace LFInfra.StratifiedSixFunctors.SixFunctors

open TwoSquare
section ExchangeLaws
variable {D E D' E' D'' E'' : Type*} [Category* D] [Category* E] [Category* D'] [Category* E']
  [Category* D''] [Category* E'']
  (f : Operations D E) (g : Operations E' E) (g' : Operations D' D) (f' : Operations D' E')

abbrev Cell := TwoSquare g'.push f'.shriek f.shriek g.push

def Exchange (α : f.shriek ⋙ g.pull ⟶ g'.pull ⋙ f'.shriek) : Prop := ∀ K, IsIso (α.app K)

/-- The mixed square is the precise input needed for the inverse mate. -/
def bc (w : Cell f g g' f') : f.shriek ⋙ g.pull ⟶ g'.pull ⋙ f'.shriek :=
  (mateEquiv g'.starAdj g.starAdj).symm w

theorem bc_unit (w : Cell f g g' f') (K : D) :
    g.starAdj.unit.app (f.shriek.obj K) ≫ g.push.map ((bc f g g' f' w).app K) =
      f.shriek.map (g'.starAdj.unit.app K) ≫ w.app (g'.pull.obj K) :=
  (unit_mateEquiv_symm g'.starAdj g.starAdj w K).symm

/-- Transport the covariant composition square through the two proper comparisons. -/
def properCell (top : g'.shriek ≅ g'.push) (bottom : g.shriek ≅ g.push)
    (sq : g'.shriek ⋙ f.shriek ≅ f'.shriek ⋙ g.shriek) : Cell f g g' f' :=
  whiskerRight top.inv _ ≫ sq.hom ≫ whiskerLeft _ bottom.hom

theorem isoMate (top : g'.shriek ≅ g'.push) (bottom : g.shriek ≅ g.push)
    (sq : g'.shriek ⋙ f.shriek ≅ f'.shriek ⋙ g.shriek) (K : D) :
    g.starAdj.unit.app (f.shriek.obj K) ≫
      g.push.map ((bc f g g' f' (properCell f g g' f' top bottom sq)).app K) =
    f.shriek.map (g'.starAdj.unit.app K) ≫ f.shriek.map (top.inv.app (g'.pull.obj K)) ≫
      sq.hom.app (g'.pull.obj K) ≫ bottom.hom.app (f'.shriek.obj (g'.pull.obj K)) :=
  bc_unit f g g' f' _ _

section Horizontal
variable (h : Operations E'' E') (h' : Operations D'' D') (f'' : Operations D'' E'')
    (w : Cell f g g' f') (v : Cell f' h h' f'')

theorem pasteHoriz :
    bc f (h.comp g) (h'.comp g') f'' (v ≫ₕ w) =
      bc f g g' f' w ≫ᵥ bc f' h h' f'' v := by
  apply (mateEquiv (g'.starAdj.comp h'.starAdj) (g.starAdj.comp h.starAdj)).injective
  rw [mateEquiv_hcomp]
  unfold bc
  exact ((mateEquiv (g'.starAdj.comp h'.starAdj) (g.starAdj.comp h.starAdj)).apply_symm_apply
    (v ≫ₕ w)).trans (congrArg₂ TwoSquare.hComp
      (mateEquiv h'.starAdj h.starAdj |>.apply_symm_apply v).symm
      (mateEquiv g'.starAdj g.starAdj |>.apply_symm_apply w).symm)

theorem exchangeHoriz (hw : Exchange f g g' f' (bc f g g' f' w))
    (hv : Exchange f' h h' f'' (bc f' h h' f'' v)) :
    Exchange f (h.comp g) (h'.comp g') f'' (bc f _ _ f'' (v ≫ₕ w)) := by
  rw [pasteHoriz]
  intro K
  have h₁ := hw K
  have h₂ := hv (g'.pull.obj K)
  rw [vComp_app]
  exact (h.pull.mapIso (asIso ((bc f g g' f' w).app K)) ≪≫
    asIso ((bc f' h h' f'' v).app (g'.pull.obj K))).isIso_hom
end Horizontal

section Vertical
variable (r : Operations E E'') (r' : Operations E' D'') (k : Operations D'' E'')
    (w : Cell f g g' f') (v : Cell r k g r')

theorem pasteVert :
    bc (f.comp r) k g' (f'.comp r') (w ≫ᵥ v) =
      bc f g g' f' w ≫ₕ bc r k g r' v := by
  apply (mateEquiv g'.starAdj k.starAdj).injective
  exact ((mateEquiv g'.starAdj k.starAdj).apply_symm_apply (w ≫ᵥ v)).trans
    ((mateEquiv_vcomp g'.starAdj g.starAdj k.starAdj (bc f g g' f' w) (bc r k g r' v)).trans
      (congrArg₂ TwoSquare.vComp ((mateEquiv g'.starAdj g.starAdj).apply_symm_apply w)
        ((mateEquiv g.starAdj k.starAdj).apply_symm_apply v))).symm

theorem exchangeVert (hw : Exchange f g g' f' (bc f g g' f' w))
    (hv : Exchange r k g r' (bc r k g r' v)) :
    Exchange (f.comp r) k g' (f'.comp r') (bc _ k g' _ (w ≫ᵥ v)) := by
  rw [pasteVert]
  intro K
  have h₁ := hw K
  have h₂ := hv (f.shriek.obj K)
  rw [hComp_app]
  exact (asIso ((bc r k g r' v).app (f.shriek.obj K)) ≪≫
    r'.shriek.mapIso (asIso ((bc f g g' f' w).app K))).isIso_hom
end Vertical
end ExchangeLaws
end LFInfra.StratifiedSixFunctors.SixFunctors
