import Conjectures.Bsd.ClosureDotPort03.DOT3_R498_TowerLinZero

/-! Private readiness gate from actual strict width rigidification and origin.
GeoB c8f2b007724bb708d770e39ca9befca7a845ead9 Line.ready_sub and
GeoA ec5014bf9a9b9319fe436ce0960e1f94cf982d49 Line.pull_comp.
Actual Pic equality remains an explicit open hypothesis; NEED-PC1. -/
namespace Dot3Private
open CategoryTheory Conjectures.Bsd.SeedEcTower AG AG.Space

theorem ready_of_pic_R499 (T : Tower) [T.CoreBridge] (D D' : ℕ)
    (W V : HMat ℕ) (B : QMat ℕ ℕ)
    (hW : (D^2 • W).Standard True color) (hV : (D'^2 • V).Standard True color)
    (hp : ((T.levelLine D W).pull (T.E.lin kbI color color B)).pic =
      (T.levelLine D' V).pic) :
    (T.levelLine D' V - (T.levelLine D W).pull (T.E.lin kbI color color B)).Ready 0 := by
  apply Line.ready_sub.mpr
  refine ⟨?_, hp⟩
  rw [← Line.pull_comp, lin_zeroR498 T B,
      (T.levelLine_strictWidth hW).rigidified, (T.levelLine_strictWidth hV).rigidified]
end Dot3Private
