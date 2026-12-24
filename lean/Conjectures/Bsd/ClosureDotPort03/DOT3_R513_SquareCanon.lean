import Conjectures.Bsd.ClosureDotPort03.DOT3_R512_SquareRigid
/-! Actual canonical section equality, original EC/Width/Canon.lean 52c830b4b84e761c9588ede039d07aca7c6c8ae9 and accepted GeoB c8f2b007724bb708d770e39ca9befca7a845ead9. ProperConnected explicit. Not canonical metric or Green. NEED-PC1. -/
noncomputable section
namespace Conjectures.Bsd.SeedEcTower.Curve
open CategoryTheory AG AG.Space
variable {E : Curve} {A : Type} [CommRing A] [E.Smooth A]
variable {Y : Space A} [Y.Group] [Y.ProperConnected]

theorem sqFactor_canon_R513 (p q : Y ⟶ E.X A) (hp : p.Additive) :
    (4 • (E.theta A).pull p + 4 • (E.theta A).pull q -
      (2 • (E.theta A).pull (p+q) + 2 • (E.theta A).pull (p-q))).canon
      (0 : pt A ⟶ Y) = sqFactorR511 p q :=
  (sqFactor_ready_R512 p q hp).rigid.unique (sqFactor_rigid_R512 p q hp)

theorem dupFactor_canon_R513 (p : Y ⟶ E.X A) (hp : p.Additive) :
    (8 • (E.theta A).pull p - 2 • (E.theta A).pull (p+p)).canon
      (0 : pt A ⟶ Y) = sqFactorR511 p p :=
  (dupFactor_ready_R512 p hp).rigid.unique (dupFactor_rigid_R512 p hp)
end Conjectures.Bsd.SeedEcTower.Curve
