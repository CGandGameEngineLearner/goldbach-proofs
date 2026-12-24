import Conjectures.Bsd.ClosureDotPort03.DOT3_R511_GlobalSquare
/-! Actual origin-normalized rigid square/dup section and Pic identities from original Canon 52c830b4b84e761c9588ede039d07aca7c6c8ae9 and accepted GeoA/B. Smooth and additivity explicit; no proper connected or metric claim. NEED-PC1. -/
noncomputable section
namespace Conjectures.Bsd.SeedEcTower.Curve
open CategoryTheory AG AG.Space
variable {E : Curve} {A : Type} [CommRing A] [E.Smooth A]
variable {Y : Space A} [Y.Group]

theorem sqFactor_origin_R512 (p q : Y ⟶ E.X A) (hp : p.Additive) {R : LR A} :
    sqFactorR511 p q (0 : Y R) = 1 := by
  change ((p (0 : Y R)).sqFactor_R507 (q (0 : Y R)) : R) = 1
  rw [hp.map_zero, Proj.zero_sqFactor_R507] <;> rfl

theorem sqFactor_rigid_R512 (p q : Y ⟶ E.X A) (hp : p.Additive) :
    (4 • (E.theta A).pull p + 4 • (E.theta A).pull q -
      (2 • (E.theta A).pull (p+q) + 2 • (E.theta A).pull (p-q))).Rigid
      (0 : pt A ⟶ Y) (sqFactorR511 p q) := by
  refine ⟨sqFactor_mem_R511 p q, sqFactor_isUnit_R511 p q, ?_⟩
  apply Fn.ext _ _
  intro R y
  change sqFactorR511 p q (0 : Y R) = 1
  exact sqFactor_origin_R512 p q hp

theorem sqFactor_ready_R512 (p q : Y ⟶ E.X A) (hp : p.Additive) :
    (4 • (E.theta A).pull p + 4 • (E.theta A).pull q -
      (2 • (E.theta A).pull (p+q) + 2 • (E.theta A).pull (p-q))).Ready
      (0 : pt A ⟶ Y) :=
  (sqFactor_rigid_R512 p q hp).ready

theorem sqFactor_pic_R512 (p q : Y ⟶ E.X A) (hp : p.Additive) :
    (2 • (E.theta A).pull (p+q) + 2 • (E.theta A).pull (p-q)).pic =
      (4 • (E.theta A).pull p + 4 • (E.theta A).pull q).pic :=
  (Line.ready_sub.mp (sqFactor_ready_R512 p q hp)).2

theorem dupFactor_rigid_R512 (p : Y ⟶ E.X A) (hp : p.Additive) :
    (8 • (E.theta A).pull p - 2 • (E.theta A).pull (p+p)).Rigid
      (0 : pt A ⟶ Y) (sqFactorR511 p p) := by
  refine ⟨dupFactor_mem_R511 p, sqFactor_isUnit_R511 p p, ?_⟩
  apply Fn.ext _ _
  intro R y
  change sqFactorR511 p p (0 : Y R) = 1
  exact sqFactor_origin_R512 p p hp

theorem dupFactor_ready_R512 (p : Y ⟶ E.X A) (hp : p.Additive) :
    (8 • (E.theta A).pull p - 2 • (E.theta A).pull (p+p)).Ready (0 : pt A ⟶ Y) :=
  (dupFactor_rigid_R512 p hp).ready

theorem dupFactor_pic_R512 (p : Y ⟶ E.X A) (hp : p.Additive) :
    (2 • (E.theta A).pull (p+p)).pic = (8 • (E.theta A).pull p).pic :=
  (Line.ready_sub.mp (dupFactor_ready_R512 p hp)).2
end Conjectures.Bsd.SeedEcTower.Curve
