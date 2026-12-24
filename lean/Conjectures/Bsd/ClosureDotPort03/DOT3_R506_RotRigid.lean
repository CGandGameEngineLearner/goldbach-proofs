import Conjectures.Bsd.ClosureExportTowerBridge.BridgeDefs
import Conjectures.Bsd.ClosureRadcomCubeLaw.Compat
/-! Private actual rigid rotation multiplier from EC/Width/Rotation d101d96075c3e07ebc3c8353e56b0b500b4f3f4b.
Accepted GeoA/GeoB actual grid/factor/Line.Rigid. Explicit pointwise unit inverse; Pic theta candidate only. NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.Curve
open CategoryTheory AG AG.Space
noncomputable section
theorem rot_mult_unit_R506 {E : Curve} {A : Type} [CommRing A] (u : Rot E A) : IsUnit u.mult := by
  let v : (E.X A).Fn := fun R x => ↑(((u.overR R).factor_isUnit x).unit⁻¹ : Rˣ)
  refine ⟨⟨u.mult,v,?_,?_⟩,rfl⟩
  · apply Fn.ext
    intro R x
    let w : Rˣ := ((u.overR R).factor_isUnit x).unit
    have hw : (w : R) = (u.overR R).factor x := ((u.overR R).factor_isUnit x).unit_spec
    change (u.overR R).factor x * (↑(w⁻¹) : R) = 1
    calc
      _ = (w : R) * (↑(w⁻¹) : R) := congrArg (fun a : R => a * (↑(w⁻¹) : R)) hw.symm
      _ = 1 := by simp
  · apply Fn.ext
    intro R x
    let w : Rˣ := ((u.overR R).factor_isUnit x).unit
    have hw : (w : R) = (u.overR R).factor x := ((u.overR R).factor_isUnit x).unit_spec
    change (↑(w⁻¹) : R) * (u.overR R).factor x = 1
    calc
      _ = (↑(w⁻¹) : R) * (w : R) := congrArg (fun a : R => (↑(w⁻¹) : R) * a) hw.symm
      _ = 1 := by simp
theorem rot_rigid_mult_R506 {E : Curve} {A : Type} [CommRing A] (u : Rot E A) :
    (E.theta A - (E.theta A).pull u.hom).Rigid (E.origin A) u.mult := by
  refine ⟨?_,rot_mult_unit_R506 u,?_⟩
  · intro S t
    let a := Proj.gridFactor t.grid t.x
    let b := Proj.gridFactor t.grid (fun i => u.hom (t.x i))
    have h : t.tgt u.mult * a = b * t.src u.mult := (u.grid t.grid t.x).2
    rw [sub_eq_add_neg, Line.add_act, Line.neg_act]
    change _ = ((a⁻¹ * (b⁻¹)⁻¹ : Sˣ) : S) * _
    rw [inv_inv, Units.val_mul, mul_assoc, ← h, mul_left_comm, Units.inv_mul, mul_one]
  · apply Fn.ext
    intro R x
    change (u.overR R).factor (0 : E.Proj R) = 1
    simp [Rot.factor]
theorem rot_pic_theta_R506 {E : Curve} {A : Type} [CommRing A] (u : Rot E A) :
    u.hom.pic (E.theta A).pic = (E.theta A).pic := by
  have h := (Line.ready_sub.mp (rot_rigid_mult_R506 u).ready).2
  rw [Line.pic_pull] at h
  exact h
end
end Dot3Private
