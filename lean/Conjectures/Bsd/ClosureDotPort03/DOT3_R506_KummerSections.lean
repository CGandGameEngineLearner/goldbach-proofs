import Conjectures.Bsd.ClosureExportTowerBridge.GeoB

/-! Private actual Kummer coordinate section source from EC/Ell/Space.lean
0dabb59e6f50f8b653c17ac5222c0bcf80a74ada. GeoA/B actual gridFactor and theta
definitions, no smooth or metric claim. NEED-PC1. -/
noncomputable section
namespace Conjectures.Bsd.SeedEcTower.Curve
open CategoryTheory AG AG.Space
variable (E : Curve) {A : Type} [CommRing A]
variable {R S : LR A}

@[simp] theorem sx_apply_R506 (P : E.X A R) : E.sx A P = P.x := rfl
@[simp] theorem sy_apply_R506 (P : E.X A R) : E.sy A P = P.y := rfl
@[simp] theorem sz_apply_R506 (P : E.X A R) : E.sz A P = P.z := rfl

theorem theta_act_R506 (t : (E.X A).Test S) :
    (E.theta A).act t = (Proj.gridFactor t.grid t.x)⁻¹ := rfl

private theorem mem_pow_theta_R506 (n : ℕ) (s : (E.X A).Fn)
    (h : ∀ {S} (t : (E.X A).Test S),
      t.src s = t.tgt s * (Proj.gridFactor t.grid t.x : S) ^ n) :
    s ∈ (n • E.theta A).sects := by
  intro S t
  rw [h, Line.nsmul_act, theta_act_R506, inv_pow, mul_left_comm,
    ← Units.val_pow_eq_pow_val, Units.inv_mul, mul_one]

variable (A)
theorem sx_mem_R506 : E.sx A ∈ (2 • E.theta A).sects :=
  E.mem_pow_theta_R506 _ _ fun t => congrArg Raw.x (Proj.grid_spec t.grid t.x)

theorem sy_mem_R506 : E.sy A ∈ (3 • E.theta A).sects :=
  E.mem_pow_theta_R506 _ _ fun t => congrArg Raw.y (Proj.grid_spec t.grid t.x)

theorem sz_mem_R506 : E.sz A ∈ (E.theta A).sects := by
  intro S t
  have h : t.src (E.sz A) = t.tgt (E.sz A) * (Proj.gridFactor t.grid t.x : S) :=
    congrArg Raw.z (Proj.grid_spec t.grid t.x)
  rw [h, theta_act_R506, mul_left_comm, Units.inv_mul, mul_one]

variable {E A}
def skR506 (E : Curve) (A : Type) [CommRing A] (i : Bool) : (E.X A).Fn :=
  fun _ P => P.kum.pair i

@[simp] theorem sk_apply_R506 (i) {R : LR A} (P : E.X A R) :
    E.skR506 A i P = P.kum.pair i := rfl

theorem sk_mem_R506 (E : Curve) (A : Type) [CommRing A] (i) :
    E.skR506 A i ∈ (2 • E.theta A).sects := by
  cases i
  · exact E.sx_mem_R506 A
  · exact Line.pow_mem (E.sz_mem_R506 A) 2

end Conjectures.Bsd.SeedEcTower.Curve
