import Conjectures.Bsd.ClosureDotPort03.DOT3_R507_PointwiseSquare
/-! Exact actual grid Kummer matrix section membership from original EC/Ell/Square.lean 122170d7079571c5bd44b72920d0c3481165a918 L144–171. No smoothness or global Green assumption. NEED-PC1. -/
noncomputable section
namespace Conjectures.Bsd.SeedEcTower.Curve
namespace Kum
private theorem pi_pair_R510 {ι : Type} {A : ι → Type}
    (K : ∀ i, Kum (A i)) (j : Bool) :
    (Kum.pi K).pair j = fun i => (K i).pair j := by
  cases j <;> rfl
end Kum

open CategoryTheory AG AG.Space
variable {E : Curve} {A : Type} [CommRing A] {Y : Space A}

def kumMatrixR510 (p q : Y ⟶ E.X A) (i j : Bool) : Y.Fn :=
  fun _ y => ((p y).col (q y) j).pair i

@[simp] theorem kumMatrix_apply_R510 (p q : Y ⟶ E.X A) (i j) {R : LR A} (y : Y R) :
    kumMatrixR510 p q i j y = ((p y).col (q y) j).pair i := rfl

theorem kumMatrix_mem_R510 (p q : Y ⟶ E.X A) (i j) :
    kumMatrixR510 p q i j ∈
      (4 • (E.theta A).pull p + 4 • (E.theta A).pull q).sects := by
  rw [Line.mem_sects_grid]
  intro ι R S g y
  let P := fun k => p (y k)
  let Q := fun k => q (y k)
  rw [kumMatrix_apply_R510, p.natural, q.natural, Line.add_act, Line.nsmul_act, Line.nsmul_act]
  have e := congrArg (fun K => K.pair i) (Proj.grid_col g P Q j)
  rw [Kum.map_pair, Kum.scale_pair] at e
  have he : (Kum.pi fun k => (P k).col (Q k) j).pair i =
      fun k => kumMatrixR510 p q i j (y k) :=
    funext fun k => congrFun (Kum.pi_pair_R510 (fun k => (P k).col (Q k) j) i) k
  rw [← he, e]
  change ((Proj.grid g P).col (Proj.grid g Q) j).pair i =
    (((Proj.gridFactor g P)⁻¹ ^ 4 * (Proj.gridFactor g Q)⁻¹ ^ 4 : Sˣ) : S) * _
  rw [mul_left_comm, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, inv_pow, inv_pow, ← mul_inv, Units.inv_mul, mul_one]
end Conjectures.Bsd.SeedEcTower.Curve
