import Conjectures.Bsd.ClosureDotPort03.DOT3_R510_KummerMatrix
/-! Actual global square factor section from original EC/Ell/Square.lean 122170d7079571c5bd44b72920d0c3481165a918 L173–216. Explicit actual pointwise unit and Smooth; no Green. NEED-PC1. -/
noncomputable section
namespace Conjectures.Bsd.SeedEcTower.Curve
open CategoryTheory AG AG.Space
variable {E : Curve} {A : Type} [CommRing A] {Y : Space A}

private theorem factor_mem_R511 {L M : Line Y} {v : Y.Fn}
    (h : ∀ {R} (y : Y R), ∃ s ∈ L.sects, IsUnit (s y) ∧ v * s ∈ M.sects) :
    v ∈ (M-L).sects := by
  have e : M = (M-L)+L := (sub_add_cancel ..).symm
  intro R t
  obtain ⟨s,hs,hu,hv⟩ := h (Y.map t.grid t.x)
  rw [e] at hv
  change IsUnit (t.tgt s) at hu
  apply hu.mul_right_cancel
  rw [← map_mul, hv t, Line.add_act, map_mul, hs t, Units.val_mul, mul_mul_mul_comm]

private theorem pull_nsmul_R511 {X : Space A} (L : Line X) (f : Y ⟶ X) (n : ℕ) :
    (n • L).pull f = n • L.pull f := by
  change (Line.pullAdd f) (n • L) = n • (Line.pullAdd f) L
  exact map_nsmul (Line.pullAdd f) n L

variable [E.Smooth A]

def sqFactorR511 (p q : Y ⟶ E.X A) : Y.Fn :=
  fun _ y => (p y).sqFactor_R507 (q y)

@[simp] theorem sqFactor_apply_R511 (p q : Y ⟶ E.X A) {R : LR A} (y : Y R) :
    sqFactorR511 p q y = (p y).sqFactor_R507 (q y) := rfl

theorem sqFactor_isUnit_R511 (p q : Y ⟶ E.X A) : IsUnit (sqFactorR511 p q) := by
  let t : Y.Fn := fun _ y => ↑(((p y).sqFactor_R507 (q y))⁻¹)
  refine IsUnit.of_mul_eq_one t ?_
  apply Fn.ext _ _
  intro R y
  change (↑((p y).sqFactor_R507 (q y)) : R) *
    ↑(((p y).sqFactor_R507 (q y))⁻¹) = 1
  simpa using congrArg (fun u : Rˣ => (u : R)) (Units.mul_inv ((p y).sqFactor_R507 (q y)))

theorem sqFactor_mem_R511 (p q : Y ⟶ E.X A) :
    sqFactorR511 p q ∈
      (4 • (E.theta A).pull p + 4 • (E.theta A).pull q -
       (2 • (E.theta A).pull (p+q) + 2 • (E.theta A).pull (p-q))).sects := by
  apply factor_mem_R511
  intro R y
  obtain ⟨i,hi⟩ := ((p+q) y).kum_prim
  obtain ⟨j,hj⟩ := ((p-q) y).kum_prim
  rw [← pull_nsmul_R511, ← pull_nsmul_R511]
  refine ⟨_, Line.mul_mem
    (Line.comap_mem _ (p+q) (E.sk_mem_R506 A i))
    (Line.comap_mem _ (p-q) (E.sk_mem_R506 A j)), hi.mul hj, ?_⟩
  have e :
      sqFactorR511 p q * ((p+q).comap (E.skR506 A i) * (p-q).comap (E.skR506 A j)) =
        kumMatrixR510 p q i j :=
    Fn.ext _ _ fun x => ((p x).col_pair_R507 (q x) i j).symm
  rw [e]
  exact kumMatrix_mem_R510 ..

private theorem theta_pull_zero_R511 : (E.theta A).pull (0 : Y ⟶ E.X A) = 0 := by
  apply Line.ext
  intro S t
  have h : Proj.gridFactor (E := E) t.grid (fun _ => 0) = 1 :=
    Units.ext (grid_zero E A t.grid).2
  change (Proj.gridFactor (E := E) t.grid (fun _ => 0))⁻¹ = 1
  rw [h, inv_one]

theorem dupFactor_mem_R511 (p : Y ⟶ E.X A) :
    sqFactorR511 p p ∈
      (8 • (E.theta A).pull p - 2 • (E.theta A).pull (p+p)).sects := by
  rw [show (8:ℕ) = 4+4 from rfl, add_nsmul]
  simpa only [sub_self, theta_pull_zero_R511, smul_zero, add_zero] using sqFactor_mem_R511 p p
end Conjectures.Bsd.SeedEcTower.Curve
