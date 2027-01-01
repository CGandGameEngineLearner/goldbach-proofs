import Bar146
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)



open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm


open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

open ResearchSupport.Defs.Ramanujan.C3.Specialization
variable (φ : RankOne →* GLPoints m ℂ)
local notation "d2" => Integration.diagonal
local notation "P1" => SplitPoints 1 ℂ
local notation "S1" => modes ℂ 1

theorem adj_diagonal (H : Square m) (hp : polynomialRoots φ)
    (h : φ (d2 Reynolds.rotation) ∈ isometries H) (z : ℂˣ) :
    adjointAt φ H (d2 z) := by
  have he := diagonal_reg φ hp
  have ha : Regular S1 (fun t : P1 => (φ (d2 (barT t 0))).valᴴ) :=
    fun i j => bar_regular (he j i)
  have eq (t : P1) :
      (φ (d2 (barT t 0))).valᴴ * H = H * (φ (d2 (t 0))).val := by
    apply Matrix.ext
    intro i j
    have hm := (S1).sub_mem ((product _ ha (constant _ H)) i j)
      ((product _ (constant _ H) he) i j)
    have hz := lattice_dense Reynolds.rotation rotation_injective hm
    refine sub_eq_zero.mp (congrFun (hz ?_) t)
    intro s
    have ph : Phase (lattice Reynolds.rotation s) := fun a => rotation_weight a s
    have hd : adjointAt φ H (d2 (barT (lattice Reynolds.rotation s) 0)) := by
      rw [bar_phase _ ph]
      change adjointAt φ H (d2 ((Reynolds.rotation ^ (s.toAdd 0))⁻¹))
      rw [← _root_.zpow_neg]
      refine rotated_adj φ _ _ (diag_lattice _) ?_
      rw [map_zpow,map_zpow]
      exact (isometries H).zpow_mem h _
    unfold adjointAt at hd
    rw [dagger_diag] at hd
    exact sub_eq_zero.mpr (congrArg (fun M : Square m => M i j) hd)
  let t : P1 := fun _ => z
  have hb : barT (barT t) = t := by ext; simp [barT]
  have hd := eq (barT t)
  unfold adjointAt
  change (φ (d2 (t 0))).valᴴ * H = H * (φ (dagger (d2 (t 0)))).val
  rw [hb] at hd
  have hx := congrArg dagger (dagger_diag t)
  rw [dagger_twice] at hx
  rw [hd,← hx]

#print axioms adj_diagonal
