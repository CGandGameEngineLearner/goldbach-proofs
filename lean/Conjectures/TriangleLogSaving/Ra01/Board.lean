import Conjectures.TriangleLogSaving.Ra01.Groups
import Conjectures.TriangleLogSaving.Ra01.Hist

/-! A rectangular incidence matrix with two copies of each row. -/
namespace RAOne.LB
noncomputable section
open Finset Table
variable {k m s : ℕ} (u : Ports k s ≃ Fin m)
  (E : Fin k → Fin m → Bool)

def activeDeg (i : Fin k) := ∑ j, bit (E i j)
def colDeg (j : Fin m) := ∑ i, bit (E i j)
def shared (j l : Fin m) := ∑ i, bit (E i j) * bit (E i l)

def board := onRows u E (fun _ => true)

lemma shared_same (j : Fin m) : shared E j j = colDeg E j := by
  refine sum_congr rfl fun i _ => ?_
  cases E i j <;> simp [bit]

lemma degree_le (i : Fin k) : activeDeg E i ≤ m :=
  (sum_le_sum (g := fun _ => (1:ℕ)) (fun j _ => by unfold bit; split <;> simp)).trans_eq
    (by simp)
lemma col_le (j : Fin m) : colDeg E j ≤ k :=
  (sum_le_sum (g := fun _ => (1:ℕ)) (fun i _ => by unfold bit; split <;> simp)).trans_eq
    (by simp)
lemma degree_col : ∑ i, activeDeg E i = ∑ j, colDeg E j := sum_comm

lemma width_left (i : Fin k) : width (board u E) (left u i) = activeDeg E i := by
  simp [width,board,onRows,left,activeDeg,bit]
lemma width_right (i : Fin k) : width (board u E) (right u i) = activeDeg E i := by
  simp [width,board,onRows,right,activeDeg,bit]

namespace Rule
variable (R : Rule ℝ k m s)

def scale := onRows u (fun _ => (1:ℝ)) R.p
def scaled := onRows u (fun i j => (bit (E i j):ℝ)) (fun _ => R.p)
def normalized (i j : Fin m) := R.scaled u E i j / R.mass (colDeg E j)
def adjust := onRows u (fun i => R.shift (activeDeg E i)) R.dummy

lemma scale_eq (i j : Fin m) :
    R.scaled u E i j = R.scale u i * weights (board u E) i j := by
  obtain ⟨a,rfl⟩ := u.surjective i
  rcases a with b | (b | b) <;> simp [scaled,scale,weights,board,onRows,bit]

lemma scale_range (hp : 0 < R.p) (hp' : R.p ≤ 1) :
    ∀ i, 0 < R.scale u i ∧ R.scale u i ≤ 1 := by
  apply by_row u <;> intro i <;> simp [scale,onRows,left,right,free,hp,hp']

lemma sum_log_scale : (∑ i, Real.log (R.scale u i)) = s*Real.log R.p := by
  rw [sum_rows u]
  simp [scale,onRows,left,right,free]

lemma mass_eq (j : Fin m) : (∑ i, R.scaled u E i j) = R.T (colDeg E) j := by
  rw [T,mass,colDeg,Nat.cast_sum]
  exact sum_copy u _ _ _ (by simp [left,scaled,onRows]) (by simp [right,scaled,onRows])
    (by simp [free,scaled,onRows])

lemma dot_eq (j l : Fin m) : dotCol (R.scaled u E) j l = R.prod (shared E j l) := by
  rw [prod,shared,Nat.cast_sum]
  refine sum_copy u _ _ _ ?_ ?_ ?_ <;>
    simp [left,right,free,scaled,onRows,sq]

lemma cov_eq : cov (R.scaled u E) (R.T (colDeg E)) = R.grams (colDeg E) (shared E) := by
  funext j l
  rw [cov, dot_eq, Fintype.card_fin]
  rfl

lemma scaled_deg (i : Fin k) :
    rowsum (R.scaled u E) (left u i) = activeDeg E i ∧
    rowsum (R.scaled u E) (right u i) = activeDeg E i := by
  simp [rowsum,scaled,onRows,left,right,activeDeg]

lemma free_deg (i : Fin s) : rowsum (R.scaled u E) (free u i) = m*R.p := by
  simp [rowsum,scaled,onRows,free]

end Rule
end
end RAOne.LB
