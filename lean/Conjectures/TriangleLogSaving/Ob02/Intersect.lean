import Conjectures.TriangleLogSaving.Ob02.Neighbors
import Conjectures.TriangleLogSaving.Ob02.Scalar
namespace OBTwo
open Finset
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma nested {i j : ℕ} {w : ℕ → ℝ} (hj : j ∈ J) (sub : U i ⊂ U j) (pw : pos w) :
    lin (U j) w < lin (U i) w := by
  rw [linear (subU hj),linear (sub.1.trans (subU hj))]
  have p : 0 < ∑ x ∈ U j \ U i, w x := by
    exact sum_pos (fun x hx => pw x (subU hj (mem_sdiff.mp hx).1)) (sdiff_nonempty.mpr sub.2)
  rw [sum_sdiff_eq_sub sub.1] at p
  linarith only [p]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma apart {i j : ℕ} {w : ℕ → ℝ} (hi : i ∈ J) (hj : j ∈ J) (pw : pos w)
    (h : Disjoint (U i) (U j)) : 0 < lin (U i) w + lin (U j) w := by
  have c : (U i ∪ U j).card < D.card := by
    have a : (U i).card < 86 := small ⟨i,mem_range.mp hi⟩
    have b : (U j).card < 86 := small ⟨j,mem_range.mp hj⟩
    have t := card_union_le (U i) (U j)
    have u : D.card = 171 := card_range _
    omega
  have u := union_subset (subU hi) (subU hj)
  have p : 0 < ∑ x ∈ D \ (U i ∪ U j), w x :=
    sum_pos (fun x hx => pw x (mem_sdiff.mp hx).1) (sdiff_nonempty.mpr (fun h => (not_le.mpr c) (card_le_card h)))
  rw [sum_sdiff_eq_sub u,sum_union h] at p
  rw [linear (subU hi),linear (subU hj)]
  linarith only [p]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def diff (w v : ℕ → ℝ) (i : ℕ) := lin (U i) w - lin (U i) v
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def support (w v : ℕ → ℝ) := J.filter (fun i => diff w v i ≠ 0)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def link (T : Finset ℕ) := ∀ i ∈ T, ∀ j ∈ T, i < j → j ∈ neighbors i
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma geometry {w v : ℕ → ℝ} (pw : pos w) (pv : pos v)
    (a : ∀ i ∈ J, (lin (U i) w)^2 = (lin (U i) v)^2) : link (support w v) := by
  have z : ∀ i ∈ support w v, lin (U i) w + lin (U i) v = 0 := by
    intro i hi
    obtain ⟨u,ne⟩ := mem_filter.mp hi
    exact (mul_eq_zero.mp (show diff w v i * (lin (U i) w + lin (U i) v) = 0 by
      rw [diff,mul_comm,←sq_sub_sq,a i u,sub_self])).resolve_left ne
  intro i hi j hj ij
  have zi := z i hi
  have zj := z j hj
  have ii := (mem_filter.mp hi).1
  have jj := (mem_filter.mp hj).1
  have meet : ¬Disjoint (U i) (U j) := by
    intro h
    linarith only [zi,zj,apart ii jj pw h,apart ii jj pv h]
  obtain ⟨x,xi,xj⟩ := not_disjoint_iff.mp meet
  rcases table ⟨i,mem_range.mp ii⟩ x xi j (incident ⟨j,mem_range.mp jj⟩ x xj) ij with h|h|h
  · exact h
  · linarith only [zi,zj,nested jj h pw,nested jj h pv]
  · linarith only [zi,zj,nested ii h pw,nested ii h pv]
end OBTwo
