import Conjectures.TriangleLogSaving.Ob02.RankSound
import Conjectures.TriangleLogSaving.Ob02.Parents
namespace OBTwo
open Finset OBPack
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma incidence (a : ℕ → ℝ) {i : ℕ} (hi : i ∈ O) :
    dot 171 (cell i) a = ∑ x ∈ band i, a x := by
  have e : D.filter (· ∈ band i) = band i := by
    ext x
    simp only [mem_filter,and_iff_right_of_imp (fun h => bsub hi h)]
  change (∑ x ∈ D, (cell i x : ℝ) * a x) = ∑ x ∈ band i, a x
  conv_rhs => rw [← e,sum_filter]
  exact sum_congr rfl (fun i _ => by unfold cell;split <;> simp)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma nullMap (w v : ℕ → ℝ) (h : ∀ i ∈ I, lin (R i) w = lin (R i) v) :
    ∀ i ∈ O, dot 171 (cell i) (fun x => w x - v x) = 0 := by
  have t := equalTotals w v h
  intro i hi
  rw [incidence _ hi, sum_sub_distrib]
  have u : i < 176 := mem_range.mp (mem_sdiff.mp hi).1
  unfold band
  split
  · exact sub_eq_zero.mpr t
  have e : i ∈ I := mem_range.mpr (by omega : i < 175)
  have f := h i e
  rw [linear (subR e),linear (subR e)] at f
  linarith only [f,t]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma unique (l : List Pivot) (good : okR l) (seq : sequenceOK l [] = true)
    (cover : ∀ x : Fin 171, x.val ∈ l.map Pivot.x)
    (w v : ℕ → ℝ) (h : ∀ i ∈ I, lin (R i) w = lin (R i) v) : eqD w v := by
  intro x hx
  have e := solve l [] good seq _ (nullMap w v h) (by simp) x (cover ⟨x,mem_range.mp hx⟩)
  exact sub_eq_zero.mp e
end OBTwo
