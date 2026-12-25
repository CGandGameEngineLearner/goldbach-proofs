import Conjectures.TriangleLogSaving.Ob02.NxFrozen
import Conjectures.TriangleLogSaving.Ob02.Collide
import Conjectures.TriangleLogSaving.Ob02.AllPivots
import Conjectures.TriangleLogSaving.Ob02.Vanish
import Conjectures.TriangleLogSaving.Ob02.Branches
namespace OBTwo
open Finset
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def rawR (i : ℕ) := D.filter fun x => ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def RawAgree (w v : ℕ → ℝ) := ∀ i ∈ I, lin (rawR i) w ^ 2 = lin (rawR i) v ^ 2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def RawSep (p : ℕ → ℝ) (S : Finset ℕ) := ∀ w v, pos w → pos v →
  RawAgree p w → RawAgree p v → (lin S w)^2 = (lin S v)^2 → eqD w v
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
lemma agr (w v : ℕ → ℝ) : RawAgree w v ↔ agree w v := by
  unfold RawAgree agree
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [show rawR i = R i from frozen hi]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
lemma join {w v : ℕ → ℝ} (h : agree w v) (c : (lin C w)^2 = (lin C v)^2)
    (e : (lin E w)^2 = (lin E v)^2) : ∀ i ∈ J, (lin (U i) w)^2 = (lin (U i) v)^2 := by
  intro i hi
  have le : i < 177 := mem_range.mp hi
  unfold U
  split
  · exact c
  split
  · exact e
  exact h i (mem_range.mpr (by omega : i < 175))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
lemma finished :
    (∀ w v, pos w → pos v → RawAgree w v → (lin C w)^2 = (lin C v)^2 →
      (lin E w)^2 = (lin E v)^2 → eqD w v) ∧
    (∃ p, pos p ∧ ¬RawSep p C ∧ ¬RawSep p E) := by
  constructor
  · intro w v pw pv h c e
    exact injective _ _ (vanish allBranches pw pv (join ((agr w v).mp h) c e))
  · unfold RawSep
    simp only [agr]
    exact collision
end OBTwo
