import Mathlib
import Conjectures.Cuts.Refute96e5dee258bcd2d6b950feb2.Relation
import Conjectures.Cuts.Refute96e5dee258bcd2d6b950feb2.Third

/- ShapeD -/

namespace Reed
open Finset
namespace FrameShape

def sized (b i : ℕ) : Bool := decide (2 ≤ mark b i ∧ mark b i ≤ 6)
def star (b i j x : ℕ) : Bool := (code b i &&& code b j == 2 ^ x)

def test (b : ℕ) (f : Frame) : Bool :=
  decide (f.i < 175 ∧ f.j < 175 ∧ f.k < 175) &&
    (!decide (f.x < 171) ||
      (star b f.i f.j f.x && star b f.i f.k f.x && star b f.j f.k f.x &&
        sized b f.i && sized b f.j && sized b f.k))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem board0 : (frames 0).all (test 0) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem board1 : (frames 1).all (test 1) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem board2 : (frames 2).all (test 2) = true := by decide +kernel

theorem meet {b i j x : ℕ} (hb : b < 3) (hi : i ∈ I) (hj : j ∈ I) (hx : x < 171)
    (e : star b i j x = true) : row b i ∩ row b j = {x} := by
  have eq : code b i &&& code b j = 2 ^ x := beq_iff_eq.mp e
  rw [actual b hb i hi, actual b hb j hj]
  ext y
  have iff : (code b i).testBit y = true ∧ (code b j).testBit y = true ↔ y = x := by
    rw [← Bool.and_eq_true, ← Nat.testBit_and, eq, Nat.testBit_two_pow, decide_eq_true_eq,
      (eq_comm : x = y ↔ y = x)]
  rw [mem_inter, mem_cells, mem_cells, mem_singleton]
  constructor
  · exact fun h => iff.mp ⟨h.1.2,h.2.2⟩
  · intro h
    have m : y ∈ D := h.symm ▸ (show x ∈ D from mem_range.mpr hx)
    exact ⟨⟨m,(iff.mpr h).1⟩,⟨m,(iff.mpr h).2⟩⟩

theorem bound {b i : ℕ} (hb : b < 3) (hi : i ∈ I) (s : sized b i = true) :
    2 ≤ (row b i).card ∧ (row b i).card ≤ 6 := by
  rw [← (spot_ok b hb i hi).2.2]
  exact of_decide_eq_true s

end FrameShape

theorem shapeD {b : ℕ} (hb : b < 3) {f : Frame} (hf : f ∈ frames b) :
    (f.i ∈ I ∧ f.j ∈ I ∧ f.k ∈ I) ∧
    (f.x < 171 → (row b f.i ∩ row b f.j = {f.x}) ∧
      (row b f.i ∩ row b f.k = {f.x}) ∧ (row b f.j ∩ row b f.k = {f.x}) ∧
      (2 ≤ (row b f.i).card ∧ (row b f.i).card ≤ 6) ∧
      (2 ≤ (row b f.j).card ∧ (row b f.j).card ≤ 6) ∧
      (2 ≤ (row b f.k).card ∧ (row b f.k).card ≤ 6)) := by
  have h : (frames b).all (FrameShape.test b) = true := by
    interval_cases b
    · exact FrameShape.board0
    · exact FrameShape.board1
    · exact FrameShape.board2
  have e := List.all_eq_true.mp h f hf
  simp only [FrameShape.test, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at e
  have hi : f.i ∈ I := mem_range.mpr e.1.1
  have hj : f.j ∈ I := mem_range.mpr e.1.2.1
  have hk : f.k ∈ I := mem_range.mpr e.1.2.2
  refine ⟨⟨hi,hj,hk⟩, ?_⟩
  intro hx
  have r := e.2.resolve_left (by simp [hx])
  obtain ⟨⟨⟨⟨⟨a,b'⟩,c⟩,u⟩,v⟩,w⟩ := r
  exact ⟨FrameShape.meet hb hi hj hx a, FrameShape.meet hb hi hk hx b',
    FrameShape.meet hb hj hk hx c, FrameShape.bound hb hi u,
    FrameShape.bound hb hj v, FrameShape.bound hb hk w⟩
end Reed

/- DriftD -/

namespace Reed
open Finset

namespace DriftCheck

def tot (f : Frame) (l : List ℕ) := (l.map (valD f)).sum

def test (b : ℕ) (f : Frame) : Bool :=
  (tot f (List.range 171) == 171 * 262144) && decide (f.i < 175) &&
  (tot f (spots b f.i) != mark b f.i * 262144) &&
  (List.range 175).all fun i =>
    i == f.i || i == f.j || i == f.k || tot f (spots b i) == mark b i * 262144

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem board0 : (frames 0).all (test 0) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem board1 : (frames 1).all (test 1) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem board2 : (frames 2).all (test 2) = true := by decide +kernel

theorem fold {l : List ℕ} (nd : l.Nodup) (f : Frame) :
    ∑ x ∈ l.toFinset, drift f x = (tot f l : ℝ) - (l.length : ℝ) * 262144 := by
  unfold tot
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons, sum_insert (mt List.mem_toFinset.mp hx), ih hl]
    simp only [drift, List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_one]
    ring

theorem signed {C : Finset ℕ} (hc : C ⊆ D) (w : ℕ → ℝ) :
    lin C w = (∑ x ∈ D, w x) - 2 * ∑ x ∈ C, w x := by
  have h : D.filter (fun x => x ∈ C) = C := by
    ext x
    rw [mem_filter]
    exact ⟨And.right, fun hx => ⟨hc hx,hx⟩⟩
  have aux : (∑ x ∈ D, if x ∈ C then w x else 0) = ∑ x ∈ C, w x := by
    rw [← sum_filter, h]
  unfold lin
  rw [← aux, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro x hx
  split <;> ring

theorem ceq (a b : ℕ) : (a : ℝ) = (b : ℝ) * 262144 ↔ a = b * 262144 := by
  norm_cast

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem clean {b : ℕ} (hb : b < 3) {f : Frame} (pass : test b f = true) :
    (∑ x ∈ D, drift f x) = 0 ∧ homogeneous (row b) {f.i,f.j,f.k} (drift f) ∧
      lin (row b f.i) (drift f) ≠ 0 := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true] at pass
  obtain ⟨⟨⟨total,lt⟩,bad⟩,rest⟩ := pass
  have zero : (∑ x ∈ D, drift f x) = 0 := by
    rw [D, ← List.toFinset_range, fold List.nodup_range, total, List.length_range]
    norm_num
  have eq (i : ℕ) (hi : i ∈ I) :
      lin (row b i) (drift f) = 0 ↔ tot f (spots b i) = mark b i * 262144 := by
    obtain ⟨nd,v,_⟩ := spot_ok b hb i hi
    rw [signed (size_ok b hb i hi).1, zero, ← v, fold nd, zero_sub, neg_eq_zero,
      mul_eq_zero, or_iff_right (show (2 : ℝ) ≠ 0 by norm_num), sub_eq_zero]
    exact ceq (tot f (spots b i)) (mark b i)
  refine ⟨zero, ?_, mt (eq f.i (mem_range.mpr lt)).mp bad⟩
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have hs := rest i (mem_range.mp hi)
  simp only [mem_insert, mem_singleton] at hn
  apply (eq i hi).mpr
  exact hs.resolve_left (fun h => hn (or_assoc.mp h))

end DriftCheck

theorem drift_ok {b : ℕ} (hb : b < 3) {f : Frame} (hf : f ∈ frames b) :
    (∑ x ∈ D, drift f x) = 0 ∧ homogeneous (row b) {f.i,f.j,f.k} (drift f) ∧
      lin (row b f.i) (drift f) ≠ 0 := by
  have h : (frames b).all (DriftCheck.test b) = true := by
    interval_cases b
    · exact DriftCheck.board0
    · exact DriftCheck.board1
    · exact DriftCheck.board2
  exact DriftCheck.clean hb (List.all_eq_true.mp h f hf)

end Reed
