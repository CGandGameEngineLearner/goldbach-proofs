import Conjectures.TriangleLogSaving.Oz02.Model

namespace OZFinite
open Finset

def value (a x : ℕ) : ℤ := (((a >>> (32*x)) % 4294967296 : ℕ) : ℤ)

def signedSum (a i : ℕ) : ℤ :=
  ouAcc (fun x => if (ouRM i).testBit x then -value a x else value a x) 171

def collision (s : Bool) (h e x a b : ℕ) : Bool :=
  decide ((s = true ∨ e = 187) ∧ x < 171 ∧ value a x ≠ value b x) &&
   ((List.range 171).all fun y => decide (0 < value a y ∧ 0 < value b y)) &&
   ((List.range 187).all fun r => decide (included h r = true → r ≠ e →
     (signedSum a r)^2 = (signedSum b r)^2))

noncomputable def weight (a x : ℕ) : ℝ := (value a x : ℝ)

private theorem accumulate (f : ℕ → ℤ) (n : ℕ) :
    ouAcc f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [ouAcc]
  | succ n ih => rw [ouAcc, ih, sum_range_succ]

private theorem read_weight (a i : ℕ) :
    ouLin (ouRow i) (weight a) = (signedSum a i : ℝ) := by
  unfold ouLin signedSum
  rw [accumulate, Int.cast_sum]
  refine sum_congr rfl fun x hx => ?_
  simp only [ouRow, mem_filter, hx, true_and, weight]
  split <;> simp

theorem collision_sound (s : Bool) (m e x a b : ℕ) (hc : collision s m e x a b = true) :
    ¬ Valid s m := by
  simp only [collision, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨he,hx,hne⟩,hp⟩,hl⟩ := hc
  intro h
  have hp1 (y : ℕ) (hy : y ∈ range 171) : 0 < weight a y := by
    unfold weight
    exact_mod_cast (hp y (mem_range.mp hy)).1
  have hp2 (y : ℕ) (hy : y ∈ range 171) : 0 < weight b y := by
    unfold weight
    exact_mod_cast (hp y (mem_range.mp hy)).2
  have hm (r : ℕ) (hr : r < 187) (hi : included m r = true) (hre : r ≠ e) :
      (ouLin (ouRow r) (weight a))^2 = (ouLin (ouRow r) (weight b))^2 := by
    rw [read_weight, read_weight]
    exact_mod_cast hl r hr hi hre
  have hass := h e he (weight a) (weight b) hp1 hp2 hm x (mem_range.mpr hx)
  unfold weight at hass
  exact hne (by exact_mod_cast hass)

end OZFinite
