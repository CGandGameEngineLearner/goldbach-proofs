import Conjectures.TriangleLogSaving.Gv01.Review

namespace GV01
open Finset

theorem pack_head (n z : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1)
    (h : ∀ i < n, z.testBit i = true ↔ f i = 1) :
    packOf n f = packOf n (fun i => if z.testBit i then 1 else 0) := by
  apply sum_congr rfl
  intro i hi
  have ht := h i (mem_range.mp hi)
  have hu := hf i
  by_cases hb : z.testBit i = true
  · simp only [ite_eq_left hb,ht.mp hb]
  · have hn : f i ≠ 1 := fun eq => hb (ht.mpr eq)
    have he : f i = 0 := by omega
    simp only [ite_eq_right hb,he]

theorem readyX {x : ℕ → ℕ} (hx : ∀ i, x i ≤ 1)
    (hX : ∀ i < 62, (347893405697 : ℕ).testBit i = true ↔ x i = 1) :
    packOf 62 x = hX16 := by
  rw [pack_head 62 347893405697 x hx hX]
  decide +kernel

theorem readyY {y : ℕ → ℕ} (hy : ∀ i, y i ≤ 1)
    (hY : ∀ i < 62, (587754944350650881 : ℕ).testBit i = true ↔ y i = 1) :
    packOf 62 y = hY16 := by
  rw [pack_head 62 587754944350650881 y hy hY]
  decide +kernel

end GV01
