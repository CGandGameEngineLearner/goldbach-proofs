import Conjectures.TriangleLogSaving.Oj02.Algorithm
import Conjectures.TriangleLogSaving.Oj02.Split
namespace OJ.Alg
open Finset Cover
open scoped Classical
noncomputable section

theorem fits_iff (m v : ℕ) : fits m v = true ↔ bitsView m ⊆ bitsView v := by
  rw [fits,beq_iff_eq]
  constructor
  · intro eq x hx
    obtain ⟨hd,hm⟩ := mem_filter.mp hx
    have h := congrArg (fun u : ℕ => u.testBit x) eq
    simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one, decide_eq_true (mem_range.mp hd),hm,
      Bool.true_and] at h
    exact mem_filter.mpr ⟨hd,h⟩
  · intro h
    apply Nat.eq_of_testBit_eq
    intro x
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hx : x < 171
    · by_cases he : m.testBit x = true
      · have hv := (mem_filter.mp (h (mem_filter.mpr ⟨mem_range.mpr hx,he⟩))).2
        simp [he,hx,hv]
      · simp [he]
    · simp [hx]

theorem xor_eq (m v : ℕ) (hs : bitsView m ⊆ bitsView v) :
    bitsView (v ^^^ m) = bitsView v \ bitsView m := by
  ext x
  by_cases hx : x ∈ D
  · by_cases h : m.testBit x = true
    · have hv := (mem_filter.mp (hs (mem_filter.mpr ⟨hx,h⟩))).2
      simp [bitsView,hx,Nat.testBit_xor,h,hv]
    · simp [bitsView,hx,Nat.testBit_xor,h]
  · simp [bitsView,hx]

theorem normalize_eq (f : ℕ → ℕ) (v : ℕ) : normalize f v = f v := by
  cases v <;> rfl

theorem walk_sum (f : ℕ → ℕ) (v : ℕ) (ms : List ℕ) :
    walk f v ms =
      (ms.map fun m => if fits m v then f (v ^^^ m) else 0).sum := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [walk,normalize_eq,List.map_cons,List.sum_cons,ih]

theorem walk_eq (f : ℕ → ℕ) (v : ℕ) (ms : List ℕ) (hnd : (ms.map bitsView).Nodup)
    (F : Finset ℕ → ℕ)
    (h : ∀ m ∈ ms, bitsView m ⊆ bitsView v → F (bitsView v \ bitsView m) = f (v ^^^ m)) :
    (∑ t ∈ (ms.map bitsView).toFinset, if t ⊆ bitsView v then F (bitsView v \ t) else 0) = walk f v ms := by
  rw [List.sum_toFinset _ hnd, List.map_map,walk_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  simp only [Function.comp_apply, fits_iff]
  split
  · next hs => exact h m hm hs
  · rfl

set_option maxRecDepth 4096 in
theorem order_eq : order.toFinset = X := by decide +kernel
set_option maxRecDepth 4096 in
theorem xMask_eq : bitsView xMask = X := by decide +kernel

theorem pivot_in {v : ℕ} (hx : bitsView v ⊆ X) (hn : (bitsView v).Nonempty) :
    pivot v ∈ bitsView v := by
  unfold pivot
  obtain ⟨x,hx'⟩ := hn
  have xord : x ∈ order := List.mem_toFinset.mp (order_eq.symm ▸ hx hx')
  cases he : order.find? (fun z => v.testBit z) with
  | none =>
    have hf := List.find?_eq_none.mp he x xord
    simp [(mem_filter.mp hx').2] at hf
  | some y =>
    have h1 := List.mem_of_find?_eq_some he
    have h2 := List.find?_some he
    have hy : y ∈ X := order_eq ▸ List.mem_toFinset.mpr h1
    have hD : X ⊆ D := by decide +kernel
    exact mem_filter.mpr ⟨hD hy, h2⟩
end
end OJ.Alg
