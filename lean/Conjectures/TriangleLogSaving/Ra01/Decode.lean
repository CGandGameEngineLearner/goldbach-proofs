import Conjectures.TriangleLogSaving.Ra01.Digits

namespace RAOne.Table
open Finset

structure Coefs (α : Type) where
  a : α
  b : α
  c : α

variable {α : Type}

noncomputable def Coefs.eval (f : Coefs ℝ) (u v : ℕ) := f.a + f.b * u + f.c * v
noncomputable def Coefs.weight (f : Coefs ℝ) (k N x y : ℕ) :=
  f.a * digit N (slot k x y 0) + f.b * digit N (slot k x y 1) + f.c * digit N (slot k x y 2)
noncomputable def decode (k m N : ℕ) (f : ℕ → ℕ → Coefs ℝ) :=
  ∑ x ∈ range (m+1), ∑ y ∈ range (k+1), (f x y).weight k N x y

lemma decode_eq (s : Finset α) (x y c d : α → ℕ) (k m : ℕ)
    (hx : ∀ i ∈ s, x i ≤ m) (hy : ∀ i ∈ s, y i ≤ k) (hc : (∑ i ∈ s, (1+c i+d i)) < base)
    {N : ℕ} (he : N = ∑ i ∈ s, (1+base*c i+base^2*d i) * word ((k+1)*x i + y i))
    (f : ℕ → ℕ → Coefs ℝ) :
    decode k m N f = ∑ i ∈ s, (f (x i) (y i)).eval (c i) (d i) := by
  let r := fun v z i => if x i = v ∧ y i = z then (f v z).eval (c i) (d i) else 0
  have hr (v z) (hz : z ∈ range (k+1)) : (f v z).weight k N v z = ∑ i ∈ s, r v z i := by
    have h (b) := digit_triple s x y c d k hy hc he v z (Nat.le_of_lt_succ (mem_range.mp hz)) (b:=b)
    rw [Coefs.weight, h 0 (by decide), h 1 (by decide), h 2 (by decide)]
    simp only [Nat.cast_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : x i = v ∧ y i = z <;> simp [r,hi,triple,Coefs.eval]
  have hh (v) : ∑ z ∈ range (k+1), (f v z).weight k N v z =
      ∑ i ∈ s, if x i = v then (f v (y i)).eval (c i) (d i) else 0 := by
    rw [sum_congr rfl (hr v), sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_eq_single_of_mem (y i) (mem_range.mpr (Nat.lt_succ_of_le (hy i hi)))]
    · simp [r]
    · intro b _ hb
      simp [r, Ne.symm hb]
  unfold decode
  simp_rw [hh]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem (x i) (mem_range.mpr (Nat.lt_succ_of_le (hx i hi)))]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]

end RAOne.Table
