import Conjectures.TriangleLogSaving.Pa03.Rows181
import Conjectures.TriangleLogSaving.Pa03.Rows182
import Conjectures.TriangleLogSaving.Pa03.Rows183

namespace PA3
open Finset
abbrev Signal := ℕ → ℝ
def readAt (x : Signal) (i : ℕ) := ouLin (ouRow i) x
def delta (x y : Signal) (i : ℕ) := readAt x i - readAt y i

theorem row_ok {j r : ℕ} (hj : valid j) (hr : r < 4) :
    K j r j = 0 ∧ ∀ x < 171, ouDot (K j r) x = 0 := by
  have all : (List.range 4).all (checked j) = true := by
    rcases hj with rfl|rfl|rfl
    · exact rows181
    · exact rows182
    · exact rows183
  simpa only [checked, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    using List.all_eq_true.mp all r (List.mem_range.mpr hr)

theorem orth {j : ℕ} (hj : valid j) (x y : Signal) (r : ℕ) (hr : r < 4) :
    ∑ i ∈ range 184, (K j r i : ℝ) * delta x y i = 0 := by
  have hd (i : ℕ) : delta x y i = ouLin (ouRow i) (fun u => x u - y u) :=
    (ouLin_sub _ _ _).symm
  simp_rw [hd]
  rw [ouDot_real]
  exact sum_eq_zero fun i hi => by
    rw [(row_ok hj hr).2 i (mem_range.mp hi), Int.cast_zero, zero_mul]

structure Support (j e : ℕ) (z : Signal) (t : Tri) : Prop where
  a : t.1 < t.2.1
  b : t.2.1 < t.2.2
  c : t.2.2 < 184
  er : e < 181
  hj : valid j
  other : e ≠ t.1 ∧ e ≠ t.2.1 ∧ e ≠ t.2.2
  away : j ≠ t.1 ∧ j ≠ t.2.1 ∧ j ≠ t.2.2
  nz : z e ≠ 0
  out : ∀ i < 184, i ≠ t.1 → i ≠ t.2.1 → i ≠ t.2.2 → i ≠ e → i ≠ j → z i = 0
  orthogonal : ∀ r < 4, ∑ i ∈ range 184, (K j r i : ℝ) * z i = 0

variable {j e a b c : ℕ} {z : Signal}

theorem Support.eqn (s : Support j e z (a,b,c)) {r : ℕ} (hr : r < 4) :
    (K j r a : ℝ)*z a + (K j r b : ℝ)*z b + (K j r c : ℝ)*z c +
      (K j r e : ℝ)*z e = 0 := by
  have hab : a < b := s.a
  have hbc : b < c := s.b
  have hc : c < 184 := s.c
  have he := s.er
  have hd : e ≠ a ∧ e ≠ b ∧ e ≠ c := s.other
  have hsub : ({a,b,c,e} : Finset ℕ) ⊆ range 184 := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    exact mem_range.mpr (by omega)
  have h : ∑ i ∈ ({a,b,c,e} : Finset ℕ), (K j r i : ℝ)*z i = 0 := by
    rw [sum_subset hsub]
    · exact s.orthogonal r hr
    · intro i hi ho
      by_cases h : i = j
      · rw [h, (row_ok s.hj hr).1, Int.cast_zero, zero_mul]
      simp only [mem_insert,mem_singleton,not_or] at ho
      rw [s.out i (mem_range.mp hi) ho.1 ho.2.1 ho.2.2.1 ho.2.2.2 h, mul_zero]
  rw [sum_insert (by simp; omega),sum_insert (by simp; omega),sum_insert (by simp; omega),
    sum_singleton, ← add_assoc, ← add_assoc] at h
  exact h

set_option maxHeartbeats 3000000 in
theorem Support.res (s : Support j e z (a,b,c)) : residual j (a,b,c) e = 0 := by
  have h : (residual j (a,b,c) e : ℝ) * z e = 0 := by
    simp only [residual,comb,det,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_mul]
    have h0 := s.eqn (by decide : 0 < 4)
    have h1 := s.eqn (by decide : 1 < 4)
    have h2 := s.eqn (by decide : 2 < 4)
    have h3 := s.eqn (by decide : 3 < 4)
    have aux := congrArg (fun x : ℝ => (det j 1 2 3 a b c : ℝ) * x) h0
    have aux1 := congrArg (fun x : ℝ => (det j 0 2 3 a b c : ℝ) * x) h1
    have aux2 := congrArg (fun x : ℝ => (det j 0 1 3 a b c : ℝ) * x) h2
    have aux3 := congrArg (fun x : ℝ => (det j 0 1 2 a b c : ℝ) * x) h3
    simp only [det,Int.cast_add,Int.cast_mul,Int.cast_sub] at aux aux1 aux2 aux3
    linear_combination aux - aux1 + aux2 - aux3
  exact_mod_cast (mul_eq_zero.mp h).resolve_right s.nz

set_option maxHeartbeats 2500000 in
theorem Support.numbers (s : Support j e z (a,b,c)) (i : ℕ) (hi : i < 184) (hne : i ≠ e) (hij : i ≠ j) :
    (scale j (a,b,c) : ℝ) * z i = (value j (a,b,c) e i : ℝ) * z e := by
  have h0 := s.eqn (by decide : 0 < 4)
  have h1 := s.eqn (by decide : 1 < 4)
  have h2 := s.eqn (by decide : 2 < 4)
  let A := fun r q : ℕ => (K j r q : ℝ)
  simp only [value,scale]
  split
  · subst i
    simp only [det,Int.cast_add,Int.cast_neg,Int.cast_sub,Int.cast_mul]
    linear_combination (A 1 b*A 2 c-A 1 c*A 2 b)*h0 +
      (A 2 b*A 0 c-A 2 c*A 0 b)*h1 + (A 0 b*A 1 c-A 0 c*A 1 b)*h2
  split
  · subst i
    simp only [det,Int.cast_add,Int.cast_neg,Int.cast_sub,Int.cast_mul]
    linear_combination (A 1 c*A 2 a-A 1 a*A 2 c)*h0 +
      (A 2 c*A 0 a-A 2 a*A 0 c)*h1 + (A 0 c*A 1 a-A 0 a*A 1 c)*h2
  split
  · subst i
    simp only [det,Int.cast_add,Int.cast_neg,Int.cast_sub,Int.cast_mul]
    linear_combination (A 1 a*A 2 b-A 1 b*A 2 a)*h0 +
      (A 2 a*A 0 b-A 2 b*A 0 a)*h1 + (A 0 a*A 1 b-A 0 b*A 1 a)*h2
  · rename_i h₁ h₂ h₃
    rw [s.out i hi h₁ h₂ h₃ hne hij, Int.cast_zero, zero_mul, mul_zero]

end PA3
