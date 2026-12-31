import Conjectures.TriangleLogSaving.Gv01.Local
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace GV01
open Finset
namespace Tiny

def xx (i : ℕ) : ℕ := if (347893405697 : ℕ).testBit i then 1 else 0
def yy (i : ℕ) : ℕ := if (587754944350650881 : ℕ).testBit i then 1 else 0

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def coeff (f g : ℕ → ℕ) (k : ℕ) : ℕ := total (fun i => f i * g (k-i)) (k+1)

lemma coeff_eq (f g : ℕ → ℕ) (k : ℕ) :
    coeff f g k = ∑ j ∈ range (k+1), f j * g (k-j) := by
  have h (n : ℕ) : total (fun i => f i * g (k-i)) n = ∑ j ∈ range n, f j * g (k-j) := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [total,sum_range_succ,ih]
  exact h (k+1)

def aMax (d i : ℕ) : ℕ :=
  if i < d then xx i else if i = d then yy d
  else if d = 11 ∧ i = 20 ∨ i = 27 then 0 else 1

def bMax (d i : ℕ) : ℕ :=
  if i < d then yy i else if i = d then xx d
  else if d = 24 ∧ i = 36 ∨ i = 25 then 0 else 1

lemma vanish {a b : ℕ → ℕ} (h : ∀ k < 62,
    coeff xx yy k = ∑ j ∈ range (k+1), a j * b (k-j))
    (i j : ℕ) (hij : i+j < 62) (hz : coeff xx yy (i+j) = 0) : a i * b j = 0 := by
  have he := h (i+j) hij
  have hl := single_le_sum (f := fun s => a s * b (i+j-s))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (show i < i+j+1 by omega))
  rw [← he, hz, Nat.add_sub_cancel_left] at hl
  exact Nat.eq_zero_of_le_zero hl

end Tiny

open Tiny

theorem tiny_sound {x y a b : ℕ → ℕ} {d : ℕ}
    (hx : ∀ i, x i ≤ 1) (hy : ∀ i, y i ≤ 1)
    (ha : ∀ i, a i ≤ 1) (hb : ∀ i, b i ≤ 1)
    (hX : ∀ i < 62, (347893405697 : ℕ).testBit i = true ↔ x i = 1)
    (hY : ∀ i < 62, (587754944350650881 : ℕ).testBit i = true ↔ y i = 1)
    (hp : ∀ i < d, a i = x i ∧ b i = y i)
    (hdiff : a d ≠ x d ∨ b d ≠ y d)
    (hc : ∀ k < 1999986, (∑ j ∈ range (k+1), x j * y (k-j)) =
      ∑ j ∈ range (k+1), a j * b (k-j))
    (ht : d = 11 ∨ d = 24) : False := by
  have vx (i : ℕ) (hi : i < 62) : x i = xx i := by
    unfold xx
    simp only [hX i hi]
    have := hx i
    split <;> omega
  have vy (i : ℕ) (hi : i < 62) : y i = yy i := by
    unfold yy
    simp only [hY i hi]
    have := hy i
    split <;> omega
  have h (k : ℕ) (hk : k < 62) : coeff xx yy k =
      ∑ j ∈ range (k+1), a j * b (k-j) := by
    rw [coeff_eq, ← hc k (by omega)]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [vx j (by omega), vy (k-j) (by omega)]
  have hx0 : x 0 = 1 := (vx 0 (by decide)).trans (by decide)
  have hy0 : y 0 = 1 := (vy 0 (by decide)).trans (by decide)
  have h0 := local_conv (t := 0) hp (by omega) (hc (d+0) (by omega))
  rw [show 0+1 = (1:ℕ) by rfl, sum_range_one, sum_range_one] at h0
  simp [hx0, hy0] at h0
  have hsw : a d = yy d ∧ b d = xx d := by
    rw [← vx d (by omega), ← vy d (by omega)]
    have := ha d
    have := hb d
    have := hx d
    have := hy d
    omega
  have ha0 : a 0 = 1 := ((hp 0 (by omega)).1).trans hx0
  have hb0 : b 0 = 1 := ((hp 0 (by omega)).2).trans hy0
  have ua (i : ℕ) : a i ≤ aMax d i := by
    unfold aMax
    split
    · rw [(hp i (by omega)).1, vx i (by omega)]
    split
    · subst i
      exact hsw.1.le
    split
    · rename_i hh
      rcases hh with ⟨rfl,rfl⟩|rfl
      · have hb11 : b 11 = 1 := hsw.2.trans (by decide)
        have he := vanish h 20 11 (by decide) (by decide +kernel)
        rw [hb11,mul_one] at he
        exact he.le
      · have he := vanish h 27 0 (by decide) (by decide +kernel)
        rw [hb0,mul_one] at he
        exact he.le
    · exact ha i
  have ub (i : ℕ) : b i ≤ bMax d i := by
    unfold bMax
    split
    · rw [(hp i (by omega)).2, vy i (by omega)]
    split
    · subst i
      exact hsw.2.le
    split
    · rename_i hh
      rcases hh with ⟨rfl,rfl⟩|rfl
      · have ha12 : a 12 = 1 := ((hp 12 (by decide)).1).trans
          ((vx 12 (by decide)).trans (by decide))
        have he := vanish h 12 36 (by decide) (by decide +kernel)
        rw [ha12,one_mul] at he
        exact he.le
      · have he := vanish h 0 25 (by decide) (by decide +kernel)
        rw [ha0,one_mul] at he
        exact he.le
    · exact hb i
  have hle (k : ℕ) (hk : k < 62) : coeff xx yy k ≤ coeff (aMax d) (bMax d) k := by
    rw [h k hk, coeff_eq]
    exact sum_le_sum fun j _ => Nat.mul_le_mul (ua j) (ub _)
  rcases ht with rfl|rfl
  · exact (show ¬ coeff xx yy 20 ≤ coeff (aMax 11) (bMax 11) 20 by decide +kernel)
      (hle 20 (by decide))
  · exact (show ¬ coeff xx yy 36 ≤ coeff (aMax 24) (bMax 24) 36 by decide +kernel)
      (hle 36 (by decide))

end GV01
