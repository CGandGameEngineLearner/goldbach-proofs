import Conjectures.CenterManuscripts.GoelRationalQuotients.G15Dominant

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat
open Real
variable {A B C : ℕ} {x y : ℚ}

theorem Box.mono (hx : Box A x) (h : A ≤ B) : Box B x :=
  ⟨hx.1.trans h,hx.2.trans h⟩

theorem Box.height (hx : Box A x) : absLogHeight₁ x ≤ A := by
  have eq := absLogHeight₁_ratCast (K := ℚ) x
  rw [Rat.cast_id] at eq
  rw [eq]
  refine (Real.log_le_self (le_max_of_le_right (Nat.cast_nonneg _))).trans ?_
  exact max_le (by exact_mod_cast hx.1) (by exact_mod_cast hx.2)

theorem of_height (h : absLogHeight₁ x ≤ A) : Box (3^A) x := ratio_box h

theorem Box.mul (hx : Box A x) (hy : Box B y) : Box (3^(A+B)) (x*y) := by
  apply of_height
  rw [Nat.cast_add]
  exact (absLogHeight₁_mul_le _ _).trans (add_le_add hx.height hy.height)

theorem Box.div (hx : Box A x) (hy : Box B y) : Box (3^(A+B)) (x/y) := by
  apply of_height
  rw [Nat.cast_add]
  exact (absLogHeight₁_div_le _ _).trans (add_le_add hx.height hy.height)

theorem Box.inv (hx : Box A x) : Box (3^A) x⁻¹ :=
  of_height (by rw [absLogHeight₁_inv]; exact hx.height)

theorem Box.neg (hx : Box A x) : Box A (-x) := by simpa [Box] using hx

theorem box_zero (ha : 1 ≤ A) : Box A 0 := by simpa [Box] using ha
theorem box_one (ha : 1 ≤ A) : Box A 1 := by simpa [Box] using ha

theorem Box.rel (hx : Box A x) (hy : Box A y) (h : y ≠ 0) :
    |x| ≤ ((A*A : ℕ):ℚ) * |y| := by
  rw [Nat.cast_mul,mul_assoc]
  exact hx.abs_le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_abs_mul h hy.2))

theorem height_sum {ι : Type} (s : Finset ι) (f : ι → ℚ) {H : ℝ}
    (hf : ∀ i ∈ s, absLogHeight₁ (f i) ≤ H) :
    absLogHeight₁ (∑ i ∈ s, f i) ≤ s.card * (H + 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    refine (absLogHeight₁_add_le _ _).trans ?_
    have ha' := hf a (mem_insert_self ..)
    have hs := ih (fun i h ↦ hf i (mem_insert_of_mem h))
    linarith only [ha',hs,Real.log_le_self (by norm_num : (0:ℝ) ≤ 2)]

theorem box_sum {ι : Type} (s : Finset ι) (f : ι → ℚ)
    (hs : s.card ≤ C) (hf : ∀ i ∈ s, Box A (f i)) :
    Box (3^(C*(A+2))) (∑ i ∈ s, f i) := by
  apply of_height
  push_cast
  exact (height_sum s f (fun i hi ↦ (hf i hi).height)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity))

theorem absHeight_monomial (hx : Box A x) (hy : Box A y) (n : ℕ) :
    absLogHeight₁ (x * y^n) ≤ (A : ℝ) + n * A := by
  refine (absLogHeight₁_mul_le ..).trans (add_le_add hx.height ?_)
  rw [absLogHeight₁_pow]
  exact mul_le_mul_of_nonneg_left hy.height (Nat.cast_nonneg _)
end SparseRat
