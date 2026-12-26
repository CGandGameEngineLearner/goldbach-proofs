import Conjectures.Oeis.A153330Goal3.Strata.Strips

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

/-!
The potential at a point is the minimum future cost with a terminal rebate.
The increase when we give up the option of stopping now is charged to the point.
The terminal point of the segment has zero rebate.
-/
namespace Strata.Drift
open Strata.Grid Strata.Term Finset
variable {n k j x i : ℕ} {z v : ℚ}

def Above (x k : ℕ) : Prop :=
  ∀ i < k, M < shortcutOrbit x i ∧ shortcutOrbit x i % 3 ≠ 0

theorem Above.first (h : Above x (k+1)) : M < x ∧ x % 3 ≠ 0 := h 0 (by omega)

theorem Above.tail (h : Above x (k+1)) : Above (shortcutStep x) k := by
  intro i hi
  rw [← shortcutOrbit_succ]
  exact h _ (by omega)

theorem Above.drop (h : Above x k) (i : ℕ) : Above (shortcutOrbit x i) (k-i) := by
  intro j hj
  rw [← shortcutOrbit_add]
  exact h _ (by omega)

theorem Above.short (h : Above x k) (hj : j ≤ k) : Above x j :=
  fun i hi => h _ (by omega)

def rebate (x : ℕ) : ℚ := -(σ*C (x % 81)/x)

def score : ℕ → ℕ → ℚ
  | _, 0 => 0
  | x, k+1 => min (rebate x) (oddRecipTerm x + score (shortcutStep x) k)

def jump (x k : ℕ) : ℚ :=
  x * (oddRecipTerm x + score (shortcutStep x) k - score x (k+1))

def mass (x k i : ℕ) := jump (shortcutOrbit x i) (k-(i+1))

theorem score_nonpos (x k : ℕ) : score x k ≤ 0 := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rw [score]
    apply (min_le_left _ _).trans
    unfold rebate C σ
    exact neg_nonpos.mpr (by positivity)

theorem jump_ge (x k : ℕ) : 0 ≤ jump x k := by
  rw [jump,score]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (min_le_right _ _))

theorem jump_by (hp : 0 < jump x k) : score x (k+1) = rebate x := by
  rw [score]
  apply min_eq_left
  by_contra! h
  rw [jump,score,min_eq_right h.le,sub_self,mul_zero] at hp
  exact lt_irrefl _ hp

theorem jump_le (h : Above x (k+1)) : jump x k ≤ 22 := by
  by_cases hp : 0 < jump x k
  · have hn : (0:ℚ)<x := by exact_mod_cast (show 0<x by have := h.first.1; omega)
    have hh := (weight_bounds (unit_mod h.first.2)).2
    have he : (x:ℚ)*oddRecipTerm x ≤ 1 := by
      rw [oddRecipTerm]
      split <;> field_simp <;> norm_num
    have ht := mul_nonpos_of_nonneg_of_nonpos hn.le (score_nonpos (shortcutStep x) k)
    rw [jump,jump_by hp,rebate,mul_sub,mul_add,mul_neg,mul_div_cancel₀ _ hn.ne']
    unfold σ
    linarith
  · linarith

theorem mass_ge (x k i : ℕ) : 0 ≤ mass x k i := jump_ge ..

theorem mass_le (h : Above x k) (hi : i < k) : mass x k i ≤ 22 := by
  have ht := h.drop i
  rw [show k-i=k-(i+1)+1 by omega] at ht
  exact jump_le ht

theorem score_sum (h : Above x k) :
    ∑ i ∈ range k, mass x k i / shortcutOrbit x i = oddRecipPrefix x k - score x k := by
  induction k generalizing x with
  | zero => simp [score,oddRecipPrefix_zero]
  | succ k ih =>
    have hn : (0:ℚ)<x := by exact_mod_cast (show 0<x by have := h.first.1; omega)
    have he : ∀ j, mass x (k+1) (j+1) = mass (shortcutStep x) k j := by
      intro j
      rw [mass,mass,shortcutOrbit_succ,Nat.succ_sub_succ_eq_sub]
    rw [sum_range_succ']
    simp only [he,shortcutOrbit_succ]
    rw [ih h.tail,mass,shortcutOrbit_zero,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,
      jump,mul_div_cancel_left₀ _ hn.ne',oddRecipPrefix_shift]
    ring

theorem shift_charge (hx : M < x) (z : ℚ) :
    σ*push x z / shortcutStep x = σ*z/x + oddRecipTerm x := by
  have hy : 0 < shortcutStep x := by
    have : 1 < x := (show 1<M by decide).trans hx
    unfold shortcutStep
    split <;> omega
  have hx' : 0 < x := by omega
  rw [push,oddRecipTerm]
  split <;> unfold σ <;> field_simp <;> ring

theorem score_live (h : Above x (k+1)) (hz : 0 < score x (k+1)+σ*z/x) :
    Alive k x z := by
  induction k generalizing x z with
  | zero =>
    have hh := h.first
    have hx : (0:ℚ)<x := by exact_mod_cast (show 0 < x by omega)
    have he : score x 1 ≤ rebate x := min_le_left .. 
    rw [rebate] at he
    refine ⟨hh.1,hh.2,?_⟩
    apply lt_of_mul_lt_mul_left _ sigma_pos.le
    apply (div_lt_div_iff_of_pos_right hx).mp
    linarith
  | succ k ih =>
    have hh := h.first
    have hx : (0:ℚ)<x := by exact_mod_cast (show 0 < x by omega)
    rw [score] at hz
    have he := min_le_left (rebate x) (oddRecipTerm x + score (shortcutStep x) (k+1))
    have ht := min_le_right (rebate x) (oddRecipTerm x + score (shortcutStep x) (k+1))
    refine ⟨hh.1,hh.2,?_,ih h.tail ?_⟩
    · apply lt_of_mul_lt_mul_left _ sigma_pos.le
      apply (div_lt_div_iff_of_pos_right hx).mp
      unfold rebate at he hz
      linarith
    · rw [shift_charge hh.1]
      linarith

theorem score_mono (h : j ≤ k) (hp : 1 ≤ j) : score x k ≤ score x j := by
  induction j generalizing k x with
  | zero => omega
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [score,score]
      apply min_le_min le_rfl
      apply add_le_add_right
      by_cases he : j = 0
      · rw [he,score]; apply score_nonpos
      · exact ih (by omega) (by omega)

theorem after_jump (h : Above x (k+1)) (hj : j < k) (hp : 0 < jump x k)
    (hv : v < jump x k / σ) : Alive j (shortcutStep x) (push x (C (x % 81)-v)) := by
  apply score_live (h.tail.short hj)
  rw [shift_charge h.first.1]
  have hx : (0:ℚ) < x := by exact_mod_cast (show 0 < x by have := h.first.1; omega)
  rw [lt_div_iff₀ sigma_pos,jump,jump_by hp,rebate] at hv
  have hn : score (shortcutStep x) (j+1) ≥ score (shortcutStep x) k := by
    exact score_mono hj (by omega)
  have hv' : v*σ/x < oddRecipTerm x + score (shortcutStep x) k - -(σ*C (x % 81)/x) := by
    rw [div_lt_iff₀ hx,mul_comm _ (x:ℚ)]
    exact hv
  rw [mul_sub,sub_div]
  rw [mul_comm v] at hv'
  linarith

end Strata.Drift

namespace Strata.Drift
open Strata.Grid Strata.Term Finset
variable {k x j i : ℕ} {z : ℚ}

theorem positive_odd (h : Above x (k+1)) (hk : 0 < k)
    (hp : 0 < jump x k) : x % 2 = 1 := by
  by_contra! he
  have he' : x % 2 = 0 := by omega
  have hh := (after_jump h hk hp (show 0 < jump x k / σ from div_pos hp sigma_pos)).now.2.2
  rw [sub_zero,push_even h.first.1 he',step_even he'] at hh
  have hr : x/2 % 81 = 41*(x % 81) % 81 := (rho_mod 4 x he').symm
  have hu := unit_mod h.first.2
  have hc : (cents (x % 81):ℚ) ≤ 2*cents (41*(x % 81) % 81) := by
    exact_mod_cast (cents_spec hu.1 hu.2).2.2
  rw [hr,C,C] at hh
  linarith

def edgeLevel (x k : ℕ) := roof (x % 81) - 3*(jump x k/σ)/2

theorem jump_activates (h : Above x (k+1)) (hj : j < k) (hp : 0 < jump x k)
    (hz : edgeLevel x k < z) : Alive j (shortcutStep x) z := by
  let v := max 0 (2*(roof (x % 81)-z)/3)
  have hv : v < jump x k / σ := by
    unfold v
    apply max_lt (div_pos hp sigma_pos)
    unfold edgeLevel at hz
    linarith
  apply (after_jump h hj hp hv).mono
  have hu := weight_bounds (unit_mod h.first.2)
  have he : 0 ≤ v := le_max_left _ _
  have hs := positive_odd h (by omega) hp
  apply (push_odd h.first.1 hs (by linarith [hu.2])).trans
  have hm : 2*(roof (x % 81)-z)/3 ≤ v := le_max_right _ _
  unfold roof at hm
  linarith

theorem edge_lower (h : Above x (k+1)) (hj : j < k) (hp : 0 < jump x k) :
    2 ≤ edgeLevel x k := by
  by_contra! hz
  have hl := (jump_activates h hj hp hz).low
  norm_num at hl

noncomputable def bill (j x : ℕ) :=
  ∑ i ∈ strips, δ (x % 81) i * win j (shortcutStep x) (G (i+1))

theorem bill_ge (j x : ℕ) : 0 ≤ bill j x :=
  sum_nonneg fun i _ => mul_nonneg (δ_nonneg ..) (win_nonneg ..)

theorem small_bill (h : Above x (k+1)) (hj : j < k) (hp : 0 < jump x k)
    (hi : i ∈ strips) :
    max (layer (x % 81) (i+1)) (edgeLevel x k) - max (layer (x % 81) i) (edgeLevel x k) ≤
    δ (x % 81) i * win j (shortcutStep x) (G (i+1)) := by
  by_cases ha : edgeLevel x k < G (i+1)
  · rw [win_one (jump_activates h hj hp ha),mul_one]
    have hn := δ_nonneg (x % 81) i
    rw [width_eq _ _ hi] at hn ⊢
    have he := le_max_left (layer (x % 81) i) (edgeLevel x k)
    have hl := le_max_right (layer (x % 81) i) (edgeLevel x k)
    rw [sub_le_iff_le_add]
    apply max_le <;> linarith
  · apply le_trans _ (mul_nonneg (δ_nonneg ..) (win_nonneg ..))
    apply sub_nonpos.mpr
    exact max_le (le_trans (min_le_right _ _) ((le_of_not_gt ha).trans (le_max_right _ _)))
      (le_max_right _ _)

theorem jump_bill (h : Above x (k+1)) (hj : j < k) (hp : 0 < jump x k) :
    jump x k ≤ 2*σ/3 * bill j x := by
  have hu := unit_mod h.first.2
  let f := fun i => max (layer (x % 81) i) (edgeLevel x k)
  have hh : f 2048 - f 0 ≤ bill j x := by
    rw [← sum_range_sub f 2048]
    exact sum_le_sum fun i hi => small_bill h hj hp hi
  have hb : f 0 = edgeLevel x k := by
    unfold f; rw [layer_base hu,max_eq_right (edge_lower h hj hp)]
  have ht : roof (x % 81) ≤ f 2048 := by
    unfold f
    rw [layer_top hu]
    exact le_max_left _ _
  rw [hb] at hh
  unfold edgeLevel at hh
  have hr : 3*(jump x k/σ)/2 ≤ bill j x := by linarith
  have hn := mul_le_mul_of_nonneg_left hr sigma_pos.le
  rw [← mul_div_assoc, mul_left_comm, mul_div_cancel₀ _ sigma_pos.ne'] at hn
  linarith

end Strata.Drift

end A153330Goal3Proof
