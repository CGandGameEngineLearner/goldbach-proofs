import Mathlib

namespace GV.Grid

open Finset

variable {P : Type} [LinearOrder P]

/-- Add a small strictly increasing offset to the average rank.
The length between two points dominates the weight of voters
whose correctness values at the two points differ. -/
lemma rank_coordinates (S : Finset P) (L : Finset P → P → Bool) (M : ℕ)
    (h : ∀ U ⊆ S, ∃ r : P → ℝ, (∀ i ∈ S, 0 ≤ r i ∧ r i ≤ M) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → r i + (if L U i = L U j then 0 else 1) ≤ r j)
    (w : (↥S → ℝ) → Finset P → ℝ)
    (hc : ∀ U, Continuous fun a => w a U)
    (hn : ∀ a U, 0 ≤ w a U)
    (htot : ∀ a, (∑ U ∈ S.powerset, w a U) = 1) :
    ∃ t : (↥S → ℝ) → ↥S → ℝ,
      (∀ i, Continuous fun a => t a i) ∧
      (∀ a, Function.Injective (t a)) ∧
      (∀ a i, 0 ≤ t a i) ∧
      (∀ a i, t a i ≤ ((M+1 : ℕ) : ℝ)) ∧
      ∀ a i j, (∑ U ∈ S.powerset,
        w a U * (if L U i.val = L U j.val then 0 else 1)) ≤ |t a i - t a j| := by
  classical
  choose! r hbound hstep using h
  let d (i : ↥S) := ((S.filter (fun x => x < i.val)).card : ℝ) / ((S.card : ℝ) + 1)
  have den : 0 < (S.card : ℝ) + 1 := by positivity
  have hmono : StrictMono d := by
    intro i j hij
    apply div_lt_div_of_pos_right _ den
    apply Nat.cast_lt.mpr
    apply card_lt_card
    have hsub : S.filter (fun x => x < i.val) ⊆ S.filter (fun x => x < j.val) := by
      intro x hx
      obtain ⟨hxs, hxi⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxs, lt_trans hxi hij⟩
    exact (ssubset_iff_of_subset hsub).mpr ⟨i.val, mem_filter.mpr ⟨i.property, hij⟩,
      fun hi => (lt_irrefl i.val) (mem_filter.mp hi).2⟩
  let e (a : ↥S → ℝ) (i : ↥S) := ∑ U ∈ S.powerset, w a U * r U i.val
  let t (a : ↥S → ℝ) (i : ↥S) := d i + e a i
  let gap (a : ↥S → ℝ) (i j : ↥S) := ∑ U ∈ S.powerset,
    w a U * (if L U i.val = L U j.val then 0 else 1)
  have inc (a : ↥S → ℝ) (i j : ↥S) (hij : i < j) :
      t a i + gap a i j < t a j := by
    have hsum : e a i + gap a i j ≤ e a j := by
      unfold e gap
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro U hU
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (hstep U (mem_powerset.mp hU) _ i.property _ j.property hij) (hn a U)
    unfold t
    rw [add_assoc]
    exact add_lt_add_of_lt_of_le (hmono hij) hsum
  refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply Continuous.add continuous_const
    apply continuous_finsetSum
    intro U _
    exact (hc U).mul continuous_const
  · intro a
    have hs : StrictMono (t a) := by
      intro i j hij
      have hg : 0 ≤ gap a i j :=
        sum_nonneg fun U _ => mul_nonneg (hn a U) (by split <;> norm_num)
      exact lt_of_le_of_lt (le_add_of_nonneg_right hg) (inc a i j hij)
    exact hs.injective
  · intro a i
    have hd : 0 ≤ d i := by unfold d; positivity
    exact add_nonneg hd (sum_nonneg fun U hU =>
      mul_nonneg (hn a U) (hbound U (mem_powerset.mp hU) i.val i.property).1)
  · intro a i
    have hd : d i ≤ 1 := by
      apply (div_le_one den).mpr
      exact le_trans (Nat.cast_le.mpr (card_filter_le _ _))
        (le_add_of_nonneg_right zero_le_one)
    have he : e a i ≤ M := by
      calc
        _ ≤ ∑ U ∈ S.powerset, w a U * (M : ℝ) :=
          sum_le_sum fun U hU => mul_le_mul_of_nonneg_left
            (hbound U (mem_powerset.mp hU) _ i.property).2 (hn a U)
        _ = M := by rw [← sum_mul, htot a, one_mul]
    unfold t
    push_cast
    linarith
  · intro a i j
    change gap a i j ≤ _
    rcases lt_trichotomy i j with hij | hij | hij
    · rw [abs_sub_comm]
      exact le_trans (by linarith only [inc a i j hij] : gap a i j ≤ t a j - t a i)
        (le_abs_self _)
    · subst j
      simp [gap]
    · have hs : gap a i j = gap a j i := by
        apply sum_congr rfl
        intro U _
        by_cases he : L U i.val = L U j.val
        · simp [he]
        · simp [he, Ne.symm he]
      rw [hs]
      exact le_trans (by linarith only [inc a j i hij] : gap a j i ≤ t a i - t a j)
        (le_abs_self _)

end GV.Grid
