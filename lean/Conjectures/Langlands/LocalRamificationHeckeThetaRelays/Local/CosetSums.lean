import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order

namespace LanglandsBCKit.LocalInterfaces

/-! A finite test for a quotient of a lower filtration. At each level
all nonempty fibers have the same size. Pairwise minima of their total
lengths recover the threshold for membership in the upper image. -/

noncomputable section
namespace LanglandsBCLocal.Local.Lower

open Finset

variable {G J : Type*} [Group G] [Group J] (P : ℕ → Subgroup G) (r : G →* J)

def count (i : ℕ) (y : J) : ℕ := Nat.card {a : P i // r a.val = y}

def length (k : ℕ) (y : J) : ℕ := ∑ i ∈ range k, count P r i y

def volume (k : ℕ) : ℕ := ∑ i ∈ range k, Nat.card (P i)

theorem volumeFormula (k : ℕ) : volume P k = ∑ i ∈ range k, Nat.card (P i) := rfl

theorem empty (i : ℕ) (y : J) (h : y ∉ (P i).map r) : count P r i y = 0 := by
  have _ : IsEmpty {a : P i // r a.val = y} :=
    ⟨fun a => h ⟨_, a.val.property, a.property⟩⟩
  simp [count]

theorem translate (i : ℕ) (y : J) (h : y ∈ (P i).map r) :
    count P r i y = count P r i 1 := by
  obtain ⟨a, ha, rfl⟩ := h
  let b : P i := ⟨a, ha⟩
  exact Nat.card_congr
    { toFun := fun x => ⟨b⁻¹ * x.val, by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, x.property]
        exact inv_mul_cancel _⟩
      invFun := fun x => ⟨b * x.val, by
        rw [Subgroup.coe_mul, map_mul, x.property, mul_one]⟩
      left_inv := fun x => Subtype.ext (mul_inv_cancel_left _ _)
      right_inv := fun x => Subtype.ext (inv_mul_cancel_left _ _) }

theorem count_le (i : ℕ) (y : J) : count P r i y ≤ count P r i 1 := by
  by_cases h : y ∈ (P i).map r
  · exact (translate P r i y h).le
  · rw [empty P r i y h]
    exact Nat.zero_le _

theorem length_le (k : ℕ) (y : J) : length P r k y ≤ length P r k 1 :=
  sum_le_sum (fun i _ => count_le P r i y)

theorem increasing (y : J) : Monotone (fun k => length P r k y) := by
  intro a b hab
  exact sum_le_sum_of_subset_of_nonneg (range_mono hab) fun _ _ _ => Nat.zero_le _

variable {P} (anti : Antitone P)
include anti

theorem full {i : ℕ} {y : J} (h : y ∈ (P i).map r) :
    length P r (i+1) y = length P r (i+1) 1 :=
  sum_congr rfl fun j hj => translate P r j y
    (Subgroup.map_mono (anti (Nat.le_of_lt_succ (mem_range.mp hj))) h)

theorem capped {i : ℕ} {y : J} (h : y ∉ (P i).map r) (k : ℕ) :
    length P r k y ≤ length P r i y := by
  rcases le_total k i with le | le
  · exact increasing P r y le
  apply le_of_eq
  symm
  refine sum_subset (range_mono le) fun j _ hj => empty P r j y ?_
  exact fun e => h (Subgroup.map_mono (anti (le_of_not_gt (mt mem_range.mpr hj))) e)

omit anti
variable (P) [Fintype J]

def score (k : ℕ) (t : J) : ℕ := ∑ y : J, min (length P r k t) (length P r k y)

theorem sumLength [Finite G] (k : ℕ) : ∑ y, length P r k y = volume P k := by
  unfold length volume
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact (Nat.card_sigma (β := fun y => {a : P i // r a.val = y})).symm.trans
    (Nat.card_congr (Equiv.sigmaFiberEquiv (fun a : P i => r a.val)))

variable {P} [Finite G]
include anti

theorem scoreUpper {i : ℕ} {t : J} (h : t ∉ (P i).map r) (k : ℕ) :
    score P r k t ≤ volume P i := by
  rw [← sumLength P r]
  apply sum_le_sum
  intro y _
  by_cases hy : y ∈ (P i).map r
  · apply (min_le_left _ _).trans
    refine (capped r anti h k).trans ?_
    apply sum_le_sum
    intro j hj
    rw [translate P r j y (Subgroup.map_mono (anti (mem_range.mp hj).le) hy)]
    exact count_le P r j t
  · exact (min_le_right _ _).trans (capped r anti hy k)

theorem scoreLower {i k : ℕ} {t : J} (h : t ∈ (P i).map r) (hi : i < k) :
    volume P (i+1) ≤ score P r k t := by
  rw [← sumLength P r]
  apply sum_le_sum
  intro y _
  apply le_min _ (increasing P r y hi)
  apply (length_le P r _ y).trans
  rw [← full r anti h]
  exact increasing P r t hi

theorem membership {k i : ℕ} (terminal : P k = ⊥) {t : J} (ht : t ≠ 1)
    {b : ℚ} (hl : (volume P i : ℚ) < b) (hu : b ≤ (volume P (i+1) : ℚ)) :
    t ∈ (P i).map r ↔ b ≤ (score P r k t : ℚ) := by
  constructor
  · intro h
    have hi : i < k := by
      by_contra! hki
      have e := Subgroup.map_mono (f := r) (anti hki) h
      rw [terminal, Subgroup.map_bot, Subgroup.mem_bot] at e
      exact ht e
    exact hu.trans (Nat.cast_le.mpr (scoreLower r anti h hi))
  · intro h
    by_contra hn
    exact hl.not_ge (h.trans (Nat.cast_le.mpr (scoreUpper r anti hn k)))

end LanglandsBCLocal.Local.Lower
end

end LanglandsBCKit.LocalInterfaces
