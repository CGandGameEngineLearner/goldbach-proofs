import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-! Simultaneous histograms, with cancellation of a shared part and
    transport of arbitrary linear tests in one or all moduli. -/

namespace ResidueTable
open Finset

def count (A : Finset ℕ) (d j : ℕ) : ℕ :=
  (A.filter fun m => m % d = j).card

def Same (D : ℕ) (A B : Finset ℕ) : Prop :=
  ∀ d ∈ Icc 1 D, ∀ j ∈ range d, count A d j = count B d j

def Covered (D : ℕ) (A : Finset ℕ) (m : ℕ) : Prop :=
  ∀ d ∈ Icc 1 D, ∃ n ∈ A, n % d = m % d

variable {A B C E : Finset ℕ} {D H d j m : ℕ}

theorem count_pos : 0 < count A d j ↔ ∃ n ∈ A, n % d = j := by
  simp only [count, card_pos, Finset.Nonempty, mem_filter]

theorem count_add (h : Disjoint A B) (d j : ℕ) :
    count (A ∪ B) d j = count A d j + count B d j := by
  unfold count
  rw [filter_union]
  exact card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))

theorem count_diff (A B : Finset ℕ) (d j : ℕ) :
    count (A \ B) d j + count (A ∩ B) d j = count A d j := by
  have hd : Disjoint (A \ B) (A ∩ B) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_inter.mp h₂).2
  have hu : A \ B ∪ A ∩ B = A := by
    ext x
    simp only [mem_union, mem_sdiff, mem_inter]
    by_cases h : x ∈ B <;> simp [h]
  rw [← count_add hd, hu]

theorem Same.refl (D : ℕ) (A : Finset ℕ) : Same D A A := fun _ _ _ _ => rfl

theorem Same.symm (h : Same D A B) : Same D B A :=
  fun d hd j hj => (h d hd j hj).symm

theorem Same.trans (h : Same D A B) (g : Same D B C) : Same D A C :=
  fun d hd j hj => (h d hd j hj).trans (g d hd j hj)

theorem Same.mono (h : Same D A B) (hle : H ≤ D) : Same H A B := by
  intro d hd
  exact h d (mem_Icc.mpr ⟨(mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans hle⟩)

theorem Same.card_eq (h : Same D A B) (hD : 1 ≤ D) : A.card = B.card := by
  simpa [count, Nat.mod_one] using h 1 (mem_Icc.mpr ⟨le_rfl, hD⟩) 0 (mem_range.mpr Nat.zero_lt_one)

theorem Same.covered (h : Same D A B) (hm : m ∈ A) : Covered D B m := by
  intro d hd
  have hj := mem_range.mpr (Nat.mod_lt m (mem_Icc.mp hd).1)
  rw [← count_pos, ← h d hd _ hj]
  exact count_pos.mpr ⟨m, hm, rfl⟩

theorem Same.union (h : Same D A B) (g : Same D C E)
    (h₁ : Disjoint A C) (h₂ : Disjoint B E) : Same D (A ∪ C) (B ∪ E) := by
  intro d hd j hj
  rw [count_add h₁, count_add h₂, h d hd j hj, g d hd j hj]

theorem same_iff_sdiff : Same D A B ↔ Same D (A \ B) (B \ A) := by
  constructor
  · intro h d hd j hj
    apply Nat.add_right_cancel (m := count (A ∩ B) d j)
    rw [count_diff, inter_comm, count_diff, h d hd j hj]
  · intro h d hd j hj
    rw [← count_diff A B, ← count_diff B A, inter_comm B A, h d hd j hj]

theorem Same.cancel (h : Same D A B) (h₁ : C ⊆ A) (h₂ : C ⊆ B) :
    Same D (A \ C) (B \ C) := by
  intro d hd j hj
  have ha := count_diff A C d j
  have hb := count_diff B C d j
  rw [inter_eq_right.mpr h₁, h d hd j hj] at ha
  rw [inter_eq_right.mpr h₂] at hb
  exact Nat.add_right_cancel (ha.trans hb.symm)

theorem Same.nonempty_diffs (h : Same D A B) (hD : 1 ≤ D) (hne : A ≠ B) :
    (A \ B).Nonempty ∧ (B \ A).Nonempty := by
  have eq := h.card_eq hD
  exact ⟨sdiff_nonempty.mpr (fun hab => hne (eq_of_subset_of_card_le hab eq.ge)),
    sdiff_nonempty.mpr (fun hba => hne (eq_of_subset_of_card_le hba eq.le).symm)⟩

section Additive
variable {R : Type*} [AddCommMonoid R]

theorem sum_mod (A : Finset ℕ) (hd : 0 < d) (f : ℕ → R) :
    ∑ n ∈ A, f (n % d) = ∑ j ∈ range d, count A d j • f j := by
  have hm : ∀ n ∈ A, n % d ∈ range d := fun n _ => mem_range.mpr (Nat.mod_lt n hd)
  simpa only [count, sum_const] using
    (sum_fiberwise_of_maps_to' (g := fun n => n % d) hm f).symm

theorem Same.sum_eq (h : Same D A B) (hd : d ∈ Icc 1 D) (f : ℕ → R) :
    ∑ n ∈ A, f (n % d) = ∑ n ∈ B, f (n % d) := by
  rw [sum_mod A (mem_Icc.mp hd).1, sum_mod B (mem_Icc.mp hd).1]
  exact sum_congr rfl fun j hj => by rw [h d hd j hj]

theorem Same.test_eq (h : Same D A B) (u : ℕ → ℕ → R) :
    ∑ n ∈ A, ∑ d ∈ Icc 1 D, u d (n % d) =
    ∑ n ∈ B, ∑ d ∈ Icc 1 D, u d (n % d) := by
  rw [sum_comm, sum_comm (s := B)]
  exact sum_congr rfl fun d hd => h.sum_eq hd (u d)

end Additive
end ResidueTable
