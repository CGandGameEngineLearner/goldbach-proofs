import Conjectures.TriangleLogSaving.Dy14.ResidueTable
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs

/-! Integer columns for all residue counts. The same coefficient function
    is used simultaneously in every modulus and every residue class. -/

namespace ResidueTable

open Finset

def weight (W : Finset ℕ) (z : ℕ → ℤ) (d j : ℕ) : ℤ :=
  ∑ n ∈ W, if n % d = j then z n else 0

def InLattice (D : ℕ) (W : Finset ℕ) (m : ℕ) : Prop :=
  ∃ z : ℕ → ℤ, ∀ d ∈ Icc 1 D, ∀ j ∈ range d,
    (if m % d = j then (1 : ℤ) else 0) = weight W z d j

variable {D d j m : ℕ} {W V R T : Finset ℕ}

theorem weight_sub (W : Finset ℕ) (z w : ℕ → ℤ) (d j : ℕ) :
    weight W (fun n => z n - w n) d j = weight W z d j - weight W w d j := by
  unfold weight
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by by_cases h : n % d = j <;> simp [h]

theorem weight_indicator (h : T ⊆ W) (d j : ℕ) :
    weight W (fun n => if n ∈ T then 1 else 0) d j = (count T d j : ℤ) := by
  unfold weight
  rw [← sum_filter, sum_boole]
  have he : (W.filter fun n => n % d = j).filter (fun n => n ∈ T) =
      T.filter fun n => n % d = j := by
    ext n
    simp only [mem_filter]
    exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨h a.1, a.2⟩, a.1⟩⟩
  rw [he, count]

theorem count_singleton (m d j : ℕ) :
    (count {m} d j : ℤ) = (if m % d = j then (1 : ℤ) else 0) := by
  rw [count, ← sum_boole, sum_singleton]

theorem InLattice.of_mem (D : ℕ) (h : m ∈ W) : InLattice D W m := by
  refine ⟨fun n => if n ∈ ({m} : Finset ℕ) then 1 else 0, fun d _ j _ => ?_⟩
  rw [weight_indicator (singleton_subset_iff.mpr h), count_singleton]

theorem InLattice.mono (hm : InLattice D W m) (h : W ⊆ V) : InLattice D V m := by
  obtain ⟨z,hz⟩ := hm
  refine ⟨fun n => if n ∈ W then z n else 0, fun d hd j hj => ?_⟩
  rw [hz d hd j hj]
  unfold weight
  rw [← sum_subset h (f := fun n => if n % d = j then (if n ∈ W then z n else 0) else 0)
    (fun n _ hn => by simp [hn])]
  exact sum_congr rfl fun n hn => by simp only [ite_eq_left hn]

theorem InLattice.trans (hm : InLattice D V m) (h : ∀ n ∈ V, InLattice D W n) :
    InLattice D W m := by
  classical
  obtain ⟨z,hz⟩ := hm
  have ht : ∀ n, ∃ c : ℕ → ℤ, n ∈ V → ∀ d ∈ Icc 1 D, ∀ j ∈ range d,
      (if n % d = j then (1 : ℤ) else 0) = weight W c d j := by
    intro n
    by_cases hn : n ∈ V
    · obtain ⟨c,hc⟩ := h n hn
      exact ⟨c,fun _ => hc⟩
    exact ⟨0,fun hv => (hn hv).elim⟩
  let c := fun n => (ht n).choose
  refine ⟨fun t => ∑ n ∈ V, z n * c n t, fun d hd j hj => ?_⟩
  rw [hz d hd j hj, weight, weight, ← sum_filter (p := fun t => t % d = j)
    (s := W), sum_comm (s := W.filter fun t => t % d = j)]
  refine sum_congr rfl fun n hn => ?_
  have hc : (if n % d = j then (1 : ℤ) else 0) = weight W (c n) d j :=
    (ht n).choose_spec hn d hd j hj
  rw [← mul_sum, sum_filter, ← weight, ← hc]
  by_cases e : n % d = j <;> simp [e]

/-- A switch replacing one distinguished point and some elements of W
    by other elements of W gives an integral representation. -/
theorem Same.inLattice (he : Same D (insert m R) T) (hm : m ∉ R)
    (hr : R ⊆ W) (ht : T ⊆ W) : InLattice D W m := by
  refine ⟨fun n => (if n ∈ T then 1 else 0) - (if n ∈ R then 1 else 0),
    fun d hd j hj => ?_⟩
  rw [weight_sub, weight_indicator ht, weight_indicator hr, ← he d hd j hj,
    ← singleton_union, count_add (disjoint_singleton_left.mpr hm)]
  rw [Nat.cast_add, add_sub_cancel_right, count_singleton]

end ResidueTable
