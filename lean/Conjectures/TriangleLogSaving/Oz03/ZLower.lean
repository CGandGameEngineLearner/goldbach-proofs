import Conjectures.TriangleLogSaving.Oz03.ZFailData
import Conjectures.TriangleLogSaving.Oz03.ZMasks

/- Reuse of the erasure proof by bfvx, goldbach-proofs
   98656dae187e2d16de2b341f10edbd4aa48af92e (Apache-2.0).
   Its required lemmas are bundled under separate names so this
   proof checks independently of the new registry entries. -/

namespace OZ03Ext
open Finset PairErasure
open scoped Classical

namespace Negative

/- Index the ten certificates by the erased observation. The finite
   verification checks the mask and each of the three extra readings. -/
private def index (e : ℕ) :=
  if e = 72 then 0 else if e = 100 then 1 else if e = 105 then 2 else
  if e = 152 then 3 else if e = 108 then 4 else if e = 123 then 5 else
  if e = 44 then 6 else if e = 104 then 7 else if e = 120 then 8 else 9

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
theorem coverage : ∀ b ∈ range 3, ∀ k ∈ pool b, ∀ e ∈ I,
    (failMask b k).testBit e = true →
    index e ∈ range 10 ∧ eraseAt (index e) = e ∧
      ∀ C ∈ pack b k, C ⊆ D ∧ clear (index e) C = true := by
  decide +kernel

private lemma observed {C : Finset ℕ} (h : C ⊆ D) (w : ℕ → ℕ) :
    obs C (fun i => (w i : ℝ)) =
      ((∑ i ∈ D, w i : ℕ) : ℝ) - 2 * ((∑ i ∈ C, w i : ℕ) : ℝ) := by
  have sc : D.filter (fun i => i ∈ C) = C := by
    ext i
    rw [mem_filter, and_iff_right_of_imp (fun hi => h hi)]
  rw [Nat.cast_sum, Nat.cast_sum, ← sc, sum_filter, mul_sum, ← sum_sub_distrib]
  unfold obs
  apply sum_congr rfl
  intro i _
  rw [sc]
  split <;> ring

private lemma agree {j : ℕ} (hj : j ∈ range 10) {C : Finset ℕ}
    (hc : C ⊆ D) (check : clear j C = true) :
    (obs C (fun i => (u j i : ℝ))) ^ 2 = (obs C (fun i => (v j i : ℝ))) ^ 2 := by
  obtain ⟨_,_,a,b⟩ := totals j hj
  rw [observed hc, observed hc, a, b]
  simp only [clear, Bool.or_eq_true, beq_iff_eq] at check
  rcases check with eq | eq
  · rw [eq]
  · rw [← eq, Nat.cast_add]
    ring

theorem fail {e j b k : ℕ} (he : e ∈ I) (hj : j ∈ range 10) (ej : eraseAt j = e)
    (new : ∀ C ∈ pack b k, C ⊆ D ∧ clear j C = true) : row e ∈ lost (pack b k) := by
  obtain ⟨pos, ne, _, _⟩ := totals j hj
  refine mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem row he), ?_⟩
  intro unique
  have pu : Pos (fun i => (u j i : ℝ)) := fun i hi => by
    change 0 < (u j i : ℝ)
    exact_mod_cast (pos i hi).1
  have pv : Pos (fun i => (v j i : ℝ)) := fun i hi => by
    change 0 < (v j i : ℝ)
    exact_mod_cast (pos i hi).2
  have sq : ∀ C ∈ (M ∪ pack b k).erase (row e),
      (obs C (fun i => (u j i : ℝ))) ^ 2 = (obs C (fun i => (v j i : ℝ))) ^ 2 := by
    intro C hC
    obtain ⟨other, inRows⟩ := mem_erase.mp hC
    rcases mem_union.mp inRows with ho | hn
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ho
      apply agree hj (row_sub i hi)
      exact old_rows hj i hi (fun eq => other (congrArg row (eq.trans ej)))
    · exact agree hj (new C hn).1 (new C hn).2
  have val := unique _ _ pu pv sq 0 (by decide)
  exact ne (by exact_mod_cast val)

end Negative

theorem lower {b k e : ℕ} (hb : b < 3) (hk : k ∈ pool b) (he : e < 181)
    (h : (failMask b k).testBit e = true) : PairErasure.row e ∈ lost (pack b k) := by
  have him : e ∈ I := mem_range.mpr he
  obtain ⟨hj, eq, cert⟩ := Negative.coverage b (mem_range.mpr hb) k hk e him h
  exact Negative.fail him hj eq cert

end OZ03Ext
