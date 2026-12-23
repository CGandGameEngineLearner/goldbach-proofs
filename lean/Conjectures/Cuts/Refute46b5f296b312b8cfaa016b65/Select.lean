import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Edges
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Scales
-- SPDX-License-Identifier: Apache-2.0

/-! # Selecting a class of comparable sizes
Partition the first sets by the integral part of their logarithm in base y.
The resulting large class has a uniform bound for all mixed products.
-/

namespace DoubleProduct
open Finset
variable {n y : ℕ} {H : Type} [AddCommGroup H] [Fintype H]

omit [AddCommGroup H] in
theorem select (A B : Fin n → Finset H)
    (hy : 1000 ≤ y) (hn : y^100 ≤ n)
    (hu : Fintype.card H ≤ y^205)
    (hl : ∀ i, y^199 ≤ (A i).card * (B i).card) :
    ∃ S : Finset (Fin n), 3 * y^99 + 1 ≤ S.card ∧
      ∀ i ∈ S, ∀ j ∈ S, y^198 ≤ (A i).card * (B j).card := by
  classical
  let g (i : Fin n) := Nat.log y (A i).card
  have hy' : 1 < y := by omega
  have pos (i : Fin n) : (A i).card ≠ 0 := by
    intro e
    have h := hl i
    rw [e, zero_mul] at h
    exact (not_lt_of_ge h) (by positivity)
  have bound (i : Fin n) : g i < 206 := by
    apply Nat.log_lt_of_lt_pow (pos i)
    exact lt_of_le_of_lt ((card_le_univ _).trans hu)
      (Nat.pow_lt_pow_right hy' (by decide))
  have hsize : (range 206).card * (3 * y ^ 99 + 1) ≤ (univ : Finset (Fin n)).card := by
    rw [card_range, card_univ, Fintype.card_fin]
    apply le_trans _ hn
    have hpos : 0 < y^99 := by positivity
    calc
      _ ≤ y^99 * 1000 := by omega
      _ ≤ y^99 * y := Nat.mul_le_mul_left _ hy
      _ = _ := (pow_succ y 99).symm
  obtain ⟨t,_,ht⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := g) (fun i _ => mem_range.mpr (bound i)) (by simp) hsize
  refine ⟨_,ht,?_⟩
  intro i hi j hj
  have he : Nat.log y (A j).card = Nat.log y (A i).card :=
    ((mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm)
  have hratio : (A j).card ≤ y * (A i).card := by
    have h := Nat.lt_pow_succ_log_self hy' (A j).card
    rw [he,pow_succ,mul_comm] at h
    exact h.le.trans (Nat.mul_le_mul_left y (Nat.pow_log_le_self _ (pos i)))
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < y)
  calc
    _ = y^199 := by rw [mul_comm, ← pow_succ]
    _ ≤ _ := hl j
    _ ≤ _ := Nat.mul_le_mul_right _ hratio
    _ = _ := mul_assoc _ _ _

theorem make_encoding (A B : Fin n → Finset H) (d : Pairs A B)
    (hy : 1000 ≤ y) (hn : y^100 ≤ n) (hlog : 100 ≤ Real.log y)
    (hu : Fintype.card H ≤ y^205)
    (hl : ∀ i, y^199 ≤ (A i).card * (B i).card)
    (r : ℕ) (hr : r ≤ y^193) :
    Nonempty (Encoding (Fin r) (Fin (y^198)) (H × H × H)) := by
  obtain ⟨S,hs,mix⟩ := select A B hy hn hu hl
  obtain ⟨p⟩ := rows_exist (J := S) (y^99) r (by simpa only [Fintype.card_coe] using hs)
    (hr.trans (enough_rows y (by omega) hlog))
  have d' : Pairs (fun i : S => A i) (fun i : S => B i) := by
    refine ⟨fun i => d.unique i.val, ?_⟩
    intro i j k x hx z hz u h u' h' eq
    exact Subtype.ext (d.sep i j k x hx z hz u h u' h' eq)
  exact encoding d' p _ (fun i j => mix _ i.property _ j.property)

end DoubleProduct
