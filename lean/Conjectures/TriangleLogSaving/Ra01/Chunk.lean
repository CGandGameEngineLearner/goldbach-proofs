import Conjectures.TriangleLogSaving.Ra01.Packed

namespace RAOne.Table
open Finset

def chunk (M : List ℕ) (n k z : ℕ) (out : Bool) (lo len : ℕ) :=
  foldNat (fun i => wholeRow M n k z out (lo+i)) len

lemma fold_range (f : ℕ → ℕ) (r : ℕ) :
    foldNat f r = ∑ i ∈ range r, f i := by
  induction r with
  | zero => simp [foldNat]
  | succ n ih => rw [foldNat, sum_range_succ, ih]

lemma fold_fin (f : ℕ → ℕ) (r : ℕ) :
    foldNat f r = ∑ i : Fin r, f i.val := by
  rw [fold_range, ← Fin.sum_univ_eq_sum_range]

lemma append {M : List ℕ} {n k z : ℕ} {out : Bool} {lo len s t : ℕ}
    (h : sweep M n k z out lo = s)
    (g : chunk M n k z out lo len = t) : sweep M n k z out (lo+len) = s+t := by
  rw [← h, ← g, sweep, sweep, chunk, fold_range, fold_range, fold_range, sum_range_add]

lemma empty (M : List ℕ) (n k z : ℕ) (out : Bool) : sweep M n k z out 0 = 0 := rfl
end RAOne.Table
