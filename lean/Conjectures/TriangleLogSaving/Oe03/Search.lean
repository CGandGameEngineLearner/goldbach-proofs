import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open OE JG13KPrime

lemma count_bounds (n w t s : ℕ) :
    s ≤ count n w t s ∧ count n w t s < s + 2^n := by
  induction n generalizing s with
  | zero => simp [count]
  | succ n ih =>
    have hp : 1 <<< n = 2^n := by simp [Nat.shiftLeft_eq]
    rw [count,hp,pow_succ]
    split <;> first | omega | have := ih s; have := ih (s+2^n); omega

lemma count_mono {u t : ℕ} (ht : u ≤ t) (n w s : ℕ) :
    count n w t s ≤ count n w u s := by
  induction n generalizing s with
  | zero => simp [count]
  | succ n ih =>
    have hp : 1 <<< n = 2^n := by simp [Nat.shiftLeft_eq]
    simp only [count,hp]
    have a := count_bounds n w t s
    have b := count_bounds n w u (s+2^n)
    split_ifs <;> first | apply ih | omega

lemma permitted {w p v f t : ℕ} (h : locate w p = true) (ht : t ≤ p)
    (hpass : rangeAll (count 8 w t 0) (fun z => pricePass f v (slot w z)) = true) :
    pricePass f v p = true := by
  simp only [locate, Bool.and_eq_true, bne_iff_ne,beq_iff_eq] at h
  have h' := count_mono ht 8 w 0
  have hr := (rangeAll_eq_true_iff _ _).mp hpass (count 8 w p 0-1) (by omega)
  rwa [h.2] at hr

end O3
