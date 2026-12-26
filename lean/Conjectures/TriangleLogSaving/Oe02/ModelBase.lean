import Conjectures.TriangleLogSaving.Oe02.BridgeParity
import Conjectures.TriangleLogSaving.Oe02.ModelData

/-! Relate bit masks, XOR folds and sums in the field of two elements. -/
namespace OE
open Finset

lemma dig_zero (x : ℕ) : dig 0 x = 0 := by simp [dig]

lemma dig_ext {a b : ℕ} (h : ∀ x, dig a x = dig b x) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  simpa [dig] using (show dig a x = 1 ↔ dig b x = 1 by rw [h x])

lemma dig_fold (A : ℕ → ℕ) (l : List ℕ) (hl : l.Nodup) (x : ℕ) :
    dig (fold A l) x = ∑ i ∈ l.toFinset, dig (A i) x := by
  induction l with
  | nil => simp [fold, dig_zero]
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons, sum_insert (by rwa [List.mem_toFinset])]
    change dig (A a ^^^ fold A t) x = _
    rw [Bridge.dig_xor, ih ht]

lemma dig_wt (z : ℕ) : ∑ x ∈ D, dig z x = (wt z : ZMod 2) := by
  simp [dig, wt, sum_boole]

lemma dig_mul_sum (s : Finset ℕ) (z : ℕ) (f : ℕ → ZMod 2) :
    ∑ x ∈ s, dig z x * f x = ∑ x ∈ s.filter (fun i => z.testBit i), f x := by
  simp [sum_filter, dig, ite_mul]

lemma dig_testBit (z i : ℕ) : dig z i = 1 ↔ z.testBit i = true := by
  simp [dig]

lemma dig_eq_zero (z i : ℕ) : dig z i = 0 ↔ z.testBit i = false := by
  simp [dig]

end OE
