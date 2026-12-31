import Conjectures.TriangleLogSaving.Hj05.Batch

namespace H5

def holds (i : ℕ) : Prop :=
  ∃ a b c m : ℕ, trio a b c ∧ m < 4096 ∧ bits 12 m = 6 ∧
    let v := available dataP dataQ (joint fastCol a b c) (center i)
    run 12 m v = true ∧ run 12 (4095 - m) v = true

theorem holds_word (i w : ℕ) (h : validWord i w = true) : holds i := by
  simp only [validWord, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨(w >>> 11) &&& 127, (w >>> 18) &&& 127, (w >>> 25) &&& 127,
    w &&& 2047, h.1.1.1, ?_, h.1.1.2, h.1.2, h.2⟩
  exact Nat.and_lt_two_pow w (by decide : 2047 < 2 ^ 12)

def interval (s t : ℕ) : Prop := ∀ i, s ≤ i → i < t → holds i

theorem joinBlocks {s t u : ℕ} (a : interval s t) (b : interval t u) : interval s u := by
  intro i h1 h2
  by_cases h : i < t
  · exact a i h1 h
  · exact b i (Nat.le_of_not_lt h) h2

theorem batch_ok (h i w : ℕ) (hv : batch h i w = true) : interval i (i + 2 ^ h) := by
  induction h generalizing i w with
  | zero =>
    rw [batch] at hv
    intro j hj hj'
    have : j = i := by rw [Nat.pow_zero] at hj'; omega
    exact this.symm ▸ holds_word i w hv
  | succ h ih =>
    rw [batch, Bool.and_eq_true] at hv
    have x := ih i _ hv.1
    have y := ih (i + (1 <<< h)) _ hv.2
    rw [Nat.shiftLeft_eq, Nat.one_mul] at y
    rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc]
    exact joinBlocks x y

end H5
