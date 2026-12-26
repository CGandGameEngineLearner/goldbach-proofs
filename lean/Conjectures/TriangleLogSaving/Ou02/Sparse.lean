import Conjectures.TriangleLogSaving.Ou02.Weight

namespace OU02
open Finset

/- Fold only over the nonzero bits. Removing the top bit corresponds to
   erasing a member of the represented set, so 171 steps always suffice. -/
private def readBits {α : Type} (f : ℕ → α → α) (z : α) : ℕ → ℕ → α
  | 0, _ => z
  | k+1, m => if m = 0 then z else
      f m.log2 (readBits f z k (m ^^^ (1 <<< m.log2)))

def charge (i m : ℕ) : ℤ := readBits (fun x a => weight i x + a) 0 171 m

def oddPart (m : ℕ) : Bool := readBits (fun _ a => !a) false 171 m

private lemma drop_bit {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    mark S ^^^ (1 <<< i) = mark (S.erase i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
  apply Bool.eq_iff_iff.mpr
  rw [mem_mark, mem_erase]
  by_cases e : i = j
  · subst j
    simp [(mem_mark S i).mpr hi]
  · simp [e, Ne.symm e, mem_mark]

private lemma readBits_spec {α : Type} (f : ℕ → α → α) (z : α)
    (R : Finset ℕ → α) (empty : R ∅ = z)
    (step : ∀ S : Finset ℕ, ∀ x ∈ S, R S = f x (R (S.erase x)))
    {k : ℕ} {S : Finset ℕ} (h : S.card ≤ k) :
    readBits f z k (mark S) = R S := by
  induction k generalizing S with
  | zero =>
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [e, readBits, empty]
  | succ k ih =>
    rw [readBits]
    split
    · rename_i e
      have es : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        have a := (mem_mark S x).mpr hx
        simp [e] at a
      rw [es, empty]
    · rename_i e
      have top := (mem_mark S _).mp (Nat.testBit_log2 e)
      have cap : (S.erase (mark S).log2).card ≤ k := by
        rw [card_erase_of_mem top]
        omega
      rw [drop_bit top, ih cap]
      exact (step S _ top).symm

theorem charge_spec (i : ℕ) {S : Finset ℕ} (h : S ⊆ D) :
    charge i (mark S) = ∑ x ∈ S, weight i x := by
  unfold charge
  refine readBits_spec _ _ (fun A => ∑ x ∈ A, weight i x) (by simp) ?_ ?_
  · intro A x hx
    exact (add_sum_erase A (weight i) hx).symm
  · exact (card_le_card h).trans_eq (card_range 171)

theorem odd_spec {S : Finset ℕ} (h : S ⊆ D) :
    oddPart (mark S) = false ↔ Even S.card := by
  have e : oddPart (mark S) = decide (S.card % 2 = 1) := by
    unfold oddPart
    refine readBits_spec _ _ (fun A => decide (A.card % 2 = 1)) (by simp) ?_ ?_
    · intro A x hx
      have hp := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
      apply Bool.eq_iff_iff.mpr
      simp only [card_erase_of_mem hx, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      omega
    · exact (card_le_card h).trans_eq (card_range 171)
  rw [e, decide_eq_false_iff_not, Nat.even_iff]
  omega

end OU02
