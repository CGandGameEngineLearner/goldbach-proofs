import Conjectures.TriangleLogSaving.Ol04.Masks

namespace OL.Law
open Finset

def parity (u : ℕ) : ℕ → Bool
  | 0 => false
  | n+1 => parity u n ^^ u.testBit n

def dot (u w : ℕ) := parity (u &&& w) 171

theorem dot_add (u v w : ℕ) :
    dot (u ^^^ v) w = (dot u w ^^ dot v w) := by
  have h (n : ℕ) : parity ((u ^^^ v) &&& w) n =
      (parity (u &&& w) n ^^ parity (v &&& w) n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [parity,ih,Nat.testBit_and,Nat.testBit_xor]
      generalize parity (u &&& w) n = a
      generalize parity (v &&& w) n = b
      cases a <;> cases b <;> cases u.testBit n <;> cases v.testBit n <;>
        cases w.testBit n <;> rfl
  exact h 171

private theorem parity_spec (u n : ℕ) :
    parity u n = false ↔ Even ((range n).filter fun x => u.testBit x).card := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    rw [parity,range_add_one,filter_insert]
    have hn : n ∉ ((range n).filter fun x => u.testBit x) :=
      fun h => notMem_range_self (mem_filter.mp h).1
    cases he : u.testBit n with
    | false => simpa only [Bool.false_eq_true,ite_false,Bool.xor_false] using ih
    | true =>
      rw [ite_eq_left rfl,card_insert_of_notMem hn]
      rw [Nat.even_iff] at ih ⊢
      cases h : parity u n <;> rw [h] at ih <;> simp at ih ⊢ <;> omega

def view (w : ℕ) := D.filter fun x => w.testBit x

theorem dot_spec {u w : ℕ} {U W : Finset ℕ} (hw : W ⊆ D)
    (hu : ∀ x ∈ D, u.testBit x = true ↔ x ∈ U)
    (hW : ∀ x ∈ D, w.testBit x = true ↔ x ∈ W) :
    dot u w = false ↔ Even (U ∩ W).card := by
  have he : (D.filter fun x => (u &&& w).testBit x) = U ∩ W := by
    ext x
    by_cases hx : x ∈ D
    · simp only [mem_filter,mem_inter,hx,true_and,Nat.testBit_and,Bool.and_eq_true,
        hu x hx,hW x hx]
    · exact iff_of_false (fun h => hx (mem_filter.mp h).1)
        (fun h => hx (hw (mem_inter.mp h).2))
  rw [← he]
  exact parity_spec _ _

theorem view_eq (w : ℕ) : ∀ x ∈ D, w.testBit x = true ↔ x ∈ view w := by
  intro x hx
  simp [view,hx]

theorem slotI : L ⊆ I := by decide +kernel

theorem RR_eq {i : ℕ} (hi : i ∈ L) (z : ℕ) :
    ∀ x ∈ D, (RR i z).testBit x = true ↔ x ∈ insert z (r i) := by
  intro x hx
  rw [RR,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
    R_eq i (slotI hi) x hx,mem_insert]
  tauto

def full := 2^171 - 1

theorem full_eq : ∀ x ∈ D, full.testBit x = true ↔ x ∈ D := by
  intro x _
  rw [full,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact mem_range.symm

end OL.Law
