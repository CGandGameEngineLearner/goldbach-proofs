import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace GoldbachBoxes

structure Box where
  q0 : Nat
  q1 : Nat
  lo : Nat
  hi : Nat
  radius : Nat
  width : Nat
  deriving Inhabited

def Box.Covers (r : Box) (q : Nat) (t : ℝ) : Prop :=
  r.q0 ≤ q ∧ q ≤ r.q1 ∧ (r.lo:ℝ) ≤ t ∧ t ≤ r.hi

structure Slice where
  last : Nat
  height : Nat
  chain : List Nat

/-- Check a chain of overlapping closed twist intervals, using any row whose
denominator interval contains the entire slice. -/
def checkChain (rows : Array Box) (first last target covered : Nat) : List Nat → Bool
  | [] => decide (target ≤ covered)
  | i::is =>
      let r := rows[i]!
      decide (i < rows.size ∧ r.q0 ≤ first ∧ last ≤ r.q1 ∧ r.lo ≤ covered ∧ covered ≤ r.hi) &&
        checkChain rows first last target r.hi is

theorem checkChain_sound {rows : Array Box} {first last target covered : Nat} (is : List Nat)
    (hc : checkChain rows first last target covered is = true) {q : Nat} (hf : first ≤ q) (hl : q ≤ last)
    {t : ℝ} (ht : (covered:ℝ) ≤ t) (hh : t ≤ target) (hne : is ≠ [] ∨ (covered:ℝ) < t) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t := by
  induction is generalizing covered with
  | nil =>
    have h : target ≤ covered := of_decide_eq_true hc
    have h' : (target:ℝ) ≤ covered := by exact_mod_cast h
    rcases hne with H|H
    · contradiction
    · linarith
  | cons i is ih =>
    obtain ⟨hrow,hrest⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hi,hf',hl',hlo,hhi⟩ := of_decide_eq_true hrow
    by_cases h : t ≤ (rows[i]!).hi
    · exact ⟨i,hi,hf'.trans hf,hl.trans hl',(show (((rows[i]!).lo):ℝ) ≤ covered by exact_mod_cast hlo).trans ht,h⟩
    · exact ih hrest (le_of_lt (lt_of_not_ge h)) (Or.inr (lt_of_not_ge h))

def checkSlices (rows : Array Box) (Q cap first : Nat) : List Slice → Bool
  | [] => decide (Q < first)
  | s::ss => decide (first ≤ s.last ∧ cap ≤ first*s.height ∧ s.chain ≠ []) &&
      checkChain rows first s.last s.height 0 s.chain &&
      checkSlices rows Q cap (s.last+1) ss

theorem checkSlices_sound {rows : Array Box} {Q cap first : Nat} (ss : List Slice)
    (hc : checkSlices rows Q cap first ss = true) {q : Nat} (hq : first ≤ q) (hp : 0 < q) (hQ : q ≤ Q)
    {t : ℝ} (ht : 0 ≤ t) (hcap : (q:ℝ)*t ≤ cap) :
    ∃ i : Nat, i < rows.size ∧ (rows[i]!).Covers q t := by
  induction ss generalizing first with
  | nil =>
    have h : Q < first := of_decide_eq_true hc
    omega
  | cons s ss ih =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨h3,h4⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨_,hs,hn⟩ := of_decide_eq_true h3
    by_cases h : q ≤ s.last
    · have hnat : cap ≤ q*s.height := hs.trans (Nat.mul_le_mul_right _ hq)
      have hreal : (cap:ℝ) ≤ (q:ℝ)*s.height := by exact_mod_cast hnat
      have ht' := le_of_mul_le_mul_left (hcap.trans hreal) (by exact_mod_cast hp : (0:ℝ)<q)
      exact checkChain_sound _ h4 hq h (by simpa using ht) ht' (Or.inl hn)
    · exact ih h2 (by omega)

#print axioms checkSlices_sound
end GoldbachBoxes
