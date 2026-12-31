import Mathlib
import Conjectures.TriangleLogSaving.Lc10.Strike
namespace LCTen
open Finset

inductive Cut where
  | rule (p b u v w x y z k : ℕ)
  | join (a b : Cut)

def Cut.ready : Cut → Bool
  | .rule p b u v w x y z k => strikeOK p b u v w x y z k
  | .join a b => a.ready && b.ready

def Cut.mask (r : ℕ) : Cut → ℕ
  | .rule p b u v w x y z k => strike p b u v w x y z k r
  | .join a b => a.mask r ||| b.mask r

theorem Cut.sound {a : Cut} (h : a.ready = true) {r t : ℕ}
    (hj : r + 1155*t ∈ A) (ht : t < 184000) : (a.mask r).testBit t = false := by
  induction a with
  | rule p b u v w x y z k =>
    rw [ready] at h
    rw [mask]
    exact strike_bit h hj ht
  | join a b ia ib =>
    rw [ready, Bool.and_eq_true] at h
    rw [mask, Nat.testBit_or, ia h.1, ib h.2]
    rfl

def fills (s m : ℕ) : Bool :=
  let c := (1 <<< 184000 : ℕ) - 1
  (s ||| m) &&& c == c

theorem from_fills {s m t : ℕ} (h : fills s m = true)
    (hs : s.testBit t = false) (ht : t < 184000) : m.testBit t = true := by
  simp only [fills, beq_iff_eq] at h
  have he := congrArg (fun z : ℕ => z.testBit t) h
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
    decide_eq_true ht, hs, Bool.false_or, Bool.and_true] at he
  exact he

end LCTen
