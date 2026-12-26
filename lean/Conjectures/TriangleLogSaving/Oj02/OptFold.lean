import Conjectures.TriangleLogSaving.Oj02.OptCore

namespace OJ.Opt

/-- Fold adjacent blocks of 1, 2, 4, ... bits so the lowest bit of
each resulting block records the parity of all its original bits. -/
private def foldBits (u : ℕ) : ℕ → ℕ
  | 0 => u
  | n+1 =>
    let v := foldBits u n
    v ^^^ (v >>> (2^n))

private theorem parity_add (u a b : ℕ) :
    parity u (a+b) = (parity u a ^^ parity (u >>> a) b) := by
  induction b with
  | zero => simp [parity]
  | succ b ih =>
    change (parity u (a+b) ^^ u.testBit (a+b)) =
      (parity u a ^^ (parity (u >>> a) b ^^ (u >>> a).testBit b))
    rw [ih, Nat.testBit_shiftRight, Bool.xor_assoc]

private theorem fold_spec (u n i : ℕ) :
    (foldBits u n).testBit i = parity (u >>> i) (2^n) := by
  induction n generalizing i with
  | zero => simp [foldBits,parity]
  | succ n ih =>
    rw [foldBits,pow_succ,Nat.mul_two,parity_add]
    simp only [Nat.testBit_xor,Nat.testBit_shiftRight,ih,← Nat.shiftRight_add,
      Nat.add_comm (2^n) i]

def fast (u w : ℕ) := (foldBits ((u &&& w) &&& full) 8).testBit 0

theorem fast_eq (u w : ℕ) : fast u w = dot u w := by
  let v := u &&& w
  have low (n : ℕ) (hn : n ≤ 171) : parity (v &&& full) n = parity v n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [parity,ih (by omega),Nat.testBit_and,
        (full_eq n (Finset.mem_range.mpr hn)).mpr (Finset.mem_range.mpr hn),Bool.and_true]
  have high (n : ℕ) : parity ((v &&& full) >>> 171) n = false := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [parity,ih,Nat.testBit_shiftRight,Nat.testBit_and,full,Nat.testBit_two_pow_sub_one]
      simp
  unfold fast
  rw [fold_spec,Nat.shiftRight_zero,show (2:ℕ)^8 = 171+85 by decide,parity_add,low 171 (by decide),
    high,Bool.xor_false]
  rfl

end OJ.Opt
