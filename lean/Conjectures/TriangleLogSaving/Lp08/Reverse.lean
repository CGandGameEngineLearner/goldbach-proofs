import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Bits

namespace LP08

def stripe (w : ℕ) : ℕ → ℕ :=
  Nat.rec ((1 <<< w) - 1) (fun n z => z ||| (z <<< (2*w * 2^n)))

lemma stripe_at {w : ℕ} (n i t : ℕ) (ht : t < 2*w) :
    (stripe w n).testBit (2*w*i + t) = decide (i < 2^n ∧ t < w) := by
  induction n generalizing i with
  | zero =>
    change ((1 <<< w) - 1 : ℕ).testBit (2*w*i + t) = _
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,pow_zero]
    by_cases h : i = 0
    · simp [h]
    have := Nat.le_mul_of_pos_right (2*w) (show 0 < i by omega)
    simp only [decide_eq_decide]
    omega
  | succ n ih =>
    change (stripe w n ||| (stripe w n <<< (2*w * 2^n))).testBit _ = _
    rw [Nat.testBit_or,Nat.testBit_shiftLeft,ih i,pow_succ]
    by_cases e : i < 2^n
    · have b : 2*w*i+t < 2*w*2^n := by
        have q := Nat.mul_le_mul_left (2*w) e
        rw [Nat.mul_succ] at q
        omega
      simp [Nat.not_le.mpr b,e,show i < 2^n * 2 by omega]
    · have b := Nat.mul_le_mul_left (2*w) (Nat.le_of_not_lt e)
      rw [show 2*w*i+t-2*w*2^n = 2*w*(i-2^n)+t by rw [Nat.mul_sub]; omega, ih]
      have hf : 2*w*i+t ≥ 2*w*2^n := by omega
      simp [hf,e,show i-2^n < 2^n ↔ i < 2^n*2 by omega]

def exchange (n v : ℕ) :=
  let w := 2^n
  let line := stripe w (17-n)
  ((v >>> w) &&& line) ||| ((v &&& line) <<< w)

private lemma exchange_at {n i t v : ℕ} (hi : i < 2^(17-n)) (ht : t < 2*2^n) :
    (exchange n v).testBit (2*2^n*i+t) =
      if t < 2^n then v.testBit (2*2^n*i+2^n+t) else v.testBit (2*2^n*i+(t-2^n)) := by
  let w := 2^n
  change t < 2*w at ht
  change (((v >>> w) &&& stripe w (17-n)) ||| ((v &&& stripe w (17-n)) <<< w)).testBit
    (2*w*i+t) = if t < w then v.testBit (2*w*i+w+t) else v.testBit (2*w*i+(t-w))
  rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,stripe_at _ i t ht,
    Nat.testBit_shiftLeft,Nat.testBit_and]
  split
  next h =>
    rw [show w + (2*w*i+t) = 2*w*i+w+t by omega]
    cases i with
    | zero =>
      simp [show t < w by omega,show ¬ t ≥ w by omega,hi]
    | succ i =>
      have hh : 2*w*(i+1)+t-w = 2*w*i+(w+t) := by rw [Nat.mul_succ]; omega
      rw [hh,stripe_at _ i (w+t) (by omega)]
      simp [hi,h,show ¬ w+t < w by omega]
  next h =>
    rw [show 2*w*i+t-w = 2*w*i+(t-w) by omega, stripe_at _ i (t-w) (by omega)]
    simp [hi,h,show 2*w*i+t ≥ w by omega,show t-w < w by omega]

def reflect (v : ℕ) : ℕ → ℕ :=
  Nat.rec v (fun n z => exchange n z)

lemma reflect_at (v n : ℕ) (hn : n ≤ 18) {i t : ℕ}
    (hi : i < 2^(18-n)) (ht : t < 2^n) :
    (reflect v n).testBit (2^n*i+t) = v.testBit (2^n*i+(2^n-1-t)) := by
  induction n generalizing i t with
  | zero =>
    rw [pow_zero] at ht
    have e : t = 0 := by omega
    change v.testBit _ = _
    simp [e]
  | succ n ih =>
    have e : 18-(n+1) = 17-n := by omega
    rw [e] at hi
    have q : 2^(18-n) = 2*2^(17-n) := by rw [show 18-n=17-n+1 by omega,pow_succ']
    change (exchange n (reflect v n)).testBit _ = _
    rw [pow_succ'] at ht ⊢
    rw [exchange_at hi ht]
    split
    next h =>
      have hp : 2^n*(2*i+1) = 2*2^n*i+2^n := by
        rw [Nat.mul_succ, ← Nat.mul_assoc, Nat.mul_comm (2^n) 2]
      rw [← hp,ih (by omega) (i := 2*i+1) (by rw [q]; omega) h,hp]
      congr 1
      omega
    next h =>
      have hp : 2^n*(2*i) = 2*2^n*i := by rw [← Nat.mul_assoc, Nat.mul_comm (2^n) 2]
      rw [← hp,ih (by omega) (i := 2*i) (by rw [q]; omega) (by omega)]
      congr 1
      omega

def backwards (v last : ℕ) := reflect v 18 >>> (262143-last)

lemma backwards_at (v last t : ℕ) (hl : last ≤ 262143) (ht : t ≤ last) :
    (backwards v last).testBit t = v.testBit (last-t) := by
  rw [backwards,Nat.testBit_shiftRight]
  have hh := reflect_at v 18 le_rfl (i:=0) (t:=262143-last+t) (by decide) (by omega)
  rw [Nat.mul_zero,zero_add,zero_add] at hh
  rw [hh]
  congr 1
  omega

end LP08
