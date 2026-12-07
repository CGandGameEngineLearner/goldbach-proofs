import MuValues
import AnchorGroups

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace ButheAnchor.Seven

def slots (word bits index : ℕ) := (word >>> (bits*index)) % 2^bits
def prefixRun : ℕ→ℕ→ℕ→ℕ→Bool
  | 0,_,_,_ => true
  | n+1,a,c,prev => (a%4096+1==prev+c%4) && prefixRun n (a >>> 12) (c >>> 2) (a%4096)

private theorem slot_succ (word b j : ℕ) :
    slots (word >>> b) b j=slots word b (j+1) := by
  simp only [slots,←Nat.shiftRight_add,Nat.mul_add,Nat.mul_one,Nat.add_comm b (b*j)]

theorem prefix_step {n a c prev : ℕ} (h : prefixRun n a c prev=true) (j : ℕ) (hj : j<n) :
    slots a 12 j+1=(if j=0 then prev else slots a 12 (j-1))+slots c 2 j := by
  induction n generalizing a c prev j with
  | zero => omega
  | succ n ih =>
    simp only [prefixRun,Bool.and_eq_true,beq_iff_eq] at h
    cases j with
    | zero => simpa [slots] using h.1
    | succ k =>
      have z := ih h.2 k (by omega)
      rw [slot_succ,slot_succ] at z
      cases k with
      | zero => simpa [slots] using z
      | succ k => simpa only [Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one,slot_succ] using z

def prefixValue (words : ℕ→ℕ) (n : ℕ) : ℤ :=
  if n=0 then 0 else Int.ofNat (slots (words ((n-1)/256)) 12 ((n-1)%256))-2048
def before (words : ℕ→ℕ) (b : ℕ) : ℕ :=
  if b=0 then 2048 else slots (words (b-1)) 12 255
def blockTest (words : ℕ→ℕ) (b : ℕ) : Bool :=
  prefixRun (min 256 (1000000-b*256)) (words b) (muWord b) (before words b)

theorem prefix_sound {words : ℕ→ℕ} (h : ∀ b < 3907, blockTest words b=true)
    (mu : ∀ n, 0<n → n≤1000000 → muValue n=μ n) {n : ℕ} (hn : n≤1000000) :
    prefixValue words n=ButheAnchor.mertens n := by
  induction n with
  | zero => simp [prefixValue,ButheAnchor.mertens]
  | succ n ih =>
    have old := ih (by omega)
    have hb := h (n/256) (by omega)
    have e := prefix_step hb (n%256) (by omega)
    have m := mu (n+1) (by omega) hn
    have nextM : ButheAnchor.mertens (n+1) = ButheAnchor.mertens n+μ (n+1) :=
      sum_Ioc_succ_top (Nat.zero_le n) _
    rw [nextM,←old,←m]
    simp only [prefixValue,muValue,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]
    change (slots (words (n/256)) 12 (n%256):ℤ)-2048 = _ + ((slots (muWord (n/256)) 2 (n%256):ℤ)-1)
    cases n with
    | zero => simp [before,slots] at e ⊢; omega
    | succ n =>
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]
      have cast (v : ℕ) : Int.ofNat v=(v:ℤ) := rfl
      simp only [cast]
      by_cases z : (n+1)%256=0
      · simp only [z,ite_true] at e
        have bpos : (n+1)/256≠0 := by omega
        rw [before,ite_eq_right bpos,show (n+1)/256-1=n/256 by omega] at e
        rw [z,show n%256=255 by omega]
        omega
      · simp only [ite_eq_right z] at e
        rw [show (n+1)/256=n/256 by omega,show (n+1)%256-1=n%256 by omega] at e
        rw [show (n+1)/256=n/256 by omega]
        omega

end ButheAnchor.Seven
