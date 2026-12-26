import Conjectures.Collatz.InverseWindowCriterion.Base
import Conjectures.Collatz.ReturnQuotient
import Conjectures.Collatz.GapFibre
import Conjectures.Collatz.GapBoxes

open Finset
open scoped Classical
namespace InvWin

def inverse (k m z : ℕ) :=
  (Icc 1 (2^m*z)).filter (fun x => K m x = k ∧ R m x = z)

lemma many (k m z : ℕ) (hk : 0 < k) (hz : 0 < z) (hu : z % 3 ≠ 0) :
    Nat.choose (m-3*k) k ≤ (2 * 3^(k-1)) * (inverse k m z).card := by
  have hf := Conjectures.Collatz.GapFibre.1 k m z hz
  have hb := (Conjectures.Collatz.GapBoxes k m z hk hu).1
  refine (Nat.choose_le_choose k (show m-3*k ≤ m+2-3*k by omega)).trans ?_
  have h := hb.trans_eq (congrArg (fun t : ℕ => 2 * 3^(k-1) * t) hf.symm)
  exact h

lemma halve (d y : ℕ) : R d (2^d*y) = y := by
  induction d with
  | zero => simp [R]
  | succ d ih =>
    rw [pow_succ',Nat.add_comm d 1,join,mul_assoc]
    have h : ∀ a : ℕ, R 1 (2*a) = a := by
      intro a
      change T (2*a) = a
      simp [T]
    rw [h,ih]

lemma unit_shift (d y : ℕ) (hy : y % 3 ≠ 0) : (2^d*y) % 3 ≠ 0 := by
  induction d with
  | zero => simpa
  | succ d ih =>
    rw [pow_succ', mul_assoc]
    omega

lemma fit {n m k y x : ℕ} (hm : m ≤ n) (hl : 3^k < y) (hu : y < 2*3^k)
    (hx : x / 2^m = 2^(n-m)*y / 3^k) : x ∈ I n := by
  have hlo : 2^(n-m) ≤ x / 2^m := by
    rw [hx, Nat.le_div_iff_mul_le (by positivity)]
    exact Nat.mul_le_mul_left _ hl.le
  have hup : x / 2^m < 2^(n-m+1) := by
    rw [hx,Nat.div_lt_iff_lt_mul (by positivity), pow_succ, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hu (by positivity)
  rw [I,mem_Ico]
  rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add, Nat.sub_add_cancel hm] at hlo
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
    show n-m+1+m=n+1 by omega] at hup
  exact ⟨hlo,hup⟩

/- A common quotient fixes the interval of all the inverse images.
   Trailing halvings bring the entire interval back to the chosen endpoint. -/
lemma one_window (k n m y : ℕ) (hk : 0 < k) (hl : 3^k < y)
    (hu : y < 2*3^k) (hy : y % 3 ≠ 0) (hp : P n y) (hm : 2^m ≤ n) :
    ∃ a : ℕ, Nat.choose (m-3*k) k ≤ (2 * 3^(k-1)) * W n a := by
  have hmn : m ≤ n := Nat.lt_two_pow_self.le.trans hm
  let z := 2^(n-m)*y
  let a := z / 3^k * 2^m
  refine ⟨a, (many k m z hk (by unfold z; have := hp.1; positivity)
    (unit_shift _ _ hy)).trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro x hx
  obtain ⟨hkx,hr⟩ := (mem_filter.mp hx).2
  have hq : R m x / 3^(K m x) = x / 2^m := Conjectures.Collatz.ReturnQuotient m x
  rw [hkx,hr] at hq
  have hz : R n x = y := by
    have h := join m (n-m) x
    rw [Nat.add_sub_of_le hmn,hr] at h
    exact h.trans (halve (n-m) y)
  have ha : a ≤ x := (Nat.le_div_iff_mul_le (Nat.two_pow_pos m)).mp hq.le
  have hb : x < a+2^m := by
    have hdiv : x / 2^m < z / 3^k + 1 := by omega
    rw [Nat.div_lt_iff_lt_mul (by positivity),add_mul,one_mul] at hdiv
    exact hdiv
  exact mem_filter.mpr ⟨fit hmn hl hu hq.symm,ha,hb.trans_le (Nat.add_le_add_left hm _), hz.symm ▸ hp⟩

end InvWin
