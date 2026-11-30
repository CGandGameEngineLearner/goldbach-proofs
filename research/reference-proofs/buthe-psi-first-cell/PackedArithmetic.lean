import PackedSound
import RectangularRow

open Finset ArithmeticFunction ButheNumeric.Pack
open scoped ArithmeticFunction.Moebius
namespace ButheAnchor.Seven.PackProof

private def digits (t : ℤ) : ℕ→ℕ→List ℕ
  | 0,_ => []
  | n+1,a => ButheNumeric.Pack.digit t a :: digits t n (a+1)
private theorem enc_digits (t : ℤ) (n a : ℕ) : encoded (digits t n a)=word t n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [digits,encoded,word,ih]
private theorem len_digits (t : ℤ) (n a : ℕ) : (digits t n a).length=n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [digits,List.length_cons,ih]
private theorem digit_bound (t : ℤ) (a : ℕ) : ButheNumeric.Pack.digit t a≤1000000000000 := by
  unfold ButheNumeric.Pack.digit; split
  · exact Nat.div_le_self ..
  · exact Nat.zero_le _
private theorem member_bound (t : ℤ) (n a z : ℕ) (h : z∈digits t n a) : z≤1000000000000 := by
  induction n generalizing a with
  | zero => simp [digits] at h
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact digit_bound ..
    · exact ih _ h

private theorem sum_digits (t : ℤ) (n a i : ℕ) (ip : 0 < i) (hi : i≤1000000) :
    ((digits t n a).map (fun z => z*multiplier i/C)).sum =
    ∑ j ∈ range n,ButheNumeric.Pack.digit t (a+j)/i := by
  induction n generalizing a with
  | zero => simp [digits]
  | succ n ih =>
    have safe : ButheNumeric.Pack.digit t a*i<C := (Nat.mul_le_mul (digit_bound ..) hi).trans_lt (by decide)
    rw [digits,List.map_cons,List.sum_cons,reciprocal_floor ip safe,ih,sum_range_succ']
    simp only [Nat.add_zero]
    have sums : (∑ j ∈ range n,ButheNumeric.Pack.digit t (a+1+j)/i)=
        ∑ j ∈ range n,ButheNumeric.Pack.digit t (a+(j+1))/i := by
      apply sum_congr rfl
      intro j _
      rw [show a+1+j=a+(j+1) by omega]
    rw [sums,Nat.add_comm]

theorem part_sum (t : ℤ) (a n i : ℕ) (ip : 0 < i) (hi : i≤1000000) (cap : n≤1024) :
    part (word t n a) (mask n) (multiplier i)=∑ j ∈ range n,ButheNumeric.Pack.digit t (a+j)/i := by
  have m : multiplier i ≤ C+1 := Nat.succ_le_succ (Nat.div_le_self C i)
  have eq := parallel_mod (digits t n a) (multiplier i)
    (fun z h => (Nat.mul_le_mul (member_bound t n a z h) m).trans_lt (by decide))
  rw [enc_digits,len_digits,sum_digits t n a i ip hi] at eq
  have small : (∑ j ∈ range n,ButheNumeric.Pack.digit t (a+j)/i)<B-1 := by
    calc (∑ j ∈ range n,ButheNumeric.Pack.digit t (a+j)/i) ≤ ∑ _j ∈ range n,1000000000000 :=
           sum_le_sum (fun j _ => (Nat.div_le_self ..).trans (digit_bound ..))
         _ = n*1000000000000 := by simp
         _ ≤ 1024*1000000000000 := Nat.mul_le_mul_right _ cap
         _ < B-1 := by decide
  rwa [Nat.mod_eq_of_lt small] at eq

theorem signed_digit {d i : ℕ} (lo : 0<d) (hi : d≤R) :
    ((ButheNumeric.Pack.digit 1 d/i:ℕ):ℤ)-((ButheNumeric.Pack.digit (-1) d/i:ℕ):ℤ)=muValue d*((A/d)/i:ℕ) := by
  have h : ButheNumeric.Fast.mu d=muValue d := (ButheNumeric.Fast.mu_eq d).trans rfl
  have t := muValue_correct d lo hi
  rcases moebius_eq_or d with e|e|e <;> simp [ButheNumeric.Pack.digit,h,t,e,A]

theorem signed_part (a n i : ℕ) (ip : 0 < i) (ir : i≤R) (np : 0<a) (endp : a+n≤R+1) (cap : n≤1024) :
    (part (word 1 n a) (mask n) (multiplier i):ℤ) -
      (part (word (-1) n a) (mask n) (multiplier i):ℤ) =
    ∑ j ∈ range n,muValue (a+j)*((A/(a+j))/i:ℕ) := by
  rw [part_sum _ _ _ _ ip ir cap,part_sum _ _ _ _ ip ir cap]
  push_cast
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have lt := mem_range.mp hj
  exact signed_digit (by omega) (by omega)

end ButheAnchor.Seven.PackProof
