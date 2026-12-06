import PackedCode
import Mathlib

open ButheNumeric.Pack
namespace ButheAnchor.Seven.PackProof

private theorem low_word (a b : ℕ) (lt : a<B) : (a+B*b)%B=a := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
private theorem high_word (a b : ℕ) (lt : a<B) : (a+B*b)/B=b := by
  rw [Nat.add_mul_div_left _ _ (by decide : 0<B),Nat.div_eq_of_lt lt,Nat.zero_add]

theorem extract_word (a b m : ℕ) (lt : a<B) :
    extract (a+B*b) ((S-1)+B*m)= a/C+B*extract b m := by
  let z := extract (a+B*b) ((S-1)+B*m)
  have sm : S∣B := ⟨C,by decide⟩
  have lo : z%B=a/C := by
    dsimp only [z,extract]
    rw [Nat.and_mod_two_pow,low_word _ _ (by decide : S-1<B),
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ sm,Nat.shiftRight_eq_div_pow]
    rw [←Nat.mod_mul_right_div_self (a+B*b) C S,show C*S=B by decide,low_word _ _ lt]
  have hi : z/B=extract b m := by
    dsimp only [z,extract]
    rw [Nat.and_div_two_pow,high_word _ _ (by decide : S-1<B)]
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
       Nat.mul_comm C B,←Nat.div_div_eq_div_mul,high_word _ _ lt]
  exact (Nat.mod_add_div z B).symm.trans (by rw [lo,hi])

private theorem fold_mod (a b : ℕ) : (a+B*b)%(B-1)=(a+b)%(B-1) := by
  have h : B=1+(B-1) := by decide
  have e : a+B*b=(a+b)+(B-1)*b := by conv_lhs => rw [h,Nat.add_mul,Nat.one_mul,←Nat.add_assoc]
  rw [e,Nat.add_mul_mod_self_left]

theorem parallel_mod (xs : List ℕ) (l : ℕ) (size : ∀ a∈xs,a*l<B) :
    part (encoded xs) (mask xs.length) l = ((xs.map (fun a => a*l/C)).sum)%(B-1) := by
  induction xs with
  | nil => simp [encoded,mask,part,extract]
  | cons a xs ih =>
    have ast := size a (by simp)
    have sub := ih (fun u h => size u (by simp [h]))
    simp only [part] at sub ⊢
    simp only [List.length_cons,encoded,mask,List.map_cons,List.sum_cons,Nat.add_mul,Nat.mul_assoc]
    rw [extract_word _ _ _ ast,fold_mod,Nat.add_mod,sub,←Nat.add_mod]

theorem reciprocal_floor {a i : ℕ} (ip : 0 < i) (safe : a*i<C) :
    a*multiplier i/C=a/i := by
  let m := multiplier i
  have upper : i*m≤C+i := by
    have h := Nat.div_mul_le_self C i
    dsimp only [m,multiplier]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm i (C/i)]
    omega
  have lower : C ≤ i*m := by
    have t:=Nat.mod_add_div C i
    have h:=Nat.mod_lt C ip
    dsimp only [m,multiplier]; rw [Nat.mul_add,Nat.mul_one]; omega
  have r : a < i*(a/i+1) := by
    have t:=Nat.mod_add_div a i
    have h:=Nat.mod_lt a ip
    rw [Nat.mul_add,Nat.mul_one]; omega
  apply Nat.div_eq_of_lt_le
  · calc a/i*C ≤ a/i*(i*m) := Nat.mul_le_mul_left _ lower
         _ = (a/i*i)*m := by ac_rfl
         _ ≤ a*m := Nat.mul_le_mul_right _ (Nat.div_mul_le_self a i)
  · apply Nat.lt_of_mul_lt_mul_left (a:=i)
    calc i*(a*m) = a*(i*m) := by ac_rfl
         _ ≤ a*(C+i) := Nat.mul_le_mul_left _ upper
         _ = a*C+a*i := Nat.mul_add ..
         _ < (a+1)*C := by rw [Nat.add_mul,Nat.one_mul]; omega
         _ ≤ (i*(a/i+1))*C := Nat.mul_le_mul_right _ r
         _ = i*((a/i+1)*C) := by ac_rfl

end ButheAnchor.Seven.PackProof
