import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.R01
-- SPDX-License-Identifier: Apache-2.0
/- Adapted from BlueLinnikTwoPowerShiftsModThreeUnequal at 26e6688ad7eb.
   RidgeOak. Integer tables are written in hexadecimal where shorter. -/

namespace Linnik2.Skew.Band.Sedge.Oak
noncomputable section
open Finset
open Willow

def packed (j : ℕ) := miss j 0 + radix * book j topIndex
def includeStep (z : ℕ) : ℕ → ℕ
 | 0 => z
 | k+1 => includeStep z k ||| (z >>> (30*(k+1)))
def cond (z s d : ℕ) := z &&& includeStep (z >>> (30*s)) d
def linear (x : ℕ) (i r : ℕ) :=
  if i ≠ 0 ∧ x % radix = 0 then full else ((i-2)*full - (r % radix))/(i+1)
def tap (x : ℕ) : ℕ → ℕ × ℕ × ℕ
 | 0 => (x,0,0)
 | i+1 =>
   let q := tap x i
   let m := linear q.1 i q.2.1
   (q.1 >>> 30,(q.2.1 >>> 30) +
     (if 2 ≤ i then full - min m q.2.2 else 0) * (x >>> 30),m)

def payout (z i : ℕ) := (tap z (i+1)).2.2

def descend (j i z : ℕ) : ℕ → ℕ → ℕ
 | 0,_ => 0
 | _+1,0 => 0
 | m+1,t+1 =>
    let a := if t = 0 ∨ i ≤ t+1 then 0
      else if place j (i-(t+1)) then full else min (payout z (t+1)) (payout z t)
    a + descend j i z m t
def piece (j i d y : ℕ) :=
  let z := cond (packed j) (y*d) d
  descend j i z d (i-y*d)
def act (j i d : ℕ) :=
  ((List.range (i / d + 1)).map (piece j i d)).sum / (i+1)
def present (j d : ℕ) := act j (Willow.b j / step) d

end
end Linnik2.Skew.Band.Sedge.Oak

namespace Linnik2.Skew.Band.Sedge.Oak
noncomputable section
open Finset
open Willow


/- Use the exact base-2^30 recurrence. Before the first missing digit in
an initial run of ones, the output remains zero and the register is a
geometric series. After that run, one direct recursion suffices.
The original recurrence and all table entries retain their statements. -/
namespace CheckTable

def limitBits (k : ℕ) := Nat.sub (Nat.shiftLeft 1 (Nat.mul 30 k)) 1
def series (k : ℕ) := Nat.div (limitBits k) 1073741823
def run (z : ℕ) := Bool.rec (motive:=fun _ => ℕ) (Bool.rec (motive:=fun _ => ℕ) (Bool.rec (motive:=fun _ => ℕ) (Bool.rec (motive:=fun _ => ℕ) (Bool.rec (motive:=fun _ => ℕ) (Bool.rec (motive:=fun _ => ℕ) (Bool.rec (motive:=fun _ => ℕ) (0) 20
           (Nat.beq (Nat.land z (limitBits 20)) (series 20))) 38
           (Nat.beq (Nat.land z (limitBits 38)) (series 38))) 64
           (Nat.beq (Nat.land z (limitBits 64)) (series 64))) 88
           (Nat.beq (Nat.land z (limitBits 88)) (series 88))) 120
           (Nat.beq (Nat.land z (limitBits 120)) (series 120))) 160
           (Nat.beq (Nat.land z (limitBits 160)) (series 160))) 212
           (Nat.beq (Nat.land z (limitBits 212)) (series 212))

def init (z k : ℕ) :=
  Nat.shiftRight (Nat.mul (Nat.mul (Nat.shiftRight z 30) 1000000) (series (Nat.sub k 2)))
     (Nat.mul 30 (Nat.sub k 3))
def fold (z k t : ℕ) : ℕ × ℕ :=
   Nat.rec (motive:=fun _ => ℕ × ℕ) (init z k,0) (fun h q =>
   let j := Nat.add h k
   let m := Bool.rec (motive:=fun _ => ℕ)
       (Nat.div (Nat.sub (Nat.mul (Nat.sub j 2) 1000000) (Nat.land q.1 1073741823)) (Nat.succ j))
       (Bool.rec (motive:=fun _ => ℕ) 1000000 0 (Nat.beq j 0))
       (Nat.beq (Nat.land (Nat.shiftRight z (Nat.mul 30 j)) 1073741823) 0)
   (Nat.add (Nat.shiftRight q.1 30) (Nat.mul (Bool.rec (motive:=fun _ => ℕ) 0
     (Nat.sub 1000000 (Nat.sub m (Nat.sub m q.2))) (Nat.ble 2 j)) (Nat.shiftRight z 30)),m)) t
def zFast (z i : ℕ) := fold z (run z) (Nat.sub i (run z))
def fast (z i : ℕ) := Bool.rec (motive:=fun _ => ℕ) (zFast z (i+1)).2 0 (Nat.ble (i+1) (run z))

lemma boolGate (x y : ℕ) (b : Bool) :
    Bool.rec (motive:=fun _ => ℕ) x y b = if b = true then y else x := by
  cases b <;> rfl

lemma mask (x : ℕ) : Nat.land x 1073741823 = x % radix :=
  Nat.and_two_pow_sub_one_eq_mod x 30

lemma move (z i : ℕ) : (tap z i).1 = z >>> (30*i) := by
  induction i with
  | zero => simp [tap]
  | succ i ih => rw [tap];dsimp only;rw [ih, ←Nat.shiftRight_add, Nat.mul_succ]

lemma radix_pos : 0 < radix := by decide

lemma limit_mask (z k : ℕ) :
    Nat.land z (limitBits k) = z % radix ^ k := by
  change z &&& ((1 <<< (30*k))-1) = z % radix ^ k
  rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,pow_mul]
  rfl

lemma series_def (k : ℕ) :
    series k = (radix ^ k - 1)/(radix-1) := by
  change ((1 <<< (30*k))-1) / (radix-1) = _
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]
  rfl

lemma geometric (k : ℕ) : series k * (radix - 1) + 1 = radix^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : (series k * radix + 1)*(radix-1)+1 = radix^(k+1) := by
      rw [pow_succ,←ih]
      unfold radix
      norm_num
      ring
    rw [series_def,←h,Nat.add_sub_cancel,Nat.mul_div_cancel _ (show 0 < radix-1 by decide)]

lemma series_next (k : ℕ) : series (k+1) = 1 + series k * radix := by
  have hh := geometric (k+1)
  rw [pow_succ,←geometric] at hh
  unfold radix at *
  omega

lemma series_tail (k : ℕ) : series (k+1) = series k + radix^k := by
  rw [series_next,←geometric]
  unfold radix
  omega

def Ready (z k : ℕ) : Prop := k ≤ 1000 ∧ z ≡ series k [MOD radix^k]

lemma choice (z k a : ℕ) (hk : k ≤ 1000) (ha : Ready z a) :
    Ready z (Bool.rec (motive:=fun _ => ℕ) a k (Nat.beq (Nat.land z (limitBits k)) (series k))) := by
  simp only [boolGate,Nat.beq_eq,limit_mask]
  split
  · next h =>
    refine ⟨hk,?_⟩
    change z % radix ^ k = series k % radix ^ k
    rw [←h,Nat.mod_mod]
  exact ha

lemma ready (z : ℕ) : Ready z (run z) := by
  unfold run
  repeat' first | apply choice | decide
  exact ⟨by decide,by simp [Nat.ModEq,Nat.mod_one]⟩

lemma Ready.smaller {z k : ℕ} (h : Ready z (k+1)) : Ready z k := by
  refine ⟨by have := h.1;omega,?_⟩
  have a := Nat.ModEq.of_dvd (show radix^k ∣ radix^(k+1) from pow_dvd_pow _ (by omega)) h.2
  rw [series_tail] at a
  simpa only [Nat.ModEq,Nat.add_mod_right] using a

lemma Ready.take {z k : ℕ} (h : Ready z k) {j : ℕ} (hj : j ≤ k) : Ready z j := by
  induction hj with
  | refl => exact h
  | step _ ih => exact ih h.smaller

lemma down {x y a n : ℕ} (ha : a < radix)
    (h : x ≡ a + y * radix [MOD radix^(n+1)]) :
    x / radix ≡ y [MOD radix^n] := by
  unfold Nat.ModEq at *
  rw [pow_succ] at h
  have t := congrArg (· / radix) h
  simp only [Nat.mod_mul_left_div_self,Nat.add_mul_div_right _ _ radix_pos,
    Nat.div_eq_of_lt ha,zero_add] at t
  exact t

lemma Ready.shift {z k : ℕ} (h : Ready z (k+1)) : Ready (z/radix) k := by
  refine ⟨by have := h.1;omega,down (show 1 < radix by decide) ?_⟩
  rw [←series_next]
  exact h.2

lemma Ready.digit {z k : ℕ} (h : Ready z (k+1)) :
    (z >>> (30*k)) % radix = 1 := by
  induction k generalizing z with
  | zero =>
    have hh := h.2
    rw [pow_one] at hh
    rw [Nat.mul_zero,Nat.shiftRight_zero]
    exact hh
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,Nat.shiftRight_add]
    rw [Nat.shiftRight_eq_div_pow z]
    exact ih h.shift

lemma low {x a k : ℕ} (ha : a < radix)
    (h : x ≡ a * series (k+1) [MOD radix^(k+1)]) :
    x % radix = a ∧ x/radix ≡ a * series k [MOD radix^k] := by
  rw [series_next,mul_add,mul_one,←mul_assoc] at h
  have ht := Nat.ModEq.of_dvd (dvd_pow_self radix (by omega : k+1 ≠ 0)) h
  unfold Nat.ModEq at ht
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha] at ht
  exact ⟨ht,down ha h⟩

lemma init_eq (z k : ℕ) : init z k =
    ((z >>> 30)*full*series (k-2)) / radix^(k-3) := by
  change ((z >>> 30)*full*series (k-2)) >>> (30*(k-3)) = _
  rw [Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

lemma init_next (z i : ℕ) :
    init z (i+1) = (init z i >>> 30) + (if 2 ≤ i then full else 0) * (z >>> 30) := by
  rcases i with _|_|_|i
  · simp [init_eq,show series 0 = 0 by rfl]
  · simp [init_eq,show series 0 = 0 by rfl]
  · simp [init_eq,show series 0 = 0 by rfl, show series 1 = 1 by rfl, mul_comm]
  rw [ite_eq_left (by omega),init_eq,init_eq,Nat.shiftRight_eq_div_pow (_ / _),Nat.div_div_eq_div_mul]
  change (z >>> 30) * full * series (i+1+1) / radix^(i+1) =
    (z >>> 30) * full * series (i+1) / (radix^i * radix) + _
  rw [series_tail (i+1),mul_add,Nat.add_mul_div_right _ _ (pow_pos radix_pos _),pow_succ]
  rw [mul_comm full]


lemma update (i : ℕ) :
    (i - 2) * full + (if 2 ≤ i then full else 0) = (i+1-2) * full := by
  unfold full
  split <;> omega

lemma low_ident {z k : ℕ} (h : Ready z k) {i : ℕ} (hi : i ≤ k) :
    (tap z i).2 = (init z i,0) ∧
      init z i ≡ ((i-2)*full) * series (k-i) [MOD radix^(k-i)] := by
  induction i with
  | zero =>
    have he : init z 0 = 0 := by simp [init_eq,show series 0 = 0 by rfl]
    simp [tap,he,Nat.ModEq]
  | succ i ih =>
    obtain ⟨he,hs⟩ := ih (by omega)
    have hb : (i-2)*full < radix := by
      have := h.1
      unfold full radix
      omega
    rw [show k-i=k-(i+1)+1 by omega] at hs
    obtain ⟨d,r⟩ := low hb hs
    have hz := (h.take hi).digit
    have hm : linear (tap z i).1 i (tap z i).2.1 = 0 := by
      rw [linear,move,hz,he]
      simp [d]
    constructor
    · rw [tap]
      dsimp only
      rw [hm,he,init_next]
      simp
    · by_cases hl : k = 0
      · omega
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
      have hd := h.shift.take (show l+1-(i+1) ≤ l by omega)
      have hv := r.add (hd.2.mul_left (if 2 ≤ i then full else 0))
      rw [← add_mul,update] at hv
      rw [init_next,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
      exact hv


lemma fold_eq (z k t : ℕ) (h : Ready z k) :
    fold z k t = (tap z (t+k)).2 := by
  induction t with
  | zero =>
    rw [zero_add,(low_ident h le_rfl).1]
    rfl
  | succ t ih =>
    rw [show t+1+k=t+k+1 by omega,tap]
    unfold fold at *
    simp only [ih]
    simp only [boolGate,mask,Nat.beq_eq,Nat.ble_eq]
    have h : (if (z >>> (30*(t+k))) % radix = 0 then if (t+k) = 0 then 0 else full
      else (((t+k)-2)*full - (tap z (t+k)).2.1 % radix)/((t+k)+1)) = linear (tap z (t+k)).1 (t+k) (tap z (t+k)).2.1 := by
      rw [linear,move]
      generalize t+k = i
      by_cases hi : i = 0
      · subst i
        simp
      simp [hi]
    change (((tap z (t+k)).2.1 >>> 30) + (if 2 ≤ (t+k) then full -
      ((if (z >>> (30*(t+k))) % radix = 0 then if (t+k) = 0 then 0 else full
      else (((t+k)-2)*full - (tap z (t+k)).2.1 % radix)/((t+k)+1)) -
      ((if (z >>> (30*(t+k))) % radix = 0 then if (t+k) = 0 then 0 else full
      else (((t+k)-2)*full - (tap z (t+k)).2.1 % radix)/((t+k)+1)) - (tap z (t+k)).2.2)) else 0) *
        (z >>> 30),
      (if (z >>> (30*(t+k))) % radix = 0 then if (t+k) = 0 then 0 else full
      else (((t+k)-2)*full - (tap z (t+k)).2.1 % radix)/((t+k)+1))) = _
    rw [h,Nat.sub_sub_eq_min]

lemma fast_eq (z i : ℕ) : fast z i = payout z i := by
  unfold fast payout
  simp only [boolGate,Nat.ble_eq]
  split
  · next h => rw [(low_ident (ready z) h).1]
  · next h =>
    rw [zFast,fold_eq _ _ _ (ready z)]
    rw [show Nat.sub (i+1) (run z) + run z = i+1 from Nat.sub_add_cancel (by omega)]
def descendT (j i z : ℕ) : ℕ → ℕ → ℕ
 | 0,_ => 0
 | _+1,0 => 0
 | m+1,t+1 =>
    let a := if t = 0 ∨ i ≤ t+1 then 0
      else if place j (i-(t+1)) then full else min (fast z (t+1)) (fast z t)
    a + descendT j i z m t
def pieceT (j i d y : ℕ) :=
  let z := cond (packed j) (y*d) d
  descendT j i z d (i-y*d)
def actT (j i d : ℕ) :=
  ((List.range (i / d + 1)).map (pieceT j i d)).sum / (i+1)
def presentT (j d : ℕ) := actT j (Willow.b j / step) d

lemma trace_eq (j i z m t : ℕ) : descendT j i z m t = descend j i z m t := by
  induction m generalizing t with
  | zero => rw [descendT,descend]
  | succ m ih =>
    cases t with
    | zero => rw [descendT,descend]
    | succ t => rw [descendT,descend,ih,fast_eq,fast_eq]

lemma run_eq (j d : ℕ) : present j d = presentT j d := by
  have h (j i d : ℕ) : piece j i d = pieceT j i d := by
    funext t
    simp only [piece,pieceT,trace_eq]
  simp only [present,presentT,act,actT,h]

end CheckTable
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem talliesVerified :
((((((present 80 6 = 760962) ∧
(present 81 6 = 755937)) ∧
((present 82 6 = 750850) ∧
((present 83 6 = 746653) ∧
(present 84 6 = 741267)))) ∧
(((present 85 6 = 735831) ∧
((present 86 6 = 731331) ∧
(present 87 6 = 725504))) ∧
((present 88 6 = 719632) ∧
((present 89 6 = 714752) ∧
(present 90 6 = 708382))))) ∧
((((present 91 6 = 701957) ∧
(present 92 6 = 696560)) ∧
((present 93 6 = 689475) ∧
((present 94 6 = 682301) ∧
(present 95 6 = 676142)))) ∧
(((present 96 6 = 667983) ∧
((present 97 6 = 659753) ∧
(present 98 6 = 652468))) ∧
((present 99 6 = 642793) ∧
((present 100 6 = 633016) ∧
(present 101 6 = 624172)))))) ∧
(((((present 102 6 = 612342) ∧
(present 103 6 = 600485)) ∧
((present 104 6 = 589383) ∧
((present 105 6 = 574736) ∧
(present 106 6 = 559917)))) ∧
(((present 107 6 = 545857) ∧
((present 108 6 = 527208) ∧
(present 109 6 = 508399))) ∧
((present 110 6 = 490054) ∧
((present 111 6 = 465878) ∧
(present 112 6 = 441400))))) ∧
((((present 113 6 = 416712) ∧
(present 114 6 = 384345)) ∧
((present 115 6 = 350712) ∧
((present 116 6 = 316013) ∧
(present 117 6 = 269018)))) ∧
(((present 118 6 = 220970) ∧
((present 119 6 = 180504) ∧
(present 120 6 = 127694))) ∧
((present 121 6 = 71718) ∧
((present 122 6 = 39795) ∧
(present 123 6 = 12327))))))) :=
⟨⟨⟨⟨⟨(by rw [CheckTable.run_eq]; decide +kernel),
(by rw [CheckTable.run_eq]; decide +kernel)⟩,
⟨(by rw [CheckTable.run_eq]; decide +kernel),
⟨(by rw [CheckTable.run_eq]; decide +kernel),
(by rw [CheckTable.run_eq]; decide +kernel)⟩⟩⟩,
⟨⟨(by rw [CheckTable.run_eq]; decide +kernel),
⟨(by rw [CheckTable.run_eq]; decide +kernel),
(by rw [CheckTable.run_eq]; decide +kernel)⟩⟩,
⟨(by rw [CheckTable.run_eq]; decide +kernel),
⟨(by rw [CheckTable.run_eq]; decide +kernel),
(by rw [CheckTable.run_eq]; decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨(by rw [CheckTable.run_eq]; decide +kernel),
(by rw [CheckTable.run_eq]; decide +kernel)⟩,
⟨(by rw [CheckTable.run_eq]; decide +kernel),
⟨(by rw [CheckTable.run_eq]; decide +kernel),
(by rw [CheckTable.run_eq]; decide +kernel)⟩⟩⟩,
⟨⟨(by rw [CheckTable.run_eq]; decide +kernel),
⟨(by rw [CheckTable.run_eq]; decide +kernel),
(by rw [CheckTable.run_eq]; decide +kernel)⟩⟩,
⟨(by rw [CheckTable.run_eq]; decide +kernel),
⟨(by rw [CheckTable.run_eq]; decide +kernel),
(by rw [CheckTable.run_eq]; decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(by rw [CheckTable.run_eq]; decide +kernel),
(by rw [CheckTable.run_eq]; decide +kernel)⟩,
⟨(by rw [CheckTable.run_eq]; decide +kernel),
⟨(by rw [CheckTable.run_eq]; decide +kernel),
(by rw [CheckTable.run_eq]; decide +kernel)⟩⟩⟩,
⟨⟨(by rw [CheckTable.run_eq]; decide +kernel),
⟨(by rw [CheckTable.run_eq]; decide +kernel),
(by rw [CheckTable.run_eq]; decide +kernel)⟩⟩,
⟨(by rw [CheckTable.run_eq]; decide +kernel),
⟨(by rw [CheckTable.run_eq]; decide +kernel),
(by rw [CheckTable.run_eq]; decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨(by rw [CheckTable.run_eq]; decide +kernel),
(by rw [CheckTable.run_eq]; decide +kernel)⟩,
⟨(by rw [CheckTable.run_eq]; decide +kernel),
⟨(by rw [CheckTable.run_eq]; decide +kernel),
(by rw [CheckTable.run_eq]; decide +kernel)⟩⟩⟩,
⟨⟨(by rw [CheckTable.run_eq]; decide +kernel),
⟨(by rw [CheckTable.run_eq]; decide +kernel),
(by rw [CheckTable.run_eq]; decide +kernel)⟩⟩,
⟨(by rw [CheckTable.run_eq]; decide +kernel),
⟨(by rw [CheckTable.run_eq]; decide +kernel),
(by rw [CheckTable.run_eq]; decide +kernel)⟩⟩⟩⟩⟩⟩

theorem count80 : present 80 6 = 760962 := talliesVerified.1.1.1.1.1
theorem count81 : present 81 6 = 755937 := talliesVerified.1.1.1.1.2
theorem count82 : present 82 6 = 750850 := talliesVerified.1.1.1.2.1
theorem count83 : present 83 6 = 746653 := talliesVerified.1.1.1.2.2.1
theorem count84 : present 84 6 = 741267 := talliesVerified.1.1.1.2.2.2
theorem count85 : present 85 6 = 735831 := talliesVerified.1.1.2.1.1
theorem count86 : present 86 6 = 731331 := talliesVerified.1.1.2.1.2.1
theorem count87 : present 87 6 = 725504 := talliesVerified.1.1.2.1.2.2
theorem count88 : present 88 6 = 719632 := talliesVerified.1.1.2.2.1
theorem count89 : present 89 6 = 714752 := talliesVerified.1.1.2.2.2.1
theorem count90 : present 90 6 = 708382 := talliesVerified.1.1.2.2.2.2
theorem count91 : present 91 6 = 701957 := talliesVerified.1.2.1.1.1
theorem count92 : present 92 6 = 696560 := talliesVerified.1.2.1.1.2
theorem count93 : present 93 6 = 689475 := talliesVerified.1.2.1.2.1
theorem count94 : present 94 6 = 682301 := talliesVerified.1.2.1.2.2.1
theorem count95 : present 95 6 = 676142 := talliesVerified.1.2.1.2.2.2
theorem count96 : present 96 6 = 667983 := talliesVerified.1.2.2.1.1
theorem count97 : present 97 6 = 659753 := talliesVerified.1.2.2.1.2.1
theorem count98 : present 98 6 = 652468 := talliesVerified.1.2.2.1.2.2
theorem count99 : present 99 6 = 642793 := talliesVerified.1.2.2.2.1
theorem count100 : present 100 6 = 633016 := talliesVerified.1.2.2.2.2.1
theorem count101 : present 101 6 = 624172 := talliesVerified.1.2.2.2.2.2
theorem count102 : present 102 6 = 612342 := talliesVerified.2.1.1.1.1
theorem count103 : present 103 6 = 600485 := talliesVerified.2.1.1.1.2
theorem count104 : present 104 6 = 589383 := talliesVerified.2.1.1.2.1
theorem count105 : present 105 6 = 574736 := talliesVerified.2.1.1.2.2.1
theorem count106 : present 106 6 = 559917 := talliesVerified.2.1.1.2.2.2
theorem count107 : present 107 6 = 545857 := talliesVerified.2.1.2.1.1
theorem count108 : present 108 6 = 527208 := talliesVerified.2.1.2.1.2.1
theorem count109 : present 109 6 = 508399 := talliesVerified.2.1.2.1.2.2
theorem count110 : present 110 6 = 490054 := talliesVerified.2.1.2.2.1
theorem count111 : present 111 6 = 465878 := talliesVerified.2.1.2.2.2.1
theorem count112 : present 112 6 = 441400 := talliesVerified.2.1.2.2.2.2
theorem count113 : present 113 6 = 416712 := talliesVerified.2.2.1.1.1
theorem count114 : present 114 6 = 384345 := talliesVerified.2.2.1.1.2
theorem count115 : present 115 6 = 350712 := talliesVerified.2.2.1.2.1
theorem count116 : present 116 6 = 316013 := talliesVerified.2.2.1.2.2.1
theorem count117 : present 117 6 = 269018 := talliesVerified.2.2.1.2.2.2
theorem count118 : present 118 6 = 220970 := talliesVerified.2.2.2.1.1
theorem count119 : present 119 6 = 180504 := talliesVerified.2.2.2.1.2.1
theorem count120 : present 120 6 = 127694 := talliesVerified.2.2.2.1.2.2
theorem count121 : present 121 6 = 71718 := talliesVerified.2.2.2.2.1
theorem count122 : present 122 6 = 39795 := talliesVerified.2.2.2.2.2.1
theorem count123 : present 123 6 = 12327 := talliesVerified.2.2.2.2.2.2

end
end Linnik2.Skew.Band.Sedge.Oak
