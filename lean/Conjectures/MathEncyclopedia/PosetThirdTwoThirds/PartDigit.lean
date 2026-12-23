import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.Packet
import Mathlib

/- Digit -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

def radix := 2^808
theorem radix_pos : 0 < radix := by unfold radix; positivity
theorem low_pos : 0 < low := by decide

def chunk (x i : ℕ) : ℕ := x / radix^i
def digit (x i : ℕ) : ℕ := chunk x i % radix

theorem digit_lt (x i : ℕ) : digit x i < radix := Nat.mod_lt _ radix_pos

theorem chunk_zero (x : ℕ) : chunk x 0 = x := by simp [chunk]

theorem chunk_succ (x i : ℕ) : chunk x (i+1) = chunk x i / radix := by
  rw [chunk,chunk,Nat.div_div_eq_div_mul,pow_succ]

theorem chunk_split (x i : ℕ) :
    chunk x i = digit x i + radix * chunk x (i+1) := by
  rw [chunk_succ]
  exact (Nat.mod_add_div _ _).symm

theorem val_place (x i : ℕ) : place (spot i) x = x * radix^i := by
  change x <<< (i * 808) = x * (2^808)^i
  rw [Nat.shiftLeft_eq,mul_comm i,pow_mul]

theorem val_chunk (x i : ℕ) : chunk x i = Nat.shiftRight x (spot i) := by
  change x / (2^808)^i = x >>> (i*808)
  rw [Nat.shiftRight_eq_div_pow,mul_comm i,pow_mul]

theorem unit_add (h : x % radix + y % radix < radix) :
    (x+y)/radix = x/radix + y/radix := by
  have he : x+y = x % radix + y % radix + radix*(x/radix+y/radix) := by
    rw [mul_add,add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]
  rw [he,Nat.add_mul_div_left _ _ radix_pos,Nat.div_eq_of_lt h,zero_add]

theorem unit_mul (h : a*(x % radix) < radix) : (a*x)/radix = a*(x/radix) := by
  have he : a*x = a*(x % radix) + radix*(a*(x/radix)) := by
    rw [mul_left_comm radix,← mul_add,Nat.mod_add_div]
  rw [he,Nat.add_mul_div_left _ _ radix_pos,Nat.div_eq_of_lt h,zero_add]

theorem chunk_add (h : ∀ j < i, digit x j + digit y j < radix) :
    chunk (x+y) i = chunk x i + chunk y i := by
  induction i with
  | zero => simp only [chunk_zero]
  | succ i ih =>
    rw [chunk_succ,ih (fun j hj => h _ (by omega)),chunk_succ x,chunk_succ y]
    exact unit_add (h _ (Nat.lt_succ_self i))

theorem chunk_mul (h : ∀ j < i, a * digit x j < radix) :
    chunk (a*x) i = a * chunk x i := by
  induction i with
  | zero => simp only [chunk_zero]
  | succ i ih =>
    rw [chunk_succ,ih (fun j hj => h _ (by omega)),chunk_succ x]
    exact unit_mul (h _ (Nat.lt_succ_self i))

theorem digit_add (hi : i < m) (h : ∀ j < m, digit x j + digit y j < radix) :
    digit (x+y) i = digit x i + digit y i := by
  rw [digit,chunk_add (fun j hj => h j (hj.trans hi)),Nat.add_mod]
  exact Nat.mod_eq_of_lt (h i hi)

theorem digit_mul (hi : i < m) (h : ∀ j < m, a * digit x j < radix) :
    digit (a*x) i = a * digit x i := by
  rw [digit,chunk_mul (fun j hj => h j (hj.trans hi)),← Nat.mul_mod_mod]
  exact Nat.mod_eq_of_lt (h i hi)

theorem unit_sub (he : y ≤ x) (h : y % radix ≤ x % radix) :
    x-y = x % radix - y % radix + radix*(x/radix-y/radix) := by
  have e := Nat.div_le_div_right (c := radix) he
  rw [Nat.mul_sub]
  have hl := Nat.mul_le_mul_left radix e
  have ha := Nat.mod_add_div x radix
  have hb := Nat.mod_add_div y radix
  omega

theorem chunk_sub (he : y ≤ x) (h : ∀ j < i, digit y j ≤ digit x j) :
    chunk (x-y) i = chunk x i - chunk y i := by
  induction i with
  | zero => simp only [chunk_zero]
  | succ i ih =>
    have hl : chunk y i ≤ chunk x i := Nat.div_le_div_right he
    rw [chunk_succ,ih (fun j hj => h _ (by omega)),chunk_succ x,chunk_succ y,
      unit_sub hl (h _ (Nat.lt_succ_self i)),Nat.add_mul_div_left _ _ radix_pos,
      Nat.div_eq_of_lt ((Nat.sub_le _ _).trans_lt (Nat.mod_lt _ radix_pos)),zero_add]

theorem digit_sub (hi : i < m) (he : y ≤ x) (h : ∀ j < m, digit y j ≤ digit x j) :
    digit (x-y) i = digit x i - digit y i := by
  have hl : chunk y i ≤ chunk x i := Nat.div_le_div_right he
  rw [digit,chunk_sub he (fun j hj => h j (hj.trans hi)),unit_sub hl (h i hi),
    Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt (digit_lt x i))

theorem by_digits (hy : y < radix^m) (h : ∀ j < m, digit y j ≤ digit x j) : y ≤ x := by
  suffices he : ∀ i ≤ m, chunk y i ≤ chunk x i by simpa only [chunk_zero] using he 0 (Nat.zero_le _)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => rw [chunk,Nat.div_eq_of_lt hy];exact Nat.zero_le _
  | of_succ i hi ih =>
    rw [chunk_split y i,chunk_split x i]
    exact Nat.add_le_add (h i hi) (Nat.mul_le_mul_left _ ih)

end Balance.Packet
end
end

/- DigitMask -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

theorem val_lo (k : ℕ) : lo k = 2^k - 1 := by
  change 1 <<< k - 1 = _
  rw [Nat.shiftLeft_eq,one_mul]

theorem val_coef (n : ℕ) : coef n = low*n := by
  change n <<< 244 = _
  rw [Nat.shiftLeft_eq,mul_comm]
  rfl

theorem val_pair (x y : ℕ) : pair x y = x + low*y := by
  change x + coef y = _
  rw [val_coef]

theorem val_holds : holds x y = true ↔ x &&& y = x := by
  unfold holds
  rw [Nat.beq_eq]
  rfl

theorem val_dis : dis x y = true ↔ x &&& y = 0 := by
  unfold dis
  rw [Nat.beq_eq]
  rfl

theorem digit_and (x y i : ℕ) :
    digit (x &&& y) i = digit x i &&& digit y i := by
  simp only [digit,chunk,radix,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem digit_or (x y i : ℕ) :
    digit (x ||| y) i = digit x i ||| digit y i := by
  simp only [digit,chunk,radix,← pow_mul,Nat.or_div_two_pow,Nat.or_mod_two_pow]

theorem digit_xor (x y i : ℕ) :
    digit (x ^^^ y) i = digit x i ^^^ digit y i := by
  simp only [digit,chunk,radix,← pow_mul,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

theorem digit_holds (h : holds x y = true) (i : ℕ) :
    digit x i &&& digit y i = digit x i := by
  rw [← digit_and,val_holds.mp h]

theorem digit_zero (i : ℕ) : digit 0 i = 0 := by simp [digit,chunk]

def left (x : ℕ) := x % low
def right (x : ℕ) := x / low % low
def short (x : ℕ) := x % (low*low)

theorem left_lt (x : ℕ) : left x < low := Nat.mod_lt _ low_pos
theorem right_lt (x : ℕ) : right x < low := Nat.mod_lt _ low_pos

theorem short_split (x : ℕ) : short x = left x + low*right x := by
  have hs := Nat.mod_add_div (short x) low
  rw [short,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mod_mul_right_div_self] at hs
  exact hs.symm

theorem width_low : low*low = 2^488 := (pow_add 2 244 244).symm
theorem short_dvd : low*low ∣ radix := by
  rw [width_low]
  exact Nat.pow_dvd_pow 2 (by decide : 488 ≤ 808)

theorem short_digit (x i : ℕ) : short (digit x i) = getCell x (spot i) := by
  rw [short,digit,Nat.mod_mod_of_dvd _ short_dvd,val_chunk,getCell,width_low]
  exact (Nat.and_two_pow_sub_one_eq_mod _ _).symm

theorem left_digit (x i : ℕ) : left (digit x i) = getU x (spot i) := by
  rw [left,digit,Nat.mod_mod_of_dvd _ ((dvd_mul_right low low).trans short_dvd),val_chunk,getU]
  exact (Nat.and_two_pow_sub_one_eq_mod _ _).symm

theorem right_digit (x i : ℕ) : right (digit x i) = getV x (spot i) := by
  rw [right,← Nat.mod_mul_right_div_self,digit,Nat.mod_mod_of_dvd _ short_dvd,
    Nat.mod_mul_right_div_self,val_chunk]
  change (x >>> spot i)/2^244 % 2^244 = (x >>> (spot i + 244)) &&& (2^244 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
    ← pow_add,Nat.shiftRight_eq_div_pow]

theorem left_pair (hx : x < low) (y : ℕ) : left (pair x y) = x := by
  rw [left,val_pair,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]

theorem right_pair (hx : x < low) (hy : y < low) : right (pair x y) = y := by
  rw [right,val_pair,Nat.add_mul_div_left _ _ low_pos,Nat.div_eq_of_lt hx,zero_add,
    Nat.mod_eq_of_lt hy]

theorem short_pair (hx : x < low) (hy : y < low) : short (pair x y) = pair x y := by
  rw [short_split,left_pair hx,right_pair hx hy,val_pair]

end Balance.Packet
end
end

/- DigitPlace -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

theorem digit_cons (ha : a < radix) (x : ℕ) :
    digit (a + radix*x) 0 = a := by
  rw [digit,chunk_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]

theorem digit_tail (ha : a < radix) (x i : ℕ) :
    digit (a + radix*x) (i+1) = digit x i := by
  rw [digit,digit,chunk,chunk,pow_succ',← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ radix_pos,Nat.div_eq_of_lt ha,zero_add]

set_option maxRecDepth 4096 in
theorem val_ones (m : ℕ) : ones (m+1) = 1 + radix*ones m := by
  change 1 + (ones m <<< 808) = _
  rw [Nat.shiftLeft_eq,mul_comm]
  rfl

theorem one_lt_radix : 1 < radix := by decide +kernel

theorem digit_ones (hi : i < m) : digit (ones m) i = 1 := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rw [val_ones]
    cases i with
    | zero => exact digit_cons one_lt_radix _
    | succ i => rw [digit_tail one_lt_radix,ih (by omega)]

theorem digit_repeat (hi : i < m) (ha : a < radix) :
    digit (ones m * a) i = a := by
  rw [mul_comm,digit_mul hi (fun j hj => by rwa [digit_ones hj,mul_one]),digit_ones hi,mul_one]

set_option maxRecDepth 4096 in
theorem repeat_small (m : ℕ) (ha : a < radix) : ones m * a < radix^m := by
  induction m with
  | zero => change 0*a < radix^0; rw [zero_mul,pow_zero]; exact zero_lt_one
  | succ m ih =>
    rw [val_ones,add_mul,one_mul,mul_assoc,pow_succ']
    have h := Nat.mul_le_mul_left radix ih
    rw [Nat.mul_succ] at h
    omega

theorem digit_place (ha : a < radix) (i j : ℕ) :
    digit (place (spot i) a) j = if i = j then a else 0 := by
  rw [val_place]
  induction i generalizing j with
  | zero =>
    rw [pow_zero,mul_one]
    cases j with
    | zero => rw [digit,chunk_zero,Nat.mod_eq_of_lt ha,ite_eq_left rfl]
    | succ j =>
      rw [digit,chunk,pow_succ',← Nat.div_div_eq_div_mul,
        Nat.div_eq_of_lt ha,Nat.zero_div,Nat.zero_mod,ite_eq_right (Nat.zero_ne_add_one _)]
  | succ i ih =>
    rw [pow_succ',mul_left_comm,← zero_add (radix * (a * radix^i))]
    cases j with
    | zero => rw [digit_cons radix_pos,ite_eq_right (Nat.succ_ne_zero _)]
    | succ j => rw [digit_tail radix_pos,ih];simp

end Balance.Packet
end
end

/- DigitSlim -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

theorem two_pow (h : i ≤ j) : 2^i ≤ 2^j := Nat.pow_le_pow_right (by decide) h
theorem two_pow_pos (i : ℕ) : 0 < 2^i := Nat.pow_pos (by decide)

theorem lt_low (h : i ≤ 244) : 2^i ≤ low := two_pow h
theorem lt_radix (h : i ≤ 808) : 2^i ≤ radix := two_pow h

theorem lo_lt (i : ℕ) : lo i < 2^i := by
  rw [val_lo]
  exact Nat.sub_lt (two_pow_pos _) zero_lt_one

theorem pair_bound (hx : x < low) (hy : y < 2^i) : pair x y < 2^(244+i) := by
  rw [val_pair,pow_add]
  have h := Nat.mul_le_mul_left low hy
  rw [Nat.mul_succ] at h
  change x + low*y < low*2^i
  omega

theorem pair_short (hx : x < low) (hy : y < low) : pair x y < low*low := by
  rw [width_low]
  exact pair_bound (i := 244) hx hy

theorem and_left (x y : ℕ) : left (x &&& y) = left x &&& left y := Nat.and_mod_two_pow
theorem and_right (x y : ℕ) : right (x &&& y) = right x &&& right y := by
  rw [right,low,Nat.and_div_two_pow,Nat.and_mod_two_pow]
  rfl

theorem val_short (h : x < low*low) : x = pair (left x) (right x) := by
  rw [val_pair,← short_split]
  exact (Nat.mod_eq_of_lt h).symm

structure Slim (x a b : ℕ) : Prop where
  small : x < low*low
  fst : left x < 2^a
  snd : right x < 2^b

theorem Slim.eq (h : Slim x a b) : x = pair (left x) (right x) := val_short h.small

theorem Slim.lt (h : Slim x a b) : x < 2^(244+b) :=
  h.eq.symm ▸ pair_bound (left_lt x) h.snd

theorem Slim.holds (h : x &&& pair (lo a) (lo b) = x) (ha : a ≤ 244) (hb : b ≤ 244) :
    Slim x a b := by
  have h₁ := (lo_lt a).trans_le (lt_low ha)
  have h₂ := (lo_lt b).trans_le (lt_low hb)
  constructor
  · exact (show x ≤ pair (lo a) (lo b) from h ▸ Nat.and_le_right (n := x)).trans_lt
      (pair_short h₁ h₂)
  · have he := congrArg left h
    rw [and_left,left_pair h₁] at he
    exact (show left x ≤ lo a from he ▸ Nat.and_le_right (n := left x)).trans_lt (lo_lt a)
  · have he := congrArg right h
    rw [and_right,right_pair h₁ h₂] at he
    exact (show right x ≤ lo b from he ▸ Nat.and_le_right (n := right x)).trans_lt (lo_lt b)

def Bound (m z a b : ℕ) := ∀ i < m, Slim (digit z i) a b

theorem of_mask (hz : holds z (ones m * pair (lo a) (lo b)) = true)
    (ha : a ≤ 244) (hb : b ≤ 244) : Bound m z a b := by
  intro i hi
  have hl := (pair_short ((lo_lt _).trans_le (lt_low ha))
    ((lo_lt _).trans_le (lt_low hb))).trans_le (show low*low ≤ radix by rw [width_low];exact lt_radix (by decide))
  have he := digit_holds hz i
  rw [digit_repeat hi hl] at he
  exact Slim.holds he ha hb

theorem of_scalar (hz : holds z (ones m * lo a) = true)
    (ha : a ≤ 808) (hi : i < m) : digit z i < 2^a := by
  have he := digit_holds hz i
  rw [digit_repeat hi ((lo_lt a).trans_le (lt_radix ha))] at he
  exact (show digit z i ≤ lo a from he ▸ Nat.and_le_right (n := digit z i)).trans_lt (lo_lt _)

end Balance.Packet
end
end

/- MatrixStep -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Finset
open scoped Classical
noncomputable section
namespace Balance.Matrix
variable {α : Type} [SemilatticeSup α]

abbrev Pair := ℝ × ℝ
abbrev Vec (α : Type) := α → Pair

def shift : ℝ := 2^96
def score (x : Pair) := x.2 - shift * x.1
def combine (x y : Pair) : Pair := (x.1*y.1, x.2*y.1+x.1*y.2)
def Safe (x : Pair) := 0 ≤ x.1 ∧ 0 ≤ score x

theorem score_add (x y : Pair) : score (x+y) = score x + score y := by
  simp only [score,Prod.fst_add,Prod.snd_add]
  ring

theorem combine_add (x y z : Pair) : combine x (y+z) = combine x y + combine x z := by
  ext <;> simp [combine] <;> ring

theorem combine_zero (x : Pair) : combine x 0 = 0 := by simp [combine]
theorem zero_combine (x : Pair) : combine 0 x = 0 := by simp [combine]

theorem safe_zero : Safe 0 := by simp [Safe,score]

theorem Safe.add {x y : Pair} (hx : Safe x) (hy : Safe y) : Safe (x+y) :=
  ⟨add_nonneg hx.1 hy.1,(score_add x y).symm ▸ add_nonneg hx.2 hy.2⟩

theorem Safe.send {x y : Pair} (hx : 0 ≤ x) (hy : Safe y) : Safe (combine x y) := by
  have he : score (combine x y) = x.2*y.1+x.1*score y := by
    unfold score combine
    dsimp
    ring
  refine ⟨mul_nonneg hx.1 hy.1,?_⟩
  rw [he]
  exact add_nonneg (mul_nonneg hx.2 hy.1) (mul_nonneg hx.1 hy.2)

structure Table (α : Type) [SemilatticeSup α] where
  keys : Finset α
  top : α
  at_top : top ∈ keys
  bounded : ∀ a ∈ keys, a ≤ top
  joins : ∀ a ∈ keys, ∀ b ∈ keys, a ⊔ b ∈ keys
  entry : α → α → Pair
  nonneg : ∀ a ∈ keys, ∀ b ∈ keys, a ≤ b → 0 ≤ entry a b
  diagonal : ∀ a ∈ keys, (entry a a).1 = 0
  last : entry top top = 0

def choose (k : α) (x : Vec α) : Vec α := fun a => if k ≤ a then x a else 0
theorem choose_add (k : α) (x y : Vec α) : choose k (x+y) = choose k x + choose k y := by
  ext a <;> simp only [choose,Pi.add_apply] <;> split <;> simp

namespace Table
variable (D : Table α) {x y : Vec α} {k h : α} {w : List α}

def action (x : Vec α) : Vec α :=
  fun h => ∑ j ∈ D.keys with j ≤ h, combine (D.entry j h) (x j)

def diff (k : α) (x : Vec α) : Vec α := D.action (choose k x)
def step (k : α) (x : Vec α) : Vec α := choose k x + D.diff k x
def output : List α → Vec α → ℝ
  | [], x => score (x D.top)
  | k::w, x => output w (D.step k x)

def sorted (w : List α) := w.Pairwise (· ≤ ·) ∧ ∀ k ∈ w, k ∈ D.keys
def covers (x : Vec α) (c : ℝ) := ∀ w, D.sorted w → c ≤ D.output w x
def supported (b : α) (x : Vec α) := ∀ k ∈ D.keys, ¬ b ≤ k → x k = 0
def stable (x : Vec α) := ∀ k ∈ D.keys, Safe (x k)
def regular (x : Vec α) := ∀ k ∈ D.keys, 0 ≤ (x k).1

theorem action_add (x y : Vec α) : D.action (x+y) = D.action x + D.action y := by
  funext a
  simp only [action,Pi.add_apply,combine_add,sum_add_distrib]

theorem diff_add (k : α) (x y : Vec α) : D.diff k (x+y) = D.diff k x + D.diff k y := by
  rw [diff,diff,diff,choose_add,D.action_add]

theorem step_add (k : α) (x y : Vec α) : D.step k (x+y) = D.step k x + D.step k y := by
  rw [step,step,step,choose_add,D.diff_add]
  abel

theorem output_add (w : List α) (x y : Vec α) :
    D.output w (x+y) = D.output w x + D.output w y := by
  induction w generalizing x y with
  | nil => exact score_add .. 
  | cons a w ih => rw [output,output,output,D.step_add,ih]

theorem congr_action (he : ∀ a ∈ D.keys, x a = y a) : D.action x = D.action y := by
  funext k
  exact sum_congr rfl fun a ha => by rw [he a (mem_filter.mp ha).1]

theorem congr_output (he : ∀ a ∈ D.keys, x a = y a) (w : List α) :
    D.output w x = D.output w y := by
  induction w generalizing x y with
  | nil => rw [output,output,he D.top D.at_top]
  | cons a w ih =>
    have hh : ∀ b ∈ D.keys, choose a x b = choose a y b :=
      fun b hb => by rw [choose,choose,he _ hb]
    rw [output,output]
    apply ih
    intro b hb
    rw [step,step,diff,diff,D.congr_action hh,Pi.add_apply,Pi.add_apply,hh b hb]

theorem choose_output (hk : k ∈ D.keys) (h : ∀ a ∈ w, k ≤ a) :
    D.output w (choose k x) = D.output w x := by
  cases w with
  | nil => rw [output,output,choose,ite_eq_left (D.bounded k hk)]
  | cons a w =>
    have he : choose a (choose k x) = choose a x := by
      funext j
      by_cases ha : a ≤ j
      · simp only [choose,ha,(h a (by simp)).trans ha,ite_true]
      · simp only [choose,ha,ite_false]
    rw [output,output,step,step,diff,diff,he]

end Table

end Balance.Matrix
end
end

/- DigitPads -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix

def padded (m : ℕ) (l : List Tree) : Context :=
  ⟨l,(pads m).valid,(pads m).mask,(pads m).umask,(pads m).mark,(pads m).high⟩

theorem mask_valid (h : holds z (pads m).valid = true) : Bound m z 96 198 :=
  of_mask h (by decide) (by decide)
theorem mask_path (h : holds z (pads m).path = true) : Bound m z 30 138 :=
  of_mask h (by decide) (by decide)
theorem mask_nm (h : holds z (pads m).nm = true) : Bound m z 30 110 :=
  of_mask h (by decide) (by decide)
theorem mask_bm (h : holds z (pads m).bm = true) (hi : i < m) : digit z i < 2^110 :=
  of_scalar h (by decide) hi

theorem width_le : low*low ≤ radix := by rw [width_low];exact lt_radix (by decide)
theorem low_le : low ≤ radix := lt_radix (by decide)
theorem offset_lt : offset ≤ low := lt_low (by decide)
theorem one_lt_low : 1 < low := by decide +kernel

theorem digit_cut (hi : i < m) (x : ℕ) :
    digit (x &&& (pads m).mask) i = short (digit x i) := by
  rw [digit_and]
  change _ &&& digit (ones m * lo 488) i = _
  rw [digit_repeat hi ((lo_lt _).trans_le (lt_radix (by decide))),val_lo,
    Nat.and_two_pow_sub_one_eq_mod,short,width_low]

theorem digit_umask (hi : i < m) :
    digit (pads m).umask i = lo 96 :=
  digit_repeat hi ((lo_lt _).trans_le (lt_radix (by decide)))

theorem digit_masked (hi : i < m) (hu : left (digit x i) < offset) :
    digit (x &&& (pads m).umask) i = left (digit x i) := by
  rw [digit_and,digit_umask hi,val_lo,Nat.and_two_pow_sub_one_eq_mod]
  have hd : 2^96 ∣ low := Nat.pow_dvd_pow 2 (by decide : 96 ≤ 244)
  rw [← Nat.mod_mod_of_dvd _ hd]
  exact Nat.mod_eq_of_lt hu

theorem digit_mark (hi : i < m) : digit (pads m).mark i = 2^442 := by
  change digit (ones m <<< 442) i = _
  rw [Nat.shiftLeft_eq]
  exact digit_repeat hi (Nat.pow_lt_pow_right (by decide) (by decide : 442 < 808))

def point (x : ℕ) : Pair := (left x,right x)
def read (z i : ℕ) := point (digit z i)
def atSpot (z p : ℕ) : Pair := (getU z p,getV z p)

theorem point_pair (hx : x < low) (hy : y < low) : point (pair x y) = ((x:ℝ),(y:ℝ)) := by
  rw [point,left_pair hx,right_pair hx hy]

theorem read_eq (z i : ℕ) : read z i = atSpot z (spot i) := by
  rw [read,point,left_digit,right_digit,atSpot]

theorem read_zero (i : ℕ) : read 0 i = 0 := by
  simp [read,point,digit_zero,left,right]

theorem read_cell (h : Slim (digit z i) a b) : getCell z (spot i) = digit z i := by
  rw [← short_digit]
  exact Nat.mod_eq_of_lt h.small

theorem read_nonneg (x i : ℕ) : 0 ≤ read x i := by
  constructor <;> simp [read,point]

theorem val_shift : shift = (offset : ℝ) := by norm_num [shift,offset]

end Balance.Packet
end
end

/- DigitDual -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix

def Pieces (x a b : ℕ) := ∃ t, x = (a + low*b) + (low*low)*t

theorem pieces (x : ℕ) : Pieces x (left x) (right x) := by
  refine ⟨x/(low*low),?_⟩
  rw [← short_split]
  exact (Nat.mod_add_div _ _).symm

theorem Pieces.add (hx : Pieces x a b) (hy : Pieces y c d) : Pieces (x+y) (a+c) (b+d) := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  exact ⟨p+q,by rw [hp,hq];ring⟩

theorem Pieces.prod (hx : Pieces x a b) (hy : Pieces y c d) :
    Pieces (x*y) (a*c) (b*c+a*d) := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  exact ⟨b*d + p*(c+low*d)+q*x,by rw [hp,hq];ring⟩

theorem Pieces.parse (h : Pieces x a b) (ha : a < low) (hb : b < low) :
    left x = a ∧ right x = b := by
  have he : short x = pair a b := by
    obtain ⟨p,hp⟩ := h
    rw [← val_pair] at hp
    rw [short,hp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (pair_short ha hb)]
  have ht : pair (left x) (right x) = pair a b := by rw [val_pair,← short_split,he]
  exact ⟨(left_pair (left_lt _) _).symm.trans ((congrArg left ht).trans (left_pair ha _)),
    (right_pair (left_lt _) (right_lt _)).symm.trans ((congrArg right ht).trans (right_pair ha hb))⟩

theorem short_eq (x : ℕ) : short x = pair (left x) (right x) := by rw [short_split,val_pair]

theorem short_left (x : ℕ) : left (short x) = left x := by rw [short_eq,left_pair (left_lt _)]
theorem short_right (x : ℕ) : right (short x) = right x := by
  rw [short_eq,right_pair (left_lt _) (right_lt _)]

theorem point_short (x : ℕ) : point (short x) = point x := by rw [point,short_left,short_right];rfl
theorem point_zero : point 0 = 0 := by simp [point,left,right]
theorem point_add (ha : left x + left y < low) (hb : right x + right y < low) :
    point (x+y) = point x + point y := by
  obtain ⟨h₁,h₂⟩ := ((pieces x).add (pieces y)).parse ha hb
  ext <;> simp [point,h₁,h₂]

theorem point_mul (ha : left x*left y < low) (hb : right x*left y + left x*right y < low) :
    point (x*y) = combine (point x) (point y) := by
  obtain ⟨h₁,h₂⟩ := ((pieces x).prod (pieces y)).parse ha hb
  simp [point,combine,h₁,h₂]

theorem bits_mul (hx : x < 2^a) (hy : y < 2^b) : x*y < 2^(a+b) := by
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ hx.le).trans_lt (Nat.mul_lt_mul_of_pos_left hy (two_pow_pos _))

theorem bits_add (hx : x < 2^a) (hy : y < 2^a) : x+y < 2^(a+1) := by
  rw [pow_succ,mul_two]
  exact Nat.add_lt_add hx hy

theorem bits_lo (hx : x < 2^a) (hab : a ≤ b) : x < 2^b := hx.trans_le (two_pow hab)

end Balance.Packet
end
end

/- Recipe -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

structure Recipe where
  u : Layer
  num : ℕ
  key : ℕ
  upper : List Item

namespace Recipe
variable (R : Recipe)

def pad := R.u.pad
def sc := R.u.sc
def es := neighbors R.key R.upper
def p := spot R.num
def r := charge R.key R.sc.rate
def price := R.r.toNat
def active := Nat.beq (Nat.land (Nat.shiftRight R.u.forbidden R.key) 1) 0
def g₀ := Nat.land (accum R.sc R.key R.r R.es) R.pad.mask
def hint := spot (Nat.land (Nat.shiftRight R.u.hints (Nat.mul R.num 7)) 127)
def mu := Nat.div (getV R.g₀ R.hint) (getU R.g₀ R.hint)
def q := bif Nat.beq R.key R.u.total then (Int.add (.ofNat offset) R.sc.const).toNat
  else bif R.active then Nat.add R.mu R.price else offset
def g := Nat.add R.g₀ (place R.p (pair 1 R.q))
def pen := penalty R.key R.sc.late
def bet := bif R.sc.late.isEmpty then 0 else
    Nat.add (lost R.u R.key R.pen R.es) (bif dis R.key R.u.last then place R.p R.pen else 0)
def pre := Nat.add R.g₀ (place R.p (coef R.price))
def neg := coef (Nat.mul R.mu (Nat.land R.g₀ R.pad.umask))
def nr := Nat.sub R.pre R.neg
def proper := R.upper.tail
def incl := Nat.add (place R.p (lo 488)) (footprint R.upper)
def ln := bif R.proper.isEmpty then [] else (R.p,R.nr)::collect R.proper
def st := bif R.proper.isEmpty then [] else strips R.incl R.es
def desc : Unit := ⟨R.p,0,R.incl,R.st,R.ln,R.price,getV R.nr R.pad.high⟩
def node := Tree.mk R.desc (trees R.proper)
def rateOK := (bif Nat.beq R.key R.u.total then R.active && signedOK R.r 0 else true)
def lastOK := (bif (R.proper.isEmpty && !R.upper.isEmpty) then Nat.beq (getU R.nr R.pad.high) 1 else true)
def fullOK := signedOK R.r (lo 82) && Nat.ble R.mu (lo 102) && nextOK R.upper &&
  Nat.ble R.neg R.pre && holds R.nr R.pad.nm && R.lastOK
def ok := R.rateOK && Nat.ble R.pen (lo 82) && edgesOK R.sc R.key R.r R.es &&
    holds R.g R.pad.path && holds R.bet R.pad.bm && (bif R.active then R.fullOK else true)
def out : Item := ⟨R.key,R.p,R.g,R.bet,R.q,R.ok,R.active,R.nr,R.incl,R.node⟩

theorem item_at (u : Layer) (i j : ℕ) (l : List Item) :
    item u i j l = (Recipe.mk u i j (above j l [])).out := by rfl

structure Good (m : ℕ) : Prop where
  pads_eq : R.pad = pads m
  bound : signedOK (Int.add (.ofNat offset) R.sc.const) (lo 102) = true
  passed : R.ok = true
  len : R.es.length ≤ 127

end Recipe

theorem valid_signed {v : ℤ} (h : signedOK v n = true) :
    (v.toNat:ℝ) = (v:ℝ) ∧ v.toNat ≤ n := by
  simp only [signedOK,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  exact ⟨by exact_mod_cast (show (v.toNat:ℤ) = v by omega),h.2⟩

theorem signed_lt {v : ℤ} (h : signedOK v (lo n) = true) : v.toNat < 2^n :=
  (valid_signed h).2.trans_lt (lo_lt _)

theorem edges_valid {s : Score} {r : ℤ} {l : List Item} (h : edgesOK s j r l = true) :
    ∀ u ∈ l, signedOK (pathcost s j u.key r) (lo 82) = true := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [edgesOK,Bool.and_eq_true] at h
    exact List.forall_mem_cons.mpr ⟨h.1,ih h.2⟩

end Balance.Packet
end
end

/- RecipeGood -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

namespace Recipe
variable {R : Recipe}

structure Basic (R : Recipe) (m : ℕ) : Prop where
  at_end : R.key = R.u.total → R.active = true ∧ signedOK R.r 0 = true
  pen_lt : R.pen < 2^82
  edges : ∀ u ∈ R.es, signedOK (pathcost R.sc R.key u.key R.r) (lo 82) = true
  g_bound : Bound m R.g 30 138
  b_bound : ∀ i < m, digit R.bet i < 2^110
  part : R.active = true → R.fullOK = true

structure Live (R : Recipe) (m : ℕ) : Prop where
  r_ok : signedOK R.r (lo 82) = true
  mu_lt : R.mu < 2^102
  next : nextOK R.upper = true
  sub : R.neg ≤ R.pre
  nr_bound : Bound m R.nr 30 110
  last : R.proper = [] → R.upper ≠ [] → getU R.nr (pads m).high = 1

theorem Good.basic (h : R.Good m) : R.Basic m := by
  have he := h.passed
  simp only [ok,Bool.and_eq_true,Nat.ble_eq,h.pads_eq] at he
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := he
  refine ⟨?_,h₂.trans_lt (lo_lt _),edges_valid h₃,mask_path h₄,fun _ hi => mask_bm h₅ hi,?_⟩
  · intro ht
    rw [rateOK,show Nat.beq R.key R.u.total = true from Nat.beq_eq.mpr ht] at h₁
    exact Bool.and_eq_true _ _ |>.mp h₁
  intro h₀
  rwa [h₀] at h₆

theorem Good.live (h : R.Good m) (ha : R.active = true) : R.Live m := by
  have he := h.basic.part ha
  simp only [fullOK,h.pads_eq,Bool.and_eq_true,Nat.ble_eq] at he
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := he
  refine ⟨h₁,h₂.trans_lt (lo_lt _),h₃,h₄,mask_nm h₅,?_⟩
  intro hp hu
  have hz : R.upper.isEmpty = false := Bool.eq_false_iff.mpr (mt List.isEmpty_iff.mp hu)
  rw [lastOK,hp,hz,h.pads_eq] at h₆
  exact Nat.beq_eq.mp h₆

theorem Good.q_lt (h : R.Good m) : R.q < 2^103 := by
  unfold q
  rw [Bool.cond_eq_ite]
  split
  · exact bits_lo (signed_lt h.bound) (by decide)
  rw [Bool.cond_eq_ite]
  split
  · rename_i ha
    have ht := h.live ha
    exact bits_add ht.mu_lt (bits_lo (signed_lt ht.r_ok) (by decide : 82 ≤ 102))
  exact Nat.pow_lt_pow_right (by decide) (by decide : 96 < 103)

theorem next_active {l : List Item} (h : nextOK l = true) :
    ∀ a ∈ l, a.active = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [nextOK,Bool.and_eq_true] at h
    exact List.forall_mem_cons.mpr ⟨h.1,ih h.2⟩

end Recipe

end Balance.Packet
end
end

/- DigitRoom -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix
structure Room (x n : ℕ) : Prop where
  wide : x ≤ n*2^796
  fst : left x ≤ n*2^126
  snd : right x ≤ n*2^235

theorem in_room (h : n ≤ 128) (i : ℕ) : n*2^i < 2^(8+i) := by
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right (h.trans_lt (by decide : 128 < 2^8)) (two_pow_pos i)

theorem Room.lt (h : Room x n) (hn : n ≤ 128) : x < radix :=
  (h.wide.trans_lt (in_room hn _)).trans_le (lt_radix (by decide))

theorem Room.widen (h : Room x n) (hl : n ≤ m) : Room x m :=
  ⟨h.wide.trans (Nat.mul_le_mul_right _ hl),h.fst.trans (Nat.mul_le_mul_right _ hl),
    h.snd.trans (Nat.mul_le_mul_right _ hl)⟩

theorem room_zero (n : ℕ) : Room 0 n := by
  constructor <;> simp [left,right]

theorem Slim.room (h : Slim x a b) (ha : a ≤ 126) (hb : b ≤ 235) : Room x 1 := by
  constructor
  · rw [one_mul]
    exact h.small.le.trans (by rw [width_low]; exact two_pow (by decide))
  · rw [one_mul]
    exact (bits_lo h.fst ha).le
  · rw [one_mul]
    exact (bits_lo h.snd hb).le

theorem room_pair (hx : x < 2^126) (hy : y < 2^235) : Room (pair x y) 1 := by
  have h₁ := hx.trans_le (lt_low (by decide))
  have h₂ := hy.trans_le (lt_low (by decide))
  apply Slim.room (a := 126) (b := 235) _ le_rfl le_rfl
  exact ⟨pair_short h₁ h₂,by rwa [left_pair h₁],by rwa [right_pair h₁ h₂]⟩

theorem sum_lim (ha : x ≤ n*2^i) (hb : y ≤ m*2^i) : x+y ≤ (n+m)*2^i := by
  rw [add_mul]
  exact Nat.add_le_add ha hb

theorem Room.sum (h : Room x n) (g : Room y m) (hn : n+m ≤ 128) :
    Room (x+y) (n+m) ∧ point (x+y) = point x + point y := by
  have h₁ := sum_lim h.fst g.fst
  have h₂ := sum_lim h.snd g.snd
  have h₃ := (h₁.trans_lt (in_room hn _)).trans_le (lt_low (by decide))
  have h₄ := (h₂.trans_lt (in_room hn _)).trans_le (lt_low (by decide))
  obtain ⟨he,hf⟩ := ((pieces x).add (pieces y)).parse h₃ h₄
  exact ⟨⟨sum_lim h.wide g.wide,he.le.trans h₁,hf.le.trans h₂⟩,point_add h₃ h₄⟩

theorem Room.cut (h : Room x n) : Room (short x) n :=
  ⟨(Nat.mod_le _ _).trans h.wide,by rw [short_left];exact h.fst,by rw [short_right];exact h.snd⟩

theorem room_prod (hx : Slim x a b) (hy : Slim y c d) (ha : a ≤ 96) (hb : b ≤ 198)
    (hc : c ≤ 30) (hd : d ≤ 138) (hbd : b+d ≤ 308) :
    Room (x*y) 1 ∧ point (x*y) = combine (point x) (point y) := by
  have h₁ : left x * left y < 2^126 := bits_lo (bits_mul hx.fst hy.fst) (by omega)
  have h₂ : right x * left y + left x * right y < 2^235 :=
    bits_add (bits_lo (bits_mul hx.snd hy.fst) (by omega : b+c ≤ 234))
      (bits_lo (bits_mul hx.fst hy.snd) (by omega))
  have h₃ := h₁.trans_le (lt_low (by decide))
  have h₄ := h₂.trans_le (lt_low (by decide))
  obtain ⟨he,hf⟩ := ((pieces x).prod (pieces y)).parse h₃ h₄
  refine ⟨⟨?_,?_,?_⟩,point_mul h₃ h₄⟩
  · rw [one_mul]
    exact (bits_lo (bits_mul hx.lt hy.lt) (by omega)).le
  · rw [one_mul,he]
    exact h₁.le
  rw [one_mul,hf]
  exact h₂.le

end Balance.Packet
end
end

/- DigitBlocks -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix
def Blocks (m z n : ℕ) := ∀ i < m, Room (digit z i) n

theorem block_zero (m n : ℕ) : Blocks m 0 n := fun i _ => by rw [digit_zero];exact room_zero _

theorem Blocks.mono (g : Blocks m z n) (h : n ≤ k) : Blocks m z k :=
  fun i hi => (g i hi).widen h

theorem Blocks.add (h : Blocks m x a) (g : Blocks m y b) (hn : a+b ≤ 128) :
    Blocks m (x+y) (a+b) ∧ ∀ i < m, read (x+y) i = read x i + read y i := by
  have he : ∀ i < m, digit x i + digit y i < radix :=
    fun i hi => ((h i hi).sum (g i hi) hn).1.lt hn
  constructor <;> intro i hi
  · rw [digit_add hi he]
    exact ((h i hi).sum (g i hi) hn).1
  rw [read,digit_add hi he]
  exact ((h i hi).sum (g i hi) hn).2

theorem Blocks.sub (h : Blocks m (x-y) a) (g : Blocks m y b) (hn : a+b ≤ 128) (he : y ≤ x)
    (hi : i < m) : read (x-y) i = read x i - read y i := by
  have ht := (h.add g hn).2 i hi
  rw [Nat.sub_add_cancel he] at ht
  exact eq_sub_of_add_eq ht.symm

theorem Blocks.cut (h : Blocks m z n) : Blocks m (z &&& (pads m).mask) n :=
  fun i hi => by rw [digit_cut hi];exact (h i hi).cut

theorem read_cut (hi : i < m) (x : ℕ) : read (x &&& (pads m).mask) i = read x i := by
  rw [read,digit_cut hi,point_short,read]

theorem Bound.block (h : Bound m z a b) (ha : a ≤ 126) (hb : b ≤ 235) :
    Blocks m z 1 := fun i hi => (h i hi).room ha hb

theorem block_place (m j : ℕ) (h : Room x 1) :
    Blocks m (place (spot j) x) 1 := by
  intro i _
  rw [digit_place (h.lt (by decide))]
  split
  · exact h
  exact room_zero _

theorem read_place (i j : ℕ) (hx : x < radix) :
    read (place (spot j) x) i = if j = i then point x else 0 := by
  rw [read,digit_place hx]
  split
  · rfl
  exact point_zero

theorem block_prod (hx : Slim x a b) (hy : Bound m y c d) (ha : a ≤ 96) (hb : b ≤ 198)
    (hc : c ≤ 30) (hd : d ≤ 138) (hbd : b+d ≤ 308) :
    Blocks m (x*y) 1 ∧ ∀ i < m, read (x*y) i = combine (point x) (read y i) := by
  have he : ∀ i < m, x * digit y i < radix :=
    fun i hi => (room_prod hx (hy i hi) ha hb hc hd hbd).1.lt (by decide)
  constructor <;> intro i hi
  · rw [digit_mul hi he]
    exact (room_prod hx (hy i hi) ha hb hc hd hbd).1
  rw [read,digit_mul hi he]
  exact (room_prod hx (hy i hi) ha hb hc hd hbd).2

theorem block_sum {α : Type} (l : List α) (f : α → ℕ)
    (hn : l.length ≤ 128) (h : ∀ x ∈ l, Blocks m (f x) 1) :
    Blocks m (l.map f).sum l.length ∧
    ∀ i < m, read (l.map f).sum i = (l.map (fun x => read (f x) i)).sum := by
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil,read_zero];exact ⟨block_zero _ _,by simp⟩
  | cons x xs ih =>
    rw [List.length_cons] at hn
    have ht := ih (by omega) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have he := (h x List.mem_cons_self).add ht.1 (by omega)
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    refine ⟨he.1.mono (by omega),fun i hi => ?_⟩
    rw [he.2 i hi,ht.2 i hi]

end Balance.Packet
end
end

/- RecipeEarn -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

namespace Recipe
variable {R : Recipe}

open Balance.Matrix
def weight (R : Recipe) (u : Item) := pathcost R.sc R.key u.key R.r
def through (R : Recipe) (u : Item) := pair 1 (R.weight u).toNat * u.g

theorem slim_pair (hx : x < 2^a) (hy : y < 2^b) (ha : a ≤ 244) (hb : b ≤ 244) :
    Slim (pair x y) a b := by
  have h₁ := hx.trans_le (lt_low ha)
  have h₂ := hy.trans_le (lt_low hb)
  exact ⟨pair_short h₁ h₂,by rwa [left_pair h₁],by rwa [right_pair h₁ h₂]⟩

theorem Good.through_info (h : R.Good m) {u : Item} (hu : u ∈ R.es) (hg : Bound m u.g 30 138) :
    Blocks m (R.through u) 1 ∧ ∀ i < m,
      read (R.through u) i = combine (1,((R.weight u:ℤ):ℝ)) (read u.g i) := by
  have he : signedOK (R.weight u) (lo 82) = true := h.basic.edges _ hu
  have hb := signed_lt he
  have ht := block_prod (slim_pair (by decide : 1 < 2^1) hb (by decide) (by decide))
    hg (by decide) (by decide) le_rfl le_rfl (by decide)
  rw [point_pair one_lt_low (hb.trans_le (lt_low (by decide))),(valid_signed he).1,Nat.cast_one] at ht
  exact ht

theorem accum_sum (R : Recipe) (l : List Item) :
    accum R.sc R.key R.r l = (l.map R.through).sum := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [accum,ih,List.map_cons,List.sum_cons]
    rfl

theorem Good.aggregate (h : R.Good m) (hg : ∀ u ∈ R.es, Bound m u.g 30 138) :
    Blocks m R.g₀ 127 ∧ ∀ i < m, read R.g₀ i =
      (R.es.map fun u => combine (1,(R.weight u:ℝ)) (read u.g i)).sum := by
  have he := block_sum R.es R.through (h.len.trans (by decide))
    (fun u hu => (h.through_info hu (hg _ hu)).1)
  have ht : R.g₀ = (R.es.map R.through).sum &&& (pads m).mask := by
    rw [g₀,h.pads_eq,accum_sum]
    rfl
  rw [ht]
  refine ⟨he.1.cut.mono h.len,fun i hi => ?_⟩
  rw [read_cut hi,he.2 i hi]
  exact congrArg List.sum (List.map_congr_left fun u hu => (h.through_info hu (hg _ hu)).2 i hi)

theorem Good.read_g (h : R.Good m) (hg : Blocks m R.g₀ 127) (hi : i < m) :
    read R.g i = read R.g₀ i +
      (if R.num = i then ((1,(R.q : ℝ)) : Pair) else 0) := by
  have hq : R.q < 2^235 := bits_lo h.q_lt (by decide)
  have hx := room_pair (by decide +kernel : 1 < 2^126) hq
  have hb := block_place m R.num hx
  change read (R.g₀ + place (spot R.num) (pair 1 R.q)) i = _
  rw [(hg.add hb (by decide)).2 i hi,read_place _ _ (hx.lt (by decide)),
    point_pair one_lt_low (hq.trans_le (lt_low (by decide))),Nat.cast_one]

end Recipe

end Balance.Packet
end
end

/- DigitScale -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix
theorem coef_pair (x : ℕ) : coef x = pair 0 x := by rw [val_pair,val_coef,zero_add]
theorem room_coef (h : x < 2^235) : Room (coef x) 1 := by
  rw [coef_pair]
  exact room_pair (two_pow_pos _) h

theorem point_coef (h : x < low) : point (coef x) = (0,(x:ℝ)) := by
  rw [coef_pair,point_pair low_pos h,Nat.cast_zero]

theorem digit_coef (h : ∀ i < m, digit x i < 2^235) (hi : i < m) :
    digit (coef x) i = coef (digit x i) := by
  rw [val_coef,val_coef,digit_mul hi]
  intro j hj
  rw [← val_coef]
  exact (room_coef (h _ hj)).lt (by decide)

theorem block_coef (h : ∀ i < m, digit x i < 2^235) : Blocks m (coef x) 1 :=
  fun _ hi => by rw [digit_coef h hi];exact room_coef (h _ hi)

theorem read_coef (h : ∀ i < m, digit x i < 2^235) (hi : i < m) :
    read (coef x) i = (0,(digit x i:ℝ)) := by
  rw [read,digit_coef h hi,point_coef ((h i hi).trans_le (lt_low (by decide)))]

theorem read_place_coef (h : x < 2^235) (i j : ℕ) :
    read (place (spot j) (coef x)) i = if j = i then (0,(x:ℝ)) else 0 := by
  rw [read_place _ _ ((room_coef h).lt (by decide)),point_coef (h.trans_le (lt_low (by decide)))]

theorem weighted_digit (ha : a < 2^102) (hx : ∀ i < m, left (digit x i) < offset) (hi : i < m) :
    digit (a*(x &&& (pads m).umask)) i = a*left (digit x i) := by
  rw [digit_mul hi,digit_masked hi (hx i hi)]
  intro j hj
  rw [digit_masked hj (hx j hj)]
  exact (bits_mul ha (show left (digit x j) < 2^96 from hx _ hj)).trans_le (lt_radix (by decide))

theorem weighted_coef (ha : a < 2^102) (hx : ∀ i < m, left (digit x i) < offset) :
    Blocks m (coef (a*(x &&& (pads m).umask))) 1 ∧
      ∀ i < m, read (coef (a*(x &&& (pads m).umask))) i = (0,(a:ℝ)*(read x i).1) := by
  have h : ∀ i < m, digit (a*(x &&& (pads m).umask)) i < 2^235 := by
    intro i hi
    rw [weighted_digit ha hx hi]
    exact bits_lo (bits_mul ha (show left (digit x i) < 2^96 from hx i hi)) (by decide)
  refine ⟨block_coef h,fun i hi => ?_⟩
  rw [read_coef h hi,weighted_digit ha hx hi,Nat.cast_mul]
  rfl

end Balance.Packet
end
end
