import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Numerics
import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Identity

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

-- The checked integer relation implies a coefficientwise relation for each layer.
namespace Shards
open SunCheck PowerSeries Finset Sun15595

def B : ℕ := 2^wide
def Z : ℤ := 2^wide
def D : ℤ := 2^part
theorem base_cast : (B:ℤ) = Z := by rw [B,Z,Nat.cast_pow,Nat.cast_ofNat]
theorem bpos : 0 < B := by decide
theorem denomA (k n : ℕ) : (pow2 (n*k) : ℤ) = ((2:ℤ)^k)^n := by
  rw [pow2,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm,pow_mul]
theorem denom : (pow2 size : ℤ) = Z^rows := denomA wide rows
theorem many_stripeA (u n : ℕ) : many u n = stripe B u n := by
  simp only [many,stripe,Nat.shiftLeft_eq,one_mul,pow_mul,B]
theorem many_stripe (u : ℕ) : many u rows = stripe B u rows := many_stripeA u rows

theorem sliced (s u v : ℕ) (h : v &&& (pow2 s - 1) = u) : v ≡ u [MOD pow2 s] := by
  rw [← h]
  simp only [pow2,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_modEq _ _).symm

set_option maxHeartbeats 8000000 in
def upper_ok : PLift (mask = many (2^part-1) rows) := ⟨by decide +kernel⟩
set_option maxHeartbeats 8000000 in
def small_ok : PLift (tiny = many 8191 rows) := ⟨by decide +kernel⟩
set_option maxHeartbeats 8000000 in
def bias_ok : PLift (bias = many 4096 rows) := ⟨by decide +kernel⟩
set_option maxHeartbeats 8000000 in
def adj_ok : PLift (adj + bias = bias <<< part) := ⟨by decide +kernel⟩

noncomputable def numer (u : ℕ) := wordSeries B u
noncomputable def remainder (a : ℕ) := numer (unpack a) - numer bias
theorem word_read (u i : ℕ) : coeff i (numer u) = (digit B i u : ℤ) := wordCoeff B u i
theorem word_enc (u : ℕ) : enc Z rows (numer u) ≡ (u:ℤ) [ZMOD Z^rows] := by
  rw [← base_cast]
  exact enc_word B u rows bpos

theorem rem_read (u i : ℕ) (hi : i < rows) : |coeff i (remainder u)| ≤ 4096 := by
  have e : unpack u &&& tiny = unpack u := by rw [unpack,Nat.and_assoc,Nat.and_self]
  have a := word_mask_bound wide 8191 (unpack u) tiny i rows (by decide) (by decide)
    (small_ok.down.trans (many_stripe _)) e hi
  have h : digit B i bias = 4096 := by
    rw [bias_ok.down,many_stripe,digit_stripe _ _ (by decide) (by decide) _ _ hi]
  rw [remainder,map_sub,word_read,word_read,h,abs_le]
  change digit B i (unpack u) ≤ 8191 at a
  omega

theorem val_read (v : ℕ) (h : v &&& mask = v) (i : ℕ) (hi : i < rows) :
    |coeff i (numer v)| ≤ D := by
  have a := word_mask_bound wide (2^part-1) v mask i rows (by decide) (by decide)
    (upper_ok.down.trans (many_stripe _)) h hi
  rw [word_read,abs_of_nonneg (Nat.cast_nonneg _),D]
  exact_mod_cast a.trans (Nat.sub_le _ _)

theorem fix_sign {c u v y r w t m : ℤ} (hr : r+w=w*t)
    (h : c + r + v*y ≡ u*t [ZMOD m]) :
    c-w ≡ (-y)*v + t*(u-w) [ZMOD m] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  convert h using 1
  linear_combination hr

theorem num_step (c u skip : ℕ)
    (h : full c (x c skip) skip &&& (pow2 size - 1) = u <<< part) :
    (c:ℤ) - bias ≡ (-(theta:ℤ)) * (x c skip:ℤ) + D * ((u:ℤ)-bias) [ZMOD Z^rows] := by
  have he : x c skip >>> (wide*skip) <<< (wide*skip) = x c skip := by
    rw [x,Nat.shiftLeft_shiftRight]
  have h₁ := sliced size _ _ h
  have h₂ := (scaled_remainder _ theta _ size he).add_left (c+adj)
  have h₃ := Int.natCast_modEq_iff.mpr (h₂.symm.trans h₁)
  rw [show (↑((1:ℕ) <<< size):ℤ) = Z^rows from denom,
      Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.shiftLeft_eq u,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat] at h₃
  have hr := congrArg (Nat.cast : ℕ → ℤ) adj_ok.down
  rw [Nat.cast_add,Nat.shiftLeft_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hr
  exact fix_sign hr h₃

set_option maxHeartbeats 250000 in
set_option maxRecDepth 16000 in
theorem word_step (ht : enc Z rows T ≡ -(theta:ℤ) [ZMOD Z^rows])
    (a skip : ℕ) (s : Output) (h : verify a skip s = true) :
    agree rows (remainder a) (T*numer (x (unpack a) skip) + C D * remainder s.1) := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at h
  let v := x (unpack a) skip
  obtain ⟨⟨⟨eqn, maskOk⟩, _⟩, _⟩ := h
  have hnum := num_step (unpack a) (unpack s.1) skip eqn
  have hw (p : ℕ) : enc Z rows (remainder p) ≡ (unpack p:ℤ) - bias [ZMOD Z^rows] := by
    rw [remainder,enc_sub]
    exact (word_enc _).sub (word_enc _)
  have he : enc Z rows (remainder a) ≡
      enc Z rows (T*numer v + C D * remainder s.1) [ZMOD Z^rows] := by
    rw [enc_add,enc_const_mul]
    apply (hw a).trans
    apply hnum.trans
    exact ((((enc_mul _ _ _ _).trans (ht.mul (word_enc v))).add
      ((hw s.1).mul_left D))).symm
  apply decode (by decide : 0 < Z) he
  intro i hi
  have hb : |coeff i (T*numer v)| ≤ 3899 * D :=
    square_bound (by decide) fun j hj => val_read v maskOk j (hj.trans_lt hi)
  have hs : |coeff i (C D * remainder s.1)| ≤ D * 4096 := by
    rw [coeff_C_mul,abs_mul,abs_of_nonneg (by decide : 0 ≤ D)]
    exact mul_le_mul_of_nonneg_left (rem_read _ _ hi) (by decide)
  rw [map_add]
  exact ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb hs))
    (rem_read _ _ hi))).trans_lt (by decide +kernel)

end Shards

-- Check the square multiplier and identify the initial carry with the even part of E.
namespace Shards
open SunCheck PowerSeries Sun15595

set_option maxHeartbeats 12000000 in
def eq_negT : PLift (1 + (nTP+nTP) - (nTM+nTM) = -(theta:ℤ)) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 12000000 in
def eq_start : PLift (nEP0+nEP1+(nEM0+nEM1) ≡ 2*((unpack a0:ℤ) - bias)
      [ZMOD 2*(pow2 size:ℤ)]) := ⟨by decide +kernel⟩

theorem valid_theta : enc Z rows T ≡ -(theta:ℤ) [ZMOD Z^rows] := by
  have h := enc_t 128 rows
  rw [cTP.down,cTM.down,eq_negT.down] at h
  exact h

theorem initial : agree rows (remainder a0) (evenPart E) := by
  have he : enc Z rows (evenPart E) ≡ (unpack a0:ℤ) - bias [ZMOD Z^rows] := by
    have h := eq_start.down
    rw [denom] at h
    exact half_series _ h
  have hn := (word_enc (unpack a0)).sub (word_enc bias)
  rw [← enc_sub] at hn
  apply decode (by decide : 0 < Z) (hn.trans he.symm)
  intro i hi
  have h : |coeff i (evenPart E)| ≤ 1 := by rw [evenPart,coeff_mk]; exact e_le _
  exact ((abs_sub _ _).trans (add_le_add h (rem_read a0 i hi))).trans_lt (by decide)

end Shards

-- A verified mask recovers the selected digits from the shorter residue tables.
namespace Shards
open SunCheck

theorem digit_low {b i n : ℕ} (_hb : 0 < b) (hi : i < n) (x : ℕ) :
    digit b i (x % b^n) = digit b i x := by
  rw [digit,digit,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self x,
    ← pow_succ,Nat.mod_mod_of_dvd x (pow_dvd_pow b hi)]

theorem digit_append_low {b i n : ℕ} (hb : 0 < b) (hi : i < n) (x y : ℕ) :
    digit b i (x + y * b^n) = digit b i x := by
  rw [← digit_low hb hi, Nat.add_mul_mod_self_right, digit_low hb hi]

theorem digit_append_high {b x n : ℕ} (hb : 0 < b) (hx : x < b^n) (y i : ℕ) :
    digit b (n+i) (x + y * b^n) = digit b i y := by
  rw [digit,pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (pow_pos hb _),
    Nat.div_eq_of_lt hx,zero_add,digit]

theorem expand_step (p y k : ℕ) :
    expandWords (wide*p) y (k+1) =
      let u := expandWords (wide*p) y k
      u + u * B^(p*2^k) := by
  simp only [expandWords,Nat.shiftLeft_eq,mul_assoc, pow_mul, B]

theorem repeat_bound (p y : ℕ) (hy : y < B^p) (k : ℕ) :
    expandWords (wide*p) y k < B^(p*2^k) := by
  induction k with
  | zero => simpa only [pow_zero,mul_one,expandWords] using hy
  | succ k ih =>
    rw [expand_step,pow_succ (2:ℕ) k,mul_two, mul_add, pow_add]
    dsimp only
    have h := Nat.mul_le_mul_right (B^(p*2^k)) ih
    rw [Nat.succ_mul] at h
    omega

theorem repeat_digit (p y : ℕ) (hy : y < B^p) (k i : ℕ) (hi : i < p*2^k) :
    digit B i (expandWords (wide*p) y k) = digit B (i % p) y := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero,mul_one] at hi
    rw [expandWords,Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [expand_step]
    dsimp only
    rw [pow_succ,mul_two,mul_add] at hi
    by_cases h : i < p*2^k
    · rw [digit_append_low bpos h, ih i h]
    · let i' := i-p*2^k
      have hu : i' < p*2^k := by unfold i'; omega
      have he : i = p*2^k+i' := by unfold i'; omega
      rw [he,digit_append_high bpos (repeat_bound p y hy k),ih i' hu,
        Nat.add_comm (p*2^k),Nat.add_mul_mod_self_left]

theorem digit_xor (i a b : ℕ) :
    digit B i (a ^^^ b) = digit B i a ^^^ digit B i b := by
  simp only [digit,B,← pow_mul,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

theorem mask_agreement (s v y i : ℕ) (hs : digit B i s = B-1)
    (he : (v ^^^ y) &&& s = 0) :
    digit B i v = digit B i y := by
  have h := congrArg (digit B i) he
  rw [show digit B i ((v ^^^ y) &&& s) = digit B i (v ^^^ y) &&& digit B i s
      from digit_and wide i _ _,hs] at h
  have hlt : digit B i (v ^^^ y) < B := Nat.mod_lt _ bpos
  rw [B] at hlt
  rw [B,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hlt] at h
  have hv : digit B i (v ^^^ y) = 0 := h.trans (by simp [digit])
  rw [digit_xor] at hv
  have hj := congrArg (· ^^^ digit B i y) hv
  rwa [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] at hj

def readWord (y i : ℕ) := (y >>> (wide*i)) &&& (pow2 wide - 1)
theorem readWord_eq (y i : ℕ) : readWord y i = digit B i y := by
  rw [readWord,pow2,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow,pow_mul,digit,B]

theorem words_correct (p sel v y i : ℕ) (hv : checkWords p sel v y = true)
    (hs : digit B i sel = B-1) (hi : i < p*2^10) :
    readWord y (i % p) = digit B i v := by
  simp only [checkWords,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  have hy := hv.1
  rw [pow2,Nat.shiftLeft_eq,one_mul,pow_mul] at hy
  rw [readWord_eq, ← repeat_digit p y hy 10 i hi]
  exact mask_agreement _ _ _ _ hs hv.2

end Shards

-- Reconstruct the exact integers by induction from the last carry.
namespace Shards
open SunCheck PowerSeries Sun15595

def selected (side : Bool) (i : ℕ) : Prop :=
  digit B i (if side then mark1 else mark2) = B-1

def oneValue (side : Bool) (i : ℕ) (s : Output) :=
  if side then readWord s.2.1 (i % p1) else readWord s.2.2 (i % p2)

def assemble (side : Bool) (i : ℕ) : List Output → ℕ
  | [] => 0
  | s::ss => oneValue side i s + (assemble side i ss <<< part)

def certified (a : ℕ) (ss : List Output) : Prop :=
  ∃ f : ℤ⟦X⟧, agree rows (remainder a) (T*f) ∧
    ∀ (side : Bool) i, i < rows → selected side i →
      coeff i f = (assemble side i ss : ℤ)

theorem certified_end {a : ℕ} (ha : unpack a = bias) : certified a [] := by
  refine ⟨0, ?_, ?_⟩
  · intro i _
    rw [mul_zero,remainder,ha,sub_self]
  · intro side i _ _
    rw [assemble,map_zero,Nat.cast_zero]

theorem one_read (a skip : ℕ) (s : Output) (hv : verify a skip s = true)
    (side : Bool) (i : ℕ) (hi : i < rows) (hs : selected side i) :
    oneValue side i s = digit B i (x (unpack a) skip) := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at hv
  cases side with
  | false =>
    exact words_correct p2 mark2 _ _ i hv.2 hs (hi.trans_le (by decide))
  | true =>
    exact words_correct p1 mark1 _ _ i hv.1.2 hs (hi.trans_le (by decide))

theorem certified_cons {a skip : ℕ} {s : Output} {ss : List Output}
    (hv : verify a skip s = true) (tail : certified s.1 ss) : certified a (s::ss) := by
  obtain ⟨f,hf,hd⟩ := tail
  let v := x (unpack a) skip
  refine ⟨numer v + C D * f, ?_, ?_⟩
  · intro i hi
    rw [word_step valid_theta a skip s hv i hi,mul_add,mul_left_comm T (C D),
      map_add,map_add,coeff_C_mul,coeff_C_mul,hf i hi]
  · intro side i hi hs
    rw [map_add,word_read,coeff_C_mul,hd side i hi hs,assemble,
      one_read a skip s hv side i hi hs,Nat.shiftLeft_eq,Nat.cast_add,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat,mul_comm D]
    rfl

theorem exact_read {ss : List Output} (hc : certified a0 ss)
    (side : Bool) (i : ℕ) (hi : i < rows) (hs : selected side i) :
    assemble side i ss = q (2*i) := by
  obtain ⟨f,hf,hd⟩ := hc
  have hu : agree rows (T*f) (evenPart E) := fun j hj =>
    (hf j hj).symm.trans (initial j hj)
  rw [← Nat.cast_inj (R := ℤ), ← hd side i hi hs]
  exact unique_even theta_identity coeffT0 hu i hi

end Shards

-- Store the two selection masks in smaller pieces for efficient lookups.
namespace Shards
open SunCheck

def spanWords : ℕ := 131072
def chunkBits := wide*spanWords
def splitHint : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, u => (u &&& (pow2 chunkBits - 1)) :: splitHint n (u >>> chunkBits)

def splitOK : ℕ → List ℕ → Bool
  | u, [] => u == 0
  | u, x::xs => (u &&& (pow2 chunkBits - 1) == x) && splitOK (u >>> chunkBits) xs

def partRead : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::xs, i => if i < spanWords then readWord x i else partRead xs (i-spanWords)

theorem shorter (v i n : ℕ) (hi : i < n) :
    digit B i (v &&& (pow2 (wide*n)-1)) = digit B i v := by
  rw [pow2,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,pow_mul]
  exact digit_low bpos hi v

theorem advance (v i n : ℕ) (hi : n ≤ i) :
    digit B (i-n) (v >>> (wide*n)) = digit B i v := by
  rw [digit,Nat.shiftRight_eq_div_pow,pow_mul,B,Nat.div_div_eq_div_mul,
    ← pow_add,Nat.add_sub_of_le hi,digit]

theorem parts_exact {u : ℕ} {xs : List ℕ} (h : splitOK u xs = true) (i : ℕ) :
    partRead xs i = digit B i u := by
  induction xs generalizing u i with
  | nil =>
    simp only [splitOK,beq_iff_eq] at h
    simp [partRead,h,digit]
  | cons x xs ih =>
    simp only [splitOK,Bool.and_eq_true,beq_iff_eq] at h
    rw [partRead]
    split
    · rw [readWord_eq, ← h.1]
      exact shorter _ _ _ (by assumption)
    · rw [ih h.2]
      exact advance _ _ _ (by omega)

set_option maxHeartbeats 30000000 in
def firstMask_ok : PLift (splitOK mark1 firstMask = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 30000000 in
def secondMask_ok : PLift (splitOK mark2 secondMask = true) := ⟨by decide +kernel⟩

def marked (side : Bool) (i : ℕ) : Bool :=
  partRead (if side then firstMask else secondMask) i == pow2 wide - 1

theorem marked_selected {side : Bool} {i : ℕ} (h : marked side i = true) : selected side i := by
  simp only [marked,beq_iff_eq,pow2,Nat.shiftLeft_eq,one_mul] at h
  cases side with
  | true =>
    change partRead firstMask i = _ at h
    rw [parts_exact firstMask_ok.down] at h
    exact h
  | false =>
    change partRead secondMask i = _ at h
    rw [parts_exact secondMask_ok.down] at h
    exact h

end Shards

-- The totient calculation and exact compositeness tests for a range of splits.
namespace Shards
open SunCheck Sun15595

def phiStep : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n =>
    if n ≤ 1 then n
    else
      let p := Nat.minFac n
      let u := n / p
      (if u % p == 0 then p else p-1) * phiStep k u

theorem phiStep_eq (k n : ℕ) (hn : n ≤ 2^k) : phiStep k n = n.totient := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl|rfl <;> simp [phiStep]
  | succ k ih =>
    rw [phiStep]
    split
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by assumption : n ≤ 1) with rfl|rfl <;> simp
    · let p := Nat.minFac n
      let u := n/p
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have he : p*u=n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hu : u ≤ 2^k := by
        have hw : 2*u ≤ p*u := Nat.mul_le_mul_right _ hp.two_le
        rw [pow_succ] at hn
        omega
      change (if u % p == 0 then p else p-1) * phiStep k u = _
      rw [ih u hu]
      conv => rhs; rw [← he]
      split
      · exact (Nat.totient_mul_of_dvd (Nat.dvd_of_mod_eq_zero (by simpa using ‹(u % p == 0) = true›))).symm
      · exact (Nat.totient_mul_of_prime_of_not_dvd hp (by
          intro hd
          have : u % p = 0 := Nat.mod_eq_zero_of_dvd hd
          simp_all)).symm


def squares (v a : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 => let b := squares v a k; b*b % v

theorem squares_eq (v a k : ℕ) : squares v a k ≡ a^(2^k) [MOD v] := by
  induction k with
  | zero => rw [squares,pow_zero,pow_one]
  | succ k ih =>
    rw [squares,pow_succ,pow_mul,sq]
    exact (Nat.mod_modEq _ _).trans (ih.mul ih)

def powermod (v : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, e =>
    let a := powermod v k (e >>> 8)
    (squares v a 8 <<< (e % 256)) % v

theorem powermod_eq (v : ℕ) (hv : 2 < v) (k e : ℕ) (he : e < 256^k) :
    powermod v k e = 2^e % v := by
  induction k generalizing e with
  | zero =>
    rw [pow_zero] at he
    rw [powermod,show e=0 by omega,pow_zero,Nat.mod_eq_of_lt (by omega)]
  | succ k ih =>
    rw [pow_succ] at he
    rw [powermod,Nat.shiftRight_eq_div_pow,show (2:ℕ)^8=256 by decide,
      Nat.shiftLeft_eq,ih _ (by omega)]
    have heq : (2:ℕ)^e = (2^(e/256))^256 * 2^(e % 256) := by
      rw [← pow_mul, ← pow_add, show e/256*256+e % 256=e by omega]
    have hu := Nat.mod_modEq ((2:ℕ)^(e/256)) v
    rw [heq]
    exact ((squares_eq v _ 8).trans (hu.pow 256)).mul_right _

def test (v d : ℕ) : Bool :=
  if d = 0 then
    decide (2 < v) && decide (v < 256^900) && (powermod v 900 v != 2)
  else
    decide (1 < d) && decide (d < v) && (v % d == 0)

theorem test_sound {v d : ℕ} (h : test v d = true) : cert v d := by
  unfold test at h
  split at h
  · simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    exact Or.inr ⟨h.1.1, by rw [← powermod_eq v h.1.1 900 v h.1.2]; exact h.2⟩
  · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    exact Or.inl ⟨h.1.1,h.1.2,h.2⟩


def checkK (a : List Output) (k d : ℕ) : Bool :=
  let i := (phiStep 14 k * phiStep 14 (15595-k)) / 4
  let side := d % 2 == 1
  (i % 2 == 0) && decide (i/2 < rows) && marked side (i/2) &&
    test (assemble side (i/2) a + 1) (d/2)

def scan (a : List Output) : ℕ → List ℕ → Bool
  | _, [] => true
  | k, d::ds => checkK a k d && scan a (k+1) ds

def good (a : List Output) (lo n : ℕ) : Prop :=
  ∀ k, lo ≤ k → k < lo+n → ∃ d, checkK a k d = true

theorem good_scan {a : List Output} (k : ℕ) (ds : List ℕ) (h : scan a k ds = true) :
    good a k ds.length := by
  induction ds generalizing k with
  | nil =>
    intro t ht he
    simp at he
    omega
  | cons d ds ih =>
    rw [scan,Bool.and_eq_true] at h
    intro t ht he
    rw [List.length_cons] at he
    rcases ht.eq_or_lt with ht|ht
    · exact ⟨d,ht ▸ h.1⟩
    · exact ih (k+1) h.2 t (by omega) (by omega)

theorem good_join {a : List Output} {lo m n : ℕ} (h : good a lo m) (h' : good a (lo+m) n) :
    good a lo (m+n) := by
  intro i hi htop
  by_cases he : i < lo+m
  · exact h i hi he
  · exact h' i (by omega) (by omega)


theorem exact_case (a : List Output) (hv : certified a0 a)
    (hg : good a 3 7795) (k : ℕ) (hk : 3 ≤ k) (hu : k ≤ 7797) :
    ¬ (q (index k) + 1).Prime := by
  obtain ⟨d,hd⟩ := hg k hk (by omega)
  let side := d % 2 == 1
  unfold checkK at hd
  simp only [phiStep_eq 14 k (by omega),phiStep_eq 14 (15595-k) (by omega),
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hd
  change ((index k % 2 = 0 ∧ index k / 2 < rows) ∧ marked side (index k/2) = true) ∧
    test (assemble side (index k/2) a + 1) (d/2) = true at hd
  obtain ⟨⟨⟨h0,hb⟩,hm⟩,hx⟩ := hd
  rw [exact_read hv _ _ hb (marked_selected hm),show 2*(index k/2)=index k by omega] at hx
  exact cert_sound (test_sound hx)

theorem finish (a : List Output) (hv : certified a0 a) (hg : good a 3 7795) :
    ¬ (∀ n : ℕ, 5 < n → ∃ k m : ℕ, 2 < k ∧ k ≤ m ∧ k + m = n ∧
      ((Nat.Partition.distincts (Nat.totient k * Nat.totient m / 4)).card + 1).Prime) := by
  intro h
  obtain ⟨k,m,hk,hle,he,hp⟩ := h 15595 (by decide)
  rw [show m = 15595 - k by omega] at hp
  exact exact_case a hv hg k hk (by omega) hp

end Shards
