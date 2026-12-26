import Conjectures.Oeis.A153330Goal3.Strata.Pack
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

/-!
Finite sequences represented as base 2^w numerals. The carry conditions
are part of the statements. The unpacking convention follows
SatoriYoukai, Mod3kTailSwarCore.lean (Apache 2.0).
-/
namespace Strata.Packed
open Finset

variable {w n x y : ℕ} {f g : ℕ → ℕ}

@[simp] theorem force_eq {α : Sort _} (v : ℕ) (k : ℕ → α) : force v k = k v := by
  cases v <;> rfl

def lane (w x i : ℕ) := x / 2^(w*i) % 2^w

def pool (w n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * 2^(w*i)

structure Enc (w n x : ℕ) (f : ℕ → ℕ) : Prop where
  eqn : x = pool w n f
  fit : ∀ i < n, f i < 2^w

theorem lane_lt (w x i : ℕ) : lane w x i < 2^w := Nat.mod_lt _ (Nat.two_pow_pos _)

@[simp] theorem lane_zero (w i : ℕ) : lane w 0 i = 0 := by simp [lane]

theorem lane_bit (w x j i : ℕ) : (lane w x j).testBit i =
    (decide (i < w) && x.testBit (w*j+i)) := by
  rw [lane, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm i]

theorem lane_ext (hw : 0 < w) (h : ∀ i, lane w x i = lane w y i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  have ht := congrArg (fun v => v.testBit (k % w)) (h (k / w))
  simpa only [lane_bit, decide_eq_true (Nat.mod_lt k hw), Bool.true_and, Nat.div_add_mod] using ht

theorem lane_land (w x y i : ℕ) : lane w (x &&& y) i = lane w x i &&& lane w y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, lane_bit, lane_bit, lane_bit, Nat.testBit_and]
  by_cases h : j < w <;> simp [h]

theorem lane_lor (w x y i : ℕ) : lane w (x ||| y) i = lane w x i ||| lane w y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, lane_bit, lane_bit, lane_bit, Nat.testBit_or]
  by_cases h : j < w <;> simp [h]

theorem lane_drop (w x k i : ℕ) : lane w (x >>> (w*k)) i = lane w x (i+k) := by
  rw [lane,lane,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul, ← Nat.pow_add,
    Nat.mul_add, Nat.add_comm (w*k)]

theorem lane_up (w x k i : ℕ) : lane w (x <<< (w*k)) i =
    if i < k then 0 else lane w x (i-k) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : i < k
  · rw [ite_eq_left h,lane_bit,Nat.testBit_shiftLeft,Nat.zero_testBit]
    by_cases hj : j < w
    · have hlt : w*i+j < w*k := calc
        _ < w*i+w := Nat.add_lt_add_left hj _
        _ = w*(i+1) := (Nat.mul_succ _ _).symm
        _ ≤ w*k := Nat.mul_le_mul_left w h
      simp [hj,show ¬ w*i+j ≥ w*k by omega]
    · simp [hj]
  · rw [ite_eq_right h,lane_bit,lane_bit,Nat.testBit_shiftLeft]
    have hle := Nat.mul_le_mul_left w (show k ≤ i by omega)
    rw [decide_eq_true (show w*i+j ≥ w*k by omega), Bool.true_and, Nat.mul_sub]
    congr 2
    omega

theorem lane_lo (w x k i : ℕ) : lane w (x &&& ((1 <<< (w*k))-1)) i =
    if i < k then lane w x i else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [lane_bit, Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < k
  · rw [ite_eq_left hi,lane_bit]
    by_cases hj : j < w
    · have hlt : w*i+j < w*k := calc
        _ < w*i+w := Nat.add_lt_add_left hj _
        _ = w*(i+1) := (Nat.mul_succ _ _).symm
        _ ≤ w*k := Nat.mul_le_mul_left w hi
      simp [hlt]
    · simp [hj]
  · have h' := Nat.mul_le_mul_left w (show k ≤ i by omega)
    simp [hi, show ¬ w*i+j < w*k by omega]

theorem pool_succ (w n : ℕ) (f : ℕ → ℕ) :
    pool w (n+1) f = f 0 + pool w n (fun i => f (i+1)) * 2^w := by
  rw [pool, sum_range_succ', pool, sum_mul, add_comm]
  simp only [Nat.mul_zero, pow_zero, mul_one, Nat.mul_succ, pow_add, mul_assoc]

theorem lane_pool (w n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2^w) (i : ℕ) :
    lane w (pool w n f) i = if i < n then f i else 0 := by
  induction n generalizing f i with
  | zero => simp [pool]
  | succ n ih =>
    have hf0 := hf 0 (by omega)
    rw [pool_succ]
    cases i with
    | zero =>
      simp only [lane,Nat.mul_zero,pow_zero,Nat.div_one,Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hf0, Nat.zero_lt_succ, ite_true]
    | succ i =>
      have hpow : 2^(w*(i+1)) = 2^w * 2^(w*i) := by
        rw [Nat.mul_succ,add_comm,pow_add]
      rw [lane,hpow,← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
        Nat.div_eq_of_lt hf0, zero_add, ← lane]
      simpa only [Nat.succ_lt_succ_iff] using
        ih (fun j => f (j+1)) (fun j hj => hf _ (by omega)) i

theorem Enc.atLane (h : Enc w n x f) (i : ℕ) :
    lane w x i = if i < n then f i else 0 := by rw [h.eqn,lane_pool _ _ _ h.fit]

theorem Enc.get (h : Enc w n x f) {i} (hi : i < n) : lane w x i = f i := by
  rw [h.atLane,ite_eq_left hi]

theorem Enc.out (h : Enc w n x f) {i} (hi : n ≤ i) : lane w x i = 0 := by
  rw [h.atLane,ite_eq_right (by omega : ¬i<n)]

theorem enc (hw : 0 < w) (h : ∀ i, lane w x i = if i < n then f i else 0) :
    Enc w n x f := by
  have hf : ∀ i < n, f i < 2^w := by
    intro i hi
    simpa only [h, ite_eq_left hi] using lane_lt w x i
  exact ⟨lane_ext hw (fun i => (h i).trans (lane_pool _ _ _ hf i).symm),hf⟩

theorem enc' (hw : 0 < w) (h : ∀ i < n, lane w x i = f i)
    (hz : ∀ i, n ≤ i → lane w x i = 0) : Enc w n x f := by
  refine enc hw (fun i => ?_)
  split
  · exact h _ ‹_›
  · exact hz _ (by omega)

theorem Enc.congr (h : Enc w n x f) (e : ∀ i < n, f i = g i) : Enc w n x g := by
  constructor
  · rw [h.eqn,pool,pool]
    exact sum_congr rfl (fun i hi => by rw [e i (mem_range.mp hi)])
  · intro i hi
    rw [← e i hi]; exact h.fit _ hi

theorem enc_zero (w n : ℕ) : Enc w n 0 (fun _ => 0) :=
  ⟨by simp [pool], fun _ _ => Nat.two_pow_pos w⟩

theorem enc_rep (hw : 0 < w) (n a : ℕ) (ha : a < 2^w) : Enc w n (rep w n a) (fun _ => a) := by
  refine ⟨?_, fun _ _ => ha⟩
  have h : 2 ≤ 2^w := Nat.pow_le_pow_right (i := 1) (n := 2) (by decide) hw
  rw [rep,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,pow_mul,← Nat.geomSum_eq h,
    mul_comm,mul_sum,pool]
  simp only [pow_mul]

theorem Enc.add (a : Enc w n x f) (b : Enc w n y g)
    (fit : ∀ i < n, f i + g i < 2^w) :
    Enc w n (x+y) (fun i => f i + g i) := by
  refine ⟨?_,fit⟩
  simp only [a.eqn,b.eqn,pool,add_mul,sum_add_distrib]

theorem Enc.sub (a : Enc w n x f) (b : Enc w n y g)
    (le : ∀ i < n, g i ≤ f i) : Enc w n (x-y) (fun i => f i - g i) := by
  have h : x = pool w n (fun i => f i - g i) + y := by
    rw [a.eqn,b.eqn,pool,pool,pool,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← add_mul,Nat.sub_add_cancel (le i (mem_range.mp hi))]
  exact ⟨by rw [h,Nat.add_sub_cancel],fun i hi => (Nat.sub_le ..).trans_lt (a.fit i hi)⟩

theorem Enc.mul (a : Enc w n x f) (c : ℕ)
    (fit : ∀ i < n, f i*c < 2^w) : Enc w n (x*c) (fun i => f i*c) := by
  refine ⟨?_,fit⟩
  rw [a.eqn,pool,pool,sum_mul]
  exact sum_congr rfl (fun _ _ => by ring)

theorem Enc.land (a : Enc w n x f) (b : Enc w n y g) (hw : 0 < w) :
    Enc w n (x &&& y) (fun i => f i &&& g i) := by
  apply enc hw
  intro i
  rw [lane_land,a.atLane,b.atLane]
  split <;> simp

theorem Enc.lor (a : Enc w n x f) (b : Enc w n y g) (hw : 0 < w) :
    Enc w n (x ||| y) (fun i => f i ||| g i) := by
  apply enc hw
  intro i
  rw [lane_lor,a.atLane,b.atLane]
  split <;> simp

theorem Enc.rot (a : Enc w n x f) (hw : 0 < w) {j : ℕ} (hj : j < n) :
    Enc w n (Packed.rot w n x j) (fun i => f ((i+j) % n)) := by
  apply enc hw
  intro i
  rw [Packed.rot, lane_lor, lane_drop, lane_up, lane_lo, a.atLane,a.atLane]
  by_cases hi : i < n
  · rw [ite_eq_left hi]
    by_cases hij : i+j < n
    · rw [ite_eq_left hij,Nat.mod_eq_of_lt hij,ite_eq_left (by omega : i < n - j)]
      simp
    · rw [ite_eq_right hij,ite_eq_right (by omega : ¬i < n - j),
        ite_eq_left (by omega : i-(n-j)<j),ite_eq_left (by omega : i-(n-j)<n)]
      have he : (i+j) % n = i-(n-j) := by
        rw [Nat.mod_eq_sub_mod (by omega : n ≤ i+j),
          Nat.mod_eq_of_lt (by omega : i+j-n<n)]
        omega
      simp [he]
  · simp [hi,show ¬i+j<n by omega,show ¬i<n-j by omega,show ¬i-(n-j)<j by omega]

end Strata.Packed

namespace Strata.Packed

variable {n w x y a b c i : ℕ} {f g : ℕ → ℕ}

theorem enc_single (_hw : 0 < w) (hx : x < 2^w) : Enc w 1 x (fun _ => x) :=
  ⟨by simp [pool], fun _ _ => hx⟩

theorem Enc.ushl (h : Enc w n x f) (d : ℕ) (hf : ∀ i < n, f i * 2^d < 2^w) :
    Enc w n (x <<< d) (fun i => f i * 2^d) := by
  rw [Nat.shiftLeft_eq]
  exact h.mul _ hf

theorem Enc.shr_mask (h : Enc w n x f) (hw : 0 < w) (hab : a + b ≤ w)
    (hf : ∀ i < n, f i < 2^(a+b)) :
    Enc w n ((x >>> a) &&& rep w n (2^b-1)) (fun i => f i / 2^a) := by
  have hle : 2^b ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := enc_rep hw n (2^b-1) (by have := Nat.two_pow_pos b; omega)
  apply enc hw
  intro i
  rw [lane_land,hm.atLane]
  split
  next hi =>
    rw [← h.get hi]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_div_two_pow,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
        lane_bit,Nat.testBit_shiftRight]
    by_cases hj : j < b
    · have he : a+(w*i+j)=w*i+(j+a) := by omega
      rw [lane_bit,he]
      simp [hj,show j < w by omega,show j+a<w by omega]
    · have hh := (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega : a+b ≤ j+a))
      rw [h.get hi,Nat.testBit_lt_two_pow hh]
      simp [hj]
  next => simp

theorem Enc.shr_exact (h : Enc w n x f) (_hw : 0 < w)
    (hg : ∀ i < n, f i = g i * 2^a) :
    Enc w n (x >>> a) g := by
  have fit : ∀ i < n, g i < 2^w := by
    intro i hi
    have h' := h.fit i hi
    rw [hg i hi] at h'
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)) h'
  have h' : x = pool w n g * 2^a := by
    rw [h.eqn,pool,pool,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hg i (Finset.mem_range.mp hi)]
    ring
  refine ⟨?_,fit⟩
  rw [Nat.shiftRight_eq_div_pow,h',Nat.mul_div_cancel _ (Nat.two_pow_pos a)]

theorem and_bit (x a : ℕ) : x &&& (2^a) = if x.testBit a then 2^a else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases h : a = i
  · subst i
    cases x.testBit a <;> simp
  · split <;> simp [h]

theorem guard_bit {a x : ℕ} (h : x < 2^a * 2) :
    x &&& 2^a = if 2^a ≤ x then 2^a else 0 := by
  simp only [and_bit,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  have ht := Nat.two_pow_pos a
  have hh : x / 2^a < 2 := (Nat.div_lt_iff_lt_mul ht).2 (by rw [Nat.mul_comm]; exact h)
  rw [Nat.mod_eq_of_lt hh]
  by_cases ha : 2^a ≤ x
  · rw [ite_eq_left ha]
    have : 1 ≤ x / 2^a := (Nat.le_div_iff_mul_le ht).2 (by simpa)
    rw [ite_eq_left (by omega : x / 2^a = 1)]
  · rw [Nat.div_eq_of_lt (by omega : x < 2^a)]
    simp [ha]

theorem lane_chunk {w W x t r : ℕ} (h : w*(r+1) ≤ W) :
    lane w (lane W x t) r = (x / 2^(W*t+w*r)) % 2^w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [lane_bit,lane_bit,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  rw [Nat.mul_succ] at h
  by_cases hi : i < w
  · simp [hi,show w*r+i<W by omega,show i+(W*t+w*r)=W*t+(w*r+i) by omega]
  · simp [hi]

theorem lane_chunk' {w B x t r : ℕ} (h : r < B) :
    lane w (lane (w*B) x t) r = lane w x (B*t+r) := by
  rw [lane_chunk (Nat.mul_le_mul_left w h),lane,Nat.mul_add, Nat.mul_assoc w B t]

theorem lane_below {w b r : ℕ} (h : r < b) :
    lane w (2^(w*b) - 1) r = 2^w - 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [lane_bit,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
  have ht := Nat.mul_le_mul_left w h
  rw [Nat.mul_succ] at ht
  by_cases hj : j < w
  · simp [hj,show w*r+j<w*b by omega]
  · simp [hj]

theorem lane_above {w b r : ℕ} (h : b ≤ r) :
    lane w (2^(w*b)-1) r = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [lane_bit,Nat.testBit_two_pow_sub_one,Nat.zero_testBit]
  have ht := Nat.mul_le_mul_left w h
  simp [show ¬w*r+j<w*b by omega]

theorem lane_mask {w b N t r : ℕ} (hw : 0 < w) (hb : 0 < b) (hr : r < b) :
    let mask := rep (2*w*b) N ((1 <<< (w*b))-1)
    lane w mask (2*b*t+r) = (if t < N then 2^w-1 else 0) ∧
    lane w mask (2*b*t+b+r) = 0 := by
  dsimp only
  rw [Nat.shiftLeft_eq,one_mul,show 2*w*b=w*(2*b) by ring]
  have hp : 0 < w*(2*b) := by exact Nat.mul_pos hw (Nat.mul_pos (by decide) hb)
  have hf : 2^(w*b)-1 < 2^(w*(2*b)) := by
    have hl := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.mul_le_mul_left w (by omega : b ≤ 2*b))
    have := Nat.two_pow_pos (w*b)
    omega
  have he := (enc_rep hp N _ hf).atLane t
  rw [← lane_chunk' (by omega : r < 2*b), add_assoc (2*b*t), ← lane_chunk' (by omega : b+r<2*b), he]
  split
  · rw [lane_below hr,lane_above (by omega : b ≤ b+r)]
    exact ⟨rfl,rfl⟩
  · simp

end Strata.Packed

namespace Strata.Packed
variable {w k b x y z : ℕ} {f g : ℕ → ℕ}

theorem oneShift (n : ℕ) : 1 <<< n = 2^n := by rw [Nat.shiftLeft_eq, one_mul]

def Spaced (w b x y : ℕ) : Prop :=
  ∀ t r, r < b →
    lane w y (2*b*t+r) = lane w x (b*t+r) ∧ lane w y (2*b*t+b+r) = 0

theorem initially (h : Enc w b x f) : Spaced w b x x := by
  intro t r hr
  cases t with
  | zero =>
    simp only [Nat.mul_zero,zero_add]
    exact ⟨trivial,h.out (by omega)⟩
  | succ t =>
    rw [Nat.mul_succ, Nat.mul_succ b t]
    rw [h.out (show b ≤ 2*b*t+2*b+r by omega),h.out (show b ≤ b*t+b+r by omega),
        h.out (show b ≤ 2*b*t+2*b+b+r by omega)]
    trivial

theorem Spaced.lower (h : Spaced w (2*b) x y) (hb : 0 < b) (t r : ℕ) (hr : r < b) :
    lane w (y ||| (y <<< (w*b))) (2*b*t+r) = lane w x (b*t+r) := by
  rw [lane_lor,lane_up]
  rcases Nat.even_or_odd t with ⟨p,hp⟩|⟨p,hp⟩
  · rw [hp, show 2*b*(p+p)+r=2*(2*b)*p+r by ring,
      (h p r (by omega)).1, show b*(p+p)=2*b*p by ring]
    cases p with
    | zero => simp [hr]
    | succ p =>
      rw [ite_eq_right (show ¬2*(2*b)*(p+1)+r < b by rw [Nat.mul_succ]; omega)]
      have he : 2*(2*b)*(p+1)+r-b=2*(2*b)*p+2*b+(b+r) := by
        rw [Nat.mul_succ]
        omega
      rw [he,(h p (b+r) (by omega)).2]
      simp
  · rw [hp,show 2*b*(2*p+1)+r=2*(2*b)*p+2*b+r by ring,
        (h p r (by omega)).2,ite_eq_right (show ¬2*(2*b)*p+2*b+r<b by omega)]
    rw [show 2*(2*b)*p+2*b+r-b=2*(2*b)*p+(b+r) by omega,
        (h p (b+r) (by omega)).1,show b*(2*p+1)+r=2*b*p+(b+r) by ring]
    simp

theorem Spaced.advance (hw : 0 < w) (h : Spaced w (2*b) x y) (hb : 0 < b)
    {N : ℕ} (e : Enc w (b*N) x f) :
    Spaced w b x ((y ||| (y <<< (w*b))) &&& rep (2*w*b) N ((1 <<< (w*b))-1)) := by
  intro t r hr
  obtain ⟨hl,hu⟩ := lane_mask (t := t) (N := N) hw hb hr
  rw [lane_land, lane_land, hl, hu, h.lower hb t r hr]
  by_cases ht : t < N
  · rw [ite_eq_left ht,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (lane_lt ..)]
    simp
  · rw [ite_eq_right ht,e.out ((Nat.mul_le_mul_left b (show N ≤ t by omega)).trans
        (Nat.le_add_right _ r))]
    simp

theorem Spaced.final (hw : 0 < w) {i : ℕ} (hi : i ≤ k)
    (e : Enc w (2^k) x f) (h : Spaced w (2^i) x y) :
    Spaced w 1 x (spread w k i y) := by
  induction i generalizing y with
  | zero => exact h
  | succ i ih =>
    rw [pow_succ'] at h
    rw [spread,sliceMask, oneShift, oneShift]
    have he : 2^i*(2^k >>> i)=2^k := by
      rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel' (Nat.pow_dvd_pow 2 (by omega : i ≤ k))]
    apply ih (by omega)
    apply Spaced.advance hw h (Nat.two_pow_pos _)
    rw [he]
    exact e

theorem interleaved (hw : 0 < w) (e : Enc w (2^k) x f) (i : ℕ) :
    lane w (spread w k k x) (2*i) = lane w x i ∧
    lane w (spread w k k x) (2*i+1) = 0 := by
  simpa only [mul_one,one_mul,add_zero] using
    (initially e).final hw le_rfl e i 0 (by decide)

theorem woven (hw : 0 < w) (e : Enc w (2^k) x f) (d : Enc w (2^k) y g) (i : ℕ) :
    lane w (weave w k x y) (2*i) = lane w x i ∧
    lane w (weave w k x y) (2*i+1) = lane w y i := by
  have h := interleaved hw e i
  have h' := interleaved hw d i
  have up (v j : ℕ) : lane w (v <<< w) j =
      if j < 1 then 0 else lane w v (j-1) := by simpa using lane_up w v 1 j
  rw [weave,lane_lor,lane_lor,h.1,h.2,up,up,ite_eq_right (show ¬2*i+1<1 by omega),
    Nat.add_sub_cancel,h'.1]
  cases i with
  | zero => simp
  | succ i =>
    rw [ite_eq_right (show ¬2*(i+1)<1 by omega),show 2*(i+1)-1=2*i+1 by omega,
        (interleaved hw d i).2]
    simp

theorem Enc.weave (hw : 0 < w) (e : Enc w (2^k) x f) (d : Enc w (2^k) y g) :
    Enc w (2^(k+1)) (Packed.weave w k x y)
      (fun i => if i % 2 = 0 then f (i/2) else g (i/2)) := by
  apply enc hw
  intro j
  rw [pow_succ']
  rcases Nat.even_or_odd j with ⟨i,hi⟩|⟨i,hi⟩
  · rw [hi,← two_mul,(woven hw e d i).1,e.atLane,ite_eq_left (show 2*i % 2=0 by omega),
        show 2*i/2=i by omega]
    simp
  · rw [hi,(woven hw e d i).2,d.atLane,ite_eq_right (show ¬(2*i+1) % 2=0 by omega),
        show (2*i+1)/2=i by omega]
    by_cases ht : i < 2^k
    · rw [ite_eq_left ht,ite_eq_left (by omega : 2*i+1<2*2^k)]
    · rw [ite_eq_right ht,ite_eq_right (by omega : ¬2*i+1<2*2^k)]

end Strata.Packed

end A153330Goal3Proof
