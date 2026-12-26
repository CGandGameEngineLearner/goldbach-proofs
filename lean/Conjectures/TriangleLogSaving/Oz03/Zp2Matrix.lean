import Conjectures.TriangleLogSaving.Oz03.Zp2Gale
import Conjectures.TriangleLogSaving.Oz03.ZMasks
import Conjectures.TriangleLogSaving.Oz03.ZSupport
import Conjectures.TriangleLogSaving.Ow03.Fast

/- Reuse of the erasure proof by bfvx, goldbach-proofs
   98656dae187e2d16de2b341f10edbd4aa48af92e (Apache-2.0).
   Its required lemmas are bundled under separate names so this
   proof checks independently of the new registry entries. -/

/- Three fixed relations on 183 rows and a fourth relation supplied by
   the last repair. Only the first 181 rows can be erased here. -/
namespace OZ03Rows2.Gale
open Finset
open scoped Classical

def extraCoeff (k i : ℕ) : ℤ := if i < 181 then OW03.fastR k i else 0

def expanded (k i : ℕ) : V :=
  ⟨(g i).u0,(g i).u1,(g i).u2,extraCoeff k i,0⟩

def pivot : V := ⟨0,0,0,0,1⟩

def acc (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => acc k i + extraCoeff k i * 2^(192*i)

def total (k : ℕ) : V :=
  ⟨packed.u0,packed.u1,packed.u2,acc k 183,0⟩

def ignoreAt (k : ℕ) : ℕ :=
  if k = 0 then 2^(192*121+191) else
  if k = 3 then 2^(192*44+191) ||| 2^(192*104+191) else
  if k = 4 then 2^(192*44+191) ||| 2^(192*104+191) else
  if k = 7 then 2^(192*121+191) else
  if k = 11 then 2^(192*120+191) else
  if k = 19 then 2^(192*121+191) else
  if k = 23 then 2^(192*121+191) else
  if k = 27 then 2^(192*121+191) else
  if k = 30 then 2^(192*120+191) else
  if k = 39 then 2^(192*44+191) ||| 2^(192*104+191) else
  if k = 40 then 2^(192*44+191) ||| 2^(192*104+191) else
  0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem ignored : ∀ k ∈ OZ03Ext.pool 2, ∀ e ∈ range 181,
    (ignoreAt k).testBit (192*e+191) = (OZ03Ext.failMask 2 k).testBit e := by decide +kernel

private theorem acc_eq (k n : ℕ) :
    acc k n = ∑ i ∈ range n, extraCoeff k i * (2:ℤ)^(192*i) := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc,ih,sum_range_succ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem total_eq (k : ℕ) (j : Fin 5) :
    (total k).get j = ∑ i ∈ I, (expanded k i).get j * (2:ℤ)^(192*i) := by
  fin_cases j
  · exact pack_get 0
  · exact pack_get 1
  · exact pack_get 2
  · exact acc_eq k 183
  · change (0:ℤ) = ∑ i ∈ I, 0 * (2:ℤ)^(192*i)
    simp

private theorem product_eq (k : ℕ) (n : V) :
    dot n (total k) = ∑ i ∈ I, dot n (expanded k i) * (2:ℤ)^(192*i) := by
  simp only [dot_sum,total_eq,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

private theorem expanded_size {k : ℕ} (hk : k < 42) {i : ℕ} (hi : i ∈ I) (j : Fin 5) :
    |(expanded k i).get j| ≤ ((2^36:ℕ):ℤ) := by
  have b (q : Fin 5) : |(g i).get q| ≤ ((2^36:ℕ):ℤ) :=
    (scalar _ (points _ hi) q).trans (by decide)
  fin_cases j
  · exact b 0
  · exact b 1
  · exact b 2
  · change |extraCoeff k i| ≤ _
    unfold extraCoeff
    split
    next lt => exact (OW03.small_fastR hk i (mem_range.mpr lt)).le.trans (by norm_num)
    next => norm_num
  · change |(0:ℤ)| ≤ _
    norm_num

private theorem limited {k : ℕ} (hk : k < 42) (n : V) (sn : small n (2^120) = true)
    {i : ℕ} (hi : i ∈ I) :
    |dot n (expanded k i)| < (2:ℤ)^191 := by
  rw [dot_sum]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  have ub (j : Fin 5) : |n.get j * (expanded k i).get j| ≤
      ((2^120:ℕ):ℤ) * ((2^36:ℕ):ℤ) := by
    rw [abs_mul]
    exact mul_le_mul (scalar n sn j) (expanded_size hk hi j) (abs_nonneg _) (by positivity)
  refine (sum_le_sum (fun j _ => ub j)).trans_lt ?_
  norm_num

def detCheck (k a b c : ℕ) : Bool :=
  let n := normal (expanded k a) (expanded k b) (expanded k c) pivot
  let X := ((laneT:ℤ) + dot n (total k)).toNat
  let F := exc (a,a) ||| exc (b,b) ||| exc (c,c) ||| ignoreAt k
  small n (2^120) && (((X &&& laneM) + laneM) ||| F) &&& laneT == laneT

set_option maxHeartbeats 2500000 in
theorem nonsingular {k a b c e : ℕ} (hk : k ∈ OZ03Ext.pool 2) (bound : k < 42)
    (he : e < 181) (out : (OZ03Ext.failMask 2 k).testBit e = false)
    (ae : a ≠ e) (be : b ≠ e) (ce : c ≠ e) (h : detCheck k a b c = true) :
    dot (normal (expanded k a) (expanded k b) (expanded k c) pivot) (expanded k e) ≠ 0 := by
  unfold detCheck at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨sn,hx⟩ := h
  let n := normal (expanded k a) (expanded k b) (expanded k c) pivot
  apply packed_nonzero (n := 183) (fun i => dot n (expanded k i)) laneR laneM laneT
    ((laneT:ℤ) + dot n (total k)).toNat
    (exc (a,a) ||| exc (b,b) ||| exc (c,c) ||| ignoreAt k)
    (packed_R _) rfl rfl ?_ (fun _ ht => limited bound n sn (mem_range.mpr ht))
    (eq_of_beq hx) e (by omega)
  · rw [Nat.testBit_or,Nat.testBit_or,Nat.testBit_or,ignored k hk _ (mem_range.mpr he),out]
    have step (x : ℕ) (hxe : x ≠ e) : (exc (x,x)).testBit (192*e+191) = false := by
      rw [exc,ite_eq_left rfl,Nat.testBit_two_pow]
      apply decide_eq_false
      dsimp
      omega
    rw [step a ae,step b be,step c ce]
    rfl
  · rw [product_eq]
    rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem original_code :
    ∀ i ∈ range 181, code i = PairErasure.code i := by decide +kernel

lemma linear_eq (i : ℕ) (hi : i < 181) (v : ℕ → ℝ) :
    lin v i = PairErasure.lin v i := by
  have h : row i = PairErasure.row i := by
    unfold row
    rw [original_code i (mem_range.mpr hi)]
    rfl
  unfold lin
  rw [h]
  rfl

theorem more_balance {k : ℕ} (hk : k < 42) {v : ℕ → ℝ}
    (z : PairErasure.obs (OW02.w k) v = 0) (j : Fin 5) :
    ∑ i ∈ I, lin v i * ((expanded k i).get j : ℝ) = 0 := by
  fin_cases j
  · exact balance v 0
  · exact balance v 1
  · exact balance v 2
  · change ∑ i ∈ I, lin v i * (extraCoeff k i : ℝ) = 0
    have inc : range 181 ⊆ I := range_mono (by decide : 181 ≤ 183)
    rw [← sum_subset inc (show ∀ i ∈ I, i ∉ range 181 → lin v i * (extraCoeff k i : ℝ) = 0 from
      fun i _ hi => by simp [extraCoeff,show ¬ i < 181 from mt mem_range.mpr hi])]
    refine Eq.trans ?_ (OW03.orth_fastR hk z)
    apply sum_congr rfl
    intro i hi
    rw [linear_eq i (mem_range.mp hi),extraCoeff,ite_eq_left (mem_range.mp hi),mul_comm]
  · change ∑ i ∈ I, lin v i * ((0:ℤ):ℝ) = 0
    simp

theorem kill {k a b c e : ℕ} (hk : k ∈ OZ03Ext.pool 2) (bound : k < 42)
    (he : e < 181) (out : (OZ03Ext.failMask 2 k).testBit e = false)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ae : a ≠ e) (be : b ≠ e) (ce : c ≠ e) (h : detCheck k a b c = true)
    {v : ℕ → ℝ} (z : PairErasure.obs (OW02.w k) v = 0)
    (hs : ∀ i ∈ I, i ≠ e → lin v i ≠ 0 → i ∈ ({a,b,c} : Finset ℕ)) :
    lin v a = 0 := by
  have hei : e ∈ I := mem_range.mpr (show e < 183 by omega)
  have det := nonsingular hk bound he out ae be ce h
  refine (independent (r := lin v a) (s := lin v b) (t := lin v c)
    (u := 0) (z := lin v e) det ?_).1
  intro j
  rw [zero_mul,add_zero]
  exact OZ03Ext.four_sum ha hb hc hei ab ac ae bc be ce (lin v)
    (fun i => ((expanded k i).get j : ℝ)) hs (more_balance bound z j)

end OZ03Rows2.Gale
