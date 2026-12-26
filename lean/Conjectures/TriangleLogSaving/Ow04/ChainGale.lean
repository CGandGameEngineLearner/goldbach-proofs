import Conjectures.TriangleLogSaving.Ow04.ChainData
import Conjectures.TriangleLogSaving.Ow04.OWIncidence

/- Adapted for the 184-row OW04 table from rrnadesuwa's Ou04,
   goldbach-proofs ff81ac94af31a1074557311bac1b6604cc735c2a, Apache-2.0.
   We regenerate incidence, clique and linear certificates for the new rows. -/
/- Original Ou04 notice follows.
   For Ou04 we replace the seven additional rows and all associated
certificates. Strict positivity rules out properly nested and disjoint
bisecting cuts. We adapt arithmetic and cover verification from Oj04
under the Apache 2.0 license. Source and original notice follow.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f3ac0d6f02e17f7dd7ff39b0557c866a59188203/lean/Conjectures/TriangleLogSaving/Oj04 -/
/- Adapted from the Apache-2.0 Oh05 proofs by carl-joseph-lee,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c33fb4e14d98/lean/Conjectures/TriangleLogSaving/Oh05
Modified for Oj04: changed completion, incidence tables, linear algebra
and support certificates. The original proof structure is used with the
new row data and fresh kernel checks. -/

-- Separation
namespace OWFixed
open Finset

/- Each block is written least significant first. The leading bit is reserved
   for the carry from adding the low-bit mask within that block. -/
private def summitLanes (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, f i * 2 ^ (192 * i)

private theorem summitLanes_step (n : ℕ) (f : ℕ → ℕ) :
    summitLanes (n+1) f = f 0 + 2^192 * summitLanes n (fun i => f (i+1)) := by
  unfold summitLanes
  rw [sum_range_succ', mul_sum]
  simp only [mul_zero, pow_zero, mul_one]
  rw [add_comm]
  refine congrArg (fun z => f 0 + z) ?_
  apply sum_congr rfl
  intro i _
  rw [Nat.mul_add, Nat.mul_one, pow_add]
  ring

private theorem summitLanes_modAnd (x y : ℕ) :
    (x &&& y) % 2^192 = ((x % 2^192) &&& (y % 2^192)) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_and]
  cases decide (k < 192) <;> simp

private theorem summitLanes_divAnd (x y : ℕ) :
    (x &&& y) / 2^192 = ((x / 2^192) &&& (y / 2^192)) := by
  simp only [← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_shiftRight, Nat.testBit_and]

private theorem summitLanes_andStep (a b x y : ℕ) (ha : a < 2^192) (hb : b < 2^192) :
    ((a + 2^192 * x) &&& (b + 2^192 * y)) = (a &&& b) + 2^192 * (x &&& y) := by
  let u := (a + 2^192 * x) &&& (b + 2^192 * y)
  have hlo : u % 2^192 = (a &&& b) := by
    unfold u
    rw [summitLanes_modAnd, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hhi : u / 2^192 = (x &&& y) := by
    unfold u
    rw [summitLanes_divAnd, Nat.add_mul_div_left _ _ (by decide),
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
      zero_add, zero_add]
  exact (Nat.mod_add_div u (2^192)).symm.trans (by rw [hlo, hhi])

private theorem summitLanes_and (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2^192) :
    (summitLanes n f &&& summitLanes n (fun _ => 2^191-1)) =
      summitLanes n (fun i => f i &&& (2^191-1)) := by
  induction n generalizing f with
  | zero => simp [summitLanes]
  | succ n ih =>
    rw [summitLanes_step, summitLanes_step, summitLanes_step,
      summitLanes_andStep _ _ _ _ (hf 0 (by omega)) (by decide)]
    rw [ih (fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))]

private theorem summitLanes_bit (n i : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j < 2^192)
    (hi : i < n) :
    (summitLanes n f).testBit (192*i+191) = (f i).testBit 191 := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [summitLanes_step]
    have h0 := hf 0 (by omega)
    cases i with
    | zero =>
      have hm : (f 0 + 2^192 * summitLanes n (fun i => f (i+1))) % 2^192 = f 0 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
      simpa only [Nat.testBit_mod_two_pow, show decide (191 < 192) = true by decide,
        Bool.true_and, Nat.mul_zero, Nat.zero_add] using
        congrArg (fun z : ℕ => z.testBit 191) hm
    | succ i =>
      rw [show 192*(i+1)+191 = 192+(192*i+191) by omega, ← Nat.testBit_shiftRight,
        Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt h0, zero_add]
      exact ih i (fun j => f (j+1)) (fun j hj => hf (j+1) (by omega)) (by omega)

private theorem summitLanes_const (n c : ℕ) :
    c * (∑ i ∈ range n, (2 : ℕ) ^ (192*i)) = summitLanes n (fun _ => c) := by
  rw [summitLanes, mul_sum]

private theorem summitLanes_lowAdd (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2^192) :
    (summitLanes n f &&& summitLanes n (fun _ => 2^191-1)) +
        summitLanes n (fun _ => 2^191-1) =
      summitLanes n (fun i => (f i &&& (2^191-1)) + (2^191-1)) := by
  rw [summitLanes_and n f hf]
  unfold summitLanes
  simp only [add_mul, sum_add_distrib]

private theorem summitLanes_encode (n : ℕ) (d : ℕ → ℤ)
    (hd : ∀ i < n, |d i| < (2:ℤ)^191) :
    ((↑(summitLanes n (fun _ => 2^191)) : ℤ) +
      ∑ i ∈ range n, d i * 2^(192*i)).toNat =
    summitLanes n (fun i => ((2:ℤ)^191 + d i).toNat) := by
  have he :
      (↑(summitLanes n (fun _ => 2^191)) : ℤ) +
        (∑ i ∈ range n, d i * 2^(192*i)) =
      ↑(summitLanes n (fun i => ((2:ℤ)^191 + d i).toNat)) := by
    unfold summitLanes
    rw [Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hb := abs_lt.mp (hd i (mem_range.mp hi))
    have hn : (0 : ℤ) ≤ 2^191 + d i := by omega
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.toNat_of_nonneg hn, add_mul]
  rw [he, Int.toNat_natCast]

/-- An unmarked lane of the nonzero test cannot represent a zero integer.
The supplied constants may be evaluated separately from the lane sums. -/
theorem packed_nonzero {n : ℕ} (d : ℕ → ℤ) (R M T X E : ℕ)
    (hR : R = ∑ i ∈ range n, 2^(192*i))
    (hM : M = (2^191-1)*R)
    (hT : T = 2^191*R)
    (hX : X = ((T:ℤ) + ∑ i ∈ range n, d i * 2^(192*i)).toNat)
    (hd : ∀ i < n, |d i| < (2:ℤ)^191)
    (hc : ((((X &&& M) + M) ||| E) &&& T) = T) :
    ∀ i < n, E.testBit (192*i+191) = false → d i ≠ 0 := by
  let f := fun i => ((2:ℤ)^191 + d i).toNat
  have hf : ∀ i < n, f i < 2^192 := by
    intro i hi
    have hb := abs_lt.mp (hd i hi)
    dsimp only [f]
    omega
  have hM' : M = summitLanes n (fun _ => 2^191-1) := by
    rw [hM, hR, summitLanes_const]
  have hT' : T = summitLanes n (fun _ => 2^191) := by
    rw [hT, hR, summitLanes_const]
  have hX' : X = summitLanes n f := by
    rw [hX, hT', summitLanes_encode n d hd]
  intro i hi he hz
  have htop : T.testBit (192*i+191) = true := by
    rw [hT', summitLanes_bit n i _ (fun _ _ => by decide) hi]
    decide
  have hlow : ((X &&& M) + M).testBit (192*i+191) = false := by
    have hbound : ∀ j < n, (f j &&& (2^191-1)) + (2^191-1) < 2^192 := by
      intro j _
      have h : (f j &&& (2^191-1)) ≤ 2^191-1 := Nat.and_le_right
      omega
    rw [hX', hM', summitLanes_lowAdd n f hf, summitLanes_bit n i _ hbound hi]
    dsimp only [f]
    rw [hz]
    decide
  have hbit := congrArg (fun z : ℕ => z.testBit (192*i+191)) hc
  simp only [Nat.testBit_and, Nat.testBit_or, htop, hlow, he] at hbit
  contradiction

end OWFixed

namespace OWFixed
open Finset

/-- The lane multiplier can be supplied as a single closed quotient. -/
theorem packed_R (n : ℕ) :
    (2^(192*n)-1)/(2^192-1) = ∑ i ∈ range n, (2:ℕ)^(192*i) := by
  symm
  apply Nat.eq_div_of_mul_eq_left (by decide)
  have h := geom_sum_mul_add ((2:ℕ)^192-1) n
  rw [Nat.sub_add_cancel (by decide : 1 ≤ (2:ℕ)^192)] at h
  simp only [← pow_mul] at h
  exact Nat.eq_sub_of_add_eq h

end OWFixed

namespace OWFixed.Gale
open Finset

/-- Evaluate a signed sum in base 2^192 by Horner's rule. -/
private def horner (k : Fin 5) : List V → ℤ
| [] => 0
| a :: xs => a.get k + 2^192 * horner k xs

private theorem horner_spec (k : Fin 5) (xs : List V) :
    horner k xs = ∑ i ∈ range xs.length, (xs.getD i zeroV).get k * (2:ℤ)^(192*i) := by
  induction xs with
  | nil => simp [horner]
  | cons a ys ih =>
    rw [horner,ih,List.length_cons,sum_range_succ',mul_sum]
    simp only [List.getD_cons_succ,List.getD_cons_zero,mul_zero,pow_zero,mul_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.mul_succ,pow_add]
    ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem packaged : ∀ k : Fin 5, packed.get k = horner k vectors := by decide +kernel

set_option maxRecDepth 4096 in
private theorem pack_get (k : Fin 5) :
    packed.get k = ∑ i ∈ I, (g i).get k * (2:ℤ)^(192*i) := by
  have hlen : vectors.length = 184 := by decide +kernel
  rw [packaged,horner_spec,hlen]
  rfl

private theorem dot_sum (n v : V) : dot n v = ∑ k, n.get k * v.get k := by
  simp only [Fin.sum_univ_succ,Fintype.sum_empty,add_zero]
  change dot n v = n.u0 * v.u0 + (n.u1 * v.u1 + (n.u2 * v.u2 + (n.u3 * v.u3 + n.u4 * v.u4)))
  simp only [dot,add_assoc]

private theorem dot_packed (n : V) :
    dot n packed = ∑ i ∈ I, dot n (g i) * (2:ℤ)^(192*i) := by
  simp only [dot_sum,pack_get,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

private theorem scalar (v : V) {t : ℕ} (s : small v t = true) (i : Fin 5) :
    |v.get i| ≤ (t : ℤ) := by
  rw [← Int.natCast_natAbs]
  apply Int.ofNat_le.mpr
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at s
  fin_cases i
  · exact s.1.1.1.1.le
  · exact s.1.1.1.2.le
  · exact s.1.1.2.le
  · exact s.1.2.le
  · exact s.2.le

set_option maxRecDepth 8192 in
private theorem points : ∀ i ∈ I, small (g i) (2^28) = true := by decide +kernel

private theorem fits (n : V) (s : small n (2^112) = true) {i : ℕ} (hi : i ∈ I) :
    |dot n (g i)| < (2:ℤ)^191 := by
  rw [dot_sum]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  have ub (k : Fin 5) : |n.get k * (g i).get k| ≤ ((2^112:ℕ):ℤ) * ((2^28:ℕ):ℤ) := by
    rw [abs_mul]
    exact mul_le_mul (scalar n s k) (scalar _ (points _ hi) k) (abs_nonneg _) (by positivity)
  refine (sum_le_sum (fun k _ => ub k)).trans_lt ?_
  norm_num

def unused (a : Slot) (i : ℕ) := a.length = 1 → a.headD 0 ≠ i

private theorem exc_zero {a : Slot} {i : ℕ} (h : unused a i) :
    (exc a).testBit (192*i+191) = false := by
  unfold exc
  split
  next ha =>
    rw [Nat.testBit_two_pow,decide_eq_false_iff_not]
    exact fun e => h ha (by omega)
  simp

/-- If the erased label is outside the singleton slots, the cofactor
normal separates it from the four columns chosen in the frame. -/
theorem detected {a b c d : Slot} (h : screen a b c d = true)
    {i : ℕ} (hi : i ∈ I) (ha : unused a i) (hb : unused b i)
    (hc : unused c i) (hd : unused d i) :
    dot (normal (col a) (col b) (col c) (col d)) (g i) ≠ 0 := by
  unfold screen at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hs,h⟩ := h
  let n := normal (col a) (col b) (col c) (col d)
  apply packed_nonzero (n := 184) (fun i => dot n (g i)) laneR laneM laneT
    ((laneT:ℤ) + dot n packed).toNat (exc a ||| exc b ||| exc c ||| exc d)
    (packed_R _) rfl rfl ?_ (fun _ ht => fits n hs (mem_range.mpr ht)) (eq_of_beq h)
    i (mem_range.mp hi)
  · simp only [Nat.testBit_or,exc_zero ha,exc_zero hb,exc_zero hc,exc_zero hd]
    rfl
  · rw [dot_packed]
    rfl

end OWFixed.Gale

namespace OWFixed.Gale
open Finset
open scoped Classical

private theorem spare (a b c d : Slot) :
    ∃ i ∈ I, unused a i ∧ unused b i ∧ unused c i ∧ unused d i := by
  have hn : ¬ I ⊆ {a.headD 0,b.headD 0,c.headD 0,d.headD 0} := by
    intro hk
    have hh := card_le_card hk
    have hi : I.card = 184 := card_range _
    have s := card_insert_le (a.headD 0) ({b.headD 0,c.headD 0,d.headD 0} : Finset ℕ)
    have t := card_insert_le (b.headD 0) ({c.headD 0,d.headD 0} : Finset ℕ)
    have u := card_insert_le (c.headD 0) ({d.headD 0} : Finset ℕ)
    rw [card_singleton] at u
    omega
  obtain ⟨i,hi,hs⟩ := not_subset.mp hn
  simp only [mem_insert,mem_singleton,not_or] at hs
  exact ⟨i,hi,fun _ => Ne.symm hs.1,fun _ => Ne.symm hs.2.1,fun _ => Ne.symm hs.2.2.1,
    fun _ => Ne.symm hs.2.2.2⟩

theorem free {a b c d : Slot} (ok : screen a b c d = true)
    {r s t u : ℝ} (eq : ∀ k, r * ((col a).get k : ℝ) + s * ((col b).get k : ℝ) +
      t * ((col c).get k : ℝ) + u * ((col d).get k : ℝ) = 0) :
    r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0 := by
  obtain ⟨i,hi,ha,hb,hc,hd⟩ := spare a b c d
  obtain ⟨hr,hs,ht,hu,_⟩ := independent (r := r) (s := s) (t := t) (u := u) (z := 0)
    (detected ok hi ha hb hc hd) (fun k => by rw [zero_mul,add_zero,eq k])
  exact ⟨hr,hs,ht,hu⟩

private theorem coincides {a : Slot} {e : ℕ} (hu : ¬ unused a e) : col a = g e := by
  unfold unused at hu
  push Not at hu
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hu.1
  have hh : i = e := hu.2
  rw [hh]
  simp [col,V.plus,zeroV]

/-- If the erased column is already a singleton slot, its un-erased
coefficient is zero. Combine the two copies and use four-way independence.
Otherwise the five columns are independent. -/
theorem eliminate {a b c d : Slot} (ok : screen a b c d = true) {e : ℕ} (he : e ∈ I)
    {r s t u z : ℝ} (ha : ¬ unused a e → r = 0) (hb : ¬ unused b e → s = 0)
    (hc : ¬ unused c e → t = 0) (hd : ¬ unused d e → u = 0)
    (eq : ∀ k, r * ((col a).get k : ℝ) + s * ((col b).get k : ℝ) +
      t * ((col c).get k : ℝ) + u * ((col d).get k : ℝ) + z * ((g e).get k : ℝ) = 0) :
    r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0 ∧ z = 0 := by
  by_cases ha' : unused a e
  case neg =>
    have h0 := ha ha'
    rw [←coincides ha'] at eq
    obtain ⟨pr,ps,pt,pu⟩ := free (r := r+z) (s := s) (t := t) (u := u) ok
      (fun k => by rw [add_mul]; linarith only [eq k])
    exact ⟨h0,ps,pt,pu,by linarith only [h0,pr]⟩
  by_cases hb' : unused b e
  case neg =>
    have h0 := hb hb'
    rw [←coincides hb'] at eq
    obtain ⟨pr,ps,pt,pu⟩ := free (r := r) (s := s+z) (t := t) (u := u) ok
      (fun k => by rw [add_mul]; linarith only [eq k])
    exact ⟨pr,h0,pt,pu,by linarith only [h0,ps]⟩
  by_cases hc' : unused c e
  case neg =>
    have h0 := hc hc'
    rw [←coincides hc'] at eq
    obtain ⟨pr,ps,pt,pu⟩ := free (r := r) (s := s) (t := t+z) (u := u) ok
      (fun k => by rw [add_mul]; linarith only [eq k])
    exact ⟨pr,ps,h0,pu,by linarith only [h0,pt]⟩
  by_cases hd' : unused d e
  case neg =>
    have h0 := hd hd'
    rw [←coincides hd'] at eq
    obtain ⟨pr,ps,pt,pu⟩ := free (r := r) (s := s) (t := t) (u := u+z) ok
      (fun k => by rw [add_mul]; linarith only [eq k])
    exact ⟨pr,ps,pt,h0,by linarith only [h0,pu]⟩
  exact independent (detected ok he ha' hb' hc' hd') eq

end OWFixed.Gale

/-!
Each Gale coordinate sums over an incident column to half of its total.
This verifies the five linear relations on the signed readings.
-/

namespace OWFixed.Gale
open Finset

private def balanceCheck (k : Fin 5) : Bool :=
  let f := fun i => (g i).get k
  let total := ((List.range 184).map f).sum
  (List.range 171).all fun x => total == 2 * ((column x).map f).sum

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem balanceTest (k : Fin 5) : balanceCheck k = true := by
  fin_cases k <;> decide +kernel

private lemma column_balance_int (k : Fin 5) {x : ℕ} (hx : x ∈ D) :
    (∑ i ∈ I, (g i).get k) = 2 * ∑ i ∈ I with x ∈ row i, (g i).get k := by
  have hc : I.filter (fun i => x ∈ row i) = (column x).toFinset := by
    ext i
    simp [mem_column hx]
  rw [hc, List.sum_toFinset _ (column_nodup hx)]
  unfold I
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  exact eq_of_beq (List.all_eq_true.mp (balanceTest k) x (List.mem_range.mpr (mem_range.mp hx)))

private lemma column_balance (k : Fin 5) {x : ℕ} (hx : x ∈ D) (a : ℝ) :
    ∑ i ∈ I, (if x ∈ row i then -a else a) * ((g i).get k : ℝ) = 0 := by
  have hr : (∑ i ∈ I, ((g i).get k : ℝ)) =
      2 * ∑ i ∈ I with x ∈ row i, ((g i).get k : ℝ) := by
    exact_mod_cast column_balance_int k hx
  have hs (i : ℕ) : (if x ∈ row i then -a else a) * ((g i).get k : ℝ) =
      a * ((g i).get k : ℝ) - (a * 2) * (if x ∈ row i then ((g i).get k : ℝ) else 0) := by
    split <;> ring
  simp only [hs, sum_sub_distrib, ← mul_sum, ← sum_filter]
  rw [hr]
  ring

theorem balance (d : ℕ → ℝ) (k : Fin 5) :
    ∑ i ∈ I, lin d i * ((g i).get k : ℝ) = 0 := by
  simp only [lin, sum_mul]
  rw [sum_comm]
  exact sum_eq_zero fun x hx => column_balance k hx (d x)

end OWFixed.Gale

namespace OWFixed.Gale
open Finset
open scoped Classical

noncomputable def drop (e : ℕ) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = e then 0 else lin d i

variable {e : ℕ} {m d : ℕ → ℝ}

private theorem active_iff {i : ℕ} (hi : i ∈ I) :
    drop e d i ≠ 0 ↔ i ∈ active e d := by
  by_cases he : i = e <;> simp [drop,mem_active,he,hi]

private theorem col_sum (s : Slot) (hn : s.Nodup) (k : Fin 5) :
    ((col s).get k : ℝ) = ∑ i ∈ sides s, ((g i).get k : ℝ) := by
  induction s with
  | nil =>
    simp only [col,sides,List.toFinset_nil,sum_empty]
    fin_cases k <;> simp [V.get,zeroV]
  | cons i s ih =>
    obtain ⟨hne,ht⟩ := List.nodup_cons.mp hn
    rw [col, V.plus_get, Int.cast_add, ih ht]
    simp only [sides, List.toFinset_cons, sum_insert (show i ∉ s.toFinset by simpa using hne)]

private theorem choice_of_mem (s t : Slot) (h : t.Sublist s) (hne : t ≠ []) :
    t ∈ choices s := by
  exact List.mem_filter.mpr ⟨List.mem_sublists.mpr h, by simpa using hne⟩

/- On a chain, all active rows have the same signed difference. The
   new column is the sum over the nonempty sublist of active rows.
   If every difference vanishes, use the whole chain with weight zero. -/
private theorem compress (h : Scene e m d) {s : Slot} (hs : admissible s) :
    ∃ u ∈ choices s, ∃ r : ℝ, (¬ unused u e → r = 0) ∧
      (r = 0 → ∀ i ∈ sides s, drop e d i = 0) ∧
      ∀ k, (∑ i ∈ sides s, drop e d i * ((g i).get k : ℝ)) = r * ((col u).get k : ℝ) := by
  by_cases hz : ∀ i ∈ sides s, drop e d i = 0
  · refine ⟨s,choice_of_mem _ _ (List.Sublist.refl _) hs.1,0,fun _ => rfl,fun _ => hz,?_⟩
    intro k
    rw [zero_mul]
    exact sum_eq_zero fun i hi => by rw [hz _ hi, zero_mul]
  push Not at hz
  obtain ⟨i,hi,hn⟩ := hz
  let t := s.filter fun j => decide (drop e d j ≠ 0)
  have ht (j : ℕ) : j ∈ sides t ↔ j ∈ sides s ∧ drop e d j ≠ 0 := by
    simp [t,sides]
  have him : i ∈ t := List.mem_toFinset.mp ((ht i).mpr ⟨hi,hn⟩)
  have hs' : t.Sublist s := List.filter_sublist
  have ht' : t ≠ [] := by intro he; rw [he] at him; simp at him
  refine ⟨t, choice_of_mem _ _ hs' ht', drop e d i, ?_, fun z => (hn z).elim, ?_⟩
  · intro hu
    unfold unused at hu
    push Not at hu
    obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp hu.1
    have hi' : i = j := by simpa [hj] using him
    have hj' : j = e := by simpa [hj] using hu.2
    simp [drop,hi',hj']
  intro k
  rw [col_sum t (hs.2.1.sublist hs') k, mul_sum]
  rw [← sum_subset (s₁ := sides t) (s₂ := sides s)
    (fun j hj => ((ht j).mp hj).1)
    (show ∀ j ∈ sides s, j ∉ sides t → drop e d j * ((g j).get k : ℝ) = 0 from by
      intro j hj hnot
      have hzero : drop e d j = 0 := by
        by_contra hne
        exact hnot ((ht j).mpr ⟨hj,hne⟩)
      rw [hzero,zero_mul])]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hj,hnj⟩ := (ht j).mp hj
  have ai := (active_iff (hs.2.2.1 hi)).mp hn
  have aj := (active_iff (hs.2.2.1 hj)).mp hnj
  have same : lin d j = lin d i := by
    rcases hs.2.2.2 j hj i hi with left|right
    · exact h.tied aj ai left
    · exact (h.tied ai aj right).symm
  have ni := (mem_erase.mp (mem_active.mp ai).1).1
  have nj := (mem_erase.mp (mem_active.mp aj).1).1
  simp only [drop,ite_eq_right ni,ite_eq_right nj,same]

private theorem restored (he : e ∈ I) (d : ℕ → ℝ) (k : Fin 5) :
    (∑ i ∈ I, drop e d i * ((g i).get k : ℝ)) + lin d e * ((g e).get k : ℝ) = 0 := by
  have t : (∑ i ∈ I, if i = e then lin d i * ((g i).get k : ℝ) else 0) =
      lin d e * ((g e).get k : ℝ) := by simp [he]
  rw [←t,←sum_add_distrib]
  refine Eq.trans ?_ (balance d k)
  apply sum_congr rfl
  intro i _
  by_cases h : i = e <;> simp [drop,h]

theorem projected (he : e ∈ I) (h : Scene e m d) {f : Frame}
    (hs : active e d ⊆ f.foot) (hf : f.Valid) (pass : eval f = true) :
    ∀ i ∈ I, lin d i = 0 := by
  obtain ⟨ha,hb,hc,hd,ab,bc,cd⟩ := hf
  obtain ⟨a,hA,r,ea,za,ta⟩ := compress h ha
  obtain ⟨b,hB,s,eb,zb,tb⟩ := compress h hb
  obtain ⟨c,hC,t,ec,zc,tc⟩ := compress h hc
  obtain ⟨v,hV,u,ed,zd,td⟩ := compress h hd
  simp only [eval,List.all_eq_true] at pass
  have valid (q : Slot) (hq : admissible q) : sides q ⊆ I :=
    hq.2.2.1
  have hi : f.foot ⊆ I := union_subset
    (union_subset (union_subset (valid _ ha) (valid _ hb)) (valid _ hc)) (valid _ hd)
  have z (i : ℕ) (hi' : i ∈ I) (ho : i ∉ f.foot) : drop e d i = 0 := by
    by_contra hn
    exact ho (hs ((active_iff hi').mp hn))
  obtain ⟨hr,hss,ht,hu,hz⟩ := eliminate (z := lin d e) (pass a hA b hB c hC v hV)
    he ea eb ec ed (fun k => by
      have src := restored he d k
      have ht' : ∑ i ∈ f.foot, drop e d i * ((g i).get k : ℝ) =
          ∑ i ∈ I, drop e d i * ((g i).get k : ℝ) :=
        sum_subset hi fun i hi' ho => by rw [z i hi' ho, zero_mul]
      rw [← ht', Frame.foot, sum_union cd, sum_union bc, sum_union ab, ta, tb, tc, td] at src
      exact src)
  intro i hi'
  by_cases eq : i = e
  · exact eq.symm ▸ hz
  have keep : drop e d i = lin d i := by simp [drop,eq]
  rw [←keep]
  by_cases hm : i ∈ f.foot
  · simp only [Frame.foot,mem_union] at hm
    rcases hm with ((h'|h')|h')|h'
    · exact za hr i h'
    · exact zb hss i h'
    · exact zc ht i h'
    exact zd hu i h'
  exact z i hi' hm

end OWFixed.Gale
