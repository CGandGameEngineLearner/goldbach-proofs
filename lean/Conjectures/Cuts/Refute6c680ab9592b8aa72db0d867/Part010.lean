import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part009
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- Adapted from BPSW.ShortMertensSharp in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ShortMertensSharp

private theorem product_one_sub_lower (S : Finset ℕ) (g : ℕ → ℝ)
    (h : ∀ p ∈ S, 0 ≤ g p ∧ g p ≤ 1) :
    1 - (∑ p ∈ S, g p) ≤ ∏ p ∈ S, (1 - g p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hS : ∀ q ∈ S, 0 ≤ g q ∧ g q ≤ 1 := fun q hq => h q (Finset.mem_insert_of_mem hq)
    have hProd : (∏ q ∈ S, (1 - g q)) ≤ 1 :=
      Finset.prod_le_one₀ (fun q hq => sub_nonneg.mpr (hS q hq).2)
        (fun q hq => sub_le_self _ (hS q hq).1)
    have hMul := mul_le_mul_of_nonneg_left hProd (h p (Finset.mem_insert_self p S)).1
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    calc
      _ = (1 - ∑ q ∈ S, g q) - g p := by ring
      _ ≤ (∏ q ∈ S, (1 - g q)) - g p := sub_le_sub_right (ih hS) _
      _ ≤ (∏ q ∈ S, (1 - g q)) - g p * (∏ q ∈ S, (1 - g q)) := by
        simpa only [mul_one] using sub_le_sub_left hMul (∏ q ∈ S, (1 - g q))
      _ = _ := by ring

private theorem local_compare {x : ℝ} (hx : 15 ≤ x) :
    1 - 7 / x ^ 2 ≤ (1 + 1 / x) ^ 2 * (1 - 2 / (x - 1)) := by
  have hX : 0 < x := by linarith
  have hX1 : 0 < x - 1 := by linarith
  have he : (1 + 1 / x) ^ 2 * (1 - 2 / (x - 1)) - (1 - 7 / x ^ 2) =
      (2 * x - 10) / (x ^ 2 * (x - 1)) := by
    field_simp [hX.ne', hX1.ne']
    ring
  exact sub_nonneg.mp (he.symm ▸ div_nonneg (by linarith) (by positivity))

private theorem error_le_one {p : ℕ} (hp : 15 ≤ p) : 7 / (p : ℝ) ^ 2 ≤ 1 := by
  have hp' : (15 : ℝ) ≤ p := by exact_mod_cast hp
  have hP : 0 < (p : ℝ) := by linarith
  apply (div_le_iff₀ (pow_pos hP 2)).mpr
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15) hp' 2
  norm_num at hh ⊢
  linarith only [hh]

private theorem reciprocal_tail (k : ℕ) :
    (∑ i ∈ Finset.range k, (1 : ℝ) / ((i : ℝ) + 15) ^ 2) ≤
      1 / 14 - 1 / ((k : ℝ) + 14) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hTerm : (1 : ℝ) / ((k : ℝ) + 15) ^ 2 ≤ 1 / ((k : ℝ) + 14) - 1 / ((k : ℝ) + 15) := by
      have he : (1 : ℝ) / ((k : ℝ) + 14) - 1 / ((k : ℝ) + 15) =
          1 / (((k : ℝ) + 14) * ((k : ℝ) + 15)) := by
        field_simp
        ring
      rw [he, pow_two]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have he : (k : ℝ) + 1 + 14 = (k : ℝ) + 15 := by ring
    rw [he]
    linarith only [ih, hTerm]

private theorem error_sum (S : Finset ℕ) (z : ℕ) (h : ∀ p ∈ S, 15 ≤ p ∧ p ≤ z) :
    (∑ p ∈ S, 7 / (p : ℝ) ^ 2) ≤ 1 / 2 := by
  let k := z + 1 - 15
  let T := (Finset.range k).image (fun i => i + 15)
  have hSub : S ⊆ T := by
    intro p hp
    obtain ⟨hl, hh⟩ := h p hp
    refine Finset.mem_image.mpr ⟨p - 15, Finset.mem_range.mpr ?_, by omega⟩
    unfold k
    omega
  calc
    _ ≤ ∑ p ∈ T, 7 / (p : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity
    _ = 7 * (∑ i ∈ Finset.range k, (1 : ℝ) / ((i : ℝ) + 15) ^ 2) := by
      unfold T
      rw [Finset.sum_image (fun _ _ _ _ he => Nat.add_right_cancel he), Finset.mul_sum]
      simp only [Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv, one_mul]
    _ ≤ _ := by
      have hTail := reciprocal_tail k
      have hn : (0 : ℝ) ≤ 1 / ((k : ℝ) + 14) := by positivity
      linarith only [hTail, hn]

theorem compare (S : Finset ℕ) (z : ℕ) (h : ∀ p ∈ S, 15 ≤ p ∧ p ≤ z) :
    1 ≤ 2 * (∏ p ∈ S, (1 + 1 / (p : ℝ))) ^ 2 * ShortPair.model S SieveScreen.density := by
  have hProd : (1 / 2 : ℝ) ≤ ∏ p ∈ S, (1 - 7 / (p : ℝ) ^ 2) := by
    have hh := product_one_sub_lower S (fun p => 7 / (p : ℝ) ^ 2)
      (fun p hp => ⟨by positivity, error_le_one (h p hp).1⟩)
    exact le_trans (by linarith only [error_sum S z h]) hh
  have hLocal : (∏ p ∈ S, (1 - 7 / (p : ℝ) ^ 2)) ≤
      ∏ p ∈ S, (1 + 1 / (p : ℝ)) ^ 2 * (1 - SieveScreen.density p) := by
    apply Finset.prod_le_prod₀
    · intro p hp
      exact sub_nonneg.mpr (error_le_one (h p hp).1)
    · intro p hp
      exact local_compare (by exact_mod_cast (h p hp).1)
  calc
    1 = 2 * (1 / 2 : ℝ) := by norm_num
    _ ≤ 2 * (∏ p ∈ S, (1 + 1 / (p : ℝ)) ^ 2 * (1 - SieveScreen.density p)) :=
      mul_le_mul_of_nonneg_left (hProd.trans hLocal) (by norm_num)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow, ShortPair.model, mul_assoc]

end BPSW.ShortMertensSharp
end

/- Adapted from BPSW.SieveMain in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Real BPSW.MasterCrt BPSW.SievePaid BPSW.SieveScreen
open BPSW.ShortPair BPSW.ShortTail BPSW.ShortLogMoment

namespace BPSW.SieveMain

set_option maxHeartbeats 560000 in
set_option maxRecDepth 8192 in
noncomputable def factor (z : ℕ) := 2 * (2 * (1 + 48 * log z))^2

set_option maxHeartbeats 560000 in
set_option maxRecDepth 8192 in
set_option maxRecDepth 3000 in
theorem fee_le {r : ℕ} (hr : 217 ≤ r) : fee r ≤ 1/2 := by
  have hh : exp (1/2) ≤ 2 := by
    have hu := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg] at hu
    have hv : 1/2 ≤ (exp (1/2))⁻¹ := by linarith
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hv
    norm_num at hv
    exact hv
  have he : exp 216 ≤ (4:ℝ)^216 := by
    rw [show (216 : ℝ) = (216 : ℕ) * ((2:ℕ) * (1/2:ℝ)) by norm_num,
      Real.exp_nat_mul,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_left₀ (Real.exp_pos _).le hh 2).trans (by norm_num)) _
  rw [fee,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  refine le_trans (mul_le_mul_of_nonneg_right he (by norm_num)) ?_
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hr)
  rw [show 217 = 216 + 1 by rfl,pow_succ]
  have h24 : (2 : ℝ) ≤ 4 := by norm_num
  have hpow : 0 ≤ (4 : ℝ)^216 := pow_nonneg (by norm_num) _
  exact mul_le_mul_of_nonneg_left h24 hpow

variable {d z r : ℕ}

set_option maxHeartbeats 560000 in
set_option maxRecDepth 8192 in
theorem factor_pos (hz : 1 < z) : 0 < factor z := by
  have h := Real.log_pos (by exact_mod_cast hz : (1:ℝ) < z)
  unfold factor
  positivity

set_option maxHeartbeats 560000 in
set_option maxRecDepth 8192 in
theorem main (hd : small ∣ d) (P : ℕ) (Q : Finset ℕ) (hz : 1 < z) :
    1 ≤ factor z * model (primes d P z Q) density := by
  let S := primes d P z Q
  have hp : Primes S := fun p h => (Finset.mem_filter.mp h).2.1
  have hs (p) (h : p ∈ S) : p ≤ z := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  have hh (p) (h : p ∈ S) : 15 ≤ p ∧ p ≤ z := by
    refine ⟨?_,hs p h⟩
    by_contra! hlt
    have hu : p ∣ small := by
      have hb : ∀ i : Fin 15, i.val.Prime → i.val ∣ small := by decide
      exact hb ⟨p,hlt⟩ (hp p h)
    exact (Finset.mem_filter.mp h).2.2.1 (hu.trans hd)
  have hm : 0 ≤ model S density := by
    refine Finset.prod_nonneg fun p h => sub_nonneg.mpr ?_
    exact (local_bounds ((by decide : 12 ∣ small).trans hd) h).2.1.trans (by norm_num)
  exact (ShortMertensSharp.compare S z hh).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (ShortLogMoment.pos S) (ShortTruncate.mertens hz hp hs) 2)
        (by norm_num)) hm)

end BPSW.SieveMain
end

/- Adapted from BPSW.PrimeSift in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ShortJoin BPSW.ShortPair BPSW.ShortSieve BPSW.ShortCount
open BPSW.PrimeModel BPSW.PrimeMask

namespace BPSW.PrimeSift

variable {A B m z M : ℕ} {S : Finset ℕ}

set_option maxHeartbeats 750000 in
set_option maxRecDepth 8192 in
def base (A B m a : ℕ) := (Finset.Ioc A B).filter fun n => Nat.ModEq m n a
set_option maxHeartbeats 750000 in
set_option maxRecDepth 8192 in
def primes (A B m a : ℕ) := (base A B m a).filter Nat.Prime
set_option maxHeartbeats 750000 in
set_option maxRecDepth 8192 in
noncomputable def scale (A B m : ℕ) := ((B:ℝ)-A)/m

set_option maxHeartbeats 750000 in
set_option maxRecDepth 8192 in
theorem length (s : Pack S M z) (hp : Primes S) : s.U.card ≤ M := by
  have he (V) (hV : V ∈ s.U) : Primes V := fun p h => hp p (s.iu _ hV h)
  have hc : s.U.card ≤ (Finset.Icc 1 M).card := by
    refine Finset.card_le_card_of_injOn modulus ?_ ?_
    · exact fun V hV => Finset.mem_Icc.mpr
        ⟨Finset.prod_pos fun p h => (he V hV p h).pos,s.lu V hV⟩
    · intro V hV W hW h
      exact (Nat.primeFactors_prod (he V hV)).symm.trans
        ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (he W hW)))
  simpa using hc

set_option maxHeartbeats 750000 in
set_option maxRecDepth 8192 in
theorem error (a : ℕ) (s : Pack (mask m z) M z) (hab : A ≤ B) (hm : 0 < m) :
    err s.U (price (base A B m a) (fun _ => 1) Nat.primeFactors)
      inv (scale A B m) ≤ M := by
  calc
    _ ≤ ∑ _V ∈ s.U, (1:ℝ) := by
      refine Finset.sum_le_sum fun V hV => PrimeClassPrice.bound a hab hm ?_ ?_
      · exact fun r hr => (mem.mp (s.iu _ hV hr)).1
      · exact fun r hr => (mem.mp (s.iu _ hV hr)).2.2
    _ ≤ _ := by simpa using length s (prime m z)

set_option maxHeartbeats 750000 in
set_option maxRecDepth 8192 in
theorem survivors (A B m a z : ℕ) :
    ((primes A B m a).card:ℝ) ≤
      count (base A B m a) (fun _ => 1) Nat.primeFactors (mask m z) + z := by
  let T := (base A B m a).filter fun n => Disjoint (mask m z) n.primeFactors
  have he : count (base A B m a) (fun _ => 1) Nat.primeFactors (mask m z) = (T.card:ℝ) := by
    simp only [count,← Finset.sum_filter,T,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  have hs : primes A B m a ⊆ T ∪ Finset.Icc 1 z := by
    intro n hn
    obtain ⟨hl,hp⟩ := Finset.mem_filter.mp hn
    by_cases h : n ≤ z
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hp.pos,h⟩)
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl,Finset.disjoint_left.mpr ?_⟩)
    intro r hr hr'
    have hh := (Nat.prime_dvd_prime_iff_eq (mem.mp hr).1 hp).mp
      (Nat.dvd_of_mem_primeFactors hr')
    exact h (hh ▸ (mem.mp hr).2.1)
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [Nat.card_Icc] at hc
  exact_mod_cast (show (primes A B m a).card ≤ T.card + z by omega)

set_option maxHeartbeats 750000 in
set_option maxRecDepth 8192 in
set_option maxRecDepth 4096 in
theorem upper (a : ℕ) (hab : A ≤ B) (hm : 0 < m) (hz : 1 ≤ z) :
    ((primes A B m a).card:ℝ) ≤
      scale A B m * (2 * model (mask m z) inv) + (z:ℝ)^440 + z := by
  obtain ⟨s,h,herr⟩ := uniform z hz (mask m z) (prime m z) (fun _ hr => (mem.mp hr).2.1)
    218 ⟨109,rfl⟩ inv (fun _ hr => limits hr)
  have he := SieveMain.fee_le (by decide : 217 ≤ 218)
  have hn : 0 ≤ scale A B m :=
    div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab)) (Nat.cast_nonneg _)
  have hg (r) (hr : r ∈ mask m z) : 0 ≤ inv r ∧ inv r ≤ 1 :=
    ⟨(limits hr).1,(limits hr).2.1.trans (by norm_num)⟩
  have hh := (estimate s h herr (by linarith only [he]) hg hn
    (base A B m a) (fun _ => 1) (fun _ _ => zero_le_one) Nat.primeFactors).2
  have hp : 0 ≤ model (mask m z) inv :=
    Finset.prod_nonneg fun r hr => sub_nonneg.mpr (hg r hr).2
  have hdiv : model (mask m z) inv / (1 - ShortTail.fee 218) ≤ 2 * model (mask m z) inv := by
    rw [div_le_iff₀ (by linarith only [he])]
    nlinarith only [mul_le_mul_of_nonneg_right he hp]
  refine (survivors A B m a z).trans (add_le_add (hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left hdiv hn) ?_)) le_rfl)
  simpa only [Nat.cast_pow] using error a s hab hm

end BPSW.PrimeSift
end

/- Adapted from BPSW.PrimeUpper in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.ShortPair BPSW.PrimeModel BPSW.PrimeMask BPSW.PrimeSift

namespace BPSW.PrimeUpper

variable {N : ℝ} {m z A B : ℕ}

set_option maxHeartbeats 850000 in
set_option maxRecDepth 8192 in
set_option maxRecDepth 20000 in
theorem threshold (hn : 1 ≤ N) :
    ∃ z : ℕ, 1 ≤ z ∧ (z:ℝ)^880 ≤ N ∧ N < ((z:ℝ)+1)^880 := by
  have he : ∃ t : ℕ, N < (t:ℝ)^880 := by
    obtain ⟨t,ht⟩ := exists_nat_gt N
    have hpow : (t : ℝ) ≤ (t : ℝ) ^ (880 : ℕ) := le_self_pow₀ (hn.trans ht.le) (by decide)
    exact ⟨t, ht.trans_le hpow⟩
  have h := Nat.find_spec he
  cases ht : Nat.find he with
  | zero =>
    rw [ht,Nat.cast_zero,zero_pow (by decide)] at h
    linarith
  | succ z =>
    have hl := le_of_not_gt (Nat.find_min he (show z < Nat.find he by omega))
    rw [ht,Nat.cast_succ] at h
    refine ⟨z,?_,hl,h⟩
    by_contra! hz
    rw [show z = 0 by omega,Nat.cast_zero,zero_add,one_pow] at h
    exact (not_lt.mpr hn) h

set_option maxHeartbeats 850000 in
set_option maxRecDepth 8192 in
set_option maxRecDepth 20000 in
theorem residue (hn : 1 ≤ N) (hz : 1 ≤ z) (hl : (z:ℝ)^880 ≤ N) :
    ((z:ℝ)^440+z) * Real.log N ≤ 4*N := by
  have hp : 0 < N := zero_lt_one.trans_le hn
  have hh : (z:ℝ)^440 ≤ Real.sqrt N := by
    refine (Real.le_sqrt (by positivity) hp.le).mpr ?_
    rw [← pow_mul]
    exact hl
  have hf : (z:ℝ) ≤ (z:ℝ)^440 := le_self_pow₀ (by exact_mod_cast hz) (by decide)
  have he : Real.log N ≤ 2 * Real.sqrt N := by
    have hu := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
    rw [Real.log_sqrt hp.le] at hu
    linarith
  calc
    _ ≤ 2 * Real.sqrt N * (2 * Real.sqrt N) :=
      mul_le_mul (by linarith only [hf,hh]) he (Real.log_nonneg hn) (by positivity)
    _ = _ := by nlinarith only [Real.sq_sqrt hp.le]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 8192 in
set_option maxRecDepth 20000 in
theorem main_bound (hn : 1 ≤ N) (hz : 1 ≤ z) (hm : 0 < m)
    (hu : N < ((z:ℝ)+1)^880) :
    model (mask m z) inv * m.totient * Real.log N ≤ 880*(m:ℝ) := by
  have hp : 0 ≤ model (mask m z) inv := by
    refine Finset.prod_nonneg fun r hr => sub_nonneg.mpr ?_
    exact (limits hr).2.1.trans (by norm_num)
  have hh := Real.log_le_log (zero_lt_one.trans_le hn) hu.le
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hp (Nat.cast_nonneg _))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (PrimeMask.bound hz hm) (by norm_num)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 8192 in
set_option maxRecDepth 20000 in
theorem bound (a : ℕ) (hab : A ≤ B) (hm : 0 < m) (hn : 1 ≤ scale A B m) :
    ((primes A B m a).card:ℝ) * m.totient * Real.log (scale A B m) ≤
      1764 * ((B:ℝ)-A) := by
  let N := scale A B m
  have hp : 0 < N := zero_lt_one.trans_le hn
  obtain ⟨z,hz,hl,hu⟩ := threshold hn
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (upper a hab hm hz)
    (Nat.cast_nonneg (α := ℝ) m.totient)) (Real.log_nonneg hn)
  have he : N * m = (B:ℝ) - A := div_mul_cancel₀ _ (by positivity)
  have hmain : model (mask m z) inv * m.totient * Real.log N ≤ 880*(m:ℝ) :=
    main_bound (N := N) (z := z) hn hz hm hu
  have h₁ := mul_le_mul_of_nonneg_left hmain hp.le
  have h₂ := mul_le_mul_of_nonneg_left (residue hn hz hl) (Nat.cast_nonneg (α := ℝ) m.totient)
  have h₃ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le m)) hp.le
  change scale A B m * m = _ at he
  unfold N at h₁ h₃
  linarith only [ht,h₁,h₂,h₃,he]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 8192 in
set_option maxRecDepth 20000 in
theorem class_bound (a : ℕ) (hab : A ≤ B) (hm : 0 < m) (hn : 1 < scale A B m) :
    ((primes A B m a).card:ℝ) ≤
      1764 * ((B:ℝ)-A) / ((m.totient:ℝ)*Real.log (scale A B m)) := by
  rw [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)) (Real.log_pos hn)),
    ← mul_assoc]
  exact bound a hab hm hn.le

end BPSW.PrimeUpper
end

/- Adapted from BPSW.PrimeBand in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PrimeSift

namespace BPSW.PrimeBand

variable {Z Y m : ℕ} {S : Finset ℕ}

set_option maxHeartbeats 650000 in
theorem segment (a : ℕ) (hz : 1 < Z) (hm : 0 < m) (hmz : m^2 ≤ Z) (hy : Z ≤ Y)
    (hs : ∀ r ∈ S, r.Prime ∧ Y < r ∧ r ≤ 2*Y ∧ Nat.ModEq m r a) :
    (∑ r ∈ S, 1/(r:ℝ)) ≤ 3528 / ((m.totient:ℝ)*Real.log Z) := by
  have hp := Nat.totient_pos.mpr hm
  have hy' : 0 < Y := by omega
  have hsub : S ⊆ primes Y (2*Y) m a := by
    intro r hr
    obtain ⟨hl,hh,hu,he⟩ := hs r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hh,hu⟩,he⟩,hl⟩
  have hL : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hz)
  have he : scale Y (2*Y) m = (Y:ℝ)/m := by
    unfold scale
    push_cast
    ring
  have hl : Real.log Z ≤ 2 * Real.log (scale Y (2*Y) m) := by
    rw [he,Real.log_div (by positivity) (by positivity)]
    have hh := Real.log_le_log (by positivity : 0 < (m:ℝ)^2) (by exact_mod_cast hmz : (m:ℝ)^2 ≤ Z)
    rw [Real.log_pow] at hh
    push_cast at hh
    linarith only [hh,Real.log_le_log (by positivity : 0 < (Z:ℝ)) (by exact_mod_cast hy : (Z:ℝ) ≤ Y)]
  have hn : 1 < scale Y (2*Y) m := by
    rw [he,lt_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show m < Y by nlinarith)
  have hc := PrimeUpper.bound a (by omega : Y ≤ 2*Y) hm hn.le
  push_cast at hc
  have hh : (S.card:ℝ) * m.totient * Real.log Z ≤ 3528 * Y := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _)) hL.le) ?_
    have h := mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ ((primes Y (2*Y) m a).card:ℝ) * m.totient)
    linarith only [h,hc]
  calc
    _ ≤ ∑ _r ∈ S, 1/(Y:ℝ) := Finset.sum_le_sum fun r hr =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hs r hr).2.1.le)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
        div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc]
      exact hh

set_option maxHeartbeats 650000 in
theorem upper (a : ℕ) (hz : 1 < Z) (hm : 0 < m) (hmz : m^2 ≤ Z) (j : ℕ)
    (hs : ∀ r ∈ S, r.Prime ∧ Z < r ∧ r ≤ Z*2^j ∧ Nat.ModEq m r a) :
    (∑ r ∈ S, 1/(r:ℝ)) ≤ j * (3528 / ((m.totient:ℝ)*Real.log Z)) := by
  induction j generalizing S with
  | zero =>
    have he : S = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun r hr => ?_
      obtain ⟨_,hl,hu,_⟩ := hs r hr
      simp only [pow_zero,mul_one] at hu
      omega
    simp [he]
  | succ j ih =>
    have hy : Z ≤ Z*2^j := Nat.le_mul_of_pos_right _ (by positivity)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun r => r ≤ Z*2^j),Nat.cast_succ, add_mul,one_mul]
    refine add_le_add (ih ?_) (segment a hz hm hmz hy ?_)
    · intro r hr
      obtain ⟨hh,h⟩ := Finset.mem_filter.mp hr
      obtain ⟨hp,hl,_,he⟩ := hs r hh
      exact ⟨hp,hl,h,he⟩
    · intro r hr
      obtain ⟨hh,h⟩ := Finset.mem_filter.mp hr
      obtain ⟨hp,_,hu,he⟩ := hs r hh
      rw [pow_succ,← mul_assoc,mul_comm _ 2] at hu
      exact ⟨hp,lt_of_not_ge h,hu,he⟩

end BPSW.PrimeBand
end

/- Adapted from BPSW.PoolSigns in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterBernoulli BPSW.JointBernoulli

namespace BPSW.PoolSigns

variable {α : Type*} {M U V S T : Finset α} {p : α → ℝ}

set_option maxHeartbeats 550000 in
def ok (U V a : Finset α) := U ⊆ a ∧ Disjoint V a

set_option maxHeartbeats 550000 in
noncomputable def flag (U V a : Finset α) : ℝ := if ok U V a then 1 else 0

set_option maxHeartbeats 550000 in
noncomputable def mass (p : α → ℝ) (U V : Finset α) :=
  (∏ r ∈ U, p r) * (∏ r ∈ V, (1-p r))

set_option maxHeartbeats 550000 in
theorem avoid (p : α → ℝ) (hv : V ⊆ M) :
    expectation M p (fun a => if Disjoint V a then 1 else 0) = ∏ r ∈ V, (1-p r) := by
  induction M using Finset.induction_on generalizing V with
  | empty =>
    have hh := Finset.subset_empty.mp hv
    simp [hh,expectation,bernoulliWeight]
  | @insert x M hx ih =>
    rw [expectation_insert hx]
    by_cases h : x ∈ V
    · have he : expectation M p (fun a => if Disjoint V a then 1 else 0) =
          ∏ r ∈ V.erase x, (1-p r) := by
        rw [← ih (Finset.subset_insert_iff.mp hv)]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hh := Finset.notMem_mono (Finset.mem_powerset.mp ha) hx
        have hd : Disjoint (V.erase x) a ↔ Disjoint V a := by
          refine ⟨?_,fun hd => hd.mono_left (Finset.erase_subset _ _)⟩
          intro hd
          rw [← Finset.insert_erase h,Finset.disjoint_insert_left]
          exact ⟨hh,hd⟩
        simp only [hd]
      rw [he,← Finset.mul_prod_erase V (fun r => 1-p r) h]
      simp [Finset.disjoint_insert_right,h,expectation]
    · have he := ih ((Finset.subset_insert_iff_of_notMem h).mp hv)
      simp only [Finset.disjoint_insert_right,h,not_false_eq_true,true_and,he]
      ring

set_option maxHeartbeats 550000 in
theorem mean (p : α → ℝ) (hu : U ⊆ M) (hv : V ⊆ M) (hd : Disjoint V U) :
    expectation M p (flag U V) = mass p U V := by
  have he := ForcedBernoulli.expectation_indicator M U hu p
    (fun a => if Disjoint V a then 1 else 0)
  simp only [Finset.disjoint_union_right,hd,and_true,avoid p hv] at he
  refine Eq.trans ?_ he
  apply congrArg (expectation M p)
  funext a
  by_cases h : U ⊆ a <;> simp [flag,ok,h]

set_option maxHeartbeats 550000 in
theorem mean_le (hu : U ⊆ M) (hv : V ⊆ M) (hp : ∀ r ∈ M, 0 ≤ p r ∧ p r ≤ 1) :
    expectation M p (flag U V) ≤ mass p U V := by
  by_cases hd : Disjoint V U
  · exact (mean p hu hv hd).le
  have hh (a) : ¬ok U V a := fun h => hd (h.2.mono_right h.1)
  simp only [flag,hh,if_false,expectation,mul_zero,Finset.sum_const_zero]
  exact mul_nonneg (Finset.prod_nonneg fun r hr => (hp r (hu hr)).1)
    (Finset.prod_nonneg fun r hr => sub_nonneg.mpr (hp r (hv hr)).2)

set_option maxHeartbeats 550000 in
theorem both (U V S T a : Finset α) :
    flag U V a * flag S T a = flag (U ∪ S) (V ∪ T) a := by
  have he : ok (U ∪ S) (V ∪ T) a ↔ ok U V a ∧ ok S T a := by
    simp only [ok,Finset.union_subset_iff,Finset.disjoint_union_left]
    tauto
  by_cases h : ok U V a <;> simp [flag,he,h]

set_option maxHeartbeats 550000 in
theorem joint (hu : U ⊆ M) (hv : V ⊆ M) (hs : S ⊆ M) (ht : T ⊆ M)
    (hp : ∀ r ∈ M, 0 ≤ p r ∧ p r ≤ 1) (hm : 0 < mass p (U ∩ S) (V ∩ T)) :
    expectation M p (fun a => flag U V a * flag S T a) ≤
      mass p U V * mass p S T / mass p (U ∩ S) (V ∩ T) := by
  simp_rw [both]
  refine (mean_le (Finset.union_subset hu hs) (Finset.union_subset hv ht) hp).trans
    ((le_div_iff₀ hm).mpr (le_of_eq ?_))
  unfold mass
  rw [mul_mul_mul_comm,Finset.prod_union_inter,Finset.prod_union_inter]
  ring

end BPSW.PoolSigns
end

/- Adapted from BPSW.PoolQuota in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterBernoulli BPSW.PoolSigns

namespace BPSW.PoolQuota

set_option maxHeartbeats 600000 in
theorem quota {α : Type*} {M U V B : Finset α} {p : α → ℝ}
    (hu : U ⊆ M) (hv : V ⊆ M) (hb : B ⊆ M) (hd : Disjoint V U)
    (hp : ∀ r ∈ M, 0 ≤ p r ∧ p r ≤ 1) :
    expectation M p (fun a => flag U V a * ((B ∩ a).card : ℝ)) ≤
      mass p U V * (((B ∩ U).card : ℝ) + ∑ r ∈ B, p r) := by
  let indicator (r : α) (a : Finset α) : ℝ := if r ∈ a then 1 else 0
  have hCard (a : Finset α) : ((B ∩ a).card : ℝ) = ∑ r ∈ B, indicator r a := by
    have hFilter : B.filter (fun r => r ∈ a) = B ∩ a := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_inter]
    dsimp only [indicator]
    rw [← Finset.sum_filter, hFilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hFlag (r : α) (a : Finset α) : flag U V a * indicator r a = flag (insert r U) V a := by
    by_cases hr : r ∈ a <;>
      by_cases hok : U ⊆ a ∧ Disjoint V a <;>
      simp [indicator, flag, ok, Finset.insert_subset_iff, hr, hok]
  have hMass : 0 ≤ mass p U V := by
    exact mul_nonneg (Finset.prod_nonneg fun r hr => (hp r (hu hr)).1)
      (Finset.prod_nonneg fun r hr => sub_nonneg.mpr (hp r (hv hr)).2)
  have hBound (r : α) (hr : r ∈ B) :
      expectation M p (fun a => flag U V a * indicator r a) ≤
        mass p U V * ((if r ∈ U then 1 else 0) + p r) := by
    simp_rw [hFlag]
    by_cases hrU : r ∈ U
    · rw [Finset.insert_eq_of_mem hrU, mean p hu hv hd, if_pos hrU]
      exact le_mul_of_one_le_right hMass (le_add_of_nonneg_right (hp r (hb hr)).1)
    · rw [if_neg hrU, zero_add]
      refine (mean_le (Finset.insert_subset (hb hr) hu) hv hp).trans_eq ?_
      unfold mass
      rw [Finset.prod_insert hrU]
      ring
  calc
    _ = ∑ r ∈ B, expectation M p (fun a => flag U V a * indicator r a) := by
      simp_rw [expectation, hCard, Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ r ∈ B, mass p U V * ((if r ∈ U then 1 else 0) + p r) :=
      Finset.sum_le_sum hBound
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hCard U]

end BPSW.PoolQuota
end

/- Adapted from BPSW.PoolClass in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterBernoulli BPSW.JointBernoulli BPSW.PoolSigns

namespace BPSW.PoolClass

set_option maxHeartbeats 650000 in
structure Draw where
  I : Finset ℕ
  M : Finset ℕ
  B : Finset ℕ
  U : ℕ → Finset ℕ
  V : ℕ → Finset ℕ
  p : ℕ → ℝ
  ρ : ℝ
  pos : 0 < ρ
  nonempty : I.Nonempty
  hb : B ⊆ M
  hu : ∀ i ∈ I, U i ⊆ M
  hv : ∀ i ∈ I, V i ⊆ M
  hd : ∀ i ∈ I, Disjoint (V i) (U i)
  hp : ∀ r ∈ M, 0 ≤ p r ∧ p r ≤ 1
  hm : ∀ i ∈ I, mass p (U i) (V i) = ρ

variable (d : Draw)

set_option maxHeartbeats 650000 in
noncomputable def hits (a : Finset ℕ) := d.I.filter fun i => ok (d.U i) (d.V i) a

set_option maxHeartbeats 650000 in
noncomputable def full (I : Finset ℕ) (g : ℕ → ℕ → ℝ) :=
  ∑ i ∈ I, ∑ j ∈ I, g i j

set_option maxHeartbeats 650000 in
noncomputable def size := (d.I.card:ℝ) * d.ρ

set_option maxHeartbeats 650000 in
noncomputable def shared (i j : ℕ) :=
  mass d.p (d.U i ∩ d.U j) (d.V i ∩ d.V j)

set_option maxHeartbeats 650000 in
noncomputable def cost (g : ℕ → ℕ → ℝ) :=
  full d.I (fun i j => g i j / shared d i j)

set_option maxHeartbeats 650000 in
theorem mem {a : Finset ℕ} {i : ℕ} :
    i ∈ hits d a ↔ i ∈ d.I ∧ ok (d.U i) (d.V i) a :=
  Finset.mem_filter

set_option maxHeartbeats 650000 in
theorem size_pos : 0 < size d := mul_pos
  (Nat.cast_pos.mpr (Finset.card_pos.mpr d.nonempty)) d.pos

set_option maxHeartbeats 650000 in
theorem card (a : Finset ℕ) :
    ((hits d a).card:ℝ) = ∑ i ∈ d.I, flag (d.U i) (d.V i) a := by
  simp only [flag,← Finset.sum_filter,hits,Finset.sum_const,nsmul_eq_mul,mul_one]

set_option maxHeartbeats 650000 in
theorem sum_expect (I : Finset ℕ) (f : ℕ → Finset ℕ → ℝ) :
    expectation d.M d.p (fun a => ∑ i ∈ I, f i a) =
      ∑ i ∈ I, expectation d.M d.p (f i) := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_comm

set_option maxHeartbeats 650000 in
theorem first : expectation d.M d.p (fun a => ((hits d a).card:ℝ)) = size d := by
  simp_rw [card]
  rw [sum_expect]
  refine Eq.trans (Finset.sum_congr rfl fun i hi =>
    (mean d.p (d.hu i hi) (d.hv i hi) (d.hd i hi)).trans (d.hm i hi)) ?_
  rw [Finset.sum_const,nsmul_eq_mul,size]

set_option maxHeartbeats 650000 in
private theorem same : @Finset.instMin ℕ (fun a b => Classical.propDecidable (a=b)) =
    @Finset.instMin ℕ instDecidableEqNat :=
  congrArg (@Finset.instMin ℕ) (Subsingleton.elim _ _)

set_option maxHeartbeats 650000 in
theorem quota {m : ℝ}
    (hm : ∀ i ∈ d.I, ((d.B ∩ d.U i).card:ℝ) + ∑ r ∈ d.B, d.p r ≤ m) :
    expectation d.M d.p (fun a => ((hits d a).card:ℝ)*((d.B ∩ a).card:ℝ)) ≤
      size d * m := by
  simp_rw [card,Finset.sum_mul]
  rw [sum_expect,size,mul_assoc,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  have hq := PoolQuota.quota (d.hu i hi) (d.hv i hi) d.hb (d.hd i hi) d.hp
  rw [same] at hq
  refine hq.trans ?_
  rw [d.hm i hi]
  exact mul_le_mul_of_nonneg_left (hm i hi) d.pos.le

set_option maxHeartbeats 650000 in
theorem shared_pos {i : ℕ} (hi : i ∈ d.I) (j : ℕ) : 0 < shared d i j := by
  have hh : 0 < mass d.p (d.U i) (d.V i) := (d.hm i hi).symm ▸ d.pos
  have hu : 0 ≤ ∏ r ∈ d.U i, d.p r :=
    Finset.prod_nonneg fun r hr => (d.hp r (d.hu i hi hr)).1
  have hv : 0 ≤ ∏ r ∈ d.V i, (1-d.p r) :=
    Finset.prod_nonneg fun r hr => sub_nonneg.mpr (d.hp r (d.hv i hi hr)).2
  have h1 := pos_of_mul_pos_left hh hv
  have h2 := pos_of_mul_pos_right hh hu
  refine mul_pos (Finset.prod_pos fun r hr => ?_) (Finset.prod_pos fun r hr => ?_)
  · have h := (Finset.mem_inter.mp hr).1
    exact lt_of_le_of_ne (d.hp r (d.hu i hi h)).1 fun e =>
      h1.ne' (Finset.prod_eq_zero h e.symm)
  · have h := (Finset.mem_inter.mp hr).1
    exact lt_of_le_of_ne (sub_nonneg.mpr (d.hp r (d.hv i hi h)).2) fun e =>
      h2.ne' (Finset.prod_eq_zero h e.symm)

set_option maxHeartbeats 650000 in
theorem expand (a : Finset ℕ) (g : ℕ → ℕ → ℝ) :
    full (hits d a) g = ∑ i ∈ d.I, ∑ j ∈ d.I,
      flag (d.U i) (d.V i) a * flag (d.U j) (d.V j) a * g i j := by
  unfold full hits
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : ok (d.U i) (d.V i) a
  · simp [flag,hi,ite_mul]
  · simp [flag,hi]

set_option maxHeartbeats 650000 in
theorem second (g : ℕ → ℕ → ℝ) (hg : ∀ i j, 0 ≤ g i j) :
    expectation d.M d.p (fun a => full (hits d a) g) ≤ cost d g * d.ρ^2 := by
  simp_rw [expand]
  unfold cost full
  rw [sum_expect,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sum_expect,Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hh := joint (d.hu i hi) (d.hv i hi) (d.hu j hj) (d.hv j hj) d.hp
  rw [same] at hh
  specialize hh (shared_pos d hi j)
  rw [d.hm i hi,d.hm j hj] at hh
  have he := mul_le_mul_of_nonneg_right hh (hg i j)
  unfold expectation at he ⊢
  rw [Finset.sum_mul] at he
  simp only [mul_assoc] at he ⊢
  refine he.trans ?_
  unfold shared
  exact le_of_eq (by ring)

end BPSW.PoolClass
end

/- Adapted from BPSW.PoolScore in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PoolScore

set_option maxHeartbeats 600000 in
theorem select {Ω : Type*} [Fintype Ω] (p Z W G L : Ω → ℝ) {U b c m : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hZ : ∀ i, 0 ≤ Z i) (hW : ∀ i, 0 ≤ W i)
    (hG : ∀ i, 0 ≤ G i) (hL : ∀ i, 0 ≤ L i) (hTotal : ∑ i, p i = 1)
    (hU : 0 < U) (hb : 0 < b) (hc : 0 < c) (hm : 0 < m)
    (hSize : U ≤ ∑ i, p i * Z i) (hCostW : ∑ i, p i * W i ≤ b*U^2)
    (hCostG : ∑ i, p i * G i ≤ c*U^2) (hCostL : ∑ i, p i * (Z i * L i) ≤ U*m) :
    ∃ i, 0 < p i ∧ U ≤ 4*Z i ∧ W i ≤ 16*b*(Z i)^2 ∧
      G i ≤ 16*c*(Z i)^2 ∧ L i ≤ 4*m := by
  let score (i : Ω) := Z i - W i/(4*b*U) - G i/(4*c*U) - (Z i*L i)/(4*m)
  have hDb : 0 < 4*b*U := by positivity
  have hDc : 0 < 4*c*U := by positivity
  have hDm : 0 < 4*m := by positivity
  have hQuarter {B D : ℝ} (hD : 0 < D) (he : B*4 = U*D)
      (A : ℝ) (hAB : A ≤ B) : A/D ≤ U/4 :=
    (div_le_div_of_nonneg_right hAB hD.le).trans_eq
      ((div_eq_div_iff hD.ne' (by norm_num)).mpr he)
  have hEW := hQuarter hDb (by ring : (b*U^2)*4 = U*(4*b*U)) _ hCostW
  have hEG := hQuarter hDc (by ring : (c*U^2)*4 = U*(4*c*U)) _ hCostG
  have hEL := hQuarter hDm (by ring : (U*m)*4 = U*(4*m)) _ hCostL
  have hSumDiv (f : Ω → ℝ) (d : ℝ) : (∑ i, f i/d) = (∑ i, f i)/d := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have hMean : U/4 ≤ ∑ i, p i * score i := by
    dsimp only [score]
    simp_rw [mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib, hSumDiv]
    linarith only [hSize, hEW, hEG, hEL]
  have hSome : ∃ i, 0 < p i := by
    by_contra! hn
    have hz (i : Ω) : p i = 0 := le_antisymm (hn i) (hp i)
    simp only [hz, Finset.sum_const_zero, zero_ne_one] at hTotal
  have hSelected : ∃ i, 0 < p i ∧ U/4 ≤ score i := by
    by_contra! hn
    obtain ⟨i,hi⟩ := hSome
    have hlt : (∑ j, p j * score j) < ∑ j, p j * (U/4) := by
      refine Finset.sum_lt_sum (fun j _ => ?_)
        ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (hn i hi) hi⟩
      rcases (hp j).eq_or_lt with he | hj
      · simp [← he]
      · exact mul_le_mul_of_nonneg_left (hn j hj).le hj.le
    rw [← Finset.sum_mul, hTotal, one_mul] at hlt
    exact (not_lt_of_ge hMean) hlt
  obtain ⟨i,hi,hs⟩ := hSelected
  have hW0 : 0 ≤ W i/(4*b*U) := div_nonneg (hW i) hDb.le
  have hG0 : 0 ≤ G i/(4*c*U) := div_nonneg (hG i) hDc.le
  have hL0 : 0 ≤ (Z i*L i)/(4*m) := div_nonneg (mul_nonneg (hZ i) (hL i)) hDm.le
  dsimp only [score] at hs
  have hSmall : U ≤ 4*Z i := by linarith only [hs,hW0,hG0,hL0]
  have hWi : W i ≤ 16*b*(Z i)^2 := by
    calc
      _ ≤ Z i*(4*b*U) := (div_le_iff₀ hDb).mp (by linarith only [hs,hU,hG0,hL0])
      _ = (4*b*Z i)*U := by ring
      _ ≤ (4*b*Z i)*(4*Z i) := mul_le_mul_of_nonneg_left hSmall (mul_nonneg (by positivity) (hZ i))
      _ = _ := by ring
  have hGi : G i ≤ 16*c*(Z i)^2 := by
    calc
      _ ≤ Z i*(4*c*U) := (div_le_iff₀ hDc).mp (by linarith only [hs,hU,hW0,hL0])
      _ = (4*c*Z i)*U := by ring
      _ ≤ (4*c*Z i)*(4*Z i) := mul_le_mul_of_nonneg_left hSmall (mul_nonneg (by positivity) (hZ i))
      _ = _ := by ring
  have hLi : L i ≤ 4*m := by
    apply le_of_mul_le_mul_left _ (by linarith only [hSmall,hU] : 0 < Z i)
    exact (div_le_iff₀ hDm).mp (by linarith only [hs,hU,hW0,hG0])
  exact ⟨i,hi,hSmall,hWi,hGi,hLi⟩

end BPSW.PoolScore
end

/- Adapted from BPSW.PoolTrim in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PoolTrim

variable {ι : Type*}

set_option maxHeartbeats 600000 in
noncomputable def common (w : ι → Finset ℕ) (i j : ι) :=
  ∏ r ∈ w i ∩ w j, (r : ℝ)

set_option maxHeartbeats 600000 in
noncomputable def row (W : Finset ι) (w : ι → Finset ℕ) (i : ι) :=
  ∑ j ∈ W, common w i j

set_option maxHeartbeats 600000 in
noncomputable def weight (W : Finset ι) (w : ι → Finset ℕ) :=
  ∑ i ∈ W, row W w i

set_option maxHeartbeats 600000 in
private theorem common_nonneg (w : ι → Finset ℕ) (i j : ι) : 0 ≤ common w i j :=
  Finset.prod_nonneg fun r _ => Nat.cast_nonneg r

set_option maxHeartbeats 600000 in
private theorem mem_fibre {W : Finset ι} {w : ι → Finset ℕ} {r : ℕ} {i : ι} :
    i ∈ HitSpread.fibre w W r ↔ i ∈ W ∧ r ∈ w i := by
  simp only [HitSpread.fibre, Finset.mem_filter]

set_option maxHeartbeats 600000 in
private theorem links_le_row {W : Finset ι} {w : ι → Finset ℕ}
    (hw : ∀ i ∈ W, ∀ r ∈ w i, 0 < r) {i : ι} (hi : i ∈ W) {r : ℕ} (hr : r ∈ w i) :
    (HitPool.links W w r : ℝ)*r ≤ row W w i := by
  let V := HitSpread.fibre w W r
  calc
    _ = ∑ _j ∈ V, (r : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, HitPool.links]
    _ ≤ ∑ j ∈ V, common w i j := by
      apply Finset.sum_le_sum
      intro j hj
      have hjr := (mem_fibre.mp hj).2
      have hmem : r ∈ w i ∩ w j := Finset.mem_inter.mpr ⟨hr,hjr⟩
      have hOne (s : ℕ) (hs : s ∈ w i ∩ w j) : (1 : ℝ) ≤ s := by
        exact_mod_cast (show 1 ≤ s from hw i hi s (Finset.mem_inter.mp hs).1)
      rw [common, ← Finset.prod_erase_mul _ _ hmem]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (Finset.one_le_prod₀
        (fun s hs => hOne s (Finset.mem_of_mem_erase hs)))
    _ ≤ row W w i := Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => (mem_fibre.mp hj).1) (fun j _ _ => common_nonneg w i j)

set_option maxHeartbeats 600000 in
theorem trim {W : Finset ι} {w : ι → Finset ℕ} {G : ℝ} (hn : 0 < W.card)
    (hw : ∀ i ∈ W, ∀ r ∈ w i, 0 < r) (hg : 0 < G)
    (hc : 4*weight W w ≤ G*(W.card : ℝ)^2) :
    ∃ U ⊆ W, 3*W.card ≤ 4*U.card ∧
      ∀ r : ℕ, (HitPool.links U w r : ℝ)*r ≤ (2*G)*U.card := by
  let U := W.filter fun i => row W w i ≤ G * W.card
  let V := W.filter fun i => ¬ row W w i ≤ G * W.card
  have hU : U ⊆ W := Finset.filter_subset _ _
  have hV : V ⊆ W := Finset.filter_subset _ _
  have hPartition : U.card + V.card = W.card := Finset.card_filter_add_card_filter_not _
  have hRows : (V.card : ℝ)*(G*(W.card : ℝ)) ≤ weight W w := by
    calc
      _ = ∑ _i ∈ V, G*(W.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ V, row W w i := by
        exact Finset.sum_le_sum fun i hi => (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hV fun i _ _ =>
        Finset.sum_nonneg fun j _ => common_nonneg w i j
  have hMul : (4*(V.card : ℝ))*(G*(W.card : ℝ)) ≤ (W.card : ℝ)*(G*(W.card : ℝ)) := by
    calc
      _ = 4*((V.card : ℝ)*(G*(W.card : ℝ))) := by ring
      _ ≤ 4*weight W w := mul_le_mul_of_nonneg_left hRows (by norm_num)
      _ ≤ G*(W.card : ℝ)^2 := hc
      _ = _ := by ring
  have hBad : 4*V.card ≤ W.card := by
    exact_mod_cast le_of_mul_le_mul_right hMul (mul_pos hg (Nat.cast_pos.mpr hn))
  have hKeep : 3*W.card ≤ 4*U.card := by omega
  have hTwice : (W.card : ℝ) ≤ 2*(U.card : ℝ) := by
    exact_mod_cast (show W.card ≤ 2*U.card by omega)
  refine ⟨U,hU,hKeep,?_⟩
  intro r
  by_cases hCarrier : (HitSpread.fibre w U r).Nonempty
  · obtain ⟨i,hi⟩ := hCarrier
    obtain ⟨hiU,hir⟩ := mem_fibre.mp hi
    have hMon : HitPool.links U w r ≤ HitPool.links W w r := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hjU,hjr⟩ := mem_fibre.mp hj
      exact mem_fibre.mpr ⟨hU hjU,hjr⟩
    calc
      _ ≤ (HitPool.links W w r : ℝ)*r :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hMon) (Nat.cast_nonneg _)
      _ ≤ row W w i := links_le_row hw (hU hiU) hir
      _ ≤ G*W.card := (Finset.mem_filter.mp hiU).2
      _ ≤ G*(2*(U.card : ℝ)) := mul_le_mul_of_nonneg_left hTwice hg.le
      _ = _ := by ring
  · have hZero : HitPool.links U w r = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hCarrier)
    rw [hZero, Nat.cast_zero, zero_mul]
    positivity

end BPSW.PoolTrim
end

/- Adapted from BPSW.PoolCosts in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PoolCosts

set_option maxHeartbeats 600000 in
noncomputable def kernel (r s : ℕ) := Real.log (Nat.gcd (r-1) (s-1) : ℕ)

set_option maxHeartbeats 600000 in
noncomputable def total (S : Finset ℕ) (p q : ℕ → ℝ) :=
  ∑ r ∈ S, ∑ s ∈ S, p r * q s * kernel r s

variable {S : Finset ℕ} {p q : ℕ → ℝ} {a D h C : ℝ} {X : ℕ}

set_option maxHeartbeats 600000 in
theorem over (hp : ∀ r ∈ S, 0 ≤ p r) : PairMoment.cost S p ≤ total S p p := by
  refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset _ _) fun s hs _ => ?_
  have hl : 0 ≤ kernel r s := by
    unfold kernel
    rcases Nat.eq_zero_or_pos (Nat.gcd (r-1) (s-1)) with hh|hh
    · simp [hh]
    exact Real.log_nonneg (by exact_mod_cast hh)
  exact mul_nonneg (mul_nonneg (hp r hr) (hp s hs)) hl

set_option maxHeartbeats 600000 in
theorem upper (hs : ∀ r ∈ S, 1 < r ∧ r ≤ X) (hh : 1+Real.log X ≤ h)
    (hp : ∀ r ∈ S, 0 ≤ p r) (hq : ∀ r ∈ S, 0 ≤ q r) :
    total S p q ≤ (∑ r ∈ S, p r)*(∑ s ∈ S, q s)*h := by
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun r hr => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun s h' => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (hp _ hr) (hq _ h'))
  have h1 := Nat.sub_pos_of_lt (hs r hr).1
  have h2 := Nat.gcd_pos_of_pos_left (s-1) h1
  have h3 := (Nat.gcd_le_left (s-1) h1).trans ((Nat.sub_le _ _).trans (hs r hr).2)
  exact (Real.log_le_log (by positivity) (Nat.cast_le.mpr h3)).trans (by linarith)

set_option maxHeartbeats 600000 in
theorem bound (hs : ∀ r ∈ S, 1 < r ∧ r ≤ X) (hh : 1+Real.log X ≤ h)
    (hh' : 1 ≤ h) (hp : ∀ r ∈ S, 0 ≤ p r) (hq : ∀ r ∈ S, 0 ≤ q r)
    (ha : 0 ≤ a) (hd : 0 ≤ D)
    (hl : (∑ r ∈ S, p r) ≤ a*D) (hr : (∑ r ∈ S, q r) ≤ a/h)
    (hc : total S p p ≤ C*a^2) :
    PairMoment.cost S (fun r => p r + q r) ≤ (C+2*D+1)*a^2 := by
  have h0 := Finset.sum_nonneg hp
  have h1 := Finset.sum_nonneg hq
  have ht : 0 < h := by linarith
  have hm := (upper hs hh hp hq).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hl hr h1 (by positivity)) ht.le)
  have hn := (upper hs hh hq hp).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hr hl h0 (by positivity)) ht.le)
  have ho := (upper hs hh hq hq).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (hr.trans (div_le_self ha hh')) hr h1 ha) ht.le)
  have he : total S (fun r => p r + q r) (fun r => p r + q r) =
      total S p p + total S p q + (total S q p + total S q q) := by
    unfold total
    simp only [add_mul,mul_add,Finset.sum_add_distrib]
    ac_rfl
  refine (over (fun r hr => add_nonneg (hp r hr) (hq r hr))).trans ?_
  rw [he]
  refine (add_le_add (add_le_add hc hm) (add_le_add hn ho)).trans_eq ?_
  field_simp
  ring

end BPSW.PoolCosts
end

/- Adapted from BPSW.PoolBilinear in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PoolBilinear

theorem linear {ι : Type*} (I : Finset ι) (S : Finset ℕ) (w : ι → Finset ℕ)
    (g : ℕ → ℝ) (h : ∀ i ∈ I, w i ⊆ S) :
    (∑ r ∈ S, (HitPool.links I w r : ℝ) * g r) = ∑ i ∈ I, ∑ r ∈ w i, g r := by
  let f (i : ι) (r : ℕ) := if r ∈ w i then g r else 0
  calc
    _ = ∑ r ∈ S, ∑ i ∈ I, f i r := by
      apply Finset.sum_congr rfl
      intro r _
      rw [HitPool.links, ← nsmul_eq_mul, ← Finset.sum_const, HitSpread.fibre, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by by_cases hi : r ∈ w i <;> simp [f, hi]
    _ = ∑ i ∈ I, ∑ r ∈ S, f i r := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hFilter : S.filter (fun r => r ∈ w i) = w i := by
        ext r
        exact Finset.mem_filter.trans (and_iff_right_of_imp (fun hr => h i hi hr))
      simp only [f, ← Finset.sum_filter, hFilter]

theorem swap {ι : Type*} (I : Finset ι) (S : Finset ℕ) (w : ι → Finset ℕ)
    (g : ℕ → ℕ → ℝ) (h : ∀ i ∈ I, w i ⊆ S) :
    (∑ r ∈ S, ∑ s ∈ S, (HitPool.links I w r : ℝ) * (HitPool.links I w s : ℝ) * g r s) =
      ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ w i, ∑ s ∈ w j, g r s := by
  let d (r : ℕ) : ℝ := HitPool.links I w r
  change (∑ r ∈ S, ∑ s ∈ S, d r * d s * g r s) = _
  calc
    _ = ∑ r ∈ S, d r * ∑ s ∈ S, d s * g r s := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ i ∈ I, ∑ r ∈ w i, ∑ s ∈ S, d s * g r s :=
      linear I S w (fun r => ∑ s ∈ S, d s * g r s) h
    _ = ∑ i ∈ I, ∑ r ∈ w i, ∑ j ∈ I, ∑ s ∈ w j, g r s :=
      Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun r _ => linear I S w (g r) h
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end BPSW.PoolBilinear
end

/- Adapted from BPSW.PoolHarmonic in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.PoolHarmonic

theorem bound {S : Finset ℕ} {X : ℕ} {a h : ℝ} (hx : 0 < X)
    (hs : ∀ r ∈ S, 0 < r ∧ r ≤ X) (ha : 0 ≤ a) (hh : 1 + Real.log X ≤ h) :
    (∑ r ∈ S, (a/h^2)/(r : ℝ)) ≤ a/h := by
  have hLog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X from hx))
  have hPos : 0 < h := by linarith
  have hSub : S ⊆ Finset.Icc 1 X := fun r hr =>
    Finset.mem_Icc.mpr ⟨(hs r hr).1, (hs r hr).2⟩
  have hHarmonic : (∑ r ∈ S, (r : ℝ)⁻¹) ≤ h := by
    calc
      _ ≤ ∑ r ∈ Finset.Icc 1 X, (r : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ = (harmonic X : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        simp only [Rat.cast_inv, Rat.cast_natCast]
      _ ≤ 1 + Real.log X := harmonic_le_one_add_log X
      _ ≤ h := hh
  calc
    _ = (a/h^2) * ∑ r ∈ S, (r : ℝ)⁻¹ := by
      simp only [div_eq_mul_inv, Finset.mul_sum]
    _ ≤ (a/h^2)*h := mul_le_mul_of_nonneg_left hHarmonic (div_nonneg ha (sq_nonneg _))
    _ = _ := by field_simp

end BPSW.PoolHarmonic
end

/- Adapted from BPSW.PoolCoins in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.HitPool BPSW.PoolCosts

namespace BPSW.PoolCoins

variable {ι : Type*}

set_option maxHeartbeats 650000 in
noncomputable def main (I : Finset ι) (w : ι → Finset ℕ) (a : ℝ) (r : ℕ) :=
  (a / I.card) * links I w r

set_option maxHeartbeats 650000 in
noncomputable def extra (a h : ℝ) (r : ℕ) := (a/h^2)/(r:ℝ)

set_option maxHeartbeats 650000 in
noncomputable def coin (I : Finset ι) (w : ι → Finset ℕ) (a h : ℝ) (r : ℕ) :=
  main I w a r + extra a h r

set_option maxHeartbeats 650000 in
noncomputable def energy (I : Finset ι) (w : ι → Finset ℕ) :=
  ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ w i, ∑ s ∈ w j, kernel r s

variable {I : Finset ι} {w : ι → Finset ℕ} {S : Finset ℕ} {a h C : ℝ} {D X : ℕ}

set_option maxHeartbeats 650000 in
theorem mass (ha : 0 ≤ a) (hn : 0 < I.card) (hw : ∀ i ∈ I, (w i).card ≤ D)
    (S : Finset ℕ) : (∑ r ∈ S, main I w a r) ≤ a*D := by
  unfold main
  rw [← Finset.mul_sum,← Nat.cast_sum]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (HitCharge.links_sum S I w hw))
    (by positivity : 0 ≤ a / I.card)).trans_eq ?_
  rw [Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

set_option maxHeartbeats 650000 in
theorem price (hn : 0 < I.card) (hs : ∀ i ∈ I, w i ⊆ S)
    (hc : energy I w ≤ C*(I.card:ℝ)^2) (a : ℝ) :
    total S (main I w a) (main I w a) ≤ C*a^2 := by
  calc
    _ = (a/I.card)^2 * energy I w := by
      unfold energy total main
      rw [← PoolBilinear.swap I S w kernel hs,Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ (a/I.card)^2 * (C*(I.card:ℝ)^2) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = _ := by field_simp

set_option maxHeartbeats 650000 in
theorem bounds (hx : 0 < X) (hs : ∀ r ∈ S, 1 < r ∧ r ≤ X)
    (hh : 1+Real.log X ≤ h) (ha : 0 ≤ a)
    (hn : 0 < I.card) (hw : ∀ i ∈ I, (w i).card ≤ D)
    (hu : ∀ i ∈ I, w i ⊆ S) (hc : energy I w ≤ C*(I.card:ℝ)^2) :
    (∑ r ∈ S, coin I w a h r) ≤ a*(D+1:ℝ) ∧
    PairMoment.cost S (coin I w a h) ≤ (C+2*D+1)*a^2 := by
  have hh' : 1 ≤ h := le_trans
    (le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hx))) hh
  have hl := mass ha hn hw S
  have hr : (∑ r ∈ S, extra a h r) ≤ a/h :=
    PoolHarmonic.bound hx (fun r hr => ⟨(hs r hr).1.le,(hs r hr).2⟩) ha hh
  constructor
  · unfold coin
    rw [Finset.sum_add_distrib,mul_add,mul_one]
    exact add_le_add hl (hr.trans (div_le_self ha hh'))
  · exact PoolCosts.bound hs hh hh' (fun r _ => by unfold main; positivity)
      (fun r _ => by unfold extra; positivity) ha (Nat.cast_nonneg D) hl hr (price hn hu hc a)

end BPSW.PoolCoins
end

/- Adapted from BPSW.PoolTransfer in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.HitPool BPSW.PoolCoins BPSW.PoolCosts BPSW.PoolTrim

namespace BPSW.PoolTransfer

variable {ι : Type*} {U W : Finset ι} {w : ι → Finset ℕ}
    {v : ↥U → Finset ℕ}

set_option maxHeartbeats 650000 in
private theorem nonneg (w : ι → Finset ℕ) (i j : ι) : 0 ≤ common w i j :=
  Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)

set_option maxHeartbeats 650000 in
theorem restrict (hu : U ⊆ W) (f : ι → ι → ℝ) (g : ↥U → ↥U → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (h : ∀ i j, g i j ≤ f i.val j.val) :
    (∑ i, ∑ j, g i j) ≤ ∑ i ∈ W, ∑ j ∈ W, f i j := by
  calc
    _ ≤ ∑ i : ↥U, ∑ j : ↥U, f i.val j.val :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = ∑ i ∈ U, ∑ j ∈ U, f i j := by
      rw [← Finset.sum_coe_sort U (fun i => ∑ j ∈ U, f i j)]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort _ _
    _ ≤ ∑ i ∈ U, ∑ j ∈ W, f i j := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg hu (fun j _ _ => hf i j)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hu
      (fun i _ _ => Finset.sum_nonneg fun j _ => hf i j)

set_option maxHeartbeats 650000 in
theorem overlap_le (hu : U ⊆ W) (hs : ∀ i, v i ⊆ w i.val)
    (hp : ∀ i ∈ W, ∀ r ∈ w i, 0 < r) :
    overlap Finset.univ v ≤ weight W w := by
  refine le_trans ?_ (restrict hu (common w) (common v) (nonneg w) ?_)
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
      (fun j _ => Finset.mem_univ j) (fun j _ _ => nonneg v i j)
  · intro i j
    have hh := Finset.inter_subset_inter (hs i) (hs j)
    unfold common
    refine Finset.prod_le_prod_of_subset_of_one_le₀ hh (fun _ _ => Nat.cast_nonneg _) ?_
    exact fun r hr _ => by exact_mod_cast hp _ (hu i.property) r (Finset.mem_inter.mp hr).1

set_option maxHeartbeats 650000 in
theorem kernel_nonneg (r s : ℕ) : 0 ≤ kernel r s := by
  unfold kernel
  rcases Nat.eq_zero_or_pos (Nat.gcd (r-1) (s-1)) with hh|hh
  · simp [hh]
  exact Real.log_nonneg (by exact_mod_cast hh)

set_option maxHeartbeats 650000 in
theorem energy_le (hu : U ⊆ W) (hs : ∀ i, v i ⊆ w i.val) :
    energy Finset.univ v ≤ energy W w := by
  unfold energy
  refine restrict hu _ _ (fun i j => Finset.sum_nonneg fun r _ =>
    Finset.sum_nonneg fun s _ => kernel_nonneg r s) ?_
  intro i j
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (hs i)
    (fun r _ _ => Finset.sum_nonneg fun s _ => kernel_nonneg r s))
  exact Finset.sum_le_sum fun r _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (hs j) (fun s _ _ => kernel_nonneg r s)

set_option maxHeartbeats 650000 in
private theorem mem {r : ℕ} {i : ι} : i ∈ HitSpread.fibre w U r ↔ i ∈ U ∧ r ∈ w i := by
  simp only [HitSpread.fibre,Finset.mem_filter]

set_option maxHeartbeats 650000 in
theorem links_le (hs : ∀ i, v i ⊆ w i.val) (r : ℕ) :
    links Finset.univ v r ≤ links U w r := by
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro i hi
    exact mem.mpr ⟨i.property,hs i (mem.mp hi).2⟩
  · exact Subtype.val_injective.injOn

set_option maxHeartbeats 650000 in
theorem product {R T : Finset ℕ} (ht : T ⊆ R) {l a : ℝ} (hl : 0 < l)
    (hu : ∀ r ∈ R, l ≤ r) (ha : 0 ≤ a)
    (h : a * (∏ r ∈ R, (r:ℝ)) ≤ l^R.card) :
    a * (∏ r ∈ T, (r:ℝ)) ≤ l^T.card := by
  have he : (∏ r ∈ T, (r:ℝ)/l) ≤ ∏ r ∈ R, (r:ℝ)/l :=
    Finset.prod_le_prod_of_subset_of_one_le₀ ht (fun _ _ => by positivity)
      (fun r hr _ => (one_le_div hl).mpr (hu r hr))
  rw [Finset.prod_div_distrib,Finset.prod_div_distrib,Finset.prod_const,Finset.prod_const] at he
  have hh := mul_le_mul_of_nonneg_left he ha
  rw [← mul_div_assoc,← mul_div_assoc] at hh
  exact (div_le_one (by positivity)).mp (hh.trans ((div_le_one (by positivity)).mpr h))

end BPSW.PoolTransfer
end

/- Adapted from BPSW.PoolSelect in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterBernoulli BPSW.JointBernoulli BPSW.PoolClass
open BPSW.PoolCoins BPSW.PoolTrim

namespace BPSW.PoolSelect

variable (d : Draw)

set_option maxHeartbeats 650000 in
abbrev Ω (d : Draw) := ↥(d.M.powerset)

set_option maxHeartbeats 650000 in
noncomputable def prob (a : Ω d) := bernoulliWeight d.M d.p a.val

set_option maxHeartbeats 650000 in
theorem scalar (f : Finset ℕ → ℝ) :
    (∑ a : Ω d, prob d a * f a.val) = expectation d.M d.p f :=
  Finset.sum_coe_sort d.M.powerset (fun a => bernoulliWeight d.M d.p a * f a)

set_option maxHeartbeats 650000 in
noncomputable def logsum (w : ℕ → Finset ℕ) (i j : ℕ) :=
  ∑ r ∈ w i, ∑ s ∈ w j, PoolCosts.kernel r s

set_option maxHeartbeats 650000 in
theorem choose (w : ℕ → Finset ℕ) {b c m : ℝ} (hb : 0 < b) (hc : 0 < c) (hm : 0 < m)
    (hW : cost d (common w) ≤ b*(d.I.card:ℝ)^2)
    (hG : cost d (logsum w) ≤ c*(d.I.card:ℝ)^2)
    (hL : ∀ i ∈ d.I, ((d.B ∩ d.U i).card:ℝ) + ∑ r ∈ d.B, d.p r ≤ m) :
    ∃ a ⊆ d.M, let R := hits d a
               size d ≤ 4*(R.card:ℝ) ∧ weight R w ≤ 16*b*(R.card:ℝ)^2 ∧
               energy R w ≤ 16*c*(R.card:ℝ)^2 ∧ ((d.B ∩ a).card:ℝ) ≤ 4*m := by
  let Z (a : Ω d) := ((hits d a.val).card:ℝ)
  let W (a : Ω d) := full (hits d a.val) (common w)
  let G (a : Ω d) := full (hits d a.val) (logsum w)
  let L (a : Ω d) := ((d.B ∩ a.val).card:ℝ)
  have ho (i j : ℕ) : 0 ≤ common w i j :=
    Finset.prod_nonneg fun r _ => Nat.cast_nonneg _
  have he (i j : ℕ) : 0 ≤ logsum w i j :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => PoolTransfer.kernel_nonneg r s
  have hcost (g : ℕ → ℕ → ℝ) (hg : ∀ i j, 0 ≤ g i j) {s : ℝ}
      (hs : cost d g ≤ s*(d.I.card:ℝ)^2) :
      ∑ a : Ω d, prob d a * full (hits d a.val) g ≤ s*(size d)^2 := by
    refine (scalar d (fun a => full (hits d a) g)).trans_le ((second d g hg).trans ?_)
    rw [size,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  have ht : ∑ a : Ω d, prob d a = 1 :=
    (Finset.sum_coe_sort d.M.powerset (bernoulliWeight d.M d.p)).trans (total d.M d.p)
  have hz : size d ≤ ∑ a : Ω d, prob d a * Z a :=
    le_of_eq ((scalar d (fun a => ((hits d a).card:ℝ))).trans (first d)).symm
  have hl : ∑ a : Ω d, prob d a * (Z a * L a) ≤ size d*m :=
    (scalar d (fun a => ((hits d a).card:ℝ)*((d.B ∩ a).card:ℝ))).trans_le (quota d hL)
  obtain ⟨a,_,hh⟩ := PoolScore.select (prob d) Z W G L (fun a => positive d.hp _ a.property)
    (fun _ => Nat.cast_nonneg _) (fun _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => ho i j)
    (fun _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => he i j)
    (fun _ => Nat.cast_nonneg _) ht (size_pos d) hb hc hm hz
    (hcost _ ho hW) (hcost _ he hG) hl
  exact ⟨a.val,Finset.mem_powerset.mp a.property,hh⟩

end BPSW.PoolSelect
end

/- Adapted from BPSW.PoolPrefix in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.PoolPrefix

theorem common {W : Finset ℕ} {R t : ℕ} (w : ℕ → Finset ℕ)
    (hw : ∀ i ∈ W, MasterCrt.Primes (w i)) (hr : ∀ i ∈ W, MasterCrt.modulus (w i) ≤ R)
    (ht : 0 < t) (hR : 0 < R) (hn : t*R ≤ W.card) :
    ∃ F ⊆ W, F.card = t ∧ ∃ i ∈ F, ∀ j ∈ F, w j = w i := by
  let f (i : ℕ) := modulus (w i)
  let A := Finset.Icc 1 R
  have hMaps (i : ℕ) (hi : i ∈ W) : f i ∈ A :=
    Finset.mem_Icc.mpr ⟨Finset.prod_pos fun p hp => (hw i hi p hp).pos, hr i hi⟩
  have hA : A.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hR⟩⟩
  have hSize : A.card * t ≤ W.card := by
    simpa [A, mul_comm] using hn
  obtain ⟨q,_,hq⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hMaps hA hSize
  obtain ⟨F,hF,hCard⟩ := Finset.exists_subset_card_eq hq
  have hSub : F ⊆ W := hF.trans (Finset.filter_subset _ _)
  have hNonempty : F.Nonempty := Finset.card_pos.mp (hCard.symm ▸ ht)
  obtain ⟨i,hi⟩ := hNonempty
  have hiEq := (Finset.mem_filter.mp (hF hi)).2
  refine ⟨F,hSub,hCard,i,hi,?_⟩
  intro j hj
  have hjEq := (Finset.mem_filter.mp (hF hj)).2
  have he := congrArg Nat.primeFactors (hjEq.trans hiEq.symm)
  exact (Nat.primeFactors_prod (hw j (hSub hj))).symm.trans
    (he.trans (Nat.primeFactors_prod (hw i (hSub hi))))

end BPSW.PoolPrefix
end

/- Adapted from BPSW.PaidSigns in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.PaidSigns

set_option maxHeartbeats 600000 in
theorem target {a b : ℕ} (ha : Odd a) (hb : Odd b) (hc : a.Coprime b)
    (ha5 : a.Coprime 5) (hb5 : b.Coprime 5) (hx : 3*7*11*13 ∣ a) :
    ∃ t : ℕ, NegFifteenFullNeighbours.Residues t ∧
      (∀ M : ℕ, M ∣ 8*5*a*b → Nat.Coprime 5 M → t^2 ≡ 1 [MOD M]) ∧
      t ≡ 1 [MOD 4*a] ∧ 2*b ∣ t+1 := by
  have hb1 : 1 ≤ b := by obtain ⟨k,hk⟩ := hb; omega
  have h2b : Nat.Coprime 2 b := hb.coprime_two_left
  have h8b : Nat.Coprime 8 b := h2b.pow_left 3
  have hcop : (8*a).Coprime b := h8b.mul_left hc
  obtain ⟨t₀, hta₀, htb₀⟩ := Nat.chineseRemainder hcop (4*a+1) (b-1)
  have hcop5 : (8*a*b).Coprime 5 :=
    (((by decide : Nat.Coprime 8 5).mul_left ha5).mul_left hb5)
  obtain ⟨t, ht0, ht5'⟩ := Nat.chineseRemainder hcop5 t₀ 3
  have hta : t ≡ 4*a+1 [MOD 8*a] := (ht0.of_dvd (dvd_mul_right _ _)).trans hta₀
  have htb : t ≡ b-1 [MOD b] := (ht0.of_dvd (dvd_mul_left _ _)).trans htb₀
  have hA2 : (4*a+1)^2 ≡ 1 [MOD 8*a] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    exact ⟨-(2*(a : ℤ)+1), by ring⟩
  have hB2 : (b-1)^2 ≡ 1 [MOD b] := by
    rw [Nat.modEq_iff_dvd]
    push_cast [Nat.cast_sub hb1]
    exact ⟨2-(b : ℤ), by ring⟩
  have ht2_ab : t^2 ≡ 1 [MOD 8*a*b] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨(hta.pow 2).trans hA2, (htb.pow 2).trans hB2⟩
  have ht2 : ∀ M : ℕ, M ∣ 8*5*a*b → Nat.Coprime 5 M → t^2 ≡ 1 [MOD M] := by
    intro M hMd hM5
    have hMab : M ∣ 8*a*b := by
      rw [show 8*5*a*b = 5*(8*a*b) by ring] at hMd
      exact hM5.symm.dvd_of_dvd_mul_left hMd
    exact ht2_ab.of_dvd hMab
  have h4a : 4*a ∣ 8*a := ⟨2, by ring⟩
  have hBase : 4*a+1 ≡ 1 [MOD 4*a] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    exact ⟨-1, by ring⟩
  have ht4 := (hta.of_dvd h4a).trans hBase
  have ht8 : t % 8 = 5 := by
    have hh := hta.of_dvd (dvd_mul_right 8 a)
    change t % 8 = (4*a+1) % 8 at hh
    rw [hh]
    obtain ⟨k,hk⟩ := ha
    omega
  have ht5 : t % 5 = 3 := by
    change t % 5 = 3 % 5 at ht5'
    exact ht5'
  have hbDvd : b ∣ t+1 := by
    have hh := htb.add_right 1
    rw [Nat.sub_add_cancel hb1] at hh
    exact Nat.modEq_zero_iff_dvd.mp (hh.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have htOne (p : ℕ) (hp : p ∣ 3*7*11*13) (hp1 : 1 < p) : t % p = 1 := by
    have hh := ht4.of_dvd ((hp.trans hx).trans (dvd_mul_left a 4))
    change t % p = 1 % p at hh
    exact hh.trans (Nat.mod_eq_of_lt hp1)
  have hEven : 2 ∣ t+1 := by omega
  exact ⟨t, ⟨ht8, htOne 3 (by decide) (by decide), ht5, htOne 7 (by decide) (by decide),
    htOne 11 (by decide) (by decide), htOne 13 (by decide) (by decide)⟩,
    ht2, ht4, h2b.mul_dvd_of_dvd_of_dvd hEven hbDvd⟩

end BPSW.PaidSigns
end

/- Adapted from BPSW.PaidBlock in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.PaidBlock

set_option maxHeartbeats 600000 in
def block (X : ℕ) (S : Finset ℕ) := ∏ p ∈ S, p ^ Nat.log p X

variable {A B : Finset ℕ} {X n p : ℕ}

set_option maxHeartbeats 600000 in
theorem pos (X : ℕ) (h : Primes A) : 0 < block X A :=
  Finset.prod_pos fun p hp => pow_pos (h p hp).pos _

set_option maxHeartbeats 600000 in
theorem size (h : 0 < X) (A : Finset ℕ) : block X A ≤ X ^ A.card :=
  (Finset.prod_le_prod' (s := A) (f := fun p => p ^ Nat.log p X) (g := fun _ => X)
    fun p _ => Nat.pow_log_le_self p h.ne').trans_eq (Finset.prod_const _)

set_option maxHeartbeats 600000 in
theorem coprime (h : Primes A) (hp : p.Prime) (ha : p ∉ A) (X : ℕ) :
    p.Coprime (block X A) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact ((Nat.coprime_primes hp (h q hq)).mpr (by rintro rfl; contradiction)).pow_right _

set_option maxHeartbeats 600000 in
theorem disjoint (ha : Primes A) (hb : Primes B) (hd : Disjoint A B) (X : ℕ) :
    (block X A).Coprime (block X B) :=
  Nat.coprime_prod_left_iff.mpr fun p hp =>
    (coprime hb (ha p hp) (Finset.disjoint_left.mp hd hp) X).pow_left _

set_option maxHeartbeats 600000 in
theorem odd (h : Primes A) (h2 : 2 ∉ A) (X : ℕ) : Odd (block X A) :=
  Nat.odd_iff.mpr (by
    have hh := Nat.prime_two.coprime_iff_not_dvd.mp (coprime h Nat.prime_two h2 X)
    omega)

set_option maxHeartbeats 600000 in
theorem contains (hp : p.Prime) (ha : p ∈ A) (hu : p ≤ X) : p ∣ block X A := by
  have hh : 1 ≤ Nat.log p X := Nat.le_log_of_pow_le hp.one_lt (by simpa using hu)
  exact (dvd_pow_self p (by omega : Nat.log p X ≠ 0)).trans
    (Finset.dvd_prod_of_mem (fun p => p^Nat.log p X) ha)

set_option maxHeartbeats 600000 in
theorem absorbs (hn : 0 < n) (hu : n ≤ X) (h : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ A) :
    n ∣ block X A := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simp
  have he := h p hp ((dvd_pow_self p hk.ne').trans hd)
  have hh := Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd hn hd).trans hu)
  exact (pow_dvd_pow p hh).trans (Finset.dvd_prod_of_mem (fun p => p^Nat.log p X) he)

end BPSW.PaidBlock
end

/- Adapted from BPSW.PaidExponent in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PaidBlock

namespace BPSW.PaidExponent

variable {a b d X E p e : ℕ} {S : Finset ℕ}

set_option maxHeartbeats 600000 in
def Kills (d E : ℕ) : Prop := ∃ u : ℕ, Odd u ∧ ∀ x : ℕ, x.Coprime d → x^(E*u) ≡ 1 [MOD d]

set_option maxHeartbeats 600000 in
theorem mul (ha : Kills a E) (hb : Kills b E) (hc : a.Coprime b) : Kills (a*b) E := by
  obtain ⟨u,hu,ha⟩ := ha
  obtain ⟨v,hv,hb⟩ := hb
  refine ⟨u*v,hu.mul hv,fun x hx => (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ?_⟩
  obtain ⟨hx,hy⟩ := Nat.coprime_mul_iff_right.mp hx
  constructor
  · rw [← mul_assoc,pow_mul]
    simpa only [one_pow] using (ha x hx).pow v
  · rw [mul_comm u v,← mul_assoc,pow_mul]
    simpa only [one_pow] using (hb x hy).pow u

set_option maxHeartbeats 600000 in
theorem totient {u : ℕ} (hu : Odd u) (h : Nat.totient d ∣ E*u) : Kills d E := by
  obtain ⟨k,hk⟩ := h
  refine ⟨u,hu,fun x hx => ?_⟩
  rw [hk,pow_mul]
  simpa only [one_pow] using (Nat.ModEq.pow_totient hx).pow k

set_option maxHeartbeats 600000 in
theorem prime (hp : p.Prime) (ho : Odd p) (h : 2^(p-1).factorization 2 ∣ E) :
    Kills (p^e) E := by
  rcases Nat.eq_zero_or_pos e with rfl|he
  · exact ⟨1,by decide,by simp [Nat.ModEq,Nat.mod_one]⟩
  have hn := Nat.sub_pos_of_lt hp.one_lt
  have ht : Odd (ordCompl[2] (p-1)) := Nat.odd_iff.mpr (by
    have hh := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
    omega)
  apply totient ((show Odd (p^(e-1)) from ho.pow).mul ht)
  rw [Nat.totient_prime_pow hp he]
  have hh := Nat.ordProj_mul_ordCompl_eq_self (p-1) 2
  calc
    _ = 2^(p-1).factorization 2 * (p^(e-1)*ordCompl[2] (p-1)) := by
      rw [mul_left_comm (2^_),hh]
    _ ∣ _ := mul_dvd_mul h dvd_rfl

set_option maxHeartbeats 600000 in
theorem supported (X : ℕ) (hs : Primes S) (ho : 2 ∉ S)
    (h : ∀ p ∈ S, 2^(p-1).factorization 2 ∣ E) : Kills (block X S) E := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp [block,Nat.ModEq,Nat.mod_one]⟩
  | @insert p S hp ih =>
    have hm := Finset.mem_insert_self p S
    have hu := hs p hm
    have hn : Odd p := Nat.odd_iff.mpr (hu.eq_two_or_odd.resolve_left (by rintro rfl; contradiction))
    have hS : Primes S := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [block,Finset.prod_insert hp]
    exact mul (prime hu hn (h p hm)) (ih hS
      (fun hh => ho (Finset.mem_insert_of_mem hh)) (fun q hq => h q (Finset.mem_insert_of_mem hq)))
      ((PaidBlock.coprime hS hu hp X).pow_left _)

set_option maxHeartbeats 600000 in
theorem exponent [NeZero d] (hE : 0 < E) (h : Kills d E) :
    2^(Monoid.exponent (ZMod d)ˣ).factorization 2 ∣ E := by
  obtain ⟨u,hu,h⟩ := h
  have hp : u ≠ 0 := by obtain ⟨k,hk⟩ := hu; omega
  have hd : Monoid.exponent (ZMod d)ˣ ∣ E*u := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro x
    have he := (ZMod.natCast_eq_natCast_iff _ _ d).mpr (h _ (ZMod.val_coe_unit_coprime x))
    rw [Nat.cast_pow,ZMod.natCast_zmod_val,Nat.cast_one] at he
    exact Units.ext (by rw [Units.val_pow_eq_pow_val,Units.val_one]; exact he)
  have he : Monoid.exponent (ZMod d)ˣ ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have hh := ((Nat.factorization_le_iff_dvd he (mul_ne_zero hE.ne' hp)).mpr hd) 2
  rw [Nat.factorization_mul hE.ne' hp,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
    (by have := Nat.odd_iff.mp hu; omega : ¬2 ∣ u),add_zero] at hh
  exact (pow_dvd_pow 2 hh).trans (Nat.ordProj_dvd E 2)

end BPSW.PaidExponent
end

/- Adapted from BPSW.PaidModulus in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PaidBlock BPSW.NegFifteenFullNeighbours BPSW.NegFifteenProduct

namespace BPSW.PaidModulus

set_option maxHeartbeats 600000 in
structure Supports (X : ℕ) where
  A : Finset ℕ
  B : Finset ℕ
  ha : Primes A
  hb : Primes B
  oddA : 2 ∉ A
  oddB : 2 ∉ B
  disj : Disjoint A B
  fixed : 3 ∈ A ∧ 7 ∈ A ∧ 11 ∈ A ∧ 13 ∈ A ∧ 5 ∉ A ∧ 5 ∉ B
  large : 13 ≤ X

variable {X p E : ℕ} (s : Supports X)

set_option maxHeartbeats 600000 in
abbrev left := block X s.A
set_option maxHeartbeats 600000 in
abbrev right := block X s.B
set_option maxHeartbeats 600000 in
def d := 8 * 5 * left s * right s

set_option maxHeartbeats 600000 in
theorem positive : 0 < d s :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (pos X s.ha)) (pos X s.hb)

set_option maxHeartbeats 600000 in
theorem size : d s ≤ 40*X^(s.A.card+s.B.card) := by
  have hx : 0 < X := lt_of_lt_of_le (by decide) s.large
  rw [pow_add,show (40:ℕ) = 8*5 by decide,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (PaidBlock.size hx _)) (PaidBlock.size hx _)

set_option maxHeartbeats 600000 in
theorem coprime (hp : p.Prime) (ho : 2 ≠ p) (h5 : 5 ≠ p) (ha : p ∉ s.A) (hb : p ∉ s.B) :
    p.Coprime (d s) := by
  have h8 : p.Coprime 8 := ((Nat.coprime_primes Nat.prime_two hp).mpr ho).symm.pow_right 3
  have h5' : p.Coprime 5 := ((Nat.coprime_primes (by decide) hp).mpr h5).symm
  exact ((h8.mul_right h5').mul_right (PaidBlock.coprime s.ha hp ha X)).mul_right
    (PaidBlock.coprime s.hb hp hb X)

set_option maxHeartbeats 600000 in
theorem fixed : 3*7*11*13 ∣ left s := by
  obtain ⟨h3,h7,h11,h13,_,_⟩ := s.fixed
  have hx := s.large
  have h1 : 3*7 ∣ left s := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
    (contains (by decide) h3 (by omega)) (contains (by decide) h7 (by omega))
  have h2 : 3*7*11 ∣ left s := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
    h1 (contains (by decide) h11 (by omega))
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 (contains (by decide) h13 hx)

set_option maxHeartbeats 600000 in
theorem small : 8*3*5*7*11*13 ∣ d s := by
  obtain ⟨k, hk⟩ := fixed s
  refine ⟨k * right s, ?_⟩
  unfold d
  rw [hk]
  ring

set_option maxHeartbeats 600000 in
theorem target : ∃ t : ℕ, Residues t ∧
    (∀ M : ℕ, M ∣ d s → Nat.Coprime 5 M → t^2 ≡ 1 [MOD M]) ∧
    t ≡ 1 [MOD 4*left s] ∧ 2*right s ∣ t+1 := by
  have ha5 : (left s).Coprime 5 := (PaidBlock.coprime s.ha (by decide) s.fixed.2.2.2.2.1 X).symm
  have hb5 : (right s).Coprime 5 := (PaidBlock.coprime s.hb (by decide) s.fixed.2.2.2.2.2 X).symm
  exact PaidSigns.target (odd s.ha s.oddA X) (odd s.hb s.oddB X)
    (disjoint s.ha s.hb s.disj X) ha5 hb5 (fixed s)

set_option maxHeartbeats 600000 in
theorem power (he : 0 < E) (h4 : 4 ∣ E)
    (ht : ∀ q ∈ s.A ∪ s.B, 2^(q-1).factorization 2 ∣ E) :
    2^(Monoid.exponent (ZMod (d s))ˣ).factorization 2 ∣ E := by
  letI : NeZero (d s) := ⟨(positive s).ne'⟩
  have hc : Nat.Coprime 8 (left s) := (odd s.ha s.oddA X).coprime_two_left.pow_left 3
  have hc' : Nat.Coprime 8 (right s) := (odd s.hb s.oddB X).coprime_two_left.pow_left 3
  have hc5a : Nat.Coprime 5 (left s) := PaidBlock.coprime s.ha (by decide) s.fixed.2.2.2.2.1 X
  have hc5b : Nat.Coprime 5 (right s) := PaidBlock.coprime s.hb (by decide) s.fixed.2.2.2.2.2 X
  have h8 : PaidExponent.Kills 8 E :=
    PaidExponent.totient (by decide : Odd (1:ℕ))
      (by rw [mul_one,show Nat.totient 8 = 4 by decide]; exact h4)
  have h5 : PaidExponent.Kills 5 E :=
    PaidExponent.totient (by decide : Odd (1:ℕ))
      (by rw [mul_one,show Nat.totient 5 = 4 by decide]; exact h4)
  have h40 : PaidExponent.Kills (8*5) E := PaidExponent.mul h8 h5 (by decide)
  exact PaidExponent.exponent he (PaidExponent.mul
    (PaidExponent.mul h40 (PaidExponent.supported X s.ha s.oddA
      (fun p hp => ht p (Finset.mem_union_left _ hp))) (hc.mul_left hc5a))
    (PaidExponent.supported X s.hb s.oddB (fun p hp => ht p (Finset.mem_union_right _ hp)))
    ((hc'.mul_left hc5b).mul_left (disjoint s.ha s.hb s.disj X)))

end BPSW.PaidModulus
end

/- Adapted from BPSW.PaidPoint in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PaidBlock BPSW.PaidModulus
open BPSW.NegFifteenFullNeighbours BPSW.NegFifteenProduct

namespace BPSW.PaidPoint

variable {X n p t : ℕ} {S B : Finset ℕ} {s : Supports X}

set_option maxHeartbeats 600000 in
theorem split (hn : 0 < n) (hu : n ≤ X)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ B ∨ q ∈ S ∧ ¬q^2 ∣ n) :
    ∃ m r : ℕ, n = m*r ∧ m ∣ block X B ∧ r ∣ modulus S ∧ m.Coprime r := by
  let T := n.primeFactors \ B
  have ht (q : ℕ) (hq : q ∈ T) : q.Prime ∧ q ∈ S ∧ ¬q^2 ∣ n := by
    obtain ⟨he,hb⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp he
    exact ⟨hp,(h q hp hd).resolve_left hb⟩
  have hd : modulus T ∣ n := (Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x)
    (Finset.sdiff_subset : T ⊆ n.primeFactors)).trans (Nat.prod_primeFactors_dvd n)
  obtain ⟨m,hm⟩ := hd
  rw [mul_comm] at hm
  have hc (q) (hq : q ∈ T) : ¬q ∣ m := by
    intro hd
    exact (ht q hq).2.2 (by rw [hm,sq]; exact mul_dvd_mul hd (Finset.dvd_prod_of_mem id hq))
  have hs : T ⊆ S := fun q hq => (ht q hq).2.1
  have hp : 0 < m := Nat.pos_of_dvd_of_pos (by rw [hm]; exact dvd_mul_right _ _) hn
  have hd' : m ∣ n := hm.symm ▸ dvd_mul_right m (modulus T)
  refine ⟨m,modulus T,hm,absorbs hp ((Nat.le_of_dvd hn hd').trans hu) ?_,
    Finset.prod_dvd_prod_of_subset _ _ _ hs,Nat.coprime_prod_right_iff.mpr ?_⟩
  · intro q hq hqm
    by_contra hb
    exact hc q (Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hq,hqm.trans hd',hn.ne'⟩,hb⟩) hqm
  · exact fun q hq => ((ht q hq).1.coprime_iff_not_dvd.mpr (hc q hq)).symm

set_option maxHeartbeats 600000 in
structure Covers (s : Supports X) (p : ℕ) (S : Finset ℕ) : Prop where
  sign : Residues p
  high : p+1 ≤ X
  pred : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p-1 → q ∈ s.A
  succ : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ s.B ∨ q ∈ S ∧ ¬q^2 ∣ p+1

set_option maxHeartbeats 600000 in
theorem old (h : Covers s p S) (ht : t ≡ 1 [MOD 4*left s]) (hb : 2*right s ∣ t+1) :
    OldConditions p t (d s) (modulus S) := by
  have h8 := h.sign.1
  have hu := h.high
  let a := (p-1)/4
  let b := (p+1)/2
  have ha : p-1 = 4*a := by unfold a; omega
  have he : p+1 = 2*b := by unfold b; omega
  have hd : a ∣ p-1 := ha.symm ▸ dvd_mul_left a 4
  have hd' : b ∣ p+1 := he.symm ▸ dvd_mul_left b 2
  have hpa : a ∣ left s := by
    refine absorbs (by omega) (by omega) fun q hq hqa =>
      h.pred q hq ?_ (hqa.trans hd)
    intro hh; subst q
    omega
  have hpb : ∀ q : ℕ, q.Prime → q ∣ b → q ∈ s.B ∨ q ∈ S ∧ ¬q^2 ∣ b := by
    intro q hq hqb
    rcases h.succ q hq (by intro hh; subst q; omega) (hqb.trans hd') with hh|⟨hs,hn⟩
    · exact .inl hh
    · exact .inr ⟨hs,fun h => hn (h.trans hd')⟩
  obtain ⟨m,r,hm,hl,hr,hc⟩ := split (by omega : 0 < b) (by omega : b ≤ X) hpb
  have h2 : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
    have hh : 2 ∣ b := h.trans (hm.symm ▸ dvd_mul_left r m)
    omega
  have h1 : p-1 ∣ 4*left s := by rw [ha]; exact mul_dvd_mul dvd_rfl hpa
  have h4 : 4*left s ∣ d s := ⟨2*5*right s, by unfold d; ring⟩
  have h3 : 2*m ∣ 2*right s := mul_dvd_mul dvd_rfl hl
  have h6 : 2*right s ∣ d s := ⟨4*5*left s, by unfold d; ring⟩
  exact ⟨h1.trans h4,ht.of_dvd h1,2*m,r,by rw [he,hm,mul_assoc],
    h3.trans h6,hr,h2.mul_left hc,h3.trans hb⟩

end BPSW.PaidPoint
end

/- Adapted from BPSW.PaidSeparate in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.PaidSeparate

set_option maxHeartbeats 600000 in
theorem separate {p q : ℕ} (hp : p.Prime) (hr : NegFifteenFullNeighbours.Residues p)
    (hq : NegFifteenFullNeighbours.Residues q) (h : q+1 < 4*p) :
    ¬p ∣ q-1 ∧ ¬p ∣ q+1 := by
  have hp8 := hr.1
  have hq8 := hq.1
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hc2 : Nat.Coprime 2 p := hpOdd.coprime_two_left
  have hc4 : Nat.Coprime 4 p := hc2.pow_left 2
  constructor
  · intro hd
    have hFour : 4 ∣ q-1 := by omega
    have hDvd := hc4.mul_dvd_of_dvd_of_dvd hFour hd
    have hLe := Nat.le_of_dvd (by omega : 0 < q-1) hDvd
    omega
  · intro hd
    have hEven : 2 ∣ q+1 := by omega
    obtain ⟨k,hk⟩ := hc2.mul_dvd_of_dvd_of_dvd hEven hd
    have hk0 : 0 < k := by
      by_contra! hZero
      simp [show k = 0 by omega] at hk
    have hk2 : k < 2 := by
      by_contra! hTwo
      have hMul := Nat.mul_le_mul_left (2*p) hTwo
      have hEq : 2*p*2 = 4*p := by omega
      omega
    rw [show k = 1 by omega, mul_one] at hk
    omega

end BPSW.PaidSeparate
end

/- Adapted from BPSW.PaidFamily in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PaidModulus BPSW.PaidPoint BPSW.NegFifteenFullNeighbours

namespace BPSW.PaidFamily

set_option maxHeartbeats 600000 in
structure Family (X : ℕ) where
  W : Finset ℕ
  S : Finset ℕ
  nonempty : W.Nonempty
  prime : Primes W
  signs : ∀ p ∈ W, 13 < p ∧ Residues p
  interval : ∀ p ∈ W, p+1 ≤ X ∧ X < 4*p
  compatible : ∀ p ∈ W, ∀ q ∈ W, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p-1 → ¬r ∣ q+1
  carries : ∀ r ∈ S, r.Prime ∧ 3 < r ∧ ∃ q ∈ W, r ∣ q+1
  simple : ∀ r ∈ S, ∀ q ∈ W, ¬r^2 ∣ q+1

variable {X r p : ℕ} (f : Family X)

set_option maxHeartbeats 600000 in
def pred := (f.W.biUnion fun p => (p-1).primeFactors).erase 2
set_option maxHeartbeats 600000 in
def succ := (f.W.biUnion fun p => (p+1).primeFactors).erase 2 \ f.S
set_option maxHeartbeats 600000 in
def labels (p : ℕ) := (p+1).primeFactors ∩ f.S

set_option maxHeartbeats 600000 in
theorem mem_pred : r ∈ pred f ↔ r ≠ 2 ∧ r.Prime ∧ ∃ p ∈ f.W, r ∣ p-1 := by
  rw [pred,Finset.mem_erase,Finset.mem_biUnion]
  constructor
  · rintro ⟨hl,p,hp,h⟩
    exact ⟨hl,Nat.prime_of_mem_primeFactors h,p,hp,Nat.dvd_of_mem_primeFactors h⟩
  · rintro ⟨hl,hr,p,hp,hd⟩
    have hh := (f.signs p hp).1
    exact ⟨hl,p,hp,Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩⟩

set_option maxHeartbeats 600000 in
theorem mem_succ : r ∈ succ f ↔ r ≠ 2 ∧ r.Prime ∧ r ∉ f.S ∧ ∃ p ∈ f.W, r ∣ p+1 := by
  rw [succ,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨hl,p,hp,h⟩,hs⟩
    exact ⟨hl,Nat.prime_of_mem_primeFactors h,hs,p,hp,Nat.dvd_of_mem_primeFactors h⟩
  · rintro ⟨hl,hr,hs,p,hp,hd⟩
    exact ⟨⟨hl,p,hp,Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩⟩,hs⟩

set_option maxHeartbeats 600000 in
def supports : Supports X where
  A := pred f
  B := succ f
  ha _ h := ((mem_pred f).mp h).2.1
  hb _ h := ((mem_succ f).mp h).2.1
  oddA h := ((mem_pred f).mp h).1 rfl
  oddB h := ((mem_succ f).mp h).1 rfl
  disj := by
    refine Finset.disjoint_left.mpr ?_
    intro r hr hr'
    obtain ⟨h2,hprime,p,hp,hd⟩ := (mem_pred f).mp hr
    obtain ⟨_,_,_,q,hq,he⟩ := (mem_succ f).mp hr'
    exact f.compatible p hp q hq r hprime h2 hd he
  fixed := by
    obtain ⟨p,hp⟩ := f.nonempty
    obtain ⟨hl,_,h3,h5,h7,h11,h13⟩ := f.signs p hp
    refine ⟨(mem_pred f).mpr ⟨by decide,by decide,p,hp,by clear * - h3; omega⟩,
      (mem_pred f).mpr ⟨by decide,by decide,p,hp,by clear * - h7; omega⟩,
      (mem_pred f).mpr ⟨by decide,by decide,p,hp,by clear * - h11; omega⟩,
      (mem_pred f).mpr ⟨by decide,by decide,p,hp,by clear * - h13; omega⟩, ?_, ?_⟩
    · intro h
      obtain ⟨_,_,q,hq,hd⟩ := (mem_pred f).mp h
      have h5' := (f.signs q hq).2.2.2.1
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    · intro h
      obtain ⟨_,_,_,q,hq,hd⟩ := (mem_succ f).mp h
      have h5' := (f.signs q hq).2.2.2.1
      have := Nat.mod_eq_zero_of_dvd hd
      omega
  large := by
    obtain ⟨p,hp⟩ := f.nonempty
    have hh := (f.signs p hp).1
    have he := (f.interval p hp).1
    omega

set_option maxHeartbeats 600000 in
abbrev modulusD := d (supports f)

set_option maxHeartbeats 600000 in
theorem covers (hp : p ∈ f.W) : Covers (supports f) p (labels f p) := by
  refine ⟨(f.signs p hp).2,(f.interval p hp).1,fun q hq h2 hd =>
    (mem_pred f).mpr ⟨h2,hq,p,hp,hd⟩,?_⟩
  intro q hq h2 hd
  by_cases hs : q ∈ f.S
  · exact .inr ⟨Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩,hs⟩,
      f.simple q hs p hp⟩
  · exact .inl ((mem_succ f).mpr ⟨h2,hq,hs,p,hp,hd⟩)

set_option maxHeartbeats 600000 in
theorem high (hr : r ∈ f.S) : ¬r ∣ modulusD f := by
  obtain ⟨hpr,h3,q,hq,he⟩ := f.carries r hr
  apply hpr.coprime_iff_not_dvd.mp
  have h5r : 5 ≠ r := by
    rintro rfl
    have := (f.signs q hq).2.2.2.1
    have := Nat.mod_eq_zero_of_dvd he
    omega
  apply PaidModulus.coprime (supports f) hpr (by omega) h5r
  · intro hn
    obtain ⟨h2,_,p,hp,hd⟩ := (mem_pred f).mp hn
    exact f.compatible p hp q hq r hpr h2 hd he
  · exact fun hn => ((mem_succ f).mp hn).2.2.1 hr

set_option maxHeartbeats 600000 in
theorem avoids (hp : p.Prime) (ho : 2 ≠ p) (h5 : 5 ≠ p)
    (h : ∀ q ∈ f.W, ¬p ∣ q-1 ∧ ¬p ∣ q+1) :
    p.Coprime (modulusD f) ∧ p.Coprime (modulus f.S) := by
  constructor
  · apply PaidModulus.coprime (supports f) hp ho h5
    · intro hn
      obtain ⟨_,_,q,hq,hd⟩ := (mem_pred f).mp hn
      exact (h q hq).1 hd
    · intro hn
      obtain ⟨_,_,_,q,hq,hd⟩ := (mem_succ f).mp hn
      exact (h q hq).2 hd
  · apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hu,_,i,hi,hd⟩ := f.carries q hq
    exact (Nat.coprime_primes hp hu).mpr (by rintro rfl; exact (h i hi).2 hd)

set_option maxHeartbeats 600000 in
theorem unit (hp : p ∈ f.W) : p.Coprime (modulusD f) ∧ p.Coprime (modulus f.S) := by
  obtain ⟨h13,hs⟩ := f.signs p hp
  exact avoids f (f.prime p hp) (by omega) (by omega) fun q hq =>
    PaidSeparate.separate (f.prime p hp) hs (f.signs q hq).2
      ((f.interval q hq).1.trans_lt (f.interval p hp).2)

end BPSW.PaidFamily
end

/- Adapted from BPSW.PaidDesign in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PaidModulus BPSW.PaidPoint BPSW.PaidFamily
open BPSW.HitDesign BPSW.HitPaid

namespace BPSW.PaidDesign

variable {X : ℕ} (f : Family X)

set_option maxHeartbeats 600000 in
noncomputable def rep (i : ℕ) : (ZMod (modulusD f))ˣ :=
  if h : i ∈ f.W then ZMod.unitOfCoprime i (unit f h).1 else 1

set_option maxHeartbeats 600000 in
abbrev support (i : ↥f.W) := PaidFamily.labels f i.val

set_option maxHeartbeats 600000 in
structure Setup (f : Family X) where
  D : ℕ
  z : ℕ
  ρ : ℝ
  η : ℝ
  p : ℕ → ℝ
  K : ℕ
  degree : ℕ
  s : ℕ
  m : ℕ
  qmax : ℕ
  width : ∀ i, (support f i).card ≤ D
  prob : ∀ r ∈ f.S, 0 ≤ p r ∧ p r ≤ 1
  small : ∀ r ∈ f.S, 2 * p r ≤ (r : ℝ) ^ (-89 / 100 : ℝ)
  hz : 0 < z
  hs : ∀ r ∈ f.S, z ≤ r
  pop : 93 * Real.log X ≤ 100 * Real.log f.W.card
  hρ : 0 < ρ
  hη : 0 ≤ η
  hi : ∀ r ∈ f.S, p r ≤ η
  feasible : ∀ i, 2*ρ ≤ ∏ r ∈ support f i, p r

variable {f} (s : Setup f)

set_option maxHeartbeats 600000 in
noncomputable def pool : Pool ↥f.W (modulusD f) where
  b := Subtype.val
  inj := Subtype.val_injective
  prime i := f.prime _ i.property
  v := rep f
  S := f.S
  highPrime r hr := (f.carries r hr).1
  disj := by
    intro r hr i h
    subst r
    have hu := (unit f i.property).2
    exact (f.prime _ i.property).coprime_iff_not_dvd.mp hu (Finset.dvd_prod_of_mem id hr)
  I := Finset.univ
  w := support f
  sub _ _ := Finset.inter_subset_right
  D := s.D
  width := s.width
  p := s.p
  prob := s.prob
  small := s.small
  X := X
  z := s.z
  hz := s.hz
  hX := (by decide : 1 < 13).trans_le (supports f).large
  hx i := (Nat.le_succ i.val).trans (f.interval _ i.property).1
  hs := by
    intro r hr
    obtain ⟨_,_,p,hp,hd⟩ := f.carries r hr
    exact ⟨s.hs r hr,(Nat.le_of_dvd (by omega) hd).trans (f.interval p hp).1⟩
  pop := by rw [Fintype.card_coe]; exact s.pop
  ρ := s.ρ
  R := s.ρ * (f.W.card:ℝ) / 8
  η := s.η
  hR := by
    have h := s.hρ
    have hh := Finset.card_pos.mpr f.nonempty
    positivity
  hρ := s.hρ
  rate := by rw [Fintype.card_coe]; exact le_of_eq (by ring)
  hη := s.hη
  hi := s.hi
  feasible i _ := s.feasible i
  K := s.K
  degree := s.degree
  s := s.s
  m := s.m
  qmax := s.qmax

set_option maxHeartbeats 600000 in
theorem paid (F : Finset ↥f.W) (hf : F.Nonempty) (he : ∀ i ∈ F, support f i = ∅) :
    ∃ D : Paid (pool s), D.F = F := by
  obtain ⟨t,ht,ht2,h1,h2⟩ := target (supports f)
  refine ⟨⟨F,hf,t,small (supports f),ht,ht2,?_,?_,?_,?_⟩,rfl⟩
  · intro i
    change (rep f i.val : ZMod (modulusD f)) = i.val
    rw [rep,dif_pos i.property,ZMod.coe_unitOfCoprime]
  · exact fun i => f.signs i.val i.property
  · intro i hi
    have hc := covers f i.property
    change Covers (supports f) i.val (support f i) at hc
    rw [he i hi] at hc
    exact old hc h1 h2
  · exact fun i _ => old (covers f i.property) h1 h2

end BPSW.PaidDesign
end

/- Adapted from BPSW.PoolRestrict in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PaidFamily BPSW.PaidDesign

namespace BPSW.PoolRestrict

variable {X r p : ℕ} (f : Family X) {U : Finset ℕ} (hu : U ⊆ f.W)
    (hn : U.Nonempty) (B : Finset ℕ)

set_option maxHeartbeats 600000 in
def keep : Family X where
  W := U
  S := U.biUnion (labels f) \ B
  nonempty := hn
  prime p hp := f.prime p (hu hp)
  signs p hp := f.signs p (hu hp)
  interval p hp := f.interval p (hu hp)
  compatible p hp q hq := f.compatible p (hu hp) q (hu hq)
  carries := by
    intro r hr
    obtain ⟨p,hp,he⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hr).1
    obtain ⟨hd,hS⟩ := Finset.mem_inter.mp he
    exact ⟨(f.carries r hS).1,(f.carries r hS).2.1,p,hp,Nat.dvd_of_mem_primeFactors hd⟩
  simple := by
    intro r hr q hq
    obtain ⟨_,_,he⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hr).1
    exact f.simple r (Finset.mem_inter.mp he).2 q (hu hq)

set_option maxHeartbeats 600000 in
theorem sub : (keep f hu hn B).S ⊆ f.S := by
  intro r hr
  obtain ⟨_,_,he⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hr).1
  exact (Finset.mem_inter.mp he).2

set_option maxHeartbeats 600000 in
theorem eq (hp : p ∈ U) :
    labels (keep f hu hn B) p = labels f p \ B := by
  ext r
  constructor
  · intro h
    obtain ⟨hr,hs⟩ := Finset.mem_inter.mp h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hr,sub f hu hn B hs⟩,
      (Finset.mem_sdiff.mp hs).2⟩
  · intro h
    obtain ⟨hr,hs⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr).1,
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hp,hr⟩,hs⟩⟩

set_option maxHeartbeats 600000 in
theorem support_sub (i : ↥U) : support (keep f hu hn B) i ⊆ labels f i.val := by
  change labels (keep f hu hn B) i.val ⊆ labels f i.val
  rw [eq f hu hn B i.property]
  exact Finset.sdiff_subset

set_option maxHeartbeats 600000 in
def paid (f : Family X) := pred f ∪ succ f

set_option maxHeartbeats 600000 in
theorem paid_sub : paid (keep f hu hn B) ⊆ paid f ∪ B := by
  intro r hr
  rcases Finset.mem_union.mp hr with h|h
  · obtain ⟨hl,hr,p,hp,hd⟩ := (mem_pred _).mp h
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      ((mem_pred f).mpr ⟨hl,hr,p,hu hp,hd⟩))
  · obtain ⟨hl,hr,he,p,hp,hd⟩ := (mem_succ _).mp h
    by_cases hB : r ∈ B
    · exact Finset.mem_union_right _ hB
    have hh : r ∉ f.S := by
      intro hS
      exact he (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hp,
        Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩,hS⟩⟩,hB⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      ((mem_succ f).mpr ⟨hl,hr,hh,p,hu hp,hd⟩))

set_option maxHeartbeats 600000 in
theorem fixed {F : Finset ℕ} (hF : F ⊆ U) (hp : ∀ i ∈ F, labels f i = B) :
    ∃ F' : Finset ↥(keep f hu hn B).W, F'.card = F.card ∧
      ∀ i ∈ F', support (keep f hu hn B) i = ∅ := by
  let e : ↥F ↪ ↥(keep f hu hn B).W := ⟨fun i => ⟨i.val,hF i.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : ↥(keep f hu hn B).W => x.val) h)⟩
  refine ⟨Finset.univ.map e,by rw [Finset.card_map,Finset.card_univ,Fintype.card_coe],?_⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  change labels (keep f hu hn B) j.val = ∅
  rw [eq f hu hn B (hF j.property),hp _ j.property,Finset.sdiff_self]

end BPSW.PoolRestrict
end

/- Adapted from BPSW.PoolPoint in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.HitPool BPSW.PoolCoins

namespace BPSW.PoolPoint

variable {ι : Type*} {I : Finset ι} {w : ι → Finset ℕ}
    {a h G ρ : ℝ} {r z : ℕ}

set_option maxHeartbeats 650000 in
theorem point (I : Finset ι) (w : ι → Finset ℕ) (ha : 0 < a) (hh : 1 ≤ h)
    (hr : 0 < r) :
    0 < coin I w a h r ∧ 1 / coin I w a h r ≤ (h^2/a) * r := by
  have hp : 0 < h := by linarith
  have hl : 0 < extra a h r := by unfold extra; positivity
  have he : extra a h r ≤ coin I w a h r :=
    le_add_of_nonneg_left (by unfold main; positivity)
  exact ⟨hl.trans_le he,(one_div_le_one_div_of_le hl he).trans_eq (by unfold extra; field_simp)⟩

set_option maxHeartbeats 650000 in
theorem feasible (I : Finset ι) (w : ι → Finset ℕ) (ha : 0 < a) (i : ι)
    (hr : ∀ r ∈ w i, 0 < r)
    (hh : 2*ρ*(∏ r ∈ w i, (r:ℝ)) ≤ (a/h^2)^(w i).card) :
    2*ρ ≤ ∏ r ∈ w i, coin I w a h r := by
  calc
    _ ≤ ∏ r ∈ w i, extra a h r := by
      unfold extra
      rw [Finset.prod_div_distrib,Finset.prod_const]
      exact (le_div_iff₀ (Finset.prod_pos fun i hi => Nat.cast_pos.mpr (hr i hi))).mpr hh
    _ ≤ _ := Finset.prod_le_prod₀ (fun r _ => by unfold extra; positivity)
      (fun r _ => le_add_of_nonneg_left (by unfold main; positivity))

set_option maxHeartbeats 650000 in
theorem price (hn : 0 < I.card) (ha : 0 < a) (hh : 1 ≤ h) (hr : 0 < r)
    (hg : (links I w r:ℝ) * r ≤ G * I.card) :
    coin I w a h r * r ≤ a*(G+1) := by
  have hm : main I w a r * r ≤ a*G := by
    unfold main
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ a/I.card)).trans_eq (by field_simp)
  have he : extra a h r * r ≤ a := by
    rw [extra,div_mul_cancel₀ _ (by positivity)]
    exact div_le_self ha.le (one_le_pow₀ hh)
  rw [coin,add_mul,mul_add,mul_one]
  exact add_le_add hm he

set_option maxHeartbeats 650000 in
theorem upper (hn : 0 < I.card) (ha : 0 < a) (hh : 1 ≤ h) (hz : 0 < z) (hr : z ≤ r)
    (hg : (links I w r:ℝ) * r ≤ G * I.card)
    (hsmall : 2*(a*(G+1)) ≤ (z:ℝ)^(11/100:ℝ)) :
    coin I w a h r ≤ a*(G+1)/z ∧ 2*coin I w a h r ≤ (r:ℝ)^(-89/100:ℝ) ∧
    coin I w a h r ≤ 1 := by
  have hp := hz.trans_le hr
  have hc := (point I w ha hh hp).1
  have he := price hn ha hh hp hg
  have hx : 2*coin I w a h r ≤ (r:ℝ)^(-89/100:ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < r)
    rw [← Real.rpow_add_one (by positivity : (r:ℝ) ≠ 0),
      show (-89/100:ℝ)+1 = 11/100 by norm_num,mul_assoc]
    exact (mul_le_mul_of_nonneg_left he (by norm_num)).trans
      (hsmall.trans (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hr) (by norm_num)))
  refine ⟨(le_div_iff₀ (by positivity)).mpr
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) hc.le).trans he),hx,?_⟩
  have hl := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp : (1:ℝ) ≤ r)
    (by norm_num : (-89/100:ℝ) ≤ 0)
  linarith

end BPSW.PoolPoint
end

/- Adapted from BPSW.PoolSmoothed in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PaidFamily BPSW.PaidDesign BPSW.HitPool BPSW.PoolCoins
open BPSW.PoolPoint BPSW.HitJoint

namespace BPSW.PoolSmoothed

variable {X : ℕ} {f : Family X}

set_option maxHeartbeats 650000 in
abbrev all (f : Family X) := (Finset.univ : Finset ↥f.W)

set_option maxHeartbeats 650000 in
theorem number (f : Family X) : (all f).card = f.W.card := Fintype.card_coe _

set_option maxHeartbeats 650000 in
theorem positive (f : Family X) : 0 < (all f).card :=
  (number f).symm ▸ Finset.card_pos.mpr f.nonempty

set_option maxHeartbeats 650000 in
structure Input (f : Family X) where
  D : ℕ
  z : ℕ
  a : ℝ
  h : ℝ
  G : ℝ
  T : ℝ
  K : ℕ
  degree : ℕ
  s : ℕ
  m : ℕ
  qmax : ℕ
  ha : 0 < a
  hh : 1+Real.log X ≤ h
  hG : 0 ≤ G
  hT : 0 < T
  hz : 0 < z
  hs : ∀ r ∈ f.S, z ≤ r
  width : ∀ i, (support f i).card ≤ D
  pop : 93 * Real.log X ≤ 100 * Real.log f.W.card
  freq : ∀ r ∈ f.S, (links (all f) (support f) r:ℝ) * r ≤ G * f.W.card
  small : 2*(a*(G+1)) ≤ (z:ℝ)^(11/100:ℝ)
  product : ∀ i, 2*(T/f.W.card)*(∏ r ∈ support f i, (r:ℝ)) ≤ (a/h^2)^(support f i).card

variable (s : Input f)

set_option maxHeartbeats 650000 in
theorem log_le : 1 ≤ s.h := by
  have hx := (PaidFamily.supports f).large
  exact le_trans (le_add_of_nonneg_right (Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ X by omega)))) s.hh

set_option maxHeartbeats 650000 in
theorem point {r : ℕ} (hr : r ∈ f.S) : let p := coin (all f) (support f) s.a s.h r
    0 < p ∧ p ≤ s.a*(s.G+1)/s.z ∧ 2*p ≤ (r:ℝ)^(-89/100:ℝ) ∧ p ≤ 1 :=
  ⟨(PoolPoint.point _ _ s.ha (log_le s) (s.hz.trans_le (s.hs r hr))).1,
    upper (positive f) s.ha (log_le s) s.hz (s.hs r hr)
      (by rw [number]; exact s.freq r hr) s.small⟩

set_option maxHeartbeats 650000 in
noncomputable def setup : Setup f where
  D := s.D
  z := s.z
  ρ := s.T/f.W.card
  η := s.a*(s.G+1)/s.z
  p := coin (all f) (support f) s.a s.h
  K := s.K
  degree := s.degree
  s := s.s
  m := s.m
  qmax := s.qmax
  width := s.width
  prob _ h := ⟨(point s h).1.le,(point s h).2.2.2⟩
  small _ h := (point s h).2.2.1
  hz := s.hz
  hs := s.hs
  pop := s.pop
  hρ := div_pos s.hT (Nat.cast_pos.mpr (Finset.card_pos.mpr f.nonempty))
  hη := div_nonneg (mul_nonneg s.ha.le (by linarith [s.hG])) (Nat.cast_nonneg _)
  hi _ h := (point s h).2.1
  feasible i := PoolPoint.feasible _ _ s.ha i (fun r hr =>
    (f.carries r (Finset.inter_subset_right hr)).1.pos) (s.product i)

set_option maxHeartbeats 650000 in
theorem limits {C : ℝ} (hc : energy (all f) (support f) ≤ C*(f.W.card:ℝ)^2) :
    (∑ r ∈ f.S, (setup s).p r) ≤ s.a*(s.D+1:ℝ) ∧
    PairMoment.cost f.S (setup s).p ≤ (C+2*s.D+1)*s.a^2 := by
  have hx := (supports f).large
  refine bounds (by omega : 0 < X) ?_ s.hh s.ha.le (positive f) (fun i _ => s.width i)
    (fun _ _ => Finset.inter_subset_right) (by rwa [number])
  intro r hr
  obtain ⟨hp,_,q,hq,hd⟩ := f.carries r hr
  exact ⟨hp.one_lt,(Nat.le_of_dvd (by omega) hd).trans (f.interval q hq).1⟩

end BPSW.PoolSmoothed
end

/- Adapted from BPSW.PoolRates in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PaidFamily BPSW.PaidDesign BPSW.HitPool BPSW.PoolCoins
open BPSW.PoolSmoothed BPSW.HitJoint BPSW.HitCharge

namespace BPSW.PoolRates

variable {X V : ℕ} {f : Family X} (s : Input f) {C H : ℝ}

set_option maxHeartbeats 650000 in
noncomputable def charge (a h T H : ℝ) (D : ℕ) :=
  ((D:ℝ)+1)*T + T^2*((D:ℝ)/a + D*(h^2/a)^2*H)

set_option maxHeartbeats 650000 in
theorem upper (h : overlap (all f) (support f) ≤ H*(f.W.card:ℝ)^2) :
    budget (all f) (support f) s.D (s.T/f.W.card) (s.a/f.W.card) (s.h^2/s.a) ≤
      charge s.a s.h s.T H s.D := by
  have hn := Finset.card_pos.mpr f.nonempty
  have hp := s.ha
  unfold budget charge
  rw [number,Nat.cast_add,Nat.cast_one]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (s.D:ℝ)*(s.h^2/s.a)^2)))
    (by positivity : 0 ≤ (s.T/f.W.card)^2))) ?_
  exact le_of_eq (by field_simp)

set_option maxHeartbeats 650000 in
structure Check (s : Input f) (V : ℕ) (C H : ℝ) : Prop where
  energy : PoolCoins.energy (all f) (support f) ≤ C*(f.W.card:ℝ)^2
  overlap : HitPool.overlap (all f) (support f) ≤ H*(f.W.card:ℝ)^2
  large : s.h^2 ≤ s.a
  degree : (s.degree:ℝ)+1 ≤ s.T/8
  pos : 1 < V
  pair : 100*((C+2*s.D+1)*s.a^2) ≤ Real.log V
  count : 4*(s.a*(s.D+1:ℝ)) ≤ (s.K:ℝ)+1
  risk : 10*charge s.a s.h s.T H s.D ≤ (s.T/8)*((s.degree:ℝ)+1)

set_option maxHeartbeats 650000 in
noncomputable def rates (h : Check s V C H) : Rates (pool (setup s)) (s.T/8) V where
  α := s.a/f.W.card
  η := s.h^2/s.a
  t := (s.T/8)*((s.degree:ℝ)+1)
  ha := div_pos s.ha (Nat.cast_pos.mpr (Finset.card_pos.mpr f.nonempty))
  hη := div_nonneg (sq_nonneg _) s.ha.le
  hη' := (div_le_one s.ha).mpr h.large
  hp := by
    intro r _
    change s.a/f.W.card * links (all f) (support f) r ≤ coin (all f) (support f) s.a s.h r
    rw [coin,main,number]
    exact le_add_of_nonneg_right (by have ha := s.ha; unfold extra; positivity)
  hl := by
    intro i _ r hr
    exact (PoolPoint.point _ _ s.ha (log_le s)
      (f.carries r (Finset.inter_subset_right hr)).1.pos).2
  he := div_nonneg s.hT.le (by norm_num)
  ht := by have ht := s.hT; positivity
  hs := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left h.degree (div_nonneg s.hT.le (by norm_num))
  hd := le_rfl
  hV := h.pos
  pair := by
    change PairMoment.cost f.S (setup s).p / Real.log V ≤ 1/100
    rw [div_le_div_iff₀ (Real.log_pos (by exact_mod_cast h.pos)) (by norm_num)]
    linarith only [(limits s h.energy).2,h.pair]
  count := by
    change (∑ r ∈ f.S, (setup s).p r)/((s.K:ℝ)+1) ≤ 1/4
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [(limits s h.energy).1,h.count]
  risk := by
    change 2*budget (all f) (support f) s.D (s.T/f.W.card) (s.a/f.W.card) (s.h^2/s.a) /
      ((s.T/8)*((s.degree:ℝ)+1)) ≤ 1/5
    have ht := s.hT
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [upper s h.overlap,h.risk]

end BPSW.PoolRates
end

/- Adapted from BPSW.PoolPrepare in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PaidDesign BPSW.PaidFamily BPSW.HitPool
open BPSW.PoolCoins BPSW.PoolTrim BPSW.PoolSmoothed

namespace BPSW.PoolPrepare

variable {X t R : ℕ} {f : Family X} {G : ℝ}

set_option maxHeartbeats 750000 in
structure Outcome (f : Family X) (t : ℕ) (G : ℝ) where
  g : Family X
  sub : g.W ⊆ f.W
  size : 3*f.W.card ≤ 4*g.W.card
  high : g.S ⊆ f.S
  pivot : ℕ
  old : pivot ∈ g.W
  paid : PoolRestrict.paid g ⊆ PoolRestrict.paid f ∪ labels f pivot
  support : ∀ i : ↥g.W, PaidDesign.support g i ⊆ labels f i.val
  F : Finset ↥g.W
  count : F.card = t
  empty : ∀ i ∈ F, PaidDesign.support g i = ∅
  freq : ∀ r : ℕ, (links (all g) (PaidDesign.support g) r:ℝ)*r ≤ 2*G*g.W.card
  overlap : HitPool.overlap (all g) (PaidDesign.support g) ≤ weight f.W (labels f)
  energy : PoolCoins.energy (all g) (PaidDesign.support g) ≤ PoolCoins.energy f.W (labels f)

set_option maxHeartbeats 750000 in
theorem prepare (hg : 0 < G) (hc : 4*weight f.W (labels f) ≤ G*(f.W.card:ℝ)^2)
    (ht : 0 < t) (hR : 0 < R) (hn : 4*(t*R) ≤ 3*f.W.card)
    (hr : ∀ i ∈ f.W, modulus (labels f i) ≤ R) :
    Nonempty (Outcome f t G) := by
  have hp (i : ℕ) (_hi : i ∈ f.W) : Primes (labels f i) :=
    fun r h => (f.carries r (Finset.mem_inter.mp h).2).1
  have pos := Finset.card_pos.mpr f.nonempty
  have hw (i) (hi : i ∈ f.W) (r) (he : r ∈ labels f i) := (hp i hi r he).pos
  obtain ⟨U,hu,hs,hfreq⟩ := trim pos hw hg hc
  obtain ⟨F,hF,hcF,i,hi,he⟩ := PoolPrefix.common (labels f)
    (fun j hj => hp j (hu hj)) (fun j hj => hr j (hu hj)) ht hR
    (by omega : t*R ≤ U.card)
  have hU : U.Nonempty := ⟨i,hF hi⟩
  let B := labels f i
  let g := PoolRestrict.keep f hu hU B
  obtain ⟨F',hF',heng⟩ := PoolRestrict.fixed f hu hU B hF he
  have hsup := PoolRestrict.support_sub f hu hU B
  refine ⟨⟨g,hu,hs,PoolRestrict.sub f hu hU B,i,hF hi,PoolRestrict.paid_sub f hu hU B,
    hsup,F',hF'.trans hcF,heng,?_,PoolTransfer.overlap_le hu hsup hw,
    PoolTransfer.energy_le hu hsup⟩⟩
  exact fun r => le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (PoolTransfer.links_le hsup r)) (Nat.cast_nonneg r)) (hfreq r)

end BPSW.PoolPrepare
end

/- Adapted from BPSW.PoolReady in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PaidDesign BPSW.PaidFamily BPSW.HitPool
open BPSW.PoolCoins BPSW.PoolTrim BPSW.PoolSmoothed BPSW.PoolPrepare

namespace BPSW.PoolReady

variable {X t : ℕ} {f : Family X} {G : ℝ}

set_option maxHeartbeats 650000 in
structure Data (f : Family X) (G : ℝ) where
  D : ℕ
  z : ℕ
  a : ℝ
  h : ℝ
  T : ℝ
  K : ℕ
  degree : ℕ
  s : ℕ
  m : ℕ
  qmax : ℕ
  C : ℝ
  V : ℕ
  ha : 0 < a
  hh : 1+Real.log X ≤ h
  hG : 0 < G
  hT : 0 < T
  hz : 0 < z
  hs : ∀ r ∈ f.S, z ≤ r
  width : ∀ i ∈ f.W, (labels f i).card ≤ D
  pop : 93 * Real.log X ≤ 100 * Real.log ((f.W.card:ℝ)/2)
  small : 2*(a*(2*G+1)) ≤ (z:ℝ)^(11/100:ℝ)
  floor : a/h^2 ≤ z
  product : ∀ i ∈ f.W,
    4*(T/f.W.card)*(∏ r ∈ labels f i, (r:ℝ)) ≤ (a/h^2)^(labels f i).card
  energy : PoolCoins.energy f.W (labels f) ≤ C*(f.W.card:ℝ)^2
  hC : 0 ≤ C
  overlap : 4*weight f.W (labels f) ≤ G*(f.W.card:ℝ)^2
  large : h^2 ≤ a
  degree_bound : (degree:ℝ)+1 ≤ T/8
  pos : 1 < V
  pair : 100*((2*C+2*D+1)*a^2) ≤ Real.log V
  count : 4*(a*(D+1:ℝ)) ≤ (K:ℝ)+1
  risk : 10*PoolRates.charge a h T G D ≤ (T/8)*((degree:ℝ)+1)

variable (d : Data f G) (o : Outcome f t G)

set_option maxHeartbeats 650000 in
theorem twice : (f.W.card:ℝ) ≤ 2*(o.g.W.card:ℝ) := by
  have hh := o.size
  exact_mod_cast (show f.W.card ≤ 2*o.g.W.card by omega)

set_option maxHeartbeats 650000 in
theorem squares : (f.W.card:ℝ)^2 ≤ 2*(o.g.W.card:ℝ)^2 := by
  have hh : 3*(f.W.card:ℝ) ≤ 4*(o.g.W.card:ℝ) := by exact_mod_cast o.size
  nlinarith only [pow_le_pow_left₀ (by positivity) hh 2, sq_nonneg (o.g.W.card:ℝ)]

set_option maxHeartbeats 650000 in
noncomputable def input (d : Data f G) (o : Outcome f t G) : Input o.g where
  D := d.D
  z := d.z
  a := d.a
  h := d.h
  G := 2*G
  T := d.T
  K := d.K
  degree := d.degree
  s := d.s
  m := d.m
  qmax := d.qmax
  ha := d.ha
  hh := d.hh
  hG := mul_nonneg (by norm_num) d.hG.le
  hT := d.hT
  hz := d.hz
  hs := fun r hr => d.hs r (o.high hr)
  width := fun i => (Finset.card_le_card (o.support i)).trans (d.width _ (o.sub i.property))
  pop := by
    have hn := Finset.card_pos.mpr f.nonempty
    exact d.pop.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by linarith only [twice o])) (by norm_num))
  freq := fun r _ => o.freq r
  small := d.small
  product := by
    intro i
    have hp := Finset.card_pos.mpr f.nonempty
    have hq := Finset.card_pos.mpr o.g.nonempty
    have hx := (supports f).large
    have hh : 0 < d.h := lt_of_lt_of_le (add_pos_of_pos_of_nonneg zero_lt_one
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)))) d.hh
    have hl := div_pos d.ha (sq_pos_of_pos hh)
    have hT := d.hT
    refine le_trans (mul_le_mul_of_nonneg_right ?_
      (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)))
      (PoolTransfer.product (o.support i) hl
        (fun r hr => d.floor.trans (Nat.cast_le.mpr (d.hs r (Finset.mem_inter.mp hr).2)))
        (by positivity) (d.product i.val (o.sub i.property)))
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (twice o) hT.le]

set_option maxHeartbeats 650000 in
theorem check : PoolRates.Check (input d o) d.V (2*d.C) G where
  energy := by
    refine o.energy.trans (d.energy.trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_left (squares o) d.hC]
  overlap := by
    refine o.overlap.trans ?_
    nlinarith only [d.overlap,mul_le_mul_of_nonneg_left (squares o) d.hG.le,
      mul_nonneg d.hG.le (sq_nonneg (o.g.W.card:ℝ))]
  large := d.large
  degree := d.degree_bound
  pos := d.pos
  pair := d.pair
  count := d.count
  risk := d.risk

set_option maxHeartbeats 650000 in
noncomputable def rates (d : Data f G) (o : Outcome f t G) :
    HitJoint.Rates (pool (setup (input d o))) (d.T/8) d.V :=
  PoolRates.rates _ (check d o)

set_option maxHeartbeats 650000 in
theorem paid (ht : 0 < t) :
    ∃ D : HitPaid.Paid (pool (setup (input d o))), D.F.card = t := by
  obtain ⟨D,hD⟩ := PaidDesign.paid (setup (input d o)) o.F
    (Finset.card_pos.mp (o.count.symm ▸ ht)) o.empty
  exact ⟨D,(congrArg Finset.card hD).trans o.count⟩

end BPSW.PoolReady
end

/- Adapted from BPSW.PoolSupply in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolClass BPSW.PoolSelect BPSW.PoolTrim
open BPSW.NegFifteenFullNeighbours BPSW.PaidFamily

namespace BPSW.PoolSupply

set_option maxHeartbeats 650000 in
structure Source (X : ℕ) (d : Draw) where
  A : Finset ℕ
  S : Finset ℕ
  prime : Primes d.I
  signs : ∀ i ∈ d.I, 13 < i ∧ Residues i
  interval : ∀ i ∈ d.I, i+1 ≤ X ∧ X < 4*i
  high : ∀ r ∈ S, 3 < r
  simple : ∀ r ∈ S, ∀ i ∈ d.I, ¬r^2 ∣ i+1
  low : ∀ i ∈ d.I, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ i-1 →
    r ∈ A ∧ r ∈ d.V i ∧ r ∉ S
  other : ∀ i ∈ d.I, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ i+1 → r ∉ S →
    r ∈ A ∪ d.B ∧ r ∈ d.U i

variable {X : ℕ} {d : Draw} (s : Source X d) {a : Finset ℕ}

set_option maxHeartbeats 650000 in
def w (i : ℕ) := (i+1).primeFactors ∩ s.S

set_option maxHeartbeats 650000 in
theorem sub {d : Draw} (a : Finset ℕ) : hits d a ⊆ d.I :=
  fun _ h => ((PoolClass.mem d).mp h).1

set_option maxHeartbeats 650000 in
noncomputable def family (hn : (hits d a).Nonempty) : Family X where
  W := hits d a
  S := (hits d a).biUnion (w s)
  nonempty := hn
  prime i hi := s.prime i (sub a hi)
  signs i hi := s.signs i (sub a hi)
  interval i hi := s.interval i (sub a hi)
  compatible := by
    intro i hi j hj r hp h2 hl hr
    obtain ⟨_,hv,he⟩ := s.low i (sub a hi) r hp h2 hl
    have hu := (s.other j (sub a hj) r hp h2 hr he).2
    exact Finset.disjoint_left.mp ((PoolClass.mem d).mp hi).2.2 hv
      (((PoolClass.mem d).mp hj).2.1 hu)
  carries := by
    intro r hr
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hp,hS⟩ := Finset.mem_inter.mp he
    exact ⟨Nat.prime_of_mem_primeFactors hp,s.high r hS,i,hi,Nat.dvd_of_mem_primeFactors hp⟩
  simple := by
    intro r hr i hi
    obtain ⟨_,_,he⟩ := Finset.mem_biUnion.mp hr
    exact s.simple r (Finset.mem_inter.mp he).2 i (sub a hi)

variable (hn : (hits d a).Nonempty)

set_option maxHeartbeats 650000 in
theorem high : (family s hn).S ⊆ s.S := by
  intro r hr
  obtain ⟨_,_,he⟩ := Finset.mem_biUnion.mp hr
  exact (Finset.mem_inter.mp he).2

set_option maxHeartbeats 650000 in
theorem eq {i : ℕ} (hi : i ∈ hits d a) : labels (family s hn) i = w s i := by
  ext r
  constructor
  · intro h
    obtain ⟨hp,hS⟩ := Finset.mem_inter.mp h
    exact Finset.mem_inter.mpr ⟨hp,high s hn hS⟩
  · intro h
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1,
      Finset.mem_biUnion.mpr ⟨i,hi,h⟩⟩

set_option maxHeartbeats 650000 in
theorem paid : PoolRestrict.paid (family s hn) ⊆ s.A ∪ (d.B ∩ a) := by
  intro r hr
  rcases Finset.mem_union.mp hr with h|h
  · obtain ⟨h2,hp,i,hi,hd⟩ := (mem_pred _).mp h
    exact Finset.mem_union_left _ (s.low i (sub a hi) r hp h2 hd).1
  · obtain ⟨h2,hp,hS,i,hi,hd⟩ := (mem_succ _).mp h
    have hh : r ∉ s.S := fun he => hS (Finset.mem_biUnion.mpr ⟨i,hi,
      Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,he⟩⟩)
    obtain ⟨hAB,hu⟩ := s.other i (sub a hi) r hp h2 hd hh
    rcases Finset.mem_union.mp hAB with ha|hb
    · exact Finset.mem_union_left _ ha
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb,
      ((PoolClass.mem d).mp hi).2.1 hu⟩)

set_option maxHeartbeats 650000 in
theorem pair :
    weight (family s hn).W (labels (family s hn)) = weight (hits d a) (w s) ∧
    PoolCoins.energy (family s hn).W (labels (family s hn)) =
      PoolCoins.energy (hits d a) (w s) := by
  constructor
  · unfold weight row common
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [eq s hn hi,eq s hn hj]
  · unfold PoolCoins.energy
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [eq s hn hi,eq s hn hj]

end BPSW.PoolSupply
end

/- Adapted from BPSW.PoolPrivate in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PoolSigns BPSW.PoolClass

namespace BPSW.PoolPrivate

set_option maxHeartbeats 650000 in
structure Base where
  I : Finset ℕ
  M : Finset ℕ
  B : Finset ℕ
  U : ℕ → Finset ℕ
  V : ℕ → Finset ℕ
  p : ℕ → ℝ
  ρ : ℝ
  pos : 0 < ρ
  nonempty : I.Nonempty
  hb : B ⊆ M
  hu : ∀ i ∈ I, U i ⊆ M
  hv : ∀ i ∈ I, V i ⊆ M
  hd : ∀ i ∈ I, Disjoint (V i) (U i)
  hp : ∀ r ∈ M, 0 ≤ p r ∧ p r ≤ 1
  hm : ∀ i ∈ I, ρ ≤ mass p (U i) (V i)

variable (b : Base) {r i j : ℕ}

set_option maxHeartbeats 650000 in
def key (i : ℕ) := b.M.sup id + 1 + i

set_option maxHeartbeats 650000 in
theorem fresh (i : ℕ) : key b i ∉ b.M := by
  intro h
  have hh : key b i ≤ b.M.sup id := Finset.le_sup (f := id) h
  unfold key at hh
  omega

set_option maxHeartbeats 650000 in
noncomputable def coin (r : ℕ) :=
  if r ∈ b.M then b.p r else
    let i := r - (b.M.sup id+1)
    b.ρ / mass b.p (b.U i) (b.V i)

set_option maxHeartbeats 650000 in
theorem old (hr : r ∈ b.M) : coin b r = b.p r := if_pos hr

set_option maxHeartbeats 650000 in
theorem own (i : ℕ) : coin b (key b i) = b.ρ / mass b.p (b.U i) (b.V i) := by
  rw [coin,if_neg (fresh b i)]
  simp [key]

set_option maxHeartbeats 650000 in
theorem same {A C : Finset ℕ} (ha : A ⊆ b.M) (hc : C ⊆ b.M) :
    mass (coin b) A C = mass b.p A C := by
  unfold mass
  congr 1
  · exact Finset.prod_congr rfl fun r hr => old b (ha hr)
  · exact Finset.prod_congr rfl fun r hr => congrArg (fun x => 1-x) (old b (hc hr))

set_option maxHeartbeats 650000 in
noncomputable def draw (b : Base) : Draw where
  I := b.I
  M := b.M ∪ b.I.image (key b)
  B := b.B
  U i := insert (key b i) (b.U i)
  V := b.V
  p := coin b
  ρ := b.ρ
  pos := b.pos
  nonempty := b.nonempty
  hb := b.hb.trans Finset.subset_union_left
  hu i hi := Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
    ((b.hu i hi).trans Finset.subset_union_left)
  hv i hi := (b.hv i hi).trans Finset.subset_union_left
  hd i hi := Finset.disjoint_insert_right.mpr
    ⟨Finset.notMem_mono (b.hv i hi) (fresh b i),b.hd i hi⟩
  hp := by
    intro r hr
    rcases Finset.mem_union.mp hr with h|h
    · rw [old b h]
      exact b.hp r h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have hpos := b.pos.trans_le (b.hm i hi)
    rw [own]
    exact ⟨div_nonneg b.pos.le hpos.le,(div_le_one hpos).mpr (b.hm i hi)⟩
  hm := by
    intro i hi
    have hh := b.pos.trans_le (b.hm i hi)
    change mass (coin b) (insert (key b i) (b.U i)) (b.V i) = b.ρ
    rw [mass,Finset.prod_insert (Finset.notMem_mono (b.hu i hi) (fresh b i)),mul_assoc]
    change coin b (key b i) * mass (coin b) (b.U i) (b.V i) = b.ρ
    rw [same b (b.hu i hi) (b.hv i hi),own,div_mul_cancel₀ _ hh.ne']

set_option maxHeartbeats 650000 in
theorem diag (hi : i ∈ b.I) : shared (draw b) i i = b.ρ := by
  rw [shared,Finset.inter_self,Finset.inter_self]
  exact (draw b).hm i hi

set_option maxHeartbeats 650000 in
theorem off (hi : i ∈ b.I) (hj : j ∈ b.I) (hij : i ≠ j) :
    shared (draw b) i j = mass b.p (b.U i ∩ b.U j) (b.V i ∩ b.V j) := by
  have he : (draw b).U i ∩ (draw b).U j = b.U i ∩ b.U j := by
    ext r
    change r ∈ insert (key b i) (b.U i) ∩ insert (key b j) (b.U j) ↔ _
    by_cases hr : r ∈ b.M
    · have h1 : r ≠ key b i := fun e => fresh b i (e ▸ hr)
      have h2 : r ≠ key b j := fun e => fresh b j (e ▸ hr)
      simp [h1,h2]
    have h1 := Finset.notMem_mono (b.hu i hi) hr
    have h2 := Finset.notMem_mono (b.hu j hj) hr
    have hk : key b i ≠ key b j := fun h => hij (Nat.add_left_cancel h)
    simp only [Finset.mem_inter,Finset.mem_insert,h1,h2,or_false,false_and]
    exact iff_false_intro fun h => hk (h.1.symm.trans h.2)
  rw [shared,he]
  exact same b (Finset.inter_subset_left.trans (b.hu i hi))
    (Finset.inter_subset_left.trans (b.hv i hi))

set_option maxHeartbeats 650000 in
theorem middle (i : ℕ) :
    (((draw b).B ∩ (draw b).U i).card:ℝ) + (∑ r ∈ (draw b).B, (draw b).p r) =
    ((b.B ∩ b.U i).card:ℝ) + ∑ r ∈ b.B, b.p r := by
  have he : (draw b).B ∩ (draw b).U i = b.B ∩ b.U i := by
    ext r
    change r ∈ b.B ∩ insert (key b i) (b.U i) ↔ _
    by_cases hr : r ∈ b.B
    · have hk : r ≠ key b i := fun e => fresh b i (e ▸ b.hb hr)
      simp [hk]
    simp [hr]
  rw [he]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun r hr => old b (b.hb hr))

end BPSW.PoolPrivate
end

/- Adapted from BPSW.PoolExpand in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PoolSigns BPSW.PoolClass BPSW.PoolPrivate

namespace BPSW.PoolExpand

variable (b : Base) {i j : ℕ}

set_option maxHeartbeats 600000 in
def labels (i : ℕ) := b.U i ∪ b.V i
set_option maxHeartbeats 600000 in
def agree (i j : ℕ) := (b.U i ∩ b.U j) ∪ (b.V i ∩ b.V j)
set_option maxHeartbeats 600000 in
noncomputable def fee (p : ℕ → ℝ) (r : ℕ) := (p r)⁻¹ - 1
set_option maxHeartbeats 600000 in
noncomputable def rate (p : ℕ → ℝ) (F : Finset ℕ) := ∏ r ∈ F, fee p r

set_option maxHeartbeats 600000 in
theorem sub (i j : ℕ) : agree b i j ⊆ labels b i :=
  Finset.union_subset_union Finset.inter_subset_left Finset.inter_subset_left

set_option maxHeartbeats 600000 in
theorem swap (i j : ℕ) : agree b i j = agree b j i := by
  unfold agree
  rw [Finset.inter_comm (b.U i),Finset.inter_comm (b.V i)]

set_option maxHeartbeats 600000 in
structure Fair (b : Base) : Prop where
  pos : ∀ r ∈ b.M, 0 < b.p r
  half : ∀ i ∈ b.I, ∀ r ∈ b.V i, 1-b.p r = b.p r

set_option maxHeartbeats 600000 in
theorem nonneg (h : Fair b) {F : Finset ℕ} (hF : F ⊆ b.M) : 0 ≤ rate b.p F := by
  refine Finset.prod_nonneg fun r hr => sub_nonneg.mpr ?_
  rw [← one_div]
  exact (one_le_div (h.pos r (hF hr))).mpr (b.hp r (hF hr)).2

set_option maxHeartbeats 600000 in
theorem expand (h : Fair b) (hi : i ∈ b.I) (hj : j ∈ b.I) (hne : i ≠ j) :
    (shared (draw b) i j)⁻¹ = ∑ F ∈ (agree b i j).powerset, rate b.p F := by
  have he : shared (draw b) i j = ∏ r ∈ agree b i j, b.p r := by
    have hd : Disjoint (b.U i ∩ b.U j) (b.V i ∩ b.V j) :=
      (b.hd i hi).symm.mono Finset.inter_subset_left Finset.inter_subset_left
    rw [off b hi hj hne,mass,agree,Finset.prod_union hd]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun r hr =>
      h.half i hi r (Finset.mem_inter.mp hr).1)
  rw [he,← Finset.prod_inv_distrib]
  calc
    _ = ∏ r ∈ agree b i j, (fee b.p r + 1) :=
      Finset.prod_congr rfl fun _ _ => (sub_add_cancel _ _).symm
    _ = _ := by simp only [Finset.prod_add,Finset.prod_const_one,mul_one,rate]

set_option maxHeartbeats 600000 in
def matchesAt (i : ℕ) (F : Finset ℕ) :=
  (b.I.erase i).filter fun j => F ⊆ agree b i j

set_option maxHeartbeats 600000 in
theorem row (h : Fair b) (hi : i ∈ b.I) (g : ℕ → ℝ) :
    (∑ j ∈ b.I, g j / shared (draw b) i j) = g i / b.ρ +
      ∑ F ∈ (labels b i).powerset, rate b.p F * ∑ j ∈ matchesAt b i F, g j := by
  rw [← Finset.add_sum_erase _ _ hi,diag b hi]
  congr 1
  simp only [matchesAt,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm (s := (labels b i).powerset)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : (labels b i).powerset.filter (fun F => F ⊆ agree b i j) =
      (agree b i j).powerset := by
    ext F
    simp only [Finset.mem_filter,Finset.mem_powerset]
    exact and_iff_right_of_imp fun hh => hh.trans (sub b i j)
  rw [div_eq_mul_inv,expand b h hi (Finset.mem_of_mem_erase hj)
    (Finset.mem_erase.mp hj).1.symm,mul_comm,Finset.sum_mul,← he,Finset.sum_filter]
  exact Finset.sum_congr rfl fun F _ => by by_cases hx : F ⊆ agree b i j <;> simp [hx]

end BPSW.PoolExpand
end

/- Adapted from BPSW.PoolProgression in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.PoolProgression

theorem count {I : Finset ℕ} {i X m : ℕ} (hm : 0 < m) (hi : i ≤ X)
    (h : ∀ j ∈ I, j ≠ i ∧ j ≤ X ∧ Nat.ModEq m j i) :
    I.card * m ≤ X := by
  have hiI : i ∉ I := fun hiI => (h i hiI).1 rfl
  have hAll (j : ℕ) (hj : j ∈ insert i I) : j ≤ X ∧ Nat.ModEq m j i := by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨hi,Nat.ModEq.refl _⟩
    · exact (h j hj).2
  have hCard : (insert i I).card ≤ (Finset.range (X/m+1)).card := by
    apply Finset.card_le_card_of_injOn (fun j => j/m)
    · intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hAll j hj).1))
    · intro j hj k hk he
      exact (Nat.modEq_iff_eq_of_div_eq he).mp ((hAll j hj).2.trans (hAll k hk).2.symm)
  rw [Finset.card_insert_of_notMem hiI, Finset.card_range] at hCard
  exact (Nat.le_div_iff_mul_le hm).mp (Nat.le_of_succ_le_succ hCard)

private theorem modEq_modulus {S : Finset ℕ} {i j : ℕ} (hp : Primes S)
    (h : ∀ r ∈ S, Nat.ModEq r j i) : Nat.ModEq (modulus S) j i := by
  induction S using Finset.induction_on with
  | empty => simpa [modulus] using (@Nat.modEq_one j i)
  | @insert p S hps ih =>
    have hp' : p.Prime := hp p (Finset.mem_insert_self _ _)
    have hS : Primes S := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (modulus S) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp' (hS q hq)).mpr (fun he => hps (he.symm ▸ hq))
    change Nat.ModEq (∏ q ∈ insert p S, q) j i
    rw [Finset.prod_insert hps]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨h p (Finset.mem_insert_self _ _), ih hS (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩

theorem crt {F H : Finset ℕ} {i j : ℕ} (hf : MasterCrt.Primes F) (hh : MasterCrt.Primes H)
    (hd : Disjoint F H) (h : ∀ r ∈ F ∪ H, Nat.ModEq r j i) :
    Nat.ModEq (MasterCrt.modulus F * MasterCrt.modulus H) j i := by
  have hUnion : Primes (F ∪ H) := fun p hp =>
    (Finset.mem_union.mp hp).elim (hf p) (hh p)
  have he : modulus (F ∪ H) = modulus F * modulus H := Finset.prod_union hd
  rw [← he]
  exact modEq_modulus hUnion h

end BPSW.PoolProgression
end

/- Adapted from BPSW.PoolResidue in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PoolExpand BPSW.PoolTrim

namespace BPSW.PoolResidue

variable {X i j : ℕ} {F H : Finset ℕ} {b : Base} {w : ℕ → Finset ℕ}

set_option maxHeartbeats 650000 in
structure Data (b : Base) (w : ℕ → Finset ℕ) (X : ℕ) : Prop where
  fair : Fair b
  cap : ∀ i ∈ b.I, i ≤ X
  prime : Primes b.M
  high : ∀ i ∈ b.I, Primes (w i)
  split : ∀ i ∈ b.I, Disjoint b.M (w i)
  localLow : ∀ i ∈ b.I, ∀ j ∈ b.I, ∀ r ∈ agree b i j, Nat.ModEq r j i
  localHigh : ∀ i ∈ b.I, ∀ j ∈ b.I, ∀ r ∈ w i ∩ w j, Nat.ModEq r j i

set_option maxHeartbeats 650000 in
def others (b : Base) (w : ℕ → Finset ℕ) (i : ℕ) (F H : Finset ℕ) :=
  (matchesAt b i F).filter fun j => H ⊆ w j

set_option maxHeartbeats 650000 in
theorem small (hi : i ∈ b.I) : labels b i ⊆ b.M :=
  Finset.union_subset (b.hu i hi) (b.hv i hi)

set_option maxHeartbeats 650000 in
theorem pos (h : Primes F) : 0 < modulus F :=
  Finset.prod_pos fun _ hr => (h _ hr).pos

variable (s : Data b w X)
include s

set_option maxHeartbeats 650000 in
theorem count (hi : i ∈ b.I) (hf : F ⊆ labels b i) (hh : H ⊆ w i) :
    (others b w i F H).card * (modulus F * modulus H) ≤ X := by
  have ha := hf.trans (small hi)
  have hp : Primes F := fun _ h => s.prime _ (ha h)
  have hq : Primes H := fun _ h => s.high i hi _ (hh h)
  refine PoolProgression.count (Nat.mul_pos (pos hp) (pos hq)) (s.cap i hi) ?_
  intro j hj
  obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hj
  obtain ⟨ht,hu⟩ := Finset.mem_filter.mp hl
  obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp ht
  refine ⟨hne,s.cap j hj',PoolProgression.crt hp hq ((s.split i hi).mono ha hh) ?_⟩
  intro r h
  rcases Finset.mem_union.mp h with h|h
  · exact s.localLow i hi j hj' r (hu h)
  exact s.localHigh i hi j hj' r (Finset.mem_inter.mpr ⟨hh h,hr h⟩)

set_option maxHeartbeats 650000 in
theorem price (hi : i ∈ b.I) (hf : F ⊆ labels b i) (hh : H ⊆ w i) :
    (others b w i F H).card * (modulus H:ℝ) ≤ (X:ℝ) / modulus F := by
  have hp := pos (F := F) (fun _ h => s.prime _ (small hi (hf h)))
  rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm (modulus H:ℝ)]
  exact_mod_cast count s hi hf hh

set_option maxHeartbeats 650000 in
theorem plain (hi : i ∈ b.I) (hf : F ⊆ labels b i) :
    ((matchesAt b i F).card:ℝ) ≤ (X:ℝ) / modulus F := by
  simpa [others,modulus] using price s hi hf (Finset.empty_subset _)

set_option maxHeartbeats 650000 in
theorem weighted (hi : i ∈ b.I) (hf : F ⊆ labels b i) :
    ∑ j ∈ matchesAt b i F, common w i j ≤
      (2:ℝ)^(w i).card * ((X:ℝ) / modulus F) := by
  let f (H : Finset ℕ) (j : ℕ) := if H ⊆ w j then (modulus H:ℝ) else 0
  calc
    _ ≤ ∑ j ∈ matchesAt b i F, ∑ H ∈ (w i).powerset, f H j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have he : common w i j = f (w i ∩ w j) j := by
        simp [common,f,Finset.inter_subset_right,modulus]
      rw [he]
      exact Finset.single_le_sum (f := fun H => f H j)
        (fun H _ => ite_nonneg (Nat.cast_nonneg _) le_rfl)
        (Finset.mem_powerset.mpr Finset.inter_subset_left)
    _ = ∑ H ∈ (w i).powerset, (others b w i F H).card * (modulus H:ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun H _ => ?_
      simp only [f,← Finset.sum_filter,others,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ _H ∈ (w i).powerset, (X:ℝ) / modulus F :=
      Finset.sum_le_sum fun _ h => price s hi hf (Finset.mem_powerset.mp h)
    _ = _ := by simp [Finset.sum_const]

end BPSW.PoolResidue
end

/- Adapted from BPSW.PoolWeighted in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PoolPrivate BPSW.PoolExpand BPSW.PoolClass BPSW.PoolResidue

namespace BPSW.PoolWeighted

variable {X i D R : ℕ} {b : Base} {w : ℕ → Finset ℕ} {H : ℝ}

set_option maxHeartbeats 650000 in
noncomputable def harmonic (b : Base) (i : ℕ) :=
  ∑ F ∈ (labels b i).powerset, rate b.p F / (modulus F:ℝ)

set_option maxHeartbeats 650000 in
theorem bound (s : Data b w X) (hi : i ∈ b.I) :
    (∑ j ∈ b.I, PoolTrim.common w i j / shared (draw b) i j) ≤
      modulus (w i) / b.ρ + (2:ℝ)^(w i).card * X * harmonic b i := by
  rw [row b s.fair hi]
  have he : PoolTrim.common w i i = (modulus (w i):ℝ) := by
    simp [PoolTrim.common,modulus]
  rw [he,harmonic,Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun F hF => ?_)
  have hf := Finset.mem_powerset.mp hF
  exact (mul_le_mul_of_nonneg_left (weighted s hi hf)
    (nonneg b s.fair (hf.trans (small hi)))).trans_eq (by ring)

set_option maxHeartbeats 650000 in
theorem price_bound (s : Data b w X) (hH : 0 ≤ H)
    (hc : ∀ i ∈ b.I, (w i).card ≤ D)
    (hr : ∀ i ∈ b.I, modulus (w i) ≤ R)
    (hh : ∀ i ∈ b.I, harmonic b i ≤ H) :
    cost (draw b) (PoolTrim.common w) ≤
      (b.I.card:ℝ) * ((R:ℝ)/b.ρ + (2:ℝ)^D * X * H) := by
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => (bound s hi).trans (add_le_add
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hr i hi)) b.pos.le) ?_)
  refine (mul_le_mul_of_nonneg_left (hh i hi) (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (hc i hi)) (Nat.cast_nonneg _)) hH

end BPSW.PoolWeighted
end

