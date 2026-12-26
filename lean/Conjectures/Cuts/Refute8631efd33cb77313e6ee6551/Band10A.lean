import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band09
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
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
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


/- Upstream section ShortMertensSharp. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ShortMertensSharp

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

end FiveCycle.ShortMertensSharp
end

/- Upstream section SieveMain. -/
section
open scoped BigOperators Classical
open Real FiveCycle.MasterCrt FiveCycle.SievePaid FiveCycle.SieveScreen
open FiveCycle.ShortPair FiveCycle.ShortTail FiveCycle.ShortLogMoment

namespace FiveCycle.SieveMain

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

end FiveCycle.SieveMain
end

/- Upstream section PrimeSift. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.ShortJoin FiveCycle.ShortPair FiveCycle.ShortSieve FiveCycle.ShortCount
open FiveCycle.PrimeModel FiveCycle.PrimeMask

namespace FiveCycle.PrimeSift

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

end FiveCycle.PrimeSift
end

/- Upstream section PrimeUpper. -/
section
open scoped BigOperators Classical
open FiveCycle.ShortPair FiveCycle.PrimeModel FiveCycle.PrimeMask FiveCycle.PrimeSift

namespace FiveCycle.PrimeUpper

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

end FiveCycle.PrimeUpper
end

/- Upstream section PrimeBand. -/
section
open scoped BigOperators Classical
open FiveCycle.PrimeSift

namespace FiveCycle.PrimeBand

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

end FiveCycle.PrimeBand
end

/- Upstream section PoolSigns. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterBernoulli FiveCycle.JointBernoulli

namespace FiveCycle.PoolSigns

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

end FiveCycle.PoolSigns
end

/- Upstream section PoolQuota. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterBernoulli FiveCycle.PoolSigns

namespace FiveCycle.PoolQuota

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

end FiveCycle.PoolQuota
end

/- Upstream section PoolClass. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterBernoulli FiveCycle.JointBernoulli FiveCycle.PoolSigns

namespace FiveCycle.PoolClass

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

end FiveCycle.PoolClass
end

/- Upstream section PoolScore. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PoolScore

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

end FiveCycle.PoolScore
end

/- Upstream section PoolTrim. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PoolTrim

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

end FiveCycle.PoolTrim
end

/- Upstream section PoolCosts. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PoolCosts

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

end FiveCycle.PoolCosts
end

/- Upstream section PoolBilinear. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PoolBilinear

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

end FiveCycle.PoolBilinear
end

/- Upstream section PoolHarmonic. -/
section
open scoped BigOperators

namespace FiveCycle.PoolHarmonic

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

end FiveCycle.PoolHarmonic
end

/- Upstream section PoolCoins. -/
section
open scoped BigOperators Classical
open FiveCycle.HitPool FiveCycle.PoolCosts

namespace FiveCycle.PoolCoins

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

end FiveCycle.PoolCoins
end

/- Upstream section PoolTransfer. -/
section
open scoped BigOperators Classical
open FiveCycle.HitPool FiveCycle.PoolCoins FiveCycle.PoolCosts FiveCycle.PoolTrim

namespace FiveCycle.PoolTransfer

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

end FiveCycle.PoolTransfer
end

/- Upstream section PoolSelect. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterBernoulli FiveCycle.JointBernoulli FiveCycle.PoolClass
open FiveCycle.PoolCoins FiveCycle.PoolTrim

namespace FiveCycle.PoolSelect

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

end FiveCycle.PoolSelect
end

/- Upstream section PoolPrefix. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt

namespace FiveCycle.PoolPrefix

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

end FiveCycle.PoolPrefix
end

/- Upstream section PaidSigns. -/
section
namespace FiveCycle.PaidSigns

set_option maxHeartbeats 600000 in
theorem target {a b : ℕ} (ha : Odd a) (hb : Odd b) (hc : a.Coprime b)
    (h5a : Nat.Coprime 5 a) (h5b : Nat.Coprime 5 b)
    (hx : 7*11*13 ∣ a) (hy : 3 ∣ b) :
    ∃ t : ℕ, NeighbourFullNeighbours.Residues t ∧ t^4 ≡ 1 [MOD 80*a*b] ∧
      t ≡ 1 [MOD 4*a] ∧ 2*b ∣ t+1 := by
  have hb1 : 1 ≤ b := by obtain ⟨k,hk⟩ := hb; omega
  have h2b : Nat.Coprime 2 b := hb.coprime_two_left
  have h80a : Nat.Coprime 80 a := (ha.coprime_two_left.pow_left 4).mul_left h5a
  have h80b : Nat.Coprime 80 b := (h2b.pow_left 4).mul_left h5b
  have hcop : (80*a).Coprime b := h80b.mul_left hc
  obtain ⟨u, hu, hua⟩ := Nat.chineseRemainder h80a 37 1
  obtain ⟨t, ht, htb⟩ := Nat.chineseRemainder hcop u (b-1)
  have ht80 := (ht.of_dvd (dvd_mul_right 80 a)).trans hu
  have hta := (ht.of_dvd (dvd_mul_left a 80)).trans hua
  have hB2 : (b-1)^2 ≡ 1 [MOD b] := by
    rw [Nat.modEq_iff_dvd]
    push_cast [Nat.cast_sub hb1]
    exact ⟨2-(b : ℤ), by ring⟩
  have ht4 : t^4 ≡ 1 [MOD 80*a*b] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    constructor
    · exact (Nat.modEq_and_modEq_iff_modEq_mul h80a).mp
        ⟨(ht80.pow 4).trans (by decide), by simpa only [one_pow] using hta.pow 4⟩
    · simpa only [← pow_mul, one_pow] using ((htb.pow 2).trans hB2).pow 2
  have ht16 : t % 16 = 5 := ht80.of_dvd (by decide : 16 ∣ 80)
  have ht5 : t % 5 = 2 := ht80.of_dvd (by decide : 5 ∣ 80)
  have ht4a : t ≡ 1 [MOD 4*a] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (show Nat.Coprime 4 a from ha.coprime_two_left.pow_left 2)).mp
      ⟨(ht80.of_dvd (by decide : 4 ∣ 80)).trans (by decide), hta⟩
  have hbDvd : b ∣ t+1 := by
    have hh := htb.add_right 1
    rw [Nat.sub_add_cancel hb1] at hh
    exact Nat.modEq_zero_iff_dvd.mp (hh.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have ht3 : t % 3 = 2 := by
    have hh := Nat.modEq_zero_iff_dvd.mpr (hy.trans hbDvd)
    change (t+1) % 3 = 0 % 3 at hh
    omega
  have htOne (p : ℕ) (hp : p ∣ 7*11*13) (hp1 : 1 < p) : t % p = 1 := by
    have hh := hta.of_dvd (hp.trans hx)
    change t % p = 1 % p at hh
    exact hh.trans (Nat.mod_eq_of_lt hp1)
  have hEven : 2 ∣ t+1 := by omega
  exact ⟨t, ⟨ht16, ht3, ht5, htOne 7 (by decide) (by decide),
    htOne 11 (by decide) (by decide), htOne 13 (by decide) (by decide)⟩,
    ht4, ht4a, h2b.mul_dvd_of_dvd_of_dvd hEven hbDvd⟩

end FiveCycle.PaidSigns
end

/- Upstream section PaidBlock. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt

namespace FiveCycle.PaidBlock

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

end FiveCycle.PaidBlock
end
