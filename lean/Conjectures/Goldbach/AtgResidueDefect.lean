import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace FifthDefect
open Finset Filter Real ArithmeticFunction

def pre (x : ℝ) (q a : ℕ) :=
  ((range (⌊x⌋₊ + 1)).filter fun p => p % q = a % q).filter Nat.Prime

def band (x : ℝ) (q a : ℕ) := pre (2*x) q a \ pre x q a

def weight (s : Finset ℕ) := ∑ p ∈ s, Real.log p

theorem mem_pre {x : ℝ} (hx : 0 ≤ x) {q a p : ℕ} :
    p ∈ pre x q a ↔ (p:ℝ) ≤ x ∧ p % q = a % q ∧ p.Prime := by
  simp only [pre, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hx, and_assoc]

theorem mem_band {x : ℝ} (hx : 0 ≤ x) {q a p : ℕ} :
    p ∈ band x q a ↔ x < (p:ℝ) ∧ (p:ℝ) ≤ 2*x ∧ p % q = a % q ∧ p.Prime := by
  rw [band, Finset.mem_sdiff, mem_pre (by positivity), mem_pre hx]
  grind

theorem log_small (K : ℝ) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, K * (Real.log x)^k ≤ √x := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k:ℝ)
    (show (0:ℝ) < 1 / 2 by norm_num)).const_mul_left K).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h] with x hx
  simp only [Real.rpow_natCast, one_mul, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hx
  exact (le_abs_self _).trans hx

theorem phi_pos {q : ℕ} (hq : 0 < q) : (0:ℝ) < q.totient := by
  exact_mod_cast Nat.totient_pos.mpr hq

theorem pre_diff (x : ℝ) (hx : 1 ≤ x) (q a : ℕ) :
    |weight (pre x q a) -
      ∑ p ∈ (range (⌊x⌋₊ + 1)).filter (fun p => p % q = a % q), vonMangoldt p|
    ≤ 2 * √x * Real.log x := by
  let s := (range (⌊x⌋₊ + 1)).filter (fun p => p % q = a % q)
  have he : weight (pre x q a) = ∑ p ∈ s.filter Nat.Prime, vonMangoldt p :=
    sum_congr rfl fun _ hp => (vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
  rw [he, ← sum_filter_add_sum_filter_not s Nat.Prime vonMangoldt,
    sub_add_cancel_left, abs_neg, abs_of_nonneg (sum_nonneg (fun _ _ => vonMangoldt_nonneg))]
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le hx)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  let t := (Ioc 0 ⌊x⌋₊).filter (fun p => ¬ Nat.Prime p)
  have ht : 0 ∉ t := by simp [t]
  have hz : (∑ p ∈ insert 0 t, vonMangoldt p) = ∑ p ∈ t, vonMangoldt p := by
    rw [sum_insert ht]; simp
  rw [← hz]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro p hp
  simp only [s, mem_filter, mem_range] at hp
  simp only [mem_insert, t, mem_filter, mem_Ioc]
  exact or_iff_not_imp_left.mpr fun h => ⟨⟨by omega, by omega⟩, hp.2⟩

theorem pre_estimate :
    ∀ᶠ x : ℝ in atTop, ∀ q a : ℕ, 0 < q → (q:ℝ) ≤ 100 * (Real.log x)^2 →
      a.Coprime q → |weight (pre x q a) - x / q.totient| ≤ x / q.totient / Real.log x := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  filter_upwards [eventually_ge_atTop (2:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    log_small 100 2, log_small ((9*C+3)*100) 5] with x hx hl hs hk q a hq hqx ha
  have h1 : 1 ≤ x := by linarith
  have h0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q:ℝ) := by linarith
  have hf : (⌊x⌋₊:ℝ) ≤ x := Nat.floor_le h0.le
  have hf2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; exact hx)
  have hf1 : (2:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hf2
  have hfp : (0:ℝ) < ⌊x⌋₊ := by linarith
  have hφ := phi_pos hq
  have hφ1 : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφx : (q.totient:ℝ) ≤ 100 * (Real.log x)^2 :=
    (Nat.cast_le.mpr (Nat.totient_le q)).trans hqx
  have hqle : (q:ℝ) ≤ x := (hqx.trans hs).trans (by
    nlinarith [Real.sq_sqrt h0.le, Real.sqrt_nonneg x])
  have hu : Real.log (2 * (q:ℝ) * ⌊x⌋₊) ≤ 3 * Real.log x := by
    have hle : 2 * (q:ℝ) * ⌊x⌋₊ ≤ x^3 := by
      rw [pow_succ, sq]
      gcongr
    have := Real.log_le_log (by positivity) hle
    simpa only [Real.log_pow, Nat.cast_ofNat] using this
  have hd : 0 ≤ Real.log (2 * (q:ℝ) * ⌊x⌋₊) := by
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hq1) (by linarith)
  have hpp : 2 * √x * Real.log x ≤ 2 * √x * (Real.log x)^2 := by
    gcongr; exact le_self_pow₀ hl (by decide)
  have hr : C * √(⌊x⌋₊:ℝ) * (Real.log (2 * (q:ℝ) * ⌊x⌋₊))^2 ≤
      C * √x * (3 * Real.log x)^2 := by gcongr
  have hfl : |(⌊x⌋₊:ℝ) / q.totient - x / q.totient| ≤ √x * (Real.log x)^2 := by
    rw [← sub_div, abs_div, abs_of_pos hφ, abs_of_nonpos (sub_nonpos.mpr hf)]
    refine (div_le_one hφ |>.mpr (by linarith [Nat.lt_floor_add_one x])).trans ?_
    exact one_le_mul_of_one_le_of_one_le (by simpa using Real.sqrt_le_sqrt h1)
      (one_le_pow₀ hl)
  refine le_trans (abs_sub_le _ ((⌊x⌋₊:ℝ) / q.totient) _) ?_
  refine le_trans (add_le_add (le_trans (abs_sub_le _ _ _) (add_le_add
    ((pre_diff x h1 q a).trans hpp) ((h q a ⌊x⌋₊ hq ha hf2).trans hr))) hfl) ?_
  rw [le_div_iff₀ hl0, le_div_iff₀ hφ]
  calc
    _ ≤ (2 * √x * (Real.log x)^2 + C * √x * (3 * Real.log x)^2 +
          √x * (Real.log x)^2) * Real.log x * (100 * (Real.log x)^2) := by gcongr
    _ = ((9*C+3)*100 * (Real.log x)^5) * √x := by ring
    _ ≤ √x * √x := mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _)
    _ = x := Real.mul_self_sqrt h0.le

end FifthDefect
end

noncomputable section
namespace FifthDefect
open Finset Filter Real AnalyticNumberTheory.PrimeDistribution

def outer (y z : ℝ) := Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊y⌋₊

theorem mem_outer {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) {p : ℕ} :
    p ∈ outer y z ↔ y < (p:ℝ) ∧ (p:ℝ) ≤ z ∧ p.Prime := by
  simp only [outer, Finset.mem_sdiff, Nat.mem_primesLE, Nat.le_floor_iff hy, Nat.le_floor_iff hz]
  grind

def mass (y z : ℝ) := ∑ p ∈ outer y z, (p:ℝ)⁻¹

theorem mass_approx {y z : ℝ} (hy : 2 ≤ y) (hyz : y ≤ z) :
    |mass y z - Real.log (Real.log z / Real.log y)| ≤ 4*mertensOneBound / Real.log y := by
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlz := Real.log_le_log hy0 hyz
  have hd : mass y z + (∑ p ∈ Nat.primesLE ⌊y⌋₊, (p:ℝ)⁻¹) =
      ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p:ℝ)⁻¹ :=
    Finset.sum_sdiff (Nat.primesLE_mono (Nat.floor_mono hyz))
  rw [Real.log_div (by linarith) hly.ne']
  have hB := mertensOneBound_pos
  have hz := (abs_mertens_two_sub_le (hy.trans hyz)).trans
    (div_le_div_of_nonneg_left (by positivity) hly hlz)
  have ht : 4*mertensOneBound / Real.log y =
      2*mertensOneBound / Real.log y + 2*mertensOneBound / Real.log y := by ring
  rw [ht, abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (abs_mertens_two_sub_le hy)
  obtain ⟨h₃,h₄⟩ := abs_le.mp hz
  constructor <;> linarith only [hd,h₁,h₂,h₃,h₄]

theorem log_four : 5/4 < Real.log 4 ∧ Real.log 4 < 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem fourth_ge {y : ℝ} (hy : 1 ≤ y) : y ≤ y^4 :=
  le_self_pow₀ hy (by decide)

theorem mass_lower {y : ℝ} (hy : 2 ≤ y) :
    Real.log 4 - 4*mertensOneBound / Real.log y ≤ mass y (y^4) := by
  have h := (abs_le.mp (mass_approx hy (fourth_ge (by linarith)))).1
  have hly := Real.log_pos (show 1 < y by linarith)
  rw [Real.log_pow, mul_div_cancel_right₀ _ hly.ne', Nat.cast_ofNat] at h
  linarith

end FifthDefect
end

noncomputable section
namespace FifthDefect
open Finset Filter Real

theorem phi_ge {q : ℕ} (hq : 0 < q) : (1:ℝ) ≤ q.totient := by
  exact_mod_cast Nat.totient_pos.mpr hq

theorem band_sub {x : ℝ} (hx : 0 ≤ x) (q a : ℕ) :
    weight (band x q a) = weight (pre (2*x) q a) - weight (pre x q a) := by
  apply eq_sub_of_add_eq
  refine Finset.sum_sdiff ?_
  intro p hp
  rw [mem_pre (by positivity)]
  rw [mem_pre hx] at hp
  exact ⟨by linarith [hp.1],hp.2⟩

def Control (y : ℝ) : Prop :=
  2 ≤ y ∧ 1 ≤ Real.log y ∧ 25 * (Real.log y)^2 < y ∧
    ∀ x : ℝ, y/2 ≤ x → ∀ q a : ℕ, 0 < q → (q:ℝ) ≤ 25 * (Real.log y)^2 →
      a.Coprime q → |weight (band x q a) - x / q.totient| ≤
        (x / q.totient) * (6 / Real.log y)

theorem eventually_control : ∀ᶠ y in atTop, Control y := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp pre_estimate
  filter_upwards [eventually_ge_atTop (4:ℝ), eventually_ge_atTop (2*b),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, log_small 25 2] with y hy hyb hl hs
  have hy0 : 0 < y := by linarith
  have hl0 : 0 < Real.log y := by linarith
  have hsmall : 25 * (Real.log y)^2 < y := by
    refine lt_of_le_of_lt hs ?_
    nlinarith [Real.sq_sqrt hy0.le, Real.sqrt_nonneg y]
  refine ⟨by linarith, hl, hsmall, ?_⟩
  intro x hx q a hq hqy ha
  have hx0 : 0 < x := by linarith
  have hφ := phi_pos hq
  have estimate (t : ℝ) (ht : y / 2 ≤ t) :
      |weight (pre t q a) - t / q.totient| ≤ (t / q.totient) * (2 / Real.log y) := by
    have ht1 : 1 < t := by linarith
    have hlt := Real.log_pos ht1
    have hlt' : Real.log y ≤ 2 * Real.log t := by
      have h' := Real.log_le_log hy0 (show y ≤ t^2 by nlinarith)
      rw [Real.log_pow, Nat.cast_ofNat] at h'
      exact h'
    have hqt : (q:ℝ) ≤ 100 * (Real.log t)^2 := by
      have he := pow_le_pow_left₀ hl0.le hlt' 2
      linarith
    refine (hb t (by linarith) q a hq hqt ha).trans ?_
    rw [div_eq_mul_one_div (t / (q.totient:ℝ))]
    exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hlt hl0).2 (by linarith)) (by positivity)
  rw [band_sub hx0.le]
  have h1 := abs_le.mp (estimate x hx)
  have h2 := abs_le.mp (estimate (2*x) (by linarith))
  rw [abs_le]
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

theorem inverse_residue {q a p : ℕ} (hq : 0 < q) (ha : a.Coprime q) (hp : p.Coprime q) :
    ∃ b : ℕ, b.Coprime q ∧ ∀ r : ℕ, r % q = b % q ↔ (p*r) % q = a % q := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let b := ((p : ZMod q)⁻¹ * (a : ZMod q)).val
  have hb : p*b ≡ a [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, show (b:ZMod q) = _ from ZMod.natCast_zmod_val _,
      ← mul_assoc, ZMod.coe_mul_inv_eq_one p hp, one_mul]
  have hc : (p*b).Coprime q := hb.gcd_eq.trans ha
  refine ⟨b, (Nat.coprime_mul_iff_left.mp hc).2, fun r => ⟨?_,?_⟩⟩
  · intro hr
    exact ((show r ≡ b [MOD q] from hr).mul_left p).trans hb
  · intro hr
    exact Nat.ModEq.cancel_left_of_coprime hp.symm
      ((show p*r ≡ a [MOD q] from hr).trans hb.symm)

end FifthDefect
end

noncomputable section
namespace FifthDefect
open Finset Real

def semis (n q a : ℕ) := (Ioc n (2*n)).filter fun x =>
  x % q = a ∧ x.primeFactorsList.length = 2 ∧ n < x.minFac^5

def primes (n : ℕ) := (Ioc n (2*n)).filter Nat.Prime
def src (n q a : ℕ) := (primes n).filter fun x => x % q = a

theorem src_eq {n q a : ℕ} (ha : a < q) : src n q a = band n q a := by
  ext p
  rw [mem_band (by positivity), Nat.mod_eq_of_lt ha]
  simp only [src, primes, mem_filter, mem_Ioc]
  norm_cast
  tauto

theorem semis_factors {n q a x : ℕ} (hx : x ∈ semis n q a) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ x = p*r := by
  obtain ⟨h1,_,h2,_⟩ := mem_filter.mp hx
  have hx0 : x ≠ 0 := by have := (mem_Ioc.mp h1).1; omega
  obtain ⟨p,r,he⟩ : ∃ p r : ℕ, x.primeFactorsList = [p,r] := by
    revert h2
    generalize x.primeFactorsList = l
    rcases l with _ | ⟨p,(_ | ⟨r,(_ | t)⟩)⟩ <;> simp
  have eq := Nat.prod_primeFactorsList hx0
  rw [he] at eq
  exact ⟨p,r,Nat.prime_of_mem_primeFactorsList (he.symm ▸ (by simp : p ∈ [p,r])),
    Nat.prime_of_mem_primeFactorsList (he.symm ▸ (by simp : r ∈ [p,r])),
    by simpa using eq.symm⟩

theorem semi_of_pair {n q a p r : ℕ} {y : ℝ} (hy : 0 ≤ y) (hn : (n:ℝ) = y^5)
    (hp : p.Prime) (hr : r.Prime) (hpy : y < p) (hry : y < r)
    (hlo : n < p*r) (hhi : p*r ≤ 2*n) (heq : p*r % q = a) :
    p*r ∈ semis n q a := by
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,heq,?_,?_⟩
  · rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hr.ne_zero).length_eq,
      Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hr]
    rfl
  · have hpp : 1 < p*r := one_lt_mul_of_lt_of_le hp.one_lt hr.one_lt.le
    have hm := Nat.minFac_prime hpp.ne'
    have hmin : y < ((p*r).minFac:ℝ) := by
      rcases hm.dvd_mul.mp (Nat.minFac_dvd (p*r)) with hd | hd
      · rwa [(Nat.prime_dvd_prime_iff_eq hm hp).mp hd]
      · rwa [(Nat.prime_dvd_prime_iff_eq hm hr).mp hd]
    have hpow := (pow_lt_pow_iff_left₀ hy (by positivity) (by decide : (5:ℕ) ≠ 0)).mpr hmin
    rw [← hn] at hpow
    exact_mod_cast hpow

def pairWeight (x : ℕ) := ∑ p ∈ x.primeFactors, Real.log (x / p : ℕ)
def rowWeight (s : Finset ℕ) (p : ℕ) :=
  ∑ x ∈ s.filter (fun x => p ∈ x.primeFactors), Real.log (x / p : ℕ)

theorem row_swap (s u : Finset ℕ) :
    (∑ p ∈ u, rowWeight s p) =
      ∑ x ∈ s, ∑ p ∈ x.primeFactors.filter (· ∈ u), Real.log (x / p : ℕ) := by
  unfold rowWeight
  refine Finset.sum_comm' ?_
  intro p x
  simp only [mem_filter]
  tauto

theorem row_le (s u : Finset ℕ) :
    (∑ p ∈ u, rowWeight s p) ≤ ∑ x ∈ s, pairWeight x := by
  rw [row_swap]
  exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun _ _ _ => Real.log_natCast_nonneg _)

theorem pairWeight_mul {p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    pairWeight (p*r) = Real.log (↑(p*r) : ℝ) - (if p = r then Real.log p else 0) := by
  rw [pairWeight, Nat.primeFactors_mul hp.ne_zero hr.ne_zero, hp.primeFactors, hr.primeFactors,
    Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hr.ne_zero)]
  by_cases he : p = r
  · subst r
    simp [Nat.mul_div_cancel_left _ hp.pos]
  · rw [if_neg he, singleton_union, sum_pair he, Nat.mul_div_cancel_left _ hp.pos,
      Nat.mul_div_cancel _ hr.pos]
    ring

theorem pairWeight_le {n q a x : ℕ} (hx : x ∈ semis n q a) :
    pairWeight x ≤ Real.log x := by
  obtain ⟨p,r,hp,hr,rfl⟩ := semis_factors hx
  rw [pairWeight_mul hp hr]
  apply sub_le_self
  split
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem row_card {n q a : ℕ} (hn : 0 < n) (u : Finset ℕ) :
    (∑ p ∈ u, rowWeight (semis n q a) p) ≤ (semis n q a).card * (Real.log n + 1) := by
  refine (row_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => (pairWeight_le hx).trans ?_
  obtain ⟨hxl,hxu⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  have hx0 : (0:ℝ) < x := by exact_mod_cast hn.trans hxl
  have h := Real.log_le_log hx0 (show (x:ℝ) ≤ 2 * n by exact_mod_cast hxu)
  rw [Real.log_mul (by norm_num) (by positivity)] at h
  linarith [Real.log_two_lt_d9]

theorem src_card (n q a : ℕ) :
    (src n q a).card * Real.log n ≤ weight (src n q a) := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  have hl := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  by_cases hn : n = 0
  · simp [hn, Real.log_natCast_nonneg]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hl.le)

end FifthDefect
end

noncomputable section
namespace FifthDefect
open Finset Filter Real AnalyticNumberTheory.PrimeDistribution

theorem log_n {n : ℕ} {y : ℝ} (hn : (n:ℝ) = y^5) :
    Real.log n = 5 * Real.log y := by rw [hn, Real.log_pow, Nat.cast_ofNat]

theorem fifth_le {y : ℝ} (hy : 1 ≤ y) : y ≤ y^5 := le_self_pow₀ hy (by decide)

theorem row_lower {n q a p : ℕ} {y : ℝ} (hc : Control y) (hn : (n:ℝ) = y^5)
    (hq : 0 < q) (hqm : (q:ℝ) ≤ 25 * (Real.log y)^2) (ha : a < q) (hu : a.Coprime q)
    (hp : p ∈ outer y (y^4)) :
    ((n:ℝ) / q.totient * (1 - 6 / Real.log y)) * (p:ℝ)⁻¹ ≤
      rowWeight (semis n q a) p := by
  obtain ⟨hy,hl,hsmall,hctrl⟩ := hc
  have hy0 : 0 < y := by linarith
  obtain ⟨hpy,hp4,hpr⟩ := (mem_outer hy0.le (by positivity)).mp hp
  have hp0 : (0:ℝ) < p := hy0.trans hpy
  have hqp : q < p := by exact_mod_cast (hqm.trans_lt hsmall).trans hpy
  have hcop : p.Coprime q := hpr.coprime_iff_not_dvd.mpr
    fun h => (not_le_of_gt hqp) (Nat.le_of_dvd hq h)
  obtain ⟨b,hb,hres⟩ := inverse_residue hq hu hcop
  have hyx : y ≤ (n:ℝ) / p := by
    rw [le_div_iff₀ hp0, hn, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hp4 hy0.le
  have h := (abs_le.mp (hctrl ((n:ℝ) / p) (by linarith) q b hq hqm hb)).1
  calc
    _ ≤ weight (band ((n:ℝ) / p) q b) := by
      simp only [div_eq_mul_inv] at h ⊢
      linarith only [h]
    _ ≤ rowWeight (semis n q a) p := by
      unfold weight rowWeight
      refine sum_le_sum_of_injOn (fun r => p*r) (fun _ _ _ _ he =>
        Nat.eq_of_mul_eq_mul_left hpr.pos he) ?_ ?_ (fun _ _ _ => Real.log_natCast_nonneg _)
      · intro x hx
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
        obtain ⟨hxr,hru,hb',hrp⟩ := (mem_band (by positivity)).mp hr
        have hnpr : n < p*r := by
          rw [div_lt_iff₀ hp0, mul_comm] at hxr
          exact_mod_cast hxr
        have hprn : p*r ≤ 2*n := by
          rw [← mul_div_assoc, le_div_iff₀ hp0, mul_comm (r:ℝ)] at hru
          exact_mod_cast hru
        have he := (hres r).mp hb'
        rw [Nat.mod_eq_of_lt ha] at he
        exact mem_filter.mpr ⟨semi_of_pair hy0.le hn hpr hrp hpy (hyx.trans_lt hxr)
          hnpr hprn he, Nat.mem_primeFactors.mpr
            ⟨hpr,dvd_mul_right p r,mul_ne_zero hpr.ne_zero hrp.ne_zero⟩⟩
      · intro r _
        simp [Nat.mul_div_cancel_left r hpr.pos]

theorem semi_lower {n q a : ℕ} {y : ℝ} (hc : Control y) (hn : (n:ℝ) = y^5)
    (hq : 0 < q) (hqm : (q:ℝ) ≤ 25 * (Real.log y)^2) (ha : a < q) (hu : a.Coprime q) :
    ((n:ℝ) / q.totient * (1 - 6 / Real.log y)) * mass y (y^4) ≤
      (semis n q a).card * (Real.log n + 1) := by
  have hn0 : 0 < n := by
    have hy : 0 < y := by linarith [hc.1]
    exact_mod_cast (show (0:ℝ) < n by rw [hn]; positivity)
  rw [mass,mul_sum]
  exact (sum_le_sum fun _ hp => row_lower hc hn hq hqm ha hu hp).trans (row_card hn0 _)

theorem prime_band {n q a : ℕ} {y : ℝ} (hc : Control y) (hn : (n:ℝ) = y^5)
    (hq : 0 < q) (hqm : (q:ℝ) ≤ 25 * (Real.log y)^2) (ha : a < q) (hu : a.Coprime q) :
    |weight (src n q a) - n / (q.totient:ℝ)| ≤ ((n:ℝ) / q.totient) * (6 / Real.log y) := by
  have hy := hc.1
  have hny := fifth_le (show 1 ≤ y by linarith)
  rw [src_eq ha]
  exact hc.2.2.2 n (by linarith) q a hq hqm hu

theorem nonunit_empty {n q a : ℕ} {y : ℝ} (hc : Control y) (hn : (n:ℝ) = y^5)
    (hq : 0 < q) (hqm : (q:ℝ) ≤ 25 * (Real.log y)^2) (hu : ¬a.Coprime q) :
    src n q a = ∅ ∧ semis n q a = ∅ := by
  have hqy := hqm.trans_lt hc.2.2.1
  have hy : 1 ≤ y := by linarith [hc.1]
  have hqn : q < n := by
    exact_mod_cast (show (q:ℝ) < n by rw [hn]; exact hqy.trans_le (fifth_le hy))
  have avoid (x : ℕ) (hx : x % q = a) (hmin : q < x.minFac) : False := by
    apply hu
    rw [← hx]
    exact (Nat.mod_modEq x q).gcd_eq.trans (Nat.coprime_of_lt_minFac hq.ne' hmin)
  constructor
  · apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    exact avoid x h2 (by rw [h4.minFac_eq]; exact hqn.trans (mem_Ioc.mp h3).1)
  · apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨_,he,_,hxr⟩ := mem_filter.mp hx
    have hr : (n:ℝ) < (x.minFac:ℝ)^5 := by exact_mod_cast hxr
    rw [hn, pow_lt_pow_iff_left₀ (by linarith) (by positivity) (by decide : (5:ℕ) ≠ 0)] at hr
    exact avoid x he (by exact_mod_cast hqy.trans hr)

def fifthRoot (n : ℕ) : ℝ := (n:ℝ) ^ ((↑(5:ℕ):ℝ)⁻¹)

theorem fifthRoot_pow (n : ℕ) : (n:ℝ) = (fifthRoot n)^5 :=
  (Real.rpow_inv_natCast_pow (by positivity) (by decide : (5:ℕ) ≠ 0)).symm

theorem root_tendsto : Tendsto fifthRoot atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (↑(5:ℕ):ℝ)⁻¹)).comp tendsto_natCast_atTop_atTop

end FifthDefect
end

noncomputable section
namespace FifthDefect
open Finset Filter Real AnalyticNumberTheory.PrimeDistribution

theorem mass_upper {y : ℝ} (hy : 2 ≤ y) :
    mass y (2*y^4) ≤ Real.log 4 + (4*mertensOneBound+1) / Real.log y := by
  have hy0 : 0 < y := by linarith
  have hly := Real.log_pos (show 1 < y by linarith)
  have hy4 : y ≤ 2*y^4 := by linarith [fourth_ge (show 1 ≤ y by linarith)]
  have h := (abs_le.mp (mass_approx hy hy4)).2
  have hl : Real.log (2*y^4) / Real.log y = 4 * (1 + Real.log 2 / (4 * Real.log y)) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
    field_simp
    ring
  have hl2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hx : 0 < 1 + Real.log 2 / (4 * Real.log y) := by positivity
  rw [hl, Real.log_mul (by norm_num) hx.ne'] at h
  have hstep : Real.log 2 / (4 * Real.log y) ≤ 1 / Real.log y := by
    field_simp
    linarith [Real.log_two_lt_d9]
  rw [add_div]
  linarith only [h,hstep,Real.log_le_sub_one_of_pos hx]

theorem semi_split {n q a x p : ℕ} {y : ℝ} (hy : 2 ≤ y) (hn : (n:ℝ) = y^5)
    (hx : x ∈ semis n q a) (hp : p ∈ x.primeFactors) :
    p ∈ outer y (2*y^4) ∧ (x / p).Prime ∧ p * (x / p) = x := by
  obtain ⟨hxr,_,_,hxm⟩ := mem_filter.mp hx
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hcp : (x / p).Prime := by
    obtain ⟨b,c,hb,hc,rfl⟩ := semis_factors hx
    rcases hpr.dvd_mul.mp hd with he | he
    · rw [(Nat.prime_dvd_prime_iff_eq hpr hb).mp he, Nat.mul_div_cancel_left _ hb.pos]
      exact hc
    · rw [(Nat.prime_dvd_prime_iff_eq hpr hc).mp he, Nat.mul_div_cancel _ hc.pos]
      exact hb
  have hy0 : 0 < y := by linarith
  have hl (r : ℕ) (hr : r.Prime) (hrd : r ∣ x) : y < (r:ℝ) := by
    have ht : (n:ℝ) < (r:ℝ)^5 := by
      exact_mod_cast (lt_of_lt_of_le hxm (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hr.two_le hrd) 5))
    rwa [hn,pow_lt_pow_iff_left₀ hy0.le (by positivity) (by decide : (5:ℕ) ≠ 0)] at ht
  have hcp' := Nat.mul_div_cancel' hd
  have hcy := hl _ hcp (dvd_of_mul_left_eq p hcp')
  refine ⟨(mem_outer hy0.le (by positivity)).mpr ⟨hl _ hpr hd,?_,hpr⟩,hcp,hcp'⟩
  apply le_of_mul_le_mul_right _ hy0
  calc
    _ ≤ (p:ℝ) * (↑(x / p) : ℝ) := mul_le_mul_of_nonneg_left hcy.le (by positivity)
    _ = x := by exact_mod_cast hcp'
    _ ≤ 2 * (n:ℝ) := by exact_mod_cast (mem_Ioc.mp hxr).2
    _ = _ := by rw [hn]; ring

theorem row_upper {n q a p : ℕ} {y : ℝ} (hc : Control y) (hn : (n:ℝ) = y^5)
    (hq : 0 < q) (hqm : (q:ℝ) ≤ 25 * (Real.log y)^2) (ha : a < q) (hu : a.Coprime q)
    (hp : p ∈ outer y (2*y^4)) :
    rowWeight (semis n q a) p ≤ ((n:ℝ) / q.totient * (1 + 6 / Real.log y)) * (p:ℝ)⁻¹ := by
  obtain ⟨hy,hl,hsmall,hctrl⟩ := hc
  have hy0 : 0 < y := by linarith
  obtain ⟨hpy,hp4,hpr⟩ := (mem_outer hy0.le (by positivity)).mp hp
  have hp0 : (0:ℝ) < p := hy0.trans hpy
  have hqp : q < p := by exact_mod_cast (hqm.trans_lt hsmall).trans hpy
  have hcop : p.Coprime q := hpr.coprime_iff_not_dvd.mpr
    fun h => (not_le_of_gt hqp) (Nat.le_of_dvd hq h)
  obtain ⟨b,hb,hres⟩ := inverse_residue hq hu hcop
  have hyx : y/2 ≤ (n:ℝ) / p := by
    rw [le_div_iff₀ hp0, hn]
    exact (mul_le_mul_of_nonneg_left hp4 (by positivity : 0 ≤ y/2)).trans (by ring_nf; exact le_rfl)
  have h := (abs_le.mp (hctrl ((n:ℝ) / p) hyx q b hq hqm hb)).2
  calc
    _ ≤ weight (band ((n:ℝ) / p) q b) := by
      unfold weight rowWeight
      refine sum_le_sum_of_injOn (fun x => x / p) ?_ ?_ (fun _ _ => le_rfl)
        (fun _ _ _ => Real.log_natCast_nonneg _)
      · intro x hx z hz he
        have hx' := (semi_split hy hn (mem_filter.mp hx).1 (mem_filter.mp hx).2).2.2
        have hz' := (semi_split hy hn (mem_filter.mp hz).1 (mem_filter.mp hz).2).2.2
        exact hx'.symm.trans ((congrArg (p * ·) he).trans hz')
      · intro r hr
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
        obtain ⟨hx',hp'⟩ := mem_filter.mp hx
        obtain ⟨_,hrp,hpe⟩ := semi_split hy hn hx' hp'
        obtain ⟨hi,he,_⟩ := mem_filter.mp hx'
        have hxmul : (↑(x / p) : ℝ) * p = x := by
          rw [mul_comm]; exact_mod_cast hpe
        refine (mem_band (by positivity)).mpr ⟨?_,?_,(hres _).mpr ?_,hrp⟩
        · rw [div_lt_iff₀ hp0,hxmul]
          exact_mod_cast (mem_Ioc.mp hi).1
        · rw [← mul_div_assoc,le_div_iff₀ hp0,hxmul]
          exact_mod_cast (mem_Ioc.mp hi).2
        · rw [hpe,he,Nat.mod_eq_of_lt ha]
    _ ≤ _ := by
      simp only [div_eq_mul_inv] at h ⊢
      linarith only [h]

theorem semi_weight_upper {n q a : ℕ} {y : ℝ} (hc : Control y) (hn : (n:ℝ) = y^5)
    (hq : 0 < q) (hqm : (q:ℝ) ≤ 25 * (Real.log y)^2) (ha : a < q) (hu : a.Coprime q) :
    (∑ x ∈ semis n q a, pairWeight x) ≤
      ((n:ℝ) / q.totient * (1 + 6 / Real.log y)) * mass y (2*y^4) := by
  rw [mass,mul_sum]
  refine le_trans ?_ (sum_le_sum fun _ hp => row_upper hc hn hq hqm ha hu hp)
  rw [row_swap]
  apply le_of_eq
  refine sum_congr rfl fun x hx => ?_
  rw [Finset.filter_true_of_mem (fun p hp => (semi_split hc.1 hn hx hp).1)]
  rfl

end FifthDefect
end

noncomputable section
namespace FifthDefect
open Finset Filter Real AnalyticNumberTheory.PrimeDistribution

def loss (x : ℕ) := Real.log x - pairWeight x

theorem loss_sq {p : ℕ} (hp : p.Prime) : loss (p*p) = Real.log p := by
  rw [loss,pairWeight_mul hp hp]
  simp

theorem total_loss {n q a : ℕ} {y : ℝ} (hy : 2 ≤ y) (hn : (n:ℝ) = y^5) :
    (∑ x ∈ semis n q a, loss x) ≤ 2*y^3 := by
  have hy0 : 0 < y := by linarith
  let s := Nat.primesLE ⌊y^3⌋₊
  let t := s.image fun p => p*p
  have ht (x : ℕ) (hx : x ∈ semis n q a) (hl : loss x ≠ 0) : x ∈ t := by
    obtain ⟨p,r,hp,hr,rfl⟩ := semis_factors hx
    by_cases h : p = r
    · subst r
      have hpr : (p:ℝ)^2 ≤ (y^3)^2 := by
        calc
          _ ≤ 2*(n:ℝ) := by
            rw [sq]
            exact_mod_cast (mem_Ioc.mp (mem_filter.mp hx).1).2
          _ = 2*y^5 := by rw [hn]
          _ ≤ y*y^5 := by gcongr
          _ = _ := by ring
      have hp3 := (pow_le_pow_iff_left₀ (by positivity) (by positivity)
        (by decide : (2:ℕ) ≠ 0)).mp hpr
      exact mem_image.mpr ⟨p,Nat.mem_primesLE.mpr ⟨Nat.le_floor hp3,hp⟩,rfl⟩
    · rw [loss,pairWeight_mul hp hr,ite_eq_right h,sub_zero,sub_self] at hl
      exact (hl rfl).elim
  have htn (x : ℕ) (hx : x ∈ t) : 0 ≤ loss x := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    rw [loss_sq (Nat.mem_primesLE.mp hp).2]
    exact Real.log_natCast_nonneg _
  rw [← sum_filter_of_ne ht]
  calc
    _ ≤ ∑ x ∈ t, loss x := sum_le_sum_of_subset_of_nonneg
      (fun _ hx => (mem_filter.mp hx).2) (fun x hx _ => htn x hx)
    _ = Chebyshev.theta (y^3) := by
      have hinj : Set.InjOn (fun p : ℕ => p*p) ↑s := by
        intro p _ r _ he
        change p*p = r*r at he
        nlinarith
      rw [Chebyshev.theta_eq_sum_primesLE,show t = s.image (fun p => p*p) from rfl,sum_image hinj]
      exact sum_congr rfl fun p hp => loss_sq (Nat.mem_primesLE.mp hp).2
    _ ≤ _ := (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
      (mul_le_mul_of_nonneg_right log_four.2.le (by positivity))

theorem absorb_loss {n q : ℕ} {y : ℝ} (hc : Control y) (hn : (n:ℝ) = y^5)
    (hq : 0 < q) (hqm : (q:ℝ) ≤ 25 * (Real.log y)^2) :
    2*y^3 ≤ (n:ℝ) / q.totient / Real.log y := by
  have hy0 : 0 < y := by linarith [hc.1]
  have hl := hc.2.1
  have hl0 : 0 < Real.log y := by linarith
  have hq' : (q.totient:ℝ) ≤ y :=
    (Nat.cast_le.mpr (Nat.totient_le q)).trans (hqm.trans hc.2.2.1.le)
  have hl' : 2*Real.log y ≤ y := by nlinarith [hc.2.2.1]
  rw [le_div_iff₀ hl0,le_div_iff₀ (phi_pos hq),hn]
  calc
    _ = y^3 * (2*Real.log y) * (q.totient:ℝ) := by ring
    _ ≤ y^3 * y * y := by gcongr
    _ = y^5 := by ring

theorem semi_upper {n q a : ℕ} {y : ℝ} (hc : Control y) (hn : (n:ℝ) = y^5)
    (hq : 0 < q) (hqm : (q:ℝ) ≤ 25 * (Real.log y)^2) (ha : a < q) (hu : a.Coprime q) :
    (semis n q a).card * Real.log n ≤
      ((n:ℝ) / q.totient * (1 + 6 / Real.log y)) * mass y (2*y^4) +
      (n:ℝ) / q.totient / Real.log y := by
  have hy0 : 0 < y := by linarith [hc.1]
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  refine le_trans ?_ (add_le_add (semi_weight_upper hc hn hq hqm ha hu)
    ((total_loss (q := q) (a := a) hc.1 hn).trans (absorb_loss hc hn hq hqm)))
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  rw [loss,add_sub_cancel]
  exact Real.log_le_log hn0 (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hx).1).1.le)

end FifthDefect
end

noncomputable section
namespace FifthDefect
open Finset Filter Real AnalyticNumberTheory.PrimeDistribution

theorem prime_lower {n q a : ℕ} {y : ℝ} (hc : Control y) (hn : (n:ℝ) = y^5)
    (hq : 0 < q) (hqm : (q:ℝ) ≤ 25 * (Real.log y)^2) (ha : a < q) (hu : a.Coprime q) :
    (n:ℝ) / q.totient * (1 - 6 / Real.log y) ≤
      (src n q a).card * (Real.log n + 1) := by
  have hy0 : 0 < y := by linarith [hc.1]
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have h := (abs_le.mp (prime_band hc hn hq hqm ha hu)).1
  refine le_trans (b := weight (src n q a)) (by linarith only [h]) ?_
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  have hmem := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hx).1).1
  have hx0 : (0:ℝ) < x := hn0.trans (by exact_mod_cast hmem.1)
  have hh := Real.log_le_log hx0 (show (x:ℝ) ≤ 2 * n by exact_mod_cast hmem.2)
  rw [Real.log_mul (by norm_num) hn0.ne'] at hh
  linarith [Real.log_two_lt_d9]

def errorK := 4*mertensOneBound+30

theorem K_pos : 30 ≤ errorK := by unfold errorK; linarith [mertensOneBound_pos]

theorem semi_sandwich {n q a : ℕ} {y : ℝ} (hc : Control y) (hn : (n:ℝ) = y^5)
    (hq : 0 < q) (hqm : (q:ℝ) ≤ 25 * (Real.log y)^2) (ha : a < q) (hu : a.Coprime q)
    (ht : errorK ≤ Real.log y) :
    let A := (n:ℝ)/q.totient
    let e := (Real.log y)⁻¹
    let S := ((semis n q a).card:ℝ)
    A * (Real.log 4 - errorK*e) ≤ S * (Real.log n + 1) ∧
      S * Real.log n ≤ A * (Real.log 4 + errorK*e) := by
  have hly : 0 < Real.log y := by linarith [K_pos]
  have h6 : 0 ≤ 1 - 6 / Real.log y := sub_nonneg.mpr ((div_le_one hly).mpr (by linarith [K_pos]))
  have hM : 0 ≤ 4*mertensOneBound / Real.log y := by
    have := mertensOneBound_pos; positivity
  have hM' : (4*mertensOneBound+1) / Real.log y ≤ 1 :=
    (div_le_one hly).mpr (by unfold errorK at ht; linarith)
  have h3 : mass y (2*y^4) ≤ 3 := by linarith [mass_upper hc.1,log_four.2]
  have h6' : 0 ≤ 6 / Real.log y := by positivity
  dsimp only
  constructor
  · refine le_trans ?_ (semi_lower hc hn hq hqm ha hu)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_lower hc.1) h6)
    have h := mul_le_mul_of_nonneg_left
      (show Real.log 4 - 4*mertensOneBound / Real.log y ≤ 2 by linarith [log_four.2]) h6'
    have hi := inv_nonneg.mpr hly.le
    unfold errorK
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h,hi]
  · refine (semi_upper hc hn hq hqm ha hu).trans ?_
    rw [mul_assoc,div_eq_mul_inv ((n:ℝ)/q.totient),← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := mul_le_mul_of_nonneg_left h3 h6'
    have hh := mass_upper hc.1
    have hi := inv_nonneg.mpr hly.le
    unfold errorK
    simp only [div_eq_mul_inv] at h hh ⊢
    linarith only [h,hh,hi]

theorem count_error {A c K t s : ℝ} (hA : 0 ≤ A) (hc : c ≤ 2) (ht : 0 < t)
    (hk : K ≤ t)
    (hl : A * (c - K*t⁻¹) ≤ s * (5*t+1)) (hu : s * (5*t) ≤ A * (c + K*t⁻¹)) :
    |s * (5*t) - A * c| ≤ A * ((K+1)*t⁻¹) := by
  have hik : K*t⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one ht).mpr hk
  have hs : s ≤ A*t⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ ht]
    linarith only [hu,hA,mul_le_mul_of_nonneg_left (show c + K*t⁻¹ ≤ 3 by linarith) hA]
  have hpos : 0 ≤ A * t⁻¹ := by positivity
  rw [abs_le]
  constructor <;> linarith only [hl,hu,hs,hpos]

theorem error_one {n q a : ℕ} {y : ℝ} (hc : Control y) (hn : (n:ℝ) = y^5)
    (hq : 0 < q) (hqm : (q:ℝ) ≤ 25 * (Real.log y)^2) (ha : a < q) (hu : a.Coprime q)
    (ht : errorK ≤ Real.log y) :
    |((src n q a).card:ℝ) * Real.log n - (n:ℝ) / q.totient| ≤
      (n:ℝ) / q.totient * (7 * (Real.log y)⁻¹) := by
  have hl := prime_lower hc hn hq hqm ha hu
  have hu' := (abs_le.mp (prime_band hc hn hq hqm ha hu)).2
  have h' : (src n q a).card * Real.log n ≤ (n:ℝ) / q.totient * (1 + 6 / Real.log y) := by
    linarith only [src_card n q a,hu']
  rw [log_n hn] at hl h' ⊢
  rw [div_eq_mul_inv (6:ℝ)] at hl h'
  have hh := count_error (by positivity) (by norm_num) (by linarith [K_pos])
    (by linarith [K_pos]) hl h'
  norm_num at hh
  exact hh

theorem error_two {n q a : ℕ} {y : ℝ} (hc : Control y) (hn : (n:ℝ) = y^5)
    (hq : 0 < q) (hqm : (q:ℝ) ≤ 25 * (Real.log y)^2) (ha : a < q) (hu : a.Coprime q)
    (ht : errorK ≤ Real.log y) :
    |((semis n q a).card:ℝ) * Real.log n - (n:ℝ) / q.totient * Real.log 4| ≤
      (n:ℝ) / q.totient * ((errorK+1) * (Real.log y)⁻¹) := by
  obtain ⟨hl,hu'⟩ := semi_sandwich hc hn hq hqm ha hu ht
  rw [log_n hn] at hl hu' ⊢
  exact count_error (by positivity) log_four.2.le (by linarith [K_pos]) ht hl hu'

theorem normalize {P S A L T : ℝ} (hL : 0 < L)
    (hp : |P*L - A| ≤ A * (7 * T⁻¹))
    (hs : |S*L - A*Real.log 4| ≤ A * ((errorK+1) * T⁻¹)) :
    |P - S / Real.log 4| * L ≤ A * ((errorK+8)*T⁻¹) := by
  have h4 : 1 ≤ Real.log 4 := by linarith [log_four.1]
  have h40 : 0 < Real.log 4 := by linarith
  have he : (P - S / Real.log 4) * L =
      (P * L - A) - (S * L - A * Real.log 4) / Real.log 4 := by field_simp; ring
  rw [← abs_of_pos hL, ← abs_mul,he]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_pos h40]
  have h' := (div_le_self (abs_nonneg (S * L - A * Real.log 4)) h4).trans hs
  linarith only [hp,h']

end FifthDefect
end

noncomputable section
namespace FifthDefect
open Finset Filter Real

theorem one_bucket (n q a : ℕ) :
    ((Ioc n (2*n)).filter fun x =>
      x % q = a ∧ x.primeFactorsList.length = 1 ∧ n < x.minFac^5) = src n q a := by
  ext x
  simp only [src, primes, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨hl,hh⟩,he,ho,_⟩
    obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp ho
    have hxp := Nat.prod_primeFactorsList (show x ≠ 0 by omega)
    rw [hp] at hxp
    have hpx : p = x := by simpa using hxp
    exact ⟨⟨⟨hl,hh⟩,Nat.prime_of_mem_primeFactorsList (n := x) (by rw [hp]; simp [hpx])⟩,he⟩
  · rintro ⟨⟨⟨hl,hh⟩,hp⟩,he⟩
    rw [Nat.primeFactorsList_prime hp,hp.minFac_eq]
    exact ⟨⟨hl,hh⟩,he,rfl,hl.trans_le (le_self_pow₀ hp.one_lt.le (by decide))⟩

def gap (n q a : ℕ) :=
  |((src n q a).card:ℝ) - (semis n q a).card / Real.log 4|

theorem sum_gap {n q : ℕ} {y : ℝ} (hc : Control y) (hn : (n:ℝ) = y^5)
    (hq : 0 < q) (hqm : (q:ℝ) ≤ 25 * (Real.log y)^2) (ht : errorK ≤ Real.log y) :
    (∑ a ∈ range q, gap n q a) * Real.log n ≤
      (n:ℝ) * ((errorK+8) * (Real.log y)⁻¹) := by
  have hl : 0 < Real.log n := by rw [log_n hn]; linarith [K_pos]
  have hnon (a : ℕ) (_ha : a ∈ range q) (hne : gap n q a ≠ 0) : q.Coprime a := by
    by_contra h
    obtain ⟨h1,h2⟩ := nonunit_empty hc hn hq hqm (mt Nat.Coprime.symm h)
    simp [gap,h1,h2] at hne
  rw [← sum_filter_of_ne hnon,sum_mul]
  calc
    _ ≤ ∑ _a ∈ (range q).filter (Nat.Coprime q),
        (n:ℝ) / q.totient * ((errorK+8)*(Real.log y)⁻¹) := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨hra,hu⟩ := mem_filter.mp ha
      exact normalize hl (error_one hc hn hq hqm (mem_range.mp hra) hu.symm ht)
        (error_two hc hn hq hqm (mem_range.mp hra) hu.symm ht)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, ← Nat.totient_eq_card_coprime, ← mul_assoc,
        mul_div_cancel₀ _ (phi_pos hq).ne']

theorem final_budget {n q : ℕ} {y : ℝ} (hc : Control y) (hn : (n:ℝ) = y^5)
    (hq : 0 < q) (hqm : (q:ℝ) ≤ 25 * (Real.log y)^2) (ht : errorK ≤ Real.log y)
    (hb : (5*(errorK+8))^2 ≤ Real.log n) :
    (∑ a ∈ range q, gap n q a) ≤ n / Real.log n ^ ((3:ℝ)/2) := by
  have hl : 0 < Real.log n := by rw [log_n hn]; linarith [K_pos]
  have hy : 0 < Real.log y := by linarith [K_pos]
  have hs := Real.le_sqrt_of_sq_le hb
  have he : (errorK+8) * (Real.log y)⁻¹ * √(Real.log n) ≤ 1 := by
    rw [← div_eq_mul_inv,div_mul_eq_mul_div,div_le_one hy]
    have h := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (Real.log n))
    rw [Real.mul_self_sqrt hl.le] at h
    linarith only [h, log_n hn]
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hl, Real.rpow_one,
    ← Real.sqrt_eq_rpow, le_div_iff₀ (by positivity), ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (sum_gap hc hn hq hqm ht) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) he

theorem defect_estimate :
    ∀ᶠ n : ℕ in atTop, ∀ q ∈ Icc 1 ⌊Real.log n ^ 2⌋₊,
      (∑ a ∈ range q, gap n q a) ≤ n / Real.log n ^ ((3:ℝ)/2) := by
  have ht := Real.tendsto_log_atTop.comp root_tendsto
  have hl := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [root_tendsto.eventually eventually_control, ht.eventually_ge_atTop errorK,
    hl.eventually_ge_atTop ((5*(errorK+8))^2)] with n hc ht' hl' q hq
  obtain ⟨hq1,hqm⟩ := mem_Icc.mp hq
  have hn := fifthRoot_pow n
  have hqy : (q:ℝ) ≤ 25 * (Real.log (fifthRoot n))^2 := by
    have h := (Nat.le_floor_iff (sq_nonneg _)).mp hqm
    rw [log_n hn] at h
    linarith only [h]
  exact final_budget hc hn hq1 hqy ht' hl'

end FifthDefect

open FifthDefect Filter in
theorem Conjectures.Goldbach.AtgResidueDefect : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let om (m : ℕ) := m.primeFactorsList.length
  let bucket (n q r j : ℕ) := ((Finset.Ioc n (2*n)).filter fun x =>
    x % q = r ∧ om x = j ∧ n < x.minFac^5).card
  let defect (n q : ℕ) := ∑ r ∈ Finset.range q,
    |(bucket n q r 1:ℝ) - (bucket n q r 2:ℝ)/Real.log 4|
  exact Ev fun n => ∀ q ∈ Finset.Icc 1 ⌊l n ^ 2⌋₊, defect n q ≤ n / l n ^ ((3:ℝ)/2)) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp defect_estimate
  refine ⟨max 40003 N, le_max_left _ _, ?_⟩
  intro n hn _ q hq
  have h := hN n ((le_max_right _ _).trans hn) q hq
  simp only [one_bucket]
  exact h
end
