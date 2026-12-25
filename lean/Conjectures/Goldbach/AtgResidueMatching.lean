import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace FifthAP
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

end FifthAP
end

noncomputable section
namespace FifthAP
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

end FifthAP
end

noncomputable section
namespace FifthAP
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

end FifthAP
end

noncomputable section
namespace FifthAP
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

end FifthAP
end

noncomputable section
namespace FifthAP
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

theorem matching_card {n q a : ℕ} {y : ℝ} (hc : Control y) (hn : (n:ℝ) = y^5)
    (hl : 200 ≤ Real.log y) (hm : 80*mertensOneBound ≤ Real.log y)
    (hq : 0 < q) (hqm : (q:ℝ) ≤ 25 * (Real.log y)^2) (ha : a < q) (hu : a.Coprime q) :
    (src n q a).card ≤ (semis n q a).card := by
  have hly : 0 < Real.log y := by linarith
  have hln : 200 ≤ Real.log n := by rw [log_n hn]; linarith
  have hφ := phi_pos hq
  have hx : 0 ≤ (n:ℝ) / q.totient := by positivity
  have h6 : 6 / Real.log y ≤ 1 / 20 := (div_le_iff₀ hly).mpr (by linarith)
  have h4 : 4*mertensOneBound / Real.log y ≤ 1 / 20 :=
    (div_le_iff₀ hly).mpr (by linarith)
  have hmass : 6/5 ≤ mass y (y^4) := by
    linarith only [log_four.1,h4,mass_lower hc.1]
  have hlower : (n:ℝ) / q.totient * (19/20) * (6/5) ≤
      (semis n q a).card * (Real.log n + 1) := by
    refine le_trans ?_ (semi_lower hc hn hq hqm ha hu)
    apply mul_le_mul _ hmass (by norm_num) (mul_nonneg hx (by linarith))
    exact mul_le_mul_of_nonneg_left (by linarith) hx
  have hupper : (src n q a).card * Real.log n ≤ (n:ℝ) / q.totient * (21/20) := by
    refine (src_card n q a).trans ?_
    have hu' := (abs_le.mp (prime_band hc hn hq hqm ha hu)).2
    linarith only [hu',mul_le_mul_of_nonneg_left h6 hx]
  have hmul := mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg (α := ℝ) (src n q a).card)
  have hh : ((src n q a).card:ℝ) * (Real.log n + 1) ≤
      (semis n q a).card * (Real.log n + 1) := by
    linarith only [hmul,hupper,hlower,hx]
  exact_mod_cast le_of_mul_le_mul_right hh (by linarith : 0 < Real.log n + 1)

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

theorem buckets_dominate :
    ∀ᶠ n : ℕ in atTop, ∀ q ∈ Icc 1 ⌊Real.log n ^ 2⌋₊, ∀ a < q,
      (src n q a).card ≤ (semis n q a).card := by
  have ht := Real.tendsto_log_atTop.comp root_tendsto
  filter_upwards [root_tendsto.eventually eventually_control, ht.eventually_ge_atTop 200,
    ht.eventually_ge_atTop (80*mertensOneBound)] with n hc hl hm q hq a ha
  obtain ⟨hq1,hqm⟩ := mem_Icc.mp hq
  have hn := fifthRoot_pow n
  have hqy : (q:ℝ) ≤ 25 * (Real.log (fifthRoot n))^2 := by
    have h := (Nat.le_floor_iff (sq_nonneg _)).mp hqm
    rw [log_n hn] at h
    linarith only [h]
  by_cases hu : a.Coprime q
  · exact matching_card hc hn hl hm hq1 hqy ha hu
  · rw [(nonunit_empty hc hn hq1 hqy hu).1,card_empty]
    exact Nat.zero_le _

end FifthAP
end

noncomputable section
namespace FifthAP
open Finset Filter

theorem extend_embedding {s t : Finset ℕ} (h : s.card ≤ t.card) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑s ∧ ∀ x ∈ s, f x ∈ t := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥s ≤ Fintype.card ↥t by simpa only [Fintype.card_coe] using h)
  let f (x : ℕ) := if hx : x ∈ s then (e ⟨x,hx⟩).val else 0
  have hval (x : ℕ) (hx : x ∈ s) : f x = (e ⟨x,hx⟩).val := dif_pos hx
  refine ⟨f,?_, fun x hx => by rw [hval x hx]; exact (e ⟨x,hx⟩).property⟩
  intro x hx y hy he
  rw [hval x hx,hval y hy] at he
  exact congrArg Subtype.val (e.injective (Subtype.ext he))

theorem assemble {n q : ℕ} (hq : 0 < q)
    (h : ∀ a < q, (src n q a).card ≤ (semis n q a).card) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑(primes n) ∧
      ∀ x ∈ primes n, f x ∈ semis n q (x % q) := by
  have hj (a : ℕ) : ∃ g : ℕ → ℕ, Set.InjOn g ↑(src n q a) ∧
      ∀ x ∈ src n q a, g x ∈ semis n q a := by
    apply extend_embedding
    by_cases ha : a < q
    · exact h a ha
    · have h0 : src n q a = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ha ?_
        rw [← (mem_filter.mp hx).2]
        exact Nat.mod_lt x hq
      simp [h0]
  choose g hgi hgm using hj
  let f (x : ℕ) := g (x % q) x
  have hmem (x : ℕ) (hx : x ∈ primes n) : f x ∈ semis n q (x % q) :=
    hgm _ x (mem_filter.mpr ⟨hx,rfl⟩)
  refine ⟨f,?_,hmem⟩
  intro x hx y hy he
  have hxy : x % q = y % q := by
    have hx' := (mem_filter.mp (hmem x hx)).2.1
    rw [he] at hx'
    exact hx'.symm.trans (mem_filter.mp (hmem y hy)).2.1
  unfold f at he
  rw [hxy] at he
  exact hgi (y % q) (mem_filter.mpr ⟨hx,hxy⟩) (mem_filter.mpr ⟨hy,rfl⟩) he

theorem marked {n q : ℕ} {f : ℕ → ℕ} (hi : Set.InjOn f ↑(primes n))
    (hm : ∀ x ∈ primes n, f x ∈ semis n q (x % q)) (a : ℕ) :
    (∑ x ∈ ((primes n).image f).filter (fun x => x % q = a),
      (-1:ℝ)^x.primeFactorsList.length) =
      -(∑ x ∈ src n q a, (-1:ℝ)^x.primeFactorsList.length) ∧
    (((primes n).image f).filter (fun x => x % q = a)).card = (src n q a).card := by
  have he : ((primes n).image f).filter (fun x => x % q = a) = (src n q a).image f := by
    rw [filter_image]
    congr 1
    apply filter_congr
    intro x hx
    rw [(mem_filter.mp (hm x hx)).2.1]
  have hi' : Set.InjOn f ↑(src n q a) :=
    hi.mono (fun _ hx => (mem_filter.mp hx).1)
  rw [he, card_image_of_injOn hi', sum_image hi', ← sum_neg_distrib]
  refine ⟨sum_congr rfl ?_,rfl⟩
  intro x hx
  have hp := (mem_filter.mp hx).1
  rw [(mem_filter.mp (hm x hp)).2.2.1, Nat.primeFactorsList_prime (mem_filter.mp hp).2]
  norm_num

end FifthAP

open FifthAP Filter in
theorem Conjectures.Goldbach.AtgResidueMatching : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let om (m : ℕ) := m.primeFactorsList.length
  let lam (m : ℕ) := (-1:ℝ)^om m
  let mark (q : ℕ) (s : Finset ℕ) (r : ℕ) :=
    ∑ x ∈ s.filter (fun x => x % q = r), lam x
  exact Ev fun n => ∀ q ∈ Finset.Icc 1 ⌊l n ^ 2⌋₊, ∃ f : ℕ → ℕ, let V := (Finset.Ioc n (2*n)).filter Nat.Prime; ∃ s ⊆ V, (V.card:ℝ) ≤ (s.card:ℝ) + n / l n ^ 2 ∧ Set.InjOn f ↑s ∧ (∀ r ∈ Finset.range q, mark q (s.image f) r = -mark q s r ∧ ((s.image f).filter (fun x => x % q = r)).card = (s.filter (fun x => x % q = r)).card) ∧ ∀ x ∈ s, f x ∈ Finset.Ioc n (2*n) ∧ f x % q = x % q ∧ om (f x) = 2 ∧ n < (f x).minFac^5) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp buckets_dominate
  refine ⟨max 40003 N, le_max_left _ _, ?_⟩
  intro n hn _ q hq
  obtain ⟨f,hi,hm⟩ := assemble (Finset.mem_Icc.mp hq).1
    (hN n ((le_max_right _ _).trans hn) q hq)
  refine ⟨f, primes n, Finset.Subset.refl _, le_add_of_nonneg_right (by positivity),
    hi, fun a _ => marked hi hm a, ?_⟩
  intro x hx
  exact Finset.mem_filter.mp (hm x hx)
end
