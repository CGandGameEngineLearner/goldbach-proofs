import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Explicit size estimates for the two moving ray windows

The parameter v bounds the fixed-radical ray contribution. Each auxiliary field
adjoins at most one additional prime up to exp(V/1024). The same estimate applies
to the root discriminant and to the product of ramified rational primes.
-/

open Real

namespace New

/-- The physical lower scale L already implies (T2) for every centre V above L.
Here y = log x and the fixed field constants have been absorbed into A. -/
theorem levelWindow_threshold {A y v L V : ℝ} (hA : 10^8 ≤ A) (hy : A^4 ≤ y)
    (hv : 0 ≤ v) (hbound : v ≤ 100 * A^3 * y) (hL : y^6 < L) (hV : L ≤ V) :
    2^20 * v^2 ≤ V := by
  have hA1 : 1 ≤ A := by linarith
  have ha4 : A ≤ A^4 := by nlinarith [pow_le_pow_right₀ hA1 (by decide : 1 ≤ 4)]
  have hy0 : 0 ≤ y := by linarith
  have hbig : (2:ℝ)^20 * 100^2 ≤ A^2 := by nlinarith [sq_nonneg (A - 10^8)]
  have hx : (2:ℝ)^20 * 100^2 * A^6 ≤ y^4 := calc
    _ ≤ A^2 * A^6 := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = (A^4)^2 := by ring
    _ ≤ y^2 := pow_le_pow_left₀ (by positivity) hy _
    _ ≤ y^4 := pow_le_pow_right₀ (by linarith) (by decide)
  calc
    _ ≤ 2^20 * (100 * A^3 * y)^2 := by gcongr
    _ = (2^20 * 100^2 * A^6) * y^2 := by ring
    _ ≤ y^4 * y^2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    _ = y^6 := by ring
    _ ≤ V := hL.le.trans hV

private lemma log_two_mul_le_window {V : ℝ} (hV : 2^20 ≤ V) :
    log (2 * V) ≤ V / 2^16 := by
  have hp : 0 < V / 2^20 := by linarith
  have hprod : 2 * V = (2 : ℝ)^21 * (V / 2^20) := by ring
  rw [hprod, log_mul (by norm_num) hp.ne', log_pow]
  linarith only [Real.log_two_lt_d9, log_le_sub_one_of_pos hp, hV]

/-- The audited T14 inequality, simultaneously valid for the two discriminant
quantities. n is the absolute degree of an individual counting field and d is the
log root discriminant or the log of its ramified-prime product. -/
theorem levelWindow_T14 {V v n d : ℝ} (hv : 1 ≤ v) (hV : 2^20 * v^2 ≤ V)
    (hn : 0 < n) (hd : 0 ≤ d) (hdeg : log n ≤ v + V/1024) (hdisc : d ≤ v + V/1024) :
    log (n * (1 + V + d)) < V/1000 := by
  have hV' : (2:ℝ)^20 ≤ V := by nlinarith [sq_nonneg (v - 1)]
  have hv' : v ≤ V / 2^20 := by nlinarith [mul_nonneg (by linarith : 0 ≤ v) (by linarith : 0 ≤ v-1)]
  have hp : 0 < 1 + V + d := by linarith
  have hlog := log_le_log hp (show 1 + V + d ≤ 2 * V by linarith)
  rw [log_mul hn.ne' hp.ne']
  linarith only [hdeg, hlog, log_two_mul_le_window hV', hv', hV']

/-- Apply T14 to an individual field H_q(μ_{jℓ}). The bound j ≤ T absorbs all
forced depths, and the additional prime ℓ is bounded separately. -/
theorem levelWindow_T14_of_field_bounds {V v n n₀ j T l d d₀ : ℝ}
    (hv : 1 ≤ v) (hV : 2^20 * v^2 ≤ V) (hn : 0 < n) (hn₀ : 0 < n₀)
    (hj : 0 < j) (hjT : j ≤ T) (hl : 0 < l) (hcut : log l ≤ V/1024)
    (hd : 0 ≤ d) (hdeg : n ≤ n₀ * j * l) (hdisc : d ≤ d₀ + log j + log l)
    (hbase : log n₀ + log T ≤ v) (hram : d₀ + log T ≤ v) :
    log (n * (1 + V + d)) < V/1000 := by
  have hj' := log_le_log hj hjT
  apply levelWindow_T14 hv hV hn hd
  · have h := log_le_log hn hdeg
    rw [log_mul (mul_pos hn₀ hj).ne' hl.ne', log_mul hn₀.ne' hj.ne'] at h
    linarith
  · linarith

/-- Applying T14 to the 63/64 smoothed estimate gives relative error e^(-V/72).
The coefficient 10^8 is retained explicitly. -/
theorem levelWindow_relative_error {V : ℝ} (hV : 2^20 ≤ V) :
    10^8 * exp ((1/1000 - 1/64) * V) ≤ exp (-V/72) := by
  have hlog10 : log 10 ≤ 9 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  rw [← exp_log (by norm_num : (0:ℝ) < 10^8), ← exp_add, exp_le_exp, log_pow]
  linarith

/-- The full T1 error (including the prime powers and ramified first powers)
is relatively small at T14. Here d and u are respectively the log root
discriminant and the log product of ramified primes. -/
theorem levelWindow_T1_relative {V n d u c S : ℝ} (hV : 2^20 ≤ V)
    (hn : 0 < n) (hd : 0 ≤ d) (hu : 0 ≤ u) (hc : 1/8 ≤ c)
    (hrd : log (n * (1+V+d)) < V/1000) (hram : log (n * (1+V+u)) < V/1000)
    (hT1 : |S - c*exp V/n| ≤ 10^7 * exp ((63/64)*V) * (1+d) +
      sqrt (2*exp V) * log (2*exp V) + u) :
    |S - c*exp V/n| ≤ (c*exp V/n) * exp (-V/72) := by
  have hp : 0 ≤ V := by linarith
  let Y := exp ((63/64)*V)
  let Z := exp (V/1000)
  have hY : 1 ≤ Y := one_le_exp (by positivity)
  have hrd' : n * (1+V+d) ≤ Z := ((log_lt_iff_lt_exp (by positivity)).mp hrd).le
  have hram' : n * (1+V+u) ≤ Z := ((log_lt_iff_lt_exp (by positivity)).mp hram).le
  have hmain : n*(1+d) ≤ Z := (mul_le_mul_of_nonneg_left (by linarith) hn.le).trans hrd'
  have hlog : log (2*exp V) ≤ 1+V+d := by
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]
    linarith only [log_two_lt_d9, hd]
  have hsqrt : sqrt (2*exp V) ≤ 2*Y := by
    rw [sqrt_mul (by norm_num), ← exp_half]
    exact mul_le_mul (by norm_num) (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by norm_num)
  have hpow : sqrt (2*exp V) * log (2*exp V) ≤ 2*Y*(1+V+d) :=
    mul_le_mul hsqrt hlog (log_nonneg (by linarith [one_le_exp hp])) (by positivity)
  have hu' : n*u ≤ Y*Z := calc
    _ ≤ n*(1+V+u) := mul_le_mul_of_nonneg_left (by linarith) hn.le
    _ ≤ Z := hram'
    _ ≤ Y*Z := le_mul_of_one_le_left (exp_pos _).le hY
  have he : n * |S - c*exp V/n| ≤ (10^7+3) * (Y*Z) := by
    nlinarith only [mul_le_mul_of_nonneg_left hT1 hn.le,
      mul_le_mul_of_nonneg_left hmain (exp_pos ((63/64)*V)).le,
      mul_le_mul_of_nonneg_left hpow hn.le,
      mul_le_mul_of_nonneg_left hrd' (exp_pos ((63/64)*V)).le, hu']
  have hYZ : Y*Z = exp ((1/1000-1/64)*V) * exp V := by
    dsimp [Y, Z]
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  rw [hYZ] at he
  have hsave := mul_le_mul_of_nonneg_right (levelWindow_relative_error hV) (exp_pos V).le
  have hnonneg := mul_pos (exp_pos ((1/1000-1/64)*V)) (exp_pos V)
  rw [div_mul_eq_mul_div, le_div_iff₀ hn]
  nlinarith only [he, hsave, hnonneg, mul_le_mul_of_nonneg_right hc
    (mul_pos (exp_pos V) (exp_pos (-V/72))).le]

/-- Adding the errors of at most 2^s exp(V/1024) individual fields and dividing
by a retained density of at least 2^(-s) costs at most e^(-V/80). -/
theorem levelWindow_aggregate_error {V v : ℝ} {s : ℕ} (hv : 1 ≤ v)
    (hs : (s : ℝ) ≤ v) (hV : 2^20 * v^2 ≤ V) :
    (4 : ℝ)^s * exp (V/1024) * exp (-V/72) ≤ exp (-V/80) := by
  have hv' : v ≤ V / 2^20 := by nlinarith [mul_nonneg (by linarith : 0 ≤ v) (by linarith : 0 ≤ v-1)]
  have hV' : (0:ℝ) ≤ V := by nlinarith [sq_nonneg v]
  have hlog : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  rw [← exp_log (by positivity : (0:ℝ) < 4^s), ← exp_add, ← exp_add, exp_le_exp, log_pow]
  have hh := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) s)
  linarith

/-- The same threshold also controls the two elementary tails of the pair sieve.
Here n₀ bounds the degree of the base ray field, and s counts the forced primes.
The first bound is the residual height of one prime. The second is the
conditional probability of sharing any large prime factor. -/
theorem levelWindow_tail_bounds {V v n₀ : ℝ} {s : ℕ}
    (hv : 1 ≤ v) (hV : 2^20 * v^2 ≤ V) (hn : 0 < n₀) (hs : s + log n₀ ≤ v) :
    (V + 1) / (exp (V/1024) - 1) ≤ 1 ∧
    (V + 1) / log (exp (V/1024)) *
      (2 * exp V / exp (V/1024) * ((V+1) / (exp V / (16 * 2^s * n₀)))) ≤ 1/32 := by
  have hV' : (2:ℝ)^20 ≤ V := by nlinarith [sq_nonneg (v - 1)]
  have hVp : 0 < V := by linarith
  have hv' : v ≤ V / 2^20 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ v) (by linarith : 0 ≤ v-1)]
  have hln := log_two_mul_le_window hV'
  have hcnt : (V+1) / (V/1024) ≤ 1025 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  constructor
  · apply (div_le_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity)))).mpr
    have hlo : log (V+2) ≤ V/1024 :=
      (log_le_log (by linarith) (show V+2 ≤ 2*V by linarith)).trans (by linarith)
    linarith [(log_le_iff_le_exp (by linarith : 0 < V+2)).mp hlo]
  · have hslog : log ((2:ℝ)^s * n₀) ≤ v := by
      rw [log_mul (by positivity) hn.ne', log_pow]
      have h := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith only [log_two_lt_d9])
        (Nat.cast_nonneg (α := ℝ) s)
      linarith
    have hh : log (V+1) ≤ V/2^16 :=
      (log_le_log (by linarith) (show V+1 ≤ 2*V by linarith)).trans hln
    have hconst : log (1025*32*32 : ℝ) ≤ 21 := by
      have h := log_le_log (by norm_num : (0:ℝ) < 1025*32*32)
        (by norm_num : (1025*32*32:ℝ) ≤ 2^21)
      rw [log_pow] at h
      norm_num at h ⊢
      linarith only [h, log_two_lt_d9]
    have hcomp : (1025*32*32:ℝ) * (2^s*n₀) * (V+1) ≤ exp (V/1024) := by
      apply (log_le_iff_le_exp (by positivity)).mp
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
      calc
        _ ≤ 21 + v + V/2^16 := add_le_add (add_le_add hconst hslog) hh
        _ ≤ V/1024 := by linarith only [hV', hv']
    rw [log_exp]
    refine (mul_le_mul_of_nonneg_right hcnt (by positivity)).trans ?_
    have hform : (1025:ℝ) * (2 * exp V / exp (V/1024) *
        ((V+1) / (exp V / (16 * 2^s * n₀)))) =
        ((1025*32:ℝ) * (2^s*n₀) * (V+1)) / exp (V/1024) := by field_simp; ring
    rw [hform, div_le_iff₀ (exp_pos _)]
    linarith only [hcomp]

end New
