import Mathlib

/-!
# Sub-Power Dyadic-Shell Full-Band Trace and Dirichlet Farey Covering

Reusable, pure-Mathlib (zero community dependencies) circle-method toolkit formalizing:

1. **Elementary Arithmetic, Totient, and Log Bounds**:
   * `div_totient_le`: `q / φ(q) ≤ Nat.log 2 q + 1` for all `1 ≤ q`.
   * `natLog_two_le_two_mul_log`: `Nat.log 2 n ≤ 2 * log n` for all `1 ≤ n`.
   * `nat_log2_add_one_le_rpow`: `Nat.log 2 q + 1 ≤ (1 + 2 / α) * q ^ α` for all `1 ≤ q`, `0 < α`.

2. **Sub-Power Scale Cutoffs and Farey Bandwidth `deltaQ`**:
   * For `ε > 0`, sets `eta ε = min (ε / 4) (1 / 16)`, `cutM η N = ⌊η log₂ N⌋₊`,
     `cutQ η N = 2 ^ cutM η N`, `cutL η N = 2 * cutM η N`,
     `lowR ε N = 2 ^ (cutM (eta ε) N / 2)`, `bandH ε N = (cutQ (eta ε) N) ^ 2`, and
     `deltaQ H q = 1 / (q * √H) + 1 / (2 * H)`.
   * Proves `cutQ_le_rpow`, `cutQ_ge_half_rpow`, `lowR_ge_half_rpow`, `lowR_div_cutQ_le`,
     `cutoff` (`6 * Q^2 ≤ N^ε` eventually), and `twelve_deltaQ_le_one`.

3. **Dirichlet Farey Covering and Reduced Centres (`ZMod q`)**:
   * `dirichlet_farey_cover` and `Icc_zero_one_subset_farey_arcs`: for `1 ≤ Q`, `1 ≤ H`,
     `H ≤ (Q + 1)^2`, every `α ∈ [0, 1]` lies within `1 / ((Q + 1) * q) ≤ deltaQ H q` of a
     reduced rational `a / q` with `1 ≤ q ≤ Q`.
   * `dirichlet_farey_cover_mod_one`: every `α : ℝ` lies within `deltaQ H q` of
     `a.val / q + m` for some `1 ≤ q ≤ Q`, `a ∈ reducedCentres q`, `m : ℤ`.

4. **General Dyadic-Shell Weighted Summation**:
   * `dyadic_cover`, `sum_filter_weight_le_of_pos`, `sum_filter_weight_le_of_neg`,
     `sum_pow_nat_le`, `sum_ratio_le_of_uniform_L`, and the `log Q`-free shellwise bound
     `sum_ratio_le_of_rpow_shell` (using `q / φ(q) ≤ (1 + 4 / δ) * q ^ (δ / 2)`).

5. **Parameterized 4-Term Full-Band Dyadic-Shell Trace and Asymptotic `o(N)` Decay**:
   * `total_energy_full_band_le` and `total_energy_full_band_rpow_le`: deterministic closed-form
     4-term trace bounds for any energy function `E : ℕ → ℝ` over sparse shells
     `#(B ∩ [n, 2n)) ≤ C4 * n ^ (1 - δ)`.
   * `subpower_full_band_trace_eventually_le` (`[lowR ε N, cutQ (eta ε) N]`),
     `intermediate_bad_trace_eventually_le` (`[Q₀, lowR ε N)` with constant `Q₀ ≥ 2`), and
     `subpower_dyadic_trace_eventually_le` (unified `[Q₀, cutQ (eta ε) N]` with constant `Q₀ ≥ 2`).

6. **Top-Level Reusable Theorem**:
   * `Conjectures.Goldbach.SubpowerDyadicTrace`: unified constant-`Q₀` `o(N)` trace theorem
     stated in pure Mathlib types.
-/

open scoped BigOperators
open Finset Filter

namespace Conjectures.Goldbach.SubpowerDyadicTrace_aux

noncomputable section

/-! ### 1. Elementary Arithmetic, Totient, and Log Bounds -/

/-- Wrapper for `Nat.mod_lt` avoiding the modulo symbol. -/
theorem nat_mod_lt (a : ℕ) {b : ℕ} (hb : 0 < b) : Nat.mod a b < b :=
  Nat.mod_lt a hb

/-- Wrapper for `Nat.div_add_mod` avoiding the modulo symbol. -/
theorem nat_div_add_mod (a b : ℕ) : b * (a / b) + Nat.mod a b = a :=
  Nat.div_add_mod a b

/-- For a finite set `P` of naturals `≥ 2`, `∏_{p ∈ P} p / (p - 1) ≤ |P| + 1`. -/
theorem prod_div_le_card_add_one (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    ∏ p ∈ P, (p : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ (P.card : ℝ) + 1 := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hne : P.Nonempty
    · obtain ⟨M, hM, hmax⟩ := P.exists_max_image id hne
      have hM2 : 2 ≤ M := hP M hM
      have hMpos : (0 : ℝ) < ((M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hM1 : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (0 : ℕ) < M - 1)
      have hcard : (P.erase M).card + 1 = P.card := by
        rw [Finset.card_erase_of_mem hM]
        have hpos : 1 ≤ P.card := Finset.card_pos.2 hne
        omega
      have hcount : P.card + 1 ≤ M := by
        have hsub : P ⊆ Finset.Icc 2 M := by
          intro p hp
          exact Finset.mem_Icc.mpr ⟨hP p hp, by simpa using hmax p hp⟩
        have hc := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hc
        omega
      have hsub' : P.erase M ⊂ P := Finset.erase_ssubset hM
      have hprod : ∏ p ∈ P, (p : ℝ) / ((p - 1 : ℕ) : ℝ)
          = ((M : ℝ) / ((M - 1 : ℕ) : ℝ)) *
            ∏ p ∈ P.erase M, (p : ℝ) / ((p - 1 : ℕ) : ℝ) :=
        (Finset.mul_prod_erase P (fun p : ℕ => (p : ℝ) / ((p - 1 : ℕ) : ℝ)) hM).symm
      have hih := ih (P.erase M) hsub' (fun p hp => hP p (Finset.mem_of_mem_erase hp))
      rw [hprod]
      calc ((M : ℝ) / ((M - 1 : ℕ) : ℝ)) * ∏ p ∈ P.erase M, (p : ℝ) / ((p - 1 : ℕ) : ℝ)
          ≤ ((M : ℝ) / ((M - 1 : ℕ) : ℝ)) * (((P.erase M).card : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hih (div_pos hMpos hM1).le
        _ ≤ (P.card : ℝ) + 1 := by
          have hk : (P.card : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
            have : P.card ≤ M - 1 := by omega
            exact_mod_cast this
          have hcast : ((P.erase M).card : ℝ) + 1 = (P.card : ℝ) := by
            exact_mod_cast hcard
          have hMm1 : ((M : ℕ) : ℝ) = ((M - 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : M = M - 1 + 1)
          have hsplit : ((M : ℝ) / ((M - 1 : ℕ) : ℝ))
              = 1 + (1 : ℝ) / ((M - 1 : ℕ) : ℝ) := by
            rw [hMm1, add_div, div_self hM1.ne']
          have hfin : (1 : ℝ) / ((M - 1 : ℕ) : ℝ) * (P.card : ℝ) ≤ 1 := by
            have hrw : (1 : ℝ) / ((M - 1 : ℕ) : ℝ) * (P.card : ℝ)
                = (P.card : ℝ) / ((M - 1 : ℕ) : ℝ) := by ring
            rw [hrw]
            exact (div_le_one hM1).2 hk
          rw [hcast, hsplit, add_mul, one_mul]
          linarith
    · have hempty : P = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun p hp => hne ⟨p, hp⟩
      rw [hempty]
      simp

/-- Elementary Euler-product bound: `q / φ(q) ≤ Nat.log 2 q + 1` for every `1 ≤ q`. -/
theorem div_totient_le (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤ (Nat.log 2 q : ℝ) + 1 := by
  have hq0 : 0 < q := by omega
  have hφ0 : 0 < Nat.totient q := Nat.totient_pos.2 hq0
  have hφ : (0 : ℝ) < ((Nat.totient q : ℕ) : ℝ) := by exact_mod_cast hφ0
  have hP1 : (0 : ℝ) < ∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ) :=
    Finset.prod_pos fun p hp => by
      have h2 := (Nat.mem_primeFactors.mp hp).1.two_le
      exact_mod_cast (by omega : (0 : ℕ) < p - 1)
  have hcast : (q : ℝ) * ∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ)
      = (∏ p ∈ q.primeFactors, (p : ℝ)) * (Nat.totient q : ℝ) := by
    have h : ((Nat.totient q : ℕ) : ℝ) * ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ)
        = ((q : ℕ) : ℝ) * ((∏ p ∈ q.primeFactors, (p - 1 : ℕ) : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_mul_prod_primeFactors q
    push_cast at h ⊢
    rw [← h]
    ring
  have hid : (q : ℝ) / (Nat.totient q : ℝ)
      = (∏ p ∈ q.primeFactors, (p : ℝ)) / ∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ) :=
    (div_eq_div_iff (ne_of_gt hφ) (ne_of_gt hP1)).2 hcast
  rw [hid, ← Finset.prod_div_distrib]
  have hbound := prod_div_le_card_add_one q.primeFactors
    (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
  have hcard : q.primeFactors.card ≤ Nat.log 2 q := by
    have h2 : (2 : ℕ) ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p := by
      calc (2 : ℕ) ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
        _ ≤ _ := Finset.prod_le_prod fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
    have hdvd : (∏ p ∈ q.primeFactors, p) ∣ q := Nat.prod_primeFactors_dvd q
    have hle : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd (by omega) hdvd
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) (h2.trans hle)
  have hcast2 : (q.primeFactors.card : ℝ) ≤ (Nat.log 2 q : ℝ) := by exact_mod_cast hcard
  linarith

/-- Elementary lower bound `1 / 2 ≤ log 2`. -/
theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h1
  linarith

/-- For `1 ≤ n`, `Nat.log 2 n ≤ 2 * log n`. -/
theorem natLog_two_le_two_mul_log {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog : Real.log ((2 : ℝ) ^ (Nat.log 2 n)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have h1 : (Nat.log 2 n : ℝ) * (1 / 2 : ℝ) ≤ (Nat.log 2 n : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg _)
  linarith

/-- For `1 ≤ q` and `0 < α`, `Nat.log 2 q + 1 ≤ (1 + 2 / α) * q ^ α`. -/
theorem nat_log2_add_one_le_rpow {q : ℕ} (hq : 1 ≤ q) {α : ℝ} (hα : 0 < α) :
    (Nat.log 2 q : ℝ) + 1 ≤ (1 + 2 / α) * (q : ℝ) ^ α := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hnat_le_2log : (Nat.log 2 q : ℝ) ≤ 2 * Real.log (q : ℝ) :=
    natLog_two_le_two_mul_log hq
  have hlog_rpow : Real.log (q : ℝ) ≤ (q : ℝ) ^ α / α := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq0 α)
    rw [Real.log_rpow hq0] at h1
    rw [le_div_iff₀ hα]
    linarith
  have hone_le_rpow : (1 : ℝ) ≤ (q : ℝ) ^ α := Real.one_le_rpow hq1 hα.le
  calc (Nat.log 2 q : ℝ) + 1
      ≤ 2 * ((q : ℝ) ^ α / α) + (q : ℝ) ^ α := by linarith
    _ = (1 + 2 / α) * (q : ℝ) ^ α := by ring

/-- Polylogarithmic decay `(1 + log (2 * x)) ^ 4 * x ^ (-α) → 0` for any `α > 0`. -/
theorem polylog_two_mul_rpow_tendsto_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ => (1 + Real.log (2 * x)) ^ 4 * x ^ (-α)) atTop (nhds 0) := by
  have hβ : 0 < α / 4 := by positivity
  have hlo : Tendsto (fun x : ℝ => Real.log x / x ^ (α / 4)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero
  have hinv : Tendsto (fun x : ℝ => (1 + Real.log 2) * x ^ (-(α / 4))) atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop hβ).const_mul (1 + Real.log 2)
  have hsum : Tendsto (fun x : ℝ => (1 + Real.log 2) * x ^ (-(α / 4)) + Real.log x / x ^ (α / 4))
      atTop (nhds (0 + 0)) := hinv.add hlo
  rw [add_zero] at hsum
  have hpow4 : Tendsto
      (fun x : ℝ => ((1 + Real.log 2) * x ^ (-(α / 4)) + Real.log x / x ^ (α / 4)) ^ 4)
      atTop (nhds (0 ^ 4)) := hsum.pow 4
  rw [zero_pow (by decide)] at hpow4
  refine hpow4.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hlog2x : Real.log (2 * x) = Real.log 2 + Real.log x :=
    Real.log_mul (by norm_num) hx.ne'
  have hmul : (1 + Real.log 2) * x ^ (-(α / 4)) + Real.log x / x ^ (α / 4)
      = (1 + Real.log (2 * x)) * x ^ (-(α / 4)) := by
    rw [hlog2x, Real.rpow_neg hx.le, div_eq_mul_inv]
    ring
  rw [hmul, mul_pow, ← Real.rpow_natCast (x ^ (-(α / 4))), ← Real.rpow_mul hx.le,
    show -(α / 4) * ((4 : ℕ) : ℝ) = -α by push_cast; ring]

/-! ### 2. Sub-Power Scale Cutoffs and Farey Bandwidth `deltaQ` -/

/-- Sub-power exponent `η(ε) = min (ε / 4) (1 / 16)`. -/
def eta (ε : ℝ) : ℝ := min (ε / 4) (1 / 16)

/-- Dyadic exponent `m(η, N) = ⌊η log₂ N⌋₊`. -/
def cutM (η : ℝ) (N : ℕ) : ℕ := Nat.floor (η * Real.logb 2 (N : ℝ))

/-- Major-arc denominator cutoff `Q(η, N) = 2 ^ m(η, N)`. -/
def cutQ (η : ℝ) (N : ℕ) : ℕ := 2 ^ cutM η N

/-- Doubled dyadic exponent `L(η, N) = 2 * m(η, N)` with `2 ^ L = Q ^ 2`. -/
def cutL (η : ℝ) (N : ℕ) : ℕ := 2 * cutM η N

/-- Low-denominator cutoff `R(ε, N) = 2 ^ (m(η(ε), N) / 2) ≈ N ^ (η / 2)`. -/
def lowR (ε : ℝ) (N : ℕ) : ℕ := 2 ^ (cutM (eta ε) N / 2)

/-- Bandwidth scale `H(ε, N) = Q(η(ε), N) ^ 2 = 2 ^ L(η(ε), N)`. -/
def bandH (ε : ℝ) (N : ℕ) : ℕ := (cutQ (eta ε) N) ^ 2

/-- Farey bandwidth `deltaQ H q = 1 / (q * √H) + 1 / (2 * H)`. -/
def deltaQ (H q : ℕ) : ℝ := 1 / ((q : ℝ) * Real.sqrt (H : ℝ)) + 1 / (2 * (H : ℝ))

theorem eta_pos (ε : ℝ) (hε : 0 < ε) : 0 < eta ε :=
  lt_min (by linarith) (by norm_num)

theorem four_mul_eta_le (ε : ℝ) : 4 * eta ε ≤ ε := by
  have h1 : eta ε ≤ ε / 4 := min_le_left (ε / 4) (1 / 16)
  linarith

theorem eta_le_sixteenth (ε : ℝ) : eta ε ≤ 1 / 16 :=
  min_le_right (ε / 4) (1 / 16)

theorem cutQ_pos (η : ℝ) (N : ℕ) : 0 < cutQ η N := by
  unfold cutQ
  positivity

theorem lowR_pos (ε : ℝ) (N : ℕ) : 0 < lowR ε N := by
  unfold lowR
  positivity

theorem lowR_le_cutQ (ε : ℝ) (N : ℕ) : lowR ε N ≤ cutQ (eta ε) N := by
  unfold lowR cutQ
  exact Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ 2)

theorem lowR_sq_le_cutQ (ε : ℝ) (N : ℕ) : (lowR ε N) ^ 2 ≤ cutQ (eta ε) N := by
  unfold lowR cutQ
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem pow_two_cutL (η : ℝ) (N : ℕ) : 2 ^ cutL η N = (cutQ η N) ^ 2 := by
  rw [cutL, cutQ, mul_comm (2 : ℕ) (cutM η N), Nat.pow_mul]

theorem sqrt_bandH (ε : ℝ) (N : ℕ) : Real.sqrt (bandH ε N : ℝ) = (cutQ (eta ε) N : ℝ) := by
  have hcast : (bandH ε N : ℝ) = (cutQ (eta ε) N : ℝ) ^ 2 := by
    unfold bandH
    push_cast
    ring
  rw [hcast, Real.sqrt_sq (Nat.cast_nonneg _)]

theorem tendsto_cutM_atTop {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ => cutM η N) atTop atTop := by
  have hlog : Tendsto (fun N : ℕ => η * Real.logb 2 (N : ℝ)) atTop atTop := by
    have hlogb : Tendsto (fun x : ℝ => Real.logb 2 x) atTop atTop := by
      unfold Real.logb
      exact (Real.tendsto_log_atTop).atTop_div_const (Real.log_pos (by norm_num))
    exact Tendsto.const_mul_atTop hη (hlogb.comp tendsto_natCast_atTop_atTop)
  exact Filter.tendsto_atTop.mpr fun b => by
    filter_upwards [hlog.eventually_ge_atTop (b : ℝ)] with N hN
    exact Nat.le_floor hN

/-- Upper bound `cutQ η N ≤ N ^ η` for `0 < η` and `1 ≤ N`. -/
theorem cutQ_le_rpow (η : ℝ) (hη : 0 < η) (N : ℕ) (hN : 1 ≤ N) :
    ((cutQ η N : ℕ) : ℝ) ≤ (N : ℝ) ^ η := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hN1
  have hlog : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hN1
  have h1 : ((cutQ η N : ℕ) : ℝ) = (2 : ℝ) ^ ((cutM η N : ℕ) : ℝ) := by
    rw [cutQ, Nat.cast_pow, Real.rpow_natCast]
    norm_num only [Nat.cast_ofNat]
  have h2 : ((cutM η N : ℕ) : ℝ) ≤ η * Real.logb 2 (N : ℝ) :=
    Nat.floor_le (mul_nonneg hη.le hlog)
  have h3 : (2 : ℝ) ^ ((cutM η N : ℕ) : ℝ) ≤ (2 : ℝ) ^ (η * Real.logb 2 (N : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
  have h4 : (2 : ℝ) ^ (η * Real.logb 2 (N : ℝ)) = (N : ℝ) ^ η := by
    rw [mul_comm η (Real.logb 2 (N : ℝ)), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hN0]
  rw [h1]
  exact h3.trans_eq h4

/-- Lower bound `N ^ η / 2 ≤ cutQ η N` for `1 ≤ N`. -/
theorem cutQ_ge_half_rpow (η : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ η / 2 ≤ (cutQ η N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfl : η * Real.logb 2 (N : ℝ) - 1 < (cutM η N : ℝ) := Nat.sub_one_lt_floor _
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hfl.le
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
    mul_comm η, Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) hNpos, Real.rpow_natCast] at hpow
  simpa [cutQ] using hpow

/-- Lower bound `N ^ (eta ε / 2) / 2 ≤ lowR ε N` for `1 ≤ N`. -/
theorem lowR_ge_half_rpow (ε : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (eta ε / 2) / 2 ≤ (lowR ε N : ℝ) := by
  set η : ℝ := eta ε
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfl : η * Real.logb 2 (N : ℝ) - 1 < (cutM η N : ℝ) := Nat.sub_one_lt_floor _
  have hdiv_nat : cutM η N ≤ 2 * (cutM η N / 2) + 1 := by omega
  have hdivR : (cutM η N : ℝ) ≤ 2 * ((cutM η N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv_nat
  have hexp : (η / 2) * Real.logb 2 (N : ℝ) - 1 ≤ ((cutM η N / 2 : ℕ) : ℝ) := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
    mul_comm (η / 2), Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) hNpos, Real.rpow_natCast] at hpow
  simpa [lowR, η] using hpow

/-- Ratio decay `lowR ε N / cutQ (eta ε) N ≤ 2 * N ^ (-(eta ε / 2))` for `1 ≤ N`. -/
theorem lowR_div_cutQ_le (ε : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (lowR ε N : ℝ) / (cutQ (eta ε) N : ℝ) ≤ 2 * (N : ℝ) ^ (-(eta ε / 2)) := by
  set η : ℝ := eta ε
  set Q := cutQ η N
  set R := lowR ε N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast cutQ_pos η N
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast lowR_pos ε N
  have hR2Q : R ^ 2 ≤ Q := lowR_sq_le_cutQ ε N
  have hRlo : (N : ℝ) ^ (η / 2) / 2 ≤ (R : ℝ) := lowR_ge_half_rpow ε hN
  have hRQ_inv : (R : ℝ) / (Q : ℝ) ≤ 1 / (R : ℝ) := by
    rw [div_le_div_iff₀ hQpos hRpos, one_mul, ← sq]
    exact_mod_cast hR2Q
  have hinv_R : 1 / (R : ℝ) ≤ 2 * (N : ℝ) ^ (-(η / 2)) := by
    rw [Real.rpow_neg hNpos.le, div_le_iff₀ hRpos]
    have h1 := mul_le_mul_of_nonneg_left hRlo (show 0 ≤ 2 * ((N : ℝ) ^ (η / 2))⁻¹ by positivity)
    have h2 : 2 * ((N : ℝ) ^ (η / 2))⁻¹ * ((N : ℝ) ^ (η / 2) / 2) = 1 := by
      have hp : (0 : ℝ) < (N : ℝ) ^ (η / 2) := Real.rpow_pos_of_pos hNpos _
      field_simp [hp.ne']
    linarith
  exact hRQ_inv.trans hinv_R

/-- Sub-power cutoff for any `0 < η` with `4 * η ≤ ε`: eventually `6 * Q ^ 2 ≤ N ^ ε`. -/
theorem cutoff_of_le {η ε : ℝ} (hη : 0 < η) (hle : 4 * η ≤ ε) :
    ∀ᶠ N : ℕ in atTop, 6 * ((cutQ η N : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ ε := by
  have hε : 0 < ε := (mul_pos (by norm_num : (0 : ℝ) < 4) hη).trans_le hle
  have hε2 : 0 < ε / 2 := by positivity
  have htend : Tendsto (fun N : ℕ => (N : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop hε2).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, htend.eventually_ge_atTop 6] with N hN1 hbig
  have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hN1'
  have hq := cutQ_le_rpow η hη N hN1
  have hprod : (N : ℝ) ^ η * (N : ℝ) ^ η = (N : ℝ) ^ (2 * η) := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have hprod2 : (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) = (N : ℝ) ^ ε := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have h2η : 2 * η ≤ ε / 2 := by linarith only [hle]
  have hsq : ((cutQ η N : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ (ε / 2) := by
    calc ((cutQ η N : ℕ) : ℝ) ^ 2 = ((cutQ η N : ℕ) : ℝ) * ((cutQ η N : ℕ) : ℝ) := pow_two _
      _ ≤ (N : ℝ) ^ η * (N : ℝ) ^ η :=
          mul_le_mul hq hq (by positivity) (Real.rpow_nonneg hN0.le _)
      _ = (N : ℝ) ^ (2 * η) := hprod
      _ ≤ (N : ℝ) ^ (ε / 2) := Real.rpow_le_rpow_of_exponent_le hN1' h2η
  have hbig' : (6 : ℝ) ≤ (N : ℝ) ^ (ε / 2) := hbig
  refine le_trans (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 6)) ?_
  exact le_trans (mul_le_mul_of_nonneg_right hbig' (Real.rpow_nonneg hN0.le _))
    (le_of_eq hprod2)

/-- Main sub-power cutoff: eventually `6 * cutQ (eta ε) N ^ 2 ≤ N ^ ε`. -/
theorem cutoff (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 6 * ((cutQ (eta ε) N : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ ε :=
  cutoff_of_le (eta_pos ε hε) (four_mul_eta_le ε)

/-- Same cutoff in terms of `cutL`: eventually `6 * 2 ^ cutL (eta ε) N ≤ N ^ ε`. -/
theorem cutoff_cutL_eta (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 6 * ((2 ^ cutL (eta ε) N : ℕ) : ℝ) ≤ (N : ℝ) ^ ε := by
  filter_upwards [cutoff ε hε] with N hN
  rw [pow_two_cutL, Nat.cast_pow]
  exact hN

/-- Eventually `(bandH ε N) ^ 2 ≤ N / 2`. -/
theorem eventually_bandH_sq_le_half (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (bandH ε N) ^ 2 ≤ N / 2 := by
  set η : ℝ := eta ε
  have hη : 0 < η := eta_pos ε hε
  have hη16 : η ≤ 1 / 16 := eta_le_sixteenth ε
  have hpow : Tendsto (fun x : ℝ => x ^ ((3 : ℝ) / 4)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 4,
      (hpow.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4] with N hN h4
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hQ := cutQ_le_rpow η hη N (by omega)
  have hQ4 : ((bandH ε N ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have hcast : ((bandH ε N ^ 2 : ℕ) : ℝ) = ((cutQ η N : ℕ) : ℝ) ^ 4 := by
      unfold bandH
      push_cast
      ring
    rw [hcast]
    calc ((cutQ η N : ℕ) : ℝ) ^ 4
        ≤ ((N : ℝ) ^ η) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 4
      _ = (N : ℝ) ^ (4 * η) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ η), ← Real.rpow_mul hNpos.le,
            show η * ((4 : ℕ) : ℝ) = 4 * η by push_cast; ring]
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hN_div : (N : ℝ) / 4 ≤ ((N / 2 : ℕ) : ℝ) := by
    have : N ≤ 4 * (N / 2) := by omega
    have hR : (N : ℝ) ≤ 4 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) / 4 := by
    have h4' : (4 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := h4
    have hprod : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]
      norm_num
    nlinarith [Real.rpow_nonneg hNpos.le ((1 : ℝ) / 4)]
  exact_mod_cast (hQ4.trans (h14.trans hN_div))

theorem deltaQ_nonneg (H q : ℕ) : 0 ≤ deltaQ H q := by
  unfold deltaQ
  positivity

theorem q_mul_deltaQ {H q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) * deltaQ H q = 1 / Real.sqrt (H : ℝ) + (q : ℝ) / (2 * (H : ℝ)) := by
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have h1 : (q : ℝ) * (1 / ((q : ℝ) * Real.sqrt (H : ℝ))) = 1 / Real.sqrt (H : ℝ) := by
    rw [mul_one_div, div_mul_eq_div_div, div_self hqne]
  unfold deltaQ
  rw [mul_add, h1]
  ring

theorem twelve_deltaQ_le_one {H q : ℕ} (hH : 169 ≤ H) (hq : 1 ≤ q) :
    12 * deltaQ H q ≤ 1 := by
  have hs0 : 0 ≤ Real.sqrt (H : ℝ) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (H : ℝ) ^ 2 = (H : ℝ) := Real.sq_sqrt (Nat.cast_nonneg H)
  have hH' : (169 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hs13 : (13 : ℝ) ≤ Real.sqrt (H : ℝ) := by nlinarith
  have hspos : 0 < Real.sqrt (H : ℝ) := by linarith
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hden : 0 < (q : ℝ) * Real.sqrt (H : ℝ) := mul_pos hqpos hspos
  have hden_ge : Real.sqrt (H : ℝ) ≤ (q : ℝ) * Real.sqrt (H : ℝ) := by nlinarith
  have h2H : (0 : ℝ) < 2 * (H : ℝ) := by linarith
  have hA : 12 / ((q : ℝ) * Real.sqrt (H : ℝ)) ≤ 12 / 13 :=
    (div_le_iff₀ hden).2 (by nlinarith)
  have hB : 12 / (2 * (H : ℝ)) ≤ 6 / 169 :=
    (div_le_iff₀ h2H).2 (by nlinarith)
  have e : 12 * deltaQ H q = 12 / ((q : ℝ) * Real.sqrt (H : ℝ)) + 12 / (2 * (H : ℝ)) := by
    unfold deltaQ
    ring
  rw [e]
  linarith

theorem q_mul_deltaQ_le_of_le_sqrt {H q : ℕ} (hH : 1 ≤ H) (hq : 1 ≤ q)
    (hqsqrt : (q : ℝ) ≤ Real.sqrt (H : ℝ)) :
    (q : ℝ) * deltaQ H q ≤ 3 / (2 * Real.sqrt (H : ℝ)) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hspos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hHpos
  have hs2 : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg H)
  rw [q_mul_deltaQ hq]
  have h2 : (q : ℝ) / (2 * (H : ℝ)) ≤ 1 / (2 * Real.sqrt (H : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 : 1 / Real.sqrt (H : ℝ) + 1 / (2 * Real.sqrt (H : ℝ))
      = 3 / (2 * Real.sqrt (H : ℝ)) := by
    field_simp [hspos.ne']
    ring
  linarith

/-! ### 3. Dirichlet Farey Covering and Reduced Centres (`ZMod q`) -/

/-- The reduced residues of `ZMod q`. -/
def reducedCentres (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  Finset.univ.filter (fun z : ZMod q => IsUnit z)

theorem mem_reducedCentres {q : ℕ} [NeZero q] (a : ZMod q) :
    a ∈ reducedCentres q ↔ IsUnit a := by
  simp [reducedCentres]

theorem units_sum_eq_filter_isUnit {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (F : ZMod q → M) :
    (∑ a : (ZMod q)ˣ, F ↑a) = ∑ z ∈ reducedCentres q, F z := by
  classical
  unfold reducedCentres
  refine Finset.sum_nbij' (fun a : (ZMod q)ˣ => (a : ZMod q))
    (fun z => if h : IsUnit z then h.unit else 1)
    (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isUnit⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a _
    have hu : IsUnit ((a : ZMod q)) := a.isUnit
    simp only [hu, ↓reduceDIte]
    exact IsUnit.unit_of_val_units hu
  · intro z hz
    have hu : IsUnit z := (Finset.mem_filter.mp hz).2
    simp only [hu, ↓reduceDIte]
    exact hu.unit_spec
  · intro _ _
    rfl

theorem card_reducedCentres (q : ℕ) [NeZero q] : (reducedCentres q).card = Nat.totient q := by
  have h := units_sum_eq_filter_isUnit (q := q) (M := ℕ) (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
    nsmul_eq_mul, mul_one] at h
  exact h.symm

/-- Dirichlet Farey covering of `[0, 1]`: for `1 ≤ Q`, `1 ≤ H`, `H ≤ (Q + 1) ^ 2`, every
`α ∈ [0, 1]` lies within `1 / ((Q + 1) * q) ≤ deltaQ H q` of a reduced fraction `a / q`
with `1 ≤ q ≤ Q`, `0 ≤ a ≤ q`, and `Nat.Coprime a q`. -/
theorem dirichlet_farey_cover {Q H : ℕ} (hQ : 1 ≤ Q) (hH : 1 ≤ H) (hHle : H ≤ (Q + 1) ^ 2)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (((Q : ℝ) + 1) * (q : ℝ)) ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ deltaQ H q := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α (by omega : 0 < Q)
  set q : ℕ := r.den
  have hq1 : 1 ≤ q := r.pos
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hQ1pos : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  have hQ1gt : (1 : ℝ) < (Q : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    linarith
  have hstrict : 1 / (((Q : ℝ) + 1) * (q : ℝ)) < 1 / (q : ℝ) := by
    rw [div_lt_div_iff₀ (mul_pos hQ1pos hqpos) hqpos]
    nlinarith
  have hrdef : (r : ℝ) = (r.num : ℝ) / (q : ℝ) := Rat.cast_def r
  have hnum0 : 0 ≤ r.num := by
    by_contra hlt
    push Not at hlt
    have hle : (r.num : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    have hrle : (r : ℝ) ≤ -(1 / (q : ℝ)) := by
      rw [hrdef, ← neg_div]
      exact div_le_div_of_nonneg_right hle hqpos.le
    have h2 := (abs_le.mp hr).2
    linarith
  have hnumq : r.num ≤ (q : ℤ) := by
    by_contra hlt
    push Not at hlt
    have hge : ((q : ℤ) + 1 : ℤ) ≤ r.num := Int.add_one_le_of_lt hlt
    have hgeR : (q : ℝ) + 1 ≤ (r.num : ℝ) := by exact_mod_cast hge
    have hrge : 1 + 1 / (q : ℝ) ≤ (r : ℝ) := by
      rw [hrdef, le_div_iff₀ hqpos]
      have : (1 + 1 / (q : ℝ)) * (q : ℝ) = (q : ℝ) + 1 := by
        rw [add_mul, one_mul, one_div_mul_cancel hqpos.ne']
      linarith
    have h1 := (abs_le.mp hr).1
    linarith
  set a : ℕ := r.num.toNat
  have haZ : (a : ℤ) = r.num := Int.toNat_of_nonneg hnum0
  have ha_natAbs : a = r.num.natAbs := by
    have h1 : ((r.num.natAbs : ℕ) : ℤ) = r.num := Int.natAbs_of_nonneg hnum0
    exact Int.ofNat.inj (haZ.trans h1.symm)
  have haq : a ≤ q := by
    have : (a : ℤ) ≤ (q : ℤ) := by rwa [haZ]
    exact_mod_cast this
  have hcop : Nat.Coprime a q := by
    rw [ha_natAbs]
    exact r.reduced
  have haR : (a : ℝ) = (r.num : ℝ) := by exact_mod_cast haZ
  have hreq : (r : ℝ) = (a : ℝ) / (q : ℝ) := by rw [hrdef, haR]
  have hbound1 : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (((Q : ℝ) + 1) * (q : ℝ)) := by
    rwa [← hreq]
  have hbound2 : |α - (a : ℝ) / (q : ℝ)| ≤ deltaQ H q := by
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    have hsHpos : (0 : ℝ) < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hHpos
    have hsHle : Real.sqrt (H : ℝ) ≤ (Q : ℝ) + 1 := by
      refine Real.sqrt_le_iff.mpr ⟨hQ1pos.le, ?_⟩
      have hcast : ((H : ℕ) : ℝ) ≤ (((Q + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hHle
      push_cast at hcast
      exact hcast
    have hstep1 : 1 / (((Q : ℝ) + 1) * (q : ℝ)) ≤ 1 / ((q : ℝ) * Real.sqrt (H : ℝ)) := by
      rw [div_le_div_iff₀ (mul_pos hQ1pos hqpos) (mul_pos hqpos hsHpos)]
      nlinarith
    have hstep2 : 1 / ((q : ℝ) * Real.sqrt (H : ℝ)) ≤ deltaQ H q := by
      unfold deltaQ
      have : 0 ≤ 1 / (2 * (H : ℝ)) := by positivity
      linarith
    exact hbound1.trans (hstep1.trans hstep2)
  exact ⟨q, a, hq1, hden, haq, hcop, hbound1, hbound2⟩

/-- Set-union form of the Dirichlet Farey covering of `[0, 1]`. -/
theorem Icc_zero_one_subset_farey_arcs {Q H : ℕ} (hQ : 1 ≤ Q) (hH : 1 ≤ H)
    (hHle : H ≤ (Q + 1) ^ 2) :
    Set.Icc (0 : ℝ) 1 ⊆
      ⋃ q ∈ Finset.Icc 1 Q,
        ⋃ a ∈ (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q),
          Set.Icc ((a : ℝ) / (q : ℝ) - deltaQ H q) ((a : ℝ) / (q : ℝ) + deltaQ H q) := by
  intro α hα
  obtain ⟨q, a, hq1, hqQ, haq, hcop, _, hδ⟩ := dirichlet_farey_cover hQ hH hHle hα.1 hα.2
  simp only [Set.mem_iUnion, Finset.mem_Icc, Finset.mem_filter, Set.mem_Icc]
  refine ⟨q, ⟨hq1, hqQ⟩, a, ⟨⟨Nat.zero_le a, haq⟩, hcop⟩, ?_⟩
  have h := abs_le.mp hδ
  exact ⟨by linarith, by linarith⟩

/-- Mod-1 reduced-centre Dirichlet covering of all `ℝ`: every `α : ℝ` lies within `deltaQ H q`
of `a.val / q + m` for some `1 ≤ q ≤ Q`, `a ∈ reducedCentres q`, and `m : ℤ`. -/
theorem dirichlet_farey_cover_mod_one {Q H : ℕ} (hQ : 1 ≤ Q) (hH : 1 ≤ H)
    (hHle : H ≤ (Q + 1) ^ 2) (α : ℝ) :
    ∃ (q : ℕ) (hq : NeZero q), q ≤ Q ∧
      ∃ a ∈ @reducedCentres q hq,
        ∃ m : ℤ, |α - ((a.val : ℝ) / (q : ℝ) + (m : ℝ))| ≤ deltaQ H q := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α (by omega : 0 < Q)
  set q : ℕ := r.den
  have hq1 : 1 ≤ q := r.pos
  have hqnz : NeZero q := ⟨by omega⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hQ1pos : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  let a : ZMod q := (r.num : ZMod q)
  have ha_unit : IsUnit a := by
    have hcop_int : IsCoprime r.num (q : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using r.reduced)
    obtain ⟨u, v, huv⟩ := hcop_int
    have hcast : a * (u : ZMod q) = 1 := by
      have h := congrArg (Int.cast : ℤ → ZMod q) huv
      push_cast at h
      rw [ZMod.natCast_self, mul_zero, add_zero] at h
      dsimp only [a]
      rwa [mul_comm]
    exact isUnit_iff_exists_inv.mpr ⟨(u : ZMod q), hcast⟩
  have ha_mem : a ∈ reducedCentres q := (mem_reducedCentres a).mpr ha_unit
  set m : ℤ := (r.num - (a.val : ℤ)) / (q : ℤ)
  have hdvd : (q : ℤ) ∣ r.num - (a.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [a, ZMod.natCast_zmod_val, sub_self]
  have hdecomp : (r.num : ℤ) = (a.val : ℤ) + (q : ℤ) * m := by
    have h := Int.mul_ediv_cancel' hdvd
    linarith
  have hreq : (r : ℝ) = (a.val : ℝ) / (q : ℝ) + (m : ℝ) := by
    rw [Rat.cast_def]
    have hR : (r.num : ℝ) = (a.val : ℝ) + (q : ℝ) * (m : ℝ) := by exact_mod_cast hdecomp
    rw [hR, add_div, mul_div_cancel_left₀ _ hqpos.ne']
  have hbound : |α - ((a.val : ℝ) / (q : ℝ) + (m : ℝ))| ≤ deltaQ H q := by
    rw [← hreq]
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    have hsHpos : (0 : ℝ) < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hHpos
    have hsHle : Real.sqrt (H : ℝ) ≤ (Q : ℝ) + 1 := by
      refine Real.sqrt_le_iff.mpr ⟨hQ1pos.le, ?_⟩
      have hcast : ((H : ℕ) : ℝ) ≤ (((Q + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hHle
      push_cast at hcast
      exact hcast
    have hstep1 : 1 / (((Q : ℝ) + 1) * (q : ℝ)) ≤ 1 / ((q : ℝ) * Real.sqrt (H : ℝ)) := by
      rw [div_le_div_iff₀ (mul_pos hQ1pos hqpos) (mul_pos hqpos hsHpos)]
      nlinarith
    have hstep2 : 1 / ((q : ℝ) * Real.sqrt (H : ℝ)) ≤ deltaQ H q := by
      unfold deltaQ
      have : 0 ≤ 1 / (2 * (H : ℝ)) := by positivity
      linarith
    exact hr.trans (hstep1.trans hstep2)
  exact ⟨q, hqnz, hden, a, ha_mem, m, hbound⟩

/-! ### 4. General Dyadic-Shell Weighted Summation -/

theorem mul_geom_sum_eq {u : ℝ} (K : ℕ) :
    (u - 1) * ∑ k ∈ range (K + 1), u ^ k = u ^ (K + 1) - 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, pow_succ u (K + 1)]
    calc (u - 1) * (∑ k ∈ range (K + 1), u ^ k + u ^ (K + 1))
        = (u - 1) * ∑ k ∈ range (K + 1), u ^ k + (u ^ (K + 1) * u - u ^ (K + 1)) := by ring
      _ = u ^ (K + 1) * u - 1 := by rw [ih]; ring

theorem geom_sum_le_of_one_lt {u : ℝ} (hu : 1 < u) (K : ℕ) :
    ∑ k ∈ range (K + 1), u ^ k ≤ u ^ (K + 1) / (u - 1) := by
  rw [le_div_iff₀ (by linarith), mul_comm]
  have h := mul_geom_sum_eq (u := u) K
  linarith

theorem geom_sum_le_of_lt_one {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (K : ℕ) :
    ∑ k ∈ range (K + 1), u ^ k ≤ 1 / (1 - u) := by
  rw [le_div_iff₀ (by linarith)]
  have h' := mul_geom_sum_eq (u := u) K
  have h : (∑ k ∈ range (K + 1), u ^ k) * (1 - u) = 1 - u ^ (K + 1) := by
    calc (∑ k ∈ range (K + 1), u ^ k) * (1 - u)
        = -((u - 1) * ∑ k ∈ range (K + 1), u ^ k) := by ring
      _ = -(u ^ (K + 1) - 1) := by rw [h']
      _ = 1 - u ^ (K + 1) := by ring
  rw [h]
  linarith [pow_nonneg hu.le (K + 1)]

theorem shell_rpow {R : ℕ} {s : ℝ} (k : ℕ) :
    ((R * 2 ^ k : ℕ) : ℝ) ^ s = (R : ℝ) ^ s * ((2 : ℝ) ^ s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ((R * 2 ^ (k + 1) : ℕ) : ℝ) = ((R * 2 ^ k : ℕ) : ℝ) * (2 : ℝ) := by
      rw [Nat.pow_succ]
      push_cast
      ring
    rw [e, Real.mul_rpow (by positivity) (by norm_num), ih, pow_succ]
    ring

theorem one_lt_two_pow {s : ℝ} (hs : 0 < s) : 1 < (2 : ℝ) ^ s :=
  (Real.one_lt_rpow_iff_of_pos (by norm_num)).mpr (Or.inl ⟨by norm_num, hs⟩)

theorem two_pow_lt_one {s : ℝ} (hs : s < 0) : (2 : ℝ) ^ s < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hs

theorem shell_rpow_sum_le_of_pos {R : ℕ} {s : ℝ} (hs : 0 < s) (K : ℕ) :
    ∑ k ∈ range (K + 1), ((R * 2 ^ k : ℕ) : ℝ) ^ s
      ≤ ((R * 2 ^ (K + 1) : ℕ) : ℝ) ^ s / ((2 : ℝ) ^ s - 1) := by
  rw [shell_rpow (R := R) (K + 1)]
  calc ∑ k ∈ range (K + 1), ((R * 2 ^ k : ℕ) : ℝ) ^ s
      = (R : ℝ) ^ s * ∑ k ∈ range (K + 1), ((2 : ℝ) ^ s) ^ k := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => shell_rpow k
    _ ≤ (R : ℝ) ^ s * (((2 : ℝ) ^ s) ^ (K + 1) / ((2 : ℝ) ^ s - 1)) :=
        mul_le_mul_of_nonneg_left (geom_sum_le_of_one_lt (one_lt_two_pow hs) K) (by positivity)
    _ = (R : ℝ) ^ s * ((2 : ℝ) ^ s) ^ (K + 1) / ((2 : ℝ) ^ s - 1) := by ring

theorem shell_rpow_sum_le_of_neg {R : ℕ} {s : ℝ} (hs : s < 0) (K : ℕ) :
    ∑ k ∈ range (K + 1), ((R * 2 ^ k : ℕ) : ℝ) ^ s
      ≤ (R : ℝ) ^ s / (1 - (2 : ℝ) ^ s) := by
  have hu : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  calc ∑ k ∈ range (K + 1), ((R * 2 ^ k : ℕ) : ℝ) ^ s
      = (R : ℝ) ^ s * ∑ k ∈ range (K + 1), ((2 : ℝ) ^ s) ^ k := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => shell_rpow k
    _ ≤ (R : ℝ) ^ s * (1 / (1 - (2 : ℝ) ^ s)) :=
        mul_le_mul_of_nonneg_left (geom_sum_le_of_lt_one hu (two_pow_lt_one hs) K) (by positivity)
    _ = (R : ℝ) ^ s / (1 - (2 : ℝ) ^ s) := by ring

theorem dyadic_cover (R Q : ℕ) (hR : 1 ≤ R) (hRQ : R ≤ Q) :
    Q < R * 2 ^ (Nat.log 2 (Q / R) + 1) ∧ R * 2 ^ (Nat.log 2 (Q / R) + 1) ≤ 2 * Q := by
  have hb : 1 < (2 : ℕ) := by norm_num
  have hQR : 0 < Q / R := Nat.div_pos hRQ (by omega)
  have h1 : 2 ^ Nat.log 2 (Q / R) ≤ Q / R := Nat.pow_log_le_self 2 hQR.ne'
  have h2 : Q / R < 2 ^ (Nat.log 2 (Q / R) + 1) := Nat.lt_pow_succ_log_self hb (Q / R)
  have hmod : R * (Q / R) + Nat.mod Q R = Q := nat_div_add_mod Q R
  have hlt : Nat.mod Q R < R := nat_mod_lt Q (by omega)
  constructor
  · have h3 : Q < R * (Q / R + 1) := by nlinarith
    exact lt_of_lt_of_le h3 (Nat.mul_le_mul_left R (by omega))
  · have e : R * 2 ^ (Nat.log 2 (Q / R) + 1) = 2 * (R * 2 ^ Nat.log 2 (Q / R)) := by
      rw [Nat.pow_succ]
      ring
    rw [e]
    have h4 : R * 2 ^ Nat.log 2 (Q / R) ≤ Q := by
      calc R * 2 ^ Nat.log 2 (Q / R) ≤ R * (Q / R) := Nat.mul_le_mul_left R h1
        _ ≤ Q := Nat.mul_div_le Q R
    exact Nat.mul_le_mul_left 2 h4

theorem sum_shell_le (B : Finset ℕ) {R : ℕ} (hR : 1 ≤ R) {σ β : ℝ} (c K_w : ℝ)
    (_hc : 0 ≤ c) (hKw : 0 ≤ K_w) (w : ℕ → ℝ)
    (hw : ∀ n q : ℕ, R ≤ n → n ≤ q → q < 2 * n → w q ≤ K_w * (n : ℝ) ^ β)
    (hshell : ∀ n : ℕ, R ≤ n → (B.filter fun q => n ≤ q ∧ q < 2 * n).card ≤ c * (n : ℝ) ^ σ)
    {n : ℕ} (hn : R ≤ n) :
    ∑ q ∈ B.filter (fun q => n ≤ q ∧ q < 2 * n), w q ≤ c * K_w * (n : ℝ) ^ (σ + β) := by
  calc ∑ q ∈ B.filter (fun q => n ≤ q ∧ q < 2 * n), w q
      ≤ ∑ q ∈ B.filter (fun q => n ≤ q ∧ q < 2 * n), K_w * (n : ℝ) ^ β := by
        refine sum_le_sum fun q hq => ?_
        have hq' := Finset.mem_filter.mp hq
        exact hw n q hn hq'.2.1 hq'.2.2
    _ = ((B.filter fun q => n ≤ q ∧ q < 2 * n).card : ℝ) * (K_w * (n : ℝ) ^ β) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (c * (n : ℝ) ^ σ) * (K_w * (n : ℝ) ^ β) :=
        mul_le_mul_of_nonneg_right (hshell n hn) (by positivity)
    _ = c * K_w * (n : ℝ) ^ (σ + β) := by
        rw [Real.rpow_add (Nat.cast_pos.mpr (by omega : 0 < n))]
        ring

theorem sum_filter_lt_two_pow_le (B : Finset ℕ) {R : ℕ} (hR : 1 ≤ R) {σ β : ℝ}
    (c K_w : ℝ) (hc : 0 ≤ c) (hKw : 0 ≤ K_w) (w : ℕ → ℝ)
    (hw : ∀ n q : ℕ, R ≤ n → n ≤ q → q < 2 * n → w q ≤ K_w * (n : ℝ) ^ β)
    (hshell : ∀ n : ℕ, R ≤ n → (B.filter fun q => n ≤ q ∧ q < 2 * n).card ≤ c * (n : ℝ) ^ σ)
    (K : ℕ) :
    ∑ q ∈ B.filter (fun q => R ≤ q ∧ q < R * 2 ^ (K + 1)), w q
      ≤ c * K_w * ∑ k ∈ range (K + 1), ((R * 2 ^ k : ℕ) : ℝ) ^ (σ + β) := by
  induction K with
  | zero =>
    have e : R * 2 ^ (0 + 1) = 2 * R := by rw [Nat.zero_add, pow_one]; ring
    rw [e]
    calc ∑ q ∈ B.filter (fun q => R ≤ q ∧ q < 2 * R), w q
        ≤ c * K_w * ((R : ℝ) ^ (σ + β)) :=
          sum_shell_le B hR c K_w hc hKw w hw hshell (le_refl R)
      _ = c * K_w * ∑ k ∈ range (0 + 1), ((R * 2 ^ k : ℕ) : ℝ) ^ (σ + β) := by
          rw [sum_range_succ, range_zero, sum_empty, zero_add]
          simp
  | succ K ih =>
    have e : R * 2 ^ (K + 1 + 1) = 2 * (R * 2 ^ (K + 1)) := by rw [Nat.pow_succ]; ring
    rw [e]
    have hRn : R ≤ R * 2 ^ (K + 1) := Nat.le_mul_of_pos_right R (by positivity)
    have hsplit : B.filter (fun q => R ≤ q ∧ q < 2 * (R * 2 ^ (K + 1)))
        = B.filter (fun q => R ≤ q ∧ q < R * 2 ^ (K + 1)) ∪
            B.filter (fun q => R * 2 ^ (K + 1) ≤ q ∧ q < 2 * (R * 2 ^ (K + 1))) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hB, h₁, h₂⟩
        rcases le_or_gt (R * 2 ^ (K + 1)) q with h | h
        · exact Or.inr ⟨hB, h, h₂⟩
        · exact Or.inl ⟨hB, h₁, h⟩
      · rintro (⟨hB, h₁, h₂⟩ | ⟨hB, h₁, h₂⟩)
        · exact ⟨hB, h₁, by omega⟩
        · exact ⟨hB, by omega, h₂⟩
    have hdisj : Disjoint (B.filter (fun q => R ≤ q ∧ q < R * 2 ^ (K + 1)))
        (B.filter (fun q => R * 2 ^ (K + 1) ≤ q ∧ q < 2 * (R * 2 ^ (K + 1)))) := by
      refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
      have h1' := Finset.mem_filter.mp h1
      have h2' := Finset.mem_filter.mp h2
      omega
    rw [hsplit, sum_union hdisj]
    have hstep := sum_shell_le B hR c K_w hc hKw w hw hshell hRn
    calc ∑ q ∈ B.filter (fun q => R ≤ q ∧ q < R * 2 ^ (K + 1)), w q
          + ∑ q ∈ B.filter (fun q => R * 2 ^ (K + 1) ≤ q ∧ q < 2 * (R * 2 ^ (K + 1))), w q
        ≤ c * K_w * ∑ k ∈ range (K + 1), ((R * 2 ^ k : ℕ) : ℝ) ^ (σ + β)
            + c * K_w * ((R * 2 ^ (K + 1) : ℕ) : ℝ) ^ (σ + β) := by
          exact add_le_add ih hstep
      _ = c * K_w * ∑ k ∈ range (K + 1 + 1), ((R * 2 ^ k : ℕ) : ℝ) ^ (σ + β) := by
          conv_rhs => rw [sum_range_succ]
          ring

theorem sum_filter_weight_le_of_pos (B : Finset ℕ) {R Q Y : ℕ} (hR : 1 ≤ R) (hRQ : R ≤ Q)
    (hQY : Q ≤ Y) {σ β : ℝ} (c K_w : ℝ) (hc : 0 ≤ c) (hKw : 0 ≤ K_w) (w : ℕ → ℝ)
    (hw0 : ∀ q, 0 ≤ w q)
    (hw : ∀ n q : ℕ, R ≤ n → n ≤ q → q < 2 * n → w q ≤ K_w * (n : ℝ) ^ β)
    (hshell : ∀ n : ℕ, R ≤ n → (B.filter fun q => n ≤ q ∧ q < 2 * n).card ≤ c * (n : ℝ) ^ σ)
    (hs : 0 < σ + β) :
    ∑ q ∈ B.filter (fun q => R ≤ q ∧ q < Q), w q
      ≤ c * K_w * ((2 * Y : ℕ) : ℝ) ^ (σ + β) / ((2 : ℝ) ^ (σ + β) - 1) := by
  obtain ⟨hcover, hN⟩ := dyadic_cover R Q hR hRQ
  have hsub : B.filter (fun q => R ≤ q ∧ q < Q)
      ⊆ B.filter (fun q => R ≤ q ∧ q < R * 2 ^ (Nat.log 2 (Q / R) + 1)) := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hq'.1, hq'.2.1, lt_trans hq'.2.2 hcover⟩
  have hNle : ((R * 2 ^ (Nat.log 2 (Q / R) + 1) : ℕ) : ℝ) ≤ ((2 * Y : ℕ) : ℝ) := by
    exact_mod_cast le_trans hN (Nat.mul_le_mul_left 2 hQY)
  have hden : 0 < (2 : ℝ) ^ (σ + β) - 1 := by linarith [one_lt_two_pow hs]
  calc ∑ q ∈ B.filter (fun q => R ≤ q ∧ q < Q), w q
      ≤ ∑ q ∈ B.filter (fun q => R ≤ q ∧ q < R * 2 ^ (Nat.log 2 (Q / R) + 1)), w q :=
        sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hw0 q
    _ ≤ c * K_w * ∑ k ∈ range (Nat.log 2 (Q / R) + 1), ((R * 2 ^ k : ℕ) : ℝ) ^ (σ + β) :=
        sum_filter_lt_two_pow_le B hR c K_w hc hKw w hw hshell _
    _ ≤ c * K_w * (((R * 2 ^ (Nat.log 2 (Q / R) + 1) : ℕ) : ℝ) ^ (σ + β)
        / ((2 : ℝ) ^ (σ + β) - 1)) :=
        mul_le_mul_of_nonneg_left (shell_rpow_sum_le_of_pos hs _) (by positivity)
    _ ≤ c * K_w * (((2 * Y : ℕ) : ℝ) ^ (σ + β) / ((2 : ℝ) ^ (σ + β) - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hNle hs.le) hden.le
    _ = c * K_w * ((2 * Y : ℕ) : ℝ) ^ (σ + β) / ((2 : ℝ) ^ (σ + β) - 1) := by ring

theorem sum_filter_weight_le_of_neg (B : Finset ℕ) {R Q : ℕ} (hR : 1 ≤ R) (hRQ : R ≤ Q)
    {σ β : ℝ} (c K_w : ℝ) (hc : 0 ≤ c) (hKw : 0 ≤ K_w) (w : ℕ → ℝ) (hw0 : ∀ q, 0 ≤ w q)
    (hw : ∀ n q : ℕ, R ≤ n → n ≤ q → q < 2 * n → w q ≤ K_w * (n : ℝ) ^ β)
    (hshell : ∀ n : ℕ, R ≤ n → (B.filter fun q => n ≤ q ∧ q < 2 * n).card ≤ c * (n : ℝ) ^ σ)
    (hs : σ + β < 0) :
    ∑ q ∈ B.filter (fun q => R ≤ q ∧ q < Q), w q
      ≤ c * K_w * (R : ℝ) ^ (σ + β) / (1 - (2 : ℝ) ^ (σ + β)) := by
  have hcover := (dyadic_cover R Q hR hRQ).1
  have hsub : B.filter (fun q => R ≤ q ∧ q < Q)
      ⊆ B.filter (fun q => R ≤ q ∧ q < R * 2 ^ (Nat.log 2 (Q / R) + 1)) := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hq'.1, hq'.2.1, lt_trans hq'.2.2 hcover⟩
  calc ∑ q ∈ B.filter (fun q => R ≤ q ∧ q < Q), w q
      ≤ ∑ q ∈ B.filter (fun q => R ≤ q ∧ q < R * 2 ^ (Nat.log 2 (Q / R) + 1)), w q :=
        sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hw0 q
    _ ≤ c * K_w * ∑ k ∈ range (Nat.log 2 (Q / R) + 1), ((R * 2 ^ k : ℕ) : ℝ) ^ (σ + β) :=
        sum_filter_lt_two_pow_le B hR c K_w hc hKw w hw hshell _
    _ ≤ c * K_w * ((R : ℝ) ^ (σ + β) / (1 - (2 : ℝ) ^ (σ + β))) :=
        mul_le_mul_of_nonneg_left (shell_rpow_sum_le_of_neg hs _) (by positivity)
    _ = c * K_w * (R : ℝ) ^ (σ + β) / (1 - (2 : ℝ) ^ (σ + β)) := by ring

theorem sum_pow_nat_le (B : Finset ℕ) {R Q : ℕ} (hR : 1 ≤ R) (hRQ : R ≤ Q)
    {δ : ℝ} (hδ1 : δ < 1) (C4 : ℝ) (hC4 : 0 ≤ C4) (p : ℕ)
    (hshell : ∀ n : ℕ, R ≤ n →
      (B.filter fun q => n ≤ q ∧ q < 2 * n).card ≤ C4 * (n : ℝ) ^ (1 - δ)) :
    ∑ q ∈ B.filter (fun q => R ≤ q ∧ q ≤ Q), (q : ℝ) ^ p
      ≤ C4 * (2 : ℝ) ^ p * ((4 * Q : ℕ) : ℝ) ^ ((p + 1 : ℕ) - δ)
          / ((2 : ℝ) ^ ((p + 1 : ℕ) - δ) - 1) := by
  have hQ1 : Q + 1 ≤ 2 * Q := by omega
  have hSeq : (B.filter fun q => R ≤ q ∧ q ≤ Q) = B.filter (fun q => R ≤ q ∧ q < Q + 1) := by
    ext q
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by omega⟩
  rw [hSeq]
  have hs : 0 < (1 - δ) + (p : ℝ) := by
    have h1δ : 0 < 1 - δ := by linarith
    positivity
  have h := sum_filter_weight_le_of_pos (K_w := (2 : ℝ) ^ p) (β := (p : ℝ)) B hR
    (le_trans hRQ (Nat.le_add_right Q 1)) hQ1 C4 hC4 (by positivity)
    (fun q => (q : ℝ) ^ p) (fun q => by positivity)
    (fun n q _ _ h2 => by
      have hq : (q : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast Nat.le_of_lt h2
      calc (q : ℝ) ^ p ≤ (2 * (n : ℝ)) ^ p := pow_le_pow_left₀ (Nat.cast_nonneg q) hq p
        _ = (2 : ℝ) ^ p * (n : ℝ) ^ (p : ℝ) := by rw [mul_pow, Real.rpow_natCast])
    hshell hs
  have he1 : (1 - δ) + (p : ℝ) = ((p + 1 : ℕ) : ℝ) - δ := by push_cast; ring
  have he2 : ((2 * (2 * Q) : ℕ) : ℝ) = ((4 * Q : ℕ) : ℝ) := by push_cast; ring
  rwa [he1, he2] at h

theorem sum_ratio_le_of_uniform_L (B : Finset ℕ) {R Q : ℕ} (hR : 1 ≤ R) (hRQ : R ≤ Q)
    {δ : ℝ} (hδ0 : 0 < δ) (C4 L : ℝ) (hC4 : 0 ≤ C4) (hL : 0 ≤ L)
    (hshell : ∀ n : ℕ, R ≤ n →
      (B.filter fun q => n ≤ q ∧ q < 2 * n).card ≤ C4 * (n : ℝ) ^ (1 - δ))
    (hratio : ∀ q ∈ B.filter (fun q => R ≤ q ∧ q ≤ Q), (q : ℝ) / (Nat.totient q : ℝ) ≤ L) :
    ∑ q ∈ B.filter (fun q => R ≤ q ∧ q ≤ Q), ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ)
      ≤ C4 * L * (R : ℝ) ^ (-δ) / (1 - (2 : ℝ) ^ (-δ)) := by
  have hSeq : (B.filter fun q => R ≤ q ∧ q ≤ Q) = B.filter (fun q => R ≤ q ∧ q < Q + 1) := by
    ext q
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by omega⟩
  have h := sum_filter_weight_le_of_neg (K_w := L) (β := -(1 : ℝ)) B hR
    (le_trans hRQ (Nat.le_add_right Q 1)) C4 hC4 hL
    (fun q => if q ∈ B.filter (fun q => R ≤ q ∧ q ≤ Q)
      then ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ) else 0)
    (fun q => by split_ifs <;> positivity)
    (fun n q hn h₁ _ => by
      split_ifs with hq
      · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have e : L / (n : ℝ) = L * (n : ℝ) ^ (-(1 : ℝ)) := by
          rw [Real.rpow_neg hn0.le (1 : ℝ), Real.rpow_one, div_eq_mul_inv]
        refine (div_le_div_of_nonneg_right (hratio q hq) (Nat.cast_nonneg q)).trans ?_
        exact (div_le_div_of_nonneg_left hL hn0 (Nat.cast_le.mpr h₁)).trans_eq e
      · exact mul_nonneg hL (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    hshell (by linarith)
  have he : (1 - δ) + -(1 : ℝ) = -δ := by ring
  rw [he, ← hSeq] at h
  refine le_trans (le_of_eq ?_) h
  exact Finset.sum_congr rfl fun q hq => by simp only [hq, ↓reduceIte]

/-- Shellwise `log Q`-free bound for `∑ (q / φ(q)) / q` on `B ∩ [R, Q)`:
uses `q / φ(q) ≤ (1 + 4 / δ) * q ^ (δ / 2)` inside each dyadic shell so the bound
depends ONLY on `R ^ (-(δ / 2))` and NEVER on `Q`. -/
theorem sum_ratio_lt_le_of_rpow_shell (B : Finset ℕ) {R Q : ℕ} (hR : 1 ≤ R) (hRQ : R ≤ Q)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (C4 : ℝ) (hC4 : 0 ≤ C4)
    (hshell : ∀ n : ℕ, R ≤ n →
      (B.filter fun q => n ≤ q ∧ q < 2 * n).card ≤ C4 * (n : ℝ) ^ (1 - δ)) :
    ∑ q ∈ B.filter (fun q => R ≤ q ∧ q < Q), ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ)
      ≤ C4 * (1 + 4 / δ) * (R : ℝ) ^ (-(δ / 2)) / (1 - (2 : ℝ) ^ (-(δ / 2))) := by
  set S := B.filter (fun q => R ≤ q ∧ q < Q)
  have hneg : (1 - δ) + (δ / 2 - 1) < 0 := by linarith
  have hw_bound : ∀ n q : ℕ, R ≤ n → n ≤ q → q < 2 * n →
      (if q ∈ S then ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ) else 0)
        ≤ (1 + 4 / δ) * (n : ℝ) ^ (δ / 2 - 1) := by
    intro n q hn hnq _
    split_ifs with hq
    · have hq1 : 1 ≤ q := by omega
      have hn1 : 1 ≤ n := by omega
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hdiv := div_totient_le q hq1
      have hlog := nat_log2_add_one_le_rpow hq1 (show 0 < δ / 2 by positivity)
      have h4 : 1 + 2 / (δ / 2) = 1 + 4 / δ := by field_simp [hδ0.ne']; ring
      rw [h4] at hlog
      have hq_exp : ((q : ℝ) ^ (δ / 2)) / (q : ℝ) = (q : ℝ) ^ (δ / 2 - 1) := by
        rw [Real.rpow_sub hqpos, Real.rpow_one]
      have hmono : (q : ℝ) ^ (δ / 2 - 1) ≤ (n : ℝ) ^ (δ / 2 - 1) :=
        Real.rpow_le_rpow_of_nonpos hnpos (by exact_mod_cast hnq) (by linarith)
      calc ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ)
          ≤ ((1 + 4 / δ) * (q : ℝ) ^ (δ / 2)) / (q : ℝ) :=
            div_le_div_of_nonneg_right (hdiv.trans hlog) hqpos.le
        _ = (1 + 4 / δ) * ((q : ℝ) ^ (δ / 2) / (q : ℝ)) := by ring
        _ = (1 + 4 / δ) * (q : ℝ) ^ (δ / 2 - 1) := by rw [hq_exp]
        _ ≤ (1 + 4 / δ) * (n : ℝ) ^ (δ / 2 - 1) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hsum_neg := sum_filter_weight_le_of_neg B hR hRQ C4 (1 + 4 / δ) hC4 (by positivity)
    (fun q => if q ∈ S then ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ) else 0)
    (fun q => by split_ifs <;> positivity) hw_bound hshell hneg
  have hexp : (1 - δ) + (δ / 2 - 1) = -(δ / 2) := by ring
  rw [hexp] at hsum_neg
  refine le_trans (le_of_eq ?_) hsum_neg
  exact Finset.sum_congr rfl fun q hq => by
    have hqS : q ∈ S := hq
    simp only [hqS, ↓reduceIte]

/-- Shellwise `log Q`-free bound for `∑ (q / φ(q)) / q` on `B ∩ [R, Q]`. -/
theorem sum_ratio_le_of_rpow_shell (B : Finset ℕ) {R Q : ℕ} (hR : 1 ≤ R) (hRQ : R ≤ Q)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (C4 : ℝ) (hC4 : 0 ≤ C4)
    (hshell : ∀ n : ℕ, R ≤ n →
      (B.filter fun q => n ≤ q ∧ q < 2 * n).card ≤ C4 * (n : ℝ) ^ (1 - δ)) :
    ∑ q ∈ B.filter (fun q => R ≤ q ∧ q ≤ Q), ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ)
      ≤ C4 * (1 + 4 / δ) * (R : ℝ) ^ (-(δ / 2)) / (1 - (2 : ℝ) ^ (-(δ / 2))) := by
  have hSeq : (B.filter fun q => R ≤ q ∧ q ≤ Q) = B.filter (fun q => R ≤ q ∧ q < Q + 1) := by
    ext q
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by omega⟩
  rw [hSeq]
  exact sum_ratio_lt_le_of_rpow_shell B hR (le_trans hRQ (Nat.le_add_right Q 1))
    hδ0 hδ1 C4 hC4 hshell

/-! ### 5. Parameterized 4-Term Full-Band Dyadic-Shell Trace -/

/-- Per-shell relaxation helper for the 4-term full-band trace. -/
theorem full_band_relax_sum (B : Finset ℕ) {R Q H : ℕ}
    (hR : 1 ≤ R) (hRQ : R ≤ Q) (hQH : Q ^ 2 ≤ H)
    {M_res M_coh C_off1 C_off2 : ℝ}
    (hMres : 0 ≤ M_res) (hCoff1 : 0 ≤ C_off1) (hCoff2 : 0 ≤ C_off2)
    (E : ℕ → ℝ)
    (hE : ∀ q ∈ B.filter (fun q => R ≤ q ∧ q ≤ Q),
      E q ≤ M_res / Real.sqrt (H : ℝ)
          + M_coh * (((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ))
          + C_off1 * (q : ℝ) ^ 4 / Real.sqrt (H : ℝ)
          + C_off2 * (q : ℝ) ^ 5 / (H : ℝ)) :
    ∑ q ∈ B.filter (fun q => R ≤ q ∧ q ≤ Q), E q
      ≤ (M_res / (Q : ℝ)) * ((B.filter (fun q => R ≤ q ∧ q ≤ Q)).card : ℝ)
        + M_coh * (∑ q ∈ B.filter (fun q => R ≤ q ∧ q ≤ Q),
            ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ))
        + (C_off1 / (Q : ℝ)) * (∑ q ∈ B.filter (fun q => R ≤ q ∧ q ≤ Q), (q : ℝ) ^ 4)
        + (C_off2 / (Q : ℝ) ^ 2) * (∑ q ∈ B.filter (fun q => R ≤ q ∧ q ≤ Q), (q : ℝ) ^ 5) := by
  set S := B.filter (fun q => R ≤ q ∧ q ≤ Q)
  have hQ1 : 1 ≤ Q := by omega
  have hH1 : 1 ≤ H := le_trans (by nlinarith : 1 ≤ Q ^ 2) hQH
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hsHpos : (0 : ℝ) < Real.sqrt (H : ℝ) := Real.sqrt_pos.2 hHpos
  have hQleH : (Q : ℝ) ≤ Real.sqrt (H : ℝ) :=
    (Real.le_sqrt hQpos.le hHpos.le).mpr (by exact_mod_cast hQH)
  have hinv1 : (Real.sqrt (H : ℝ))⁻¹ ≤ (Q : ℝ)⁻¹ := (inv_le_inv₀ hsHpos hQpos).mpr hQleH
  have hinv2 : (H : ℝ)⁻¹ ≤ ((Q : ℝ) ^ 2)⁻¹ :=
    (inv_le_inv₀ hHpos (sq_pos_of_pos hQpos)).mpr (by exact_mod_cast hQH)
  have hper : ∀ q ∈ S,
      E q ≤ M_res / (Q : ℝ)
          + M_coh * (((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ))
          + (C_off1 / (Q : ℝ)) * (q : ℝ) ^ 4
          + (C_off2 / (Q : ℝ) ^ 2) * (q : ℝ) ^ 5 := by
    intro q hq
    have he := hE q hq
    have e1 : M_res / Real.sqrt (H : ℝ) ≤ M_res / (Q : ℝ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv1 hMres
    have e3 : C_off1 * (q : ℝ) ^ 4 / Real.sqrt (H : ℝ) ≤ (C_off1 / (Q : ℝ)) * (q : ℝ) ^ 4 := by
      calc C_off1 * (q : ℝ) ^ 4 / Real.sqrt (H : ℝ)
          = (C_off1 * (q : ℝ) ^ 4) * (Real.sqrt (H : ℝ))⁻¹ := by ring
        _ ≤ (C_off1 * (q : ℝ) ^ 4) * (Q : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hinv1 (by positivity)
        _ = (C_off1 / (Q : ℝ)) * (q : ℝ) ^ 4 := by ring
    have e4 : C_off2 * (q : ℝ) ^ 5 / (H : ℝ) ≤ (C_off2 / (Q : ℝ) ^ 2) * (q : ℝ) ^ 5 := by
      calc C_off2 * (q : ℝ) ^ 5 / (H : ℝ)
          = (C_off2 * (q : ℝ) ^ 5) * (H : ℝ)⁻¹ := by ring
        _ ≤ (C_off2 * (q : ℝ) ^ 5) * ((Q : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv2 (by positivity)
        _ = (C_off2 / (Q : ℝ) ^ 2) * (q : ℝ) ^ 5 := by ring
    linarith
  calc ∑ q ∈ S, E q
      ≤ ∑ q ∈ S, (M_res / (Q : ℝ)
          + M_coh * (((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ))
          + (C_off1 / (Q : ℝ)) * (q : ℝ) ^ 4
          + (C_off2 / (Q : ℝ) ^ 2) * (q : ℝ) ^ 5) := Finset.sum_le_sum hper
    _ = (M_res / (Q : ℝ)) * (S.card : ℝ)
        + M_coh * (∑ q ∈ S, ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ))
        + (C_off1 / (Q : ℝ)) * (∑ q ∈ S, (q : ℝ) ^ 4)
        + (C_off2 / (Q : ℝ) ^ 2) * (∑ q ∈ S, (q : ℝ) ^ 5) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        ring

/-- Deterministic 4-term full-band dyadic-shell trace bound with exact `R ^ (-δ)` coherent
exponent (and `Nat.log 2 Q + 1` factor from `div_totient_le`). -/
theorem total_energy_full_band_le (B : Finset ℕ) {R Q H : ℕ}
    (hR : 1 ≤ R) (hRQ : R ≤ Q) (hQH : Q ^ 2 ≤ H)
    {δ C4 M_res M_coh C_off1 C_off2 : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC4 : 0 ≤ C4)
    (hMres : 0 ≤ M_res) (hMcoh : 0 ≤ M_coh) (hCoff1 : 0 ≤ C_off1) (hCoff2 : 0 ≤ C_off2)
    (E : ℕ → ℝ)
    (hE : ∀ q ∈ B.filter (fun q => R ≤ q ∧ q ≤ Q),
      E q ≤ M_res / Real.sqrt (H : ℝ)
          + M_coh * (((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ))
          + C_off1 * (q : ℝ) ^ 4 / Real.sqrt (H : ℝ)
          + C_off2 * (q : ℝ) ^ 5 / (H : ℝ))
    (hshell : ∀ n : ℕ, R ≤ n →
      (B.filter fun q => n ≤ q ∧ q < 2 * n).card ≤ C4 * (n : ℝ) ^ (1 - δ)) :
    ∑ q ∈ B.filter (fun q => R ≤ q ∧ q ≤ Q), E q
      ≤ M_res * C4 * (4 : ℝ) ^ (1 - δ) / ((2 : ℝ) ^ (1 - δ) - 1) * (Q : ℝ) ^ (-δ)
        + M_coh * C4 * ((Nat.log 2 Q : ℝ) + 1) / (1 - (2 : ℝ) ^ (-δ)) * (R : ℝ) ^ (-δ)
        + (16 * C_off1) * C4 * (4 : ℝ) ^ (5 - δ) / ((2 : ℝ) ^ (5 - δ) - 1) * (Q : ℝ) ^ (4 - δ)
        + (32 * C_off2) * C4 * (4 : ℝ) ^ (6 - δ) / ((2 : ℝ) ^ (6 - δ) - 1)
            * (Q : ℝ) ^ (4 - δ) := by
  set S := B.filter (fun q => R ≤ q ∧ q ≤ Q)
  have hQ1 : 1 ≤ Q := by omega
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hrelax := full_band_relax_sum B hR hRQ hQH hMres hCoff1 hCoff2 E hE
  have hb0 : (S.card : ℝ) ≤ C4 * ((4 * Q : ℕ) : ℝ) ^ (1 - δ) / ((2 : ℝ) ^ (1 - δ) - 1) := by
    have h := sum_pow_nat_le B hR hRQ hδ1 C4 hC4 0 hshell
    simpa [S, Finset.sum_const, nsmul_eq_mul] using h
  have hb1 : (M_res / (Q : ℝ)) * (S.card : ℝ)
      ≤ M_res * C4 * (4 : ℝ) ^ (1 - δ) / ((2 : ℝ) ^ (1 - δ) - 1) * (Q : ℝ) ^ (-δ) := by
    have hmul := mul_le_mul_of_nonneg_left hb0 (div_nonneg hMres hQpos.le)
    refine hmul.trans_eq ?_
    have h4Q : ((4 * Q : ℕ) : ℝ) ^ (1 - δ) = (4 : ℝ) ^ (1 - δ) * (Q : ℝ) * (Q : ℝ) ^ (-δ) := by
      push_cast
      rw [Real.mul_rpow (by norm_num) hQpos.le,
        show (1 - δ : ℝ) = 1 + (-δ) by ring, Real.rpow_add hQpos, Real.rpow_one]
      ring
    rw [h4Q]
    have hd : (2 : ℝ) ^ (1 - δ) - 1 ≠ 0 := by linarith [one_lt_two_pow (show 0 < 1 - δ by linarith)]
    field_simp [hQpos.ne', hd]
  have hratio : ∀ q ∈ S, (q : ℝ) / (Nat.totient q : ℝ) ≤ (Nat.log 2 Q : ℝ) + 1 := by
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    have h1 := div_totient_le q (by omega)
    have h2 : (Nat.log 2 q : ℝ) ≤ (Nat.log 2 Q : ℝ) := by exact_mod_cast Nat.log_mono_right hq'.2
    linarith
  have hb2 : M_coh * (∑ q ∈ S, ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ))
      ≤ M_coh * C4 * ((Nat.log 2 Q : ℝ) + 1) / (1 - (2 : ℝ) ^ (-δ)) * (R : ℝ) ^ (-δ) := by
    have h := sum_ratio_le_of_uniform_L B hR hRQ hδ0 C4 ((Nat.log 2 Q : ℝ) + 1)
      hC4 (by positivity) hshell hratio
    have hmul := mul_le_mul_of_nonneg_left h hMcoh
    refine hmul.trans_eq ?_
    ring
  have hb3 : (C_off1 / (Q : ℝ)) * (∑ q ∈ S, (q : ℝ) ^ 4)
      ≤ (16 * C_off1) * C4 * (4 : ℝ) ^ (5 - δ) / ((2 : ℝ) ^ (5 - δ) - 1) * (Q : ℝ) ^ (4 - δ) := by
    have h := sum_pow_nat_le B hR hRQ hδ1 C4 hC4 4 hshell
    have hmul := mul_le_mul_of_nonneg_left h (div_nonneg hCoff1 hQpos.le)
    refine hmul.trans_eq ?_
    have h4Q : ((4 * Q : ℕ) : ℝ) ^ (((4 + 1 : ℕ) : ℝ) - δ)
        = (4 : ℝ) ^ (5 - δ) * (Q : ℝ) ^ (4 - δ) * (Q : ℝ) := by
      push_cast
      rw [Real.mul_rpow (by norm_num) hQpos.le,
        show (5 - δ : ℝ) = (4 - δ) + 1 by ring, Real.rpow_add hQpos, Real.rpow_one]
      ring
    rw [h4Q]
    have h5 : (((4 + 1 : ℕ) : ℝ) - δ) = 5 - δ := by norm_num
    rw [h5]
    have hd : (2 : ℝ) ^ (5 - δ) - 1 ≠ 0 := by linarith [one_lt_two_pow (show 0 < 5 - δ by linarith)]
    field_simp [hQpos.ne', hd]
    ring
  have hb4 : (C_off2 / (Q : ℝ) ^ 2) * (∑ q ∈ S, (q : ℝ) ^ 5)
      ≤ (32 * C_off2) * C4 * (4 : ℝ) ^ (6 - δ) / ((2 : ℝ) ^ (6 - δ) - 1) * (Q : ℝ) ^ (4 - δ) := by
    have h := sum_pow_nat_le B hR hRQ hδ1 C4 hC4 5 hshell
    have hmul := mul_le_mul_of_nonneg_left h (div_nonneg hCoff2 (sq_nonneg (Q : ℝ)))
    refine hmul.trans_eq ?_
    have h4Q : ((4 * Q : ℕ) : ℝ) ^ (((5 + 1 : ℕ) : ℝ) - δ)
        = (4 : ℝ) ^ (6 - δ) * (Q : ℝ) ^ (4 - δ) * (Q : ℝ) ^ 2 := by
      push_cast
      rw [Real.mul_rpow (by norm_num) hQpos.le,
        show (6 - δ : ℝ) = (4 - δ) + 2 by ring, Real.rpow_add hQpos, Real.rpow_two]
      ring
    rw [h4Q]
    have h6 : (((5 + 1 : ℕ) : ℝ) - δ) = 6 - δ := by norm_num
    rw [h6]
    have hd : (2 : ℝ) ^ (6 - δ) - 1 ≠ 0 := by linarith [one_lt_two_pow (show 0 < 6 - δ by linarith)]
    field_simp [hQpos.ne', hd]
    ring
  linarith

/-- Deterministic 4-term full-band dyadic-shell trace bound with `log Q`-free coherent term
`M_coh * C4 * (1 + 4 / δ) / (1 - 2 ^ (-(δ / 2))) * R ^ (-(δ / 2))`, allowing `R` to be
held at a fixed constant `Q₀` independent of `Q` and `N`. -/
theorem total_energy_full_band_rpow_le (B : Finset ℕ) {R Q H : ℕ}
    (hR : 1 ≤ R) (hRQ : R ≤ Q) (hQH : Q ^ 2 ≤ H)
    {δ C4 M_res M_coh C_off1 C_off2 : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC4 : 0 ≤ C4)
    (hMres : 0 ≤ M_res) (hMcoh : 0 ≤ M_coh) (hCoff1 : 0 ≤ C_off1) (hCoff2 : 0 ≤ C_off2)
    (E : ℕ → ℝ)
    (hE : ∀ q ∈ B.filter (fun q => R ≤ q ∧ q ≤ Q),
      E q ≤ M_res / Real.sqrt (H : ℝ)
          + M_coh * (((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ))
          + C_off1 * (q : ℝ) ^ 4 / Real.sqrt (H : ℝ)
          + C_off2 * (q : ℝ) ^ 5 / (H : ℝ))
    (hshell : ∀ n : ℕ, R ≤ n →
      (B.filter fun q => n ≤ q ∧ q < 2 * n).card ≤ C4 * (n : ℝ) ^ (1 - δ)) :
    ∑ q ∈ B.filter (fun q => R ≤ q ∧ q ≤ Q), E q
      ≤ M_res * C4 * (4 : ℝ) ^ (1 - δ) / ((2 : ℝ) ^ (1 - δ) - 1) * (Q : ℝ) ^ (-δ)
        + M_coh * C4 * (1 + 4 / δ) / (1 - (2 : ℝ) ^ (-(δ / 2))) * (R : ℝ) ^ (-(δ / 2))
        + (16 * C_off1) * C4 * (4 : ℝ) ^ (5 - δ) / ((2 : ℝ) ^ (5 - δ) - 1) * (Q : ℝ) ^ (4 - δ)
        + (32 * C_off2) * C4 * (4 : ℝ) ^ (6 - δ) / ((2 : ℝ) ^ (6 - δ) - 1)
            * (Q : ℝ) ^ (4 - δ) := by
  set S := B.filter (fun q => R ≤ q ∧ q ≤ Q)
  have hQ1 : 1 ≤ Q := by omega
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hrelax := full_band_relax_sum B hR hRQ hQH hMres hCoff1 hCoff2 E hE
  have hb0 : (S.card : ℝ) ≤ C4 * ((4 * Q : ℕ) : ℝ) ^ (1 - δ) / ((2 : ℝ) ^ (1 - δ) - 1) := by
    have h := sum_pow_nat_le B hR hRQ hδ1 C4 hC4 0 hshell
    simpa [S, Finset.sum_const, nsmul_eq_mul] using h
  have hb1 : (M_res / (Q : ℝ)) * (S.card : ℝ)
      ≤ M_res * C4 * (4 : ℝ) ^ (1 - δ) / ((2 : ℝ) ^ (1 - δ) - 1) * (Q : ℝ) ^ (-δ) := by
    have hmul := mul_le_mul_of_nonneg_left hb0 (div_nonneg hMres hQpos.le)
    refine hmul.trans_eq ?_
    have h4Q : ((4 * Q : ℕ) : ℝ) ^ (1 - δ) = (4 : ℝ) ^ (1 - δ) * (Q : ℝ) * (Q : ℝ) ^ (-δ) := by
      push_cast
      rw [Real.mul_rpow (by norm_num) hQpos.le,
        show (1 - δ : ℝ) = 1 + (-δ) by ring, Real.rpow_add hQpos, Real.rpow_one]
      ring
    rw [h4Q]
    have hd : (2 : ℝ) ^ (1 - δ) - 1 ≠ 0 := by linarith [one_lt_two_pow (show 0 < 1 - δ by linarith)]
    field_simp [hQpos.ne', hd]
  have hb2 : M_coh * (∑ q ∈ S, ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ))
      ≤ M_coh * C4 * (1 + 4 / δ) / (1 - (2 : ℝ) ^ (-(δ / 2))) * (R : ℝ) ^ (-(δ / 2)) := by
    have h := sum_ratio_le_of_rpow_shell B hR hRQ hδ0 hδ1 C4 hC4 hshell
    have hmul := mul_le_mul_of_nonneg_left h hMcoh
    refine hmul.trans_eq ?_
    ring
  have hb3 : (C_off1 / (Q : ℝ)) * (∑ q ∈ S, (q : ℝ) ^ 4)
      ≤ (16 * C_off1) * C4 * (4 : ℝ) ^ (5 - δ) / ((2 : ℝ) ^ (5 - δ) - 1) * (Q : ℝ) ^ (4 - δ) := by
    have h := sum_pow_nat_le B hR hRQ hδ1 C4 hC4 4 hshell
    have hmul := mul_le_mul_of_nonneg_left h (div_nonneg hCoff1 hQpos.le)
    refine hmul.trans_eq ?_
    have h4Q : ((4 * Q : ℕ) : ℝ) ^ (((4 + 1 : ℕ) : ℝ) - δ)
        = (4 : ℝ) ^ (5 - δ) * (Q : ℝ) ^ (4 - δ) * (Q : ℝ) := by
      push_cast
      rw [Real.mul_rpow (by norm_num) hQpos.le,
        show (5 - δ : ℝ) = (4 - δ) + 1 by ring, Real.rpow_add hQpos, Real.rpow_one]
      ring
    rw [h4Q]
    have h5 : (((4 + 1 : ℕ) : ℝ) - δ) = 5 - δ := by norm_num
    rw [h5]
    have hd : (2 : ℝ) ^ (5 - δ) - 1 ≠ 0 := by linarith [one_lt_two_pow (show 0 < 5 - δ by linarith)]
    field_simp [hQpos.ne', hd]
    ring
  have hb4 : (C_off2 / (Q : ℝ) ^ 2) * (∑ q ∈ S, (q : ℝ) ^ 5)
      ≤ (32 * C_off2) * C4 * (4 : ℝ) ^ (6 - δ) / ((2 : ℝ) ^ (6 - δ) - 1) * (Q : ℝ) ^ (4 - δ) := by
    have h := sum_pow_nat_le B hR hRQ hδ1 C4 hC4 5 hshell
    have hmul := mul_le_mul_of_nonneg_left h (div_nonneg hCoff2 (sq_nonneg (Q : ℝ)))
    refine hmul.trans_eq ?_
    have h4Q : ((4 * Q : ℕ) : ℝ) ^ (((5 + 1 : ℕ) : ℝ) - δ)
        = (4 : ℝ) ^ (6 - δ) * (Q : ℝ) ^ (4 - δ) * (Q : ℝ) ^ 2 := by
      push_cast
      rw [Real.mul_rpow (by norm_num) hQpos.le,
        show (6 - δ : ℝ) = (4 - δ) + 2 by ring, Real.rpow_add hQpos, Real.rpow_two]
      ring
    rw [h4Q]
    have h6 : (((5 + 1 : ℕ) : ℝ) - δ) = 6 - δ := by norm_num
    rw [h6]
    have hd : (2 : ℝ) ^ (6 - δ) - 1 ≠ 0 := by linarith [one_lt_two_pow (show 0 < 6 - δ by linarith)]
    field_simp [hQpos.ne', hd]
    ring
  linarith

/-! ### 6. Asymptotic `o(N)` Decay Theorems at the Sub-Power Scale -/

/-- Upper-range (`lowR ε N ≤ q ≤ cutQ (eta ε) N`) `o(N)` full-band trace bound:
requires shell sparsity ONLY for `n ≥ lowR ε N`. -/
theorem subpower_full_band_trace_eventually_le
    {ε δ C4 C_res C_coh C_coh0 C_off1 C_off2 κ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hC4 : 0 ≤ C4) (hCres : 0 ≤ C_res) (hCcoh : 0 ≤ C_coh) (hCcoh0 : 0 ≤ C_coh0)
    (hCoff1 : 0 ≤ C_off1) (hCoff2 : 0 ≤ C_off2) (hκ : 0 < κ)
    (B : ℕ → Finset ℕ) (E : ℕ → ℕ → ℝ)
    (hshell : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, lowR ε N ≤ n →
      ((B N).filter fun q => n ≤ q ∧ q < 2 * n).card ≤ C4 * (n : ℝ) ^ (1 - δ))
    (hE : ∀ᶠ N : ℕ in atTop,
      ∀ q ∈ (B N).filter (fun q => lowR ε N ≤ q ∧ q ≤ cutQ (eta ε) N),
        E N q ≤ C_res * (N : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 4
                  / Real.sqrt (bandH ε N : ℝ)
              + (C_coh * (N : ℝ) + C_coh0) * (((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ))
              + C_off1 * (q : ℝ) ^ 4 / Real.sqrt (bandH ε N : ℝ)
              + C_off2 * (q : ℝ) ^ 5 / (bandH ε N : ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      ∑ q ∈ (B N).filter (fun q => lowR ε N ≤ q ∧ q ≤ cutQ (eta ε) N), E N q
        ≤ κ * (N : ℝ) := by
  set η : ℝ := eta ε
  have hη : 0 < η := eta_pos ε hε
  have hη16 : η ≤ 1 / 16 := eta_le_sixteenth ε
  set A1 : ℝ := C_res * C4 * (4 : ℝ) ^ (1 - δ) / ((2 : ℝ) ^ (1 - δ) - 1)
  set A2 : ℝ := (C_coh + C_coh0) * C4 / (1 - (2 : ℝ) ^ (-δ))
  set A3 : ℝ := (16 * C_off1) * C4 * (4 : ℝ) ^ (5 - δ) / ((2 : ℝ) ^ (5 - δ) - 1)
    + (32 * C_off2) * C4 * (4 : ℝ) ^ (6 - δ) / ((2 : ℝ) ^ (6 - δ) - 1)
  have hd1 : 0 < (2 : ℝ) ^ (1 - δ) - 1 := by linarith [one_lt_two_pow (show 0 < 1 - δ by linarith)]
  have hd2 : 0 < 1 - (2 : ℝ) ^ (-δ) := by linarith [two_pow_lt_one (show -δ < 0 by linarith)]
  have hd5 : 0 < (2 : ℝ) ^ (5 - δ) - 1 := by linarith [one_lt_two_pow (show 0 < 5 - δ by linarith)]
  have hd6 : 0 < (2 : ℝ) ^ (6 - δ) - 1 := by linarith [one_lt_two_pow (show 0 < 6 - δ by linarith)]
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have hA3 : 0 ≤ A3 := by positivity
  have ht1 : ∀ᶠ N : ℕ in atTop,
      A1 * (1 + Real.log (2 * (N : ℝ))) ^ 4 * ((N : ℝ) ^ η / 2) ^ (-δ) ≤ κ / 3 := by
    have hpoly := polylog_two_mul_rpow_tendsto_zero (show 0 < δ * η by positivity)
    have hfull : Tendsto (fun N : ℕ =>
        A1 * (2 : ℝ) ^ δ * ((1 + Real.log (2 * (N : ℝ))) ^ 4 * (N : ℝ) ^ (-(δ * η))))
        atTop (nhds 0) := by
      simpa [mul_zero] using (hpoly.comp tendsto_natCast_atTop_atTop).const_mul (A1 * (2 : ℝ) ^ δ)
    filter_upwards [eventually_ge_atTop 1,
        hfull.eventually (gt_mem_nhds (by positivity : 0 < κ / 3))] with N hN hlt
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have he : ((N : ℝ) ^ η / 2) ^ (-δ) = (2 : ℝ) ^ δ * (N : ℝ) ^ (-(δ * η)) := by
      rw [Real.div_rpow (Real.rpow_nonneg hNpos.le η) (by norm_num),
        ← Real.rpow_mul hNpos.le, Real.rpow_neg (by norm_num), div_inv_eq_mul,
        show η * -δ = -(δ * η) by ring, mul_comm]
    have hEq : A1 * (1 + Real.log (2 * (N : ℝ))) ^ 4 * ((2 : ℝ) ^ δ * (N : ℝ) ^ (-(δ * η)))
        = A1 * (2 : ℝ) ^ δ * ((1 + Real.log (2 * (N : ℝ))) ^ 4 * (N : ℝ) ^ (-(δ * η))) := by ring
    rw [he, hEq]
    exact hlt.le
  have ht2 : ∀ᶠ N : ℕ in atTop,
      A2 * (1 + 2 * Real.log (N : ℝ)) * ((N : ℝ) ^ (η / 2) / 2) ^ (-δ) ≤ κ / 3 := by
    have hpos : 0 < δ * (η / 2) := by positivity
    have hlo : Tendsto (fun x : ℝ => Real.log x / x ^ (δ * (η / 2))) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop hpos).tendsto_div_nhds_zero
    have hinv : Tendsto (fun x : ℝ => x ^ (-(δ * (η / 2)))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hpos
    have hcomb : Tendsto (fun x : ℝ => x ^ (-(δ * (η / 2))) + 2 * (Real.log x / x ^ (δ * (η / 2))))
        atTop (nhds (0 + 2 * 0)) := hinv.add (hlo.const_mul 2)
    rw [mul_zero, add_zero] at hcomb
    have hfull : Tendsto (fun N : ℕ => A2 * (2 : ℝ) ^ δ
        * ((N : ℝ) ^ (-(δ * (η / 2))) + 2 * (Real.log (N : ℝ) / (N : ℝ) ^ (δ * (η / 2)))))
        atTop (nhds 0) := by
      simpa [mul_zero] using (hcomb.comp tendsto_natCast_atTop_atTop).const_mul (A2 * (2 : ℝ) ^ δ)
    filter_upwards [eventually_ge_atTop 1,
        hfull.eventually (gt_mem_nhds (by positivity : 0 < κ / 3))] with N hN hlt
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have he : ((N : ℝ) ^ (η / 2) / 2) ^ (-δ) = (2 : ℝ) ^ δ * (N : ℝ) ^ (-(δ * (η / 2))) := by
      rw [Real.div_rpow (Real.rpow_nonneg hNpos.le _) (by norm_num),
        ← Real.rpow_mul hNpos.le, Real.rpow_neg (by norm_num), div_inv_eq_mul,
        show (η / 2) * -δ = -(δ * (η / 2)) by ring, mul_comm]
    have hrew : (1 + 2 * Real.log (N : ℝ)) * (N : ℝ) ^ (-(δ * (η / 2)))
        = (N : ℝ) ^ (-(δ * (η / 2))) + 2 * (Real.log (N : ℝ) / (N : ℝ) ^ (δ * (η / 2))) := by
      rw [Real.rpow_neg hNpos.le, div_eq_mul_inv]
      ring
    rw [he]
    have hEq : A2 * (1 + 2 * Real.log (N : ℝ)) * ((2 : ℝ) ^ δ * (N : ℝ) ^ (-(δ * (η / 2))))
        = A2 * (2 : ℝ) ^ δ * ((1 + 2 * Real.log (N : ℝ)) * (N : ℝ) ^ (-(δ * (η / 2)))) := by ring
    rw [hEq, hrew]
    exact hlt.le
  have ht3 : ∀ᶠ N : ℕ in atTop,
      A3 * (N : ℝ) ^ ((4 - δ) * η) ≤ (κ / 3) * (N : ℝ) := by
    have hexp : 0 < 1 - (4 - δ) * η := by nlinarith
    have hdec : Tendsto (fun N : ℕ => A3 * (N : ℝ) ^ (-(1 - (4 - δ) * η))) atTop (nhds 0) := by
      simpa [mul_zero] using
        ((tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop).const_mul A3
    filter_upwards [eventually_ge_atTop 1,
        hdec.eventually (gt_mem_nhds (by positivity : 0 < κ / 3))] with N hN hlt
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hmul := mul_le_mul_of_nonneg_right hlt.le hNpos.le
    refine le_trans (le_of_eq ?_) hmul
    rw [mul_assoc, ← Real.rpow_add_one hNpos.ne', show -(1 - (4 - δ) * η) + 1 = (4 - δ) * η by ring]
  filter_upwards [eventually_ge_atTop 1, hshell, hE, ht1, ht2, ht3]
    with N hN1 hsh hEN h1 h2 h3
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hR1 : 1 ≤ lowR ε N := lowR_pos ε N
  have hRQ : lowR ε N ≤ cutQ η N := lowR_le_cutQ ε N
  have hlog2N0 : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hMres : 0 ≤ C_res * (N : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 4 := by positivity
  have hMcoh : 0 ≤ (C_coh + C_coh0) * (N : ℝ) := by positivity
  have hEN' : ∀ q ∈ (B N).filter (fun q => lowR ε N ≤ q ∧ q ≤ cutQ η N),
      E N q ≤ (C_res * (N : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 4) / Real.sqrt (bandH ε N : ℝ)
            + ((C_coh + C_coh0) * (N : ℝ)) * (((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ))
            + C_off1 * (q : ℝ) ^ 4 / Real.sqrt (bandH ε N : ℝ)
            + C_off2 * (q : ℝ) ^ 5 / (bandH ε N : ℝ) := by
    intro q hq
    have hqE := hEN q hq
    have hcc : C_coh * (N : ℝ) + C_coh0 ≤ (C_coh + C_coh0) * (N : ℝ) := by nlinarith
    have hcc' : (C_coh * (N : ℝ) + C_coh0) * (((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ))
        ≤ ((C_coh + C_coh0) * (N : ℝ)) * (((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ)) :=
      mul_le_mul_of_nonneg_right hcc (by positivity)
    linarith
  have htrace := total_energy_full_band_le (B N) hR1 hRQ (le_refl _) hδ0 hδ1 hC4
    hMres hMcoh hCoff1 hCoff2 (E N) hEN' hsh
  have hQ_lo : (N : ℝ) ^ η / 2 ≤ (cutQ η N : ℝ) := cutQ_ge_half_rpow η hN1
  have hR_lo : (N : ℝ) ^ (η / 2) / 2 ≤ (lowR ε N : ℝ) := lowR_ge_half_rpow ε hN1
  have hQ_hi : (cutQ η N : ℝ) ≤ (N : ℝ) ^ η := cutQ_le_rpow η hη N hN1
  have hQ_neg : (cutQ η N : ℝ) ^ (-δ) ≤ ((N : ℝ) ^ η / 2) ^ (-δ) := by
    have hpos : 0 < (N : ℝ) ^ η / 2 := by positivity
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hpos.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le hpos hQ_lo) δ)
      (Real.rpow_pos_of_pos hpos δ)).mpr (Real.rpow_le_rpow hpos.le hQ_lo hδ0.le)
  have hR_neg : (lowR ε N : ℝ) ^ (-δ) ≤ ((N : ℝ) ^ (η / 2) / 2) ^ (-δ) := by
    have hpos : 0 < (N : ℝ) ^ (η / 2) / 2 := by positivity
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hpos.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le hpos hR_lo) δ)
      (Real.rpow_pos_of_pos hpos δ)).mpr (Real.rpow_le_rpow hpos.le hR_lo hδ0.le)
  have hterm1 : C_res * (N : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 4
        * C4 * (4 : ℝ) ^ (1 - δ) / ((2 : ℝ) ^ (1 - δ) - 1) * (cutQ η N : ℝ) ^ (-δ)
      ≤ (κ / 3) * (N : ℝ) := by
    calc C_res * (N : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 4
            * C4 * (4 : ℝ) ^ (1 - δ) / ((2 : ℝ) ^ (1 - δ) - 1) * (cutQ η N : ℝ) ^ (-δ)
        = A1 * (1 + Real.log (2 * (N : ℝ))) ^ 4 * (cutQ η N : ℝ) ^ (-δ) * (N : ℝ) := by
          dsimp only [A1]
          ring
      _ ≤ A1 * (1 + Real.log (2 * (N : ℝ))) ^ 4 * ((N : ℝ) ^ η / 2) ^ (-δ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hQ_neg (by positivity)) hNpos.le
      _ ≤ (κ / 3) * (N : ℝ) := mul_le_mul_of_nonneg_right h1 hNpos.le
  have hterm2 : (C_coh + C_coh0) * (N : ℝ) * C4 * ((Nat.log 2 (cutQ η N) : ℝ) + 1)
        / (1 - (2 : ℝ) ^ (-δ)) * (lowR ε N : ℝ) ^ (-δ)
      ≤ (κ / 3) * (N : ℝ) := by
    have hlogQ : (Nat.log 2 (cutQ η N) : ℝ) + 1 ≤ 1 + 2 * Real.log (N : ℝ) := by
      have hQleN : cutQ η N ≤ N := by
        have hle1 : (cutQ η N : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          hQ_hi.trans (Real.rpow_le_rpow_of_exponent_le hN1R (by linarith))
        rw [Real.rpow_one] at hle1
        exact_mod_cast hle1
      have hQ1 : 1 ≤ cutQ η N := cutQ_pos η N
      have hnl := natLog_two_le_two_mul_log hQ1
      have hln : Real.log (cutQ η N : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast hQ1) (by exact_mod_cast hQleN)
      linarith
    have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1R
    calc (C_coh + C_coh0) * (N : ℝ) * C4 * ((Nat.log 2 (cutQ η N) : ℝ) + 1)
            / (1 - (2 : ℝ) ^ (-δ)) * (lowR ε N : ℝ) ^ (-δ)
        = A2 * ((Nat.log 2 (cutQ η N) : ℝ) + 1) * (lowR ε N : ℝ) ^ (-δ) * (N : ℝ) := by
          dsimp only [A2]
          ring
      _ ≤ A2 * (1 + 2 * Real.log (N : ℝ)) * ((N : ℝ) ^ (η / 2) / 2) ^ (-δ) * (N : ℝ) := by
          have hm1 : A2 * ((Nat.log 2 (cutQ η N) : ℝ) + 1) ≤ A2 * (1 + 2 * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogQ hA2
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hm1 hR_neg (by positivity) (by positivity)) hNpos.le
      _ ≤ (κ / 3) * (N : ℝ) := mul_le_mul_of_nonneg_right h2 hNpos.le
  have hterm34 : (16 * C_off1) * C4 * (4 : ℝ) ^ (5 - δ) / ((2 : ℝ) ^ (5 - δ) - 1)
          * (cutQ η N : ℝ) ^ (4 - δ)
        + (32 * C_off2) * C4 * (4 : ℝ) ^ (6 - δ) / ((2 : ℝ) ^ (6 - δ) - 1)
          * (cutQ η N : ℝ) ^ (4 - δ)
      ≤ (κ / 3) * (N : ℝ) := by
    have hQ4 : (cutQ η N : ℝ) ^ (4 - δ) ≤ (N : ℝ) ^ ((4 - δ) * η) := by
      calc (cutQ η N : ℝ) ^ (4 - δ)
          ≤ ((N : ℝ) ^ η) ^ (4 - δ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hQ_hi (by linarith)
        _ = (N : ℝ) ^ ((4 - δ) * η) := by rw [← Real.rpow_mul hNpos.le, mul_comm η]
    calc (16 * C_off1) * C4 * (4 : ℝ) ^ (5 - δ) / ((2 : ℝ) ^ (5 - δ) - 1)
            * (cutQ η N : ℝ) ^ (4 - δ)
          + (32 * C_off2) * C4 * (4 : ℝ) ^ (6 - δ) / ((2 : ℝ) ^ (6 - δ) - 1)
            * (cutQ η N : ℝ) ^ (4 - δ)
        = A3 * (cutQ η N : ℝ) ^ (4 - δ) := by dsimp only [A3]; ring
      _ ≤ A3 * (N : ℝ) ^ ((4 - δ) * η) := mul_le_mul_of_nonneg_left hQ4 hA3
      _ ≤ (κ / 3) * (N : ℝ) := h3
  linarith

/-- Unified constant-`Q₀` `o(N)` full-band trace bound over `[Q₀, cutQ (eta ε) N]`:
chooses a constant `Q₀ ≥ 2` independent of `N`, `B`, `E` via the shellwise `log Q`-free
coherent bound `total_energy_full_band_rpow_le`. -/
theorem subpower_dyadic_trace_eventually_le
    {ε δ C4 C_res C_coh C_coh0 C_off1 C_off2 κ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hC4 : 0 ≤ C4) (hCres : 0 ≤ C_res) (hCcoh : 0 ≤ C_coh) (hCcoh0 : 0 ≤ C_coh0)
    (hCoff1 : 0 ≤ C_off1) (hCoff2 : 0 ≤ C_off2) (hκ : 0 < κ) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧
      ∀ (B : ℕ → Finset ℕ) (E : ℕ → ℕ → ℝ),
        (∀ᶠ N : ℕ in atTop, ∀ n : ℕ, Q₀ ≤ n →
          ((B N).filter fun q => n ≤ q ∧ q < 2 * n).card ≤ C4 * (n : ℝ) ^ (1 - δ)) →
        (∀ᶠ N : ℕ in atTop,
          ∀ q ∈ (B N).filter (fun q => Q₀ ≤ q ∧ q ≤ cutQ (eta ε) N),
            E N q ≤ C_res * (N : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 4
                      / Real.sqrt (bandH ε N : ℝ)
                  + (C_coh * (N : ℝ) + C_coh0) * (((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ))
                  + C_off1 * (q : ℝ) ^ 4 / Real.sqrt (bandH ε N : ℝ)
                  + C_off2 * (q : ℝ) ^ 5 / (bandH ε N : ℝ)) →
        ∀ᶠ N : ℕ in atTop,
          ∑ q ∈ (B N).filter (fun q => Q₀ ≤ q ∧ q ≤ cutQ (eta ε) N), E N q
            ≤ κ * (N : ℝ) := by
  set η : ℝ := eta ε
  have hη : 0 < η := eta_pos ε hε
  have hη16 : η ≤ 1 / 16 := eta_le_sixteenth ε
  set A1 : ℝ := C_res * C4 * (4 : ℝ) ^ (1 - δ) / ((2 : ℝ) ^ (1 - δ) - 1)
  set K_coh : ℝ := (C_coh + C_coh0) * C4 * (1 + 4 / δ) / (1 - (2 : ℝ) ^ (-(δ / 2)))
  set A3 : ℝ := (16 * C_off1) * C4 * (4 : ℝ) ^ (5 - δ) / ((2 : ℝ) ^ (5 - δ) - 1)
    + (32 * C_off2) * C4 * (4 : ℝ) ^ (6 - δ) / ((2 : ℝ) ^ (6 - δ) - 1)
  have hd1 : 0 < (2 : ℝ) ^ (1 - δ) - 1 := by linarith [one_lt_two_pow (show 0 < 1 - δ by linarith)]
  have hd2 : 0 < 1 - (2 : ℝ) ^ (-(δ / 2)) := by
    linarith [two_pow_lt_one (show -(δ / 2) < 0 by linarith)]
  have hd5 : 0 < (2 : ℝ) ^ (5 - δ) - 1 := by linarith [one_lt_two_pow (show 0 < 5 - δ by linarith)]
  have hd6 : 0 < (2 : ℝ) ^ (6 - δ) - 1 := by linarith [one_lt_two_pow (show 0 < 6 - δ by linarith)]
  have hA1 : 0 ≤ A1 := by positivity
  have hKcoh : 0 ≤ K_coh := by positivity
  have hA3 : 0 ≤ A3 := by positivity
  have hdecQ : Tendsto (fun n : ℕ => K_coh * (n : ℝ) ^ (-(δ / 2))) atTop (nhds 0) := by
    simpa [mul_zero] using
      ((tendsto_rpow_neg_atTop (show 0 < δ / 2 by positivity)).comp
        tendsto_natCast_atTop_atTop).const_mul K_coh
  obtain ⟨Q₁, hQ₁⟩ := eventually_atTop.mp
    (hdecQ.eventually (gt_mem_nhds (by positivity : 0 < κ / 3)))
  refine ⟨max Q₁ 2, le_max_right Q₁ 2, fun B E hshell hE => ?_⟩
  set Q₀ : ℕ := max Q₁ 2
  have hQ0_1 : 1 ≤ Q₀ := le_trans (by decide) (le_max_right Q₁ 2)
  have hQ0_small : K_coh * (Q₀ : ℝ) ^ (-(δ / 2)) ≤ κ / 3 := (hQ₁ Q₀ (le_max_left Q₁ 2)).le
  have hm_tend : Tendsto (fun N : ℕ => cutM η N) atTop atTop := tendsto_cutM_atTop hη
  have ht1 : ∀ᶠ N : ℕ in atTop,
      A1 * (1 + Real.log (2 * (N : ℝ))) ^ 4 * ((N : ℝ) ^ η / 2) ^ (-δ) ≤ κ / 3 := by
    have hpoly := polylog_two_mul_rpow_tendsto_zero (show 0 < δ * η by positivity)
    have hfull : Tendsto (fun N : ℕ =>
        A1 * (2 : ℝ) ^ δ * ((1 + Real.log (2 * (N : ℝ))) ^ 4 * (N : ℝ) ^ (-(δ * η))))
        atTop (nhds 0) := by
      simpa [mul_zero] using (hpoly.comp tendsto_natCast_atTop_atTop).const_mul (A1 * (2 : ℝ) ^ δ)
    filter_upwards [eventually_ge_atTop 1,
        hfull.eventually (gt_mem_nhds (by positivity : 0 < κ / 3))] with N hN hlt
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have he : ((N : ℝ) ^ η / 2) ^ (-δ) = (2 : ℝ) ^ δ * (N : ℝ) ^ (-(δ * η)) := by
      rw [Real.div_rpow (Real.rpow_nonneg hNpos.le η) (by norm_num),
        ← Real.rpow_mul hNpos.le, Real.rpow_neg (by norm_num), div_inv_eq_mul,
        show η * -δ = -(δ * η) by ring, mul_comm]
    have hEq : A1 * (1 + Real.log (2 * (N : ℝ))) ^ 4 * ((2 : ℝ) ^ δ * (N : ℝ) ^ (-(δ * η)))
        = A1 * (2 : ℝ) ^ δ * ((1 + Real.log (2 * (N : ℝ))) ^ 4 * (N : ℝ) ^ (-(δ * η))) := by ring
    rw [he, hEq]
    exact hlt.le
  have ht3 : ∀ᶠ N : ℕ in atTop,
      A3 * (N : ℝ) ^ ((4 - δ) * η) ≤ (κ / 3) * (N : ℝ) := by
    have hexp : 0 < 1 - (4 - δ) * η := by nlinarith
    have hdec : Tendsto (fun N : ℕ => A3 * (N : ℝ) ^ (-(1 - (4 - δ) * η))) atTop (nhds 0) := by
      simpa [mul_zero] using
        ((tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop).const_mul A3
    filter_upwards [eventually_ge_atTop 1,
        hdec.eventually (gt_mem_nhds (by positivity : 0 < κ / 3))] with N hN hlt
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hmul := mul_le_mul_of_nonneg_right hlt.le hNpos.le
    refine le_trans (le_of_eq ?_) hmul
    rw [mul_assoc, ← Real.rpow_add_one hNpos.ne', show -(1 - (4 - δ) * η) + 1 = (4 - δ) * η by ring]
  filter_upwards [eventually_ge_atTop 1, hm_tend.eventually_ge_atTop Q₀, hshell, hE, ht1, ht3]
    with N hN1 hmQ0 hsh hEN h1 h3
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hQ0Q : Q₀ ≤ cutQ η N := by
    unfold cutQ
    exact le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) hmQ0)
  have hlog2N0 : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hMres : 0 ≤ C_res * (N : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 4 := by positivity
  have hMcoh : 0 ≤ (C_coh + C_coh0) * (N : ℝ) := by positivity
  have hEN' : ∀ q ∈ (B N).filter (fun q => Q₀ ≤ q ∧ q ≤ cutQ η N),
      E N q ≤ (C_res * (N : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 4) / Real.sqrt (bandH ε N : ℝ)
            + ((C_coh + C_coh0) * (N : ℝ)) * (((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ))
            + C_off1 * (q : ℝ) ^ 4 / Real.sqrt (bandH ε N : ℝ)
            + C_off2 * (q : ℝ) ^ 5 / (bandH ε N : ℝ) := by
    intro q hq
    have hqE := hEN q hq
    have hcc : C_coh * (N : ℝ) + C_coh0 ≤ (C_coh + C_coh0) * (N : ℝ) := by nlinarith
    have hcc' : (C_coh * (N : ℝ) + C_coh0) * (((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ))
        ≤ ((C_coh + C_coh0) * (N : ℝ)) * (((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ)) :=
      mul_le_mul_of_nonneg_right hcc (by positivity)
    linarith
  have htrace := total_energy_full_band_rpow_le (B N) hQ0_1 hQ0Q (le_refl _) hδ0 hδ1 hC4
    hMres hMcoh hCoff1 hCoff2 (E N) hEN' hsh
  have hQ_lo : (N : ℝ) ^ η / 2 ≤ (cutQ η N : ℝ) := cutQ_ge_half_rpow η hN1
  have hQ_hi : (cutQ η N : ℝ) ≤ (N : ℝ) ^ η := cutQ_le_rpow η hη N hN1
  have hQ_neg : (cutQ η N : ℝ) ^ (-δ) ≤ ((N : ℝ) ^ η / 2) ^ (-δ) := by
    have hpos : 0 < (N : ℝ) ^ η / 2 := by positivity
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hpos.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le hpos hQ_lo) δ)
      (Real.rpow_pos_of_pos hpos δ)).mpr (Real.rpow_le_rpow hpos.le hQ_lo hδ0.le)
  have hterm1 : C_res * (N : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 4
        * C4 * (4 : ℝ) ^ (1 - δ) / ((2 : ℝ) ^ (1 - δ) - 1) * (cutQ η N : ℝ) ^ (-δ)
      ≤ (κ / 3) * (N : ℝ) := by
    calc C_res * (N : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 4
            * C4 * (4 : ℝ) ^ (1 - δ) / ((2 : ℝ) ^ (1 - δ) - 1) * (cutQ η N : ℝ) ^ (-δ)
        = A1 * (1 + Real.log (2 * (N : ℝ))) ^ 4 * (cutQ η N : ℝ) ^ (-δ) * (N : ℝ) := by
          dsimp only [A1]
          ring
      _ ≤ A1 * (1 + Real.log (2 * (N : ℝ))) ^ 4 * ((N : ℝ) ^ η / 2) ^ (-δ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hQ_neg (by positivity)) hNpos.le
      _ ≤ (κ / 3) * (N : ℝ) := mul_le_mul_of_nonneg_right h1 hNpos.le
  have hterm2 : (C_coh + C_coh0) * (N : ℝ) * C4 * (1 + 4 / δ) / (1 - (2 : ℝ) ^ (-(δ / 2)))
        * (Q₀ : ℝ) ^ (-(δ / 2))
      ≤ (κ / 3) * (N : ℝ) := by
    have heq : (C_coh + C_coh0) * (N : ℝ) * C4 * (1 + 4 / δ) / (1 - (2 : ℝ) ^ (-(δ / 2)))
          * (Q₀ : ℝ) ^ (-(δ / 2))
        = (K_coh * (Q₀ : ℝ) ^ (-(δ / 2))) * (N : ℝ) := by
      dsimp only [K_coh]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hQ0_small hNpos.le
  have hterm34 : (16 * C_off1) * C4 * (4 : ℝ) ^ (5 - δ) / ((2 : ℝ) ^ (5 - δ) - 1)
          * (cutQ η N : ℝ) ^ (4 - δ)
        + (32 * C_off2) * C4 * (4 : ℝ) ^ (6 - δ) / ((2 : ℝ) ^ (6 - δ) - 1)
          * (cutQ η N : ℝ) ^ (4 - δ)
      ≤ (κ / 3) * (N : ℝ) := by
    have hQ4 : (cutQ η N : ℝ) ^ (4 - δ) ≤ (N : ℝ) ^ ((4 - δ) * η) := by
      calc (cutQ η N : ℝ) ^ (4 - δ)
          ≤ ((N : ℝ) ^ η) ^ (4 - δ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hQ_hi (by linarith)
        _ = (N : ℝ) ^ ((4 - δ) * η) := by rw [← Real.rpow_mul hNpos.le, mul_comm η]
    calc (16 * C_off1) * C4 * (4 : ℝ) ^ (5 - δ) / ((2 : ℝ) ^ (5 - δ) - 1)
            * (cutQ η N : ℝ) ^ (4 - δ)
          + (32 * C_off2) * C4 * (4 : ℝ) ^ (6 - δ) / ((2 : ℝ) ^ (6 - δ) - 1)
            * (cutQ η N : ℝ) ^ (4 - δ)
        = A3 * (cutQ η N : ℝ) ^ (4 - δ) := by dsimp only [A3]; ring
      _ ≤ A3 * (N : ℝ) ^ ((4 - δ) * η) := mul_le_mul_of_nonneg_left hQ4 hA3
      _ ≤ (κ / 3) * (N : ℝ) := h3
  linarith

/-- Intermediate-range (`Q₀ ≤ q < lowR ε N`) `o(N)` full-band trace bound with constant
`Q₀ ≥ 2`, derived directly from `subpower_dyadic_trace_eventually_le` by filtering `B N`
to `q < lowR ε N`. -/
theorem intermediate_bad_trace_eventually_le
    {ε δ C4 C_res C_coh C_coh0 C_off1 C_off2 κ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hC4 : 0 ≤ C4) (hCres : 0 ≤ C_res) (hCcoh : 0 ≤ C_coh) (hCcoh0 : 0 ≤ C_coh0)
    (hCoff1 : 0 ≤ C_off1) (hCoff2 : 0 ≤ C_off2) (hκ : 0 < κ) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧
      ∀ (B : ℕ → Finset ℕ) (E : ℕ → ℕ → ℝ),
        (∀ᶠ N : ℕ in atTop, ∀ n : ℕ, Q₀ ≤ n →
          ((B N).filter fun q => n ≤ q ∧ q < 2 * n).card ≤ C4 * (n : ℝ) ^ (1 - δ)) →
        (∀ᶠ N : ℕ in atTop,
          ∀ q ∈ (B N).filter (fun q => Q₀ ≤ q ∧ q < lowR ε N),
            E N q ≤ C_res * (N : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 4
                      / Real.sqrt (bandH ε N : ℝ)
                  + (C_coh * (N : ℝ) + C_coh0) * (((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ))
                  + C_off1 * (q : ℝ) ^ 4 / Real.sqrt (bandH ε N : ℝ)
                  + C_off2 * (q : ℝ) ^ 5 / (bandH ε N : ℝ)) →
        ∀ᶠ N : ℕ in atTop,
          ∑ q ∈ (B N).filter (fun q => Q₀ ≤ q ∧ q < lowR ε N), E N q
            ≤ κ * (N : ℝ) := by
  obtain ⟨Q₀, hQ0, hmain⟩ := subpower_dyadic_trace_eventually_le
    hε hδ0 hδ1 hC4 hCres hCcoh hCcoh0 hCoff1 hCoff2 hκ
  refine ⟨Q₀, hQ0, fun B E hshell hE => ?_⟩
  let B' : ℕ → Finset ℕ := fun N => (B N).filter (fun q => q < lowR ε N)
  have hEqSet : ∀ N : ℕ,
      (B' N).filter (fun q => Q₀ ≤ q ∧ q ≤ cutQ (eta ε) N)
        = (B N).filter (fun q => Q₀ ≤ q ∧ q < lowR ε N) := by
    intro N
    ext q
    simp only [B', Finset.mem_filter]
    have hRQ : lowR ε N ≤ cutQ (eta ε) N := lowR_le_cutQ ε N
    constructor
    · rintro ⟨⟨hB, hlt⟩, hlo, _⟩
      exact ⟨hB, hlo, hlt⟩
    · rintro ⟨hB, hlo, hlt⟩
      exact ⟨⟨hB, hlt⟩, hlo, le_trans hlt.le hRQ⟩
  have hshell' : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, Q₀ ≤ n →
      ((B' N).filter fun q => n ≤ q ∧ q < 2 * n).card ≤ C4 * (n : ℝ) ^ (1 - δ) := by
    filter_upwards [hshell] with N hsh n hn
    have hsub : (B' N).filter (fun q => n ≤ q ∧ q < 2 * n)
        ⊆ (B N).filter (fun q => n ≤ q ∧ q < 2 * n) := by
      intro q hq
      simp only [B', Finset.mem_filter] at hq ⊢
      exact ⟨hq.1.1, hq.2⟩
    have hcard : (((B' N).filter fun q => n ≤ q ∧ q < 2 * n).card : ℝ)
        ≤ (((B N).filter fun q => n ≤ q ∧ q < 2 * n).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans (hsh n hn)
  have hE' : ∀ᶠ N : ℕ in atTop,
      ∀ q ∈ (B' N).filter (fun q => Q₀ ≤ q ∧ q ≤ cutQ (eta ε) N),
        E N q ≤ C_res * (N : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 4
                  / Real.sqrt (bandH ε N : ℝ)
              + (C_coh * (N : ℝ) + C_coh0) * (((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ))
              + C_off1 * (q : ℝ) ^ 4 / Real.sqrt (bandH ε N : ℝ)
              + C_off2 * (q : ℝ) ^ 5 / (bandH ε N : ℝ) := by
    filter_upwards [hE] with N hEN q hq
    rw [hEqSet N] at hq
    exact hEN q hq
  filter_upwards [hmain B' E hshell' hE'] with N hN
  rwa [hEqSet N] at hN

end

end Conjectures.Goldbach.SubpowerDyadicTrace_aux

/-- Unified sub-power dyadic-shell full-band trace bound (`o(N)` with constant `Q₀ ≥ 2`).
For any fixed sub-power budget `ε > 0`, shell sparsity exponent `δ ∈ (0, 1)`, nonnegative
per-denominator energy constants `(C_res, C_coh, C_coh0, C_off1, C_off2)`, shell constant
`C4 ≥ 0`, and tolerance `κ > 0`, there exists a constant `Q₀ ≥ 2` (independent of `N`, `B`,
and `E`) such that for any denominator family `B : ℕ → Finset ℕ` with dyadic shell count
`≤ C4 * n ^ (1 - δ)` above `Q₀` and any per-denominator energy `E N q` obeying the 4-term
full-band bound at scale `Q = 2 ^ ⌊min (ε / 4) (1 / 16) * log₂ N⌋₊` and `H = Q ^ 2`,
the total trace over `q ∈ B N ∩ [Q₀, Q]` is eventually `≤ κ * N`. -/
theorem Conjectures.Goldbach.SubpowerDyadicTrace :
    let eta : ℝ → ℝ := fun ε => min (ε / 4) (1 / 16)
    let cutQ : ℝ → ℕ → ℕ := fun ε N => 2 ^ Nat.floor (eta ε * Real.logb 2 (N : ℝ))
    let bandH : ℝ → ℕ → ℕ := fun ε N => (cutQ ε N) ^ 2
    ∀ (ε δ C4 C_res C_coh C_coh0 C_off1 C_off2 κ : ℝ),
      0 < ε → 0 < δ → δ < 1 →
      0 ≤ C4 → 0 ≤ C_res → 0 ≤ C_coh → 0 ≤ C_coh0 → 0 ≤ C_off1 → 0 ≤ C_off2 → 0 < κ →
      ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧
        ∀ (B : ℕ → Finset ℕ) (E : ℕ → ℕ → ℝ),
          (∀ᶠ N : ℕ in Filter.atTop, ∀ n : ℕ, Q₀ ≤ n →
            ((B N).filter fun q => n ≤ q ∧ q < 2 * n).card ≤ C4 * (n : ℝ) ^ (1 - δ)) →
          (∀ᶠ N : ℕ in Filter.atTop,
            ∀ q ∈ (B N).filter (fun q => Q₀ ≤ q ∧ q ≤ cutQ ε N),
              E N q ≤ C_res * (N : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 4
                        / Real.sqrt (bandH ε N : ℝ)
                    + (C_coh * (N : ℝ) + C_coh0) * (((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ))
                    + C_off1 * (q : ℝ) ^ 4 / Real.sqrt (bandH ε N : ℝ)
                    + C_off2 * (q : ℝ) ^ 5 / (bandH ε N : ℝ)) →
          ∀ᶠ N : ℕ in Filter.atTop,
            ∑ q ∈ (B N).filter (fun q => Q₀ ≤ q ∧ q ≤ cutQ ε N), E N q ≤ κ * (N : ℝ) := by
  dsimp only
  intro ε δ C4 C_res C_coh C_coh0 C_off1 C_off2 κ
    hε hδ0 hδ1 hC4 hCres hCcoh hCcoh0 hCoff1 hCoff2 hκ
  exact Conjectures.Goldbach.SubpowerDyadicTrace_aux.subpower_dyadic_trace_eventually_le
    hε hδ0 hδ1 hC4 hCres hCcoh hCcoh0 hCoff1 hCoff2 hκ
