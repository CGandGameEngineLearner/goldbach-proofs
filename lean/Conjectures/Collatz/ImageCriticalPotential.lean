import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

private lemma p_bounds : (1 / 2 : ℝ) < Real.log 2 / Real.log 3 ∧ Real.log 2 / Real.log 3 < 3 / 4 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hlog3]
    have h1 : Real.log 3 < Real.log (2 ^ 2 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  · rw [div_lt_div_iff₀ hlog3 (by norm_num)]
    have h2 : Real.log (2 ^ 4 : ℝ) < Real.log (3 ^ 3 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h2
    push_cast at h2
    linarith

private lemma binom_term_le_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n s : ℕ) (hs : s ≤ n) :
    (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) ≤ 1 := by
  have h1 : (p + (1 - p)) ^ n = 1 := by simp
  rw [add_pow] at h1
  have hmem : s ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hs)
  have hle : p ^ s * (1 - p) ^ (n - s) * (n.choose s : ℝ) ≤
      ∑ m ∈ Finset.range (n + 1), p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ) :=
    Finset.single_le_sum (f := fun m => p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ)) (fun m _ => by
      have h1p : 0 ≤ 1 - p := by linarith
      positivity) hmem
  rw [h1] at hle
  linarith

private lemma binom_mode_max (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    let m : ℕ := Nat.floor (((n : ℝ) + 1) * p)
    ∀ s : ℕ, s ≤ n →
      (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) ≤
        (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m) := by
  dsimp only
  set m : ℕ := Nat.floor (((n : ℝ) + 1) * p)
  have hm_le_n : m ≤ n := by
    have hlt : ((n : ℝ) + 1) * p < (n : ℝ) + 1 := by nlinarith
    have hfl : (m : ℝ) ≤ ((n : ℝ) + 1) * p := Nat.floor_le (by positivity)
    have hlt2 : (m : ℝ) < (n : ℝ) + 1 := lt_of_le_of_lt hfl hlt
    have : m < n + 1 := by exact_mod_cast hlt2
    omega
  have hstep : ∀ k : ℕ, k < n →
      ((n.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1))) * (((k : ℝ) + 1) * (1 - p)) =
      ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) * (((n : ℝ) - k) * p) := by
    intro k hk
    have hch : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
      have := Nat.choose_succ_right_eq n k
      linarith
    have hchR : ((k : ℝ) + 1) * (n.choose (k + 1) : ℝ) = ((n : ℝ) - k) * (n.choose k : ℝ) := by
      have hle : k ≤ n := le_of_lt hk
      have : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) = ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by
        exact_mod_cast hch
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hle] at this
      exact this
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ, pow_succ]
    calc (n.choose (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (n - (k + 1)) * (((k : ℝ) + 1) * (1 - p))
        = (((k : ℝ) + 1) * (n.choose (k + 1) : ℝ)) * (p ^ k * p * ((1 - p) ^ (n - (k + 1)) * (1 - p))) := by ring
      _ = (((n : ℝ) - k) * (n.choose k : ℝ)) * (p ^ k * p * ((1 - p) ^ (n - (k + 1)) * (1 - p))) := by rw [hchR]
      _ = (n.choose k : ℝ) * p ^ k * ((1 - p) ^ (n - (k + 1)) * (1 - p)) * (((n : ℝ) - k) * p) := by ring
  have hup : ∀ k : ℕ, k < m →
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤
        (n.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1)) := by
    intro k hk
    have hkn : k < n := lt_of_lt_of_le hk hm_le_n
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * p :=
      le_trans (Nat.cast_le.mpr (Nat.succ_le_of_lt hk)) (Nat.floor_le (by positivity))
    rw [Nat.cast_add, Nat.cast_one] at hk1_le
    have hcmp : ((k : ℝ) + 1) * (1 - p) ≤ ((n : ℝ) - k) * p := by linarith
    have hpos : 0 < ((k : ℝ) + 1) * (1 - p) := by nlinarith
    have hnn : 0 ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
      have h1p : 0 ≤ 1 - p := by linarith
      positivity
    have heq := hstep k hkn
    have hmul : ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) * (((k : ℝ) + 1) * (1 - p)) ≤
        ((n.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1))) * (((k : ℝ) + 1) * (1 - p)) := by
      rw [heq]
      exact mul_le_mul_of_nonneg_left hcmp hnn
    exact le_of_mul_le_mul_right hmul hpos
  have hdown : ∀ k : ℕ, m ≤ k → k < n →
      (n.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1)) ≤
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
    intro k hmk hkn
    have hlt : ((n : ℝ) + 1) * p < ((k + 1 : ℕ) : ℝ) := by
      have h1 : ((n : ℝ) + 1) * p < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (m : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hmk
      linarith
    rw [Nat.cast_add, Nat.cast_one] at hlt
    have hcmp : ((n : ℝ) - k) * p ≤ ((k : ℝ) + 1) * (1 - p) := by linarith
    have hpos : 0 < ((k : ℝ) + 1) * (1 - p) := by nlinarith
    have hnn : 0 ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
      have h1p : 0 ≤ 1 - p := by linarith
      positivity
    have heq := hstep k hkn
    have hmul : ((n.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1))) * (((k : ℝ) + 1) * (1 - p)) ≤
        ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) * (((k : ℝ) + 1) * (1 - p)) := by
      rw [heq]
      exact mul_le_mul_of_nonneg_left hcmp hnn
    exact le_of_mul_le_mul_right hmul hpos
  intro s hs
  have hup_iter : ∀ d : ℕ, s + d ≤ m →
      (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) ≤
        (n.choose (s + d) : ℝ) * p ^ (s + d) * (1 - p) ^ (n - (s + d)) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      exact le_trans (ih (by omega)) (hup (s + d) (by omega))
  have hdown_iter : ∀ d : ℕ, m + d ≤ n →
      (n.choose (m + d) : ℝ) * p ^ (m + d) * (1 - p) ^ (n - (m + d)) ≤
        (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      exact le_trans (hdown (m + d) (by omega) (by omega)) (ih (by omega))
  by_cases hsm : s ≤ m
  · have h := hup_iter (m - s) (by omega)
    rwa [Nat.add_sub_of_le hsm] at h
  · have hms : m ≤ s := by omega
    have h := hdown_iter (s - m) (by omega)
    rwa [Nat.add_sub_of_le hms] at h

private lemma gibbs_prod_le_one (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (n m : ℕ)
    (hm0 : 0 < m) (hmn : m < n) :
    ((n : ℝ) * p / m) ^ m * ((n : ℝ) * (1 - p) / ((n - m : ℕ) : ℝ)) ^ (n - m) ≤ 1 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hnmR : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hmn
  have h1p : 0 < 1 - p := by linarith
  have ha : (n : ℝ) * p / m ≤ Real.exp ((n : ℝ) * p / m - 1) := by
    have := Real.add_one_le_exp ((n : ℝ) * p / m - 1)
    linarith
  have hb : (n : ℝ) * (1 - p) / ((n - m : ℕ) : ℝ) ≤
      Real.exp ((n : ℝ) * (1 - p) / ((n - m : ℕ) : ℝ) - 1) := by
    have := Real.add_one_le_exp ((n : ℝ) * (1 - p) / ((n - m : ℕ) : ℝ) - 1)
    linarith
  have ha_pow : ((n : ℝ) * p / m) ^ m ≤ Real.exp ((m : ℝ) * ((n : ℝ) * p / m - 1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) ha m
  have hb_pow : ((n : ℝ) * (1 - p) / ((n - m : ℕ) : ℝ)) ^ (n - m) ≤
      Real.exp (((n - m : ℕ) : ℝ) * ((n : ℝ) * (1 - p) / ((n - m : ℕ) : ℝ) - 1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hb (n - m)
  have hprod := mul_le_mul ha_pow hb_pow (by positivity) (by positivity)
  rw [← Real.exp_add] at hprod
  have hsum0 : (m : ℝ) * ((n : ℝ) * p / m - 1) +
      ((n - m : ℕ) : ℝ) * ((n : ℝ) * (1 - p) / ((n - m : ℕ) : ℝ) - 1) = 0 := by
    have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub (le_of_lt hmn)
    have h1 : (m : ℝ) * ((n : ℝ) * p / m - 1) = (n : ℝ) * p - (m : ℝ) := by field_simp
    have h2 : ((n - m : ℕ) : ℝ) * ((n : ℝ) * (1 - p) / ((n - m : ℕ) : ℝ) - 1) =
        (n : ℝ) * (1 - p) - ((n - m : ℕ) : ℝ) := by field_simp
    rw [h1, h2, hcast]
    ring
  rw [hsum0, Real.exp_zero] at hprod
  exact hprod

private lemma stirling_upper (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  have hle : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hle
  have hpos : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hmul : (n.factorial : ℝ) ≤ (Real.exp 1 / Real.sqrt 2) * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) :=
    (div_le_iff₀ hpos).mp hle
  have hsq : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num) _
  rw [hsq] at hmul
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  have heq : (Real.exp 1 / Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) =
      Real.exp 1 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
    field_simp
  linarith

private lemma binom_interior_stirling (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (n m : ℕ)
    (hm0 : 0 < m) (hmn : m < n) :
    (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m) ≤
      (Real.exp 1 / (2 * Real.pi)) * Real.sqrt ((n : ℝ) / ((m : ℝ) * ((n - m : ℕ) : ℝ))) := by
  have hn0 : 0 < n := by omega
  have hnm0 : 0 < n - m := Nat.sub_pos_of_lt hmn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hnmR : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast hnm0
  have hup := stirling_upper n hn0
  have hlo1 := Stirling.le_factorial_stirling m
  have hlo2 := Stirling.le_factorial_stirling (n - m)
  have hch : (n.choose m : ℝ) = (n.factorial : ℝ) / ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) := by
    rw [Nat.cast_choose ℝ (le_of_lt hmn)]
  have hden_pos : 0 < (Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m) *
      (Real.sqrt (2 * Real.pi * ((n - m : ℕ) : ℝ)) * (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m)) := by
    positivity
  have hden_le : (Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m) *
      (Real.sqrt (2 * Real.pi * ((n - m : ℕ) : ℝ)) * (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m)) ≤
      (m.factorial : ℝ) * ((n - m).factorial : ℝ) :=
    mul_le_mul hlo1 hlo2 (by positivity) (by positivity)
  have hch_le : (n.choose m : ℝ) ≤
      (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) /
      ((Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m) *
       (Real.sqrt (2 * Real.pi * ((n - m : ℕ) : ℝ)) * (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m))) := by
    rw [hch]
    exact div_le_div₀ (by positivity) hup hden_pos hden_le
  have h1p : 0 < 1 - p := by linarith
  have hmul := mul_le_mul_of_nonneg_right hch_le (show 0 ≤ p ^ m * (1 - p) ^ (n - m) by positivity)
  have hsimp : (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) /
      ((Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m) *
       (Real.sqrt (2 * Real.pi * ((n - m : ℕ) : ℝ)) * (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m))) *
      (p ^ m * (1 - p) ^ (n - m)) =
      (Real.exp 1 / (2 * Real.pi)) * Real.sqrt ((n : ℝ) / ((m : ℝ) * ((n - m : ℕ) : ℝ))) *
      (((n : ℝ) * p / m) ^ m * ((n : ℝ) * (1 - p) / ((n - m : ℕ) : ℝ)) ^ (n - m)) := by
    have hpow_n : (n : ℝ) ^ n = (n : ℝ) ^ m * (n : ℝ) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hmn)]
    have hexp_n : (Real.exp 1) ^ n = (Real.exp 1) ^ m * (Real.exp 1) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hmn)]
    have hsq1 : Real.sqrt (2 * Real.pi * m) = Real.sqrt (2 * Real.pi) * Real.sqrt m :=
      Real.sqrt_mul (by positivity) _
    have hsq2 : Real.sqrt (2 * Real.pi * ((n - m : ℕ) : ℝ)) = Real.sqrt (2 * Real.pi) * Real.sqrt ((n - m : ℕ) : ℝ) :=
      Real.sqrt_mul (by positivity) _
    have hsq3 : Real.sqrt ((n : ℝ) / ((m : ℝ) * ((n - m : ℕ) : ℝ))) =
        Real.sqrt n / (Real.sqrt m * Real.sqrt ((n - m : ℕ) : ℝ)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    have hsq2pi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    rw [hsq1, hsq2, hsq3, div_pow, div_pow, div_pow, div_pow, div_pow, mul_pow, mul_pow, hpow_n, hexp_n]
    have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hexp_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    field_simp
    nlinarith [hsq2pi]
  have hgibbs := gibbs_prod_le_one p hp0 hp1 n m hm0 hmn
  have hcoef_nn : 0 ≤ (Real.exp 1 / (2 * Real.pi)) * Real.sqrt ((n : ℝ) / ((m : ℝ) * ((n - m : ℕ) : ℝ))) := by
    positivity
  calc (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)
      = (n.choose m : ℝ) * (p ^ m * (1 - p) ^ (n - m)) := by ring
    _ ≤ (Real.exp 1 / (2 * Real.pi)) * Real.sqrt ((n : ℝ) / ((m : ℝ) * ((n - m : ℕ) : ℝ))) *
        (((n : ℝ) * p / m) ^ m * ((n : ℝ) * (1 - p) / ((n - m : ℕ) : ℝ)) ^ (n - m)) := by
          rw [← hsimp]; exact hmul
    _ ≤ (Real.exp 1 / (2 * Real.pi)) * Real.sqrt ((n : ℝ) / ((m : ℝ) * ((n - m : ℕ) : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left hgibbs hcoef_nn
    _ = (Real.exp 1 / (2 * Real.pi)) * Real.sqrt ((n : ℝ) / ((m : ℝ) * ((n - m : ℕ) : ℝ))) := mul_one _

private lemma rpow_tilt_eq (n s : ℕ) (hs : s ≤ n) :
    let p : ℝ := Real.log 2 / Real.log 3
    let ρ : ℝ := Real.binEntropy p / Real.log 2
    let a : ℝ := Real.log (p / (1 - p)) / Real.log 3
    (2 : ℝ) ^ (ρ * n + a * ((n : ℝ) - s / p)) = (p ^ s * (1 - p) ^ (n - s))⁻¹ := by
  dsimp only
  set p : ℝ := Real.log 2 / Real.log 3
  set ρ : ℝ := Real.binEntropy p / Real.log 2
  set a : ℝ := Real.log (p / (1 - p)) / Real.log 3
  have hp_bd := p_bounds
  have hp0 : 0 < p := by linarith [hp_bd.1]
  have h1p : 0 < 1 - p := by linarith [hp_bd.2]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlog3 : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hexp_eq : Real.log 2 * (ρ * (n : ℝ) + a * ((n : ℝ) - (s : ℝ) / p)) =
      -(((s : ℝ) * Real.log p) + (((n - s : ℕ) : ℝ) * Real.log (1 - p))) := by
    have hρ : Real.log 2 * ρ = -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by
      dsimp only [ρ]
      rw [mul_div_cancel₀ _ hlog2, Real.binEntropy, Real.log_inv, Real.log_inv]
      ring
    have ha : Real.log 2 * a = p * (Real.log p - Real.log (1 - p)) := by
      dsimp only [a]
      rw [Real.log_div (ne_of_gt hp0) (ne_of_gt h1p)]
      dsimp only [p]
      field_simp
    have hap : Real.log 2 * (a / p) = Real.log p - Real.log (1 - p) := by
      have hp_ne : p ≠ 0 := ne_of_gt hp0
      calc Real.log 2 * (a / p) = (Real.log 2 * a) / p := by ring
        _ = (p * (Real.log p - Real.log (1 - p))) / p := by rw [ha]
        _ = Real.log p - Real.log (1 - p) := by field_simp
    have hns : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub hs
    rw [hns]
    calc Real.log 2 * (ρ * (n : ℝ) + a * ((n : ℝ) - (s : ℝ) / p))
        = (Real.log 2 * ρ) * (n : ℝ) + (Real.log 2 * a) * (n : ℝ) - (Real.log 2 * (a / p)) * (s : ℝ) := by ring
      _ = (-(p * Real.log p + (1 - p) * Real.log (1 - p))) * (n : ℝ) +
          (p * (Real.log p - Real.log (1 - p))) * (n : ℝ) - (Real.log p - Real.log (1 - p)) * (s : ℝ) := by
            rw [hρ, ha, hap]
      _ = -((s : ℝ) * Real.log p + ((n : ℝ) - (s : ℝ)) * Real.log (1 - p)) := by ring
  rw [hexp_eq, Real.exp_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log hp0, Real.exp_log h1p]

private lemma image_tilted_atom :
    let p : ℝ := Real.log 2 / Real.log 3
    let ρ : ℝ := Real.binEntropy p / Real.log 2
    let a : ℝ := Real.log (p / (1 - p)) / Real.log 3
    ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, s ≤ n →
      (n.choose s : ℝ) ≤ C * (2 : ℝ) ^ (ρ * n + a * ((n : ℝ) - s / p)) / Real.sqrt ((n : ℝ) + 1) := by
  classical
  dsimp only
  set p : ℝ := Real.log 2 / Real.log 3
  set ρ : ℝ := Real.binEntropy p / Real.log 2
  set a : ℝ := Real.log (p / (1 - p)) / Real.log 3
  have hp_bd := p_bounds
  have hp0 : 0 < p := by linarith [hp_bd.1]
  have hp1 : p < 1 := by linarith [hp_bd.2]
  have h1p : 0 < 1 - p := by linarith
  refine ⟨max (Real.exp 1 * Real.sqrt 80 / (2 * Real.pi)) 2, by positivity, ?_⟩
  intro n s hs
  rw [rpow_tilt_eq n s hs]
  have hwt_pos : 0 < p ^ s * (1 - p) ^ (n - s) := by positivity
  suffices h : (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) ≤
      max (Real.exp 1 * Real.sqrt 80 / (2 * Real.pi)) 2 / Real.sqrt ((n : ℝ) + 1) by
    have hmul := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos.mpr hwt_pos))
    have hlhs : (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) * (p ^ s * (1 - p) ^ (n - s))⁻¹ =
        (n.choose s : ℝ) := by
      have hne : p ^ s * (1 - p) ^ (n - s) ≠ 0 := ne_of_gt hwt_pos
      calc (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) * (p ^ s * (1 - p) ^ (n - s))⁻¹
          = (n.choose s : ℝ) * ((p ^ s * (1 - p) ^ (n - s)) * (p ^ s * (1 - p) ^ (n - s))⁻¹) := by ring
        _ = (n.choose s : ℝ) := by rw [mul_inv_cancel₀ hne, mul_one]
    have hrhs : max (Real.exp 1 * Real.sqrt 80 / (2 * Real.pi)) 2 / Real.sqrt ((n : ℝ) + 1) *
        (p ^ s * (1 - p) ^ (n - s))⁻¹ =
        max (Real.exp 1 * Real.sqrt 80 / (2 * Real.pi)) 2 * (p ^ s * (1 - p) ^ (n - s))⁻¹ /
        Real.sqrt ((n : ℝ) + 1) := by ring
    linarith
  by_cases hn4 : n < 4
  · have h1 := binom_term_le_one p (le_of_lt hp0) (le_of_lt hp1) n s hs
    have hsq : Real.sqrt ((n : ℝ) + 1) ≤ 2 := by
      have hle4 : (n : ℝ) + 1 ≤ 4 := by
        have : n + 1 ≤ 4 := by omega
        exact_mod_cast this
      calc Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hle4
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : 1 ≤ 2 / Real.sqrt ((n : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h3 : 2 / Real.sqrt ((n : ℝ) + 1) ≤
        max (Real.exp 1 * Real.sqrt 80 / (2 * Real.pi)) 2 / Real.sqrt ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  · have hn_ge : 4 ≤ n := by omega
    have hnR_ge : (4 : ℝ) ≤ n := by exact_mod_cast hn_ge
    set m : ℕ := Nat.floor (((n : ℝ) + 1) * p)
    have hmode := binom_mode_max p hp0 hp1 n s hs
    have hm_ge_real : ((n : ℝ) + 1) / 4 ≤ (m : ℝ) := by
      have h1 : ((n : ℝ) + 1) * p - 1 < (m : ℝ) := by
        have := Nat.lt_floor_add_one (((n : ℝ) + 1) * p)
        linarith
      have h2 : ((n : ℝ) + 1) * (1 / 2) < ((n : ℝ) + 1) * p := by nlinarith [hp_bd.1]
      linarith
    have hm0 : 0 < m := by
      have : (0 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    have hnm_ge_real : ((n : ℝ) + 1) / 20 ≤ (n : ℝ) - (m : ℝ) := by
      have h1 : (m : ℝ) ≤ ((n : ℝ) + 1) * p := Nat.floor_le (by positivity)
      have h2 : ((n : ℝ) + 1) * p < ((n : ℝ) + 1) * (3 / 4) := by nlinarith [hp_bd.2]
      linarith
    have hmn : m < n := by
      have : (m : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast this
    have hnm_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub (le_of_lt hmn)
    have hst := binom_interior_stirling p hp0 hp1 n m hm0 hmn
    have hfrac : (n : ℝ) / ((m : ℝ) * ((n - m : ℕ) : ℝ)) ≤ 80 / ((n : ℝ) + 1) := by
      rw [hnm_cast]
      have hprod_ge : ((n : ℝ) + 1) ^ 2 / 80 ≤ (m : ℝ) * ((n : ℝ) - (m : ℝ)) := by
        nlinarith [hm_ge_real, hnm_ge_real]
      have hm_pos : 0 < (m : ℝ) := by linarith
      have hnm_pos : 0 < (n : ℝ) - (m : ℝ) := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hprod_ge]
    have hsq_le : Real.sqrt ((n : ℝ) / ((m : ℝ) * ((n - m : ℕ) : ℝ))) ≤
        Real.sqrt 80 / Real.sqrt ((n : ℝ) + 1) := by
      calc Real.sqrt ((n : ℝ) / ((m : ℝ) * ((n - m : ℕ) : ℝ)))
          ≤ Real.sqrt (80 / ((n : ℝ) + 1)) := Real.sqrt_le_sqrt hfrac
        _ = Real.sqrt 80 / Real.sqrt ((n : ℝ) + 1) := Real.sqrt_div (by norm_num) _
    have hstep1 : (Real.exp 1 / (2 * Real.pi)) * Real.sqrt ((n : ℝ) / ((m : ℝ) * ((n - m : ℕ) : ℝ))) ≤
        (Real.exp 1 * Real.sqrt 80 / (2 * Real.pi)) / Real.sqrt ((n : ℝ) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ Real.exp 1 / (2 * Real.pi) by positivity)
      have heq : (Real.exp 1 / (2 * Real.pi)) * (Real.sqrt 80 / Real.sqrt ((n : ℝ) + 1)) =
          (Real.exp 1 * Real.sqrt 80 / (2 * Real.pi)) / Real.sqrt ((n : ℝ) + 1) := by ring
      linarith
    have hstep2 : (Real.exp 1 * Real.sqrt 80 / (2 * Real.pi)) / Real.sqrt ((n : ℝ) + 1) ≤
        max (Real.exp 1 * Real.sqrt 80 / (2 * Real.pi)) 2 / Real.sqrt ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith


private lemma p_tight_bounds : (3 / 5 : ℝ) < Real.log 2 / Real.log 3 ∧ Real.log 2 / Real.log 3 < 2 / 3 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hlog3]
    have h1 : Real.log (3 ^ 3 : ℝ) < Real.log (2 ^ 5 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  · rw [div_lt_div_iff₀ hlog3 (by norm_num)]
    have h2 : Real.log (2 ^ 3 : ℝ) < Real.log (3 ^ 2 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h2
    push_cast at h2
    linarith

private lemma nat_exp_half_ge (n : ℕ) (hn : 100 ≤ n) : n + 1 ≤ 2 ^ ((n - 48) / 2) := by
  have hbase : ∀ k : ℕ, 26 ≤ k → 2 * k + 50 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [pow_succ]
      omega
  have hk : 26 ≤ (n - 48) / 2 := by omega
  have h1 := hbase ((n - 48) / 2) hk
  omega

private lemma nat_exp_quarter_ge (n : ℕ) (hn : 100 ≤ n) : 32 * (n + 1) ≤ 2 ^ (n / 4) := by
  have hbase : ∀ k : ℕ, 25 ≤ k → 32 * (4 * k + 4) ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [pow_succ]
      omega
  have hk : 25 ≤ n / 4 := by omega
  have h1 := hbase (n / 4) hk
  omega

private lemma param_facts :
    let p : ℝ := Real.log 2 / Real.log 3
    let ρ : ℝ := Real.binEntropy p / Real.log 2
    let a : ℝ := Real.log (p / (1 - p)) / Real.log 3
    (3 / 5 < p) ∧ (p < 2 / 3) ∧ (1 / 3 < a) ∧ (a < 2 / 3) ∧
    (ρ + a = -Real.log (1 - p) / Real.log 2) ∧
    (5 / 4 < ρ + a) ∧ (1 / 2 < ρ) ∧ (ρ < 1) ∧
    (3 / 4 < (ρ + a) / (1 + a)) := by
  dsimp only
  set p : ℝ := Real.log 2 / Real.log 3
  set ρ : ℝ := Real.binEntropy p / Real.log 2
  set a : ℝ := Real.log (p / (1 - p)) / Real.log 3
  have hp := p_tight_bounds
  have hp0 : 0 < p := by linarith [hp.1]
  have h1p : 0 < 1 - p := by linarith [hp.2]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have ha_lo : 1 / 3 < a := by
    have hgt : (3 / 2 : ℝ) < p / (1 - p) := by
      rw [lt_div_iff₀ h1p]; linarith [hp.1]
    have hlg : Real.log (3 / 2) < Real.log (p / (1 - p)) := Real.log_lt_log (by norm_num) hgt
    rw [Real.log_div (by norm_num) (by norm_num)] at hlg
    have h1 : 1 - p < a := by
      have hdiv : (Real.log 3 - Real.log 2) / Real.log 3 < a :=
        div_lt_div_of_pos_right hlg hlog3
      have heq : (Real.log 3 - Real.log 2) / Real.log 3 = 1 - p := by
        dsimp only [p]; field_simp
      linarith
    linarith [hp.2]
  have ha_hi : a < 2 / 3 := by
    have hlt : p / (1 - p) < 2 := by
      rw [div_lt_iff₀ h1p]; linarith [hp.2]
    have hlg : Real.log (p / (1 - p)) < Real.log 2 := Real.log_lt_log (by positivity) hlt
    have h1 : a < p := div_lt_div_of_pos_right hlg hlog3
    linarith [hp.2]
  have hsum : ρ + a = -Real.log (1 - p) / Real.log 2 := by
    have hρ : Real.log 2 * ρ = -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by
      dsimp only [ρ]
      rw [mul_div_cancel₀ _ (ne_of_gt hlog2), Real.binEntropy, Real.log_inv, Real.log_inv]
      ring
    have ha : Real.log 2 * a = p * (Real.log p - Real.log (1 - p)) := by
      dsimp only [a]
      rw [Real.log_div (ne_of_gt hp0) (ne_of_gt h1p)]
      dsimp only [p]
      field_simp
    have hmul : Real.log 2 * (ρ + a) = -Real.log (1 - p) := by
      calc Real.log 2 * (ρ + a) = Real.log 2 * ρ + Real.log 2 * a := by ring
        _ = -(p * Real.log p + (1 - p) * Real.log (1 - p)) + p * (Real.log p - Real.log (1 - p)) := by
              rw [hρ, ha]
        _ = -Real.log (1 - p) := by ring
    rw [eq_div_iff (ne_of_gt hlog2)]
    linarith
  have hsum_gt : 5 / 4 < ρ + a := by
    rw [hsum, lt_div_iff₀ hlog2]
    have hinv : (5 / 2 : ℝ) < (1 - p)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) h1p]
      norm_num
      linarith [hp.1]
    have hlg : Real.log (5 / 2) < -Real.log (1 - p) := by
      rw [← Real.log_inv]
      exact Real.log_lt_log (by norm_num) hinv
    have hpow : Real.log ((2 : ℝ) ^ 5) < Real.log ((5 / 2 : ℝ) ^ 4) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    push_cast at hpow
    linarith
  have hρ_lo : 1 / 2 < ρ := by linarith
  have hρ_hi : ρ < 1 := by
    dsimp only [ρ]
    rw [div_lt_one hlog2, Real.binEntropy]
    have h1 : Real.log (1 / (2 * p)) < 1 / (2 * p) - 1 := by
      have hne : (1 / (2 * p) : ℝ) ≠ 1 := by
        intro heq
        have : 2 * p = 1 := by
          have h := congr_arg (fun x => x * (2 * p)) heq
          field_simp at h
          linarith
        linarith [hp.1]
      exact Real.log_lt_sub_one_of_pos (by positivity) hne
    have h2 : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlg1 : Real.log (1 / (2 * p)) = Real.log p⁻¹ - Real.log 2 := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hp0), Real.log_inv]
      ring
    have hlg2 : Real.log (1 / (2 * (1 - p))) = Real.log (1 - p)⁻¹ - Real.log 2 := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt h1p), Real.log_inv]
      ring
    have hm1 : p * (Real.log p⁻¹ - Real.log 2) < p * (1 / (2 * p) - 1) := by
      rw [← hlg1]; exact mul_lt_mul_of_pos_left h1 hp0
    have hm2 : (1 - p) * (Real.log (1 - p)⁻¹ - Real.log 2) ≤ (1 - p) * (1 / (2 * (1 - p)) - 1) := by
      rw [← hlg2]; exact mul_le_mul_of_nonneg_left h2 (le_of_lt h1p)
    have hr1 : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp
    have hr2 : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by field_simp
    linarith
  have hfrac : 3 / 4 < (ρ + a) / (1 + a) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  exact ⟨hp.1, hp.2, ha_lo, ha_hi, hsum, hsum_gt, hρ_lo, hρ_hi, hfrac⟩

private lemma ceil_strictMono :
    StrictMono (fun s : ℕ => ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊) := by
  have hp := p_tight_bounds
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hinv_gt : (3 / 2 : ℝ) < Real.log 3 / Real.log 2 := by
    have h := hp.2
    rw [div_lt_div_iff₀ hlog3 (by norm_num)] at h
    rw [div_lt_div_iff₀ (by norm_num) hlog2]
    linarith
  intro s₁ s₂ hlt
  have hle : (s₁ : ℝ) + 1 ≤ (s₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have h1 : (⌈(s₁ : ℝ) * Real.log 3 / Real.log 2⌉₊ : ℝ) < (s₁ : ℝ) * Real.log 3 / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h2 : (s₁ : ℝ) * Real.log 3 / Real.log 2 + 1 < (s₂ : ℝ) * Real.log 3 / Real.log 2 := by
    rw [mul_div_assoc, mul_div_assoc]
    nlinarith [hinv_gt, hle]
  have h3 : (s₂ : ℝ) * Real.log 3 / Real.log 2 ≤ (⌈(s₂ : ℝ) * Real.log 3 / Real.log 2⌉₊ : ℝ) :=
    Nat.le_ceil _
  exact_mod_cast lt_of_lt_of_le (lt_trans h1 h2) h3

private lemma my_geom_sum_eq {r : ℝ} (hr : r ≠ 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k = (r ^ N - 1) / (r - 1) := by
  have hmul : (∑ k ∈ Finset.range N, r ^ k) * (r - 1) = r ^ N - 1 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  rw [eq_div_iff hne]
  exact hmul

private lemma sum_rpow_ceil_le (q : ℝ) (hq_lo : 1 / 2 ≤ q) (S : Finset ℕ) (K : ℕ)
    (hK : ∀ s ∈ S, ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊ ≤ K) :
    ∑ s ∈ S, (2 : ℝ) ^ (q * (⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊ : ℝ)) ≤
      4 * (2 : ℝ) ^ (q * (K : ℝ)) := by
  set r : ℝ := (2 : ℝ) ^ q
  have hr_pos : 0 < r := by positivity
  have hr_sq : 2 ≤ r ^ 2 := by
    have h1 : r ^ 2 = (2 : ℝ) ^ (2 * q) := by
      dsimp only [r]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ q) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf
    rw [h1]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (2 * q) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hr_gt : (4 / 3 : ℝ) < r := by nlinarith
  have hr_gt1 : 1 < r := by linarith
  have hterm : ∀ k : ℕ, (2 : ℝ) ^ (q * (k : ℝ)) = r ^ k := by
    intro k
    dsimp only [r]
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hrew : ∑ s ∈ S, (2 : ℝ) ^ (q * (⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊ : ℝ)) =
      ∑ s ∈ S, r ^ (⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊) := by
    refine Finset.sum_congr rfl (fun s _ => hterm _)
  rw [hrew]
  set f : ℕ → ℕ := fun s => ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊
  have hinj : Function.Injective f := ceil_strictMono.injective
  have himg : ∑ s ∈ S, r ^ (f s) = ∑ k ∈ S.image f, r ^ k :=
    (Finset.sum_image (fun x _ y _ h => hinj h)).symm
  rw [himg]
  have hsub : S.image f ⊆ Finset.range (K + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨s, hs, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hK s hs))
  have hle1 : ∑ k ∈ S.image f, r ^ k ≤ ∑ k ∈ Finset.range (K + 1), r ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
  have hgeom : ∑ k ∈ Finset.range (K + 1), r ^ k = (r ^ (K + 1) - 1) / (r - 1) :=
    my_geom_sum_eq (ne_of_gt hr_gt1) (K + 1)
  have hle2 : (r ^ (K + 1) - 1) / (r - 1) ≤ 4 * r ^ K := by
    rw [div_le_iff₀ (by linarith)]
    rw [pow_succ]
    have hpow_nn : 0 ≤ r ^ K := by positivity
    nlinarith
  rw [hterm K]
  linarith

private lemma part1_bound (q q' gq gq' C t0 : ℝ) (n : ℕ)
    (hn_ge : 100 ≤ n) (hq_lo : 1 / 2 ≤ q) (hq'_lo : 1 / 2 ≤ q')
    (hgq_nn : 0 ≤ gq) (hgq'_le : gq' ≤ 1 / 2)
    (hC_pos : 0 < C) (ht0_pos : 0 < t0) (hqt0_le : q * t0 ≤ q' * (n : ℝ))
    (U : ℝ → ℕ → ℝ)
    (hUq : ∀ k, U q k = (2 : ℝ) ^ (q * (k : ℝ)) / ((k : ℝ) + 1) ^ gq)
    (hUq' : U q' n = (2 : ℝ) ^ (q' * (n : ℝ)) / ((n : ℝ) + 1) ^ gq')
    (S1 : Finset ℕ)
    (hS1 : ∀ s ∈ S1, (⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊ : ℝ) < t0 / 2) :
    ∑ s ∈ S1, min (n.choose s : ℝ) (2 * C * U q ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊) ≤
      (1 / 4) * C * U q' n := by
  let m : ℕ → ℕ := fun s => ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊
  let K1 : ℕ := Nat.floor (t0 / 2)
  have hK1_le : (K1 : ℝ) ≤ t0 / 2 := Nat.floor_le (by linarith only [ht0_pos])
  have hS1_K1 : ∀ s ∈ S1, m s ≤ K1 := fun s hs => Nat.le_floor (le_of_lt (hS1 s hs))
  have hterm1 : ∀ s ∈ S1,
      min (n.choose s : ℝ) (2 * C * U q (m s)) ≤ 2 * C * (2 : ℝ) ^ (q * (m s : ℝ)) := by
    intro s _
    have hden_ge : (1 : ℝ) ≤ ((m s : ℝ) + 1) ^ gq :=
      Real.one_le_rpow (by linarith only [Nat.cast_nonneg (α := ℝ) (m s)]) hgq_nn
    have hU_le : U q (m s) ≤ (2 : ℝ) ^ (q * (m s : ℝ)) := by
      rw [hUq]
      exact div_le_self (by positivity) hden_ge
    calc min (n.choose s : ℝ) (2 * C * U q (m s))
        ≤ 2 * C * U q (m s) := min_le_right _ _
      _ ≤ 2 * C * (2 : ℝ) ^ (q * (m s : ℝ)) := mul_le_mul_of_nonneg_left hU_le (by positivity)
  have hsum1 : ∑ s ∈ S1, min (n.choose s : ℝ) (2 * C * U q (m s)) ≤
      8 * C * (2 : ℝ) ^ (q * (K1 : ℝ)) := by
    calc ∑ s ∈ S1, min (n.choose s : ℝ) (2 * C * U q (m s))
        ≤ ∑ s ∈ S1, (2 * C * (2 : ℝ) ^ (q * (m s : ℝ))) := Finset.sum_le_sum hterm1
      _ = 2 * C * ∑ s ∈ S1, (2 : ℝ) ^ (q * (m s : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * C * (4 * (2 : ℝ) ^ (q * (K1 : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_rpow_ceil_le q hq_lo S1 K1 hS1_K1) (by positivity)
      _ = 8 * C * (2 : ℝ) ^ (q * (K1 : ℝ)) := by ring
  have hexp1 : q * (K1 : ℝ) ≤ q' * (n : ℝ) / 2 := by
    have h1 : q * (K1 : ℝ) ≤ q * (t0 / 2) := mul_le_mul_of_nonneg_left hK1_le (by linarith only [hq_lo])
    linarith only [h1, hqt0_le]
  have hpow1 : (2 : ℝ) ^ (q * (K1 : ℝ)) ≤ (2 : ℝ) ^ (q' * (n : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1
  have hkill : 32 * ((n : ℝ) + 1) ^ gq' ≤ (2 : ℝ) ^ (q' * (n : ℝ) / 2) := by
    have h1 : ((n : ℝ) + 1) ^ gq' ≤ (n : ℝ) + 1 := by
      calc ((n : ℝ) + 1) ^ gq' ≤ ((n : ℝ) + 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [Nat.cast_nonneg (α := ℝ) n])
              (by linarith only [hgq'_le])
        _ = (n : ℝ) + 1 := Real.rpow_one _
    have h2 : 32 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (n / 4) := by
      exact_mod_cast nat_exp_quarter_ge n hn_ge
    have h3 : ((n / 4 : ℕ) : ℝ) ≤ q' * (n : ℝ) / 2 := by
      have h4 : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
      have h4R : (4 : ℝ) * ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith only [h4R, hq'_lo, hn_nn]
    have h4 : (2 : ℝ) ^ (n / 4) ≤ (2 : ℝ) ^ (q' * (n : ℝ) / 2) := by
      rw [← Real.rpow_natCast 2 (n / 4)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
    linarith only [h1, h2, h4]
  have hcmp : 8 * (2 : ℝ) ^ (q' * (n : ℝ) / 2) ≤ (1 / 4) * U q' n := by
    rw [hUq']
    have hsplit2 : (2 : ℝ) ^ (q' * (n : ℝ)) = (2 : ℝ) ^ (q' * (n : ℝ) / 2) * (2 : ℝ) ^ (q' * (n : ℝ) / 2) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [hsplit2]
    have hden_pos : 0 < ((n : ℝ) + 1) ^ gq' := by positivity
    have hmul := mul_le_mul_of_nonneg_left hkill (show 0 ≤ (2 : ℝ) ^ (q' * (n : ℝ) / 2) by positivity)
    rw [mul_div_assoc', le_div_iff₀ hden_pos]
    linarith only [hmul]
  calc ∑ s ∈ S1, min (n.choose s : ℝ) (2 * C * U q (m s))
      ≤ 8 * C * (2 : ℝ) ^ (q * (K1 : ℝ)) := hsum1
    _ ≤ 8 * C * (2 : ℝ) ^ (q' * (n : ℝ) / 2) := mul_le_mul_of_nonneg_left hpow1 (by positivity)
    _ = C * (8 * (2 : ℝ) ^ (q' * (n : ℝ) / 2)) := by ring
    _ ≤ C * ((1 / 4) * U q' n) := mul_le_mul_of_nonneg_left hcmp (le_of_lt hC_pos)
    _ = (1 / 4) * C * U q' n := by ring

private lemma part2_bound (q gq C t0 D Uq'n : ℝ) (n : ℕ)
    (hq_lo : 1 / 2 ≤ q) (hgq_nn : 0 ≤ gq) (hgq_le : gq ≤ 1 / 2)
    (hC_pos : 0 < C) (ht0_ge : (n : ℝ) / 2 ≤ t0) (ht0_pos : 0 < t0)
    (hD : D = 12) (hU_pos : 0 < Uq'n)
    (h2_qt0 : (2 : ℝ) ^ (q * t0) / ((n : ℝ) + 1) ^ gq = (2 : ℝ) ^ (-(q * D)) * Uq'n)
    (U : ℝ → ℕ → ℝ)
    (hUq : ∀ k, U q k = (2 : ℝ) ^ (q * (k : ℝ)) / ((k : ℝ) + 1) ^ gq)
    (S2 : Finset ℕ)
    (hS2_lo : ∀ s ∈ S2, t0 / 2 ≤ (⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊ : ℝ))
    (hS2_hi : ∀ s ∈ S2, (⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊ : ℝ) ≤ t0) :
    ∑ s ∈ S2, min (n.choose s : ℝ) (2 * C * U q ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊) ≤
      (1 / 4) * C * Uq'n := by
  let m : ℕ → ℕ := fun s => ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊
  let K2 : ℕ := Nat.floor t0
  have hK2_le : (K2 : ℝ) ≤ t0 := Nat.floor_le (le_of_lt ht0_pos)
  have hS2_K2 : ∀ s ∈ S2, m s ≤ K2 := fun s hs => Nat.le_floor (hS2_hi s hs)
  have h4pow : (4 : ℝ) ^ gq ≤ 2 := by
    calc (4 : ℝ) ^ gq ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hgq_le
      _ = Real.sqrt 4 := (Real.sqrt_eq_rpow 4).symm
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hterm2 : ∀ s ∈ S2,
      min (n.choose s : ℝ) (2 * C * U q (m s)) ≤
        (4 * C / ((n : ℝ) + 1) ^ gq) * (2 : ℝ) ^ (q * (m s : ℝ)) := by
    intro s hs
    have hge_half : t0 / 2 ≤ (m s : ℝ) := hS2_lo s hs
    have hms_ge : ((n : ℝ) + 1) / 4 ≤ (m s : ℝ) + 1 := by linarith only [hge_half, ht0_ge]
    have hden_ge : ((n : ℝ) + 1) ^ gq / 2 ≤ ((m s : ℝ) + 1) ^ gq := by
      calc ((n : ℝ) + 1) ^ gq / 2 ≤ ((n : ℝ) + 1) ^ gq / (4 : ℝ) ^ gq :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h4pow
        _ = (((n : ℝ) + 1) / 4) ^ gq := (Real.div_rpow (by positivity) (by norm_num) gq).symm
        _ ≤ ((m s : ℝ) + 1) ^ gq := Real.rpow_le_rpow (by positivity) hms_ge hgq_nn
    have hU_le : U q (m s) ≤ 2 * (2 : ℝ) ^ (q * (m s : ℝ)) / ((n : ℝ) + 1) ^ gq := by
      rw [hUq]
      have h1 : (2 : ℝ) ^ (q * (m s : ℝ)) / ((m s : ℝ) + 1) ^ gq ≤
          (2 : ℝ) ^ (q * (m s : ℝ)) / (((n : ℝ) + 1) ^ gq / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      have h2 : (2 : ℝ) ^ (q * (m s : ℝ)) / (((n : ℝ) + 1) ^ gq / 2) =
          2 * (2 : ℝ) ^ (q * (m s : ℝ)) / ((n : ℝ) + 1) ^ gq := by ring
      linarith only [h1, h2]
    calc min (n.choose s : ℝ) (2 * C * U q (m s))
        ≤ 2 * C * U q (m s) := min_le_right _ _
      _ ≤ 2 * C * (2 * (2 : ℝ) ^ (q * (m s : ℝ)) / ((n : ℝ) + 1) ^ gq) :=
          mul_le_mul_of_nonneg_left hU_le (by positivity)
      _ = (4 * C / ((n : ℝ) + 1) ^ gq) * (2 : ℝ) ^ (q * (m s : ℝ)) := by ring
  have hpow2 : (2 : ℝ) ^ (q * (K2 : ℝ)) ≤ (2 : ℝ) ^ (q * t0) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hK2_le (by linarith only [hq_lo]))
  have hsum2 : ∑ s ∈ S2, min (n.choose s : ℝ) (2 * C * U q (m s)) ≤
      16 * C * ((2 : ℝ) ^ (q * t0) / ((n : ℝ) + 1) ^ gq) := by
    calc ∑ s ∈ S2, min (n.choose s : ℝ) (2 * C * U q (m s))
        ≤ ∑ s ∈ S2, (4 * C / ((n : ℝ) + 1) ^ gq) * (2 : ℝ) ^ (q * (m s : ℝ)) :=
          Finset.sum_le_sum hterm2
      _ = (4 * C / ((n : ℝ) + 1) ^ gq) * ∑ s ∈ S2, (2 : ℝ) ^ (q * (m s : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * C / ((n : ℝ) + 1) ^ gq) * (4 * (2 : ℝ) ^ (q * (K2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_rpow_ceil_le q hq_lo S2 K2 hS2_K2) (by positivity)
      _ ≤ (4 * C / ((n : ℝ) + 1) ^ gq) * (4 * (2 : ℝ) ^ (q * t0)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow2 (by norm_num)) (by positivity)
      _ = 16 * C * ((2 : ℝ) ^ (q * t0) / ((n : ℝ) + 1) ^ gq) := by ring
  rw [h2_qt0] at hsum2
  have h2D : (2 : ℝ) ^ (-(q * D)) ≤ 1 / 64 := by
    have hexp : -(q * D) ≤ (-6 : ℝ) := by rw [hD]; linarith only [hq_lo]
    calc (2 : ℝ) ^ (-(q * D)) ≤ (2 : ℝ) ^ (-6 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = ((2 : ℝ) ^ (6 : ℝ))⁻¹ := Real.rpow_neg (by norm_num) 6
      _ = ((2 : ℝ) ^ (6 : ℕ))⁻¹ := by rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ = 1 / 64 := by norm_num
  have hmul : 16 * C * ((2 : ℝ) ^ (-(q * D)) * Uq'n) ≤ 16 * C * ((1 / 64) * Uq'n) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2D (le_of_lt hU_pos)) (by positivity)
  linarith only [hsum2, hmul]

private lemma part3_bound (C0 C t0 D Uq'n : ℝ) (n : ℕ)
    (hC0_pos : 0 < C0) (hC_hi : 3072 * C0 ≤ C) (hD : D = 12) (hU_pos : 0 < Uq'n)
    (htilted : ∀ s ≤ n, (n.choose s : ℝ) ≤
      C0 * (2 : ℝ) ^ ((Real.binEntropy (Real.log 2 / Real.log 3) / Real.log 2) * (n : ℝ) +
        (Real.log ((Real.log 2 / Real.log 3) / (1 - Real.log 2 / Real.log 3)) / Real.log 3) *
          ((n : ℝ) - (s : ℝ) / (Real.log 2 / Real.log 3))) / Real.sqrt ((n : ℝ) + 1))
    (h2_at0 : (2 : ℝ) ^ (((Real.binEntropy (Real.log 2 / Real.log 3) / Real.log 2) +
        (Real.log ((Real.log 2 / Real.log 3) / (1 - Real.log 2 / Real.log 3)) / Real.log 3)) * (n : ℝ) -
        (Real.log ((Real.log 2 / Real.log 3) / (1 - Real.log 2 / Real.log 3)) / Real.log 3) * (t0 - 1)) /
        Real.sqrt ((n : ℝ) + 1) =
      (2 : ℝ) ^ ((Real.log ((Real.log 2 / Real.log 3) / (1 - Real.log 2 / Real.log 3)) / Real.log 3) * (D + 1)) * Uq'n)
    (term : ℕ → ℝ) (hterm_le : ∀ s, term s ≤ (n.choose s : ℝ))
    (S_hi : Finset ℕ)
    (hS_hi_le : ∀ s ∈ S_hi, s ≤ n)
    (hS_hi_gt : ∀ s ∈ S_hi, t0 < (⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊ : ℝ)) :
    ∑ s ∈ S_hi, term s ≤ (1 / 2) * C * Uq'n := by
  set p : ℝ := Real.log 2 / Real.log 3
  set ρ : ℝ := Real.binEntropy p / Real.log 2
  set a : ℝ := Real.log (p / (1 - p)) / Real.log 3
  obtain ⟨hp_lo, hp_hi, ha_lo, ha_hi, _, _, _, _, _⟩ := param_facts
  have hp0 : 0 < p := by linarith only [hp_lo]
  have h1p : 0 < 1 - p := by linarith only [hp_hi]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  by_cases hne : S_hi.Nonempty
  · set s0 : ℕ := S_hi.min' hne
    have hs0_mem : s0 ∈ S_hi := Finset.min'_mem S_hi hne
    have hs0_gt : t0 < (⌈(s0 : ℝ) * Real.log 3 / Real.log 2⌉₊ : ℝ) := hS_hi_gt s0 hs0_mem
    have hs0_p : t0 - 1 < (s0 : ℝ) / p := by
      have hceil : (⌈(s0 : ℝ) * Real.log 3 / Real.log 2⌉₊ : ℝ) < (s0 : ℝ) * Real.log 3 / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have heq : (s0 : ℝ) * Real.log 3 / Real.log 2 = (s0 : ℝ) / p := by
        dsimp only [p]; field_simp
      linarith only [hs0_gt, hceil, heq]
    set r3 : ℝ := (1 - p) / p
    have hr3_pos : 0 < r3 := by positivity
    have hr3_le : r3 ≤ 2 / 3 := by
      dsimp only [r3]; rw [div_le_iff₀ hp0]; linarith only [hp_lo]
    have hr3_eq : (2 : ℝ) ^ (-(a / p)) = r3 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hexp : Real.log 2 * (-(a / p)) = Real.log ((1 - p) / p) := by
        have ha_eq : Real.log 2 * a = p * (Real.log p - Real.log (1 - p)) := by
          dsimp only [a]
          rw [Real.log_div (ne_of_gt hp0) (ne_of_gt h1p)]
          dsimp only [p]
          field_simp
        rw [Real.log_div (ne_of_gt h1p) (ne_of_gt hp0)]
        have hp_ne : p ≠ 0 := ne_of_gt hp0
        calc Real.log 2 * (-(a / p)) = -(Real.log 2 * a) / p := by ring
          _ = -(p * (Real.log p - Real.log (1 - p))) / p := by rw [ha_eq]
          _ = Real.log (1 - p) - Real.log p := by field_simp; ring
      rw [hexp, Real.exp_log (by positivity)]
    have hterm3 : ∀ s ∈ S_hi,
        term s ≤ (C0 * (2 : ℝ) ^ ((ρ + a) * (n : ℝ) - a * (t0 - 1)) / Real.sqrt ((n : ℝ) + 1)) *
          r3 ^ (s - s0) := by
      intro s hs
      have hsn : s ≤ n := hS_hi_le s hs
      have hs_ge : s0 ≤ s := Finset.min'_le S_hi s hs
      have hs_cast : (s : ℝ) = (s0 : ℝ) + ((s - s0 : ℕ) : ℝ) := by
        have : s = s0 + (s - s0) := (Nat.add_sub_of_le hs_ge).symm
        exact_mod_cast this
      have htil := htilted s hsn
      have hpow_fac : (2 : ℝ) ^ (ρ * (n : ℝ) + a * ((n : ℝ) - (s : ℝ) / p)) =
          (2 : ℝ) ^ ((ρ + a) * (n : ℝ) - a * ((s0 : ℝ) / p)) * r3 ^ (s - s0) := by
        have hexp : ρ * (n : ℝ) + a * ((n : ℝ) - (s : ℝ) / p) =
            ((ρ + a) * (n : ℝ) - a * ((s0 : ℝ) / p)) + (-(a / p)) * ((s - s0 : ℕ) : ℝ) := by
          rw [hs_cast]; ring
        rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, hr3_eq]
      have hpow_le : (2 : ℝ) ^ ((ρ + a) * (n : ℝ) - a * ((s0 : ℝ) / p)) ≤
          (2 : ℝ) ^ ((ρ + a) * (n : ℝ) - a * (t0 - 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hs0_p, ha_lo])
      calc term s ≤ (n.choose s : ℝ) := hterm_le s
        _ ≤ C0 * (2 : ℝ) ^ (ρ * (n : ℝ) + a * ((n : ℝ) - (s : ℝ) / p)) / Real.sqrt ((n : ℝ) + 1) := htil
        _ = (C0 * (2 : ℝ) ^ ((ρ + a) * (n : ℝ) - a * ((s0 : ℝ) / p)) / Real.sqrt ((n : ℝ) + 1)) * r3 ^ (s - s0) := by
              rw [hpow_fac]; ring
        _ ≤ (C0 * (2 : ℝ) ^ ((ρ + a) * (n : ℝ) - a * (t0 - 1)) / Real.sqrt ((n : ℝ) + 1)) * r3 ^ (s - s0) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hC0_pos)) (by positivity)
    have hgeom3 : ∑ s ∈ S_hi, r3 ^ (s - s0) ≤ 3 := by
      have hinj : Set.InjOn (fun s : ℕ => s - s0) S_hi := by
        intro x hx y hy hxy
        have hx0 : s0 ≤ x := Finset.min'_le S_hi x hx
        have hy0 : s0 ≤ y := Finset.min'_le S_hi y hy
        dsimp only at hxy
        omega
      have himg : ∑ s ∈ S_hi, r3 ^ (s - s0) = ∑ k ∈ S_hi.image (fun s => s - s0), r3 ^ k :=
        (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
      rw [himg]
      have hsub : S_hi.image (fun s => s - s0) ⊆ Finset.range (n + 1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨s, hs, rfl⟩
        have hsn : s ≤ n := hS_hi_le s hs
        exact Finset.mem_range.mpr (by omega)
      have hle1 : ∑ k ∈ S_hi.image (fun s => s - s0), r3 ^ k ≤ ∑ k ∈ Finset.range (n + 1), r3 ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
      have hr3_ne : r3 ≠ 1 := ne_of_lt (by linarith only [hr3_le])
      have hgs : ∑ k ∈ Finset.range (n + 1), r3 ^ k = (r3 ^ (n + 1) - 1) / (r3 - 1) :=
        my_geom_sum_eq hr3_ne (n + 1)
      have hgs_eq : (r3 ^ (n + 1) - 1) / (r3 - 1) = (1 - r3 ^ (n + 1)) / (1 - r3) := by
        have hne1 : r3 - 1 ≠ 0 := by linarith only [hr3_le]
        have hne2 : 1 - r3 ≠ 0 := by linarith only [hr3_le]
        field_simp; ring
      have hle2 : (1 - r3 ^ (n + 1)) / (1 - r3) ≤ 3 := by
        rw [div_le_iff₀ (by linarith only [hr3_le])]
        have hpow_nn : 0 ≤ r3 ^ (n + 1) := by positivity
        linarith only [hr3_le, hpow_nn]
      linarith only [hle1, hgs, hgs_eq, hle2]
    have h2aD : (2 : ℝ) ^ (a * (D + 1)) ≤ 512 := by
      have hexp : a * (D + 1) ≤ 9 := by rw [hD]; linarith only [ha_hi]
      calc (2 : ℝ) ^ (a * (D + 1)) ≤ (2 : ℝ) ^ (9 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = (2 : ℝ) ^ (9 : ℕ) := by rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ = 512 := by norm_num
    have hsum3 : ∑ s ∈ S_hi, term s ≤ 1536 * C0 * Uq'n := by
      calc ∑ s ∈ S_hi, term s
          ≤ ∑ s ∈ S_hi, (C0 * (2 : ℝ) ^ ((ρ + a) * (n : ℝ) - a * (t0 - 1)) / Real.sqrt ((n : ℝ) + 1)) * r3 ^ (s - s0) :=
            Finset.sum_le_sum hterm3
        _ = (C0 * (2 : ℝ) ^ ((ρ + a) * (n : ℝ) - a * (t0 - 1)) / Real.sqrt ((n : ℝ) + 1)) * ∑ s ∈ S_hi, r3 ^ (s - s0) :=
            (Finset.mul_sum _ _ _).symm
        _ = C0 * ((2 : ℝ) ^ ((ρ + a) * (n : ℝ) - a * (t0 - 1)) / Real.sqrt ((n : ℝ) + 1)) * ∑ s ∈ S_hi, r3 ^ (s - s0) := by ring
        _ = C0 * ((2 : ℝ) ^ (a * (D + 1)) * Uq'n) * ∑ s ∈ S_hi, r3 ^ (s - s0) := by rw [h2_at0]
        _ ≤ C0 * (512 * Uq'n) * 3 := by
            have h1 : C0 * ((2 : ℝ) ^ (a * (D + 1)) * Uq'n) ≤ C0 * (512 * Uq'n) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2aD (le_of_lt hU_pos)) (le_of_lt hC0_pos)
            have hsum_nn : 0 ≤ ∑ s ∈ S_hi, r3 ^ (s - s0) := Finset.sum_nonneg (fun _ _ => by positivity)
            exact mul_le_mul h1 hgeom3 hsum_nn (by positivity)
        _ = 1536 * C0 * Uq'n := by ring
    have hC_half : 1536 * C0 * Uq'n ≤ (1 / 2) * C * Uq'n :=
      mul_le_mul_of_nonneg_right (by linarith only [hC_hi]) (le_of_lt hU_pos)
    linarith only [hsum3, hC_half]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hC_pos : 0 < C := by linarith only [hC0_pos, hC_hi]
    positivity

private lemma p_gt_five_eighths : (5 / 8 : ℝ) < Real.log 2 / Real.log 3 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) hlog3]
  have h1 : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  linarith

private lemma rho_gt_two_thirds :
    let p : ℝ := Real.log 2 / Real.log 3
    let ρ : ℝ := Real.binEntropy p / Real.log 2
    let a : ℝ := Real.log (p / (1 - p)) / Real.log 3
    (4 / 3 < ρ + a) ∧ (2 / 3 < ρ) ∧ (a / (ρ + a) ≤ 1 / 2) := by
  dsimp only
  set p : ℝ := Real.log 2 / Real.log 3
  set ρ : ℝ := Real.binEntropy p / Real.log 2
  set a : ℝ := Real.log (p / (1 - p)) / Real.log 3
  obtain ⟨_, hp_hi, ha_lo, ha_hi, hρa_eq, _, _, _, _⟩ := param_facts
  have hp58 : (5 / 8 : ℝ) < p := p_gt_five_eighths
  have h1p : 0 < 1 - p := by linarith only [hp_hi]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hρa43 : 4 / 3 < ρ + a := by
    rw [hρa_eq, lt_div_iff₀ hlog2]
    have hinv : (8 / 3 : ℝ) < (1 - p)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) h1p]
      norm_num
      linarith only [hp58]
    have hlg : Real.log (8 / 3) < -Real.log (1 - p) := by
      rw [← Real.log_inv]
      exact Real.log_lt_log (by norm_num) hinv
    have hpow : Real.log ((2 : ℝ) ^ 4) < Real.log ((8 / 3 : ℝ) ^ 3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    push_cast at hpow
    linarith only [hlg, hpow]
  have hρ23 : 2 / 3 < ρ := by linarith only [hρa43, ha_hi]
  have hratio : a / (ρ + a) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith only [hρa43])]
    linarith only [hρ23, ha_hi]
  exact ⟨hρa43, hρ23, hratio⟩

private lemma entropy_contraction_trunc :
    let p : ℝ := Real.log 2 / Real.log 3
    let ρ : ℝ := Real.binEntropy p / Real.log 2
    let a : ℝ := Real.log (p / (1 - p)) / Real.log 3
    let U : ℝ → ℕ → ℝ := fun q n => (2 : ℝ) ^ (q * n) / ((n : ℝ) + 1) ^ ((1 - q) / (2 * (1 - ρ)))
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℝ, ρ ≤ q → q ≤ 1 → ∀ n : ℕ,
      (∑ s ∈ Finset.range (n + 1),
        if ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊ ≤ n then
          min (n.choose s : ℝ) (2 * C * U q ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊)
        else (n.choose s : ℝ)) ≤ C * U (q * (ρ + a) / (q + a)) n := by
  dsimp only
  set p : ℝ := Real.log 2 / Real.log 3
  set ρ : ℝ := Real.binEntropy p / Real.log 2
  set a : ℝ := Real.log (p / (1 - p)) / Real.log 3
  set U : ℝ → ℕ → ℝ := fun q n => (2 : ℝ) ^ (q * n) / ((n : ℝ) + 1) ^ ((1 - q) / (2 * (1 - ρ)))
  obtain ⟨hp_lo, hp_hi, ha_lo, ha_hi, hρa_eq, hρa_gt, hρ_lo, hρ_hi, hfrac_gt⟩ := param_facts
  obtain ⟨C0, hC0_pos, htilted⟩ := image_tilted_atom
  have h1ρ : 0 < 1 - ρ := by linarith only [hρ_hi]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_ex : ∃ C : ℝ, 1 ≤ C ∧ 3072 * C0 ≤ C ∧ (1024 : ℝ) ^ 10 * 11 ≤ C :=
    ⟨max (max 1 (3072 * C0)) ((1024 : ℝ) ^ 10 * 11),
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_max_right _ _⟩
  obtain ⟨C, hC1, hC_hi, hC_sm⟩ := hC_ex
  have hC_pos : 0 < C := by linarith only [hC1]
  refine ⟨C, hC1, ?_⟩
  intro q hq_lo hq_hi n
  set q' : ℝ := q * (ρ + a) / (q + a)
  have hqa_pos : 0 < q + a := by linarith only [hq_lo, hρ_lo, ha_lo]
  have hq'_lo : ρ ≤ q' := by
    dsimp only [q']; rw [le_div_iff₀ hqa_pos]; nlinarith only [hq_lo, ha_lo]
  have hq'_hi : q' ≤ 1 := by
    dsimp only [q']; rw [div_le_iff₀ hqa_pos]; nlinarith only [hq_hi, hq_lo, hρ_lo, hρ_hi, ha_lo]
  set gq : ℝ := (1 - q) / (2 * (1 - ρ))
  set gq' : ℝ := (1 - q') / (2 * (1 - ρ))
  have hgq_nn : 0 ≤ gq := div_nonneg (by linarith only [hq_hi]) (by linarith only [h1ρ])
  have hgq_le : gq ≤ 1 / 2 := by
    dsimp only [gq]; rw [div_le_div_iff₀ (by linarith only [h1ρ]) (by norm_num)]; linarith only [hq_lo]
  have hgq'_le : gq' ≤ 1 / 2 := by
    dsimp only [gq']; rw [div_le_div_iff₀ (by linarith only [h1ρ]) (by norm_num)]; linarith only [hq'_lo]
  have hU_pos : 0 < U q' n := by dsimp only [U]; positivity
  let m : ℕ → ℕ := fun s => ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊
  let term : ℕ → ℝ := fun s =>
    if m s ≤ n then min (n.choose s : ℝ) (2 * C * U q (m s)) else (n.choose s : ℝ)
  have hterm_choose : ∀ s, term s ≤ (n.choose s : ℝ) := by
    intro s; dsimp only [term]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  by_cases hn100 : n < 100
  · have hsum_le : ∑ s ∈ Finset.range (n + 1), term s ≤ (2 : ℝ) ^ n := by
      calc ∑ s ∈ Finset.range (n + 1), term s
          ≤ ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) :=
            Finset.sum_le_sum (fun s _ => hterm_choose s)
        _ = ((∑ s ∈ Finset.range (n + 1), n.choose s : ℕ) : ℝ) := by push_cast; rfl
        _ = ((2 ^ n : ℕ) : ℝ) := by rw [Nat.sum_range_choose]
        _ = (2 : ℝ) ^ n := by push_cast; rfl
    have hpow_le : (2 : ℝ) ^ n ≤ (1024 : ℝ) ^ 10 := by
      have h1024 : (1024 : ℝ) ^ 10 = ((2 : ℝ) ^ 10) ^ 10 := by norm_num
      have hle : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (10 * 10) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_mul] at hle; linarith only [h1024, hle]
    have hq'_pos : 0 < q' := by linarith only [hq'_lo, hρ_lo]
    have hnum_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (q' * (n : ℝ)) := by
      calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
        _ ≤ (2 : ℝ) ^ (q' * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
    have hden_le : ((n : ℝ) + 1) ^ gq' ≤ 11 := by
      have hn1_le : (n : ℝ) + 1 ≤ 100 := by
        have : n + 1 ≤ 100 := by omega
        exact_mod_cast this
      calc ((n : ℝ) + 1) ^ gq' ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [Nat.cast_nonneg (α := ℝ) n]) hgq'_le
        _ ≤ (100 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hn1_le (by norm_num)
        _ = Real.sqrt 100 := (Real.sqrt_eq_rpow 100).symm
        _ = 10 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ 11 := by norm_num
    have hU_ge : 1 / 11 ≤ U q' n := by
      dsimp only [U]
      change 1 / 11 ≤ (2 : ℝ) ^ (q' * (n : ℝ)) / ((n : ℝ) + 1) ^ gq'
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith only [hnum_ge, hden_le]
    have hCU : (1024 : ℝ) ^ 10 ≤ C * U q' n := by
      calc (1024 : ℝ) ^ 10 = ((1024 : ℝ) ^ 10 * 11) * (1 / 11) := by ring
        _ ≤ C * U q' n := mul_le_mul hC_sm hU_ge (by norm_num) (le_of_lt hC_pos)
    linarith only [hsum_le, hpow_le, hCU]
  have hn_ge : 100 ≤ n := by omega
  have hnR_ge : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  set L : ℝ := Real.log ((n : ℝ) + 1) / Real.log 2
  have hL_nn : 0 ≤ L := div_nonneg (Real.log_nonneg (by linarith only [hnR_ge])) (le_of_lt hlog2)
  have h2L : (2 : ℝ) ^ L = (n : ℝ) + 1 := by
    dsimp only [L]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [mul_div_cancel₀ _ (ne_of_gt hlog2), Real.exp_log (by positivity)]
  have hL_ub : L ≤ (n : ℝ) / 2 - 24 := by
    have hnat : (n : ℝ) + 1 ≤ (2 : ℝ) ^ ((n - 48) / 2) := by
      exact_mod_cast nat_exp_half_ge n hn_ge
    have hexp_le : (((n - 48) / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 - 24 := by
      have h2 : 2 * ((n - 48) / 2) + 48 ≤ n := by omega
      have h2R : (2 : ℝ) * (((n - 48) / 2 : ℕ) : ℝ) + 48 ≤ (n : ℝ) := by exact_mod_cast h2
      linarith only [h2R]
    have hrpow : (n : ℝ) + 1 ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - 24) := by
      calc (n : ℝ) + 1 ≤ (2 : ℝ) ^ ((n - 48) / 2) := hnat
        _ = (2 : ℝ) ^ ((((n - 48) / 2 : ℕ) : ℝ)) := (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - 24) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    rw [← h2L] at hrpow
    by_contra hlt
    push Not at hlt
    have hst : (2 : ℝ) ^ ((n : ℝ) / 2 - 24) < (2 : ℝ) ^ L :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    linarith only [hrpow, hst]
  set D : ℝ := 12
  set t0 : ℝ := (ρ + a) * (n : ℝ) / (q + a) - (1 / 2 - gq) * L / (q + a) - D
  have ht0_ge : (n : ℝ) / 2 ≤ t0 := by
    have h1 : (3 / 4 : ℝ) * (n : ℝ) ≤ (ρ + a) * (n : ℝ) / (q + a) := by
      have hqa_le : q + a ≤ 1 + a := by linarith only [hq_hi]
      have hdiv : (ρ + a) / (1 + a) ≤ (ρ + a) / (q + a) :=
        div_le_div_of_nonneg_left (by linarith only [hρa_gt]) hqa_pos hqa_le
      have hge34 : (3 / 4 : ℝ) ≤ (ρ + a) / (q + a) := le_trans (le_of_lt hfrac_gt) hdiv
      have heq : (ρ + a) * (n : ℝ) / (q + a) = ((ρ + a) / (q + a)) * (n : ℝ) := by ring
      rw [heq]; nlinarith only [hge34, hnR_ge]
    have h2 : (1 / 2 - gq) * L / (q + a) ≤ L / 2 := by
      have hnum : (1 / 2 - gq) * L ≤ (1 / 2) * L := by nlinarith only [hgq_nn, hL_nn]
      have hden : (1 : ℝ) ≤ q + a := by linarith only [hq_lo, hρa_gt]
      calc (1 / 2 - gq) * L / (q + a) ≤ (1 / 2) * L / (q + a) :=
            div_le_div_of_nonneg_right hnum (le_of_lt hqa_pos)
        _ ≤ (1 / 2) * L / 1 := div_le_div_of_nonneg_left (by linarith only [hL_nn]) (by norm_num) hden
        _ = L / 2 := by ring
    dsimp only [t0, D]; linarith only [h1, h2, hL_ub]
  have ht0_pos : 0 < t0 := by linarith only [ht0_ge, hnR_ge]
  have ht0_le_n : t0 ≤ (n : ℝ) := by
    have hterm_nn : 0 ≤ (1 / 2 - gq) * L / (q + a) :=
      div_nonneg (mul_nonneg (by linarith only [hgq_le]) hL_nn) (le_of_lt hqa_pos)
    have hdiv_le : (ρ + a) * (n : ℝ) / (q + a) ≤ (n : ℝ) := by
      rw [div_le_iff₀ hqa_pos]
      nlinarith only [hq_lo, hnR_ge]
    dsimp only [t0, D]
    linarith only [hterm_nn, hdiv_le]
  have hqt0_le : q * t0 ≤ q' * (n : ℝ) := by
    have hterm_nn : 0 ≤ (1 / 2 - gq) * L / (q + a) :=
      div_nonneg (mul_nonneg (by linarith only [hgq_le]) hL_nn) (le_of_lt hqa_pos)
    have ht0_le : t0 ≤ (ρ + a) * (n : ℝ) / (q + a) := by dsimp only [t0, D]; linarith only [hterm_nn]
    have hmul := mul_le_mul_of_nonneg_left ht0_le (show 0 ≤ q by linarith only [hq_lo, hρ_lo])
    have heq : q * ((ρ + a) * (n : ℝ) / (q + a)) = q' * (n : ℝ) := by dsimp only [q']; ring
    linarith only [hmul, heq]
  have hgq_diff : gq' - gq = q * (1 / 2 - gq) / (q + a) := by
    dsimp only [gq', gq, q']
    have hne1 : 2 * (1 - ρ) ≠ 0 := by linarith only [h1ρ]
    have hne2 : q + a ≠ 0 := ne_of_gt hqa_pos
    field_simp; ring
  have hgq'_comp : 1 / 2 - gq' = a * (1 / 2 - gq) / (q + a) := by
    dsimp only [gq', gq, q']
    have hne1 : 2 * (1 - ρ) ≠ 0 := by linarith only [h1ρ]
    have hne2 : q + a ≠ 0 := ne_of_gt hqa_pos
    field_simp; ring
  have h2_qt0 : (2 : ℝ) ^ (q * t0) / ((n : ℝ) + 1) ^ gq = (2 : ℝ) ^ (-(q * D)) * U q' n := by
    have hpow_n : ((n : ℝ) + 1) ^ (-(gq' - gq)) = (2 : ℝ) ^ (-(gq' - gq) * L) := by
      rw [← h2L, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
    have hexp : q * t0 = q' * (n : ℝ) + (-(gq' - gq) * L) + (-(q * D)) := by
      dsimp only [t0, q']; rw [hgq_diff]; have hne : q + a ≠ 0 := ne_of_gt hqa_pos; field_simp; ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← hpow_n]
    have hden_eq : ((n : ℝ) + 1) ^ (-(gq' - gq)) / ((n : ℝ) + 1) ^ gq = (((n : ℝ) + 1) ^ gq')⁻¹ := by
      rw [← Real.rpow_sub (by positivity : (0 : ℝ) < (n : ℝ) + 1), ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      congr 1; ring
    dsimp only [U]
    change (2 : ℝ) ^ (q' * (n : ℝ)) * ((n : ℝ) + 1) ^ (-(gq' - gq)) * (2 : ℝ) ^ (-(q * D)) / ((n : ℝ) + 1) ^ gq =
      (2 : ℝ) ^ (-(q * D)) * ((2 : ℝ) ^ (q' * (n : ℝ)) / ((n : ℝ) + 1) ^ gq')
    calc _ = (2 : ℝ) ^ (-(q * D)) * (2 : ℝ) ^ (q' * (n : ℝ)) * (((n : ℝ) + 1) ^ (-(gq' - gq)) / ((n : ℝ) + 1) ^ gq) := by ring
      _ = (2 : ℝ) ^ (-(q * D)) * (2 : ℝ) ^ (q' * (n : ℝ)) * (((n : ℝ) + 1) ^ gq')⁻¹ := by rw [hden_eq]
      _ = _ := by ring
  have h2_at0 : (2 : ℝ) ^ ((ρ + a) * (n : ℝ) - a * (t0 - 1)) / Real.sqrt ((n : ℝ) + 1) =
      (2 : ℝ) ^ (a * (D + 1)) * U q' n := by
    have hsq : Real.sqrt ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hpow_n : ((n : ℝ) + 1) ^ (1 / 2 - gq') = (2 : ℝ) ^ ((1 / 2 - gq') * L) := by
      rw [← h2L, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
    have hexp : (ρ + a) * (n : ℝ) - a * (t0 - 1) = q' * (n : ℝ) + (1 / 2 - gq') * L + a * (D + 1) := by
      dsimp only [t0, q']; rw [hgq'_comp]; have hne : q + a ≠ 0 := ne_of_gt hqa_pos; field_simp; ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← hpow_n, hsq]
    have hden_eq : ((n : ℝ) + 1) ^ (1 / 2 - gq') / ((n : ℝ) + 1) ^ (1 / 2 : ℝ) = (((n : ℝ) + 1) ^ gq')⁻¹ := by
      rw [← Real.rpow_sub (by positivity : (0 : ℝ) < (n : ℝ) + 1), ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      congr 1; ring
    dsimp only [U]
    change (2 : ℝ) ^ (q' * (n : ℝ)) * ((n : ℝ) + 1) ^ (1 / 2 - gq') * (2 : ℝ) ^ (a * (D + 1)) / ((n : ℝ) + 1) ^ (1 / 2 : ℝ) =
      (2 : ℝ) ^ (a * (D + 1)) * ((2 : ℝ) ^ (q' * (n : ℝ)) / ((n : ℝ) + 1) ^ gq')
    calc _ = (2 : ℝ) ^ (a * (D + 1)) * (2 : ℝ) ^ (q' * (n : ℝ)) * (((n : ℝ) + 1) ^ (1 / 2 - gq') / ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) := by ring
      _ = (2 : ℝ) ^ (a * (D + 1)) * (2 : ℝ) ^ (q' * (n : ℝ)) * (((n : ℝ) + 1) ^ gq')⁻¹ := by rw [hden_eq]
      _ = _ := by ring
  let S_lo := (Finset.range (n + 1)).filter (fun s => (m s : ℝ) ≤ t0)
  let S_hi := (Finset.range (n + 1)).filter (fun s => ¬((m s : ℝ) ≤ t0))
  let S1 := S_lo.filter (fun s => (m s : ℝ) < t0 / 2)
  let S2 := S_lo.filter (fun s => ¬((m s : ℝ) < t0 / 2))
  have hsplit : ∑ s ∈ Finset.range (n + 1), term s =
      (∑ s ∈ S1, term s) + (∑ s ∈ S2, term s) + (∑ s ∈ S_hi, term s) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun s => (m s : ℝ) ≤ t0) term).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not S_lo (fun s => (m s : ℝ) < t0 / 2) term).symm
    linarith only [h1, h2]
  have hterm_lo_eq : ∀ s ∈ S_lo, term s = min (n.choose s : ℝ) (2 * C * U q (m s)) := by
    intro s hs
    have hms_t0 : (m s : ℝ) ≤ t0 := (Finset.mem_filter.mp hs).2
    have hms_n : m s ≤ n := by exact_mod_cast le_trans hms_t0 ht0_le_n
    dsimp only [term]
    rw [if_pos hms_n]
  have hP1 : ∑ s ∈ S1, term s ≤ (1 / 4) * C * U q' n := by
    have hcongr : ∑ s ∈ S1, term s =
        ∑ s ∈ S1, min (n.choose s : ℝ) (2 * C * U q (m s)) :=
      Finset.sum_congr rfl (fun s hs => hterm_lo_eq s (Finset.mem_filter.mp hs).1)
    rw [hcongr]
    exact part1_bound q q' gq gq' C t0 n hn_ge (by linarith only [hq_lo, hρ_lo]) (by linarith only [hq'_lo, hρ_lo])
      hgq_nn hgq'_le hC_pos ht0_pos hqt0_le U (fun k => rfl) rfl S1
      (fun s hs => (Finset.mem_filter.mp hs).2)
  have hP2 : ∑ s ∈ S2, term s ≤ (1 / 4) * C * U q' n := by
    have hcongr : ∑ s ∈ S2, term s =
        ∑ s ∈ S2, min (n.choose s : ℝ) (2 * C * U q (m s)) :=
      Finset.sum_congr rfl (fun s hs => hterm_lo_eq s (Finset.mem_filter.mp hs).1)
    rw [hcongr]
    exact part2_bound q gq C t0 D (U q' n) n (by linarith only [hq_lo, hρ_lo]) hgq_nn hgq_le
      hC_pos ht0_ge ht0_pos rfl hU_pos h2_qt0 U (fun k => rfl) S2
      (fun s hs => not_lt.mp (Finset.mem_filter.mp hs).2)
      (fun s hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2)
  have hP3 : ∑ s ∈ S_hi, term s ≤ (1 / 2) * C * U q' n :=
    part3_bound C0 C t0 D (U q' n) n hC0_pos hC_hi rfl hU_pos
      (fun s hs => htilted n s hs) h2_at0 term hterm_choose S_hi
      (fun s hs => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1))
      (fun s hs => lt_of_not_ge (Finset.mem_filter.mp hs).2)
  linarith only [hsplit, hP1, hP2, hP3]

-- Collatz dynamics & affine forward-image helpers
private def T_c (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def V_c (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T_c y) k

private lemma V_c_succ_left (k x : ℕ) : V_c (k + 1) x = V_c k (T_c x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change T_c (V_c (k + 1) x) = T_c (V_c k (T_c x))
    rw [ih]

private lemma V_c_add (a b x : ℕ) : V_c (a + b) x = V_c b (V_c a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change T_c (V_c (a + b) x) = T_c (V_c b (V_c a x))
    rw [ih]

private def oddSet (n x : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j => V_c j.val x % 2 = 1)

private lemma oddSet_card_succ (n x : ℕ) :
    (oddSet (n + 1) x).card = (oddSet n x).card + if V_c n x % 2 = 1 then 1 else 0 := by
  have heq : oddSet (n + 1) x =
      (oddSet n x).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ ∪
        if V_c n x % 2 = 1 then {Fin.last n} else ∅ := by
    ext j
    simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    by_cases hj : j = Fin.last n
    · subst hj
      simp only [Fin.val_last, Fin.castSucc_ne_last, and_false, exists_false, false_or]
      split_ifs with h
      · simp [h]
      · simp [h]
    · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      have hne : Fin.castSucc k ≠ Fin.last n := Fin.castSucc_ne_last k
      simp only [Fin.val_castSucc]
      constructor
      · intro hk
        left; exact ⟨k, hk, rfl⟩
      · rintro (⟨k', hk', he⟩ | hr)
        · have : k' = k := Fin.castSucc_injective n he
          rwa [← this]
        · split_ifs at hr
          · exact absurd (Finset.mem_singleton.mp hr) hne
          · exact absurd hr (Finset.notMem_empty _)
  rw [heq]
  have hdisj : Disjoint ((oddSet n x).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩)
      (if V_c n x % 2 = 1 then {Fin.last n} else ∅) := by
    rw [Finset.disjoint_left]
    intro j hj
    rcases Finset.mem_map.mp hj with ⟨k, _, rfl⟩
    split_ifs
    · simp [Fin.castSucc_ne_last]
    · simp
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
  split_ifs <;> simp

private lemma mod_pow_of_oddSet_eq :
    ∀ n x y : ℕ, oddSet n x = oddSet n y → x % 2 ^ n = y % 2 ^ n := by
  intro n
  induction n with
  | zero => intro x y _; simp [Nat.mod_one]
  | succ n ih =>
    intro x y h
    have h0 : x % 2 = y % 2 := by
      have hmem : (0 : Fin (n + 1)) ∈ oddSet (n + 1) x ↔ (0 : Fin (n + 1)) ∈ oddSet (n + 1) y := by
        rw [h]
      simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero] at hmem
      change x % 2 = 1 ↔ y % 2 = 1 at hmem
      omega
    have htail : oddSet n (T_c x) = oddSet n (T_c y) := by
      ext k
      have hmem : k.succ ∈ oddSet (n + 1) x ↔ k.succ ∈ oddSet (n + 1) y := by rw [h]
      simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, V_c_succ_left] at hmem ⊢
      exact hmem
    have hTmod : T_c x % 2 ^ n = T_c y % 2 ^ n := ih (T_c x) (T_c y) htail
    have hdiv_sub : ∀ u v : ℕ, u ≤ v → u % 2 ^ n = v % 2 ^ n → 2 ^ n ∣ (v - u) := by
      intro u v huv hmod
      exact (Nat.modEq_iff_dvd' huv).mp hmod
    have hstep : ∀ a b : ℕ, a ≤ b → a % 2 = b % 2 → T_c a % 2 ^ n = T_c b % 2 ^ n →
        a % 2 ^ (n + 1) = b % 2 ^ (n + 1) := by
      intro a b hab hp hm
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      by_cases ha0 : a % 2 = 0
      · have hb0 : b % 2 = 0 := by omega
        have hTa : T_c a = a / 2 := by simp [T_c, ha0]
        have hTb : T_c b = b / 2 := by simp [T_c, hb0]
        rw [hTa, hTb] at hm
        have hdvd : 2 ^ n ∣ (b / 2 - a / 2) := hdiv_sub (a / 2) (b / 2) (Nat.div_le_div_right hab) hm
        rcases hdvd with ⟨q, hq⟩
        have hba : b - a = 2 ^ (n + 1) * q := by rw [hpow, Nat.mul_assoc, ← hq]; omega
        exact (Nat.modEq_iff_dvd' hab).mpr ⟨q, hba⟩
      · have ha1 : a % 2 = 1 := by omega
        have hb1 : b % 2 = 1 := by omega
        have hTa : T_c a = (3 * a + 1) / 2 := by simp [T_c, ha0]
        have hTb : T_c b = (3 * b + 1) / 2 := by simp [T_c, show b % 2 ≠ 0 by omega]
        rw [hTa, hTb] at hm
        have hdvd : 2 ^ n ∣ ((3 * b + 1) / 2 - (3 * a + 1) / 2) :=
          hdiv_sub _ _ (Nat.div_le_div_right (by omega)) hm
        rcases hdvd with ⟨q, hq⟩
        have h3ba : 3 * (b - a) = 2 ^ (n + 1) * q := by rw [hpow, Nat.mul_assoc, ← hq]; omega
        have hdvd3 : 2 ^ (n + 1) ∣ 3 * (b - a) := ⟨q, h3ba⟩
        have hcop : Nat.Coprime (2 ^ (n + 1)) 3 := (by decide : Nat.Coprime 2 3).pow_left (n + 1)
        exact (Nat.modEq_iff_dvd' hab).mpr (hcop.dvd_of_dvd_mul_left hdvd3)
    rcases le_total x y with hxy | hyx
    · exact hstep x y hxy h0 hTmod
    · exact (hstep y x hyx h0.symm hTmod.symm).symm

private lemma affine_bounds (n x : ℕ) :
    let s := (oddSet n x).card
    3 ^ s * x ≤ 2 ^ n * V_c n x ∧ 2 ^ n * V_c n x < 3 ^ s * x + 3 ^ s * 2 ^ n := by
  dsimp only
  induction n with
  | zero => simp [oddSet, V_c]
  | succ n ih =>
    rcases ih with ⟨hlo, hhi⟩
    set s := (oddSet n x).card
    set y := V_c n x
    have hcs := oddSet_card_succ n x
    have hV : V_c (n + 1) x = T_c y := rfl
    rw [hV, hcs]
    by_cases hy : y % 2 = 0
    · have hy1 : ¬(y % 2 = 1) := by omega
      rw [if_neg hy1, add_zero]
      have hTy : 2 * T_c y = y := by simp [T_c, hy]; omega
      have h2n : 2 ^ (n + 1) * T_c y = 2 ^ n * y := by
        calc 2 ^ (n + 1) * T_c y = 2 ^ n * (2 * T_c y) := by rw [pow_succ]; ring
          _ = 2 ^ n * y := by rw [hTy]
      rw [h2n]
      constructor
      · exact hlo
      · have hpow : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
        have hm := Nat.mul_le_mul_left (3 ^ s) hpow
        linarith only [hhi, hm]
    · have hy1 : y % 2 = 1 := by omega
      rw [if_pos hy1]
      have hTy : 2 * T_c y = 3 * y + 1 := by simp [T_c, hy]; omega
      have h2n : 2 ^ (n + 1) * T_c y = 3 * (2 ^ n * y) + 2 ^ n := by
        calc 2 ^ (n + 1) * T_c y = 2 ^ n * (2 * T_c y) := by rw [pow_succ]; ring
          _ = 2 ^ n * (3 * y + 1) := by rw [hTy]
          _ = 3 * (2 ^ n * y) + 2 ^ n := by ring
      rw [h2n]
      have h3s : 3 ^ (s + 1) = 3 * 3 ^ s := by rw [pow_succ]; ring
      have h2n1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      have h3pos : 1 ≤ 3 ^ (s + 1) := Nat.one_le_pow _ _ (by decide)
      constructor
      · have h1 := Nat.mul_le_mul_left 3 hlo
        rw [h3s, Nat.mul_assoc]; omega
      · have h1 := Nat.mul_lt_mul_of_pos_left hhi (by decide : 0 < 3)
        have h2 : 2 ^ n ≤ 3 ^ (s + 1) * 2 ^ n := Nat.le_mul_of_pos_left _ h3pos
        rw [h3s] at h2
        rw [h3s, h2n1]
        have ha : 3 * 3 ^ s * x = 3 * (3 ^ s * x) := by ring
        have hb : 3 * 3 ^ s * (2 * 2 ^ n) = 3 * (3 ^ s * 2 ^ n) + 3 * 3 ^ s * 2 ^ n := by ring
        linarith only [h1, h2, ha, hb]

private lemma affine_eq_of_zero_odd (n x : ℕ) (h0 : (oddSet n x).card = 0) :
    2 ^ n * V_c n x = x := by
  induction n with
  | zero => simp [V_c]
  | succ n ih =>
    have hcs := oddSet_card_succ n x
    rw [h0] at hcs
    have hprev : (oddSet n x).card = 0 := by omega
    have hy0 : V_c n x % 2 = 0 := by
      by_contra hne
      have : V_c n x % 2 = 1 := by omega
      rw [if_pos this] at hcs
      omega
    have hTy : 2 * T_c (V_c n x) = V_c n x := by simp [T_c, hy0]; omega
    calc 2 ^ (n + 1) * V_c (n + 1) x = 2 ^ n * (2 * T_c (V_c n x)) := by
          change 2 ^ (n + 1) * T_c (V_c n x) = _; rw [pow_succ]; ring
      _ = 2 ^ n * V_c n x := by rw [hTy]
      _ = x := ih hprev

private lemma pow3_lt_pow2_ceil (s : ℕ) (hs : 1 ≤ s) :
    3 ^ s < 2 ^ ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊ := by
  set m : ℕ := ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hle_real : (s : ℝ) * Real.log 3 ≤ (m : ℝ) * Real.log 2 := by
    have h := Nat.le_ceil ((s : ℝ) * Real.log 3 / Real.log 2)
    rwa [div_le_iff₀ hlog2] at h
  have hle_nat : 3 ^ s ≤ 2 ^ m := by
    have hR : ((3 ^ s : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      push_cast
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ s),
          ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ m),
          Real.log_pow, Real.log_pow]
      exact Real.exp_le_exp.mpr hle_real
    exact_mod_cast hR
  have hm_pos : 1 ≤ m := by
    have h1 : (0 : ℝ) < (s : ℝ) * Real.log 3 / Real.log 2 := by
      have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
      positivity
    have h2 : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le h1 (Nat.le_ceil _)
    have : 0 < m := by exact_mod_cast h2
    omega
  have hne : 3 ^ s ≠ 2 ^ m := by
    intro heq
    have hodd : 3 ^ s % 2 = 1 := by
      have hall : ∀ t : ℕ, 3 ^ t % 2 = 1 := by
        intro t; induction t with
        | zero => simp
        | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
      exact hall s
    have heven : 2 ^ m % 2 = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [hk, pow_succ]; omega
    omega
  omega

private lemma forward_in_two_intervals (n A x : ℕ) (hlo : A ≤ x) (hhi : x < A + 2 ^ n) :
    let s := (oddSet n x).card
    let m := ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊
    let B := (3 ^ s * A) / 2 ^ n
    B ≤ V_c n x ∧ V_c n x < B + 2 * 2 ^ m := by
  dsimp only
  set s := (oddSet n x).card
  set m := ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊
  set B := (3 ^ s * A) / 2 ^ n
  have h2n_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  obtain ⟨haff_lo, haff_hi⟩ := affine_bounds n x
  constructor
  · have h1 : 3 ^ s * A ≤ 2 ^ n * V_c n x := le_trans (Nat.mul_le_mul_left _ hlo) haff_lo
    exact Nat.div_le_of_le_mul h1
  · by_cases hs0 : s = 0
    · have heq := affine_eq_of_zero_odd n x hs0
      have hm0 : m = 0 := by dsimp only [m]; rw [hs0]; simp
      have hB0 : B = A / 2 ^ n := by dsimp only [B]; rw [hs0]; simp
      rw [hm0, hB0]
      have hdiv : A < 2 ^ n * (A / 2 ^ n + 1) := by
        have := Nat.div_add_mod A (2 ^ n)
        have := Nat.mod_lt A h2n_pos
        nlinarith
      have hmul : 2 ^ n * V_c n x < 2 ^ n * (A / 2 ^ n + 2 * 2 ^ 0) := by
        rw [heq]; nlinarith
      exact Nat.lt_of_mul_lt_mul_left hmul
    · have hs1 : 1 ≤ s := by omega
      have hlt_pow : 3 ^ s < 2 ^ m := pow3_lt_pow2_ceil s hs1
      have hdiv : 3 ^ s * A < 2 ^ n * (B + 1) := by
        have hda := Nat.div_add_mod (3 ^ s * A) (2 ^ n)
        have hml := Nat.mod_lt (3 ^ s * A) h2n_pos
        change 2 ^ n * B + (3 ^ s * A) % 2 ^ n = 3 ^ s * A at hda
        linarith only [hda, hml]
      have hmul : 2 ^ n * V_c n x < 2 ^ n * (B + 2 * 2 ^ m) := by
        have h1 : 3 ^ s * x + 3 ^ s * 2 ^ n ≤ 3 ^ s * A + 2 * 3 ^ s * 2 ^ n := by
          have hx : x ≤ A + 2 ^ n := le_of_lt hhi
          have hm := Nat.mul_le_mul_left (3 ^ s) hx
          linarith
        have h2 : 1 + 2 * 3 ^ s ≤ 2 * 2 ^ m := by omega
        have h3 : 2 ^ n * (B + 1) + 2 * 3 ^ s * 2 ^ n ≤ 2 ^ n * (B + 2 * 2 ^ m) := by
          have : 2 ^ n * (B + 1) + 2 * 3 ^ s * 2 ^ n = 2 ^ n * (B + (1 + 2 * 3 ^ s)) := by ring
          rw [this]
          exact Nat.mul_le_mul_left _ (by omega)
        linarith only [haff_hi, h1, hdiv, h3]
      exact Nat.lt_of_mul_lt_mul_left hmul

private def cnt (x L k n A : ℕ) : ℕ :=
  ((Finset.range L).filter (fun i => i + k < L ∧ A ≤ V_c i x ∧ V_c i x < A + 2 ^ n)).card

private lemma cnt_mono_k (x L k₁ k₂ n A : ℕ) (hk : k₁ ≤ k₂) :
    cnt x L k₂ n A ≤ cnt x L k₁ n A := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  omega

private lemma cnt_zero_le (x L n A : ℕ) (hinj : Set.InjOn (fun i => V_c i x) (Set.Iio L)) :
    cnt x L 0 n A ≤ 2 ^ n := by
  set S := (Finset.range L).filter (fun i => i + 0 < L ∧ A ≤ V_c i x ∧ V_c i x < A + 2 ^ n)
  have hmaps : ∀ i ∈ S, V_c i x ∈ Finset.Ico A (A + 2 ^ n) := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    exact ⟨hi.2.2.1, hi.2.2.2⟩
  have hinjS : Set.InjOn (fun i => V_c i x) S := by
    intro i hi j hj heq
    exact hinj (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) heq
  have hcard : S.card ≤ (Finset.Ico A (A + 2 ^ n)).card :=
    Finset.card_le_card_of_injOn (fun i => V_c i x) hmaps hinjS
  rw [Nat.card_Ico] at hcard
  simpa [cnt, S] using hcard

private lemma cnt_step_bound (x L k n A : ℕ) (hinj : Set.InjOn (fun i => V_c i x) (Set.Iio L))
    (f : ℕ → ℝ) (hf_nn : ∀ s, 0 ≤ f s)
    (hf_bd : ∀ s ≤ n, ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊ ≤ n →
      ∀ B : ℕ, (cnt x L k ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊ B : ℝ) ≤ f s) :
    (cnt x L (k + n) n A : ℝ) ≤
      ∑ s ∈ Finset.range (n + 1),
        if ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊ ≤ n then
          min (n.choose s : ℝ) (2 * f s)
        else (n.choose s : ℝ) := by
  set S := (Finset.range L).filter (fun i => i + (k + n) < L ∧ A ≤ V_c i x ∧ V_c i x < A + 2 ^ n)
  have hpart : S.card = ∑ s ∈ Finset.range (n + 1), (S.filter (fun i => (oddSet n (V_c i x)).card = s)).card := by
    have hmaps : ∀ i ∈ S, (oddSet n (V_c i x)).card ∈ Finset.range (n + 1) := by
      intro i _
      have hle : (oddSet n (V_c i x)).card ≤ n := by
        calc (oddSet n (V_c i x)).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := by simp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
  change (S.card : ℝ) ≤ _
  rw [hpart, Nat.cast_sum]
  refine Finset.sum_le_sum (fun s hs => ?_)
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  set Ss := S.filter (fun i => (oddSet n (V_c i x)).card = s)
  have hchoose : Ss.card ≤ n.choose s := by
    have hmaps : ∀ i ∈ Ss, oddSet n (V_c i x) ∈ (Finset.univ : Finset (Fin n)).powersetCard s := by
      intro i hi
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hi).2⟩
    have hinjSs : Set.InjOn (fun i => oddSet n (V_c i x)) Ss := by
      intro i hi j hj heq
      have hiS := (Finset.mem_filter.mp hi).1
      have hjS := (Finset.mem_filter.mp hj).1
      have hmod : V_c i x % 2 ^ n = V_c j x % 2 ^ n := mod_pow_of_oddSet_eq n _ _ heq
      have hi_lo : A ≤ V_c i x := (Finset.mem_filter.mp hiS).2.2.1
      have hi_hi : V_c i x < A + 2 ^ n := (Finset.mem_filter.mp hiS).2.2.2
      have hj_lo : A ≤ V_c j x := (Finset.mem_filter.mp hjS).2.2.1
      have hj_hi : V_c j x < A + 2 ^ n := (Finset.mem_filter.mp hjS).2.2.2
      have hveq : V_c i x = V_c j x := by
        have hsub : ∀ u v : ℕ, A ≤ u → u < A + 2 ^ n → A ≤ v → v < A + 2 ^ n →
            u ≤ v → u % 2 ^ n = v % 2 ^ n → u = v := by
          intro u v hau hua hav hva huv hm
          have hdvd : 2 ^ n ∣ (v - u) := (Nat.modEq_iff_dvd' huv).mp hm
          rcases hdvd with ⟨q, hq⟩
          have hlt : v - u < 2 ^ n := by omega
          have hq0 : q = 0 := by
            by_contra hne
            have h1 : 1 ≤ q := by omega
            have h2 : 2 ^ n * 1 ≤ 2 ^ n * q := Nat.mul_le_mul_left _ h1
            omega
          rw [hq0, Nat.mul_zero] at hq; omega
        rcases le_total (V_c i x) (V_c j x) with hij | hji
        · exact hsub _ _ hi_lo hi_hi hj_lo hj_hi hij hmod
        · exact (hsub _ _ hj_lo hj_hi hi_lo hi_hi hji hmod.symm).symm
      exact hinj (Finset.mem_range.mp (Finset.mem_filter.mp hiS).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hjS).1) hveq
    have hc := Finset.card_le_card_of_injOn (fun i => oddSet n (V_c i x)) hmaps hinjSs
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hchooseR : (Ss.card : ℝ) ≤ (n.choose s : ℝ) := by exact_mod_cast hchoose
  split_ifs with hms
  · apply le_min hchooseR
    set ms := ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊
    set B := (3 ^ s * A) / 2 ^ n
    set T1 := (Finset.range L).filter (fun j => j + k < L ∧ B ≤ V_c j x ∧ V_c j x < B + 2 ^ ms)
    set T2 := (Finset.range L).filter (fun j => j + k < L ∧ B + 2 ^ ms ≤ V_c j x ∧ V_c j x < (B + 2 ^ ms) + 2 ^ ms)
    have hmaps : ∀ i ∈ Ss, i + n ∈ T1 ∪ T2 := by
      intro i hi
      have hiS := (Finset.mem_filter.mp hi).1
      have hs_eq : (oddSet n (V_c i x)).card = s := (Finset.mem_filter.mp hi).2
      have hkn : i + (k + n) < L := (Finset.mem_filter.mp hiS).2.1
      have hlo : A ≤ V_c i x := (Finset.mem_filter.mp hiS).2.2.1
      have hhi : V_c i x < A + 2 ^ n := (Finset.mem_filter.mp hiS).2.2.2
      have hfwd := forward_in_two_intervals n A (V_c i x) hlo hhi
      dsimp only at hfwd
      rw [hs_eq, ← V_c_add] at hfwd
      change B ≤ V_c (i + n) x ∧ V_c (i + n) x < B + 2 * 2 ^ ms at hfwd
      rw [Finset.mem_union]
      by_cases hmid : V_c (i + n) x < B + 2 ^ ms
      · left
        simp only [T1, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega, hfwd.1, hmid⟩
      · right
        simp only [T2, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega, by omega, by linarith only [hfwd.2]⟩
    have hinj_add : Set.InjOn (fun i : ℕ => i + n) Ss := fun a _ b _ h => by dsimp only at h; omega
    have hc1 : Ss.card ≤ (T1 ∪ T2).card := Finset.card_le_card_of_injOn (fun i => i + n) hmaps hinj_add
    have hc2 : (T1 ∪ T2).card ≤ T1.card + T2.card := Finset.card_union_le T1 T2
    have hcardR : (Ss.card : ℝ) ≤ (cnt x L k ms B : ℝ) + (cnt x L k ms (B + 2 ^ ms) : ℝ) := by
      have : Ss.card ≤ cnt x L k ms B + cnt x L k ms (B + 2 ^ ms) := le_trans hc1 hc2
      exact_mod_cast this
    have hb1 := hf_bd s hsn hms B
    have hb2 := hf_bd s hsn hms (B + 2 ^ ms)
    linarith only [hcardR, hb1, hb2]
  · exact hchooseR

private noncomputable def qIter (ρ a : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => qIter ρ a r * (ρ + a) / (qIter ρ a r + a)

private lemma qIter_bounds :
    let p : ℝ := Real.log 2 / Real.log 3
    let ρ : ℝ := Real.binEntropy p / Real.log 2
    let a : ℝ := Real.log (p / (1 - p)) / Real.log 3
    ∀ r : ℕ, ρ ≤ qIter ρ a r ∧ qIter ρ a r ≤ 1 ∧ qIter ρ a r - ρ ≤ (1 - ρ) * (1 / 2 : ℝ) ^ r := by
  dsimp only
  set p : ℝ := Real.log 2 / Real.log 3
  set ρ : ℝ := Real.binEntropy p / Real.log 2
  set a : ℝ := Real.log (p / (1 - p)) / Real.log 3
  obtain ⟨_, _, ha_lo, _, _, hρa_gt, hρ_lo, hρ_hi, _⟩ := param_facts
  obtain ⟨_, _, hratio⟩ := rho_gt_two_thirds
  intro r
  induction r with
  | zero =>
    simp only [qIter, pow_zero, mul_one]
    exact ⟨le_of_lt hρ_hi, le_rfl, le_rfl⟩
  | succ r ih =>
    rcases ih with ⟨hlo, hhi, hdiff⟩
    set q := qIter ρ a r
    have hqa : 0 < q + a := by linarith only [hlo, hρ_lo, ha_lo]
    have hq'_lo : ρ ≤ q * (ρ + a) / (q + a) := by
      rw [le_div_iff₀ hqa]; nlinarith only [hlo, ha_lo]
    have hq'_hi : q * (ρ + a) / (q + a) ≤ 1 := by
      rw [div_le_iff₀ hqa]; nlinarith only [hlo, hhi, hρ_lo, hρ_hi, ha_lo]
    have hq'_diff : q * (ρ + a) / (q + a) - ρ ≤ (1 - ρ) * (1 / 2 : ℝ) ^ (r + 1) := by
      have hid : q * (ρ + a) / (q + a) - ρ = (a / (q + a)) * (q - ρ) := by
        have hne : q + a ≠ 0 := ne_of_gt hqa
        field_simp; ring
      have hdiv : a / (q + a) ≤ a / (ρ + a) :=
        div_le_div_of_nonneg_left (by linarith only [ha_lo]) (by linarith only [hρa_gt]) (by linarith only [hlo])
      have hhalf : a / (q + a) ≤ 1 / 2 := le_trans hdiv hratio
      rw [hid, pow_succ]
      calc (a / (q + a)) * (q - ρ) ≤ (1 / 2) * ((1 - ρ) * (1 / 2 : ℝ) ^ r) :=
            mul_le_mul hhalf hdiff (by linarith only [hlo]) (by norm_num)
        _ = (1 - ρ) * ((1 / 2 : ℝ) ^ r * (1 / 2)) := by ring
    exact ⟨hq'_lo, hq'_hi, hq'_diff⟩

private lemma nat_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; omega

private lemma U_qIter_le (m : ℕ) :
    let p : ℝ := Real.log 2 / Real.log 3
    let ρ : ℝ := Real.binEntropy p / Real.log 2
    let a : ℝ := Real.log (p / (1 - p)) / Real.log 3
    let U : ℝ → ℕ → ℝ := fun q n => (2 : ℝ) ^ (q * n) / ((n : ℝ) + 1) ^ ((1 - q) / (2 * (1 - ρ)))
    U (qIter ρ a m) m ≤ 4 * (2 : ℝ) ^ (ρ * (m : ℝ)) / Real.sqrt ((m : ℝ) + 1) := by
  dsimp only
  set p : ℝ := Real.log 2 / Real.log 3
  set ρ : ℝ := Real.binEntropy p / Real.log 2
  set a : ℝ := Real.log (p / (1 - p)) / Real.log 3
  obtain ⟨_, _, _, _, _, _, hρ_lo, hρ_hi, _⟩ := param_facts
  obtain ⟨hlo, hhi, hdiff⟩ := qIter_bounds m
  set q := qIter ρ a m
  have h1ρ : 0 < 1 - ρ := by linarith only [hρ_hi]
  have hm_pow : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast nat_le_two_pow m
  have hnum : (2 : ℝ) ^ (q * (m : ℝ)) ≤ 2 * (2 : ℝ) ^ (ρ * (m : ℝ)) := by
    have hsplit : q * (m : ℝ) = ρ * (m : ℝ) + (q - ρ) * (m : ℝ) := by ring
    rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp : (q - ρ) * (m : ℝ) ≤ 1 := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : (q - ρ) * (m : ℝ) ≤ ((1 - ρ) * (1 / 2 : ℝ) ^ m) * (2 : ℝ) ^ m :=
        mul_le_mul hdiff (by linarith only [hm_pow]) hm_nn (by positivity)
      have h2 : ((1 / 2 : ℝ) ^ m) * (2 : ℝ) ^ m = 1 := by
        rw [← mul_pow]; norm_num
      nlinarith only [h1, h2, hρ_lo]
    have h2e : (2 : ℝ) ^ ((q - ρ) * (m : ℝ)) ≤ 2 := by
      calc (2 : ℝ) ^ ((q - ρ) * (m : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = 2 := Real.rpow_one 2
    nlinarith only [h2e, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (ρ * (m : ℝ))]
  have hden : Real.sqrt ((m : ℝ) + 1) / 2 ≤ ((m : ℝ) + 1) ^ ((1 - q) / (2 * (1 - ρ))) := by
    have hge_exp : 1 / 2 - (1 / 2 : ℝ) ^ (m + 1) ≤ (1 - q) / (2 * (1 - ρ)) := by
      have hid : 1 / 2 - (1 - q) / (2 * (1 - ρ)) = (q - ρ) / (2 * (1 - ρ)) := by
        have hne : 1 - ρ ≠ 0 := ne_of_gt h1ρ
        field_simp; ring
      have h1 : (q - ρ) / (2 * (1 - ρ)) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
        rw [div_le_iff₀ (by linarith only [h1ρ]), pow_succ]
        nlinarith only [hdiff]
      linarith only [hid, h1]
    have hpow_le : ((m : ℝ) + 1) ^ ((1 / 2 : ℝ) ^ (m + 1)) ≤ 2 := by
      calc ((m : ℝ) + 1) ^ ((1 / 2 : ℝ) ^ (m + 1))
          ≤ ((2 : ℝ) ^ m) ^ ((1 / 2 : ℝ) ^ (m + 1)) :=
            Real.rpow_le_rpow (by positivity) hm_pow (by positivity)
        _ = (2 : ℝ) ^ ((m : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) := by
            rw [← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have h1 : (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m * (1 / 2)) := by
              rw [pow_succ]; nlinarith only [hm_pow, pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) m]
            have h2 : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
            nlinarith only [h1, h2]
        _ = 2 := Real.rpow_one 2
    rw [Real.sqrt_eq_rpow]
    calc ((m : ℝ) + 1) ^ (1 / 2 : ℝ) / 2
        ≤ ((m : ℝ) + 1) ^ (1 / 2 : ℝ) / ((m : ℝ) + 1) ^ ((1 / 2 : ℝ) ^ (m + 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
      _ = ((m : ℝ) + 1) ^ (1 / 2 - (1 / 2 : ℝ) ^ (m + 1)) :=
          (Real.rpow_sub (by positivity : (0 : ℝ) < (m : ℝ) + 1) _ _).symm
      _ ≤ ((m : ℝ) + 1) ^ ((1 - q) / (2 * (1 - ρ))) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [Nat.cast_nonneg (α := ℝ) m]) hge_exp
  calc (2 : ℝ) ^ (q * (m : ℝ)) / ((m : ℝ) + 1) ^ ((1 - q) / (2 * (1 - ρ)))
      ≤ (2 * (2 : ℝ) ^ (ρ * (m : ℝ))) / (Real.sqrt ((m : ℝ) + 1) / 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 4 * (2 : ℝ) ^ (ρ * (m : ℝ)) / Real.sqrt ((m : ℝ) + 1) := by ring

private lemma tail_sq_bound (m : ℕ) : m * m * 5 ^ m ≤ 200 * 6 ^ m := by
  by_cases hm : m ≤ 12
  · have h1 : m * m ≤ 200 := by nlinarith
    have h2 : 5 ^ m ≤ 6 ^ m := Nat.pow_le_pow_left (by decide) m
    exact Nat.mul_le_mul h1 h2
  · have hm12 : 12 ≤ m := by omega
    clear hm
    induction m, hm12 using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hstep : (k + 1) * (k + 1) * 5 ≤ 6 * (k * k) := by nlinarith
      calc (k + 1) * (k + 1) * 5 ^ (k + 1)
          = ((k + 1) * (k + 1) * 5) * 5 ^ k := by rw [pow_succ]; ring
        _ ≤ (6 * (k * k)) * 5 ^ k := Nat.mul_le_mul_right _ hstep
        _ = 6 * (k * k * 5 ^ k) := by ring
        _ ≤ 6 * (200 * 6 ^ k) := Nat.mul_le_mul_left 6 ih
        _ = 200 * 6 ^ (k + 1) := by rw [pow_succ]; ring

private lemma tail_series_le (M : ℕ) :
    let p : ℝ := Real.log 2 / Real.log 3
    let ρ : ℝ := Real.binEntropy p / Real.log 2
    ∑ m ∈ Finset.range M, ((m * m : ℕ) : ℝ) * (2 : ℝ) ^ (-(ρ * (m : ℝ))) ≤ 1000 := by
  dsimp only
  set p : ℝ := Real.log 2 / Real.log 3
  set ρ : ℝ := Real.binEntropy p / Real.log 2
  obtain ⟨_, hρ23, _⟩ := rho_gt_two_thirds
  have h2r : (2 : ℝ) ^ (-ρ) ≤ 2 / 3 := by
    have h1 : (2 : ℝ) ^ (-ρ) ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hρ23])
    have h2 : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 ≤ (2 / 3 : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(2 / 3 : ℝ))) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : -(2 / 3 : ℝ) * (3 : ℕ) = -2 := by norm_num
      rw [hexp, Real.rpow_neg (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num]
      norm_num
    have h3 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 2 / 3 := by
      by_contra hlt
      push Not at hlt
      have : (2 / 3 : ℝ) ^ 3 < ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 :=
        pow_lt_pow_left₀ hlt (by norm_num) (by decide)
      linarith only [h2, this]
    linarith only [h1, h3]
  have hterm : ∀ m ∈ Finset.range M,
      ((m * m : ℕ) : ℝ) * (2 : ℝ) ^ (-(ρ * (m : ℝ))) ≤ 200 * (4 / 5 : ℝ) ^ m := by
    intro m _
    have hpow : (2 : ℝ) ^ (-(ρ * (m : ℝ))) = ((2 : ℝ) ^ (-ρ)) ^ m := by
      rw [show -(ρ * (m : ℝ)) = (-ρ) * (m : ℝ) by ring,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [hpow]
    have h1 : ((2 : ℝ) ^ (-ρ)) ^ m ≤ (2 / 3 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) h2r m
    have h2 : ((m * m : ℕ) : ℝ) * (2 / 3 : ℝ) ^ m ≤ 200 * (4 / 5 : ℝ) ^ m := by
      have hN : ((m * m * 5 ^ m : ℕ) : ℝ) ≤ ((200 * 6 ^ m : ℕ) : ℝ) := by
        exact_mod_cast tail_sq_bound m
      push_cast at hN
      have hmul := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ (2 / 15 : ℝ) ^ m by positivity)
      have hl : (m : ℝ) * (m : ℝ) * (5 : ℝ) ^ m * (2 / 15 : ℝ) ^ m =
          (m : ℝ) * (m : ℝ) * (2 / 3 : ℝ) ^ m := by
        rw [mul_assoc, ← mul_pow]; norm_num
      have hr : 200 * (6 : ℝ) ^ m * (2 / 15 : ℝ) ^ m = 200 * (4 / 5 : ℝ) ^ m := by
        rw [mul_assoc, ← mul_pow]; norm_num
      push_cast
      linarith only [hmul, hl, hr]
    have h3 : ((m * m : ℕ) : ℝ) * ((2 : ℝ) ^ (-ρ)) ^ m ≤ ((m * m : ℕ) : ℝ) * (2 / 3 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith only [h2, h3]
  have hsum : ∑ m ∈ Finset.range M, ((m * m : ℕ) : ℝ) * (2 : ℝ) ^ (-(ρ * (m : ℝ))) ≤
      200 * ∑ m ∈ Finset.range M, (4 / 5 : ℝ) ^ m := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hgeom : ∑ m ∈ Finset.range M, (4 / 5 : ℝ) ^ m ≤ 5 := by
    rw [my_geom_sum_eq (by norm_num : (4 / 5 : ℝ) ≠ 1) M]
    have hpow_nn : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ M := by positivity
    rw [div_le_iff_of_neg (by norm_num : (4 / 5 : ℝ) - 1 < 0)]
    linarith only [hpow_nn]
  linarith only [hsum, hgeom]

theorem Conjectures.Collatz.ImageCriticalPotential : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let p : ℝ := Real.log 2 / Real.log 3; let ρ : ℝ := Real.binEntropy p / Real.log 2; ∀ u : ℝ, 1 / 2 < u → ∃ C : ℝ, 0 < C ∧ ∀ x z L : ℕ, Set.InjOn (fun i => V i x) (Set.Iio L) → (∑ i ∈ Finset.range L, let y : ℝ := 1 + |(V i x : ℝ) - z|; 1 / (y ^ ρ * (1 + Real.log y) ^ u)) ≤ C)) := by
  classical
  dsimp only
  set p : ℝ := Real.log 2 / Real.log 3
  set ρ : ℝ := Real.binEntropy p / Real.log 2
  set a : ℝ := Real.log (p / (1 - p)) / Real.log 3
  set U : ℝ → ℕ → ℝ := fun q n => (2 : ℝ) ^ (q * n) / ((n : ℝ) + 1) ^ ((1 - q) / (2 * (1 - ρ)))
  obtain ⟨_, _, _, _, _, _, hρ_lo, hρ_hi, _⟩ := param_facts
  obtain ⟨C0, hC0_ge1, hcontr⟩ := entropy_contraction_trunc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h1 : Real.log 2 < Real.log (Real.exp 1) :=
      Real.log_lt_log (by norm_num) (by have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith)
    rwa [Real.log_exp] at h1
  intro u hu
  have hu_pos : 0 < u := by linarith only [hu]
  have hp_gt1 : 1 < u + 1 / 2 := by linarith only [hu]
  have hsumm : Summable (fun k : ℕ => ((k : ℝ) ^ (u + 1 / 2))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hp_gt1
  set S_inf : ℝ := ∑' k : ℕ, ((k : ℝ) ^ (u + 1 / 2))⁻¹
  have hS_inf_nn : 0 ≤ S_inf := tsum_nonneg (fun k => by positivity)
  set Cfinal : ℝ := 1000 + (16 * C0 / (Real.log 2) ^ u) * S_inf
  have hCfinal_pos : 0 < Cfinal := by positivity
  refine ⟨Cfinal, hCfinal_pos, ?_⟩
  intro x z L hinj
  -- Induction on r for cnt x L (r * m) n A ≤ C0 * U (qIter ρ a r) n for n ≤ m
  have hcnt_iter : ∀ r m n : ℕ, n ≤ m → ∀ A : ℕ, (cnt x L (r * m) n A : ℝ) ≤ C0 * U (qIter ρ a r) n := by
    intro r
    induction r with
    | zero =>
      intro m n _ A
      simp only [Nat.zero_mul, qIter]
      have h0 : (cnt x L 0 n A : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast cnt_zero_le x L n A hinj
      have hU1 : U 1 n = (2 : ℝ) ^ n := by
        dsimp only [U]
        rw [one_mul, sub_self, zero_div, Real.rpow_zero, div_one, Real.rpow_natCast]
      rw [hU1]
      have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
      nlinarith only [h0, hC0_ge1, h2_nn]
    | succ r ih =>
      intro m n hnm A
      have hmono : (cnt x L ((r + 1) * m) n A : ℝ) ≤ (cnt x L (r * m + n) n A : ℝ) := by
        exact_mod_cast cnt_mono_k x L (r * m + n) ((r + 1) * m) n A (by
          rw [Nat.add_mul, Nat.one_mul]; omega)
      have hstep := cnt_step_bound x L (r * m) n A hinj
        (fun s => C0 * U (qIter ρ a r) ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊)
        (fun s => by dsimp only [U]; positivity)
        (fun s _ hms B => ih m _ (le_trans hms hnm) B)
      have hq_bd := qIter_bounds r
      have hc := hcontr (qIter ρ a r) hq_bd.1 hq_bd.2.1 n
      have hstep_eq : ∑ s ∈ Finset.range (n + 1),
          (if ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊ ≤ n then
            min (n.choose s : ℝ) (2 * (C0 * U (qIter ρ a r) ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊))
          else (n.choose s : ℝ)) =
        ∑ s ∈ Finset.range (n + 1),
          (if ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊ ≤ n then
            min (n.choose s : ℝ) (2 * C0 * U (qIter ρ a r) ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊)
          else (n.choose s : ℝ)) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        split_ifs <;> ring_nf
      rw [hstep_eq] at hstep
      have hq_next : qIter ρ a (r + 1) = qIter ρ a r * (ρ + a) / (qIter ρ a r + a) := rfl
      rw [hq_next]
      linarith only [hmono, hstep, hc]
  have hcnt_mm : ∀ m A : ℕ,
      (cnt x L (m * m) m A : ℝ) ≤ 4 * C0 * (2 : ℝ) ^ (ρ * (m : ℝ)) / Real.sqrt ((m : ℝ) + 1) := by
    intro m A
    have h1 := hcnt_iter m m m le_rfl A
    have h2 := U_qIter_le m
    dsimp only at h2
    have h3 : C0 * U (qIter ρ a m) m ≤ C0 * (4 * (2 : ℝ) ^ (ρ * (m : ℝ)) / Real.sqrt ((m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h2 (by linarith only [hC0_ge1])
    have heq : C0 * (4 * (2 : ℝ) ^ (ρ * (m : ℝ)) / Real.sqrt ((m : ℝ) + 1)) =
        4 * C0 * (2 : ℝ) ^ (ρ * (m : ℝ)) / Real.sqrt ((m : ℝ) + 1) := by ring
    linarith only [h1, h3, heq]
  -- Partition Finset.range L by dyadic shell of y_i = 1 + |V_c i x - z|
  let d : ℕ → ℕ := fun i => 1 + Int.natAbs ((V_c i x : ℤ) - (z : ℤ))
  let sh : ℕ → ℕ := fun i => Nat.log 2 (d i)
  let M : ℕ := (Finset.range L).sup sh + 1
  let fval : ℕ → ℝ := fun i =>
    let y : ℝ := 1 + |(V_c i x : ℝ) - (z : ℝ)|
    1 / (y ^ ρ * (1 + Real.log y) ^ u)
  change ∑ i ∈ Finset.range L, fval i ≤ Cfinal
  have hy_eq : ∀ i : ℕ, 1 + |(V_c i x : ℝ) - (z : ℝ)| = (d i : ℝ) := by
    intro i
    dsimp only [d]
    have habs : |(V_c i x : ℝ) - (z : ℝ)| = (Int.natAbs ((V_c i x : ℤ) - (z : ℤ)) : ℝ) := by
      have h1 : (V_c i x : ℝ) - (z : ℝ) = (((V_c i x : ℤ) - (z : ℤ) : ℤ) : ℝ) := by push_cast; rfl
      rw [h1, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]; push_cast; rfl
  have hmaps_sh : ∀ i ∈ Finset.range L, sh i ∈ Finset.range M := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hi))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_sh]
  have hshell_bd : ∀ m ∈ Finset.range M,
      ∑ i ∈ (Finset.range L).filter (fun i => sh i = m), fval i ≤
        ((m * m : ℕ) : ℝ) * (2 : ℝ) ^ (-(ρ * (m : ℝ))) +
          (16 * C0 / (Real.log 2) ^ u) * ((((m + 1 : ℕ) : ℝ) ^ (u + 1 / 2))⁻¹) := by
    intro m _
    set Em := (Finset.range L).filter (fun i => sh i = m)
    set E_main := Em.filter (fun i => i + m * m < L)
    set E_tail := Em.filter (fun i => ¬(i + m * m < L))
    have hEm_split : ∑ i ∈ Em, fval i = (∑ i ∈ E_main, fval i) + (∑ i ∈ E_tail, fval i) :=
      (Finset.sum_filter_add_sum_filter_not Em (fun i => i + m * m < L) fval).symm
    have hy_ge : ∀ i ∈ Em, (2 : ℝ) ^ m ≤ (d i : ℝ) := by
      intro i hi
      have hsh : Nat.log 2 (d i) = m := (Finset.mem_filter.mp hi).2
      have hd_ne : d i ≠ 0 := by dsimp only [d]; omega
      have hnat : 2 ^ m ≤ d i := by rw [← hsh]; exact Nat.pow_log_le_self 2 hd_ne
      exact_mod_cast hnat
    have hf_le_pow : ∀ i ∈ Em, fval i ≤ (2 : ℝ) ^ (-(ρ * (m : ℝ))) := by
      intro i hi
      dsimp only [fval]
      rw [hy_eq i]
      have h1 : (2 : ℝ) ^ (ρ * (m : ℝ)) ≤ (d i : ℝ) ^ ρ := by
        have h := Real.rpow_le_rpow (by positivity) (hy_ge i hi) (by linarith only [hρ_lo])
        rw [← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm] at h
        exact h
      have hlog_nn : 0 ≤ Real.log (d i : ℝ) := Real.log_nonneg (by
        have : 1 ≤ d i := by dsimp only [d]; omega
        exact_mod_cast this)
      have h2 : (1 : ℝ) ≤ (1 + Real.log (d i : ℝ)) ^ u :=
        Real.one_le_rpow (by linarith only [hlog_nn]) (le_of_lt hu_pos)
      have hden : (2 : ℝ) ^ (ρ * (m : ℝ)) ≤ (d i : ℝ) ^ ρ * (1 + Real.log (d i : ℝ)) ^ u := by
        nlinarith only [h1, h2, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (ρ * (m : ℝ))]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
      exact inv_anti₀ (by positivity) hden
    have hf_le_full : ∀ i ∈ Em,
        fval i ≤ (2 : ℝ) ^ (-(ρ * (m : ℝ))) / ((Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u)) := by
      intro i hi
      dsimp only [fval]
      rw [hy_eq i]
      have h1 : (2 : ℝ) ^ (ρ * (m : ℝ)) ≤ (d i : ℝ) ^ ρ := by
        have h := Real.rpow_le_rpow (by positivity) (hy_ge i hi) (by linarith only [hρ_lo])
        rw [← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm] at h
        exact h
      have hlog_ge : (m : ℝ) * Real.log 2 ≤ Real.log (d i : ℝ) := by
        have h := Real.log_le_log (by positivity) (hy_ge i hi)
        rwa [Real.log_pow] at h
      have hlin : Real.log 2 * ((m + 1 : ℕ) : ℝ) ≤ 1 + Real.log (d i : ℝ) := by
        push_cast; linarith only [hlog_ge, hlog2_lt1]
      have h2 : (Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u) ≤ (1 + Real.log (d i : ℝ)) ^ u := by
        rw [← Real.mul_rpow (le_of_lt hlog2_pos) (Nat.cast_nonneg _)]
        exact Real.rpow_le_rpow (by positivity) hlin (le_of_lt hu_pos)
      have hden : (2 : ℝ) ^ (ρ * (m : ℝ)) * ((Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u)) ≤
          (d i : ℝ) ^ ρ * (1 + Real.log (d i : ℝ)) ^ u :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div, div_eq_mul_inv]
      have hinv := inv_anti₀ (by positivity) hden
      have hrew : ((2 : ℝ) ^ (ρ * (m : ℝ)) * ((Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u)))⁻¹ =
          ((2 : ℝ) ^ (ρ * (m : ℝ)))⁻¹ * ((Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u))⁻¹ := by
        rw [mul_inv]
      linarith only [hinv, hrew]
    -- Tail bound: E_tail.card ≤ m * m
    have htail_card : E_tail.card ≤ m * m := by
      have hsub : E_tail ⊆ Finset.Ico (L - m * m) L := by
        intro i hi
        have hiL : i < L := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
        have hnot : ¬(i + m * m < L) := (Finset.mem_filter.mp hi).2
        exact Finset.mem_Ico.mpr ⟨by omega, hiL⟩
      calc E_tail.card ≤ (Finset.Ico (L - m * m) L).card := Finset.card_le_card hsub
        _ = L - (L - m * m) := Nat.card_Ico _ _
        _ ≤ m * m := by omega
    have hsum_tail : ∑ i ∈ E_tail, fval i ≤ ((m * m : ℕ) : ℝ) * (2 : ℝ) ^ (-(ρ * (m : ℝ))) := by
      calc ∑ i ∈ E_tail, fval i
          ≤ ∑ _i ∈ E_tail, (2 : ℝ) ^ (-(ρ * (m : ℝ))) :=
            Finset.sum_le_sum (fun i hi => hf_le_pow i (Finset.mem_filter.mp hi).1)
        _ = (E_tail.card : ℝ) * (2 : ℝ) ^ (-(ρ * (m : ℝ))) := by simp
        _ ≤ ((m * m : ℕ) : ℝ) * (2 : ℝ) ^ (-(ρ * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast htail_card) (by positivity)
    -- Main bound: E_main covered by 4 intervals of length 2 ^ m
    have hmain_card : (E_main.card : ℝ) ≤ 16 * C0 * (2 : ℝ) ^ (ρ * (m : ℝ)) / Real.sqrt ((m : ℝ) + 1) := by
      set A0 : ℕ := z - 2 ^ (m + 1)
      let Ij : ℕ → Finset ℕ := fun j =>
        (Finset.range L).filter (fun i => i + m * m < L ∧ A0 + j * 2 ^ m ≤ V_c i x ∧ V_c i x < (A0 + j * 2 ^ m) + 2 ^ m)
      have hcov : E_main ⊆ Ij 0 ∪ Ij 1 ∪ Ij 2 ∪ Ij 3 := by
        intro i hi
        have hiEm := (Finset.mem_filter.mp hi).1
        have hiL : i < L := Finset.mem_range.mp (Finset.mem_filter.mp hiEm).1
        have hsh : Nat.log 2 (d i) = m := (Finset.mem_filter.mp hiEm).2
        have him : i + m * m < L := (Finset.mem_filter.mp hi).2
        have hd_lt : d i < 2 ^ (m + 1) := by rw [← hsh]; exact Nat.lt_pow_succ_log_self (by decide) (d i)
        have hdiff_lt : Int.natAbs ((V_c i x : ℤ) - (z : ℤ)) < 2 ^ (m + 1) := by dsimp only [d] at hd_lt; omega
        have hV_lo : A0 ≤ V_c i x := by dsimp only [A0]; omega
        have hV_hi : V_c i x < A0 + 4 * 2 ^ m := by
          have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
          dsimp only [A0]; omega
        simp only [Finset.mem_union, Ij, Finset.mem_filter, Finset.mem_range]
        by_cases h1 : V_c i x < A0 + 2 ^ m
        · left; left; left; exact ⟨hiL, him, by omega, by omega⟩
        · by_cases h2 : V_c i x < A0 + 2 * 2 ^ m
          · left; left; right; exact ⟨hiL, him, by omega, by omega⟩
          · by_cases h3 : V_c i x < A0 + 3 * 2 ^ m
            · left; right; exact ⟨hiL, him, by omega, by omega⟩
            · right; exact ⟨hiL, him, by omega, by omega⟩
      have hc : E_main.card ≤ (Ij 0).card + (Ij 1).card + (Ij 2).card + (Ij 3).card := by
        calc E_main.card ≤ (Ij 0 ∪ Ij 1 ∪ Ij 2 ∪ Ij 3).card := Finset.card_le_card hcov
          _ ≤ (Ij 0 ∪ Ij 1 ∪ Ij 2).card + (Ij 3).card := Finset.card_union_le _ _
          _ ≤ (Ij 0 ∪ Ij 1).card + (Ij 2).card + (Ij 3).card := by linarith [Finset.card_union_le (Ij 0 ∪ Ij 1) (Ij 2)]
          _ ≤ (Ij 0).card + (Ij 1).card + (Ij 2).card + (Ij 3).card := by linarith [Finset.card_union_le (Ij 0) (Ij 1)]
      have hcR : (E_main.card : ℝ) ≤ (cnt x L (m * m) m (A0 + 0 * 2 ^ m) : ℝ) +
          (cnt x L (m * m) m (A0 + 1 * 2 ^ m) : ℝ) + (cnt x L (m * m) m (A0 + 2 * 2 ^ m) : ℝ) +
          (cnt x L (m * m) m (A0 + 3 * 2 ^ m) : ℝ) := by
        exact_mod_cast hc
      have h0 := hcnt_mm m (A0 + 0 * 2 ^ m)
      have h1 := hcnt_mm m (A0 + 1 * 2 ^ m)
      have h2 := hcnt_mm m (A0 + 2 * 2 ^ m)
      have h3 := hcnt_mm m (A0 + 3 * 2 ^ m)
      have heq : 4 * (4 * C0 * (2 : ℝ) ^ (ρ * (m : ℝ)) / Real.sqrt ((m : ℝ) + 1)) =
          16 * C0 * (2 : ℝ) ^ (ρ * (m : ℝ)) / Real.sqrt ((m : ℝ) + 1) := by ring
      linarith only [hcR, h0, h1, h2, h3, heq]
    have hsum_main : ∑ i ∈ E_main, fval i ≤
        (16 * C0 / (Real.log 2) ^ u) * ((((m + 1 : ℕ) : ℝ) ^ (u + 1 / 2))⁻¹) := by
      have h1 : ∑ i ∈ E_main, fval i ≤
          (E_main.card : ℝ) * ((2 : ℝ) ^ (-(ρ * (m : ℝ))) / ((Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u))) := by
        calc ∑ i ∈ E_main, fval i
            ≤ ∑ _i ∈ E_main, ((2 : ℝ) ^ (-(ρ * (m : ℝ))) / ((Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u))) :=
              Finset.sum_le_sum (fun i hi => hf_le_full i (Finset.mem_filter.mp hi).1)
          _ = _ := by simp
      have h2 : (E_main.card : ℝ) * ((2 : ℝ) ^ (-(ρ * (m : ℝ))) / ((Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u))) ≤
          (16 * C0 * (2 : ℝ) ^ (ρ * (m : ℝ)) / Real.sqrt ((m : ℝ) + 1)) *
            ((2 : ℝ) ^ (-(ρ * (m : ℝ))) / ((Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u))) :=
        mul_le_mul_of_nonneg_right hmain_card (by positivity)
      have hcancel : (2 : ℝ) ^ (ρ * (m : ℝ)) * (2 : ℝ) ^ (-(ρ * (m : ℝ))) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      have hden_eq : Real.sqrt ((m : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) ^ u) =
          (((m + 1 : ℕ) : ℝ) ^ (u + 1 / 2)) := by
        rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; rfl,
            Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
        congr 1; ring
      have heq : (16 * C0 * (2 : ℝ) ^ (ρ * (m : ℝ)) / Real.sqrt ((m : ℝ) + 1)) *
          ((2 : ℝ) ^ (-(ρ * (m : ℝ))) / ((Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u))) =
          (16 * C0 / (Real.log 2) ^ u) * ((((m + 1 : ℕ) : ℝ) ^ (u + 1 / 2))⁻¹) := by
        calc _ = (16 * C0 / (Real.log 2) ^ u) * ((2 : ℝ) ^ (ρ * (m : ℝ)) * (2 : ℝ) ^ (-(ρ * (m : ℝ)))) /
              (Real.sqrt ((m : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) ^ u)) := by ring
          _ = (16 * C0 / (Real.log 2) ^ u) * 1 / (((m + 1 : ℕ) : ℝ) ^ (u + 1 / 2)) := by rw [hcancel, hden_eq]
          _ = (16 * C0 / (Real.log 2) ^ u) * ((((m + 1 : ℕ) : ℝ) ^ (u + 1 / 2))⁻¹) := by ring
      linarith only [h1, h2, heq]
    linarith only [hEm_split, hsum_tail, hsum_main]
  have htot1 := Finset.sum_le_sum hshell_bd
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htot1
  have htail := tail_series_le M
  dsimp only at htail
  have hpser : ∑ m ∈ Finset.range M, ((((m + 1 : ℕ) : ℝ) ^ (u + 1 / 2))⁻¹) ≤ S_inf := by
    have hmap : ∑ m ∈ Finset.range M, ((((m + 1 : ℕ) : ℝ) ^ (u + 1 / 2))⁻¹) =
        ∑ k ∈ (Finset.range M).map ⟨Nat.succ, Nat.succ_injective⟩, (((k : ℝ) ^ (u + 1 / 2))⁻¹) := by
      rw [Finset.sum_map]; rfl
    rw [hmap]
    exact hsumm.sum_le_tsum _ (fun k _ => by positivity)
  have hmain_tot : (16 * C0 / (Real.log 2) ^ u) * ∑ m ∈ Finset.range M, ((((m + 1 : ℕ) : ℝ) ^ (u + 1 / 2))⁻¹) ≤
      (16 * C0 / (Real.log 2) ^ u) * S_inf :=
    mul_le_mul_of_nonneg_left hpser (by positivity)
  dsimp only [Cfinal]
  linarith only [htot1, htail, hmain_tot]
