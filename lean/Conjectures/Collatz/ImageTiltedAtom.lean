import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Stirling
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

theorem Conjectures.Collatz.ImageTiltedAtom : (by
  classical
  exact (let p : ℝ := Real.log 2 / Real.log 3; let ρ : ℝ := Real.binEntropy p / Real.log 2; let a : ℝ := Real.log (p / (1 - p)) / Real.log 3; ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, s ≤ n → (n.choose s : ℝ) ≤ C * (2 : ℝ) ^ (ρ * n + a * ((n : ℝ) - s / p)) / Real.sqrt ((n : ℝ) + 1))) := by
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
