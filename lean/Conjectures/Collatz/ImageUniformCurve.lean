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

private def J_c (t x : ℕ) : ℕ := ((Finset.range t).filter (fun i => V_c i x % 2 = 1)).card

private lemma J_c_eq_oddSet_card (n x : ℕ) : J_c n x = (oddSet n x).card := by
  dsimp only [J_c, oddSet]
  refine Finset.card_bij (fun i hi => ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.mp hi).2
  · intro a _ b _ h
    exact congr_arg Fin.val h
  · intro j hj
    refine ⟨j.val, ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨j.isLt, (Finset.mem_filter.mp hj).2⟩

private lemma J_c_add (a b x : ℕ) : J_c (a + b) x = J_c a x + J_c b (V_c a x) := by
  induction b with
  | zero => simp [J_c]
  | succ b ih =>
    have hstep : ∀ n y : ℕ, J_c (n + 1) y = J_c n y + if V_c n y % 2 = 1 then 1 else 0 := by
      intro n y
      dsimp only [J_c]
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    rw [← Nat.add_assoc, hstep (a + b) x, hstep b (V_c a x), ih, V_c_add]
    omega

private lemma card_image_union_le {α β : Type*} [DecidableEq α] [DecidableEq β] (s₁ s₂ : Finset α) (f : α → β) :
    ((s₁ ∪ s₂).image f).card ≤ (s₁.image f).card + (s₂.image f).card := by
  rw [Finset.image_union]
  exact Finset.card_union_le _ _

private lemma card_image_biUnion_le {α β γ : Type*} [DecidableEq α] [DecidableEq β] (idx : Finset γ) (g : γ → Finset α) (f : α → β) :
    ((idx.biUnion g).image f).card ≤ ∑ c ∈ idx, ((g c).image f).card := by
  classical
  induction idx using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (card_image_union_le _ _ f) (Nat.add_le_add_left ih _)

private lemma Q_bounds :
    let p : ℝ := Real.log 2 / Real.log 3
    let ρ : ℝ := Real.binEntropy p / Real.log 2
    let a : ℝ := Real.log (p / (1 - p)) / Real.log 3
    let Q : ℕ → ℝ := fun k => Nat.rec (motive := fun _ => ℝ) 1 (fun _ q => q * (ρ + a) / (q + a)) k
    ∀ k : ℕ, ρ ≤ Q k ∧ Q k ≤ 1 := by
  dsimp only
  set p : ℝ := Real.log 2 / Real.log 3
  set ρ : ℝ := Real.binEntropy p / Real.log 2
  set a : ℝ := Real.log (p / (1 - p)) / Real.log 3
  obtain ⟨_, _, ha_lo, _, _, _, hρ_lo, hρ_hi, _⟩ := param_facts
  intro k
  induction k with
  | zero => exact ⟨le_of_lt hρ_hi, le_rfl⟩
  | succ k ih =>
    rcases ih with ⟨hlo, hhi⟩
    set q := Nat.rec (motive := fun _ => ℝ) 1 (fun _ q => q * (ρ + a) / (q + a)) k
    change ρ ≤ q * (ρ + a) / (q + a) ∧ q * (ρ + a) / (q + a) ≤ 1
    have hqa : 0 < q + a := by linarith only [hlo, hρ_lo, ha_lo]
    constructor
    · rw [le_div_iff₀ hqa]; nlinarith only [hlo, ha_lo]
    · rw [div_le_iff₀ hqa]; nlinarith only [hlo, hhi, hρ_lo, hρ_hi, ha_lo]

theorem Conjectures.Collatz.ImageUniformCurve : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => V i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ × ℕ := fun t x => (V t x, J t x); let I : ℕ → ℕ → Finset ℕ := fun n b => Finset.Ico b (b + 2 ^ n); let N : ℕ → ℕ → ℕ → ℝ := fun t n b => (((I n b).image (P t)).card : ℝ); let p : ℝ := Real.log 2 / Real.log 3; let ρ : ℝ := Real.binEntropy p / Real.log 2; let a : ℝ := Real.log (p / (1 - p)) / Real.log 3; let U : ℝ → ℕ → ℝ := fun q n => (2 : ℝ) ^ (q * n) / ((n : ℝ) + 1) ^ ((1 - q) / (2 * (1 - ρ))); let Q : ℕ → ℝ := fun k => Nat.rec (motive := fun _ => ℝ) 1 (fun _ q => q * (ρ + a) / (q + a)) k; ∃ C : ℝ, 0 < C ∧ ∀ n k t b : ℕ, k * n ≤ t → N t n b ≤ C * U (Q k) n)) := by
  classical
  dsimp only
  set p : ℝ := Real.log 2 / Real.log 3
  set ρ : ℝ := Real.binEntropy p / Real.log 2
  set a : ℝ := Real.log (p / (1 - p)) / Real.log 3
  set U : ℝ → ℕ → ℝ := fun q n => (2 : ℝ) ^ (q * n) / ((n : ℝ) + 1) ^ ((1 - q) / (2 * (1 - ρ)))
  set Q : ℕ → ℝ := fun k => Nat.rec (motive := fun _ => ℝ) 1 (fun _ q => q * (ρ + a) / (q + a)) k
  let P : ℕ → ℕ → ℕ × ℕ := fun t x => (V_c t x, J_c t x)
  let I : ℕ → ℕ → Finset ℕ := fun n b => Finset.Ico b (b + 2 ^ n)
  let N : ℕ → ℕ → ℕ → ℝ := fun t n b => (((I n b).image (P t)).card : ℝ)
  obtain ⟨C, hC1, hcontr⟩ := entropy_contraction_trunc
  refine ⟨C, by linarith only [hC1], ?_⟩
  have hmain : ∀ k n t b : ℕ, k * n ≤ t → N t n b ≤ C * U (Q k) n := by
    intro k
    induction k with
    | zero =>
      intro n t b _
      have hcard : ((I n b).image (P t)).card ≤ 2 ^ n := by
        calc ((I n b).image (P t)).card ≤ (I n b).card := Finset.card_image_le
          _ = 2 ^ n := by simp [I]
      have hcardR : N t n b ≤ (2 : ℝ) ^ n := by dsimp only [N]; exact_mod_cast hcard
      have hU1 : U (Q 0) n = (2 : ℝ) ^ n := by
        change (2 : ℝ) ^ ((1 : ℝ) * (n : ℝ)) / ((n : ℝ) + 1) ^ ((1 - (1 : ℝ)) / (2 * (1 - ρ))) = (2 : ℝ) ^ n
        rw [one_mul, sub_self, zero_div, Real.rpow_zero, div_one, Real.rpow_natCast]
      rw [hU1]
      have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
      nlinarith only [hcardR, hC1, h2_nn]
    | succ k ih =>
      intro n t b hkt
      have hnt : n ≤ t := by
        have : (k + 1) * n = k * n + n := by ring
        omega
      set t' : ℕ := t - n
      have ht_eq : t = n + t' := by omega
      have hkt' : k * n ≤ t' := by
        have : (k + 1) * n = k * n + n := by ring
        omega
      let Is : ℕ → Finset ℕ := fun s => (I n b).filter (fun x => (oddSet n x).card = s)
      have hcov : I n b = (Finset.range (n + 1)).biUnion Is := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_range, Is, Finset.mem_filter]
        constructor
        · intro hx
          refine ⟨(oddSet n x).card, ?_, hx, rfl⟩
          have hle : (oddSet n x).card ≤ n := by
            calc (oddSet n x).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
              _ = n := by simp
          omega
        · rintro ⟨_, _, hx, _⟩; exact hx
      have hsum_nat : ((I n b).image (P t)).card ≤ ∑ s ∈ Finset.range (n + 1), ((Is s).image (P t)).card := by
        rw [hcov]
        exact card_image_biUnion_le _ _ _
      have hsumR : N t n b ≤ ∑ s ∈ Finset.range (n + 1), (((Is s).image (P t)).card : ℝ) := by
        change (((I n b).image (P t)).card : ℝ) ≤ _
        rw [← Nat.cast_sum]
        exact_mod_cast hsum_nat
      have hterm : ∀ s ∈ Finset.range (n + 1),
          (((Is s).image (P t)).card : ℝ) ≤
            if ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊ ≤ n then
              min (n.choose s : ℝ) (2 * C * U (Q k) ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊)
            else (n.choose s : ℝ) := by
        intro s _
        have hchoose : ((Is s).image (P t)).card ≤ n.choose s := by
          have h1 : ((Is s).image (P t)).card ≤ (Is s).card := Finset.card_image_le
          have hmaps : ∀ x ∈ Is s, oddSet n x ∈ (Finset.univ : Finset (Fin n)).powersetCard s := by
            intro x hx
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
          have hinj : Set.InjOn (oddSet n) (Is s) := by
            intro x hx y hy heq
            have hxI := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
            have hyI := Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1
            have hmod := mod_pow_of_oddSet_eq n x y heq
            have hsub : ∀ u v : ℕ, b ≤ u → u < b + 2 ^ n → b ≤ v → v < b + 2 ^ n →
                u ≤ v → u % 2 ^ n = v % 2 ^ n → u = v := by
              intro u v hbu hub hbv hvb huv hm
              rcases (Nat.modEq_iff_dvd' huv).mp hm with ⟨q, hq⟩
              have hq0 : q = 0 := by
                by_contra hne
                have h1q : 1 ≤ q := by omega
                have h2q : 2 ^ n * 1 ≤ 2 ^ n * q := Nat.mul_le_mul_left _ h1q
                omega
              rw [hq0, Nat.mul_zero] at hq
              omega
            rcases le_total x y with hxy | hyx
            · exact hsub x y hxI.1 hxI.2 hyI.1 hyI.2 hxy hmod
            · exact (hsub y x hyI.1 hyI.2 hxI.1 hxI.2 hyx hmod.symm).symm
          have h2 := Finset.card_le_card_of_injOn (oddSet n) hmaps hinj
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h2
          exact le_trans h1 h2
        have hchooseR : (((Is s).image (P t)).card : ℝ) ≤ (n.choose s : ℝ) := by exact_mod_cast hchoose
        split_ifs with hms
        · apply le_min hchooseR
          set ms := ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊
          set B := (3 ^ s * b) / 2 ^ n
          let shift : ℕ × ℕ → ℕ × ℕ := fun q => (q.1, s + q.2)
          have hP_fac : ∀ x ∈ Is s, P t x = shift (P t' (V_c n x)) := by
            intro x hx
            have hs_eq : (oddSet n x).card = s := (Finset.mem_filter.mp hx).2
            dsimp only [P, shift]
            rw [ht_eq, V_c_add, J_c_add, J_c_eq_oddSet_card, hs_eq]
          have hsub_img : (Is s).image (P t) ⊆ ((I ms B ∪ I ms (B + 2 ^ ms)).image (P t')).image shift := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
            rw [hP_fac x hx]
            apply Finset.mem_image_of_mem
            apply Finset.mem_image_of_mem
            have hxI := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
            have hs_eq : (oddSet n x).card = s := (Finset.mem_filter.mp hx).2
            have hfwd := forward_in_two_intervals n b x hxI.1 hxI.2
            dsimp only at hfwd
            rw [hs_eq] at hfwd
            change B ≤ V_c n x ∧ V_c n x < B + 2 * 2 ^ ms at hfwd
            rw [Finset.mem_union]
            by_cases hmid : V_c n x < B + 2 ^ ms
            · left; exact Finset.mem_Ico.mpr ⟨hfwd.1, hmid⟩
            · right; exact Finset.mem_Ico.mpr ⟨by omega, by linarith only [hfwd.2]⟩
          have hc_nat : ((Is s).image (P t)).card ≤
              ((I ms B).image (P t')).card + ((I ms (B + 2 ^ ms)).image (P t')).card := by
            calc ((Is s).image (P t)).card
                ≤ (((I ms B ∪ I ms (B + 2 ^ ms)).image (P t')).image shift).card := Finset.card_le_card hsub_img
              _ ≤ ((I ms B ∪ I ms (B + 2 ^ ms)).image (P t')).card := Finset.card_image_le
              _ ≤ ((I ms B).image (P t')).card + ((I ms (B + 2 ^ ms)).image (P t')).card :=
                  card_image_union_le _ _ _
          have hcR : (((Is s).image (P t)).card : ℝ) ≤ N t' ms B + N t' ms (B + 2 ^ ms) := by
            dsimp only [N]; exact_mod_cast hc_nat
          have hkms : k * ms ≤ t' := le_trans (Nat.mul_le_mul_left k hms) hkt'
          have hb1 := ih ms t' B hkms
          have hb2 := ih ms t' (B + 2 ^ ms) hkms
          linarith only [hcR, hb1, hb2]
        · exact hchooseR
      have hsum2 := Finset.sum_le_sum hterm
      have hq_bd := Q_bounds k
      have hc := hcontr (Q k) hq_bd.1 hq_bd.2 n
      have hQ_succ : Q (k + 1) = Q k * (ρ + a) / (Q k + a) := rfl
      rw [hQ_succ]
      linarith only [hsumR, hsum2, hc]
  intro n k t b hkt
  exact hmain k n t b hkt
