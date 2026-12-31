import Mathlib
import Conjectures.TriangleLogSaving.Mv01.Primes

open Filter Topology Finset MeasureTheory
open scoped BigOperators Classical

namespace Mv01Psum

lemma inv_sqrt_sum_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ p ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hih := ih (by omega)
      have hm1 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
          2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
        have hsq1 : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by push_cast; linarith)
        have hprod : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
          have := Real.sq_sqrt hm2.le; have := Real.sq_sqrt hm1.le
          push_cast at *; nlinarith
        have hadd : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤
            2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by linarith
        have hpos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm2
        rw [div_le_iff₀ hpos]; nlinarith
      linarith

lemma log_le_rpow {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]; linarith

lemma log_n_ge_10 {n : ℕ} (hn : 4 ^ 12 ≤ n) : (10 : ℝ) ≤ Real.log (n : ℝ) := by
  have h1 : Real.log ((4 : ℝ) ^ 12) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h2 : (10 : ℝ) ≤ Real.log ((4 : ℝ) ^ 12) := by
    have he : Real.exp 10 ≤ (4 : ℝ) ^ 12 := by
      have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h10]
      have : (Real.exp 1) ^ 10 ≤ (2.72 : ℝ) ^ 10 := by gcongr; linarith [Real.exp_one_lt_d9]
      linarith [show (2.72 : ℝ) ^ 10 ≤ (4 : ℝ) ^ 12 by norm_num]
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr he
  linarith

lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at this; linarith

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma pi_bound {Cp : ℝ} (hCp : 0 < Cp)
    (hpa : ∀ q a l u : ℕ, 1 ≤ q → Nat.Coprime a q → 2 ≤ l → l ≤ u →
      |(∑ _p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ)) -
        (∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) / (q.totient : ℝ)| ≤
        Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2) :
    ∃ Cπ : ℝ, 0 < Cπ ∧ ∀ x : ℕ, 2 ≤ x →
      (((Finset.Icc 1 x).filter Nat.Prime).card : ℝ) ≤ Cπ * (x : ℝ) / Real.log (x : ℝ) := by
  refine ⟨864 * Cp + 8, by positivity, fun x hx => ?_⟩
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := log_two_ge_half
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hx_r : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith
  have hlnx_pos : 0 < Real.log (x : ℝ) := by linarith [Real.log_le_log (by norm_num) hx_r]
  have h0 := hpa 1 1 2 x (by decide) (by decide) (by decide) hx
  simp only [Nat.mod_one, and_true, Nat.totient_one, Nat.cast_one, div_one, mul_one] at h0
  have hcard_le : (((Finset.Icc 1 x).filter Nat.Prime).card : ℝ) ≤
      1 + ∑ _p ∈ (Finset.Ioc 2 x).filter Nat.Prime, (1 : ℝ) := by
    have hsub : (Finset.Icc 1 x).filter Nat.Prime ⊆
        insert 2 ((Finset.Ioc 2 x).filter Nat.Prime) := by
      intro p hp
      have hf := Finset.mem_filter.mp hp
      have hpr := hf.2
      have hle := (Finset.mem_Icc.mp hf.1).2
      by_cases h2 : p = 2
      · simp [h2]
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by
          have := hpr.two_le; omega, hle⟩, hpr⟩)
    calc (((Finset.Icc 1 x).filter Nat.Prime).card : ℝ)
        ≤ ((insert 2 ((Finset.Ioc 2 x).filter Nat.Prime)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (1 : ℝ) + (((Finset.Ioc 2 x).filter Nat.Prime).card : ℝ) := by
          have := Finset.card_insert_le 2 ((Finset.Ioc 2 x).filter Nat.Prime)
          exact_mod_cast (by omega : _ ≤ 1 + _)
      _ = 1 + ∑ _p ∈ (Finset.Ioc 2 x).filter Nat.Prime, (1 : ℝ) := by simp
  have hint_le : (∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t) ≤ 4 * (x : ℝ) / Real.log (x : ℝ) := by
    have hcont (a b : ℝ) (ha : 2 ≤ a) (hb : a ≤ b) :
        IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume a b :=
      (continuousOn_const.div (Real.continuousOn_log.mono fun t ht => by
        change t ≠ 0; rcases Set.mem_uIcc.mp ht with h | h <;> linarith)
        fun t ht => (Real.log_pos (by rcases Set.mem_uIcc.mp ht with h | h <;> linarith)).ne').intervalIntegrable
    by_cases h4 : x ≤ 4
    · calc ∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t
          ≤ ∫ _t in (2 : ℝ)..(x : ℝ), 1 / Real.log 2 :=
            intervalIntegral.integral_mono_on hx_r (hcont 2 x le_rfl hx_r) intervalIntegrable_const
              fun t ht => one_div_le_one_div_of_le hlog2_pos (Real.log_le_log (by norm_num) ht.1)
        _ = ((x : ℝ) - 2) * (1 / Real.log 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ 4 * (x : ℝ) / Real.log (x : ℝ) := by
            have hl4 : Real.log (x : ℝ) ≤ 2 := by
              have h1 := Real.log_le_log hx_pos (by exact_mod_cast h4 : (x : ℝ) ≤ 4)
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1
              norm_num at h1; linarith [log_two_le_one]
            have hinv : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hlog2_pos]; linarith
            rw [le_div_iff₀ hlnx_pos]
            have hx4 : (x : ℝ) ≤ 4 := by exact_mod_cast h4
            have hl2x : (x : ℝ) - 2 ≤ (x : ℝ) / 2 := by linarith
            nlinarith [mul_le_mul_of_nonneg_left hinv (show 0 ≤ (x : ℝ) - 2 by linarith)]
    · set s := Real.sqrt (x : ℝ)
      have hs2 : 2 ≤ s := by
        rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ≤ x))
      have hsx : s ≤ (x : ℝ) := by
        have h1 : Real.sqrt (x : ℝ) ≤ Real.sqrt ((x : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq hx_pos.le] at h1
      rw [← intervalIntegral.integral_add_adjacent_intervals (hcont 2 s le_rfl hs2) (hcont s x hs2 hsx)]
      have hi1 : (∫ t in (2 : ℝ)..s, 1 / Real.log t) ≤ 2 * s := by
        calc _ ≤ ∫ _t in (2 : ℝ)..s, 1 / Real.log 2 :=
              intervalIntegral.integral_mono_on hs2 (hcont 2 s le_rfl hs2) intervalIntegrable_const
                fun t ht => one_div_le_one_div_of_le hlog2_pos (Real.log_le_log (by norm_num) ht.1)
          _ = (s - 2) * (1 / Real.log 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ 2 * s := by
              have : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hlog2_pos]; linarith
              nlinarith
      have hi2 : (∫ t in s..(x : ℝ), 1 / Real.log t) ≤ 2 * (x : ℝ) / Real.log (x : ℝ) := by
        have hlogs : Real.log s = Real.log (x : ℝ) / 2 := by
          dsimp only [s]; rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]; ring
        calc _ ≤ ∫ _t in s..(x : ℝ), 1 / Real.log s :=
              intervalIntegral.integral_mono_on hsx (hcont s x hs2 hsx) intervalIntegrable_const
                fun t ht => one_div_le_one_div_of_le (by rw [hlogs]; positivity)
                  (Real.log_le_log (by linarith) ht.1)
          _ = ((x : ℝ) - s) * (1 / (Real.log (x : ℝ) / 2)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hlogs]
          _ ≤ 2 * (x : ℝ) / Real.log (x : ℝ) := by
              rw [show 1 / (Real.log (x : ℝ) / 2) = 2 / Real.log (x : ℝ) by field_simp,
                mul_div_assoc', div_le_div_iff₀ hlnx_pos hlnx_pos]
              nlinarith
      have hs_bd : 2 * s ≤ 2 * (x : ℝ) / Real.log (x : ℝ) := by
        have hl : Real.log (s / 2) ≤ s / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
        rw [Real.log_div (by linarith) (by norm_num)] at hl
        have hlogs : Real.log s = Real.log (x : ℝ) / 2 := by
          dsimp only [s]; rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]; ring
        have hlog_le_s : Real.log (x : ℝ) ≤ s := by linarith [log_two_le_one]
        have hsq : s * s = (x : ℝ) := Real.mul_self_sqrt hx_pos.le
        rw [le_div_iff₀ hlnx_pos]
        have : s * Real.log (x : ℝ) ≤ s * s := mul_le_mul_of_nonneg_left hlog_le_s (by linarith)
        linarith
      linarith [show 2 * (x : ℝ) / Real.log (x : ℝ) + 2 * (x : ℝ) / Real.log (x : ℝ) =
        4 * (x : ℝ) / Real.log (x : ℝ) by ring]
  have herr_le : Cp * Real.sqrt (x : ℝ) * (Real.log (2 * (x : ℝ))) ^ 2 ≤
      864 * Cp * (x : ℝ) / Real.log (x : ℝ) := by
    have hlog2x : Real.log (2 * (x : ℝ)) ≤ 2 * Real.log (x : ℝ) := by
      have : 2 * (x : ℝ) ≤ (x : ℝ) ^ 2 := by nlinarith
      have h1 := Real.log_le_log (by positivity) this
      rwa [Real.log_pow, Nat.cast_two] at h1
    have hln_nn : 0 ≤ Real.log (2 * (x : ℝ)) := Real.log_nonneg (by linarith)
    have hsq : (Real.log (2 * (x : ℝ))) ^ 2 ≤ 4 * (Real.log (x : ℝ)) ^ 2 := by nlinarith
    have hl3 : (Real.log (x : ℝ)) ^ 3 ≤ 216 * Real.sqrt (x : ℝ) := by
      have h1 := log_le_rpow hx_pos (by norm_num : (0 : ℝ) < 1 / 6)
      have h2 : Real.log (x : ℝ) ≤ 6 * (x : ℝ) ^ (1 / 6 : ℝ) := by linarith
      calc (Real.log (x : ℝ)) ^ 3
          ≤ (6 * (x : ℝ) ^ (1 / 6 : ℝ)) ^ 3 := pow_le_pow_left₀ hlnx_pos.le h2 3
        _ = 216 * ((x : ℝ) ^ (1 / 6 : ℝ)) ^ (3 : ℕ) := by ring
        _ = 216 * Real.sqrt (x : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    rw [le_div_iff₀ hlnx_pos]
    calc Cp * Real.sqrt (x : ℝ) * (Real.log (2 * (x : ℝ))) ^ 2 * Real.log (x : ℝ)
        ≤ Cp * Real.sqrt (x : ℝ) * (4 * (Real.log (x : ℝ)) ^ 2) * Real.log (x : ℝ) := by gcongr
      _ = 4 * Cp * Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 := by ring
      _ ≤ 4 * Cp * Real.sqrt (x : ℝ) * (216 * Real.sqrt (x : ℝ)) := by gcongr
      _ = 864 * Cp * (x : ℝ) := by
          have := Real.mul_self_sqrt hx_pos.le; nlinarith
  have h1_le : (1 : ℝ) ≤ 4 * (x : ℝ) / Real.log (x : ℝ) := by
    rw [le_div_iff₀ hlnx_pos]
    linarith [Real.log_le_sub_one_of_pos hx_pos]
  linarith [(abs_le.mp h0).2, show 4 * (x : ℝ) / Real.log (x : ℝ) + 4 * (x : ℝ) / Real.log (x : ℝ) +
    864 * Cp * (x : ℝ) / Real.log (x : ℝ) = (864 * Cp + 8) * (x : ℝ) / Real.log (x : ℝ) by ring]

private lemma hci_log_log {n : ℕ} {lo hi a b : ℝ} (hlo : 2 ≤ lo)
    (hlog_half : ∀ t ∈ Set.Icc lo hi, 0 < Real.log (n : ℝ) - Real.log t)
    (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi) :
    IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t * (Real.log (n : ℝ) - Real.log t)))
      volume a b := by
  have hab_sub (t : ℝ) (ht : t ∈ Set.uIcc a b) : t ∈ Set.Icc lo hi := by
    rw [Set.uIcc_of_le hab] at ht; exact ⟨ha.trans ht.1, ht.2.trans hb⟩
  refine ContinuousOn.intervalIntegrable ?_
  have hlc : ContinuousOn Real.log (Set.uIcc a b) :=
    Real.continuousOn_log.mono fun t ht => by change t ≠ 0; linarith [(hab_sub t ht).1]
  refine continuousOn_const.div ((continuousOn_id.mul hlc).mul (continuousOn_const.sub hlc)) ?_
  intro t ht
  have htI := hab_sub t ht
  exact mul_ne_zero (mul_ne_zero (by linarith [htI.1]) (Real.log_pos (by linarith [htI.1])).ne')
    (hlog_half t htI).ne'

private lemma integral_shift_bd {n : ℕ} {lo hi a b M : ℝ} (hlo : 2 ≤ lo)
    (hlog_half : ∀ t ∈ Set.Icc lo hi, (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (n : ℝ) - Real.log t)
    (hln_pos : 0 < Real.log (n : ℝ)) (hM : M = 2 / (lo * Real.log (n : ℝ)))
    (ha : lo ≤ a) (hab : a ≤ b) (hba : b - a ≤ 1) (hb : b ≤ hi) :
    |∫ t in a..b, 1 / (t * Real.log t * (Real.log (n : ℝ) - Real.log t))| ≤ 2 * M := by
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := log_two_ge_half
  have hci := hci_log_log hlo (fun t ht => by linarith [hlog_half t ht]) ha hab hb
  have hnn : 0 ≤ ∫ t in a..b, 1 / (t * Real.log t * (Real.log (n : ℝ) - Real.log t)) :=
    intervalIntegral.integral_nonneg hab fun t ht => by
      have htI : t ∈ Set.Icc lo hi := ⟨ha.trans ht.1, ht.2.trans hb⟩
      exact div_nonneg zero_le_one (mul_nonneg (mul_nonneg (by linarith [htI.1])
        (Real.log_nonneg (by linarith [htI.1]))) (by linarith [hlog_half t htI]))
  rw [abs_of_nonneg hnn]
  calc ∫ t in a..b, 1 / (t * Real.log t * (Real.log (n : ℝ) - Real.log t))
      ≤ ∫ _t in a..b, 2 * M := by
        refine intervalIntegral.integral_mono_on hab hci intervalIntegrable_const fun t ht => ?_
        have htI : t ∈ Set.Icc lo hi := ⟨ha.trans ht.1, ht.2.trans hb⟩
        have hlg : (1 / 2 : ℝ) ≤ Real.log t :=
          hlog2_ge.trans (Real.log_le_log (by norm_num) (by linarith [htI.1]))
        have htl_nn : 0 ≤ t * Real.log t := mul_nonneg (by linarith [htI.1]) (by linarith)
        have hden : lo * (1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.log (n : ℝ)) ≤
            t * Real.log t * (Real.log (n : ℝ) - Real.log t) :=
          mul_le_mul (mul_le_mul htI.1 hlg (by norm_num) (by linarith [htI.1]))
            (hlog_half t htI) (by linarith) htl_nn
        rw [hM, show 2 * (2 / (lo * Real.log (n : ℝ))) = 4 / (lo * Real.log (n : ℝ)) by ring,
          div_le_div_iff₀ (by nlinarith) (by positivity)]
        linarith
    _ = (b - a) * (2 * M) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ 2 * M := by
        have hM_nn : 0 ≤ M := by rw [hM]; positivity
        nlinarith

private lemma p_sum_err_combine {Cp : ℝ} (hCp : 0 < Cp) {n l u : ℕ} {α : ℝ}
    (hn : 4 ^ 12 ≤ n) (h256 : (256 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ))
    (hl2 : 2 ≤ l) (hlu : l ≤ u) (hl_ge_r : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ α)
    (hlr : (1 / 2 : ℝ) * (n : ℝ) ^ α ≤ (l : ℝ)) (hu_le_n : (u : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ)) :
    let M : ℝ := 2 / ((l : ℝ) * Real.log (n : ℝ))
    3 * M * (Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (u : ℝ))) ^ 2 + 4) + 4 * M ≤
      (16 * Cp + 64) * (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log (n : ℝ) := by
  intro M
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hln_ge10 : (10 : ℝ) ≤ Real.log (n : ℝ) := log_n_ge_10 hn
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hu_ge2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (hl2.trans hlu)
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hM_sqrt : M * Real.sqrt (u : ℝ) ≤ 4 * (n : ℝ) ^ (-(1 / 12 : ℝ)) / Real.log (n : ℝ) := by
    have hs : Real.sqrt (u : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      calc Real.sqrt (u : ℝ) ≤ Real.sqrt ((n : ℝ) ^ (1 / 2 : ℝ)) := Real.sqrt_le_sqrt hu_le_n
        _ = (n : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]; norm_num
    have hll : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (l : ℝ) :=
      (mul_le_mul_of_nonneg_left hl_ge_r (by norm_num)).trans hlr
    dsimp only [M]
    calc 2 / ((l : ℝ) * Real.log (n : ℝ)) * Real.sqrt (u : ℝ)
        ≤ 2 / ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul
            (div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_right hll hln_pos.le))
            hs (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * ((n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ)) / Real.log (n : ℝ) := by
          field_simp [hln_pos.ne']; ring
      _ = 4 * (n : ℝ) ^ (-(1 / 12 : ℝ)) / Real.log (n : ℝ) := by
          rw [← Real.rpow_sub hn0]; norm_num
  have hlog2u : Real.log (2 * (u : ℝ)) ≤ Real.log (n : ℝ) := by
    refine Real.log_le_log (by linarith) ?_
    have h2n : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      ((by norm_num : (2 : ℝ) ≤ 256).trans h256).trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
    have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn0]; norm_num
    nlinarith
  have hM_le : M ≤ 4 * (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log (n : ℝ) := by
    have hs1 : (1 : ℝ) ≤ Real.sqrt (u : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hM1 : M ≤ M * Real.sqrt (u : ℝ) := le_mul_of_one_le_right hM_nn hs1
    have hln_sq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have h1 : 4 * (n : ℝ) ^ (-(1 / 12 : ℝ)) / Real.log (n : ℝ) ≤
        4 * (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log (n : ℝ) := by
      rw [div_le_iff₀ hln_pos]
      have h2 := mul_le_mul_of_nonneg_left hln_sq (by positivity : 0 ≤ 4 * (n : ℝ) ^ (-(1 / 12 : ℝ)))
      linarith
    exact hM1.trans (hM_sqrt.trans h1)
  have hln_nn : 0 ≤ Real.log (2 * (u : ℝ)) := Real.log_nonneg (by linarith)
  have hsq : (Real.log (2 * (u : ℝ))) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hA : 3 * Cp * (M * Real.sqrt (u : ℝ)) * (Real.log (2 * (u : ℝ))) ^ 2 ≤
      12 * Cp * (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hM_sqrt (by positivity : 0 ≤ 3 * Cp)
    have h2 := mul_le_mul h1 hsq (sq_nonneg _) (by positivity)
    have h3 : 3 * Cp * (4 * (n : ℝ) ^ (-(1 / 12 : ℝ)) / Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 =
        12 * Cp * (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log (n : ℝ) := by
      field_simp [hln_pos.ne']; ring
    linarith
  have hB : 16 * M ≤ 64 * (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log (n : ℝ) := by linarith
  have hC_nn : 0 ≤ 4 * Cp * (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log (n : ℝ) := by positivity
  linarith

theorem p_sum_inv_log_bound {Cp : ℝ} (hCp : 0 < Cp)
    (hpa : ∀ q a l u : ℕ, 1 ≤ q → Nat.Coprime a q → 2 ≤ l → l ≤ u →
      |(∑ _p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ)) -
        (∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) / (q.totient : ℝ)| ≤
        Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 4 ^ 12 ≤ n →
      ∀ (α β : ℝ), (1 / 3 : ℝ) ≤ α → α ≤ β → β ≤ (1 / 2 : ℝ) →
        |(∑ p ∈ (Finset.Ioc ⌊(n : ℝ) ^ α⌋₊ ⌊(n : ℝ) ^ β⌋₊).filter Nat.Prime,
            (1 : ℝ) / ((p : ℝ) * (Real.log n - Real.log p))) -
          (Real.log (β / (1 - β)) - Real.log (α / (1 - α))) / Real.log n| ≤
          K * (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log n := by
  refine ⟨16 * Cp + 64, by positivity, fun n hn α β hα hαβ hβ => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hln_ge10 : (10 : ℝ) ≤ Real.log n := log_n_ge_10 hn
  have hln_pos : 0 < Real.log n := by linarith
  set l := ⌊(n : ℝ) ^ α⌋₊
  set u := ⌊(n : ℝ) ^ β⌋₊
  have hl_ge_r : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_le hn1 hα
  have h256 : (256 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have : (256 : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast (show 256 ^ 3 ≤ n by omega)
    have h := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [show ((256 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 256 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num] at h
    exact h
  have hl2 : 2 ≤ l := Nat.le_floor (by norm_num; linarith)
  have hlu : l ≤ u := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 hαβ)
  have hlr : (1 / 2 : ℝ) * (n : ℝ) ^ α ≤ (l : ℝ) := by
    have := Nat.lt_floor_add_one ((n : ℝ) ^ α); linarith
  have hlr_hi : (l : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (by positivity)
  have hur : (u : ℝ) ≤ (n : ℝ) ^ β := Nat.floor_le (by positivity)
  have hur_lo : (n : ℝ) ^ β - 1 ≤ (u : ℝ) := by
    have := Nat.lt_floor_add_one ((n : ℝ) ^ β); linarith
  have hu_le_n : (u : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    hur.trans (Real.rpow_le_rpow_of_exponent_le hn1 hβ)
  have hlog_ge_half : ∀ t ∈ Set.Icc (l : ℝ) ((n : ℝ) ^ β),
      (1 / 2 : ℝ) * Real.log n ≤ Real.log n - Real.log t := by
    intro t ht
    have ht_le : t ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      ht.2.trans (Real.rpow_le_rpow_of_exponent_le hn1 hβ)
    have hlt := Real.log_le_log (by linarith [ht.1, show (2 : ℝ) ≤ l by exact_mod_cast hl2]) ht_le
    rw [Real.log_rpow hn0] at hlt; linarith
  have hlog_ge_half_u : ∀ t ∈ Set.Icc (l : ℝ) (u : ℝ),
      (1 / 2 : ℝ) * Real.log n ≤ Real.log n - Real.log t :=
    fun t ht => hlog_ge_half t ⟨ht.1, ht.2.trans hur⟩
  let hfun : ℝ → ℝ := fun t => 1 / (t * (Real.log n - Real.log t))
  let M : ℝ := 2 / ((l : ℝ) * Real.log n)
  let g : ℝ → ℝ := fun t => M - hfun t
  have hM_nn : 0 ≤ M := by positivity
  have hfun_mono : ∀ t ∈ Set.Icc (l : ℝ) (u : ℝ), ∀ s ∈ Set.Icc (l : ℝ) (u : ℝ),
      t ≤ s → hfun s ≤ hfun t := by
    intro t ht s hs hts
    have hl2r : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
    have hdt : 0 < t * (Real.log n - Real.log t) :=
      mul_pos (by linarith [ht.1]) (by linarith [hlog_ge_half_u t ht])
    refine one_div_le_one_div_of_le hdt ?_
    have hder : ∀ x ∈ Set.Icc t s, HasDerivAt (fun y : ℝ => y * (Real.log n - Real.log y))
        (Real.log n - Real.log x - 1) x := fun x hx => by
      have hxI : x ∈ Set.Icc (l : ℝ) (u : ℝ) := ⟨ht.1.trans hx.1, hx.2.trans hs.2⟩
      have hx0 : 0 < x := by linarith [hxI.1]
      have h1 : HasDerivAt (fun y : ℝ => Real.log n - Real.log y) (-x⁻¹) x := by
        simpa only [zero_sub] using (hasDerivAt_const x (Real.log n)).fun_sub (Real.hasDerivAt_log hx0.ne')
      have h2 : HasDerivAt (fun y : ℝ => y * (Real.log n - Real.log y))
          (1 * (Real.log n - Real.log x) + x * -x⁻¹) x := (hasDerivAt_id x).fun_mul h1
      have heq : 1 * (Real.log n - Real.log x) + x * -x⁻¹ = Real.log n - Real.log x - 1 := by
        field_simp [hx0.ne']; ring
      exact heq ▸ h2
    have hinc : MonotoneOn (fun y : ℝ => y * (Real.log n - Real.log y)) (Set.Icc t s) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t s)
        (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hder x (interior_subset hx)).deriv]
          have hxI : x ∈ Set.Icc (l : ℝ) (u : ℝ) :=
            ⟨ht.1.trans (interior_subset hx).1, (interior_subset hx).2.trans hs.2⟩
          linarith [hlog_ge_half_u x hxI])
    exact hinc ⟨le_rfl, hts⟩ ⟨hts, le_rfl⟩ hts
  have hfun_bd : ∀ t ∈ Set.Icc (l : ℝ) (u : ℝ), 0 ≤ hfun t ∧ hfun t ≤ M := fun t ht => by
    have hl2r : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
    have hden_ge : (l : ℝ) * ((1 / 2 : ℝ) * Real.log n) ≤ t * (Real.log n - Real.log t) :=
      mul_le_mul ht.1 (hlog_ge_half_u t ht) (by linarith) (by linarith [ht.1])
    refine ⟨div_nonneg zero_le_one (by nlinarith), ?_⟩
    dsimp only [hfun, M]
    rw [div_le_div_iff₀ (by nlinarith) (by positivity)]; linarith
  have habel := Mv01Primes.prime_ap_monotone hCp hpa (q := 1) (a := 1) (by decide) (by decide) hl2 hlu
    hM_nn (g := g)
    (fun t ht s hs hts => by dsimp only [g]; linarith [hfun_mono t ht s hs hts])
    (fun t ht => by dsimp only [g]; linarith [(hfun_bd t ht).2])
    (fun t ht => by dsimp only [g]; linarith [(hfun_bd t ht).1])
    (fun t ht => by
      have hl2r : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
      have ht0 : 0 < t := by linarith [ht.1]
      have hden_ne : t * (Real.log n - Real.log t) ≠ 0 :=
        mul_ne_zero ht0.ne' (by linarith [hlog_ge_half_u t ht])
      exact (differentiableAt_const M).sub
        ((differentiableAt_const 1).div
          (differentiableAt_id.mul ((differentiableAt_const _).sub (Real.differentiableAt_log ht0.ne')))
          hden_ne))
    (by
      have hl2r : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
      apply IntegrableOn.congr_fun
        (f := fun t : ℝ => (Real.log n - Real.log t - 1) / (t * (Real.log n - Real.log t)) ^ 2)
        _ _ measurableSet_Icc
      · apply ContinuousOn.integrableOn_compact isCompact_Icc
        have hlc : ContinuousOn Real.log (Set.Icc (l : ℝ) (u : ℝ)) :=
          Real.continuousOn_log.mono fun t ht => by change t ≠ 0; linarith [ht.1]
        refine ((continuousOn_const.sub hlc).sub continuousOn_const).div
          ((continuousOn_id.mul (continuousOn_const.sub hlc)).pow 2) ?_
        intro t ht
        exact pow_ne_zero 2 (mul_ne_zero (by linarith [ht.1]) (by linarith [hlog_ge_half_u t ht]))
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hden_ne : t * (Real.log n - Real.log t) ≠ 0 :=
          mul_ne_zero ht0.ne' (by linarith [hlog_ge_half_u t ht])
        have h1 : HasDerivAt (fun x : ℝ => Real.log n - Real.log x) (-t⁻¹) t := by
          simpa only [zero_sub] using (hasDerivAt_const t (Real.log n)).fun_sub (Real.hasDerivAt_log ht0.ne')
        have hd_d : HasDerivAt (fun x : ℝ => x * (Real.log n - Real.log x))
            (Real.log n - Real.log t - 1) t := by
          have h2 : HasDerivAt (fun x : ℝ => x * (Real.log n - Real.log x))
              (1 * (Real.log n - Real.log t) + t * -t⁻¹) t := (hasDerivAt_id t).fun_mul h1
          have heq : 1 * (Real.log n - Real.log t) + t * -t⁻¹ = Real.log n - Real.log t - 1 := by
            field_simp [ht0.ne']; ring
          exact heq ▸ h2
        have hd_inv : HasDerivAt (fun x : ℝ => (x * (Real.log n - Real.log x))⁻¹)
            (-(Real.log n - Real.log t - 1) / (t * (Real.log n - Real.log t)) ^ 2) t :=
          hd_d.fun_inv hden_ne
        have hd_g : HasDerivAt g
            ((Real.log n - Real.log t - 1) / (t * (Real.log n - Real.log t)) ^ 2) t := by
          have : HasDerivAt (fun x : ℝ => M - (x * (Real.log n - Real.log x))⁻¹)
              (0 - -(Real.log n - Real.log t - 1) / (t * (Real.log n - Real.log t)) ^ 2) t :=
            (hasDerivAt_const t M).fun_sub hd_inv
          simpa only [g, hfun, one_div, zero_sub, neg_div, neg_neg] using this
        exact hd_g.deriv.symm)
  simp only [Nat.mod_one, and_true, Nat.totient_one, Nat.cast_one, div_one, mul_one] at habel
  have h0 := hpa 1 1 l u (by decide) (by decide) hl2 hlu
  simp only [Nat.mod_one, and_true, Nat.totient_one, Nat.cast_one, div_one, mul_one] at h0
  have hsplit_sum : (∑ p ∈ (Finset.Ioc l u).filter Nat.Prime, g p) =
      M * (∑ _p ∈ (Finset.Ioc l u).filter Nat.Prime, (1 : ℝ)) -
        ∑ p ∈ (Finset.Ioc l u).filter Nat.Prime, hfun p := by
    simp only [g, Finset.sum_sub_distrib, Finset.mul_sum, mul_one]
  have hci_fn (a b : ℝ) (ha : (l : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ (n : ℝ) ^ β) :
      IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t * (Real.log n - Real.log t)))
        volume a b :=
    hci_log_log (by exact_mod_cast hl2) (fun t ht => by linarith [hlog_ge_half t ht]) ha hab hb
  have hsplit_int : (∫ t in (l : ℝ)..(u : ℝ), g t / Real.log t) =
      M * (∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) -
        ∫ t in (l : ℝ)..(u : ℝ), 1 / (t * Real.log t * (Real.log n - Real.log t)) := by
    have hl2r : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
    have hci1 : IntervalIntegrable (fun t : ℝ => M / Real.log t) volume (l : ℝ) (u : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by exact_mod_cast hlu)]
      have hlc : ContinuousOn Real.log (Set.Icc (l : ℝ) (u : ℝ)) :=
        Real.continuousOn_log.mono fun t ht => by change t ≠ 0; linarith [ht.1]
      exact continuousOn_const.div hlc fun t ht =>
        (Real.log_pos (by linarith [ht.1])).ne'
    have hci2 := hci_fn (l : ℝ) (u : ℝ) le_rfl (by exact_mod_cast hlu) hur
    rw [show (fun t : ℝ => g t / Real.log t) = fun t =>
        M / Real.log t - 1 / (t * Real.log t * (Real.log n - Real.log t)) by
      ext t; dsimp only [g, hfun]; simp only [div_eq_mul_inv, mul_inv]; ring]
    rw [intervalIntegral.integral_sub hci1 hci2,
      show (fun t : ℝ => M / Real.log t) = fun t => M * (1 / Real.log t) by ext t; ring,
      intervalIntegral.integral_const_mul]
  rw [hsplit_sum, hsplit_int] at habel
  have hdiff_h : |(∑ p ∈ (Finset.Ioc l u).filter Nat.Prime, hfun p) -
      ∫ t in (l : ℝ)..(u : ℝ), 1 / (t * Real.log t * (Real.log n - Real.log t))| ≤
      3 * M * (Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (u : ℝ))) ^ 2 + 4) := by
    have hM0 : |M * ((∑ _p ∈ (Finset.Ioc l u).filter Nat.Prime, (1 : ℝ)) -
        ∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t)| ≤
        M * (Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (u : ℝ))) ^ 2) := by
      rw [abs_mul, abs_of_nonneg hM_nn]
      exact mul_le_mul_of_nonneg_left h0 hM_nn
    have heq : (∑ p ∈ (Finset.Ioc l u).filter Nat.Prime, hfun p) -
        ∫ t in (l : ℝ)..(u : ℝ), 1 / (t * Real.log t * (Real.log n - Real.log t)) =
        M * ((∑ _p ∈ (Finset.Ioc l u).filter Nat.Prime, (1 : ℝ)) -
          ∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) -
        ((M * (∑ _p ∈ (Finset.Ioc l u).filter Nat.Prime, (1 : ℝ)) -
            ∑ p ∈ (Finset.Ioc l u).filter Nat.Prime, hfun p) -
          (M * (∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) -
            ∫ t in (l : ℝ)..(u : ℝ), 1 / (t * Real.log t * (Real.log n - Real.log t)))) := by ring
    rw [heq]
    linarith [abs_sub
      (M * ((∑ _p ∈ (Finset.Ioc l u).filter Nat.Prime, (1 : ℝ)) -
        ∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t))
      ((M * (∑ _p ∈ (Finset.Ioc l u).filter Nat.Prime, (1 : ℝ)) -
          ∑ p ∈ (Finset.Ioc l u).filter Nat.Prime, hfun p) -
        (M * (∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) -
          ∫ t in (l : ℝ)..(u : ℝ), 1 / (t * Real.log t * (Real.log n - Real.log t))))]
  have hnb_lt_n : (n : ℝ) ^ β < (n : ℝ) := by
    have hn1' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    calc (n : ℝ) ^ β ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hβ
      _ < (n : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hn1' (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  have hint_exact : (∫ t in (n : ℝ) ^ α..(n : ℝ) ^ β,
      1 / (t * Real.log t * (Real.log n - Real.log t))) =
      (Real.log (β / (1 - β)) - Real.log (α / (1 - α))) / Real.log n := by
    rw [Mv01Primes.integral_inv_t_log_log (by linarith)
      (Real.rpow_le_rpow_of_exponent_le hn1 hαβ) hnb_lt_n]
    rw [Real.log_rpow hn0, Real.log_rpow hn0]
    have hα_eq : α * Real.log n / (Real.log n - α * Real.log n) = α / (1 - α) := by
      field_simp [hln_pos.ne', show 1 - α ≠ 0 by linarith]
    have hβ_eq : β * Real.log n / (Real.log n - β * Real.log n) = β / (1 - β) := by
      field_simp [hln_pos.ne', show 1 - β ≠ 0 by linarith]
    rw [hα_eq, hβ_eq]
  have hshift_int : |(∫ t in (l : ℝ)..(u : ℝ), 1 / (t * Real.log t * (Real.log n - Real.log t))) -
      (∫ t in (n : ℝ) ^ α..(n : ℝ) ^ β, 1 / (t * Real.log t * (Real.log n - Real.log t)))| ≤
      4 * M := by
    have hna_le_u : (n : ℝ) ^ α ≤ (u : ℝ) ∨ (u : ℝ) ≤ (n : ℝ) ^ α := le_total _ _
    have hd1 := integral_shift_bd (by exact_mod_cast hl2) hlog_ge_half hln_pos rfl
      le_rfl hlr_hi (by have := Nat.lt_floor_add_one ((n : ℝ) ^ α); linarith)
      (Real.rpow_le_rpow_of_exponent_le hn1 hαβ)
    have hd2 := integral_shift_bd (by exact_mod_cast hl2) hlog_ge_half hln_pos rfl
      (by exact_mod_cast hlu) hur (by linarith) le_rfl
    have hci_lu := hci_fn (l : ℝ) (u : ℝ) le_rfl (by exact_mod_cast hlu) hur
    have hci_ab := hci_fn ((n : ℝ) ^ α) ((n : ℝ) ^ β) hlr_hi (Real.rpow_le_rpow_of_exponent_le hn1 hαβ) le_rfl
    have hci_la := hci_fn (l : ℝ) ((n : ℝ) ^ α) le_rfl hlr_hi (Real.rpow_le_rpow_of_exponent_le hn1 hαβ)
    have hci_ub := hci_fn (u : ℝ) ((n : ℝ) ^ β) (by exact_mod_cast hlu) hur le_rfl
    have htot : (∫ t in (l : ℝ)..(n : ℝ) ^ α, 1 / (t * Real.log t * (Real.log n - Real.log t))) +
        (∫ t in (n : ℝ) ^ α..(n : ℝ) ^ β, 1 / (t * Real.log t * (Real.log n - Real.log t))) =
        (∫ t in (l : ℝ)..(u : ℝ), 1 / (t * Real.log t * (Real.log n - Real.log t))) +
        (∫ t in (u : ℝ)..(n : ℝ) ^ β, 1 / (t * Real.log t * (Real.log n - Real.log t))) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hci_la hci_ab,
        intervalIntegral.integral_add_adjacent_intervals hci_lu hci_ub]
    have hdiff : (∫ t in (l : ℝ)..(u : ℝ), 1 / (t * Real.log t * (Real.log n - Real.log t))) -
        (∫ t in (n : ℝ) ^ α..(n : ℝ) ^ β, 1 / (t * Real.log t * (Real.log n - Real.log t))) =
        (∫ t in (l : ℝ)..(n : ℝ) ^ α, 1 / (t * Real.log t * (Real.log n - Real.log t))) -
        (∫ t in (u : ℝ)..(n : ℝ) ^ β, 1 / (t * Real.log t * (Real.log n - Real.log t))) := by
      linarith
    rw [hdiff]
    linarith [abs_sub
      (∫ t in (l : ℝ)..(n : ℝ) ^ α, 1 / (t * Real.log t * (Real.log n - Real.log t)))
      (∫ t in (u : ℝ)..(n : ℝ) ^ β, 1 / (t * Real.log t * (Real.log n - Real.log t)))]
  have hM_err : 3 * M * (Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (u : ℝ))) ^ 2 + 4) + 4 * M ≤
      (16 * Cp + 64) * (n : ℝ) ^ (-(1 / 12 : ℝ)) * Real.log n :=
    p_sum_err_combine hCp hn h256 hl2 hlu hl_ge_r hlr hu_le_n
  rw [← hint_exact]
  linarith [abs_sub_le
    (∑ p ∈ (Finset.Ioc l u).filter Nat.Prime, hfun p)
    (∫ t in (l : ℝ)..(u : ℝ), 1 / (t * Real.log t * (Real.log n - Real.log t)))
    (∫ t in (n : ℝ) ^ α..(n : ℝ) ^ β, 1 / (t * Real.log t * (Real.log n - Real.log t)))]

end Mv01Psum
