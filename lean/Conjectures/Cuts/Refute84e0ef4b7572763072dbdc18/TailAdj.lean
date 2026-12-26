import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.TailH

noncomputable section
namespace BH04
open Complex Filter Topology Set Finset
open scoped Classical ArithmeticFunction

private lemma rpow_four_fifths_bounds {N : ℕ} (hN : 10 ^ 15 ≤ N) :
    (10 ^ 12 : ℝ) ≤ (N : ℝ) ^ ((4:ℝ)/5) ∧
    (10 ^ 3 : ℝ) ≤ (N : ℝ) ^ ((1:ℝ)/5) ∧
    (200 : ℝ) ≤ (N : ℝ) ^ ((4:ℝ)/25) := by
  have hNR : (10 ^ 15 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : (10 ^ 3 : ℝ) ≤ (N : ℝ) ^ ((1:ℝ)/5) := by
    have h5 : ((10 ^ 3 : ℝ) ^ (5 : ℕ)) ≤ (N : ℝ) := by norm_num; linarith
    have hr := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0:ℝ) ≤ 1/5)
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by positivity)] at hr
    norm_num at hr; linarith
  have h4 : (10 ^ 12 : ℝ) ≤ (N : ℝ) ^ ((4:ℝ)/5) := by
    have hp := pow_le_pow_left₀ (by positivity) h1 4
    have heq : ((N : ℝ) ^ ((1:ℝ)/5)) ^ (4 : ℕ) = (N : ℝ) ^ ((4:ℝ)/5) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num
    rw [heq] at hp; linarith [show ((10 ^ 3 : ℝ) ^ 4) = 10 ^ 12 by norm_num]
  have h25 : (200 : ℝ) ≤ (N : ℝ) ^ ((4:ℝ)/25) := by
    have hp : (200 : ℝ) ^ (25 : ℕ) ≤ (N : ℝ) ^ (4 : ℕ) := by
      have h1' : (200 : ℝ) ^ 25 ≤ (10 ^ 15 : ℝ) ^ 4 := by norm_num
      exact h1'.trans (pow_le_pow_left₀ (by positivity) hNR 4)
    have hr := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0:ℝ) ≤ 1/25)
    rw [← Real.rpow_natCast _ 25, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)] at hr
    norm_num at hr; exact hr
  exact ⟨h4, h1, h25⟩

set_option maxHeartbeats 600000 in
lemma prime_and_comp_tail {k N : ℕ} {avoid : ℕ → Prop} {δ0 : ℝ}
    (hN : 10 ^ 500 * (k + 1) ^ 8 ≤ N)
    (havoid : ∀ L : ℕ, 2 * k + 2 ≤ L → ((Finset.Icc L (L + 2 * k + 1)).filter avoid).card ≤ k)
    (hδ0 : |δ0| ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-(4:ℝ)/5)) :
    ∃ (p0_s : Finset ℕ) (m : ℕ → ℕ) (L_adj : ℂ → ℂ),
      let h_adj : ArithmeticFunction ℝ := (p0_s.prod muAF) * hTail m
      p0_s.card ≤ 1 ∧
      (∀ p ∈ p0_s, Nat.Prime p ∧ Odd p ∧ (1 / 8 : ℝ) * (N : ℝ) ^ ((4:ℝ)/5) ≤ (p : ℝ) ∧
        (p : ℝ) ≤ (N : ℝ) ^ ((4:ℝ)/5) ∧ p ≤ N / 20) ∧
      (∀ j, Even (m j) ∧ 4 ≤ m j ∧ ¬avoid (m j)) ∧
      ((1 / 8 : ℝ) * (N : ℝ) ^ ((4:ℝ)/5) ≤ (m 0 : ℝ)) ∧
      (∀ j, 2 * m j ≤ m (j + 1)) ∧
      h_adj 1 = 1 ∧
      (∀ n : ℕ, 2 ≤ n → (n : ℝ) < (1 / 8 : ℝ) * (N : ℝ) ^ ((4:ℝ)/5) → h_adj n = 0) ∧
      Summable (fun n : ℕ => |h_adj n| / (n : ℝ) ^ ((1:ℝ)/100)) ∧
      ∑' n : ℕ, |h_adj n| / (n : ℝ) ^ ((1:ℝ)/100) ≤ 1 + 4000 * (N : ℝ) ^ (-(1:ℝ)/125) ∧
      (∀ s : ℂ, 1 / 100 < s.re →
        LSeriesSummable (fun n => (h_adj n : ℂ)) s ∧
        LSeries (fun n => (h_adj n : ℂ)) s = Complex.exp (L_adj s) ∧
        AnalyticAt ℂ (fun z => Complex.exp (L_adj z)) s ∧
        ‖L_adj s‖ ≤ 2048 * (N : ℝ) ^ (-(1:ℝ)/125)) ∧
      Complex.exp (L_adj 1 + (δ0 : ℂ)) = 1 := by
  have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hN500 : 10 ^ 500 ≤ N := le_trans (by
    exact Nat.le_mul_of_pos_right (10 ^ 500) (Nat.one_le_pow 8 (k + 1) (by omega))) hN
  have hN15 : 10 ^ 15 ≤ N := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hN500
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ⟨hN45, hN15', hN425⟩ := rpow_four_fifths_bounds hN15
  have hN125 : (10000 : ℝ) ≤ (N : ℝ) ^ ((1:ℝ)/125) := by
    have hp : (10000 : ℝ) ^ (125 : ℕ) ≤ (N : ℝ) := by
      have h1 : (10000 : ℝ) ^ 125 = (10 : ℝ) ^ 500 := by
        rw [show (10000 : ℝ) = (10 : ℝ) ^ 4 by norm_num, ← pow_mul]
      have h2 : (10 : ℝ) ^ 500 ≤ (N : ℝ) := by exact_mod_cast hN500
      rw [h1]; exact h2
    have hr := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 125)
    rw [← Real.rpow_natCast _ 125, ← Real.rpow_mul (by positivity)] at hr
    norm_num at hr; exact hr
  let N' : ℕ := ⌊((N : ℝ) / 10) ^ ((16:ℝ)/15)⌋₊
  have hN10_ge : (1 : ℝ) ≤ (N : ℝ) / 10 := by
    have : (10 ^ 15 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN15
    linarith
  have hN'_ge_N10 : (N : ℝ) / 10 - 1 ≤ (N' : ℝ) := by
    have hpow : (N : ℝ) / 10 ≤ ((N : ℝ) / 10) ^ ((16:ℝ)/15) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hN10_ge (by norm_num : (1:ℝ) ≤ 16/15)
    linarith [Nat.lt_floor_add_one (((N : ℝ) / 10) ^ ((16:ℝ)/15))]
  have hN'_big : 100000000 * (k + 1) ^ 8 ≤ N' := by
    have hNR : (10 ^ 15 * (k + 1 : ℝ) ^ 8 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))) hN)
    have hR : ((100000000 * (k + 1) ^ 8 : ℕ) : ℝ) ≤ (N' : ℝ) := by
      push_cast; linarith [one_le_pow₀ (show (1 : ℝ) ≤ (k + 1 : ℝ) by linarith) (n := 8)]
    exact_mod_cast hR
  have hN'_le : (N' : ℝ) ^ ((3:ℝ)/4) ≤ (1 / 6 : ℝ) * (N : ℝ) ^ ((4:ℝ)/5) := by
    have hfl : (N' : ℝ) ≤ ((N : ℝ) / 10) ^ ((16:ℝ)/15) := Nat.floor_le (by positivity)
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hfl (by norm_num : (0:ℝ) ≤ 3/4)
    rw [← Real.rpow_mul (by positivity), show (16:ℝ)/15 * (3/4) = 4/5 by norm_num,
      Real.div_rpow hNpos.le (by norm_num)] at h1
    have h10 : (6 : ℝ) ≤ (10 : ℝ) ^ ((4:ℝ)/5) := by
      have hp : (6 : ℝ) ^ (5 : ℕ) ≤ (10 : ℝ) ^ (4 : ℕ) := by norm_num
      have hr := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0:ℝ) ≤ 1/5)
      rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)] at hr
      norm_num at hr; exact hr
    calc (N' : ℝ) ^ ((3:ℝ)/4) ≤ (N : ℝ) ^ ((4:ℝ)/5) / (10 : ℝ) ^ ((4:ℝ)/5) := h1
      _ ≤ (N : ℝ) ^ ((4:ℝ)/5) / 6 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h10
      _ = (1 / 6 : ℝ) * (N : ℝ) ^ ((4:ℝ)/5) := by ring
  have hN'_ge : (1 / 8 : ℝ) * (N : ℝ) ^ ((4:ℝ)/5) ≤ (N' : ℝ) ^ ((3:ℝ)/4) := by
    have hfl : ((N : ℝ) / 10) ^ ((16:ℝ)/15) - 1 ≤ (N' : ℝ) :=
      by linarith [Nat.lt_floor_add_one (((N : ℝ) / 10) ^ ((16:ℝ)/15))]
    have h12 : (N : ℝ) / 12 ≤ (N : ℝ) / 10 - 1 := by
      have : (10 ^ 15 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN15
      linarith
    have hpow : ((N : ℝ) / 12) ^ ((16:ℝ)/15) ≤ ((N : ℝ) / 10) ^ ((16:ℝ)/15) - 1 := by
      have hratio : ((10 : ℝ) / 12) ^ ((16:ℝ)/15) ≤ 10 / 12 := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 10/12)
          (by norm_num : (10:ℝ)/12 ≤ 1) (by norm_num : (1:ℝ) ≤ 16/15)
      have hbig10 : (6 : ℝ) ≤ ((N : ℝ) / 10) ^ ((16:ℝ)/15) := by
        have hp : (10 ^ 14 : ℝ) ≤ (N : ℝ) / 10 := by
          have h15R : (10 ^ 15 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN15
          linarith
        have hmon : (N : ℝ) / 10 ≤ ((N : ℝ) / 10) ^ ((16:ℝ)/15) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hN10_ge (by norm_num : (1:ℝ) ≤ 16/15)
        linarith
      have heq : ((N : ℝ) / 12) ^ ((16:ℝ)/15) = ((10:ℝ)/12) ^ ((16:ℝ)/15) * ((N : ℝ) / 10) ^ ((16:ℝ)/15) := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
      rw [heq]; nlinarith [show (0 : ℝ) ≤ ((N : ℝ) / 10) ^ ((16:ℝ)/15) by positivity]
    have h1 := Real.rpow_le_rpow (by positivity) (hpow.trans hfl) (by norm_num : (0:ℝ) ≤ 3/4)
    rw [← Real.rpow_mul (by positivity), show (16:ℝ)/15 * (3/4) = 4/5 by norm_num,
      Real.div_rpow hNpos.le (by norm_num)] at h1
    have h12_bd : (12 : ℝ) ^ ((4:ℝ)/5) ≤ 8 := by
      have hp : (12 : ℝ) ^ (4 : ℕ) ≤ (8 : ℝ) ^ (5 : ℕ) := by norm_num
      have hr := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0:ℝ) ≤ 1/5)
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast _ 5, ← Real.rpow_mul (by norm_num)] at hr
      norm_num at hr; exact hr
    calc (1 / 8 : ℝ) * (N : ℝ) ^ ((4:ℝ)/5) = (N : ℝ) ^ ((4:ℝ)/5) / 8 := by ring
      _ ≤ (N : ℝ) ^ ((4:ℝ)/5) / (12 : ℝ) ^ ((4:ℝ)/5) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h12_bd
      _ ≤ (N' : ℝ) ^ ((3:ℝ)/4) := h1
  have hN'_neg : -(N' : ℝ) ^ (-(3:ℝ)/4) ≤ -6 * (N : ℝ) ^ (-(4:ℝ)/5) := by
    have hN'p : (0 : ℝ) < N' := by
      have hpos : 0 < N' := lt_of_lt_of_le (Nat.mul_pos (by norm_num) (Nat.pow_pos (by omega))) hN'_big
      exact_mod_cast hpos
    have hinv : (6 : ℝ) * (N : ℝ) ^ (-(4:ℝ)/5) ≤ (N' : ℝ) ^ (-(3:ℝ)/4) := by
      rw [show (-(4:ℝ)/5 : ℝ) = -((4:ℝ)/5) by ring, Real.rpow_neg hNpos.le,
        show (-(3:ℝ)/4 : ℝ) = -((3:ℝ)/4) by ring, Real.rpow_neg hN'p.le,
        ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hex_p : ∃ (p0_s : Finset ℕ),
      p0_s.card ≤ 1 ∧
      (∀ p ∈ p0_s, Nat.Prime p ∧ Odd p ∧ (1 / 8 : ℝ) * (N : ℝ) ^ ((4:ℝ)/5) ≤ (p : ℝ) ∧
        (p : ℝ) ≤ (N : ℝ) ^ ((4:ℝ)/5) ∧ p ≤ N / 20) ∧
      δ0 + (∑ p ∈ p0_s, Real.log (1 - 1 / (p : ℝ))) < 0 ∧
      -(N' : ℝ) ^ (-(3:ℝ)/4) ≤ δ0 + (∑ p ∈ p0_s, Real.log (1 - 1 / (p : ℝ))) := by
    by_cases hneg : δ0 < 0
    · refine ⟨∅, by simp, by simp, by simpa using hneg, ?_⟩
      simp only [Finset.sum_empty, add_zero]
      have := (abs_le.mp hδ0).1; linarith [Real.rpow_pos_of_pos hNpos (-(4:ℝ)/5)]
    · push Not at hneg
      let L0 : ℕ := ⌊(1 / 2 : ℝ) * (N : ℝ) ^ ((4:ℝ)/5)⌋₊
      have hL0_ge : 100 ≤ L0 := by
        have : (100 : ℝ) ≤ (L0 : ℝ) := by
          linarith [Nat.lt_floor_add_one ((1 / 2 : ℝ) * (N : ℝ) ^ ((4:ℝ)/5))]
        exact_mod_cast this
      obtain ⟨p0, hp0_prime, hp0_gt, hp0_le⟩ := Nat.exists_prime_lt_and_le_two_mul L0 (by omega)
      have hp0_lo : (3 / 8 : ℝ) * (N : ℝ) ^ ((4:ℝ)/5) ≤ (p0 : ℝ) := by
        have h1 : (L0 : ℝ) < (p0 : ℝ) := by exact_mod_cast hp0_gt
        linarith [Nat.lt_floor_add_one ((1 / 2 : ℝ) * (N : ℝ) ^ ((4:ℝ)/5))]
      have hp0_hi : (p0 : ℝ) ≤ (N : ℝ) ^ ((4:ℝ)/5) := by
        have h1 : (p0 : ℝ) ≤ 2 * (L0 : ℝ) := by exact_mod_cast hp0_le
        linarith [Nat.floor_le (show 0 ≤ (1 / 2 : ℝ) * (N : ℝ) ^ ((4:ℝ)/5) by positivity)]
      have hp0_N20 : p0 ≤ N / 20 := by
        have h1 : (N : ℝ) ^ ((4:ℝ)/5) ≤ (N : ℝ) / 21 := by
          rw [le_div_iff₀ (by norm_num)]
          have heq : (N : ℝ) = (N : ℝ) ^ ((4:ℝ)/5) * (N : ℝ) ^ ((1:ℝ)/5) := by
            rw [← Real.rpow_add hNpos]; norm_num
          have : (21 : ℝ) ≤ (N : ℝ) ^ ((1:ℝ)/5) := by linarith
          have hmul : (N : ℝ) ^ ((4:ℝ)/5) * 21 ≤ (N : ℝ) ^ ((4:ℝ)/5) * (N : ℝ) ^ ((1:ℝ)/5) :=
            mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hNpos.le _)
          exact hmul.trans_eq heq.symm
        have h2 : (p0 : ℝ) ≤ (N : ℝ) / 21 := hp0_hi.trans h1
        have h3 : p0 * 21 ≤ N := by exact_mod_cast (le_div_iff₀ (by norm_num)).mp h2
        omega
      have hp0_odd : Odd p0 := hp0_prime.odd_of_ne_two (by omega)
      have hp0_pos : (0 : ℝ) < p0 := by exact_mod_cast hp0_prime.pos
      have hp0_2 : (2 : ℝ) ≤ p0 := by exact_mod_cast hp0_prime.two_le
      have h1sub_pos : 0 < 1 - 1 / (p0 : ℝ) := by
        have : 1 / (p0 : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp0_2
        linarith
      have hlog_hi : Real.log (1 - 1 / (p0 : ℝ)) ≤ -(N : ℝ) ^ (-(4:ℝ)/5) := by
        have h1 := Real.log_le_sub_one_of_pos h1sub_pos
        have h2 : (N : ℝ) ^ (-(4:ℝ)/5) ≤ 1 / (p0 : ℝ) := by
          rw [show (-(4:ℝ)/5 : ℝ) = -((4:ℝ)/5) by ring, Real.rpow_neg hNpos.le,
            inv_eq_one_div]
          exact div_le_div_of_nonneg_left (by norm_num) hp0_pos hp0_hi
        linarith
      have hlog_lo : -6 * (N : ℝ) ^ (-(4:ℝ)/5) ≤ Real.log (1 - 1 / (p0 : ℝ)) := by
        have h1 := Real.one_sub_inv_le_log_of_pos h1sub_pos
        have h2 : -(2 / (p0 : ℝ)) ≤ 1 - (1 - 1 / (p0 : ℝ))⁻¹ := by
          have heq : 1 - (1 - 1 / (p0 : ℝ))⁻¹ = -(1 / ((p0 : ℝ) - 1)) := by
            have hp0' : (p0 : ℝ) ≠ 0 := hp0_pos.ne'
            have hd' : (p0 : ℝ) - 1 ≠ 0 := by linarith
            field_simp; ring
          rw [heq]
          have : 1 / ((p0 : ℝ) - 1) ≤ 2 / (p0 : ℝ) := by
            rw [div_le_div_iff₀ (by linarith) hp0_pos]; linarith
          linarith
        have h3 : 2 / (p0 : ℝ) ≤ 6 * (N : ℝ) ^ (-(4:ℝ)/5) := by
          rw [show (-(4:ℝ)/5 : ℝ) = -((4:ℝ)/5) by ring, Real.rpow_neg hNpos.le,
            ← div_eq_mul_inv, div_le_div_iff₀ hp0_pos (by positivity)]
          linarith
        linarith
      refine ⟨{p0}, by simp, fun p hp => by
        rw [Finset.mem_singleton.mp hp]
        exact ⟨hp0_prime, hp0_odd, by linarith, hp0_hi, hp0_N20⟩, ?_, ?_⟩
      · simp only [Finset.sum_singleton]
        have hpos_r : 0 < (N : ℝ) ^ (-(4:ℝ)/5) := Real.rpow_pos_of_pos hNpos _
        linarith [(abs_le.mp hδ0).2]
      · simp only [Finset.sum_singleton]; linarith
  obtain ⟨p0_s, hp0_card, hp0_props, hδ1_neg, hδ1_lb⟩ := hex_p
  set δ1 := δ0 + ∑ p ∈ p0_s, Real.log (1 - 1 / (p : ℝ))
  obtain ⟨m, hm_prop, hm0_ge_N', hdouble, hhas_m⟩ :=
    exists_tail_seq hN'_big havoid hδ1_neg hδ1_lb
  have hm0_ge : (1 / 8 : ℝ) * (N : ℝ) ^ ((4:ℝ)/5) ≤ (m 0 : ℝ) := hN'_ge.trans hm0_ge_N'
  have hm0_4 : 4 ≤ m 0 := (hm_prop 0).2.1
  have hm0_inv5 : (m 0 : ℝ) ^ (-(1:ℝ)/100) ≤ 2 * (N : ℝ) ^ (-(1:ℝ)/125) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hm0_ge (by norm_num : -(1:ℝ)/100 ≤ 0)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hNpos.le] at h1
    have h8 : (1 / 8 : ℝ) ^ (-(1:ℝ)/100) ≤ 2 := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        show -(-(1:ℝ)/100) = (1:ℝ)/100 by ring]
      have hp : (8 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
      have hr := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0:ℝ) ≤ 1/100)
      rw [← Real.rpow_natCast _ 100, ← Real.rpow_mul (by norm_num)] at hr
      norm_num at hr; exact hr
    calc (m 0 : ℝ) ^ (-(1:ℝ)/100) ≤ (1 / 8 : ℝ) ^ (-(1:ℝ)/100) * (N : ℝ) ^ (-(1:ℝ)/125) := by
          convert h1 using 2; norm_num
      _ ≤ 2 * (N : ℝ) ^ (-(1:ℝ)/125) := by gcongr
  have hsmall_u : (N : ℝ) ^ (-(1:ℝ)/125) ≤ 1 / 10000 := by
    rw [show (-(1:ℝ)/125 : ℝ) = -((1:ℝ)/125) by ring, Real.rpow_neg hNpos.le,
      inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  have hm0_small : (m 0 : ℝ) ^ (-(1:ℝ)/100) ≤ 1 / 2 := by linarith
  have ⟨hH_s, hH_1⟩ := H_tail_props hm0_4 hdouble hm0_small
  let L_adj : ℂ → ℂ := fun s =>
    (∑ p ∈ p0_s, Complex.log (1 - (p : ℂ) ^ (-s))) +
    (∑' j : ℕ, -Complex.log (1 - (m j : ℂ) ^ (-s)))
  have h_prod_L : ∀ s : ℂ, 1 / 100 < s.re →
      LSeriesSummable (fun n => ((p0_s.prod muAF) n : ℂ)) s ∧
      LSeries (fun n => ((p0_s.prod muAF) n : ℂ)) s = ∏ p ∈ p0_s, (1 - (p : ℂ) ^ (-s)) := by
    intro s hs
    have hbase : ∀ (S : Finset ℕ), (∀ p ∈ S, 2 ≤ p) →
        LSeriesSummable (fun n => ((S.prod muAF) n : ℂ)) s ∧
        LSeries (fun n => ((S.prod muAF) n : ℂ)) s = ∏ p ∈ S, (1 - (p : ℂ) ^ (-s)) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty =>
        have hsupp : ∀ n : ℕ, n ∉ ({1} : Finset ℕ) →
            LSeries.term (fun n => (((∅ : Finset ℕ).prod muAF) n : ℂ)) s n = 0 := fun n hn => by
          simp only [Finset.mem_singleton] at hn
          by_cases hn0 : n = 0
          · subst hn0; simp [LSeries.term]
          · rw [LSeries.term_of_ne_zero hn0]; change ((1 : ArithmeticFunction ℝ) n : ℂ) / _ = 0
            rw [ArithmeticFunction.one_apply_ne hn]; simp
        refine ⟨summable_of_ne_finset_zero hsupp, (tsum_eq_sum hsupp).trans ?_⟩
        simp [Finset.prod_empty]
      | @insert a S ha ih =>
        have ⟨hs1, hl1⟩ := LSeries_muAF (hS a (Finset.mem_insert_self a S)) s
        have ⟨hs2, hl2⟩ := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
        have hconv : LSeries.convolution (fun n => (muAF a n : ℂ))
            (fun n => ((S.prod muAF) n : ℂ)) = (fun n => (((insert a S).prod muAF) n : ℂ)) := by
          ext n; rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply, LSeries.convolution_def]
          push_cast; rfl
        exact ⟨by rw [← hconv]; exact hs1.convolution hs2,
          by rw [← hconv, LSeries_convolution' hs1 hs2, hl1, hl2, Finset.prod_insert ha]⟩
    exact hbase p0_s fun p hp => (hp0_props p hp).1.two_le
  have hht_sum := hTail_summable_and_bound le_rfl hm0_4 hdouble (by simpa [neg_div] using hm0_small)
  have hp0_norm : ∀ s : ℂ, 1 / 100 < s.re → ∀ p ∈ p0_s,
      ‖(p : ℂ) ^ (-s)‖ ≤ 2 * (N : ℝ) ^ (-(1:ℝ)/125) := fun s hs p hp => by
    have hp_ge := (hp0_props p hp).2.2.1
    have hp_pos : 0 < p := (hp0_props p hp).1.pos
    rw [Complex.norm_natCast_cpow_of_pos hp_pos]
    have h1 : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1:ℝ)/100) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp0_props p hp |>.1.one_lt.le) (by linarith)
    have h2 : (p : ℝ) ^ (-(1:ℝ)/100) ≤ ((1/8 : ℝ) * (N : ℝ) ^ ((4:ℝ)/5)) ^ (-(1:ℝ)/100) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hp_ge (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hNpos.le] at h2
    have h8 : (1 / 8 : ℝ) ^ (-(1:ℝ)/100) ≤ 2 := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        show -(-(1:ℝ)/100) = (1:ℝ)/100 by ring]
      have hp' : (8 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
      have hr := Real.rpow_le_rpow (by positivity) hp' (by norm_num : (0:ℝ) ≤ 1/100)
      rw [← Real.rpow_natCast _ 100, ← Real.rpow_mul (by norm_num)] at hr
      norm_num at hr; exact hr
    calc (p : ℝ) ^ (-s.re) ≤ (1/8 : ℝ) ^ (-(1:ℝ)/100) * (N : ℝ) ^ (-(1:ℝ)/125) := by
          refine h1.trans (h2.trans_eq ?_); congr 2; norm_num
      _ ≤ 2 * (N : ℝ) ^ (-(1:ℝ)/125) := by gcongr
  have hp0_L1 : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, |(p0_s.prod muAF) n| / (n : ℝ) ^ ((1:ℝ)/100) ≤
      1 + 2 * (N : ℝ) ^ (-(1:ℝ)/125) := fun M => by
    by_cases he : p0_s = ∅
    · rw [he, Finset.prod_empty]
      by_cases hM : 1 ≤ M
      · have hmem : 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
        rw [Finset.sum_eq_single 1 (fun n _ hn => by
          change |(1 : ArithmeticFunction ℝ) n| / _ = 0
          rw [ArithmeticFunction.one_apply_ne hn]; simp) (fun h => absurd hmem h)]
        change |(1 : ArithmeticFunction ℝ) 1| / _ ≤ _; simp; positivity
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    · have hcard1 : p0_s.card = 1 := by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he); omega
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
      rw [hp_eq, Finset.prod_singleton]
      have hp_mem : p ∈ p0_s := by rw [hp_eq]; simp
      have hp_ge := (hp0_props p hp_mem).2.2.1
      have hp2 : 2 ≤ p := (hp0_props p hp_mem).1.two_le
      have hterm_le : ∑ n ∈ Finset.Icc 1 M, |muAF p n| / (n : ℝ) ^ ((1:ℝ)/100) ≤ 1 + (p : ℝ) ^ (-(1:ℝ)/100) := by
        have hsub : ∀ n ∈ Finset.Icc 1 M, n ≠ 1 → n ≠ p → |muAF p n| / (n : ℝ) ^ ((1:ℝ)/100) = 0 :=
          fun n hn h1 h2 => by
            have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
            rw [muAF_apply p n hn0, ite_eq_right h1, ite_eq_right h2]; simp
        have hle_pair : ∑ n ∈ Finset.Icc 1 M, |muAF p n| / (n : ℝ) ^ ((1:ℝ)/100) ≤
            ∑ n ∈ ({1, p} : Finset ℕ), |muAF p n| / (n : ℝ) ^ ((1:ℝ)/100) := by
          calc _ = ∑ n ∈ (Finset.Icc 1 M).filter (fun n => n ∈ ({1, p} : Finset ℕ)),
                  |muAF p n| / (n : ℝ) ^ ((1:ℝ)/100) := by
                rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n hn => ?_
                by_cases hm' : n ∈ ({1, p} : Finset ℕ)
                · rw [ite_eq_left hm']
                · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm'
                  rw [ite_eq_right (by simp [hm']), hsub n hn hm'.1 hm'.2]
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
                (fun n hn => (Finset.mem_filter.mp hn).2) (fun _ _ _ => by positivity)
        refine hle_pair.trans_eq ?_
        rw [Finset.sum_pair (by omega : 1 ≠ p), muAF_apply p 1 one_ne_zero, muAF_apply p p (by omega),
          ite_eq_left rfl, ite_eq_right (by omega : p ≠ 1), ite_eq_left rfl]
        simp [one_div]
        rw [show (-(1:ℝ)/100 : ℝ) = -((1:ℝ)/100) by ring, Real.rpow_neg (Nat.cast_nonneg p)]; norm_num
      have hpinv : (p : ℝ) ^ (-(1:ℝ)/100) ≤ 2 * (N : ℝ) ^ (-(1:ℝ)/125) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hp_ge (by norm_num : -(1:ℝ)/100 ≤ 0)
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hNpos.le] at h1
        have h8 : (1 / 8 : ℝ) ^ (-(1:ℝ)/100) ≤ 2 := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
            show -(-(1:ℝ)/100) = (1:ℝ)/100 by ring]
          have hp' : (8 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
          have hr := Real.rpow_le_rpow (by positivity) hp' (by norm_num : (0:ℝ) ≤ 1/100)
          rw [← Real.rpow_natCast _ 100, ← Real.rpow_mul (by norm_num)] at hr
          norm_num at hr; exact hr
        calc (p : ℝ) ^ (-(1:ℝ)/100) ≤ (1/8 : ℝ) ^ (-(1:ℝ)/100) * (N : ℝ) ^ (-(1:ℝ)/125) := by
              convert h1 using 2; norm_num
          _ ≤ 2 * (N : ℝ) ^ (-(1:ℝ)/125) := by gcongr
      linarith
  let h_adj : ArithmeticFunction ℝ := (p0_s.prod muAF) * hTail m
  have hL1_part : ∀ M : ℕ, ∑ n ∈ Finset.range M, |h_adj n| / (n : ℝ) ^ ((1:ℝ)/100) ≤
      1 + 4000 * (N : ℝ) ^ (-(1:ℝ)/125) := fun M => by
    cases M with
    | zero => simp; positivity
    | succ M =>
      have hs : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hs, Finset.sum_insert (by simp), show h_adj 0 = 0 from h_adj.map_zero, abs_zero, zero_div, zero_add]
      have hconv_bd : ∑ n ∈ Finset.Icc 1 M, |h_adj n| / (n : ℝ) ^ ((1:ℝ)/100) ≤
          (∑ x ∈ Finset.Icc 1 M, |(p0_s.prod muAF) x| / (x : ℝ) ^ ((1:ℝ)/100)) *
          (∑ y ∈ Finset.Icc 1 M, hTail m y / (y : ℝ) ^ ((1:ℝ)/100)) := by
        have htri : ∑ n ∈ Finset.Icc 1 M, |h_adj n| / (n : ℝ) ^ ((1:ℝ)/100) ≤
            ∑ x ∈ (Finset.Icc 1 M).sigma Nat.divisorsAntidiagonal,
              (|(p0_s.prod muAF) x.2.1| / (x.2.1 : ℝ) ^ ((1:ℝ)/100)) *
              (hTail m x.2.2 / (x.2.2 : ℝ) ^ ((1:ℝ)/100)) := by
          rw [Finset.sum_sigma]
          refine Finset.sum_le_sum fun n _ => ?_
          change |∑ p ∈ n.divisorsAntidiagonal, (p0_s.prod muAF) p.1 * hTail m p.2| / _ ≤ _
          refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
          rw [Finset.sum_div]; refine Finset.sum_le_sum fun p hp => ?_
          rw [abs_mul, abs_of_nonneg (hTail_nonneg m p.2), ← (Nat.mem_divisorsAntidiagonal.mp hp).1,
            Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          ring_nf; exact le_rfl
        refine htri.trans ?_
        calc _ = ∑ y ∈ ((Finset.Icc 1 M).sigma Nat.divisorsAntidiagonal).image (fun x => x.2),
                (|(p0_s.prod muAF) y.1| / (y.1 : ℝ) ^ ((1:ℝ)/100)) *
                (hTail m y.2 / (y.2 : ℝ) ^ ((1:ℝ)/100)) := by
              rw [Finset.sum_image]
              intro ⟨n1, p1, q1⟩ h1 ⟨n2, p2, q2⟩ h2 heq
              dsimp only at heq
              have hp : p1 = p2 := congrArg Prod.fst heq
              have hq : q1 = q2 := congrArg Prod.snd heq
              subst hp; subst hq
              have hn : n1 = n2 := by
                have h1d := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h1).2).1
                have h2d := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h2).2).1
                exact h1d.symm.trans h2d
              cases hn; rfl
          _ ≤ ∑ y ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M),
                (|(p0_s.prod muAF) y.1| / (y.1 : ℝ) ^ ((1:ℝ)/100)) *
                (hTail m y.2 / (y.2 : ℝ) ^ ((1:ℝ)/100)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun _ _ _ =>
                mul_nonneg (by positivity) (div_nonneg (hTail_nonneg m _) (by positivity)))
              rcases Finset.mem_image.mp hy with ⟨⟨n, p1, p2⟩, hx, rfl⟩
              have ⟨hn, hd⟩ := Finset.mem_sigma.mp hx
              have ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hd
              have hp1 : 0 < p1 := Nat.pos_of_ne_zero fun h0 => hne (by rw [← hmul, h0, zero_mul])
              have hp2 : 0 < p2 := Nat.pos_of_ne_zero fun h0 => hne (by rw [← hmul, h0, mul_zero])
              exact Finset.mem_product.mpr
                ⟨Finset.mem_Icc.mpr ⟨hp1, le_trans (Nat.le_mul_of_pos_right p1 hp2) (hmul.symm ▸ (Finset.mem_Icc.mp hn).2)⟩,
                 Finset.mem_Icc.mpr ⟨hp2, le_trans (Nat.le_mul_of_pos_left p2 hp1) (hmul.symm ▸ (Finset.mem_Icc.mp hn).2)⟩⟩
          _ = _ := by
              rw [Finset.sum_product, Finset.sum_mul]
              exact Finset.sum_congr rfl fun x _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
      have htail_bd : ∑ y ∈ Finset.Icc 1 M, hTail m y / (y : ℝ) ^ ((1:ℝ)/100) ≤
          1 + 2048 * (N : ℝ) ^ (-(1:ℝ)/125) := by
        have h1 := (hht_sum.1.sum_le_tsum (Finset.Icc 1 M) fun y _ =>
          div_nonneg (hTail_nonneg m y) (by positivity)).trans hht_sum.2
        have h2 : 512 * (m 0 : ℝ) ^ (-(1:ℝ)/100) ≤ 1024 * (N : ℝ) ^ (-(1:ℝ)/125) := by linarith
        have h3 : Real.exp (1024 * (N : ℝ) ^ (-(1:ℝ)/125)) ≤ 1 + 2048 * (N : ℝ) ^ (-(1:ℝ)/125) := by
          have hx_nn : 0 ≤ 1024 * (N : ℝ) ^ (-(1:ℝ)/125) := by positivity
          have hx_le : 1024 * (N : ℝ) ^ (-(1:ℝ)/125) ≤ 1 := by linarith
          have hb := Real.exp_bound (x := 1024 * (N : ℝ) ^ (-(1:ℝ)/125)) (n := 1)
            (by rw [abs_of_nonneg hx_nn]; exact hx_le) (by norm_num)
          simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
            pow_one, Nat.factorial_one, mul_one] at hb
          rw [abs_of_nonneg hx_nn] at hb
          have hab := (abs_le.mp hb).2
          norm_num at hab; linarith
        have heq_m : (-(1:ℝ)/100 : ℝ) = -(1/100) := by ring
        rw [← heq_m] at h1
        exact h1.trans ((Real.exp_le_exp.mpr h2).trans h3)
      have hmul := mul_le_mul (hp0_L1 M) htail_bd
        (Finset.sum_nonneg fun _ _ => div_nonneg (hTail_nonneg m _) (by positivity)) (by positivity)
      exact hconv_bd.trans (hmul.trans (by nlinarith [show (0:ℝ) ≤ (N : ℝ) ^ (-(1:ℝ)/125) by positivity]))
  have hL1_sum : Summable (fun n : ℕ => |h_adj n| / (n : ℝ) ^ ((1:ℝ)/100)) :=
    summable_of_sum_range_le (fun _ => by positivity) hL1_part
  refine ⟨p0_s, m, L_adj, hp0_card, hp0_props, hm_prop, hm0_ge, hdouble, ?_, ?_,
    hL1_sum, hL1_sum.tsum_le_of_sum_range_le hL1_part, ?_, ?_⟩
  · change ((p0_s.prod muAF) * hTail m) 1 = 1
    have h1_p : (p0_s.prod muAF) 1 = 1 := by
      have haux : ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) → (T.prod muAF) 1 = 1 := fun T => by
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert a S ha ih =>
          intro hT
          have ha2 : 2 ≤ a := (hT a (Finset.mem_insert_self a S)).two_le
          rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one,
            Finset.sum_singleton, muAF_apply a 1 one_ne_zero, ite_eq_left rfl, one_mul]
          exact ih fun p hp => hT p (Finset.mem_insert_of_mem hp)
      exact haux p0_s fun p hp => (hp0_props p hp).1
    have hm_mono : ∀ j, m j < m (j + 1) := fun j => by
      have := (hm_prop j).2.1; have := hdouble j; omega
    have h1_t : hTail m 1 = 1 := by
      rw [hTail_eq_one_or_zero_of_lt hm_mono (by omega) (by omega : 1 < m 0)]; simp
    rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one, Finset.sum_singleton, h1_p, h1_t, one_mul]
  · intro n hn2 hlt
    change ((p0_s.prod muAF) * hTail m) n = 0
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    have ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hp1 : 0 < p.1 := Nat.pos_of_ne_zero fun h0 => hne (by rw [← hmul, h0, zero_mul])
    have hp2 : 0 < p.2 := Nat.pos_of_ne_zero fun h0 => hne (by rw [← hmul, h0, mul_zero])
    have hle1 : (p.1 : ℝ) < (1/8 : ℝ) * (N : ℝ) ^ ((4:ℝ)/5) :=
      lt_of_le_of_lt (by exact_mod_cast (Nat.le_mul_of_pos_right p.1 hp2 |>.trans_eq hmul)) hlt
    have hle2 : (p.2 : ℝ) < (1/8 : ℝ) * (N : ℝ) ^ ((4:ℝ)/5) :=
      lt_of_le_of_lt (by exact_mod_cast (Nat.le_mul_of_pos_left p.2 hp1 |>.trans_eq hmul)) hlt
    by_cases h1 : p.1 = 1
    · have hp2_eq : p.2 = n := by rw [h1, one_mul] at hmul; exact hmul
      have hm_mono : ∀ j, m j < m (j + 1) := fun j => by
        have := (hm_prop j).2.1; have := hdouble j; omega
      rw [hp2_eq, hTail_eq_one_or_zero_of_lt hm_mono (by omega) (by
        have : (n : ℝ) < (m 0 : ℝ) := lt_of_lt_of_le hlt hm0_ge; exact_mod_cast this),
        ite_eq_right (by omega), mul_zero]
    · have hzero_p : (p0_s.prod muAF) p.1 = 0 := by
        by_cases he : p0_s = ∅
        · rw [he, Finset.prod_empty]; change (1 : ArithmeticFunction ℝ) p.1 = 0
          exact ArithmeticFunction.one_apply_ne h1
        · have hcard1 : p0_s.card = 1 := by
            have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he); omega
          obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard1
          have ha_mem : a ∈ p0_s := by rw [ha_eq]; simp
          rw [ha_eq, Finset.prod_singleton, muAF_apply a p.1 (by omega), ite_eq_right h1,
            ite_eq_right (by
              have ha_ge := (hp0_props a ha_mem).2.2.1
              intro heq; subst heq; linarith)]
      rw [hzero_p, zero_mul]
  · intro s hs
    have ⟨hs1, hl1⟩ := h_prod_L s hs
    have ⟨hs2, hl2, han2, _, hln2⟩ := hH_s s hs
    have hconv : LSeries.convolution (fun n => ((p0_s.prod muAF) n : ℂ)) (fun n => (hTail m n : ℂ)) =
        (fun n => (h_adj n : ℂ)) := by
      ext n
      rw [LSeries.convolution_def, show h_adj n = ((p0_s.prod muAF) * hTail m) n from rfl,
        ArithmeticFunction.mul_apply]
      push_cast; rfl
    have hexp_eq : ∀ z : ℂ, 1 / 100 < z.re →
        Complex.exp (L_adj z) = (∏ p ∈ p0_s, (1 - (p : ℂ) ^ (-z))) * H_tail m z := fun z hz => by
      dsimp only [L_adj]; rw [Complex.exp_add, Complex.exp_sum]
      congr 1
      · refine Finset.prod_congr rfl fun p hp => Complex.exp_log ?_
        have hnm : ‖(p : ℂ) ^ (-z)‖ ≤ 1 / 2 :=
          (hp0_norm z hz p hp).trans (by
            have hsu : (N : ℝ) ^ (-(1:ℝ)/125) ≤ 1 / 10000 := by
              convert hsmall_u using 2
            linarith)
        intro h0; rw [sub_eq_zero] at h0; rw [← h0, norm_one] at hnm; linarith
      · unfold H_tail; rw [tsum_neg]
    have han_p : AnalyticAt ℂ (fun z : ℂ => ∏ p ∈ p0_s, (1 - (p : ℂ) ^ (-z))) s := by
      have hd : DifferentiableOn ℂ (fun z : ℂ => ∏ p ∈ p0_s, (1 - (p : ℂ) ^ (-z))) Set.univ := fun z _ => by
        refine DifferentiableAt.differentiableWithinAt ?_
        by_cases he : p0_s = ∅
        · simp [he]
        · have hcard1 : p0_s.card = 1 := by
            have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he); omega
          obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
          have hp_mem : p ∈ p0_s := by rw [hp_eq]; simp
          simp only [hp_eq, Finset.prod_singleton]
          exact (differentiableAt_const 1).sub ((differentiableAt_const _).cpow differentiableAt_id.neg
            (Or.inl (by simp; exact_mod_cast (hp0_props p hp_mem).1.pos)))
      exact hd.analyticOnNhd isOpen_univ s (Set.mem_univ s)
    have han_all : AnalyticAt ℂ (fun z => Complex.exp (L_adj z)) s :=
      (han_p.mul han2).congr (by
        filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds hs)] with z hz
        exact (hexp_eq z hz).symm)
    have hnorm_p : ‖∑ p ∈ p0_s, Complex.log (1 - (p : ℂ) ^ (-s))‖ ≤ 4 * (N : ℝ) ^ (-(1:ℝ)/125) := by
      calc _ ≤ ∑ p ∈ p0_s, ‖Complex.log (1 - (p : ℂ) ^ (-s))‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ p0_s, 4 * (N : ℝ) ^ (-(1:ℝ)/125) := Finset.sum_le_sum fun p hp => by
            have hnm := hp0_norm s hs p hp
            exact (norm_log_one_sub_le_two_mul (hnm.trans (by linarith))).trans (by linarith)
        _ = (p0_s.card : ℝ) * (4 * (N : ℝ) ^ (-(1:ℝ)/125)) := by simp
        _ ≤ 1 * (4 * (N : ℝ) ^ (-(1:ℝ)/125)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hp0_card) (by positivity)
        _ = 4 * (N : ℝ) ^ (-(1:ℝ)/125) := one_mul _
    refine ⟨by rw [← hconv]; exact hs1.convolution hs2,
      by rw [← hconv, LSeries_convolution' hs1 hs2, hl1, ← hl2, hexp_eq s hs],
      han_all, (norm_add_le _ _).trans (by
        have hnn : (0 : ℝ) ≤ (N : ℝ) ^ (-(1:ℝ)/125) := by positivity
        linarith)⟩
  · have hsum_eq : ∑' j : ℕ, -Real.log (1 - 1 / (m j : ℝ)) = -δ1 := hhas_m.tsum_eq
    have hcongr_p : ∀ p ∈ p0_s, Complex.log (1 - (p : ℂ) ^ (-(1 : ℂ))) =
        (Real.log (1 - 1 / (p : ℝ)) : ℂ) := fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp0_props p hp).1.two_le
      have hpos : 0 < 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
        linarith
      rw [Complex.cpow_neg_one, ← Complex.ofReal_natCast, ← one_div,
        show (1 : ℂ) - 1 / ((p : ℝ) : ℂ) = ((1 - 1 / (p : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log hpos.le]
    have hcongr_m : ∀ j : ℕ, -Complex.log (1 - (m j : ℂ) ^ (-(1 : ℂ))) =
        ((-Real.log (1 - 1 / (m j : ℝ)) : ℝ) : ℂ) := fun j => by
      have hm4 : (4 : ℝ) ≤ m j := by exact_mod_cast (by
        induction j with | zero => exact hm0_4 | succ j ih => have := hdouble j; omega : 4 ≤ m j)
      have hpos : 0 < 1 - 1 / (m j : ℝ) := by
        have : 1 / (m j : ℝ) ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm4
        linarith
      rw [Complex.cpow_neg_one, ← Complex.ofReal_natCast, ← one_div,
        show (1 : ℂ) - 1 / ((m j : ℝ) : ℂ) = ((1 - 1 / (m j : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log hpos.le, Complex.ofReal_neg]
    dsimp only [L_adj]
    rw [Finset.sum_congr rfl hcongr_p, tsum_congr hcongr_m, ← Complex.ofReal_sum,
      ← Complex.ofReal_tsum, hsum_eq, ← Complex.ofReal_add, ← Complex.ofReal_add]
    have hz : (∑ p ∈ p0_s, Real.log (1 - 1 / (p : ℝ))) + -δ1 + δ0 = 0 := by dsimp only [δ1]; ring
    rw [hz, Complex.ofReal_zero, Complex.exp_zero]

end BH04
end
