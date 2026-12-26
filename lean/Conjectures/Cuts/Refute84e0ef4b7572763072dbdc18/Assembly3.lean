import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Assembly2A
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHBlock3

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

set_option maxHeartbeats 1200000 in
/-- Floor-sum error bound for the squarefree part `hSqf` given `GoodOmegaProps` (`Bh04`, `θ = 1/100`). -/
lemma blk_sqf_floor_err (hRH : RiemannHypothesis) {K k : ℕ} {δ B1_prev : ℝ}
    {ω : BlkIdx K → Bool}
    (hK_exp : Real.exp 20000 ≤ (K : ℝ))
    (ht : BlkThresholds K k δ B1_prev)
    (hg : GoodOmegaProps K k δ ω)
    {z : ℝ} (hz : 1 ≤ z) :
    |(∑ m ∈ Finset.Icc 1 ⌊z⌋₊, hSqf (mBlk K) (sgnBlk K) ω m * (⌊z / (m : ℝ)⌋₊ : ℝ)) -
        z * (∏ e : BlkIdx K, (1 + (if ω e then sgnBlk K e else 0) / (mBlk K e : ℝ))) -
        ((⌊z⌋₊ : ℝ) - z)| ≤
      (2 * (1 / 4 : ℝ) ^ D0Blk K k + 2 / Real.sqrt (Real.log ((K ^ 2 : ℕ) : ℝ)) +
        (8 / 9 : ℝ) * etaScaleBlk k + 4 * ((K ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/2)) *
        z ^ ((1:ℝ)/100) := by
  have hb := aBox_bounds hK_exp
  have hqb := q_bounds hRH hK_exp ht.hkp_L
  have hbb := blk_basic_bounds hK_exp
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  set M : ℝ := (MBlk K k : ℝ)
  set D0 : ℕ := D0Blk K k
  have hN_pos : 0 < N := hb.hN_pos
  have hN_ge1 : 1 ≤ N := hb.hN_ge1
  have hL_ge : 40000 ≤ L := hb.hlogN
  have hL_pos : 0 < L := by linarith
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
  have hhk : 10 ^ 100 * kp ^ 52 ≤ L ^ 3 := hk_big_of_log_ge ht.hlog
  have hkp_L := ht.hkp_L
  have hM_le := ht.hM_le
  have hD0_tail := ht.hD0_tail
  have hcard_ω := hg.hcard_ω
  have hgood5 := hg.hgood5
  have hgood6 := hg.hgood6
  have h6M_le : 6 * M ≤ (1 / 4 : ℝ) * N ^ ((1:ℝ)/50) := by
    have h24 : 24 * kp ≤ L := by
      by_contra hc; push Not at hc
      have : L ^ 3 < (24 * kp) ^ 3 := pow_lt_pow_left₀ hc hL_pos.le (by norm_num)
      have : (24 * kp) ^ 3 ≤ (24 : ℝ) ^ 3 * kp ^ 52 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hkp1 (by norm_num)) (by norm_num)
      have h24le : (24 : ℝ) ^ 3 * kp ^ 52 ≤ (10 : ℝ) ^ 100 * kp ^ 52 :=
        mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by linarith) 52)
      linarith
    calc 6 * M ≤ 6 * (kp * N ^ ((1:ℝ)/50) / L) := by gcongr
      _ = (6 * kp / L) * N ^ ((1:ℝ)/50) := by ring
      _ ≤ (1 / 4 : ℝ) * N ^ ((1:ℝ)/50) :=
        mul_le_mul_of_nonneg_right ((div_le_div_iff₀ hL_pos (by norm_num)).mpr (by linarith)) (Real.rpow_nonneg hN_pos.le _)
  have hsum_q_le : ∑ e : BlkIdx K, qBlk K k e ≤ 3 * M := hqb.hsum_all
  have hm_ge2 : ∀ e : BlkIdx K, 2 ≤ mBlk K e := fun e => by
    have : (2 : ℝ) ≤ (mBlk K e : ℝ) := (by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)] : (2:ℝ) ≤ N).trans (hbb.1 e).1
    exact_mod_cast this
  have hz0 : 0 ≤ z := by linarith
  have hz100 : 1 ≤ z ^ ((1:ℝ)/100) := Real.one_le_rpow hz (by norm_num)
  rw [hSqf_sum_floor_sub_eq hm_ge2 (sgnBlk K) (qBlk K k) ω hz0]
  have hB00 : B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω 0 0 z = (⌊z⌋₊ : ℝ) - z := by
    simp [B_lr, R_EJ, elemSymR]
  set C := Fintype.card (BlkIdx K)
  have hsplit : (∑ l ∈ Finset.range (C + 1), ∑ r ∈ Finset.range (C + 1 - l), B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z) -
      ((⌊z⌋₊ : ℝ) - z) =
      (∑ l ∈ Finset.range (C + 1), ∑ r ∈ Finset.range (C + 1 - l),
        if D0 ≤ l + r then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z else 0) +
      (∑ r ∈ Finset.Ico 1 D0, if r < C + 1 then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω 0 r z else 0) +
      (∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l),
        if l + r < C + 1 then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z else 0) := by
    have hD0_pos : 1 ≤ D0 := by linarith [ht.hD0_ge_k]
    have hite : ∀ l ∈ Finset.range (C + 1), ∀ r ∈ Finset.range (C + 1 - l),
        B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z =
          (if D0 ≤ l + r then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z else 0) +
          (if l = 0 ∧ r = 0 then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z else 0) +
          (if l = 0 ∧ 1 ≤ r ∧ r < D0 then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z else 0) +
          (if 1 ≤ l ∧ l + r < D0 then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z else 0) := fun l _ r _ => by
      by_cases hD : D0 ≤ l + r
      · simp [hD, show ¬(l = 0 ∧ r = 0) by omega, show ¬(l = 0 ∧ 1 ≤ r ∧ r < D0) by omega, show ¬(1 ≤ l ∧ l + r < D0) by omega]
      · by_cases hl0 : l = 0
        · subst hl0
          by_cases hr0 : r = 0
          · subst hr0; simp [show ¬ D0 ≤ 0 by omega]
          · simp [hr0, show 1 ≤ r ∧ r < D0 by omega]
        · simp [hD, hl0, show 1 ≤ l ∧ l + r < D0 by omega]
    have hrew := Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun r hr => hite l hl r hr
    simp_rw [Finset.sum_add_distrib] at hrew
    have h00_s : (∑ l ∈ Finset.range (C + 1), ∑ r ∈ Finset.range (C + 1 - l),
        if l = 0 ∧ r = 0 then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z else 0) = (⌊z⌋₊ : ℝ) - z := by
      rw [Finset.sum_eq_single 0 (fun l _ hl => Finset.sum_eq_zero fun r _ => by simp [hl]) (by simp)]
      rw [Finset.sum_eq_single 0 (fun r _ hr => by simp [hr]) (by simp)]; simp [hB00]
    have h0r_s : (∑ l ∈ Finset.range (C + 1), ∑ r ∈ Finset.range (C + 1 - l),
        if l = 0 ∧ 1 ≤ r ∧ r < D0 then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z else 0) =
        ∑ r ∈ Finset.Ico 1 D0, if r < C + 1 then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω 0 r z else 0 := by
      rw [Finset.sum_eq_single 0 (fun l _ hl => Finset.sum_eq_zero fun r _ => by simp [hl]) (by simp)]
      symm
      calc _ = ∑ r ∈ (Finset.Ico 1 D0).filter (fun r => r < C + 1), B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω 0 r z := by rw [Finset.sum_filter]
        _ = ∑ r ∈ (Finset.range (C + 1)).filter (fun r => 1 ≤ r ∧ r < D0), B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω 0 r z := by
            congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]; omega
        _ = _ := by rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ => by simp
    have hlr_s : (∑ l ∈ Finset.range (C + 1), ∑ r ∈ Finset.range (C + 1 - l),
        if 1 ≤ l ∧ l + r < D0 then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z else 0) =
        ∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l),
          if l + r < C + 1 then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z else 0 := by
      trans ∑ l ∈ (Finset.range (C + 1)).filter (fun l => 1 ≤ l ∧ l < D0),
          ∑ r ∈ (Finset.range (C + 1 - l)).filter (fun r => l + r < D0), B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z
      · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hcond : 1 ≤ l ∧ l < D0
        · rw [ite_eq_left hcond, Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ => by by_cases hr : l + r < D0 <;> simp [hcond.1, hr]
        · rw [ite_eq_right hcond]; exact Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (by omega)]
      · symm
        trans ∑ l ∈ (Finset.Ico 1 D0).filter (fun l => l < C + 1),
            ∑ r ∈ (Finset.range (D0 - l)).filter (fun r => l + r < C + 1), B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z
        · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hlc : l < C + 1
          · rw [ite_eq_left hlc, Finset.sum_filter]
          · rw [ite_eq_right hlc]; exact Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (by omega)]
        · congr 1
          · ext l; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]; omega
          · funext l; congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    linarith [hrew, h00_s, h0r_s, hlr_s]
  have hT1 : |∑ l ∈ Finset.range (C + 1), ∑ r ∈ Finset.range (C + 1 - l),
      if D0 ≤ l + r then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z else 0| ≤
      2 * (1 / 4 : ℝ) ^ D0 * z ^ ((1:ℝ)/100) := by
    have := B_lr_tail_bound hN_ge1 (fun e => (hbb.1 e).1) hbb.2.1 hqb.hq01 (by positivity) hcard_ω hqb.hsum_all hD0_tail hz0
    linarith
  have hT2 : |∑ r ∈ Finset.Ico 1 D0, if r < C + 1 then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω 0 r z else 0| ≤
      (2 / Real.sqrt L) * z ^ ((1:ℝ)/100) := by
    have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have hinv_half : 1 / Real.sqrt L ≤ 1 / 2 := by
      rw [one_div_le_one_div hsqrtL_pos (by norm_num)]
      exact (Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)).symm.le.trans (Real.sqrt_le_sqrt (by linarith))
    calc _ ≤ ∑ r ∈ Finset.Ico 1 D0, z ^ ((1:ℝ)/100) * (1 / Real.sqrt L) ^ r := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
          split_ifs
          · have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
            have hB0r : B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω 0 r z =
                R_EJ (mBlk K) (sgnBlk K) (qBlk K k) ∅ r z := by simp [B_lr]
            rw [hB0r]
            exact (R_EJ_blk_bound hRH hK_exp hhk (by simp) hr1 hz0).trans_eq (by
              congr 1; rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hL_pos.le,
                ← Real.rpow_natCast _ r, ← Real.rpow_mul hL_pos.le]; congr 1; ring)
          · simp; positivity
      _ = z ^ ((1:ℝ)/100) * ∑ r ∈ Finset.Ico 1 D0, (1 / Real.sqrt L) ^ r := (Finset.mul_sum _ _ _).symm
      _ ≤ z ^ ((1:ℝ)/100) * (2 * (1 / Real.sqrt L)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          by_cases hD : D0 ≤ 1
          · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
          · have hsub : Finset.Ico 1 D0 = (Finset.range (D0 - 1)).image (fun i => i + 1) := by
              ext r; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
              constructor
              · intro ⟨h1, h2⟩; exact ⟨r - 1, by omega, by omega⟩
              · rintro ⟨i, hi, rfl⟩; omega
            rw [hsub, Finset.sum_image (fun _ _ _ _ h => by omega)]
            simp_rw [pow_succ, ← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (geom_sum_tail_le (by positivity) hinv_half (D0 - 1)) (by positivity)
      _ = (2 / Real.sqrt L) * z ^ ((1:ℝ)/100) := by ring
  have hT3 : |∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l),
      if l + r < C + 1 then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z else 0| ≤
      ((8 / 9 : ℝ) * etaScaleBlk k + 4 * N ^ (-(1:ℝ)/2)) * z ^ ((1:ℝ)/100) := by
    let cLin : ℕ → ℕ → Finset (BlkIdx K) → ℝ := fun l r J =>
      N ^ (-(l : ℝ) / 100) * ((∏ e ∈ J, sgnBlk K e) *
        (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)) *
        elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r)
    let cInt : ℕ → ℕ → ℕ → Finset (BlkIdx K) → ℝ := fun l r n J =>
      (n : ℝ) ^ (-(1:ℝ)/100) * (∏ e ∈ J, sgnBlk K e) *
        R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))
    have htLin_le : ∀ l r, tLinBlk k l r ≤ etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r) := fun l r => by
      unfold tLinBlk; split_ifs with h
      · rw [h.2, add_zero]
        have : etaScaleBlk k / (2 * uCutBlk k) ≤ etaScaleBlk k :=
          div_le_self (etaScaleBlk_pos k).le (by linarith [uCutBlk_ge1 k])
        exact mul_le_mul_of_nonneg_right this (by positivity)
      · exact le_rfl
    have hpt : ∀ l ∈ Finset.Ico 1 D0, ∀ r ∈ Finset.range (D0 - l),
        |B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z| ≤
          (etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r) + (N ^ (-(1:ℝ)/2)) ^ (l + r)) * z ^ ((1:ℝ)/100) := fun l hl r hr => by
      have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
      have hlD : l < D0 := (Finset.mem_Ico.mp hl).2
      by_cases h1 : z < N ^ l
      · -- Case 1: linear region (`z < N^l`)
        have hBeq : B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z =
            -(z / N ^ ((99:ℝ)/100 * (l : ℝ))) *
              ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                cLin l r J * ∏ e ∈ J, etaE (qBlk K k) e ω := by
          dsimp only [B_lr, cLin]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun J hJ => ?_
          have hJc : J.card = l := (Finset.mem_powersetCard.mp hJ).2
          have hprod_m : N ^ l ≤ ((J.prod (mBlk K) : ℕ) : ℝ) := by
            rw [Nat.cast_prod]; calc N ^ l = ∏ _e ∈ J, N := by rw [Finset.prod_const, hJc]
              _ ≤ ∏ e ∈ J, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
          have hR_lin : R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r (z / ((J.prod (mBlk K) : ℕ) : ℝ)) =
              -(z / ((J.prod (mBlk K) : ℕ) : ℝ)) * elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r := by
            dsimp only [R_EJ]
            have hfz : ∑ I ∈ (Finset.univ \ J).powersetCard r,
                (∏ e ∈ I, (qBlk K k e * sgnBlk K e)) *
                  (⌊z / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) = 0 :=
              Finset.sum_eq_zero fun I _ => by
                have hIp_pos : 0 < I.prod (mBlk K) := Finset.prod_pos fun e _ => by have := hm_ge2 e; omega
                have hIp : (1 : ℝ) ≤ ((I.prod (mBlk K) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hIp_pos.ne'
                have hJp_pos : (0 : ℝ) < ((J.prod (mBlk K) : ℕ) : ℝ) := lt_of_lt_of_le (pow_pos hN_pos l) hprod_m
                rw [Nat.floor_eq_zero.mpr ((div_lt_one (by exact_mod_cast hIp_pos)).mpr
                  ((div_lt_iff₀ hJp_pos).mpr (h1.trans_le (hprod_m.trans (le_mul_of_one_le_left hJp_pos.le hIp))))),
                  Nat.cast_zero, mul_zero]
            rw [hfz, zero_sub]; ring
          rw [hR_lin, Finset.prod_mul_distrib]
          have hpow : N ^ (-(l : ℝ) / 100) * N ^ l = N ^ ((99:ℝ)/100 * (l : ℝ)) := by
            rw [← Real.rpow_natCast N l, ← Real.rpow_add hN_pos]; congr 1; ring
          have hNm : N ^ (-(l : ℝ) / 100) = N ^ ((99:ℝ)/100 * (l : ℝ)) / N ^ l := by
            rw [eq_div_iff (pow_pos hN_pos l).ne', hpow]
          have hJ0 : ((J.prod (mBlk K) : ℕ) : ℝ) ≠ 0 := (lt_of_lt_of_le (pow_pos hN_pos l) hprod_m).ne'
          have hNl0 : N ^ l ≠ 0 := (pow_pos hN_pos l).ne'
          rw [hNm]; field_simp
        have hz_rat : z / N ^ ((99:ℝ)/100 * (l : ℝ)) ≤ z ^ ((1:ℝ)/100) := by
          have hz99 : z ^ ((99:ℝ)/100) ≤ N ^ ((99:ℝ)/100 * (l : ℝ)) :=
            (Real.rpow_le_rpow hz0 h1.le (by norm_num)).trans_eq (by
              rw [← Real.rpow_natCast N l, ← Real.rpow_mul hN_pos.le]; congr 1; ring)
          calc z / N ^ ((99:ℝ)/100 * (l : ℝ))
              = z ^ ((1:ℝ)/100) * (z ^ ((99:ℝ)/100) / N ^ ((99:ℝ)/100 * (l : ℝ))) := by
                have : z ^ ((1:ℝ)/100) * z ^ ((99:ℝ)/100) = z := by rw [← Real.rpow_add (by linarith)]; norm_num
                rw [← mul_div_assoc, this]
            _ ≤ z ^ ((1:ℝ)/100) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hz99) (by positivity)
            _ = _ := mul_one _
        rw [hBeq, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        refine (mul_le_mul hz_rat ((hgood5 l hl r hr).trans (htLin_le l r)) (abs_nonneg _) (by positivity)).trans ?_
        have hnn : 0 ≤ (N ^ (-(1:ℝ)/2)) ^ (l + r) * z ^ ((1:ℝ)/100) :=
          mul_nonneg (pow_nonneg (Real.rpow_nonneg hN_pos.le _) _) (Real.rpow_nonneg hz0 _)
        rw [add_mul, mul_comm (z ^ ((1:ℝ)/100))]
        exact le_add_of_nonneg_right hnn
      · push Not at h1
        by_cases h2 : z < N ^ (2 * (l + r) + 1)
        · -- Case 2: integer comparison region (`N^l ≤ z < N^(2*(l+r)+1)`)
          let n : ℕ := ⌊z⌋₊
          have hn_mem : n ∈ Finset.Icc 1 ⌊N ^ (2 * (l + r) + 1)⌋₊ := Finset.mem_Icc.mpr ⟨Nat.le_floor hz, Nat.floor_mono h2.le⟩
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn_mem).1
          have hn_le_z : (n : ℝ) ≤ z := Nat.floor_le hz0
          have hBn : |B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r (n : ℝ)| ≤
              etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r) * z ^ ((1:ℝ)/100) := by
            have hBeq : B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r (n : ℝ) =
                (n : ℝ) ^ ((1:ℝ)/100) * ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                  cInt l r n J * ∏ e ∈ J, etaE (qBlk K k) e ω := by
              dsimp only [B_lr, cInt]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun J _ => ?_
              rw [Finset.prod_mul_distrib]
              have hcancel : (n : ℝ) ^ ((1:ℝ)/100) * (n : ℝ) ^ (-(1:ℝ)/100) = 1 := by
                rw [← Real.rpow_add hn_pos]; norm_num
              calc _ = ((n : ℝ) ^ ((1:ℝ)/100) * (n : ℝ) ^ (-(1:ℝ)/100)) *
                    ((∏ e ∈ J, sgnBlk K e) * R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)) *
                      ∏ e ∈ J, etaE (qBlk K k) e ω) := by rw [hcancel]; ring
                _ = _ := by ring
            rw [hBeq, abs_mul, abs_of_pos (by positivity)]
            exact (mul_le_mul (Real.rpow_le_rpow hn_pos.le hn_le_z (by norm_num))
              (hgood6 l hl r hr n hn_mem) (abs_nonneg _) (by positivity)).trans_eq (by unfold tIntBlk; ring)
          have hdiff : |B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z -
              B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r (n : ℝ)| ≤ (N ^ (-(1:ℝ)/2)) ^ (l + r) := by
            have hfl_eq : ∀ d : ℕ, 0 < d → ⌊z / (d : ℝ)⌋₊ = ⌊(n : ℝ) / (d : ℝ)⌋₊ := fun d _ => by
              rw [Nat.floor_div_natCast, Nat.floor_div_natCast, Nat.floor_natCast]
            have hdiff_eq : B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z -
                B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r (n : ℝ) =
                -(z - (n : ℝ)) * ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                  (∏ e ∈ J, (etaE (qBlk K k) e ω * sgnBlk K e)) / ((J.prod (mBlk K) : ℕ) : ℝ) *
                    elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r := by
              dsimp only [B_lr, R_EJ]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun J _ => ?_
              have hR_sub : (∑ I ∈ (Finset.univ \ J).powersetCard r,
                    (∏ e ∈ I, (qBlk K k e * sgnBlk K e)) *
                      (⌊z / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ)) =
                  (∑ I ∈ (Finset.univ \ J).powersetCard r,
                    (∏ e ∈ I, (qBlk K k e * sgnBlk K e)) *
                      (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ)) :=
                Finset.sum_congr rfl fun I _ => by
                  congr 2; rw [div_div, div_div, ← Nat.cast_mul]
                  exact hfl_eq _ (Nat.mul_pos (Finset.prod_pos fun e _ => by have := hm_ge2 e; omega)
                    (Finset.prod_pos fun e _ => by have := hm_ge2 e; omega))
              rw [hR_sub]; ring
            rw [hdiff_eq, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
            have hzn : z - (n : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one z]
            have helem_r : ∀ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                |elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r| ≤ (N ^ (-(1:ℝ)/2)) ^ r := fun J hJ => by
              by_cases hr0 : r = 0
              · subst hr0; simp [elemSymR]
              · have hJc : J.card = l := (Finset.mem_powersetCard.mp hJ).2
                have hes := elemSym_blk_bounds hRH hK_exp hkp_L (hJc.le.trans hlD.le) (by omega : 1 ≤ r)
                have he1 : |elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r| ≤ (Real.exp 2 / N ^ ((5:ℝ)/4)) ^ r := by
                  have h := hes.hs1; rwa [elemSym_one_eq_ofReal, Complex.norm_real, Real.norm_eq_abs] at h
                refine he1.trans (pow_le_pow_left₀ (by positivity) ?_ r)
                have he2 : Real.exp 2 ≤ N ^ ((3:ℝ)/4) :=
                  (by calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
                    _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 2
                    _ ≤ 10 := by norm_num : Real.exp 2 ≤ 10).trans (ht.hconst_le_N 10 _ (by norm_num) (by norm_num) (by norm_num))
                calc Real.exp 2 / N ^ ((5:ℝ)/4) ≤ N ^ ((3:ℝ)/4) / N ^ ((5:ℝ)/4) := div_le_div_of_nonneg_right he2 (by positivity)
                  _ = N ^ (-(1:ℝ)/2) := by rw [← Real.rpow_sub hN_pos]; norm_num
            have hsum_J : ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                |∏ e ∈ J, (etaE (qBlk K k) e ω * sgnBlk K e)| ≤ (6 * M) ^ l := by
              have hsum_eta : ∑ e : BlkIdx K, |etaE (qBlk K k) e ω| ≤ 6 * M := by
                have hpt' : ∀ e : BlkIdx K, |etaE (qBlk K k) e ω| ≤ (if ω e = true then (1 : ℝ) else 0) + qBlk K k e := fun e => by
                  unfold etaE; cases ω e
                  · simp [abs_of_nonneg (hqb.hq01 e).1]
                  · simp [abs_of_nonneg (by linarith [(hqb.hq01 e).2] : 0 ≤ 1 - qBlk K k e)]; linarith [(hqb.hq01 e).1]
                calc _ ≤ ∑ e : BlkIdx K, ((if ω e = true then (1 : ℝ) else 0) + qBlk K k e) := Finset.sum_le_sum fun e _ => hpt' e
                  _ = ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) + ∑ e : BlkIdx K, qBlk K k e := by
                      rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
                  _ ≤ 6 * M := by linarith
              calc _ = ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l, ∏ e ∈ J, |etaE (qBlk K k) e ω| :=
                    Finset.sum_congr rfl fun J _ => by rw [Finset.abs_prod]; exact Finset.prod_congr rfl fun e _ => by rw [abs_mul, hbb.2.1 e, mul_one]
                _ ≤ (∑ e : BlkIdx K, |etaE (qBlk K k) e ω|) ^ l / (l.factorial : ℝ) :=
                    sum_prod_le_pow_div_fact Finset.univ (fun e => |etaE (qBlk K k) e ω|) (fun _ => abs_nonneg _) l
                _ ≤ (∑ e : BlkIdx K, |etaE (qBlk K k) e ω|) ^ l := div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos l)
                _ ≤ (6 * M) ^ l := pow_le_pow_left₀ (by positivity) hsum_eta l
            have h6l : (6 * M) ^ l / N ^ l ≤ (N ^ (-(1:ℝ)/2)) ^ l := by
              rw [← div_pow]; refine pow_le_pow_left₀ (by positivity) ?_ l
              rw [div_le_iff₀ hN_pos]
              calc 6 * M ≤ (1 / 4 : ℝ) * N ^ ((1:ℝ)/50) := h6M_le
                _ ≤ N ^ ((1:ℝ)/2) := by
                    have : N ^ ((1:ℝ)/50) ≤ N ^ ((1:ℝ)/2) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
                    linarith [show 0 ≤ N ^ ((1:ℝ)/50) by positivity]
                _ = N ^ (-(1:ℝ)/2) * N := by
                    conv_rhs => rhs; rw [← Real.rpow_one N]
                    rw [← Real.rpow_add hN_pos]; norm_num
            calc _ ≤ 1 * ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                    (|∏ e ∈ J, (etaE (qBlk K k) e ω * sgnBlk K e)| / N ^ l) * (N ^ (-(1:ℝ)/2)) ^ r := by
                  refine mul_le_mul hzn ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J hJ => ?_)) (abs_nonneg _) zero_le_one
                  have hJc : J.card = l := (Finset.mem_powersetCard.mp hJ).2
                  have hprod_m : N ^ l ≤ ((J.prod (mBlk K) : ℕ) : ℝ) := by
                    rw [Nat.cast_prod]; calc N ^ l = ∏ _e ∈ J, N := by rw [Finset.prod_const, hJc]
                      _ ≤ ∏ e ∈ J, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
                  rw [abs_mul, abs_div, abs_of_pos (lt_of_lt_of_le (pow_pos hN_pos l) hprod_m)]
                  exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hN_pos l) hprod_m)
                    (helem_r J hJ) (abs_nonneg _) (by positivity)
              _ = ((∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l, |∏ e ∈ J, (etaE (qBlk K k) e ω * sgnBlk K e)|) / N ^ l) *
                    (N ^ (-(1:ℝ)/2)) ^ r := by rw [one_mul, ← Finset.sum_mul, ← Finset.sum_div]
              _ ≤ ((6 * M) ^ l / N ^ l) * (N ^ (-(1:ℝ)/2)) ^ r := by gcongr
              _ ≤ (N ^ (-(1:ℝ)/2)) ^ l * (N ^ (-(1:ℝ)/2)) ^ r := by gcongr
              _ = (N ^ (-(1:ℝ)/2)) ^ (l + r) := (pow_add _ _ _).symm
          have htri := abs_add_le (B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r (n : ℝ))
            (B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z - B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r (n : ℝ))
          rw [add_sub_cancel] at htri
          have hnn_z : (N ^ (-(1:ℝ)/2)) ^ (l + r) ≤ (N ^ (-(1:ℝ)/2)) ^ (l + r) * z ^ ((1:ℝ)/100) :=
            le_mul_of_one_le_right (pow_nonneg (Real.rpow_nonneg hN_pos.le _) _) hz100
          rw [add_mul]
          exact htri.trans (add_le_add hBn (hdiff.trans hnn_z))
        · -- Case 3: huge region (`z ≥ N^(2*(l+r)+1)`)
          push Not at h2
          have hR_triv : ∀ J : Finset (BlkIdx K),
              |R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r (z / ((J.prod (mBlk K) : ℕ) : ℝ))| ≤ (3 * M) ^ r := fun J => by
            have hEq : R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r (z / ((J.prod (mBlk K) : ℕ) : ℝ)) =
                ∑ I ∈ (Finset.univ \ J).powersetCard r, (∏ e ∈ I, (qBlk K k e * sgnBlk K e)) *
                  ((⌊z / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) -
                    z / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ)) := by
              dsimp only [R_EJ, elemSymR]; simp only [mul_sub, Finset.sum_sub_distrib]; congr 1
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun I _ => by rw [Finset.prod_div_distrib, ← Nat.cast_prod]; ring
            rw [hEq]
            calc _ ≤ ∑ I ∈ (Finset.univ \ J).powersetCard r, ∏ e ∈ I, qBlk K k e :=
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => by
                    rw [abs_mul, Finset.abs_prod]
                    have hfl1 : |(⌊z / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) -
                        z / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ)| ≤ 1 := by
                      have hu0 : 0 ≤ z / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ) := by positivity
                      exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (z / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ))],
                        by linarith [Nat.floor_le hu0]⟩
                    have hqp : ∏ e ∈ I, |qBlk K k e * sgnBlk K e| = ∏ e ∈ I, qBlk K k e :=
                      Finset.prod_congr rfl fun e _ => by rw [abs_mul, abs_of_nonneg (hqb.hq01 e).1, hbb.2.1 e, mul_one]
                    rw [hqp]
                    exact mul_le_of_le_one_right (Finset.prod_nonneg fun e _ => (hqb.hq01 e).1) hfl1)
              _ ≤ (∑ e ∈ Finset.univ \ J, qBlk K k e) ^ r / (r.factorial : ℝ) :=
                  sum_prod_le_pow_div_fact (Finset.univ \ J) (qBlk K k) (fun e => (hqb.hq01 e).1) r
              _ ≤ (∑ e : BlkIdx K, qBlk K k e) ^ r :=
                  (div_le_self (pow_nonneg (Finset.sum_nonneg fun e _ => (hqb.hq01 e).1) r)
                    (by exact_mod_cast Nat.factorial_pos r)).trans
                    (pow_le_pow_left₀ (Finset.sum_nonneg fun e _ => (hqb.hq01 e).1)
                      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => (hqb.hq01 e).1) r)
              _ ≤ (3 * M) ^ r := pow_le_pow_left₀ (Finset.sum_nonneg fun e _ => (hqb.hq01 e).1) hsum_q_le r
          have hsum_J : ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
              |∏ e ∈ J, (etaE (qBlk K k) e ω * sgnBlk K e)| ≤ (6 * M) ^ l := by
            have hsum_eta : ∑ e : BlkIdx K, |etaE (qBlk K k) e ω| ≤ 6 * M := by
              have hpt' : ∀ e : BlkIdx K, |etaE (qBlk K k) e ω| ≤ (if ω e = true then (1 : ℝ) else 0) + qBlk K k e := fun e => by
                unfold etaE; cases ω e
                · simp [abs_of_nonneg (hqb.hq01 e).1]
                · simp [abs_of_nonneg (by linarith [(hqb.hq01 e).2] : 0 ≤ 1 - qBlk K k e)]; linarith [(hqb.hq01 e).1]
              calc _ ≤ ∑ e : BlkIdx K, ((if ω e = true then (1 : ℝ) else 0) + qBlk K k e) := Finset.sum_le_sum fun e _ => hpt' e
                _ = ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) + ∑ e : BlkIdx K, qBlk K k e := by
                    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
                _ ≤ 6 * M := by linarith
            calc _ = ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l, ∏ e ∈ J, |etaE (qBlk K k) e ω| :=
                  Finset.sum_congr rfl fun J _ => by rw [Finset.abs_prod]; exact Finset.prod_congr rfl fun e _ => by rw [abs_mul, hbb.2.1 e, mul_one]
              _ ≤ (∑ e : BlkIdx K, |etaE (qBlk K k) e ω|) ^ l / (l.factorial : ℝ) :=
                  sum_prod_le_pow_div_fact Finset.univ (fun e => |etaE (qBlk K k) e ω|) (fun _ => abs_nonneg _) l
              _ ≤ (∑ e : BlkIdx K, |etaE (qBlk K k) e ω|) ^ l := div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos l)
              _ ≤ (6 * M) ^ l := pow_le_pow_left₀ (by positivity) hsum_eta l
          have hBlr : |B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z| ≤ (6 * M) ^ (l + r) := by
            dsimp only [B_lr]
            calc _ ≤ (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                    |∏ e ∈ J, (etaE (qBlk K k) e ω * sgnBlk K e)|) * (3 * M) ^ r := by
                  rw [Finset.sum_mul]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ => ?_)
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR_triv J) (abs_nonneg _)
              _ ≤ (6 * M) ^ l * (6 * M) ^ r :=
                  mul_le_mul hsum_J (pow_le_pow_left₀ (by linarith [show (0:ℝ) ≤ M by positivity]) (by linarith [show (0:ℝ) ≤ M by positivity]) r)
                    (pow_nonneg (by linarith [show (0:ℝ) ≤ M by positivity]) r) (pow_nonneg (by linarith [show (0:ℝ) ≤ M by positivity]) l)
              _ = (6 * M) ^ (l + r) := (pow_add _ _ _).symm
          have hz100_ge : N ^ ((1:ℝ)/100) * (N ^ ((1:ℝ)/50)) ^ (l + r) ≤ z ^ ((1:ℝ)/100) := by
            calc _ = (N ^ (2 * (l + r) + 1)) ^ ((1:ℝ)/100) := by
                  rw [← Real.rpow_natCast _ (l + r), ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos,
                    ← Real.rpow_natCast N (2 * (l + r) + 1), ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
              _ ≤ z ^ ((1:ℝ)/100) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
          have heta_N : N ^ (-(1:ℝ)/100) ≤ etaScaleBlk k := by
            have he1 : 1 ≤ 1 / etaScaleBlk k := by
              unfold etaScaleBlk; rw [one_div, one_div, inv_inv]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
            have h1 : 1 / etaScaleBlk k ≤ L := by
              refine (le_self_pow₀ he1 (by norm_num : 4 ≠ 0)).trans (le_trans ?_ ht.hlog); unfold logThresholdBlk
              rw [show (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 / etaScaleBlk k ^ 4 =
                (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4 by rw [one_div, inv_pow, div_eq_mul_inv]]
              have : 1 ≤ (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 :=
                one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (uCutBlk_ge1 k))) (one_le_pow₀ hkp1)
              exact le_mul_of_one_le_left (pow_nonneg (show 0 ≤ 1 / etaScaleBlk k by have := etaScaleBlk_pos k; positivity) 4) this
            have h2 : L ≤ N ^ ((1:ℝ)/100) := by
              have hl := log_pow_le_rpow hN_ge1 (k := 1) (by norm_num) (α := 1/200) (by norm_num)
              simp only [pow_one, Nat.cast_one] at hl
              have h200 : (200 : ℝ) ≤ N ^ ((1:ℝ)/200) := by
                have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/200)
                rw [← Real.exp_mul] at h; exact (by linarith [Real.add_one_le_exp (200:ℝ)] : (200:ℝ) ≤ Real.exp (40000*(1/200))).trans h
              calc L ≤ 200 * N ^ ((1:ℝ)/200) := by linarith
                _ ≤ N ^ ((1:ℝ)/200) * N ^ ((1:ℝ)/200) := by gcongr
                _ = N ^ ((1:ℝ)/100) := by rw [← Real.rpow_add hN_pos]; norm_num
            have h3 : 1 / etaScaleBlk k ≤ N ^ ((1:ℝ)/100) := h1.trans h2
            rw [show -(1:ℝ)/100 = -((1:ℝ)/100) by ring, Real.rpow_neg hN_pos.le,
              show etaScaleBlk k = (1 / etaScaleBlk k)⁻¹ by rw [one_div, inv_inv]]
            exact inv_anti₀ (by positivity) h3
          refine hBlr.trans ?_
          calc (6 * M) ^ (l + r) ≤ ((1 / 4 : ℝ) * N ^ ((1:ℝ)/50)) ^ (l + r) := pow_le_pow_left₀ (by positivity) h6M_le (l + r)
            _ = (1 / 4 : ℝ) ^ (l + r) * (N ^ ((1:ℝ)/50)) ^ (l + r) := mul_pow _ _ _
            _ = (1 / 4 : ℝ) ^ (l + r) * N ^ (-(1:ℝ)/100) * (N ^ ((1:ℝ)/100) * (N ^ ((1:ℝ)/50)) ^ (l + r)) := by
                have hc : N ^ (-(1:ℝ)/100) * N ^ ((1:ℝ)/100) = 1 := by rw [← Real.rpow_add hN_pos]; norm_num
                linear_combination -((1 / 4 : ℝ) ^ (l + r) * (N ^ ((1:ℝ)/50)) ^ (l + r)) * hc
            _ ≤ (1 / 4 : ℝ) ^ (l + r) * etaScaleBlk k * z ^ ((1:ℝ)/100) :=
                mul_le_mul (mul_le_mul_of_nonneg_left heta_N (pow_nonneg (by norm_num) _)) hz100_ge
                  (mul_nonneg (Real.rpow_nonneg hN_pos.le _) (pow_nonneg (Real.rpow_nonneg hN_pos.le _) _))
                  (mul_nonneg (pow_nonneg (by norm_num) _) (etaScaleBlk_pos k).le)
            _ ≤ _ := by
                rw [add_mul, mul_comm (etaScaleBlk k)]
                exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (Real.rpow_nonneg hN_pos.le _) _) (Real.rpow_nonneg hz0 _))
    have hsum_14 : ∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l), (1 / 4 : ℝ) ^ (l + r) ≤ 8 / 9 := by
      have h1 : ∀ l : ℕ, ∑ r ∈ Finset.range (D0 - l), (1 / 4 : ℝ) ^ (l + r) ≤ (1 / 4 : ℝ) ^ l * (4 / 3) := fun l => by
        rw [show ∑ r ∈ Finset.range (D0 - l), (1 / 4 : ℝ) ^ (l + r) = (1 / 4 : ℝ) ^ l * ∑ r ∈ Finset.range (D0 - l), (1 / 4 : ℝ) ^ r by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => pow_add _ _ _]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
        rw [show ((1 / 4 : ℝ) ^ (D0 - l) - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (D0 - l)) by ring]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (D0 - l)]
      calc _ ≤ ∑ l ∈ Finset.Ico 1 D0, (1 / 4 : ℝ) ^ l * (4 / 3) := Finset.sum_le_sum fun l _ => h1 l
        _ = (4 / 3) * ∑ l ∈ Finset.Ico 1 D0, (1 / 4 : ℝ) ^ l := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ (4 / 3) * (2 * (1 / 4 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            by_cases hD : D0 ≤ 1
            · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num
            · have hsub : Finset.Ico 1 D0 = (Finset.range (D0 - 1)).image (fun i => i + 1) := by
                ext l; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
                constructor
                · intro ⟨h1, h2⟩; exact ⟨l - 1, by omega, by omega⟩
                · rintro ⟨i, hi, rfl⟩; omega
              rw [hsub, Finset.sum_image (fun _ _ _ _ h => by omega)]
              simp_rw [pow_succ, ← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right (geom_sum_tail_le (by norm_num) (by norm_num) (D0 - 1)) (by norm_num)
        _ ≤ 8 / 9 := by norm_num
    have hN_half : N ^ (-(1:ℝ)/2) ≤ 1 / 4 := by
      rw [show (-(1:ℝ)/2 : ℝ) = -((1:ℝ)/2) by ring, Real.rpow_neg hN_pos.le, one_div (4 : ℝ)]
      exact inv_anti₀ (by norm_num) (ht.hconst_le_N 4 _ (by norm_num) (by norm_num) (by norm_num))
    calc _ ≤ ∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l),
            (etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r) + (N ^ (-(1:ℝ)/2)) ^ (l + r)) * z ^ ((1:ℝ)/100) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => by
              split_ifs
              · exact hpt l hl r hr
              · simp; have := etaScaleBlk_pos k; positivity))
      _ = (etaScaleBlk k * (∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l), (1 / 4 : ℝ) ^ (l + r)) +
            (∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l), (N ^ (-(1:ℝ)/2)) ^ (l + r))) * z ^ ((1:ℝ)/100) := by
          simp_rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ((8 / 9 : ℝ) * etaScaleBlk k + 4 * N ^ (-(1:ℝ)/2)) * z ^ ((1:ℝ)/100) :=
          mul_le_mul_of_nonneg_right (add_le_add
            (by nlinarith [etaScaleBlk_pos k])
            (double_sum_geom_le (by positivity) hN_half D0)) (by positivity)
  rw [hsplit]
  have h1 := abs_add_le
    ((∑ l ∈ Finset.range (C + 1), ∑ r ∈ Finset.range (C + 1 - l),
        if D0 ≤ l + r then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z else 0) +
     (∑ r ∈ Finset.Ico 1 D0, if r < C + 1 then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω 0 r z else 0))
    (∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l),
      if l + r < C + 1 then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z else 0)
  have h2 := abs_add_le
    (∑ l ∈ Finset.range (C + 1), ∑ r ∈ Finset.range (C + 1 - l),
      if D0 ≤ l + r then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω l r z else 0)
    (∑ r ∈ Finset.Ico 1 D0, if r < C + 1 then B_lr (mBlk K) (sgnBlk K) (qBlk K k) ω 0 r z else 0)
  linarith

end BH04
end
