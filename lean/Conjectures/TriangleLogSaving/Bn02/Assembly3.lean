import Mathlib
import Conjectures.TriangleLogSaving.Bn02.Assembly2

noncomputable section
namespace BN02
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

set_option maxHeartbeats 1200000 in
/-- Floor-sum error bound for the squarefree part `hSqf` given `GoodOmegaProps`. -/
lemma blk_sqf_floor_err (hRH : RiemannHypothesis) {K k : ℕ} {ε δ C_ζ B1_prev : ℝ}
    {ω : BlkIdx K → Bool}
    (hK_exp : Real.exp 20000 ≤ (K : ℝ)) (hCζ : 1 ≤ C_ζ)
    (hζ_bd : ∀ t : ℝ, ‖riemannZeta (((1 / 2 + ε / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_ζ * (1 + |t|) ^ (ε / 20))
    (ht : BlkThresholds K k ε δ C_ζ B1_prev)
    (hg : GoodOmegaProps K k ε δ ω)
    {z : ℝ} (hz : 1 ≤ z) :
    |(∑ m ∈ Finset.Icc 1 ⌊z⌋₊, hSqf (mBlk K) (sgnBlk K) ω m * (⌊z / (m : ℝ)⌋₊ : ℝ)) -
        z * (∏ e : BlkIdx K, (1 + (if ω e then sgnBlk K e else 0) / (mBlk K e : ℝ))) -
        ((⌊z⌋₊ : ℝ) - z)| ≤
      (6 * ((K ^ 2 : ℕ) : ℝ) ^ (-(ε / 40)) + 4 * ((K ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/2) + 2 * (1 / 4 : ℝ) ^ D0Blk K ε) *
        z ^ ((1:ℝ)/5) := by
  have hb := aBox_bounds hK_exp
  have hqb := q_bounds hRH hK_exp ht.hε0 ht.hε1
  have hbb := blk_basic_bounds hK_exp
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set α : ℝ := ε / 40
  set M : ℝ := (MBlk K ε : ℝ)
  set D0 : ℕ := D0Blk K ε
  set h_sqf : ArithmeticFunction ℝ := hSqf (mBlk K) (sgnBlk K) ω
  have hN_pos : 0 < N := hb.hN_pos
  have hN_ge1 : 1 ≤ N := hb.hN_ge1
  have hε0 := ht.hε0; have hε1 := ht.hε1; have hK_eps := ht.hK_eps; have hK_ζ := ht.hK_ζ
  have hM_le := ht.hM_le; have hM_lo := ht.hM_lo; have hD0_tail := ht.hD0_tail
  have hconst_le_N := ht.hconst_le_N
  have hcard_ω := hg.hcard_ω
  have hgood5 := hg.hgood5
  have hgood6 := hg.hgood6
  have hsum_q_le : ∑ e : BlkIdx K, qBlk K ε e ≤ 3 * N ^ ((2:ℝ)/5 - ε) :=
    hqb.hsum_all.trans (mul_le_mul_of_nonneg_left hM_le (by norm_num))
  have hcard_ω_N : ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) ≤ 3 * N ^ ((2:ℝ)/5 - ε) :=
    hcard_ω.trans (mul_le_mul_of_nonneg_left hM_le (by norm_num))
  have hm_ge2 : ∀ e : BlkIdx K, 2 ≤ mBlk K e := fun e => by
    have : (2 : ℝ) ≤ (mBlk K e : ℝ) := (by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)] : (2:ℝ) ≤ N).trans (hbb.1 e).1
    exact_mod_cast this
  set η_sqf : ℝ := 6 * N ^ (-(ε / 40)) + 4 * N ^ (-(1:ℝ)/2) + 2 * (1 / 4 : ℝ) ^ D0
  have hz0 : 0 ≤ z := by linarith
  have hz15 : 1 ≤ z ^ ((1:ℝ)/5) := Real.one_le_rpow hz (by norm_num)
  rw [hSqf_sum_floor_sub_eq hm_ge2 (sgnBlk K) (qBlk K ε) ω hz0]
  have hB00 : B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω 0 0 z = (⌊z⌋₊ : ℝ) - z := by
    simp [B_lr, R_EJ, elemSymR]
  set C := Fintype.card (BlkIdx K)
  have hsplit : (∑ l ∈ Finset.range (C + 1), ∑ r ∈ Finset.range (C + 1 - l), B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z) -
      ((⌊z⌋₊ : ℝ) - z) =
      (∑ l ∈ Finset.range (C + 1), ∑ r ∈ Finset.range (C + 1 - l),
        if D0 ≤ l + r then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z else 0) +
      (∑ r ∈ Finset.Ico 1 D0, if r < C + 1 then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω 0 r z else 0) +
      (∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l),
        if l + r < C + 1 then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z else 0) := by
    have hD0_pos : 1 ≤ D0 := by linarith [ht.hD0_ge_k]
    have hite : ∀ l ∈ Finset.range (C + 1), ∀ r ∈ Finset.range (C + 1 - l),
        B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z =
          (if D0 ≤ l + r then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z else 0) +
          (if l = 0 ∧ r = 0 then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z else 0) +
          (if l = 0 ∧ 1 ≤ r ∧ r < D0 then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z else 0) +
          (if 1 ≤ l ∧ l + r < D0 then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z else 0) := fun l _ r _ => by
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
        if l = 0 ∧ r = 0 then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z else 0) = (⌊z⌋₊ : ℝ) - z := by
      rw [Finset.sum_eq_single 0 (fun l _ hl => Finset.sum_eq_zero fun r _ => by simp [hl]) (by simp)]
      rw [Finset.sum_eq_single 0 (fun r _ hr => by simp [hr]) (by simp)]; simp [hB00]
    have h0r_s : (∑ l ∈ Finset.range (C + 1), ∑ r ∈ Finset.range (C + 1 - l),
        if l = 0 ∧ 1 ≤ r ∧ r < D0 then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z else 0) =
        ∑ r ∈ Finset.Ico 1 D0, if r < C + 1 then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω 0 r z else 0 := by
      rw [Finset.sum_eq_single 0 (fun l _ hl => Finset.sum_eq_zero fun r _ => by simp [hl]) (by simp)]
      symm
      calc _ = ∑ r ∈ (Finset.Ico 1 D0).filter (fun r => r < C + 1), B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω 0 r z := by
            rw [Finset.sum_filter]
        _ = ∑ r ∈ (Finset.range (C + 1)).filter (fun r => 1 ≤ r ∧ r < D0), B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω 0 r z := by
            congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]; omega
        _ = _ := by rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ => by simp
    have hlr_s : (∑ l ∈ Finset.range (C + 1), ∑ r ∈ Finset.range (C + 1 - l),
        if 1 ≤ l ∧ l + r < D0 then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z else 0) =
        ∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l),
          if l + r < C + 1 then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z else 0 := by
      trans ∑ l ∈ (Finset.range (C + 1)).filter (fun l => 1 ≤ l ∧ l < D0),
          ∑ r ∈ (Finset.range (C + 1 - l)).filter (fun r => l + r < D0), B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z
      · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hcond : 1 ≤ l ∧ l < D0
        · rw [ite_eq_left hcond, Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ => by by_cases hr : l + r < D0 <;> simp [hcond.1, hr]
        · rw [ite_eq_right hcond]; exact Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (by omega)]
      · symm
        trans ∑ l ∈ (Finset.Ico 1 D0).filter (fun l => l < C + 1),
            ∑ r ∈ (Finset.range (D0 - l)).filter (fun r => l + r < C + 1), B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z
        · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun l hl => ?_
          by_cases hlc : l < C + 1
          · rw [ite_eq_left hlc, Finset.sum_filter]
          · rw [ite_eq_right hlc]; exact Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (by omega)]
        · congr 1
          · ext l; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]; omega
          · funext l; congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    linarith [hrew, h00_s, h0r_s, hlr_s]
  have hT1 : |∑ l ∈ Finset.range (C + 1), ∑ r ∈ Finset.range (C + 1 - l),
      if D0 ≤ l + r then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z else 0| ≤
      2 * (1 / 4 : ℝ) ^ D0 * z ^ ((1:ℝ)/5) := by
    have := B_lr_tail_bound hN_ge1 (fun e => (hbb.1 e).1) hbb.2.1 hqb.hq01 (by linarith) hcard_ω hqb.hsum_all hD0_tail hz0
    linarith
  have hT2 : |∑ r ∈ Finset.Ico 1 D0, if r < C + 1 then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω 0 r z else 0| ≤
      2 * N ^ (-(ε / 40)) * z ^ ((1:ℝ)/5) := by
    calc _ ≤ ∑ r ∈ Finset.Ico 1 D0, z ^ ((1:ℝ)/5) * (N ^ (-(ε / 10))) ^ r := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
          split_ifs
          · have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
            have hB0r : B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω 0 r z =
                R_EJ (mBlk K) (sgnBlk K) (qBlk K ε) ∅ r z := by simp [B_lr]
            rw [hB0r]
            exact (R_EJ_blk_bound hRH hK_exp hε0 hε1 hCζ hζ_bd hK_eps hK_ζ (by simp) hr1 hz0).trans_eq (by
              rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hN_pos.le])
          · simp; positivity
      _ = z ^ ((1:ℝ)/5) * ∑ r ∈ Finset.Ico 1 D0, (N ^ (-(ε / 10))) ^ r := (Finset.mul_sum _ _ _).symm
      _ ≤ z ^ ((1:ℝ)/5) * (2 * N ^ (-(ε / 10))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hr1 : N ^ (-(ε / 10)) ≤ 1 / 2 := by
            rw [Real.rpow_neg hN_pos.le, one_div (2 : ℝ)]
            exact inv_anti₀ (by norm_num) (hconst_le_N 2 _ (by norm_num) (by norm_num) (by linarith))
          by_cases hD : D0 ≤ 1
          · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
          · have hsub : Finset.Ico 1 D0 = (Finset.range (D0 - 1)).image (fun i => i + 1) := by
              ext r; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
              constructor
              · intro ⟨h1, h2⟩; exact ⟨r - 1, by omega, by omega⟩
              · rintro ⟨i, hi, rfl⟩; omega
            rw [hsub, Finset.sum_image (fun _ _ _ _ h => by omega)]
            simp_rw [pow_succ, ← Finset.sum_mul]
            have hg := geom_sum_tail_le (by positivity) hr1 (D0 - 1)
            exact mul_le_mul_of_nonneg_right hg (by positivity)
      _ ≤ 2 * N ^ (-(ε / 40)) * z ^ ((1:ℝ)/5) := by
          have : N ^ (-(ε / 10)) ≤ N ^ (-(ε / 40)) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
          calc z ^ ((1:ℝ)/5) * (2 * N ^ (-(ε / 10)))
              = 2 * N ^ (-(ε / 10)) * z ^ ((1:ℝ)/5) := by ring
            _ ≤ 2 * N ^ (-(ε / 40)) * z ^ ((1:ℝ)/5) := by gcongr
  have hT3 : |∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l),
      if l + r < C + 1 then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z else 0| ≤
      (4 * N ^ (-(ε / 40)) + 4 * N ^ (-(1:ℝ)/2)) * z ^ ((1:ℝ)/5) := by
    let cLin : ℕ → ℕ → Finset (BlkIdx K) → ℝ := fun l r J =>
      N ^ (-(l : ℝ) / 5) * ((∏ e ∈ J, sgnBlk K e) *
        (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)) *
        elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r)
    let cInt : ℕ → ℕ → ℕ → Finset (BlkIdx K) → ℝ := fun l r n J =>
      (n : ℝ) ^ (-(1:ℝ)/5) * (∏ e ∈ J, sgnBlk K e) *
        R_EJ (mBlk K) (sgnBlk K) (qBlk K ε) J r ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))
    have hpt : ∀ l ∈ Finset.Ico 1 D0, ∀ r ∈ Finset.range (D0 - l),
        |B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z| ≤
          ((N ^ (-(ε / 40))) ^ (l + r) + (N ^ (-(1:ℝ)/2)) ^ (l + r)) * z ^ ((1:ℝ)/5) := fun l hl r hr => by
      have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
      have hlD : l < D0 := (Finset.mem_Ico.mp hl).2
      by_cases h1 : z < N ^ l
      · -- Case 1: linear region (`z < N^l`), floor terms vanish
        have hBeq : B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z =
            -(z / N ^ ((4:ℝ)/5 * (l : ℝ))) *
              ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                cLin l r J * ∏ e ∈ J, etaE (qBlk K ε) e ω := by
          dsimp only [B_lr, cLin]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun J hJ => ?_
          have hJc : J.card = l := (Finset.mem_powersetCard.mp hJ).2
          have hprod_m : N ^ l ≤ ((J.prod (mBlk K) : ℕ) : ℝ) := by
            calc N ^ l = ∏ _e ∈ J, N := by rw [Finset.prod_const, hJc]
              _ ≤ ∏ e ∈ J, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
              _ = ((J.prod (mBlk K) : ℕ) : ℝ) := by push_cast; rfl
          have hR_lin : R_EJ (mBlk K) (sgnBlk K) (qBlk K ε) J r (z / ((J.prod (mBlk K) : ℕ) : ℝ)) =
              -(z / ((J.prod (mBlk K) : ℕ) : ℝ)) * elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r := by
            dsimp only [R_EJ]
            have hfz : ∑ I ∈ (Finset.univ \ J).powersetCard r,
                (∏ e ∈ I, (qBlk K ε e * sgnBlk K e)) *
                  (⌊z / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) = 0 := by
              refine Finset.sum_eq_zero fun I _ => ?_
              have hIp_pos : 0 < I.prod (mBlk K) := Finset.prod_pos (fun e _ => by have := hm_ge2 e; omega)
              have hIp : (1 : ℝ) ≤ ((I.prod (mBlk K) : ℕ) : ℝ) := by
                exact_mod_cast Nat.one_le_iff_ne_zero.mpr hIp_pos.ne'
              have hJp_pos : (0 : ℝ) < ((J.prod (mBlk K) : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hprod_m
              have hlt1 : z / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ) < 1 := by
                rw [div_lt_one (by exact_mod_cast hIp_pos), div_lt_iff₀ hJp_pos]
                exact h1.trans_le (hprod_m.trans (by nlinarith))
              rw [Nat.floor_eq_zero.mpr hlt1, Nat.cast_zero, mul_zero]
            rw [hfz, zero_sub]; ring
          rw [hR_lin, Finset.prod_mul_distrib]
          have hpow : N ^ (-(l : ℝ) / 5) * N ^ l = N ^ ((4:ℝ)/5 * (l : ℝ)) := by
            rw [← Real.rpow_natCast N l, ← Real.rpow_add hN_pos]; congr 1; ring
          have hN45 : N ^ ((4:ℝ)/5 * (l : ℝ)) ≠ 0 := by positivity
          have hNm : N ^ (-(l : ℝ) / 5) = N ^ ((4:ℝ)/5 * (l : ℝ)) / N ^ l := by
            rw [eq_div_iff (by positivity : N ^ l ≠ 0), hpow]
          have hJ0 : ((J.prod (mBlk K) : ℕ) : ℝ) ≠ 0 := (lt_of_lt_of_le (by positivity) hprod_m).ne'
          have hNl0 : N ^ l ≠ 0 := by positivity
          rw [hNm]; field_simp
        have hz_rat : z / N ^ ((4:ℝ)/5 * (l : ℝ)) ≤ z ^ ((1:ℝ)/5) := by
          have hz45 : z ^ ((4:ℝ)/5) ≤ N ^ ((4:ℝ)/5 * (l : ℝ)) := by
            refine (Real.rpow_le_rpow hz0 h1.le (by norm_num)).trans_eq ?_
            rw [← Real.rpow_natCast N l, ← Real.rpow_mul hN_pos.le]; congr 1; ring
          calc z / N ^ ((4:ℝ)/5 * (l : ℝ))
              = z ^ ((1:ℝ)/5) * (z ^ ((4:ℝ)/5) / N ^ ((4:ℝ)/5 * (l : ℝ))) := by
                  have : z ^ ((1:ℝ)/5) * z ^ ((4:ℝ)/5) = z := by rw [← Real.rpow_add (by linarith)]; norm_num
                  rw [← mul_div_assoc, this]
            _ ≤ z ^ ((1:ℝ)/5) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hz45) (by positivity)
            _ = z ^ ((1:ℝ)/5) := mul_one _
        rw [hBeq, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        refine (mul_le_mul hz_rat (hgood5 l hl r hr) (abs_nonneg _) (by positivity)).trans ?_
        rw [show N ^ (-(ε / 40) * ((l + r : ℕ) : ℝ)) = (N ^ (-(ε / 40))) ^ (l + r) by
          rw [← Real.rpow_natCast _ (l + r), ← Real.rpow_mul hN_pos.le]]
        nlinarith [show 0 ≤ (N ^ (-(1:ℝ)/2)) ^ (l + r) by positivity, show 0 ≤ z ^ ((1:ℝ)/5) by positivity]
      · push Not at h1
        by_cases h2 : z < N ^ (2 * (l + r))
        · -- Case 2: integer comparison region (`N^l ≤ z < N^(2(l+r))`)
          let n : ℕ := ⌊z⌋₊
          have hn_mem : n ∈ Finset.Icc 1 ⌊N ^ (2 * (l + r))⌋₊ := Finset.mem_Icc.mpr
            ⟨Nat.le_floor hz, Nat.floor_mono h2.le⟩
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn_mem).1
          have hn_le_z : (n : ℝ) ≤ z := Nat.floor_le hz0
          have hBn : |B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r (n : ℝ)| ≤
              (N ^ (-(ε / 40))) ^ (l + r) * z ^ ((1:ℝ)/5) := by
            have hBeq : B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r (n : ℝ) =
                (n : ℝ) ^ ((1:ℝ)/5) * ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                  cInt l r n J * ∏ e ∈ J, etaE (qBlk K ε) e ω := by
              dsimp only [B_lr, cInt]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun J _ => ?_
              rw [Finset.prod_mul_distrib]
              have hcancel : (n : ℝ) ^ ((1:ℝ)/5) * (n : ℝ) ^ (-(1:ℝ)/5) = 1 := by
                rw [← Real.rpow_add hn_pos]; norm_num
              calc (∏ e ∈ J, etaE (qBlk K ε) e ω) * (∏ e ∈ J, sgnBlk K e) *
                    R_EJ (mBlk K) (sgnBlk K) (qBlk K ε) J r ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))
                  = ((n : ℝ) ^ ((1:ℝ)/5) * (n : ℝ) ^ (-(1:ℝ)/5)) *
                    ((∏ e ∈ J, sgnBlk K e) * R_EJ (mBlk K) (sgnBlk K) (qBlk K ε) J r ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)) *
                      ∏ e ∈ J, etaE (qBlk K ε) e ω) := by rw [hcancel]; ring
                _ = _ := by ring
            rw [hBeq, abs_mul, abs_of_pos (by positivity)]
            refine (mul_le_mul (Real.rpow_le_rpow hn_pos.le hn_le_z (by norm_num))
              (hgood6 l hl r hr n hn_mem) (abs_nonneg _) (by positivity)).trans_eq ?_
            rw [← Real.rpow_natCast _ (l + r), ← Real.rpow_mul hN_pos.le]; ring
          have hdiff : |B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z -
              B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r (n : ℝ)| ≤ (N ^ (-(1:ℝ)/2)) ^ (l + r) := by
            have hfl_eq : ∀ d : ℕ, 0 < d → ⌊z / (d : ℝ)⌋₊ = ⌊(n : ℝ) / (d : ℝ)⌋₊ := fun d _ => by
              rw [Nat.floor_div_natCast, Nat.floor_div_natCast, Nat.floor_natCast]
            have hdiff_eq : B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z -
                B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r (n : ℝ) =
                -(z - (n : ℝ)) * ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                  (∏ e ∈ J, (etaE (qBlk K ε) e ω * sgnBlk K e)) / ((J.prod (mBlk K) : ℕ) : ℝ) *
                    elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r := by
              dsimp only [B_lr, R_EJ]
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun J _ => ?_
              have hR_sub : (∑ I ∈ (Finset.univ \ J).powersetCard r,
                    (∏ e ∈ I, (qBlk K ε e * sgnBlk K e)) *
                      (⌊z / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ)) =
                  (∑ I ∈ (Finset.univ \ J).powersetCard r,
                    (∏ e ∈ I, (qBlk K ε e * sgnBlk K e)) *
                      (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ)) := by
                refine Finset.sum_congr rfl fun I _ => ?_
                congr 2; rw [div_div, div_div, ← Nat.cast_mul]
                exact hfl_eq _ (Nat.mul_pos (Finset.prod_pos fun e _ => by have := hm_ge2 e; omega)
                  (Finset.prod_pos fun e _ => by have := hm_ge2 e; omega))
              rw [hR_sub]; ring
            rw [hdiff_eq, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
            have hzn : z - (n : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one z]
            have helem_r : ∀ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                |elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r| ≤ (N ^ (-(1:ℝ)/2)) ^ r := fun J hJ => by
              by_cases hr0 : r = 0
              · subst hr0; simp [elemSymR]
              · have hJc : J.card = l := (Finset.mem_powersetCard.mp hJ).2
                have hpr := elemSym_blk_bounds hRH hK_exp hε0 hε1 hK_eps (hJc.le.trans hlD.le) (by omega : 1 ≤ r)
                have he1 : |elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r| =
                    ‖elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r 1‖ := by
                  rw [elemSym_one_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]
                rw [he1]
                refine hpr.hs1.trans (pow_le_pow_left₀ (by positivity) ?_ r)
                have he2 : Real.exp 2 ≤ N ^ ((3:ℝ)/10) :=
                  (by
                    have h := Real.exp_bound (x := 1) (by norm_num) (n := 2) (by norm_num)
                    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
                      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
                      div_one, abs_one] at h
                    push_cast at h
                    calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
                      _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [(abs_le.mp h).2]) 2
                      _ = 9 := by norm_num : Real.exp 2 ≤ 9).trans
                    (hconst_le_N 9 _ (by norm_num) (by norm_num) (by linarith))
                calc Real.exp 2 / N ^ ((4:ℝ)/5 + (9:ℝ)/10 * ε)
                    ≤ N ^ ((3:ℝ)/10) / N ^ ((4:ℝ)/5) := div_le_div₀ (by positivity) he2 (by positivity)
                      (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith))
                  _ = N ^ (-(1:ℝ)/2) := by rw [← Real.rpow_sub hN_pos]; norm_num
            have hsum_J : ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                |∏ e ∈ J, (etaE (qBlk K ε) e ω * sgnBlk K e)| ≤ (6 * N ^ ((2:ℝ)/5 - ε)) ^ l := by
              have hsum_eta : ∑ e : BlkIdx K, |etaE (qBlk K ε) e ω| ≤ 6 * N ^ ((2:ℝ)/5 - ε) := by
                have hpt' : ∀ e : BlkIdx K, |etaE (qBlk K ε) e ω| ≤ (if ω e = true then (1 : ℝ) else 0) + qBlk K ε e := fun e => by
                  unfold etaE; cases ω e
                  · simp [abs_of_nonneg (hqb.hq01 e).1]
                  · simp [abs_of_nonneg (by linarith [(hqb.hq01 e).2] : 0 ≤ 1 - qBlk K ε e)]; linarith [(hqb.hq01 e).1]
                calc _ ≤ ∑ e : BlkIdx K, ((if ω e = true then (1 : ℝ) else 0) + qBlk K ε e) := Finset.sum_le_sum fun e _ => hpt' e
                  _ = ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) + ∑ e : BlkIdx K, qBlk K ε e := by
                      rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
                  _ ≤ 6 * N ^ ((2:ℝ)/5 - ε) := by linarith
              calc _ = ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l, ∏ e ∈ J, |etaE (qBlk K ε) e ω| := by
                    refine Finset.sum_congr rfl fun J _ => by
                      rw [Finset.abs_prod]; exact Finset.prod_congr rfl fun e _ => by rw [abs_mul, hbb.2.1 e, mul_one]
                _ ≤ (∑ e : BlkIdx K, |etaE (qBlk K ε) e ω|) ^ l / (l.factorial : ℝ) :=
                    sum_prod_le_pow_div_fact Finset.univ (fun e => |etaE (qBlk K ε) e ω|) (fun _ => abs_nonneg _) l
                _ ≤ (∑ e : BlkIdx K, |etaE (qBlk K ε) e ω|) ^ l :=
                    div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos l)
                _ ≤ (6 * N ^ ((2:ℝ)/5 - ε)) ^ l := pow_le_pow_left₀ (by positivity) hsum_eta l
            have h6l : (6 * N ^ ((2:ℝ)/5 - ε)) ^ l / N ^ l ≤ (N ^ (-(1:ℝ)/2)) ^ l := by
              rw [← div_pow]; refine pow_le_pow_left₀ (by positivity) ?_ l
              have h6_le : (6 : ℝ) ≤ N ^ ((1:ℝ)/10) := hconst_le_N 6 _ (by norm_num) (by norm_num) (by linarith)
              rw [div_le_iff₀ hN_pos]
              calc 6 * N ^ ((2:ℝ)/5 - ε) ≤ N ^ ((1:ℝ)/10) * N ^ ((2:ℝ)/5) :=
                    mul_le_mul h6_le (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) (by positivity) (by positivity)
                _ = N ^ ((1:ℝ)/2) := by rw [← Real.rpow_add hN_pos]; norm_num
                _ = N ^ (-(1:ℝ)/2) * N := by
                    rw [show N ^ (-(1:ℝ)/2) * N = N ^ (-(1:ℝ)/2) * N ^ (1:ℝ) by rw [Real.rpow_one],
                      ← Real.rpow_add hN_pos]; norm_num
            calc (z - (n : ℝ)) * |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                  (∏ e ∈ J, (etaE (qBlk K ε) e ω * sgnBlk K e)) / ((J.prod (mBlk K) : ℕ) : ℝ) *
                    elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r|
                ≤ 1 * ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                    (|∏ e ∈ J, (etaE (qBlk K ε) e ω * sgnBlk K e)| / N ^ l) * (N ^ (-(1:ℝ)/2)) ^ r := by
                  refine mul_le_mul hzn ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J hJ => ?_)) (abs_nonneg _) zero_le_one
                  have hJc : J.card = l := (Finset.mem_powersetCard.mp hJ).2
                  have hprod_m : N ^ l ≤ ((J.prod (mBlk K) : ℕ) : ℝ) := by
                    calc N ^ l = ∏ _e ∈ J, N := by rw [Finset.prod_const, hJc]
                      _ ≤ ∏ e ∈ J, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
                      _ = ((J.prod (mBlk K) : ℕ) : ℝ) := by push_cast; rfl
                  rw [abs_mul, abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hprod_m)]
                  exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod_m)
                    (helem_r J hJ) (abs_nonneg _) (by positivity)
              _ = ((∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l, |∏ e ∈ J, (etaE (qBlk K ε) e ω * sgnBlk K e)|) / N ^ l) *
                    (N ^ (-(1:ℝ)/2)) ^ r := by rw [one_mul, ← Finset.sum_mul, ← Finset.sum_div]
              _ ≤ ((6 * N ^ ((2:ℝ)/5 - ε)) ^ l / N ^ l) * (N ^ (-(1:ℝ)/2)) ^ r := by gcongr
              _ ≤ (N ^ (-(1:ℝ)/2)) ^ l * (N ^ (-(1:ℝ)/2)) ^ r := by gcongr
              _ = (N ^ (-(1:ℝ)/2)) ^ (l + r) := (pow_add _ _ _).symm
          have htri := abs_add_le (B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r (n : ℝ))
            (B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z - B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r (n : ℝ))
          rw [add_sub_cancel] at htri
          calc _ ≤ (N ^ (-(ε / 40))) ^ (l + r) * z ^ ((1:ℝ)/5) + (N ^ (-(1:ℝ)/2)) ^ (l + r) * 1 := by linarith
            _ ≤ (N ^ (-(ε / 40))) ^ (l + r) * z ^ ((1:ℝ)/5) + (N ^ (-(1:ℝ)/2)) ^ (l + r) * z ^ ((1:ℝ)/5) :=
                by exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz15 (pow_nonneg (Real.rpow_nonneg hN_pos.le _) _))
            _ = _ := by ring
        · -- Case 3: huge region (`z ≥ N^(2(l+r))`)
          push Not at h2
          have hR_triv : ∀ J : Finset (BlkIdx K),
              |R_EJ (mBlk K) (sgnBlk K) (qBlk K ε) J r (z / ((J.prod (mBlk K) : ℕ) : ℝ))| ≤ (3 * N ^ ((2:ℝ)/5 - ε)) ^ r := fun J => by
            have hEq : R_EJ (mBlk K) (sgnBlk K) (qBlk K ε) J r (z / ((J.prod (mBlk K) : ℕ) : ℝ)) =
                ∑ I ∈ (Finset.univ \ J).powersetCard r, (∏ e ∈ I, (qBlk K ε e * sgnBlk K e)) *
                  ((⌊z / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) -
                    z / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ)) := by
              dsimp only [R_EJ, elemSymR]
              simp only [mul_sub, Finset.sum_sub_distrib]; congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun I _ => ?_
              rw [Finset.prod_div_distrib, ← Nat.cast_prod]; ring
            rw [hEq]
            calc _ ≤ ∑ I ∈ (Finset.univ \ J).powersetCard r, ∏ e ∈ I, qBlk K ε e := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
                  rw [abs_mul, Finset.abs_prod]
                  have hfl1 : |(⌊z / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) -
                      z / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ)| ≤ 1 := by
                    have hu0 : 0 ≤ z / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ) := by positivity
                    exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (z / ((J.prod (mBlk K) : ℕ) : ℝ) / ((I.prod (mBlk K) : ℕ) : ℝ))],
                      by linarith [Nat.floor_le hu0]⟩
                  have hqp : ∏ e ∈ I, |qBlk K ε e * sgnBlk K e| = ∏ e ∈ I, qBlk K ε e :=
                    Finset.prod_congr rfl fun e _ => by rw [abs_mul, abs_of_nonneg (hqb.hq01 e).1, hbb.2.1 e, mul_one]
                  rw [hqp]; nlinarith [Finset.prod_nonneg (s := I) fun e _ => (hqb.hq01 e).1]
              _ ≤ (∑ e ∈ Finset.univ \ J, qBlk K ε e) ^ r / (r.factorial : ℝ) :=
                  sum_prod_le_pow_div_fact (Finset.univ \ J) (qBlk K ε) (fun e => (hqb.hq01 e).1) r
              _ ≤ (∑ e : BlkIdx K, qBlk K ε e) ^ r :=
                  (div_le_self (pow_nonneg (Finset.sum_nonneg fun e _ => (hqb.hq01 e).1) r)
                    (by exact_mod_cast Nat.factorial_pos r)).trans
                    (pow_le_pow_left₀ (Finset.sum_nonneg fun e _ => (hqb.hq01 e).1)
                      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => (hqb.hq01 e).1) r)
              _ ≤ (3 * N ^ ((2:ℝ)/5 - ε)) ^ r := pow_le_pow_left₀ (Finset.sum_nonneg fun e _ => (hqb.hq01 e).1) hsum_q_le r
          have hsum_J : ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
              |∏ e ∈ J, (etaE (qBlk K ε) e ω * sgnBlk K e)| ≤ (6 * N ^ ((2:ℝ)/5 - ε)) ^ l := by
            have hsum_eta : ∑ e : BlkIdx K, |etaE (qBlk K ε) e ω| ≤ 6 * N ^ ((2:ℝ)/5 - ε) := by
              have hpt' : ∀ e : BlkIdx K, |etaE (qBlk K ε) e ω| ≤ (if ω e = true then (1 : ℝ) else 0) + qBlk K ε e := fun e => by
                unfold etaE; cases ω e
                · simp [abs_of_nonneg (hqb.hq01 e).1]
                · simp [abs_of_nonneg (by linarith [(hqb.hq01 e).2] : 0 ≤ 1 - qBlk K ε e)]; linarith [(hqb.hq01 e).1]
              calc _ ≤ ∑ e : BlkIdx K, ((if ω e = true then (1 : ℝ) else 0) + qBlk K ε e) := Finset.sum_le_sum fun e _ => hpt' e
                _ = ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) + ∑ e : BlkIdx K, qBlk K ε e := by
                    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
                _ ≤ 6 * N ^ ((2:ℝ)/5 - ε) := by linarith
            calc _ = ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l, ∏ e ∈ J, |etaE (qBlk K ε) e ω| := by
                  refine Finset.sum_congr rfl fun J _ => by
                    rw [Finset.abs_prod]; exact Finset.prod_congr rfl fun e _ => by rw [abs_mul, hbb.2.1 e, mul_one]
              _ ≤ (∑ e : BlkIdx K, |etaE (qBlk K ε) e ω|) ^ l / (l.factorial : ℝ) :=
                  sum_prod_le_pow_div_fact Finset.univ (fun e => |etaE (qBlk K ε) e ω|) (fun _ => abs_nonneg _) l
              _ ≤ (∑ e : BlkIdx K, |etaE (qBlk K ε) e ω|) ^ l :=
                  div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos l)
              _ ≤ (6 * N ^ ((2:ℝ)/5 - ε)) ^ l := pow_le_pow_left₀ (by positivity) hsum_eta l
          have hBlr : |B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z| ≤ (6 * N ^ ((2:ℝ)/5 - ε)) ^ (l + r) := by
            dsimp only [B_lr]
            calc _ ≤ (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                    |∏ e ∈ J, (etaE (qBlk K ε) e ω * sgnBlk K e)|) * (3 * N ^ ((2:ℝ)/5 - ε)) ^ r := by
                  rw [Finset.sum_mul]
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ => ?_)
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR_triv J) (abs_nonneg _)
              _ ≤ (6 * N ^ ((2:ℝ)/5 - ε)) ^ l * (6 * N ^ ((2:ℝ)/5 - ε)) ^ r :=
                  mul_le_mul hsum_J (pow_le_pow_left₀ (by positivity) (by linarith [show 0 ≤ N ^ ((2:ℝ)/5 - ε) by positivity]) r)
                    (by positivity) (by positivity)
              _ = (6 * N ^ ((2:ℝ)/5 - ε)) ^ (l + r) := (pow_add _ _ _).symm
          have h6_le : 6 * N ^ ((2:ℝ)/5 - ε) ≤ N ^ (-(ε / 40)) * N ^ ((2:ℝ)/5) := by
            have h6 : (6 : ℝ) ≤ N ^ (ε / 2) := hconst_le_N 6 _ (by norm_num) (by norm_num) (by linarith)
            calc 6 * N ^ ((2:ℝ)/5 - ε) ≤ N ^ (ε / 2) * N ^ ((2:ℝ)/5 - ε) := by gcongr
              _ = N ^ ((2:ℝ)/5 - ε / 2) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
              _ ≤ N ^ ((2:ℝ)/5 - ε / 40) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
              _ = N ^ (-(ε / 40)) * N ^ ((2:ℝ)/5) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
          have hz15_ge : (N ^ ((2:ℝ)/5)) ^ (l + r) ≤ z ^ ((1:ℝ)/5) := by
            calc (N ^ ((2:ℝ)/5)) ^ (l + r) = (N ^ (2 * (l + r))) ^ ((1:ℝ)/5) := by
                  rw [← Real.rpow_natCast _ (l + r), ← Real.rpow_mul hN_pos.le,
                    ← Real.rpow_natCast N (2 * (l + r)), ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
              _ ≤ z ^ ((1:ℝ)/5) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
          refine hBlr.trans ?_
          calc (6 * N ^ ((2:ℝ)/5 - ε)) ^ (l + r)
              ≤ (N ^ (-(ε / 40)) * N ^ ((2:ℝ)/5)) ^ (l + r) := pow_le_pow_left₀ (by positivity) h6_le (l + r)
            _ = (N ^ (-(ε / 40))) ^ (l + r) * (N ^ ((2:ℝ)/5)) ^ (l + r) := mul_pow _ _ _
            _ ≤ (N ^ (-(ε / 40))) ^ (l + r) * z ^ ((1:ℝ)/5) := mul_le_mul_of_nonneg_left hz15_ge (by positivity)
            _ ≤ _ := by nlinarith [show 0 ≤ (N ^ (-(1:ℝ)/2)) ^ (l + r) by positivity, show 0 ≤ z ^ ((1:ℝ)/5) by positivity]
    have hN_e40 : N ^ (-(ε / 40)) ≤ 1 / 4 := by
      rw [Real.rpow_neg hN_pos.le, one_div (4 : ℝ)]
      exact inv_anti₀ (by norm_num) (hconst_le_N 4 α (by norm_num) (by norm_num) le_rfl)
    have hN_half : N ^ (-(1:ℝ)/2) ≤ 1 / 4 := by
      rw [show (-(1:ℝ)/2 : ℝ) = -((1:ℝ)/2) by ring, Real.rpow_neg hN_pos.le, one_div (4 : ℝ)]
      exact inv_anti₀ (by norm_num) (hconst_le_N 4 _ (by norm_num) (by norm_num) (by linarith))
    calc _ ≤ ∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l),
            ((N ^ (-(ε / 40))) ^ (l + r) + (N ^ (-(1:ℝ)/2)) ^ (l + r)) * z ^ ((1:ℝ)/5) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => by
              split_ifs
              · exact hpt l hl r hr
              · simp; positivity))
      _ = ((∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l), (N ^ (-(ε / 40))) ^ (l + r)) +
            (∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l), (N ^ (-(1:ℝ)/2)) ^ (l + r))) * z ^ ((1:ℝ)/5) := by
          simp_rw [← Finset.sum_mul, Finset.sum_add_distrib]
      _ ≤ (4 * N ^ (-(ε / 40)) + 4 * N ^ (-(1:ℝ)/2)) * z ^ ((1:ℝ)/5) :=
          mul_le_mul_of_nonneg_right (add_le_add
            (double_sum_geom_le (by positivity) hN_e40 D0)
            (double_sum_geom_le (by positivity) hN_half D0)) (by positivity)
  rw [hsplit]
  have h1 := abs_add_le
    ((∑ l ∈ Finset.range (C + 1), ∑ r ∈ Finset.range (C + 1 - l),
        if D0 ≤ l + r then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z else 0) +
     (∑ r ∈ Finset.Ico 1 D0, if r < C + 1 then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω 0 r z else 0))
    (∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l),
      if l + r < C + 1 then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z else 0)
  have h2 := abs_add_le
    (∑ l ∈ Finset.range (C + 1), ∑ r ∈ Finset.range (C + 1 - l),
      if D0 ≤ l + r then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω l r z else 0)
    (∑ r ∈ Finset.Ico 1 D0, if r < C + 1 then B_lr (mBlk K) (sgnBlk K) (qBlk K ε) ω 0 r z else 0)
  dsimp only [η_sqf]; linarith

end BN02
end
