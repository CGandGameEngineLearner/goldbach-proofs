import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Coeff

/- Adapted for the quarter exponent from BH04.SparseChaos2B by @kyndexx
   (commit be9ab8b43, Apache 2.0). -/
noncomputable section
namespace Quarter
open BH04 Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

set_option maxHeartbeats 600000 in
/-- Probability bound for the linear chaos event `E5` (`≤ 1/10`). -/
lemma blk_E5_prob_le (hRH : RiemannHypothesis) {K k : ℕ}
    (hK : minK ≤ (K : ℝ)) (hbudget : budget k ≤ Real.log ((K ^ 2 : ℕ) : ℝ)) :
    let N : ℝ := ((K ^ 2 : ℕ) : ℝ)
    probE (qBlk K k) (fun ω =>
      ∑ l ∈ Finset.Ico 1 (D0Blk K k), ∑ r ∈ Finset.range (D0Blk K k - l),
        if tLinBlk k l r ≤
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (N ^ (-(l : ℝ) /4) * ((∏ e ∈ J, sgnBlk K e) *
              (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)) *
              elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r)) *
            ∏ e ∈ J, etaE (qBlk K k) e ω|
        then 1 else 0) ≤ 1 / 10 := by
  have hlog := budget_base hbudget
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  set D0 : ℕ := D0Blk K k
  have hL_ge : 40000 ≤ L := hb.hlogN
  have hL_pos : 0 < L := by linarith
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
  have hkp_L : kp ≤ L := by
    have h1 := hk_big_of_log_ge hlog
    by_contra hgt; push Not at hgt
    have : L ^ 3 < kp ^ 3 := pow_lt_pow_left₀ hgt hL_pos.le (by norm_num)
    have : kp ^ 3 ≤ kp ^ 52 := pow_le_pow_right₀ hkp1 (by norm_num)
    linarith [show kp ^ 52 ≤ 10 ^ 100 * kp ^ 52 by linarith [show 0 ≤ kp ^ 52 by positivity]]
  have hqb := q_bounds hRH hK hkp_L
  have hbb := blk_basic_bounds hK
  have he0 : 0 < etaScaleBlk k := etaScaleBlk_pos k
  have he1 : 1 ≤ 1 / etaScaleBlk k := by
    unfold etaScaleBlk; rw [one_div, one_div, inv_inv]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
  let cLin : ℕ → ℕ → Finset (BlkIdx K) → ℝ := fun l r J =>
    N ^ (-(l : ℝ) /4) * ((∏ e ∈ J, sgnBlk K e) *
      (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)) *
      elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r)
  have hpt_AB : ∀ l ∈ Finset.Ico 1 D0, ∀ r ∈ Finset.range (D0 - l), C2Blk * (k + 1) ≤ l ∨ 1 ≤ r →
      probE (qBlk K k) (fun ω =>
        if tLinBlk k l r ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          cLin l r J * ∏ e ∈ J, etaE (qBlk K k) e ω| then 1 else 0) ≤ N ^ (-(8 : ℝ) * ((l + r : ℕ) : ℝ)) := by
    intro l hl r hr hAB
    have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
    have hlD : l ≤ D0 := (Finset.mem_Ico.mp hl).2.le
    have hrD : r ≤ D0 := by have := Finset.mem_range.mp hr; omega
    have ht_eq : tLinBlk k l r = etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r) := by
      unfold tLinBlk; rw [ite_eq_right (by rintro ⟨h1, h2⟩; rcases hAB with h | h <;> omega)]
    rw [ht_eq]
    refine blk_balanced_tail hRH hK hbudget hl1 hlD hrD
      (B_eff := (refLog k) ^ (-(r : ℝ) / 2)) (t_thr := etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r))
      (Real.rpow_nonneg (cut_pos k).le _)
      (Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ (refLog k) by linarith [cut_large k]) (by have := Nat.cast_nonneg (α := ℝ) r; linarith : -(r : ℝ) / 2 ≤ 0))
      (by positivity)
      (by
        have h4 : (1 / 4 : ℝ) ^ (l + r) * (4 : ℝ) ^ (l + r) = 1 := by rw [← mul_pow]; norm_num
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) he0]
        exact le_of_eq (calc 1 * etaScaleBlk k = etaScaleBlk k := one_mul _
          _ = etaScaleBlk k * ((1 / 4 : ℝ) ^ (l + r) * (4 : ℝ) ^ (l + r)) := by rw [h4, mul_one]
          _ = (4 : ℝ) ^ (l + r) * (etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r)) := by ring))
      (blk_ratio_AB hl1 hAB) (cLin l r) fun J hJ => ?_
    have hJc : J.card = l := (Finset.mem_powersetCard.mp hJ).2
    have hprod_m : N ^ l ≤ ((J.prod (mBlk K) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]; calc N ^ l = ∏ _e ∈ J, N := by rw [Finset.prod_const, hJc]
        _ ≤ ∏ e ∈ J, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
    have hrat : N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ) ≤ 1 := (div_le_one (lt_of_lt_of_le (pow_pos hb.hN_pos l) hprod_m)).mpr hprod_m
    have hsgn : |∏ e ∈ J, sgnBlk K e| = 1 := by rw [Finset.abs_prod]; exact Finset.prod_eq_one fun e _ => hbb.2.1 e
    have hes := elemSymR_L_half_le hRH hK hbudget (hJc.le.trans hlD) (r := r)
    dsimp only [cLin]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hb.hN_pos _), hsgn, one_mul,
      abs_of_pos (div_pos (pow_pos hb.hN_pos l) (lt_of_lt_of_le (pow_pos hb.hN_pos l) hprod_m))]
    calc N ^ (-(l:ℝ)/4) * (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ) * |elemSymR _ _ _ _ r|)
        ≤ N ^ (-(l:ℝ)/4) * (1 * (refLog k) ^ (-(r:ℝ)/2)) := by gcongr
      _ = (refLog k) ^ (-(r:ℝ)/2) * N ^ (-(l:ℝ)/4) := by ring
  have hpt_C : ∀ l ∈ Finset.Ico 1 (C2Blk * (k + 1)),
      probE (qBlk K k) (fun ω =>
        if tLinBlk k l 0 ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          cLin l 0 J * ∏ e ∈ J, etaE (qBlk K k) e ω| then 1 else 0) ≤
        1 / (20 * ((C2Blk * (k + 1) : ℕ) : ℝ)) := by

    intro l hl
    let a (J : Finset (BlkIdx K)) := (∏ e ∈ J, sgnBlk K e) * (N ^ l / ((J.prod (mBlk K):ℕ):ℝ))
    have ha (J : Finset (BlkIdx K)) (hJ : J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l) : |a J| ≤ 1 := by
      have hprod_m : N ^ l ≤ ((J.prod (mBlk K) : ℕ) : ℝ) := by
        rw [Nat.cast_prod, ← (Finset.mem_powersetCard.mp hJ).2, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => hb.hN_pos.le) fun e _ => (hbb.1 e).1
      unfold a
      rw [abs_mul, Finset.abs_prod, Finset.prod_eq_one fun e _ => hbb.2.1 e,one_mul, abs_of_nonneg (by positivity)]
      exact (div_le_one (lt_of_lt_of_le (pow_pos hb.hN_pos l) hprod_m)).mpr hprod_m
    simpa only [cLin,elemSymR,Finset.powersetCard_zero,Finset.sum_singleton,Finset.prod_empty,mul_one,a]
      using small_linear hK hbudget hqb hl a ha
  have hsplit : ∑ l ∈ Finset.Ico 1 D0, probE (qBlk K k) (fun ω => ∑ r ∈ Finset.range (D0 - l),
        if tLinBlk k l r ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          cLin l r J * ∏ e ∈ J, etaE (qBlk K k) e ω| then 1 else 0) ≤
      (∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l), (N ^ (-(8 : ℝ))) ^ (l + r)) +
      (∑ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), 1 / (20 * ((C2Blk * (k + 1) : ℕ) : ℝ))) := by
    rw [show (∑ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), 1 / (20 * ((C2Blk * (k + 1) : ℕ) : ℝ))) =
      ∑ l ∈ Finset.Ico 1 D0, if l < C2Blk * (k + 1) then 1 / (20 * ((C2Blk * (k + 1) : ℕ) : ℝ)) else 0 by
        rw [← Finset.sum_filter]; symm
        refine Finset.sum_subset (fun l hl => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hl).1 |> Finset.mem_Ico.mp |>.1, (Finset.mem_filter.mp hl).2⟩) fun l hl hnl => by
          exfalso; have hlD : l < D0 := by
            have ht := blk_thresholds (δ := 1 / ((k:ℝ)+10)) (B1_prev:=1) rfl hK hbudget (by norm_num)
            exact lt_of_lt_of_le (Finset.mem_Ico.mp hl).2 (short_degrees ht)
          exact hnl (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hl).1, hlD⟩, (Finset.mem_Ico.mp hl).2⟩)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [probE_sum]
    have hlD : l < D0 := (Finset.mem_Ico.mp hl).2
    have hsum_r : ∑ r ∈ Finset.range (D0 - l), probE (qBlk K k) (fun ω =>
        if tLinBlk k l r ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          cLin l r J * ∏ e ∈ J, etaE (qBlk K k) e ω| then 1 else 0) ≤
        (∑ r ∈ Finset.range (D0 - l), (N ^ (-(8 : ℝ))) ^ (l + r)) +
        (if l < C2Blk * (k + 1) then 1 / (20 * ((C2Blk * (k + 1) : ℕ) : ℝ)) else 0) := by
      have h0m : 0 ∈ Finset.range (D0 - l) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0m]
      have hr0_bd : probE (qBlk K k) (fun ω =>
          if tLinBlk k l 0 ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            cLin l 0 J * ∏ e ∈ J, etaE (qBlk K k) e ω| then 1 else 0) ≤
          (N ^ (-(8 : ℝ))) ^ (l + 0) + (if l < C2Blk * (k + 1) then 1 / (20 * ((C2Blk * (k + 1) : ℕ) : ℝ)) else 0) := by
        by_cases hl_lt : l < C2Blk * (k + 1)
        · rw [ite_eq_left hl_lt]
          linarith [hpt_C l (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hl).1, hl_lt⟩), show 0 ≤ (N ^ (-(8:ℝ))) ^ (l + 0) by positivity]
        · rw [ite_eq_right hl_lt, add_zero]
          exact (hpt_AB l hl 0 h0m (Or.inl (by omega))).trans_eq (by rw [← Real.rpow_natCast _ (l + 0), ← Real.rpow_mul hb.hN_pos.le])
      have hrest : ∑ r ∈ (Finset.range (D0 - l)).erase 0, probE (qBlk K k) _ ≤
          ∑ r ∈ (Finset.range (D0 - l)).erase 0, (N ^ (-(8 : ℝ))) ^ (l + r) :=
        Finset.sum_le_sum fun r hr =>
          (hpt_AB l hl r (Finset.mem_erase.mp hr).2 (Or.inr (by have := (Finset.mem_erase.mp hr).1; omega))).trans_eq
            (by rw [← Real.rpow_natCast _ (l + r), ← Real.rpow_mul hb.hN_pos.le])
      have hsp := Finset.add_sum_erase (Finset.range (D0 - l)) (fun r => (N ^ (-(8 : ℝ))) ^ (l + r)) h0m
      linarith
    exact hsum_r
  dsimp only
  rw [probE_sum]
  refine hsplit.trans ?_
  have hN8 : N ^ (-(8 : ℝ)) ≤ 1 / 80 := by
    rw [Real.rpow_neg hb.hN_pos.le, one_div (80 : ℝ)]
    exact inv_anti₀ (by norm_num) (by
      have h80 : (80 : ℝ) ≤ N := by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
      exact h80.trans ((Real.rpow_one N).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by norm_num : (1:ℝ) ≤ 8))))
  have hA_bd : ∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l), (N ^ (-(8 : ℝ))) ^ (l + r) ≤ 1 / 20 :=
    (double_sum_geom_le (by positivity) (by linarith) D0).trans (by linarith)
  have hC_bd : ∑ _l ∈ Finset.Ico 1 (C2Blk * (k + 1)), 1 / (20 * ((C2Blk * (k + 1) : ℕ) : ℝ)) ≤ 1 / 20 := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hc : ((C2Blk * (k + 1) - 1 : ℕ) : ℝ) ≤ ((C2Blk * (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ 1
    have hpos : (0 : ℝ) < ((C2Blk * (k + 1) : ℕ) : ℝ) := by unfold C2Blk; positivity
    calc _ ≤ ((C2Blk * (k + 1) : ℕ) : ℝ) * (1 / (20 * ((C2Blk * (k + 1) : ℕ) : ℝ))) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 1 / 20 := by field_simp [hpos.ne']
  linarith

end Quarter
