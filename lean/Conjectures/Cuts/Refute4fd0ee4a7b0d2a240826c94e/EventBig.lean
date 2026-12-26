import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Coeff

/- Adapted for the quarter exponent from BH04.SparseChaos2B by @kyndexx
   (commit be9ab8b43, Apache 2.0). -/
noncomputable section
namespace Quarter
open BH04 Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 600000 in
/-- Probability bound for the `E6` big part (Cases A, B, and C1: `n ≥ uCutBlk * N^l`) (`≤ 1/20`). -/
lemma blk_E6_big_prob_le (hRH : RiemannHypothesis) {K k : ℕ}
    (hK : minK ≤ (K : ℝ)) (hbudget : budget k ≤ Real.log ((K ^ 2 : ℕ) : ℝ)) :
    let N : ℝ := ((K ^ 2 : ℕ) : ℝ)
    probE (qBlk K k) (fun ω =>
      ∑ l ∈ Finset.Ico 1 (D0Blk K k), ∑ r ∈ Finset.range (D0Blk K k - l),
        ∑ n ∈ Finset.Icc 1 ⌊N ^ (2 * (l + r) + 1)⌋₊,
          if (C2Blk * (k + 1) ≤ l ∨ 1 ≤ r ∨ uCutBlk k * N ^ l ≤ (n : ℝ)) ∧
            tIntBlk k l r ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
              ((n : ℝ) ^ (-(1:ℝ)/4) * (∏ e ∈ J, sgnBlk K e) *
                R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
              ∏ e ∈ J, etaE (qBlk K k) e ω|
          then 1 else 0) ≤ 1 / 20 := by
  have hlog := budget_base hbudget
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  set D0 : ℕ := D0Blk K k
  have hL_ge : 40000 ≤ L := hb.hlogN
  have hL_pos : 0 < L := by linarith
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
  have hbb := blk_basic_bounds hK
  have he0 : 0 < etaScaleBlk k := etaScaleBlk_pos k
  have he1 : 1 ≤ 1 / etaScaleBlk k := by
    unfold etaScaleBlk; rw [one_div, one_div, inv_inv]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
  have hhk : 10 ^ 100 * kp ^ 52 ≤ L ^ 3 := hk_big_of_log_ge hlog
  let cInt : ℕ → ℕ → ℕ → Finset (BlkIdx K) → ℝ := fun l r n J =>
    (n : ℝ) ^ (-(1:ℝ)/4) * (∏ e ∈ J, sgnBlk K e) *
      R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))
  have hpt : ∀ l ∈ Finset.Ico 1 D0, ∀ r ∈ Finset.range (D0 - l), ∀ n ∈ Finset.Icc 1 ⌊N ^ (2 * (l + r) + 1)⌋₊,
      probE (qBlk K k) (fun ω =>
        if (C2Blk * (k + 1) ≤ l ∨ 1 ≤ r ∨ uCutBlk k * N ^ l ≤ (n : ℝ)) ∧
          tIntBlk k l r ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            cInt l r n J * ∏ e ∈ J, etaE (qBlk K k) e ω|
        then 1 else 0) ≤ N ^ (-(8 : ℝ) * ((l + r : ℕ) : ℝ)) := fun l hl r hr n hn => by
    by_cases hcond : C2Blk * (k + 1) ≤ l ∨ 1 ≤ r ∨ uCutBlk k * N ^ l ≤ (n : ℝ)
    · simp only [hcond, true_and]
      have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
      have hlD : l ≤ D0 := (Finset.mem_Ico.mp hl).2.le
      have hrD : r ≤ D0 := by have := Finset.mem_range.mp hr; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have ht_inv : 1 / tIntBlk k l r ≤ (1 / etaScaleBlk k) * (4 : ℝ) ^ (l + r) := by
        unfold tIntBlk
        have h4 : (1 / 4 : ℝ) ^ (l + r) * (4 : ℝ) ^ (l + r) = 1 := by rw [← mul_pow]; norm_num
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) he0]
        exact le_of_eq (calc 1 * etaScaleBlk k = etaScaleBlk k := one_mul _
          _ = etaScaleBlk k * ((1 / 4 : ℝ) ^ (l + r) * (4 : ℝ) ^ (l + r)) := by rw [h4, mul_one]
          _ = (4 : ℝ) ^ (l + r) * (etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r)) := by ring)
      by_cases hAB : C2Blk * (k + 1) ≤ l ∨ 1 ≤ r
      have hcut := cut_pos k
      · refine blk_balanced_tail hRH hK hbudget hl1 hlD hrD (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ (refLog k) by linarith [cut_large k]) (by have := Nat.cast_nonneg (α := ℝ) r; linarith : -(r : ℝ) / 2 ≤ 0))
          (by unfold tIntBlk; positivity) ht_inv (blk_ratio_AB hl1 hAB) (cInt l r n) fun J hJ => ?_
        have hJc : J.card = l := (Finset.mem_powersetCard.mp hJ).2
        have hprod_m : N ^ l ≤ ((J.prod (mBlk K) : ℕ) : ℝ) := by
          rw [Nat.cast_prod]; calc N ^ l = ∏ _e ∈ J, N := by rw [Finset.prod_const, hJc]
            _ ≤ ∏ e ∈ J, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
        have hR_bd : |R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))| ≤
            ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)) ^ ((1:ℝ)/4) * (refLog k) ^ (-(r : ℝ) / 2) := by
          by_cases hr0 : r = 0
          · subst hr0; simp only [R_EJ, elemSymR, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty,
              Nat.cast_one, div_one, one_mul, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one]
            exact saw_quarter (div_nonneg hn_pos.le (Nat.cast_nonneg _))
          · exact block_remainder hRH hK hbudget (hJc.le.trans hlD)
              (by omega : 1 ≤ r) (div_nonneg hn_pos.le (Nat.cast_nonneg _))
        dsimp only [cInt]
        rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos _),
          Finset.abs_prod, Finset.prod_eq_one fun e _ => hbb.2.1 e, mul_one]
        calc _ ≤ (n : ℝ) ^ (-(1:ℝ)/4) * (((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)) ^ ((1:ℝ)/4) * (refLog k) ^ (-(r : ℝ) / 2)) := by gcongr
          _ = (refLog k) ^ (-(r : ℝ) / 2) * ((J.prod (mBlk K) : ℕ) : ℝ) ^ (-(1:ℝ)/4) := by
              have hne_n : (n : ℝ) ^ ((1:ℝ)/4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
              have hn_neg : (n : ℝ) ^ (-(1:ℝ)/4) = ((n : ℝ) ^ ((1:ℝ)/4))⁻¹ := by
                rw [show -(1:ℝ)/4 = -((1:ℝ)/4) by ring, Real.rpow_neg hn_pos.le]
              have hJ_neg : ((J.prod (mBlk K) : ℕ) : ℝ) ^ (-(1:ℝ)/4) = (((J.prod (mBlk K) : ℕ) : ℝ) ^ ((1:ℝ)/4))⁻¹ := by
                rw [show -(1:ℝ)/4 = -((1:ℝ)/4) by ring, Real.rpow_neg (Nat.cast_nonneg _)]
              rw [Real.div_rpow hn_pos.le (Nat.cast_nonneg _), hn_neg, hJ_neg, div_eq_mul_inv]
              calc ((n : ℝ) ^ ((1:ℝ)/4))⁻¹ * ((n : ℝ) ^ ((1:ℝ)/4) * (((J.prod (mBlk K) : ℕ) : ℝ) ^ ((1:ℝ)/4))⁻¹ * (refLog k) ^ (-(r : ℝ) / 2))
                  = (((n : ℝ) ^ ((1:ℝ)/4))⁻¹ * (n : ℝ) ^ ((1:ℝ)/4)) * ((refLog k) ^ (-(r : ℝ) / 2) * (((J.prod (mBlk K) : ℕ) : ℝ) ^ ((1:ℝ)/4))⁻¹) := by ring
                _ = (refLog k) ^ (-(r : ℝ) / 2) * (((J.prod (mBlk K) : ℕ) : ℝ) ^ ((1:ℝ)/4))⁻¹ := by rw [inv_mul_cancel₀ hne_n, one_mul]
          _ ≤ (refLog k) ^ (-(r : ℝ) / 2) * (N ^ l) ^ (-(1:ℝ)/4) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (pow_pos hb.hN_pos l) hprod_m (by norm_num))
                (Real.rpow_nonneg (cut_pos k).le _)
          _ = (refLog k) ^ (-(r : ℝ) / 2) * N ^ (-(l : ℝ) /4) := by
              rw [← Real.rpow_natCast N l, ← Real.rpow_mul hb.hN_pos.le]; congr 2; ring
      · -- Case C1: `l < C2Blk * (k + 1)`, `r = 0`, `n ≥ uCutBlk k * N^l`
        have hl_lt : l < C2Blk * (k + 1) := by omega
        have hr0 : r = 0 := by omega
        have hn_big : uCutBlk k * N ^ l ≤ (n : ℝ) := by
          rcases hcond with h | h | h
          · exact absurd (Or.inl h) hAB
          · exact absurd (Or.inr h) hAB
          · exact h
        subst hr0
        refine blk_balanced_tail hRH hK hbudget hl1 hlD (Nat.zero_le _)
          (B_eff := (uCutBlk k) ^ (-(1:ℝ)/4)) (t_thr := tIntBlk k l 0)
          (Real.rpow_nonneg (by linarith [uCutBlk_ge1 k]) _)
          (Real.rpow_le_one_of_one_le_of_nonpos (uCutBlk_ge1 k) (by norm_num))
          (by unfold tIntBlk; positivity) ht_inv ?_ (cInt l 0 n) fun J _ => ?_
        · -- Check main ratio for C1
          have hsq_le : Real.sqrt (kp / (l : ℝ)) ≤ kp :=
            (Real.sqrt_le_sqrt ((div_le_self (by positivity) (by exact_mod_cast hl1)).trans (le_self_pow₀ hkp1 (by norm_num)))).trans_eq (Real.sqrt_sq (by positivity))
          have hu1_bd : (4 * (217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ))) ^ l ≤ u1Blk k := by
            rw [u1Blk_eq]
            calc _ ≤ (4 * (217 * kp + 1)) ^ l := pow_le_pow_left₀ (by positivity) (by gcongr; norm_num) l
              _ ≤ (10 ^ 3 * kp) ^ l := pow_le_pow_left₀ (by positivity) (by linarith) l
              _ ≤ (10 ^ 3 * kp) ^ (C2Blk * (k + 1)) := pow_le_pow_right₀ (by linarith) hl_lt.le
          have huc_root : (uCutBlk k) ^ (-(1:ℝ)/4) = ((16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k / etaScaleBlk k)⁻¹ := by
            rw [uCutBlk_eq]
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by have := u1Blk_ge1 k; positivity),
              show ((4 : ℕ) : ℝ) * (-(1 : ℝ) /4) = -1 by norm_num, Real.rpow_neg_one]
          unfold tIntBlk
          have h4 : (1 / 4 : ℝ) ^ l * (4 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
          rw [add_zero, huc_root]
          have hrew : ((16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k / etaScaleBlk k)⁻¹ *
              (217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ)) ^ l / (etaScaleBlk k * (1 / 4 : ℝ) ^ l) =
              (4 * (217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ))) ^ l /
              ((16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k) := by
            have h4inv : ((1 / 4 : ℝ) ^ l)⁻¹ = (4 : ℝ) ^ l := inv_eq_of_mul_eq_one_right h4
            rw [inv_div, mul_pow, div_eq_mul_inv, mul_inv, h4inv]
            have he_cancel : etaScaleBlk k * (etaScaleBlk k)⁻¹ = 1 := mul_inv_cancel₀ he0.ne'
            calc (etaScaleBlk k / ((16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k)) *
                  (217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ)) ^ l * ((etaScaleBlk k)⁻¹ * (4 : ℝ) ^ l)
                = (etaScaleBlk k * (etaScaleBlk k)⁻¹) *
                  ((4 : ℝ) ^ l * (217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ)) ^ l /
                    ((16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k)) := by ring
              _ = _ := by rw [he_cancel, one_mul]
          rw [hrew, div_le_iff₀ (by have := u1Blk_ge1 k; positivity)]
          calc _ ≤ u1Blk k := hu1_bd
            _ ≤ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ l * (16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k := by
                have h1 : (2 : ℝ) * (8 : ℝ) ^ l ≤ (16 : ℝ) ^ (C2Blk * (k + 1) + 1) := by
                  calc _ ≤ (16 : ℝ) * (16 : ℝ) ^ l := mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) l) (by positivity) (by norm_num)
                    _ = (16 : ℝ) ^ (l + 1) := by rw [pow_succ]; ring
                    _ ≤ (16 : ℝ) ^ (C2Blk * (k + 1) + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
                have h8 : (1 / 8 : ℝ) ^ l * (8 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
                have h2 : (1 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ l * (16 : ℝ) ^ (C2Blk * (k + 1) + 1) := by
                  calc (1 : ℝ) = (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ l * (2 * (8 : ℝ) ^ l) := by
                        linear_combination (-h8)
                    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
                exact le_mul_of_one_le_left (by linarith [u1Blk_ge1 k]) h2
            _ = _ := by ring
        · -- Coefficient bound for C1: `|R_EJ(z)| ≤ 1` when `r = 0`
          dsimp only [cInt]
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (n:ℝ)^(-(1:ℝ)/4)),
            Finset.abs_prod, Finset.prod_eq_one fun e _ => hbb.2.1 e, mul_one]
          have hR0 : |R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J 0 ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))| ≤ 1 := by
            simp only [R_EJ, elemSymR, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty,
              Nat.cast_one, div_one, one_mul, mul_one]
            have hx0 : 0 ≤ (n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ) := by positivity
            exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one ((n:ℝ)/((J.prod (mBlk K):ℕ):ℝ))], by linarith [Nat.floor_le hx0]⟩
          calc _ ≤ (n : ℝ) ^ (-(1:ℝ)/4) * 1 := by gcongr
            _ = (n : ℝ) ^ (-(1:ℝ)/4) := mul_one _
            _ ≤ (uCutBlk k * N ^ l) ^ (-(1:ℝ)/4) :=
                Real.rpow_le_rpow_of_nonpos (mul_pos (lt_of_lt_of_le zero_lt_one (uCutBlk_ge1 k)) (pow_pos hb.hN_pos l)) hn_big (by norm_num)
            _ = (uCutBlk k) ^ (-(1:ℝ)/4) * N ^ (-(l : ℝ) /4) := by
                rw [Real.mul_rpow (by linarith [uCutBlk_ge1 k]) (by positivity), ← Real.rpow_natCast N l, ← Real.rpow_mul hb.hN_pos.le]; congr 2; ring
    · simp only [hcond, false_and, ite_false]
      have hz : probE (qBlk K k) (fun _ => (0 : ℝ)) = 0 := by
        simpa using probE_const_mul (qBlk K k) (0 : ℝ) (fun _ => (1 : ℝ))
      rw [hz]; positivity
  dsimp only
  rw [probE_sum]
  have hsum1 : ∑ l ∈ Finset.Ico 1 D0, probE (qBlk K k) (fun ω =>
      ∑ r ∈ Finset.range (D0 - l), ∑ n ∈ Finset.Icc 1 ⌊N ^ (2 * (l + r) + 1)⌋₊,
        if (C2Blk * (k + 1) ≤ l ∨ 1 ≤ r ∨ uCutBlk k * N ^ l ≤ (n : ℝ)) ∧
          tIntBlk k l r ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            cInt l r n J * ∏ e ∈ J, etaE (qBlk K k) e ω|
        then 1 else 0) ≤
      ∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l), (N ^ (-(5 : ℝ))) ^ (l + r) := by
    refine Finset.sum_le_sum fun l hl => ?_
    rw [probE_sum]; refine Finset.sum_le_sum fun r hr => ?_
    rw [probE_sum]
    refine (Finset.sum_le_sum (hpt l hl r hr)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
    calc (⌊N ^ (2 * (l + r) + 1)⌋₊ : ℝ) * N ^ (-(8 : ℝ) * ((l + r : ℕ) : ℝ))
        ≤ N ^ (2 * (l + r) + 1) * N ^ (-(8 : ℝ) * ((l + r : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
      _ = N ^ (1 - 6 * ((l + r : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast N (2 * (l + r) + 1), ← Real.rpow_add hb.hN_pos]; congr 1; push_cast; ring
      _ ≤ N ^ (-(5 : ℝ) * ((l + r : ℕ) : ℝ)) := by
          have hlr1 : (1 : ℝ) ≤ ((l + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l + r)
          exact Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by linarith)
      _ = (N ^ (-(5 : ℝ))) ^ (l + r) := by rw [← Real.rpow_natCast _ (l + r), ← Real.rpow_mul hb.hN_pos.le]
  have hN5 : N ^ (-(5 : ℝ)) ≤ 1 / 80 := by
    rw [Real.rpow_neg hb.hN_pos.le, one_div (80 : ℝ)]
    exact inv_anti₀ (by norm_num) ((by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)] : (80:ℝ) ≤ N).trans
      ((Real.rpow_one N).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by norm_num : (1:ℝ) ≤ 5))))
  exact hsum1.trans ((double_sum_geom_le (by positivity) (by linarith) D0).trans (by linarith))

end Quarter
