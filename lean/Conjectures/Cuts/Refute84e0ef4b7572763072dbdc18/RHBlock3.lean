import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHBlock3PA
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHBlock3PB

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

set_option maxHeartbeats 600000 in
/-- Main single-block bound on `|R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r z|` for ALL `z ≥ 0` and `1 ≤ r`. -/
lemma R_EJ_blk_bound (hRH : RiemannHypothesis) {K k : ℕ}
    (hK : Real.exp 20000 ≤ (K : ℝ))
    (hk_big : 10 ^ 100 * ((k + 1 : ℕ) : ℝ) ^ 52 ≤ (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 3)
    {J : Finset (BlkIdx K)} (hJ : J.card ≤ D0Blk K k) {r : ℕ} (hr : 1 ≤ r)
    {z : ℝ} (hz : 0 ≤ z) :
    |R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r z| ≤
      z ^ ((1:ℝ)/100) * (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ (-(1:ℝ)/2 * (r : ℝ)) := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  have hL_ge : 40000 ≤ L := hb.hlogN
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hkp_L : kp ≤ L := by
    by_contra hgt; push Not at hgt
    have h1 : L ^ 3 < kp ^ 3 := pow_lt_pow_left₀ hgt hL_pos.le (by norm_num)
    have h2 : kp ^ 3 ≤ kp ^ 52 := pow_le_pow_right₀ hkp1 (by norm_num)
    have h3 : kp ^ 52 ≤ 10 ^ 100 * kp ^ 52 := le_mul_of_one_le_left (by positivity) (by norm_num)
    linarith
  have hqb := q_bounds hRH hK hkp_L
  have hbb := blk_basic_bounds hK
  have hes := elemSym_blk_bounds hRH hK hkp_L hJ hr
  have hL_le_N : L ≤ N := by linarith [Real.log_le_sub_one_of_pos hb.hN_pos]
  by_cases hz0 : z = 0
  · subst hz0; simp [R_EJ]
  have hz_pos : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
  -- Case 1: z < N^r
  by_cases hsm : z < N ^ r
  · have hfl0 : ∀ I ∈ (Finset.univ \ J).powersetCard r, ⌊z / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ = 0 := fun I hI => by
      have hm_ge : N ^ r ≤ ((I.prod (mBlk K) : ℕ) : ℝ) := by
        rw [Nat.cast_prod]
        calc N ^ r = ∏ _e ∈ I, N := by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hI).2]
          _ ≤ ∏ e ∈ I, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
      exact Nat.floor_eq_zero.mpr ((div_lt_one (lt_of_lt_of_le (pow_pos hb.hN_pos r) hm_ge)).mpr (lt_of_lt_of_le hsm hm_ge))
    have hRE : R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r z = -z * elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r := by
      unfold R_EJ; rw [Finset.sum_eq_zero fun I hI => by rw [hfl0 I hI]; simp]; ring
    rw [hRE, neg_mul, abs_neg, abs_mul, abs_of_pos hz_pos]
    have hnorm : |elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r| ≤
        (Real.exp 2 / N ^ ((5:ℝ)/4)) ^ r := by
      have h := hes.hs1; rwa [elemSym_one_eq_ofReal, Complex.norm_real, Real.norm_eq_abs] at h
    have hz99 : z ^ ((99:ℝ)/100) ≤ N ^ ((99:ℝ)/100 * (r : ℝ)) :=
      (Real.rpow_le_rpow hz_pos.le hsm.le (by norm_num)).trans_eq
        (by rw [← Real.rpow_natCast N r, ← Real.rpow_mul hb.hN_pos.le, show ((K ^ 2 : ℕ) : ℝ) = N from rfl]; ring_nf)
    have hbase : Real.exp 2 * N ^ (-(13:ℝ)/50) ≤ L ^ (-(1:ℝ)/2) := by
      have he2 : Real.exp 2 ≤ 10 := by
        calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 2
          _ ≤ 10 := by norm_num
      have hL_half : L ^ ((1:ℝ)/2) ≤ N ^ ((1:ℝ)/10) := by
        have h1 : L ≤ N ^ ((1:ℝ)/5) := by
          have hl := log_pow_le_rpow hb.hN_ge1 (k := 1) (by norm_num) (α := 1 / 10) (by norm_num)
          simp only [pow_one, Nat.cast_one] at hl
          have h10 : (10 : ℝ) ≤ N ^ ((1:ℝ)/10) := by
            have := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/10)
            rw [← Real.exp_mul] at this; exact (by linarith [Real.add_one_le_exp (4000 : ℝ)] : (10:ℝ) ≤ Real.exp (40000 * (1/10))).trans this
          calc L ≤ 10 * N ^ ((1:ℝ)/10) := by linarith
            _ ≤ N ^ ((1:ℝ)/10) * N ^ ((1:ℝ)/10) := by gcongr
            _ = N ^ ((1:ℝ)/5) := by rw [← Real.rpow_add hb.hN_pos]; exact congrArg₂ (· ^ ·) rfl (by norm_num)
        exact (Real.rpow_le_rpow hL_pos.le h1 (by norm_num)).trans_eq (by rw [← Real.rpow_mul hb.hN_pos.le]; exact congrArg₂ (· ^ ·) rfl (by norm_num))
      have h10N : (10 : ℝ) ≤ N ^ ((4:ℝ)/25) := by
        have := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 4/25)
        rw [← Real.exp_mul] at this; exact (by linarith [Real.add_one_le_exp (6400 : ℝ)] : (10:ℝ) ≤ Real.exp (40000 * (4/25))).trans this
      rw [show L ^ (-(1:ℝ)/2) = (L ^ ((1:ℝ)/2))⁻¹ by rw [show -(1:ℝ)/2 = -((1:ℝ)/2) by ring, Real.rpow_neg hL_pos.le]]
      have hmul : Real.exp 2 * N ^ (-(13:ℝ)/50) * L ^ ((1:ℝ)/2) ≤ 1 := by
        calc Real.exp 2 * N ^ (-(13:ℝ)/50) * L ^ ((1:ℝ)/2) ≤ 10 * N ^ (-(13:ℝ)/50) * N ^ ((1:ℝ)/10) := by gcongr
          _ ≤ N ^ ((4:ℝ)/25) * N ^ (-(13:ℝ)/50) * N ^ ((1:ℝ)/10) := by gcongr
          _ = 1 := by rw [← Real.rpow_add hb.hN_pos, ← Real.rpow_add hb.hN_pos, show (4:ℝ)/25 + -(13:ℝ)/50 + (1:ℝ)/10 = 0 by norm_num, Real.rpow_zero]
      have hinv := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (Real.rpow_nonneg hL_pos.le ((1:ℝ)/2)))
      rwa [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hL_pos _).ne', mul_one, one_mul] at hinv
    calc z * |elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r|
        = z ^ ((1:ℝ)/100) * (z ^ ((99:ℝ)/100) * |elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r|) := by
          rw [← mul_assoc, ← Real.rpow_add hz_pos]; norm_num
      _ ≤ z ^ ((1:ℝ)/100) * (N ^ ((99:ℝ)/100 * (r : ℝ)) * (Real.exp 2 / N ^ ((5:ℝ)/4)) ^ r) := by gcongr
      _ = z ^ ((1:ℝ)/100) * (Real.exp 2 * N ^ (-(13:ℝ)/50)) ^ r := by
          congr 1
          have hNr : N ^ ((99:ℝ)/100 * (r : ℝ)) = (N ^ ((99:ℝ)/100)) ^ r := by
            rw [← Real.rpow_natCast (N ^ ((99:ℝ)/100)) r, ← Real.rpow_mul hb.hN_pos.le]
          rw [hNr, div_pow, ← mul_div_assoc, mul_comm _ ((Real.exp 2)^r), mul_div_assoc, ← div_pow, ← mul_pow]
          congr 2; rw [← Real.rpow_sub hb.hN_pos]; exact congrArg₂ (· ^ ·) rfl (by norm_num)
      _ ≤ z ^ ((1:ℝ)/100) * (L ^ (-(1:ℝ)/2)) ^ r := by gcongr
      _ = z ^ ((1:ℝ)/100) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hL_pos.le]
  push Not at hsm
  -- Case 2: trivial bound wins when M_cut^r ≤ z^(1/100)
  by_cases hlg : (3 * Real.exp 1 * kp * N ^ ((1:ℝ)/50) / ((r : ℝ) * Real.sqrt L)) ^ r ≤ z ^ ((1:ℝ)/100)
  · have htriv : |R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r z| ≤ (3 * Real.exp 1 * kp * N ^ ((1:ℝ)/50) / ((r : ℝ) * L)) ^ r := by
      have heq : R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r z =
          ∑ I ∈ (Finset.univ \ J).powersetCard r,
            (∏ e ∈ I, (qBlk K k e * sgnBlk K e)) *
            ((⌊z / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - z / ((I.prod (mBlk K) : ℕ) : ℝ)) := by
        unfold R_EJ elemSymR; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun I _ => by rw [Finset.prod_div_distrib, Nat.cast_prod]; ring
      rw [heq]
      have hsum1 : |∑ I ∈ (Finset.univ \ J).powersetCard r,
            (∏ e ∈ I, (qBlk K k e * sgnBlk K e)) *
            ((⌊z / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - z / ((I.prod (mBlk K) : ℕ) : ℝ))| ≤
          ∑ I ∈ (Finset.univ \ J).powersetCard r, ∏ e ∈ I, qBlk K k e :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => by
          rw [abs_mul, Finset.abs_prod]
          have hp : ∏ e ∈ I, |qBlk K k e * sgnBlk K e| = ∏ e ∈ I, qBlk K k e :=
            Finset.prod_congr rfl fun e _ => by
              rw [abs_mul, abs_of_nonneg (hqb.hq01 e).1, hbb.2.1 e, mul_one]
          rw [hp]
          have hx0 : 0 ≤ z / ((I.prod (mBlk K) : ℕ) : ℝ) := div_nonneg hz_pos.le (Nat.cast_nonneg _)
          have hfl_bd : |(⌊z / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - z / ((I.prod (mBlk K) : ℕ) : ℝ)| ≤ 1 :=
            abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (z / ((I.prod (mBlk K) : ℕ) : ℝ))],
              by linarith [Nat.floor_le hx0]⟩
          exact mul_le_of_le_one_right (Finset.prod_nonneg fun e _ => (hqb.hq01 e).1) hfl_bd)
      have hsum2 : ∑ I ∈ (Finset.univ \ J).powersetCard r, ∏ e ∈ I, qBlk K k e ≤
          (3 * kp * N ^ ((1:ℝ)/50) / L) ^ r / (r.factorial : ℝ) :=
        (sum_prod_le_pow_div_fact (Finset.univ \ J) (qBlk K k) (fun e => (hqb.hq01 e).1) r).trans
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun e _ => (hqb.hq01 e).1)
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => (hqb.hq01 e).1).trans
              (hqb.hsum_all.trans ((mul_le_mul_of_nonneg_left hqb.hM_le (by norm_num)).trans_eq (by ring)))) r) (by positivity))
      have hfac_lb : ((r : ℝ) / Real.exp 1) ^ r ≤ (r.factorial : ℝ) := by
        have hf : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ (Real.exp 1) ^ r := by
          simpa [Real.exp_nat_mul] using Real.pow_div_factorial_le_exp (r : ℝ) (by positivity) r
        rw [div_pow, div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ (by positivity)] at hf; linarith
      calc |∑ I ∈ (Finset.univ \ J).powersetCard r,
            (∏ e ∈ I, (qBlk K k e * sgnBlk K e)) *
            ((⌊z / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - z / ((I.prod (mBlk K) : ℕ) : ℝ))|
          ≤ (3 * kp * N ^ ((1:ℝ)/50) / L) ^ r / (r.factorial : ℝ) := hsum1.trans hsum2
        _ ≤ (3 * kp * N ^ ((1:ℝ)/50) / L) ^ r / ((r : ℝ) / Real.exp 1) ^ r :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_lb
        _ = (3 * Real.exp 1 * kp * N ^ ((1:ℝ)/50) / ((r : ℝ) * L)) ^ r := by rw [← div_pow]; congr 1; field_simp
    refine htriv.trans ?_
    have hsplit : (3 * Real.exp 1 * kp * N ^ ((1:ℝ)/50) / ((r : ℝ) * L)) ^ r =
        (3 * Real.exp 1 * kp * N ^ ((1:ℝ)/50) / ((r : ℝ) * Real.sqrt L)) ^ r * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
      rw [show L ^ (-(1:ℝ)/2 * (r : ℝ)) = (Real.sqrt L)⁻¹ ^ r by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hL_pos.le, ← Real.rpow_natCast _ r, ← Real.rpow_mul hL_pos.le]; congr 1; ring,
        ← mul_pow]
      congr 1; have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
      field_simp [(Real.sqrt_pos.mpr hL_pos).ne', hr_pos.ne']; rw [Real.sq_sqrt hL_pos.le]
    rw [hsplit]; exact mul_le_mul_of_nonneg_right hlg (by positivity)
  -- Case 3: Main Perron case
  push Not at hlg
  have hPartA := R_EJ_blk_partA hRH hK hk_big hJ hr hsm hlg
  have hPartB := R_EJ_blk_partB hRH hK hk_big hJ hr hsm hlg
  have hprod_pos : ∀ I : Finset (BlkIdx K), (0 : ℝ) < (I.prod (mBlk K) : ℕ) := fun I => by
    exact_mod_cast Finset.prod_pos fun e _ => by
      have : (1:ℝ) ≤ mBlk K e := hb.hN_ge1.trans (hbb.1 e).1; exact_mod_cast (show (0:ℝ) < mBlk K e by linarith)
  set Δ0 : ℝ := z ^ (-(99:ℝ)/100)
  have hΔ0 : 0 < Δ0 := by positivity
  set S_step : ℝ := ∑ I ∈ (Finset.univ \ J).powersetCard r,
    (∏ e ∈ I, (qBlk K k e * sgnBlk K e)) *
      ∑ j ∈ Finset.Icc 1 ⌊(z / ((I.prod (mBlk K) : ℕ) : ℝ)) * Real.exp (2 * Δ0)⌋₊,
        step2 Δ0 (Real.log (z / ((I.prod (mBlk K) : ℕ) : ℝ)) - Real.log (j : ℝ))
  set S_box : ℝ := ∑ I ∈ (Finset.univ \ J).powersetCard r,
    (∏ e ∈ I, qBlk K k e) *
      ∑ j ∈ Finset.Icc 1 ⌊(z / ((I.prod (mBlk K) : ℕ) : ℝ)) * Real.exp (4 * Δ0)⌋₊,
        boxcar4 Δ0 (Real.log (z / ((I.prod (mBlk K) : ℕ) : ℝ)) - Real.log (j : ℝ))
  have hRE_split : |R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r z| ≤
      |S_step - z * elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r| + 12 * Δ0 * S_box := by
    have hdiff_s : |∑ I ∈ (Finset.univ \ J).powersetCard r, (∏ e ∈ I, (qBlk K k e * sgnBlk K e)) *
        (⌊z / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - S_step| ≤ 12 * Δ0 * S_box := by
      dsimp only [S_step, S_box]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
      rw [← mul_sub, abs_mul, Finset.abs_prod, abs_sub_comm]
      have hp : ∏ e ∈ I, |qBlk K k e * sgnBlk K e| = ∏ e ∈ I, qBlk K k e :=
        Finset.prod_congr rfl fun e _ => by
          rw [abs_mul, abs_of_nonneg (hqb.hq01 e).1, hbb.2.1 e, mul_one]
      rw [hp, mul_left_comm (12 * Δ0)]
      exact mul_le_mul_of_nonneg_left (abs_floor_sub_step2_sum_le (div_pos hz_pos (hprod_pos I)) hΔ0)
        (Finset.prod_nonneg fun e _ => (hqb.hq01 e).1)
    unfold R_EJ
    have htri := abs_add_le
      ((∑ I ∈ (Finset.univ \ J).powersetCard r, (∏ e ∈ I, (qBlk K k e * sgnBlk K e)) *
          (⌊z / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ)) - S_step)
      (S_step - z * elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r)
    rw [sub_add_sub_cancel] at htri; linarith
  linarith

end BH04
end
