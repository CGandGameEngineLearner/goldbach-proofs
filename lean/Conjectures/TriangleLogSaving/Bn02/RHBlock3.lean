import Mathlib
import Conjectures.TriangleLogSaving.Bn02.RHBlock3PA
import Conjectures.TriangleLogSaving.Bn02.RHBlock3PB
import Conjectures.TriangleLogSaving.Bn02.Perron2

noncomputable section
namespace BN02
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

set_option maxHeartbeats 600000 in
/-- Main single-block bound on `|R_EJ (mBlk K) (sgnBlk K) (qBlk K ε) J r z|` for ALL `z ≥ 0` and `1 ≤ r ≤ D0Blk K ε`! -/
lemma R_EJ_blk_bound (hRH : RiemannHypothesis) {K : ℕ} {ε C_ζ : ℝ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hCζ : 1 ≤ C_ζ)
    (hζ_bd : ∀ t : ℝ, ‖riemannZeta (((1 / 2 + ε / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      C_ζ * (1 + |t|) ^ (ε / 20))
    (hK_eps : (10 : ℝ) ^ 29 / (ε / 20) ^ 6 * (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 14 ≤
      ((K ^ 2 : ℕ) : ℝ) ^ (ε / 10))
    (hK_ζ : 10 ^ 7 * C_ζ / (ε / 20) ≤ ((K ^ 2 : ℕ) : ℝ) ^ (ε / 10))
    {J : Finset (BlkIdx K)} (hJ : J.card ≤ D0Blk K ε) {r : ℕ} (hr : 1 ≤ r)
    {z : ℝ} (hz : 0 ≤ z) :
    |R_EJ (mBlk K) (sgnBlk K) (qBlk K ε) J r z| ≤
      z ^ ((1:ℝ)/5) * ((K ^ 2 : ℕ) : ℝ) ^ (-(ε / 10) * (r : ℝ)) := by
  have hb := aBox_bounds hK
  have hqb := q_bounds hRH hK hε0 hε1
  have hbb := blk_basic_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set δ0 : ℝ := ε / 20
  have hδ0 : 0 < δ0 := by dsimp only [δ0]; linarith
  have hδ1 : δ0 ≤ 1 / 4 := by dsimp only [δ0]; linarith
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hes := elemSym_blk_bounds hRH hK hε0 hε1 hK_eps hJ hr
  have hN_eps_big : 10 ^ 7 * C_ζ / δ0 ≤ N ^ (ε / 10) := hK_ζ
  have he3_le : Real.exp 3 ≤ N ^ (ε / 10) := by
    have h1 : Real.exp 3 ≤ 27 := by
      calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 3
        _ = 27 := by norm_num
    have h2 : (27 : ℝ) ≤ 10 ^ 7 * C_ζ / δ0 := by
      calc (27 : ℝ) ≤ 10 ^ 7 * 1 / (1 / 4) := by norm_num
        _ ≤ 10 ^ 7 * C_ζ / δ0 := div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hCζ (by norm_num)) hδ0 hδ1
    exact (h1.trans h2).trans hN_eps_big
  have h3_le_N10 : (3 : ℝ) ≤ N ^ ((1:ℝ)/10) := by
    have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/10)
    rw [← Real.exp_mul] at h
    exact (by linarith [Real.add_one_le_exp (4000 : ℝ)] : (3:ℝ) ≤ Real.exp (40000 * (1/10))).trans h
  have hN_eps_r : ∀ c : ℝ, 0 < c → (10 ^ 7 * C_ζ / δ0) ≤ N ^ (c * ε * (r : ℝ)) →
      10 ^ 7 * C_ζ / δ0 * N ^ (-(c + 1 / 10) * ε * (r : ℝ)) ≤ N ^ (-(ε / 10) * (r : ℝ)) := by
    intro c _ h
    calc _ ≤ N ^ (c * ε * (r : ℝ)) * N ^ (-(c + 1 / 10) * ε * (r : ℝ)) := by gcongr
      _ = N ^ (-(ε / 10) * (r : ℝ)) := by rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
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
    have hRE : R_EJ (mBlk K) (sgnBlk K) (qBlk K ε) J r z = -z * elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r := by
      unfold R_EJ; rw [Finset.sum_eq_zero fun I hI => by rw [hfl0 I hI]; simp]; ring
    rw [hRE, neg_mul, abs_neg, abs_mul, abs_of_pos hz_pos]
    have hnorm : |elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r| ≤
        (Real.exp 2 / N ^ ((4:ℝ)/5 + (9:ℝ)/10 * ε)) ^ r := by
      have h := hes.hs1; rwa [elemSym_one_eq_ofReal, Complex.norm_real, Real.norm_eq_abs] at h
    have hz45 : z ^ ((4:ℝ)/5) ≤ N ^ ((4:ℝ)/5 * (r : ℝ)) :=
      (Real.rpow_le_rpow hz_pos.le hsm.le (by norm_num)).trans_eq
        (by rw [← Real.rpow_natCast N r, ← Real.rpow_mul hb.hN_pos.le, show ((K ^ 2 : ℕ) : ℝ) = N from rfl]; ring_nf)
    calc z * |elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r|
        = z ^ ((1:ℝ)/5) * (z ^ ((4:ℝ)/5) * |elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r|) := by
          rw [← mul_assoc, ← Real.rpow_add hz_pos]; norm_num
      _ ≤ z ^ ((1:ℝ)/5) * (N ^ ((4:ℝ)/5 * (r : ℝ)) * (Real.exp 2 / N ^ ((4:ℝ)/5 + (9:ℝ)/10 * ε)) ^ r) := by gcongr
      _ = z ^ ((1:ℝ)/5) * (Real.exp 2 * N ^ (-(9:ℝ)/10 * ε)) ^ r := by
          congr 1
          have hNr : N ^ ((4:ℝ)/5 * (r : ℝ)) = (N ^ ((4:ℝ)/5)) ^ r := by
            rw [← Real.rpow_natCast (N ^ ((4:ℝ)/5)) r, ← Real.rpow_mul hb.hN_pos.le]
          rw [hNr, div_pow, ← mul_div_assoc, mul_comm _ ((Real.exp 2)^r), mul_div_assoc, ← div_pow, ← mul_pow]
          congr 2; rw [← Real.rpow_sub hb.hN_pos]; congr 1; ring
      _ ≤ z ^ ((1:ℝ)/5) * (N ^ (-(ε / 10))) ^ r := by
          gcongr
          calc Real.exp 2 * N ^ (-(9:ℝ)/10 * ε)
              ≤ N ^ (ε / 10) * N ^ (-(9:ℝ)/10 * ε) := by
                have := (Real.exp_le_exp.mpr (by norm_num : (2:ℝ) ≤ 3)).trans he3_le; gcongr
            _ = N ^ (-(4:ℝ)/5 * ε) := by rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
            _ ≤ N ^ (-(ε / 10)) := Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by linarith)
      _ = z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hb.hN_pos.le]
  push Not at hsm
  -- Case 2: trivial bound wins when N^((2/5 - 4ε/5) * r) / r^r ≤ z^(1/5)
  by_cases hlg : N ^ (((2:ℝ)/5 - 4 * ε / 5) * (r : ℝ)) / (r : ℝ) ^ r ≤ z ^ ((1:ℝ)/5)
  · have htriv : |R_EJ (mBlk K) (sgnBlk K) (qBlk K ε) J r z| ≤ (3 * Real.exp 1 * N ^ ((2:ℝ)/5 - ε) / (r : ℝ)) ^ r := by
      have heq : R_EJ (mBlk K) (sgnBlk K) (qBlk K ε) J r z =
          ∑ I ∈ (Finset.univ \ J).powersetCard r,
            (∏ e ∈ I, (qBlk K ε e * sgnBlk K e)) *
            ((⌊z / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - z / ((I.prod (mBlk K) : ℕ) : ℝ)) := by
        unfold R_EJ elemSymR; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun I _ => by rw [Finset.prod_div_distrib, Nat.cast_prod]; ring
      rw [heq]
      have hsum1 : |∑ I ∈ (Finset.univ \ J).powersetCard r,
            (∏ e ∈ I, (qBlk K ε e * sgnBlk K e)) *
            ((⌊z / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - z / ((I.prod (mBlk K) : ℕ) : ℝ))| ≤
          ∑ I ∈ (Finset.univ \ J).powersetCard r, ∏ e ∈ I, qBlk K ε e :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => by
          rw [abs_mul, Finset.abs_prod]
          have hp : ∏ e ∈ I, |qBlk K ε e * sgnBlk K e| = ∏ e ∈ I, qBlk K ε e :=
            Finset.prod_congr rfl fun e _ => by
              rw [abs_mul, abs_of_nonneg (hqb.hq01 e).1, hbb.2.1 e, mul_one]
          rw [hp]
          have hx0 : 0 ≤ z / ((I.prod (mBlk K) : ℕ) : ℝ) := div_nonneg hz_pos.le (Nat.cast_nonneg _)
          have hfl_bd : |(⌊z / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - z / ((I.prod (mBlk K) : ℕ) : ℝ)| ≤ 1 :=
            abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (z / ((I.prod (mBlk K) : ℕ) : ℝ))],
              by linarith [Nat.floor_le hx0]⟩
          exact mul_le_of_le_one_right (Finset.prod_nonneg fun e _ => (hqb.hq01 e).1) hfl_bd)
      have hsum2 : ∑ I ∈ (Finset.univ \ J).powersetCard r, ∏ e ∈ I, qBlk K ε e ≤
          (3 * N ^ ((2:ℝ)/5 - ε)) ^ r / (r.factorial : ℝ) :=
        (sum_prod_le_pow_div_fact (Finset.univ \ J) (qBlk K ε) (fun e => (hqb.hq01 e).1) r).trans
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun e _ => (hqb.hq01 e).1)
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => (hqb.hq01 e).1).trans
              (hqb.hsum_all.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)))) r) (by positivity))
      have hfac_lb : ((r : ℝ) / Real.exp 1) ^ r ≤ (r.factorial : ℝ) := by
        have hf : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ (Real.exp 1) ^ r := by
          simpa [Real.exp_nat_mul] using Real.pow_div_factorial_le_exp (r : ℝ) (by positivity) r
        rw [div_pow, div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ (by positivity)] at hf; linarith
      calc |∑ I ∈ (Finset.univ \ J).powersetCard r,
            (∏ e ∈ I, (qBlk K ε e * sgnBlk K e)) *
            ((⌊z / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - z / ((I.prod (mBlk K) : ℕ) : ℝ))|
          ≤ (3 * N ^ ((2:ℝ)/5 - ε)) ^ r / (r.factorial : ℝ) := hsum1.trans hsum2
        _ ≤ (3 * N ^ ((2:ℝ)/5 - ε)) ^ r / ((r : ℝ) / Real.exp 1) ^ r :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_lb
        _ = (3 * Real.exp 1 * N ^ ((2:ℝ)/5 - ε) / (r : ℝ)) ^ r := by
            rw [← div_pow]; congr 1; field_simp
    refine htriv.trans ?_
    have h3e : 3 * Real.exp 1 ≤ N ^ (ε / 10) := by
      have : (3 : ℝ) ≤ Real.exp 2 := by
        calc (3 : ℝ) ≤ 2 ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      exact (mul_le_mul_of_nonneg_right this (Real.exp_pos 1).le).trans
        ((by rw [← Real.exp_add]; norm_num : Real.exp 2 * Real.exp 1 = Real.exp 3).le.trans he3_le)
    calc (3 * Real.exp 1 * N ^ ((2:ℝ)/5 - ε) / (r : ℝ)) ^ r
        = (3 * Real.exp 1 * N ^ (-(ε / 5))) ^ r * (N ^ (((2:ℝ)/5 - 4 * ε / 5) * (r : ℝ)) / (r : ℝ) ^ r) := by
          have hNr : N ^ (((2:ℝ)/5 - 4 * ε / 5) * (r : ℝ)) / (r : ℝ) ^ r = (N ^ ((2:ℝ)/5 - 4 * ε / 5) / (r : ℝ)) ^ r := by
            rw [div_pow, ← Real.rpow_natCast (N ^ ((2:ℝ)/5 - 4 * ε / 5)) r, ← Real.rpow_mul hb.hN_pos.le]
          rw [hNr, ← mul_pow]
          refine congrArg (· ^ r) ?_
          have hpw : N ^ (-(ε / 5)) * N ^ ((2:ℝ)/5 - 4 * ε / 5) = N ^ ((2:ℝ)/5 - ε) := by
            rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
          rw [← hpw]; ring
      _ ≤ (N ^ (-(ε / 10))) ^ r * z ^ ((1:ℝ)/5) := mul_le_mul
          (pow_le_pow_left₀ (by positivity) (by
            calc 3 * Real.exp 1 * N ^ (-(ε / 5)) ≤ N ^ (ε / 10) * N ^ (-(ε / 5)) :=
                  mul_le_mul_of_nonneg_right h3e (Real.rpow_nonneg hb.hN_pos.le _)
              _ = N ^ (-(ε / 10)) := by rw [← Real.rpow_add hb.hN_pos]; congr 1; ring) r)
          hlg (by positivity) (by positivity)
      _ = z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by rw [mul_comm, ← Real.rpow_natCast _ r, ← Real.rpow_mul hb.hN_pos.le]
  -- Case 3: Main Perron case
  push Not at hlg
  have hPartA := R_EJ_blk_partA hRH hK hε0 hε1 hCζ hζ_bd hK_eps hK_ζ hJ hr hsm hlg
  have hPartB := R_EJ_blk_partB hRH hK hε0 hε1 hCζ hζ_bd hK_eps hK_ζ hJ hr hsm hlg
  have hprod_pos : ∀ I : Finset (BlkIdx K), (0 : ℝ) < (I.prod (mBlk K) : ℕ) := fun I => by
    exact_mod_cast Finset.prod_pos fun e _ => by
      have : (1:ℝ) ≤ mBlk K e := hb.hN_ge1.trans (hbb.1 e).1; exact_mod_cast (show (0:ℝ) < mBlk K e by linarith)
  set Δ0 : ℝ := z ^ (-(4:ℝ)/5)
  have hΔ0 : 0 < Δ0 := by positivity
  set S_step : ℝ := ∑ I ∈ (Finset.univ \ J).powersetCard r,
    (∏ e ∈ I, (qBlk K ε e * sgnBlk K e)) *
      ∑ k ∈ Finset.Icc 1 ⌊(z / ((I.prod (mBlk K) : ℕ) : ℝ)) * Real.exp (2 * Δ0)⌋₊,
        step2 Δ0 (Real.log (z / ((I.prod (mBlk K) : ℕ) : ℝ)) - Real.log (k : ℝ))
  set S_box : ℝ := ∑ I ∈ (Finset.univ \ J).powersetCard r,
    (∏ e ∈ I, qBlk K ε e) *
      ∑ k ∈ Finset.Icc 1 ⌊(z / ((I.prod (mBlk K) : ℕ) : ℝ)) * Real.exp (4 * Δ0)⌋₊,
        boxcar4 Δ0 (Real.log (z / ((I.prod (mBlk K) : ℕ) : ℝ)) - Real.log (k : ℝ))
  have hRE_split : |R_EJ (mBlk K) (sgnBlk K) (qBlk K ε) J r z| ≤
      |S_step - z * elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r| + 12 * Δ0 * S_box := by
    have hdiff_s : |∑ I ∈ (Finset.univ \ J).powersetCard r, (∏ e ∈ I, (qBlk K ε e * sgnBlk K e)) *
        (⌊z / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - S_step| ≤ 12 * Δ0 * S_box := by
      dsimp only [S_step, S_box]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
      rw [← mul_sub, abs_mul, Finset.abs_prod, abs_sub_comm]
      have hp : ∏ e ∈ I, |qBlk K ε e * sgnBlk K e| = ∏ e ∈ I, qBlk K ε e :=
        Finset.prod_congr rfl fun e _ => by
          rw [abs_mul, abs_of_nonneg (hqb.hq01 e).1, hbb.2.1 e, mul_one]
      rw [hp, mul_left_comm (12 * Δ0)]
      exact mul_le_mul_of_nonneg_left (abs_floor_sub_step2_sum_le (div_pos hz_pos (hprod_pos I)) hΔ0)
        (Finset.prod_nonneg fun e _ => (hqb.hq01 e).1)
    unfold R_EJ
    have htri := abs_add_le
      ((∑ I ∈ (Finset.univ \ J).powersetCard r, (∏ e ∈ I, (qBlk K ε e * sgnBlk K e)) *
          (⌊z / ((I.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ)) - S_step)
      (S_step - z * elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r)
    rw [sub_add_sub_cancel] at htri; linarith
  have hPartA' : |S_step - z * elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r| ≤
      (1 / 2 : ℝ) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := hPartA
  have hPartB' : 12 * Δ0 * S_box ≤ (1 / 2 : ℝ) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := hPartB
  linarith

end BN02
end
