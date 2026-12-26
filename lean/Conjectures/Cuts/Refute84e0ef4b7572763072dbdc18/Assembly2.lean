import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Assembly2A
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.SparseChaos2B

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction


private def blkE1 (K k : ℕ) : (BlkIdx K → Bool) → ℝ := fun ω =>
  if (∑ p : ↥(Q1Set K), if ω (Sum.inr p) then (1 : ℝ) else 0) ≤ (MBlk K k : ℝ) / 4 then 1 else 0

private def blkE2 (K k : ℕ) : (BlkIdx K → Bool) → ℝ := fun ω =>
  if (MBlk K k : ℝ) / 5 ≤ |∑ e : BlkIdx K, (1 : ℝ) * etaE (qBlk K k) e ω| then 1 else 0

private def blkE3 (K k : ℕ) : (BlkIdx K → Bool) → ℝ := fun ω =>
  if (1 / 10 : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ (-(4:ℝ)/5) ≤
      |∑ e : BlkIdx K, (sgnBlk K e / (mBlk K e : ℝ)) * etaE (qBlk K k) e ω| then 1 else 0

private def blkG (K k : ℕ) : ℕ := ⌈((k : ℝ) + 2) * ((K ^ 2 : ℕ) : ℝ)⌉₊

private def blkGridPt (K k : ℕ) (δ : ℝ) (ij : ℕ × ℕ) : ℂ :=
  (((1 / 100 : ℝ) + δ + (ij.1 : ℝ) * (((k : ℝ) + 2) / (blkG K k : ℝ)) : ℝ) : ℂ) +
  ((-((k : ℝ) + 2) + (ij.2 : ℝ) * (((k : ℝ) + 2) / (blkG K k : ℝ)) : ℝ) : ℂ) * Complex.I

private def blkGridSet (K k : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (blkG K k + 1) ×ˢ Finset.range (2 * blkG K k + 1)

private def blkE4Term (K k : ℕ) (δ : ℝ) (ij : ℕ × ℕ) (ω : BlkIdx K → Bool) : ℝ :=
  (if (1 / 2 : ℝ) ^ (k + 6) ≤
      |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-blkGridPt K k δ ij)).re) * etaE (qBlk K k) e ω|
    then 1 else 0) +
  (if (1 / 2 : ℝ) ^ (k + 6) ≤
      |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-blkGridPt K k δ ij)).im) * etaE (qBlk K k) e ω|
    then 1 else 0)

private def blkE4 (K k : ℕ) (δ : ℝ) : (BlkIdx K → Bool) → ℝ := fun ω =>
  ∑ ij ∈ blkGridSet K k, blkE4Term K k δ ij ω

private def blkCLin (K k l r : ℕ) (J : Finset (BlkIdx K)) : ℝ :=
  ((K ^ 2 : ℕ) : ℝ) ^ (-(l : ℝ) / 100) * ((∏ e ∈ J, sgnBlk K e) *
    (((K ^ 2 : ℕ) : ℝ) ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)) *
    elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r)

private def blkE5Term (K k l r : ℕ) (ω : BlkIdx K → Bool) : ℝ :=
  if tLinBlk k l r ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
      blkCLin K k l r J * ∏ e ∈ J, etaE (qBlk K k) e ω| then 1 else 0

private def blkE5 (K k : ℕ) : (BlkIdx K → Bool) → ℝ := fun ω =>
  ∑ l ∈ Finset.Ico 1 (D0Blk K k), ∑ r ∈ Finset.range (D0Blk K k - l), blkE5Term K k l r ω

private def blkCInt (K k _l r n : ℕ) (J : Finset (BlkIdx K)) : ℝ :=
  (n : ℝ) ^ (-(1:ℝ)/100) * (∏ e ∈ J, sgnBlk K e) *
    R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))

private def blkE6BigTerm (K k l r n : ℕ) (ω : BlkIdx K → Bool) : ℝ :=
  if (C2Blk * (k + 1) ≤ l ∨ 1 ≤ r ∨ uCutBlk k * ((K ^ 2 : ℕ) : ℝ) ^ l ≤ (n : ℝ)) ∧
    tIntBlk k l r ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
      blkCInt K k l r n J * ∏ e ∈ J, etaE (qBlk K k) e ω| then 1 else 0

private def blkE6Big (K k : ℕ) : (BlkIdx K → Bool) → ℝ := fun ω =>
  ∑ l ∈ Finset.Ico 1 (D0Blk K k), ∑ r ∈ Finset.range (D0Blk K k - l),
    ∑ n ∈ Finset.Icc 1 ⌊((K ^ 2 : ℕ) : ℝ) ^ (2 * (l + r) + 1)⌋₊, blkE6BigTerm K k l r n ω

private def blkE6Small (K k : ℕ) : (BlkIdx K → Bool) → ℝ := fun ω =>
  if (∀ l ∈ Finset.Ico 1 (C2Blk * (k + 1)),
      |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
        (((K ^ 2 : ℕ) : ℝ) ^ (-(l : ℝ) / 100) * ((∏ e ∈ J, sgnBlk K e) *
          (((K ^ 2 : ℕ) : ℝ) ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)))) *
        ∏ e ∈ J, etaE (qBlk K k) e ω| ≤ tLinBlk k l 0) ∧
     (∃ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * ((K ^ 2 : ℕ) : ℝ) ^ l⌋₊,
      tIntBlk k l 0 ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
        ((n : ℝ) ^ (-(1:ℝ)/100) * (∏ e ∈ J, sgnBlk K e) *
          ((⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - (n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
        ∏ e ∈ J, etaE (qBlk K k) e ω|)
  then 1 else 0

private lemma blk_E1_prob_le (hRH : RiemannHypothesis) {K k : ℕ} {δ B1_prev : ℝ}
    (hK_exp : Real.exp 20000 ≤ (K : ℝ)) (ht : BlkThresholds K k δ B1_prev) :
    probE (qBlk K k) (blkE1 K k) ≤ 1 / 10 := by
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
  have hL_pos : 0 < L := by linarith [hb.hlogN]
  have hδ_pos := ht.hδ_pos
  have hM_le := ht.hM_le; have hM_lo := ht.hM_lo; have hM_ge1000 := ht.hM_ge1000
  have hkp_L := ht.hkp_L; have hconst_le_N := ht.hconst_le_N
  have hsum_q_le : ∑ e : BlkIdx K, qBlk K k e ≤ 3 * kp * N ^ ((1:ℝ)/50) / L :=
    hqb.hsum_all.trans ((mul_le_mul_of_nonneg_left hM_le (by norm_num)).trans_eq (by ring))
  let E1 := blkE1 K k
  let S1 : Finset (BlkIdx K) := (Finset.univ : Finset (↥(Q1Set K))).image Sum.inr
  have hsum_eq : ∀ ω : BlkIdx K → Bool, (∑ e ∈ S1, if ω e then (1 : ℝ) else 0) =
      ∑ p : ↥(Q1Set K), if ω (Sum.inr p) then (1 : ℝ) else 0 := fun ω => by
    dsimp only [S1]; rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
  have hq1_eq : ∑ e ∈ S1, qBlk K k e = ∑ p : ↥(Q1Set K), qBlk K k (Sum.inr p) := by
    dsimp only [S1]; rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
  have hch := probE_chernoff_lower hqb.hq01 S1 (t := M / 4)
  have hE1_eq : E1 = fun ω => if (∑ e ∈ S1, if ω e then (1 : ℝ) else 0) ≤ M / 4 then 1 else 0 := by
    ext ω; dsimp only [E1, blkE1, M]; rw [hsum_eq ω]
  change probE (qBlk K k) E1 ≤ _
  rw [hE1_eq]; refine hch.trans ?_; rw [hq1_eq]
  have hexp_m1 : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by
    have : Real.exp (-1) ≤ 1 / 2 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  have harg : M / 4 - (1 - Real.exp (-1)) * ∑ p : ↥(Q1Set K), qBlk K k (Sum.inr p) ≤ -10 := by
    linarith [mul_le_mul hexp_m1 hqb.hq1_lo (by linarith) (by linarith)]
  refine (Real.exp_le_exp.mpr harg).trans ?_
  rw [Real.exp_neg, show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (10 : ℝ)])

private lemma blk_E2_prob_le (hRH : RiemannHypothesis) {K k : ℕ} {δ B1_prev : ℝ}
    (hK_exp : Real.exp 20000 ≤ (K : ℝ)) (ht : BlkThresholds K k δ B1_prev) :
    probE (qBlk K k) (blkE2 K k) ≤ 1 / 10 := by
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
  have hL_pos : 0 < L := by linarith [hb.hlogN]
  have hδ_pos := ht.hδ_pos
  have hM_le := ht.hM_le; have hM_lo := ht.hM_lo; have hM_ge1000 := ht.hM_ge1000
  have hkp_L := ht.hkp_L; have hconst_le_N := ht.hconst_le_N
  have hsum_q_le : ∑ e : BlkIdx K, qBlk K k e ≤ 3 * kp * N ^ ((1:ℝ)/50) / L :=
    hqb.hsum_all.trans ((mul_le_mul_of_nonneg_left hM_le (by norm_num)).trans_eq (by ring))
  let E2 := blkE2 K k
  refine (probE_chebyshev hqb.hq01 (fun _ => (1 : ℝ)) (t := M / 5) (by linarith)).trans ?_
  simp only [one_pow, mul_one]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [hqb.hsum_all]

private lemma blk_E3_prob_le (hRH : RiemannHypothesis) {K k : ℕ} {δ B1_prev : ℝ}
    (hK_exp : Real.exp 20000 ≤ (K : ℝ)) (ht : BlkThresholds K k δ B1_prev) :
    probE (qBlk K k) (blkE3 K k) ≤ 1 / 10 := by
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
  have hL_pos : 0 < L := by linarith [hb.hlogN]
  have hδ_pos := ht.hδ_pos
  have hM_le := ht.hM_le; have hM_lo := ht.hM_lo; have hM_ge1000 := ht.hM_ge1000
  have hkp_L := ht.hkp_L; have hconst_le_N := ht.hconst_le_N
  have hsum_q_le : ∑ e : BlkIdx K, qBlk K k e ≤ 3 * kp * N ^ ((1:ℝ)/50) / L :=
    hqb.hsum_all.trans ((mul_le_mul_of_nonneg_left hM_le (by norm_num)).trans_eq (by ring))
  let E3 := blkE3 K k
  have ht' : 0 < (1 / 10 : ℝ) * N ^ (-(4:ℝ)/5) := by positivity
  refine (probE_chebyshev hqb.hq01 (fun e => sgnBlk K e / (mBlk K e : ℝ)) ht').trans ?_
  have hvar : ∑ e : BlkIdx K, qBlk K k e * (sgnBlk K e / (mBlk K e : ℝ)) ^ 2 ≤ 3 * N ^ (-(99:ℝ)/50) := by
    calc _ ≤ ∑ e : BlkIdx K, qBlk K k e * N ^ (-(2:ℝ)) := by
          refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hqb.hq01 e).1
          rw [div_pow, ← sq_abs, hbb.2.1 e, one_pow]
          rw [show N ^ (-(2:ℝ)) = (N ^ (2 : ℕ))⁻¹ by rw [Real.rpow_neg hN_pos.le]; norm_cast, one_div]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hN_pos.le (hbb.1 e).1 2)
      _ = (∑ e : BlkIdx K, qBlk K k e) * N ^ (-(2:ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (3 * N ^ ((1:ℝ)/50)) * N ^ (-(2:ℝ)) := mul_le_mul_of_nonneg_right
          (hsum_q_le.trans (by
            rw [show 3 * kp * N ^ ((1:ℝ)/50) / L = 3 * (kp / L) * N ^ ((1:ℝ)/50) by ring]
            have : kp / L ≤ 1 := (div_le_one hL_pos).mpr hkp_L; nlinarith [show 0 ≤ N ^ ((1:ℝ)/50) by positivity])) (by positivity)
      _ = 3 * N ^ (-(99:ℝ)/50) := by rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
  have hden : ((1 / 10 : ℝ) * N ^ (-(4:ℝ)/5)) ^ 2 = (1 / 100 : ℝ) * N ^ (-(8:ℝ)/5) := by
    rw [mul_pow, ← Real.rpow_natCast (N ^ (-(4:ℝ)/5)) 2, ← Real.rpow_mul hN_pos.le]; norm_num
  rw [hden]
  calc _ ≤ (3 * N ^ (-(99:ℝ)/50)) / ((1 / 100 : ℝ) * N ^ (-(8:ℝ)/5)) := div_le_div_of_nonneg_right hvar (by positivity)
    _ = 300 * N ^ (-(19:ℝ)/50) := by
        rw [show N ^ (-(99:ℝ)/50) = N ^ (-(8:ℝ)/5) * N ^ (-(19:ℝ)/50) by rw [← Real.rpow_add hN_pos]; norm_num]
        have hne : N ^ (-(8:ℝ)/5) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
        field_simp; ring
    _ ≤ 1 / 10 := by
        have h3000 : (3000 : ℝ) ≤ N ^ ((19:ℝ)/50) := hconst_le_N 3000 _ (by norm_num) (by norm_num) (by norm_num)
        rw [show -(19:ℝ)/50 = -((19:ℝ)/50) by ring, Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith

set_option maxHeartbeats 600000 in
private lemma blk_E4_prob_le (hRH : RiemannHypothesis) {K k : ℕ} {δ B1_prev : ℝ}
    (hK_exp : Real.exp 20000 ≤ (K : ℝ)) (ht : BlkThresholds K k δ B1_prev) :
    probE (qBlk K k) (blkE4 K k δ) ≤ 1 / 10 := by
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
  have hL_pos : 0 < L := by linarith [hb.hlogN]
  have hδ_pos := ht.hδ_pos
  have hM_le := ht.hM_le; have hM_lo := ht.hM_lo; have hM_ge1000 := ht.hM_ge1000
  have hkp_L := ht.hkp_L; have hconst_le_N := ht.hconst_le_N
  have hsum_q_le : ∑ e : BlkIdx K, qBlk K k e ≤ 3 * kp * N ^ ((1:ℝ)/50) / L :=
    hqb.hsum_all.trans ((mul_le_mul_of_nonneg_left hM_le (by norm_num)).trans_eq (by ring))
  let G := blkG K k; let gridPt := blkGridPt K k δ; let gridSet := blkGridSet K k; let E4 := blkE4 K k δ
  have hG_pos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity : (0:ℝ) < ((k:ℝ)+2)*N))
  have hvar_bd : N ^ (2 * δ) * (∑ e : BlkIdx K, qBlk K k e * (mBlk K e : ℝ) ^ (-2 * (1 / 100 + δ))) ≤ 1 := by
    have h1 : ∑ e : BlkIdx K, qBlk K k e * (mBlk K e : ℝ) ^ (-2 * (1 / 100 + δ)) ≤
        3 * (kp / L) * N ^ (-2 * δ) := by
      calc _ ≤ ∑ e : BlkIdx K, qBlk K k e * N ^ (-2 * (1 / 100 + δ)) :=
            Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hN_pos (hbb.1 e).1 (by linarith)) (hqb.hq01 e).1
        _ = (∑ e : BlkIdx K, qBlk K k e) * N ^ (-2 * (1 / 100 + δ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (3 * kp * N ^ ((1:ℝ)/50) / L) * N ^ (-2 * (1 / 100 + δ)) := mul_le_mul_of_nonneg_right hsum_q_le (by positivity)
        _ = 3 * (kp / L) * (N ^ ((1:ℝ)/50) * N ^ (-2 * (1 / 100 + δ))) := by ring
        _ = 3 * (kp / L) * N ^ (-2 * δ) := by rw [← Real.rpow_add hN_pos]; congr 2; ring
    have h3kp : 3 * (kp / L) ≤ 1 := by
      have h1' := hk_big_of_log_ge ht.hlog
      have h3 : 3 * kp ≤ L := by
        by_contra hc; push Not at hc
        have : L ^ 3 < (3 * kp) ^ 3 := pow_lt_pow_left₀ hc hL_pos.le (by norm_num)
        have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
        have : (3 * kp) ^ 3 ≤ 27 * kp ^ 52 := by
          rw [mul_pow]
          exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hkp1 (by norm_num)) (pow_nonneg (by linarith) 3) (by norm_num)
        linarith [show 27 * kp ^ 52 ≤ 10 ^ 100 * kp ^ 52 by linarith [show 0 ≤ kp ^ 52 by positivity]]
      rw [mul_div_assoc', div_le_one hL_pos]; exact h3
    calc _ ≤ N ^ (2 * δ) * (3 * (kp / L) * N ^ (-2 * δ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 3 * (kp / L) * (N ^ (2 * δ) * N ^ (-2 * δ)) := by ring
      _ = 3 * (kp / L) := by rw [← Real.rpow_add hN_pos]; norm_num
      _ ≤ 1 := h3kp
  have hlam_t : 3 * L + 11 ≤ N ^ δ * (1 / 2 : ℝ) ^ (k + 6) := by
    have hlp := log_pow_le_rpow hN_ge1 (k := 1) (by norm_num) (α := δ / 2) (by linarith)
    simp only [pow_one, Nat.cast_one] at hlp
    have h1 : 3 * L + 11 ≤ (6 * ((k : ℝ) + 10) + 11) * N ^ (δ / 2) := by
      have h1' : 1 ≤ N ^ (δ / 2) := Real.one_le_rpow hN_ge1 (by linarith)
      have h2' : 1 / (δ / 2) = 2 * ((k : ℝ) + 10) := by rw [ht.hδ_eq]; field_simp
      rw [h2'] at hlp; nlinarith
    have h2 : (6 * ((k : ℝ) + 10) + 11) * (2 : ℝ) ^ (k + 6) ≤ N ^ (δ / 2) := by
      have hlog_ge : (10 : ℝ) ^ 50 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4 ≤ L := by
        refine le_trans ?_ ht.hlog; unfold logThresholdBlk
        rw [show (1 / etaScaleBlk k) ^ 4 = 1 / (etaScaleBlk k) ^ 4 by rw [div_pow, one_pow], mul_one_div]
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg (etaScaleBlk_pos k).le 4)
        have hu : 1 ≤ (uCutBlk k) ^ 4 := one_le_pow₀ (uCutBlk_ge1 k)
        have hkp_nn : 0 ≤ kp ^ 52 := pow_nonneg (by dsimp only [kp]; positivity) 52
        have h1' : (10 : ℝ) ^ 50 * 1 ≤ (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 :=
          mul_le_mul_of_nonneg_left hu (by norm_num)
        calc (10 : ℝ) ^ 50 * kp ^ 52 = (10 : ℝ) ^ 50 * 1 * kp ^ 52 := by ring
          _ ≤ (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 := mul_le_mul_of_nonneg_right h1' hkp_nn
      have he_ge : (2 : ℝ) ^ (k + 6) ≤ 1 / etaScaleBlk k := by
        unfold etaScaleBlk; rw [one_div, one_div, inv_inv]
        rw [show (2 : ℝ) ^ (k + 6) = 16 * (2 : ℝ) ^ (k + 2) by ring]; linarith [pow_pos (by norm_num : (0:ℝ) < 2) (k + 2)]
      have hlin : (6 * ((k : ℝ) + 10) + 11) * (2 : ℝ) ^ (k + 6) ≤ (δ / 2) * L := by
        rw [ht.hδ_eq, show 1 / ((k : ℝ) + 10) / 2 * L = L / (2 * ((k : ℝ) + 10)) by
          have hk10 : (k : ℝ) + 10 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          field_simp [hk10], le_div_iff₀ (by positivity)]
        have h1' : (2 * ((k : ℝ) + 10)) * (6 * ((k : ℝ) + 10) + 11) ≤ (10 : ℝ) ^ 50 * kp ^ 52 := by
          have hk2 : (k : ℝ) + 10 ≤ 10 * kp := by dsimp only [kp]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
          have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
          have hkp2 : kp ^ 2 ≤ kp ^ 52 := pow_le_pow_right₀ hkp1 (by norm_num)
          calc _ ≤ (20 * kp) * (71 * kp) := by nlinarith
            _ = 1420 * kp ^ 2 := by ring
            _ ≤ (10 : ℝ) ^ 50 * kp ^ 52 := by gcongr; norm_num
        have h2' : (2 : ℝ) ^ (k + 6) ≤ (1 / etaScaleBlk k) ^ 4 :=
          he_ge.trans (le_self_pow₀ (by
            have : (1:ℝ) ≤ (2:ℝ)^(k+6) := one_le_pow₀ (by norm_num); linarith) (by norm_num))
        calc _ = (2 * ((k : ℝ) + 10)) * (6 * ((k : ℝ) + 10) + 11) * (2 : ℝ) ^ (k + 6) := by ring
          _ ≤ (10 : ℝ) ^ 50 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4 := by gcongr
          _ ≤ L := hlog_ge
      calc _ ≤ (δ / 2) * L := hlin
        _ ≤ Real.exp ((δ / 2) * L) := by linarith [Real.add_one_le_exp ((δ / 2) * L)]
        _ = N ^ (δ / 2) := by rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    have hmul : (3 * L + 11) * (2 : ℝ) ^ (k + 6) ≤ N ^ δ := by
      calc _ ≤ ((6 * ((k : ℝ) + 10) + 11) * N ^ (δ / 2)) * (2 : ℝ) ^ (k + 6) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((6 * ((k : ℝ) + 10) + 11) * (2 : ℝ) ^ (k + 6)) * N ^ (δ / 2) := by ring
        _ ≤ N ^ (δ / 2) * N ^ (δ / 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = N ^ δ := by rw [← Real.rpow_add hN_pos]; congr 1; ring
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact hmul
  have hpt_bd : ∀ ij ∈ gridSet,
      probE (qBlk K k) (fun ω =>
        (if (1 / 2 : ℝ) ^ (k + 6) ≤
            |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).re) * etaE (qBlk K k) e ω| then 1 else 0) +
        (if (1 / 2 : ℝ) ^ (k + 6) ≤
            |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).im) * etaE (qBlk K k) e ω| then 1 else 0)) ≤
        4 * Real.exp (-(3 * L + 10)) := fun ij _ => by
    have hre_ge : 1 / 100 + δ ≤ (gridPt ij).re := by
      dsimp only [gridPt, blkGridPt]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, mul_zero, Complex.ofReal_im, mul_one, sub_self, add_zero]
      linarith [show 0 ≤ (ij.1 : ℝ) * (((k : ℝ) + 2) / (G : ℝ)) by positivity]
    have hbd_fn : ∀ (f : BlkIdx K → ℝ), (∀ e, |f e| ≤ (mBlk K e : ℝ) ^ (-(1 / 100 + δ))) →
        probE (qBlk K k) (fun ω => if (1 / 2 : ℝ) ^ (k + 6) ≤ |∑ e, f e * etaE (qBlk K k) e ω| then 1 else 0) ≤
          2 * Real.exp (-(3 * L + 10)) := fun f hf => by
      have hlam_bd : ∀ e : BlkIdx K, |N ^ δ * f e| ≤ 1 := fun e => by
        rw [abs_mul, abs_of_pos (by positivity)]
        calc N ^ δ * |f e| ≤ N ^ δ * (mBlk K e : ℝ) ^ (-(1 / 100 + δ)) := mul_le_mul_of_nonneg_left (hf e) (by positivity)
          _ ≤ N ^ δ * N ^ (-(1 / 100 + δ)) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hN_pos (hbb.1 e).1 (by linarith)) (by positivity)
          _ = N ^ (-(1:ℝ)/100) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
      refine (probE_bernstein_abs hqb.hq01 f (lam := N ^ δ) (t := (1 / 2 : ℝ) ^ (k + 6)) (by positivity) hlam_bd).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      have hsq : ∑ e : BlkIdx K, qBlk K k e * f e ^ 2 ≤
          ∑ e : BlkIdx K, qBlk K k e * (mBlk K e : ℝ) ^ (-2 * (1 / 100 + δ)) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (hf e) 2; rw [sq_abs] at h1
          refine h1.trans_eq ?_
          have hm_pos : (0 : ℝ) < mBlk K e := lt_of_lt_of_le hN_pos (hbb.1 e).1
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm_pos.le]; congr 1; ring) (hqb.hq01 e).1
      have hv1 : (N ^ δ) ^ 2 * ∑ e : BlkIdx K, qBlk K k e * f e ^ 2 ≤ 1 := by
        rw [show (N ^ δ) ^ 2 = N ^ (2 * δ) by rw [← Real.rpow_natCast (N ^ δ) 2, ← Real.rpow_mul hN_pos.le]; congr 1; ring]
        exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hvar_bd
      linarith
    have hnorm_e : ∀ e : BlkIdx K, ‖(mBlk K e : ℂ) ^ (-gridPt ij)‖ ≤ (mBlk K e : ℝ) ^ (-(1 / 100 + δ)) := fun e => by
      have hm_pos : 0 < mBlk K e := by
        have : (1 : ℝ) ≤ mBlk K e := hN_ge1.trans (hbb.1 e).1; exact_mod_cast (show (0:ℝ) < mBlk K e by linarith)
      rw [Complex.norm_natCast_cpow_of_pos hm_pos, Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le (hN_ge1.trans (hbb.1 e).1) (by linarith)
    have h1 := hbd_fn (fun e => sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).re) fun e => by
      rw [abs_mul, hbb.2.1 e, one_mul]; exact (Complex.abs_re_le_norm _).trans (hnorm_e e)
    have h2 := hbd_fn (fun e => sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).im) fun e => by
      rw [abs_mul, hbb.2.1 e, one_mul]; exact (Complex.abs_im_le_norm _).trans (hnorm_e e)
    rw [probE_add]; linarith
  have hcard : (gridSet.card : ℝ) ≤ N ^ 3 := by
    have hG_le : (G : ℝ) ≤ 2 * ((k : ℝ) + 2) * N := by
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ ((k : ℝ) + 2) * N by positivity)
      have : 1 ≤ ((k : ℝ) + 2) * N := by nlinarith [Nat.cast_nonneg (α := ℝ) k, hN_ge1]
      change (G : ℝ) < _ at h1; linarith
    have hc : (gridSet.card : ℝ) = ((G : ℝ) + 1) * (2 * (G : ℝ) + 1) := by
      dsimp only [gridSet, blkGridSet]; rw [Finset.card_product, Finset.card_range, Finset.card_range]; push_cast; ring
    have h15 : 15 * ((k : ℝ) + 2) ^ 2 ≤ N := by
      have hkp : ((k : ℝ) + 2) ^ 2 ≤ 4 * kp ^ 2 := by dsimp only [kp]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have h1' : 60 * kp ^ 2 ≤ N := by
        have : kp ≤ L := hkp_L
        have hLN : L ≤ N ^ ((1:ℝ)/2) := by
          have := log_pow_le_rpow hN_ge1 (k := 1) (by norm_num) (α := 1/4) (by norm_num)
          simp only [pow_one, Nat.cast_one] at this
          have h4 : (4:ℝ) ≤ N ^ ((1:ℝ)/4) := by
            have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/4)
            rw [← Real.exp_mul] at h; exact (by linarith [Real.add_one_le_exp (10000:ℝ)] : (4:ℝ) ≤ Real.exp (40000*(1/4))).trans h
          calc L ≤ 4 * N ^ ((1:ℝ)/4) := by linarith
            _ ≤ N ^ ((1:ℝ)/4) * N ^ ((1:ℝ)/4) := by gcongr
            _ = N ^ ((1:ℝ)/2) := by rw [← Real.rpow_add hN_pos]; norm_num
        have h60 : (60 : ℝ) ≤ N ^ ((1:ℝ)/2) := by
          have := ht.hconst_le_N 60 (1/2) (by norm_num) (by norm_num) (by norm_num); exact this
        have hk2 : kp ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hkp_L 2
        have hL2 : L ^ 2 ≤ N := by
          have h := pow_le_pow_left₀ hL_pos.le hLN 2
          calc L ^ 2 ≤ (N ^ ((1:ℝ)/2)) ^ 2 := h
            _ = N := by rw [← Real.rpow_natCast (N ^ ((1:ℝ)/2)) 2, ← Real.rpow_mul hN_pos.le,
                show (1:ℝ)/2 * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        have hk_le : 60 * kp ^ 2 ≤ N := by
          have h1'' : kp ^ 2 ≤ N ^ ((1:ℝ)/2) := by
            calc kp ^ 2 ≤ L ^ 2 := hk2
              _ ≤ (N ^ ((1:ℝ)/4)) ^ 2 := by
                  have hL4 : L ≤ N ^ ((1:ℝ)/4) := by
                    have h1 := log_pow_le_rpow hN_ge1 (k := 1) (by norm_num) (α := 1/8) (by norm_num)
                    simp only [pow_one, Nat.cast_one] at h1
                    have h8 : (8:ℝ) ≤ N ^ ((1:ℝ)/8) := by
                      have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/8)
                      rw [← Real.exp_mul] at h; exact (by linarith [Real.add_one_le_exp (5000:ℝ)] : (8:ℝ) ≤ Real.exp (40000*(1/8))).trans h
                    calc L ≤ 8 * N ^ ((1:ℝ)/8) := by linarith
                      _ ≤ N ^ ((1:ℝ)/8) * N ^ ((1:ℝ)/8) := by gcongr
                      _ = N ^ ((1:ℝ)/4) := by rw [← Real.rpow_add hN_pos]; norm_num
                  exact pow_le_pow_left₀ hL_pos.le hL4 2
              _ = N ^ ((1:ℝ)/2) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]; norm_num
          calc 60 * kp ^ 2 ≤ N ^ ((1:ℝ)/2) * N ^ ((1:ℝ)/2) := by gcongr
            _ = N := by rw [← Real.rpow_add hN_pos]; norm_num
        exact hk_le
      linarith
    have hkN1 : 1 ≤ ((k : ℝ) + 2) * N := by nlinarith [Nat.cast_nonneg (α := ℝ) k, hN_ge1]
    rw [hc]
    calc ((G : ℝ) + 1) * (2 * (G : ℝ) + 1) ≤ (3 * ((k : ℝ) + 2) * N) * (5 * ((k : ℝ) + 2) * N) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = (15 * ((k : ℝ) + 2) ^ 2) * N ^ 2 := by ring
      _ ≤ N * N ^ 2 := mul_le_mul_of_nonneg_right h15 (by positivity)
      _ = N ^ 3 := by ring
  change probE (qBlk K k) E4 ≤ _
  rw [show E4 = fun ω => ∑ ij ∈ gridSet, ((if (1 / 2 : ℝ) ^ (k + 6) ≤ |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).re) * etaE (qBlk K k) e ω| then 1 else 0) + (if (1 / 2 : ℝ) ^ (k + 6) ≤ |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).im) * etaE (qBlk K k) e ω| then 1 else 0)) from rfl, probE_sum]
  calc _ ≤ ∑ _ij ∈ gridSet, 4 * Real.exp (-(3 * L + 10)) := Finset.sum_le_sum hpt_bd
    _ = (gridSet.card : ℝ) * (4 * Real.exp (-(3 * L + 10))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N ^ 3 * (4 * Real.exp (-(3 * L + 10))) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 * Real.exp (-10) := by
        rw [show Real.exp (-(3 * L + 10)) = Real.exp (-(3 * L)) * Real.exp (-10) by rw [← Real.exp_add]; congr 1; ring,
          Real.exp_neg, show Real.exp (3 * L) = N ^ 3 by
            rw [show (3 : ℝ) * L = Real.log (N ^ 3) by dsimp only [L]; rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]]
        field_simp
    _ ≤ 1 / 10 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
        have h40 : (40 : ℝ) ≤ Real.exp 10 := by
          calc (40 : ℝ) ≤ 2 ^ (10 : ℕ) := by norm_num
            _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 10
            _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
        linarith

set_option maxHeartbeats 1200000 in
/-- Existence of a good `Bh04` block configuration `ω` satisfying all 6 events simultaneously. -/
lemma exists_good_omega (hRH : RiemannHypothesis) {K k : ℕ} {δ B1_prev : ℝ}
    (hK_exp : Real.exp 20000 ≤ (K : ℝ))
    (ht : BlkThresholds K k δ B1_prev) :
    ∃ ω : BlkIdx K → Bool, GoodOmegaProps K k δ ω := by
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
  have hL_pos : 0 < L := by linarith [hb.hlogN]
  have hδ_pos := ht.hδ_pos
  have hM_le := ht.hM_le; have hM_lo := ht.hM_lo; have hM_ge1000 := ht.hM_ge1000
  have hkp_L := ht.hkp_L; have hconst_le_N := ht.hconst_le_N
  have hsum_q_le : ∑ e : BlkIdx K, qBlk K k e ≤ 3 * kp * N ^ ((1:ℝ)/50) / L :=
    hqb.hsum_all.trans ((mul_le_mul_of_nonneg_left hM_le (by norm_num)).trans_eq (by ring))
  let E1 := blkE1 K k
  let E2 := blkE2 K k
  let E3 := blkE3 K k
  let G := blkG K k
  let gridPt := blkGridPt K k δ
  let gridSet := blkGridSet K k
  let E4 := blkE4 K k δ
  let cLin := blkCLin K k
  let E5 := blkE5 K k
  let cInt := blkCInt K k
  let E6_big := blkE6Big K k
  let E6_small := blkE6Small K k
  have hE1 : probE (qBlk K k) E1 ≤ 1 / 10 := blk_E1_prob_le hRH hK_exp ht
  have hE2 : probE (qBlk K k) E2 ≤ 1 / 10 := blk_E2_prob_le hRH hK_exp ht
  have hE3 : probE (qBlk K k) E3 ≤ 1 / 10 := blk_E3_prob_le hRH hK_exp ht
  have hE4 : probE (qBlk K k) E4 ≤ 1 / 10 := blk_E4_prob_le hRH hK_exp ht
  have hE5 : probE (qBlk K k) E5 ≤ 1 / 10 := blk_E5_prob_le hRH hK_exp ht.hlog
  have hE6b : probE (qBlk K k) E6_big ≤ 1 / 20 := blk_E6_big_prob_le hRH hK_exp ht.hlog
  have hE6s : probE (qBlk K k) E6_small ≤ 1 / 20 := blk_E6_small_prob_le hRH hK_exp ht.hlog
  have hsum_prob : probE (qBlk K k) (fun ω => E1 ω + E2 ω + E3 ω + E4 ω + E5 ω + E6_big ω + E6_small ω) < 1 := by
    rw [probE_add, probE_add, probE_add, probE_add, probE_add, probE_add]; linarith
  have hite_nn : ∀ (P : Prop) [Decidable P], 0 ≤ (if P then (1 : ℝ) else 0) := fun P _ => by split_ifs <;> norm_num
  have hnonneg : ∀ ω, 0 ≤ E1 ω + E2 ω + E3 ω + E4 ω + E5 ω + E6_big ω + E6_small ω := fun ω => by
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (by dsimp only [E1, blkE1]; split_ifs <;> norm_num)
      (by dsimp only [E2, blkE2]; split_ifs <;> norm_num))
      (by dsimp only [E3, blkE3]; split_ifs <;> norm_num))
      (Finset.sum_nonneg fun _ _ => by dsimp only [blkE4Term]; split_ifs <;> norm_num))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [blkE5Term]; split_ifs <;> norm_num))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [blkE6BigTerm]; split_ifs <;> norm_num))
      (by dsimp only [E6_small, blkE6Small]; split_ifs <;> norm_num)
  have hlt1 : probE (qBlk K k) (fun ω => if 1 ≤ E1 ω + E2 ω + E3 ω + E4 ω + E5 ω + E6_big ω + E6_small ω then 1 else 0) < 1 := by
    have hm := probE_markov hqb.hq01 hnonneg one_pos; rw [div_one] at hm; linarith
  obtain ⟨ω, hω⟩ := probE_exists_of_lt_one hlt1
  push Not at hω
  have hE1_nn : 0 ≤ E1 ω := by dsimp only [E1, blkE1]; split_ifs <;> norm_num
  have hE2_nn : 0 ≤ E2 ω := by dsimp only [E2, blkE2]; split_ifs <;> norm_num
  have hE3_nn : 0 ≤ E3 ω := by dsimp only [E3, blkE3]; split_ifs <;> norm_num
  have hE4_nn : 0 ≤ E4 ω := Finset.sum_nonneg fun _ _ => by dsimp only [blkE4Term]; split_ifs <;> norm_num
  have hE5_nn : 0 ≤ E5 ω := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [blkE5Term]; split_ifs <;> norm_num
  have hE6b_nn : 0 ≤ E6_big ω := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [blkE6BigTerm]; split_ifs <;> norm_num
  have hE6s_nn : 0 ≤ E6_small ω := by dsimp only [E6_small, blkE6Small]; split_ifs <;> norm_num
  have hgood1 : M / 4 < ∑ p : ↥(Q1Set K), if ω (Sum.inr p) then (1 : ℝ) else 0 := by
    by_contra h; push Not at h; linarith [show E1 ω = 1 from ite_eq_left h]
  have hgood2 : |∑ e : BlkIdx K, etaE (qBlk K k) e ω| < M / 5 := by
    by_contra h; push Not at h
    have h2' : M / 5 ≤ |∑ e : BlkIdx K, (1 : ℝ) * etaE (qBlk K k) e ω| := by simpa only [one_mul] using h
    linarith [show E2 ω = 1 from ite_eq_left h2']
  have hgood3 : |∑ e : BlkIdx K, (sgnBlk K e / (mBlk K e : ℝ)) * etaE (qBlk K k) e ω| <
      (1 / 10 : ℝ) * N ^ (-(4:ℝ)/5) := by
    by_contra h; push Not at h; linarith [show E3 ω = 1 from ite_eq_left h]
  have hgood4 : ∀ ij ∈ gridSet,
      ‖∑ e : BlkIdx K, ((etaE (qBlk K k) e ω * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-gridPt ij)‖ ≤
        (1 / 2 : ℝ) ^ (k + 5) := fun ij hij => by
    have hg4_nn : ∀ p ∈ gridSet, 0 ≤ blkE4Term K k δ p ω := fun p _ => by
      dsimp only [blkE4Term]; split_ifs <;> norm_num
    have hle_ij : blkE4Term K k δ ij ω ≤ E4 ω := by
      dsimp only [E4, blkE4]
      exact Finset.single_le_sum (f := fun p => blkE4Term K k δ p ω) hg4_nn hij
    have hlt_re : |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).re) * etaE (qBlk K k) e ω| <
        (1 / 2 : ℝ) ^ (k + 6) := by
      by_contra h; push Not at h
      have hterm : (1 : ℝ) ≤ blkE4Term K k δ ij ω := by
        dsimp only [blkE4Term]; rw [ite_eq_left h]; split_ifs <;> norm_num
      linarith
    have hlt_im : |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).im) * etaE (qBlk K k) e ω| <
        (1 / 2 : ℝ) ^ (k + 6) := by
      by_contra h; push Not at h
      have hterm : (1 : ℝ) ≤ blkE4Term K k δ ij ω := by
        dsimp only [blkE4Term]; rw [ite_eq_left h]; split_ifs <;> norm_num
      linarith
    have hre_eq : (∑ e : BlkIdx K, ((etaE (qBlk K k) e ω * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-gridPt ij)).re =
        ∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).re) * etaE (qBlk K k) e ω := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun e _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
    have him_eq : (∑ e : BlkIdx K, ((etaE (qBlk K k) e ω * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-gridPt ij)).im =
        ∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).im) * etaE (qBlk K k) e ω := by
      rw [Complex.im_sum]; refine Finset.sum_congr rfl fun e _ => ?_
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
    calc _ ≤ |_| + |_| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (1 / 2 : ℝ) ^ (k + 6) + (1 / 2 : ℝ) ^ (k + 6) := by rw [hre_eq, him_eq]; linarith
      _ = (1 / 2 : ℝ) ^ (k + 5) := by ring
  have hgood5 : ∀ l ∈ Finset.Ico 1 D0, ∀ r ∈ Finset.range (D0 - l),
      |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          cLin l r J * ∏ e ∈ J, etaE (qBlk K k) e ω| ≤ tLinBlk k l r := fun l hl r hr => by
    by_contra h; push Not at h
    have hg5_nn : ∀ l' r', 0 ≤ blkE5Term K k l' r' ω := fun l' r' => by
      dsimp only [blkE5Term]; split_ifs <;> norm_num
    have h1r : blkE5Term K k l r ω ≤ ∑ r' ∈ Finset.range (D0Blk K k - l), blkE5Term K k l r' ω :=
      Finset.single_le_sum (f := fun r' => blkE5Term K k l r' ω) (fun r' _ => hg5_nn l r') hr
    have h1l : ∑ r' ∈ Finset.range (D0Blk K k - l), blkE5Term K k l r' ω ≤ E5 ω := by
      dsimp only [E5, blkE5]
      exact Finset.single_le_sum (f := fun l' => ∑ r' ∈ Finset.range (D0Blk K k - l'), blkE5Term K k l' r' ω)
        (fun l' _ => Finset.sum_nonneg fun r' _ => hg5_nn l' r') hl
    have hterm : blkE5Term K k l r ω = 1 := by dsimp only [blkE5Term]; exact ite_eq_left h.le
    linarith
  have hC2_lt_D0 : C2Blk * (k + 1) ≤ D0 := by
    have h1 : ((C2Blk * (k + 1) : ℕ) : ℝ) ≤ L := by
      have hC2 : ((C2Blk * (k + 1) : ℕ) : ℝ) = (10 : ℝ) ^ 8 * kp := by unfold C2Blk; dsimp only [kp]; push_cast; ring
      have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
      have he1 : 1 ≤ 1 / etaScaleBlk k := by
        unfold etaScaleBlk; rw [one_div, one_div, inv_inv]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
      rw [hC2]; refine le_trans ?_ ht.hlog; unfold logThresholdBlk
      have hu : 1 ≤ (uCutBlk k) ^ 4 := one_le_pow₀ (uCutBlk_ge1 k)
      have he4 : 1 ≤ (1 / etaScaleBlk k) ^ 4 := one_le_pow₀ he1
      have hkp52 : kp ≤ kp ^ 52 := le_self_pow₀ hkp1 (by norm_num)
      calc (10 : ℝ) ^ 8 * kp = (10 : ℝ) ^ 8 * 1 * kp * 1 := by ring
        _ ≤ (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4 := by
            have h1' : (10 : ℝ) ^ 8 * 1 ≤ (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 :=
              mul_le_mul (by norm_num) hu zero_le_one (by norm_num)
            have h2' : (10 : ℝ) ^ 8 * 1 * kp ≤ (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 :=
              mul_le_mul h1' hkp52 (by linarith) (by linarith)
            exact mul_le_mul h2' he4 zero_le_one (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (pow_nonneg (by linarith) 52))
        _ = (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 / (etaScaleBlk k) ^ 4 := by
            rw [div_pow, one_pow, mul_one_div]
    have hL_N : L ≤ N ^ ((1:ℝ)/200) := by
      have hl := log_pow_le_rpow hN_ge1 (k := 1) (by norm_num) (α := 1/400) (by norm_num)
      simp only [pow_one, Nat.cast_one] at hl
      have h400 : (400 : ℝ) ≤ N ^ ((1:ℝ)/400) := by
        have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/400)
        rw [← Real.exp_mul] at h
        have h4e : (400 : ℝ) ≤ Real.exp (40000 * (1 / 400)) := by
          calc (400 : ℝ) ≤ (2 : ℝ) ^ 9 := by norm_num
            _ ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 9
            _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ Real.exp (40000 * (1 / 400)) := Real.exp_le_exp.mpr (by norm_num)
        exact h4e.trans h
      calc L ≤ 400 * N ^ ((1:ℝ)/400) := by linarith
        _ ≤ N ^ ((1:ℝ)/400) * N ^ ((1:ℝ)/400) := mul_le_mul_of_nonneg_right h400 (by positivity)
        _ = N ^ ((1:ℝ)/200) := by rw [← Real.rpow_add hN_pos]; norm_num
    have hLD : N ^ ((1:ℝ)/200) ≤ (D0 : ℝ) := by
      have hge := ht.hD0_ge
      have hnn : 0 ≤ N ^ ((1:ℝ)/200) := Real.rpow_nonneg hN_pos.le _
      linarith
    exact_mod_cast h1.trans (hL_N.trans hLD)
  have hgood6 : ∀ l ∈ Finset.Ico 1 D0, ∀ r ∈ Finset.range (D0 - l),
      ∀ n ∈ Finset.Icc 1 ⌊N ^ (2 * (l + r) + 1)⌋₊,
      |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          cInt l r n J * ∏ e ∈ J, etaE (qBlk K k) e ω| ≤ tIntBlk k l r := fun l hl r hr n hn => by
    by_cases hcond : C2Blk * (k + 1) ≤ l ∨ 1 ≤ r ∨ uCutBlk k * N ^ l ≤ (n : ℝ)
    · by_contra h; push Not at h
      have hg6_nn : ∀ l' r' n', 0 ≤ blkE6BigTerm K k l' r' n' ω := fun l' r' n' => by
        dsimp only [blkE6BigTerm]; split_ifs <;> norm_num
      have h1n : blkE6BigTerm K k l r n ω ≤
          ∑ n' ∈ Finset.Icc 1 ⌊((K ^ 2 : ℕ) : ℝ) ^ (2 * (l + r) + 1)⌋₊, blkE6BigTerm K k l r n' ω :=
        Finset.single_le_sum (f := fun n' => blkE6BigTerm K k l r n' ω) (fun n' _ => hg6_nn l r n') hn
      have h1r : ∑ n' ∈ Finset.Icc 1 ⌊((K ^ 2 : ℕ) : ℝ) ^ (2 * (l + r) + 1)⌋₊, blkE6BigTerm K k l r n' ω ≤
          ∑ r' ∈ Finset.range (D0Blk K k - l),
            ∑ n' ∈ Finset.Icc 1 ⌊((K ^ 2 : ℕ) : ℝ) ^ (2 * (l + r') + 1)⌋₊, blkE6BigTerm K k l r' n' ω :=
        Finset.single_le_sum (f := fun r' => ∑ n' ∈ Finset.Icc 1 ⌊((K ^ 2 : ℕ) : ℝ) ^ (2 * (l + r') + 1)⌋₊, blkE6BigTerm K k l r' n' ω)
          (fun r' _ => Finset.sum_nonneg fun n' _ => hg6_nn l r' n') hr
      have h1l : ∑ r' ∈ Finset.range (D0Blk K k - l),
            ∑ n' ∈ Finset.Icc 1 ⌊((K ^ 2 : ℕ) : ℝ) ^ (2 * (l + r') + 1)⌋₊, blkE6BigTerm K k l r' n' ω ≤ E6_big ω := by
        dsimp only [E6_big, blkE6Big]
        exact Finset.single_le_sum (f := fun l' => ∑ r' ∈ Finset.range (D0Blk K k - l'),
            ∑ n' ∈ Finset.Icc 1 ⌊((K ^ 2 : ℕ) : ℝ) ^ (2 * (l' + r') + 1)⌋₊, blkE6BigTerm K k l' r' n' ω)
          (fun l' _ => Finset.sum_nonneg fun r' _ => Finset.sum_nonneg fun n' _ => hg6_nn l' r' n') hl
      have hterm : blkE6BigTerm K k l r n ω = 1 := by dsimp only [blkE6BigTerm]; exact ite_eq_left ⟨hcond, h.le⟩
      linarith
    · push Not at hcond
      obtain ⟨hl_lt, hr0', hn_lt⟩ := hcond
      have hr0 : r = 0 := by omega
      subst hr0
      by_contra h; push Not at h
      have hlin_all : ∀ l' ∈ Finset.Ico 1 (C2Blk * (k + 1)),
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l',
            (N ^ (-(l' : ℝ) / 100) * ((∏ e ∈ J, sgnBlk K e) * (N ^ l' / ((J.prod (mBlk K) : ℕ) : ℝ)))) *
            ∏ e ∈ J, etaE (qBlk K k) e ω| ≤ tLinBlk k l' 0 := fun l' hl' => by
        have hl'I := Finset.mem_Ico.mp hl'
        have h := hgood5 l' (Finset.mem_Ico.mpr ⟨hl'I.1, lt_of_lt_of_le hl'I.2 hC2_lt_D0⟩) 0
          (Finset.mem_range.mpr (by have := lt_of_lt_of_le hl'I.2 hC2_lt_D0; omega))
        simpa only [cLin, blkCLin, elemSymR, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, mul_one] using h
      have hn_mem : n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ l⌋₊ :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, Nat.le_floor hn_lt.le⟩
      have hbig_n : tIntBlk k l 0 ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          ((n : ℝ) ^ (-(1:ℝ)/100) * (∏ e ∈ J, sgnBlk K e) *
            ((⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - (n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
          ∏ e ∈ J, etaE (qBlk K k) e ω| := by
        have heq_c : ∀ J : Finset (BlkIdx K), cInt l 0 n J =
            (n : ℝ) ^ (-(1:ℝ)/100) * (∏ e ∈ J, sgnBlk K e) *
              ((⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - (n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)) := fun J => by
          simp only [cInt, blkCInt, R_EJ, elemSymR, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, Nat.cast_one, div_one, one_mul, mul_one]
        simp_rw [← heq_c]; exact h.le
      have h1 : E6_small ω = 1 := by
        dsimp only [E6_small, blkE6Small]
        exact ite_eq_left ⟨hlin_all, l, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hl).1, hl_lt⟩, n, hn_mem, hbig_n⟩
      linarith
  have hcard_ω : ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) ≤ 3 * M := by
    have hsum_ind : ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) =
        (∑ e : BlkIdx K, qBlk K k e) + ∑ e : BlkIdx K, etaE (qBlk K k) e ω := by
      rw [← Finset.sum_add_distrib]
      have : ∀ e : BlkIdx K, qBlk K k e + etaE (qBlk K k) e ω = if ω e = true then (1 : ℝ) else 0 := fun e => by
        unfold etaE; cases ω e <;> simp
      simp_rw [this]; rw [Finset.sum_boole]
    have hq_28 : ∑ e : BlkIdx K, qBlk K k e ≤ (14 / 5 : ℝ) * M := by
      rw [Fintype.sum_sum_type]; linarith [hqb.hq0_hi, hqb.hq1_hi]
    linarith [(abs_lt.mp hgood2).2]
  exact ⟨ω, ⟨hgood1, hgood2, hgood3, hgood4, hgood5, hgood6, hcard_ω⟩⟩

end BH04
end
