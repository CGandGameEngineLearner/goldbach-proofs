import Mathlib
import Conjectures.TriangleLogSaving.Bn02.Assembly2A
import Conjectures.TriangleLogSaving.Bn02.RHBlock3

noncomputable section
namespace BN02
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

set_option maxHeartbeats 3000000 in
/-- Existence of a good block configuration `ω` satisfying all 6 events simultaneously. -/
lemma exists_good_omega (hRH : RiemannHypothesis) {K k : ℕ} {ε δ C_ζ B1_prev : ℝ}
    (hK_exp : Real.exp 20000 ≤ (K : ℝ)) (hCζ : 1 ≤ C_ζ)
    (hζ_bd : ∀ t : ℝ, ‖riemannZeta (((1 / 2 + ε / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_ζ * (1 + |t|) ^ (ε / 20))
    (ht : BlkThresholds K k ε δ C_ζ B1_prev) :
    ∃ ω : BlkIdx K → Bool, GoodOmegaProps K k ε δ ω := by
  have hb := aBox_bounds hK_exp
  have hqb := q_bounds hRH hK_exp ht.hε0 ht.hε1
  have hbb := blk_basic_bounds hK_exp
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set δ0 : ℝ := ε / 20
  set m_mom : ℕ := ⌈40 / ε⌉₊
  set C_m : ℝ := (18 * Real.exp 1 * (Real.exp 1 * (m_mom : ℝ)) ^ 2) ^ m_mom
  set α : ℝ := ε / 40
  set M : ℝ := (MBlk K ε : ℝ)
  set D0 : ℕ := D0Blk K ε
  have hN_pos : 0 < N := hb.hN_pos
  have hN_ge1 : 1 ≤ N := hb.hN_ge1
  have hlogN_ge1 : 1 ≤ Real.log N := by linarith [hb.hlogN]
  have hε0 := ht.hε0; have hε1 := ht.hε1; have hδ_pos := ht.hδ_pos
  have hε_lt_δ := ht.hε_lt_δ; have hδ0_pos := ht.hδ0_pos; have hδ0_le := ht.hδ0_le
  have hm_mom_pos := ht.hm_mom_pos; have hm_mom_eps := ht.hm_mom_eps
  have hCm_le := ht.hCm_le; have hK_eps := ht.hK_eps; have hK_ζ := ht.hK_ζ
  have hM_le := ht.hM_le; have hM_lo := ht.hM_lo; have hM_ge1000 := ht.hM_ge1000
  have hD0_ge := ht.hD0_ge; have hD0_le := ht.hD0_le; have hQ_ge := ht.hQ_ge
  have hD0_tail := ht.hD0_tail; have hD0_ge_k := ht.hD0_ge_k; have hN_eps_ge := ht.hN_eps_ge
  have hsum_q_le : ∑ e : BlkIdx K, qBlk K ε e ≤ 3 * N ^ ((2:ℝ)/5 - ε) :=
    hqb.hsum_all.trans (mul_le_mul_of_nonneg_left hM_le (by norm_num))
  have hconst_le_N := ht.hconst_le_N
  have h2k_le_N := ht.h2k_le_N
  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 8) := one_le_pow₀ (by norm_num)
  have hB1_ge1 : (1 : ℝ) ≤ max 1 B1_prev := le_max_left 1 B1_prev
  have hk20_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 20) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  -- Define the 6 bad events on `BlkIdx K → Bool`
  let E1 : (BlkIdx K → Bool) → ℝ := fun ω =>
    if (∑ p : ↥(Q1Set K), if ω (Sum.inr p) then (1 : ℝ) else 0) ≤ M / 4 then 1 else 0
  let E2 : (BlkIdx K → Bool) → ℝ := fun ω =>
    if M / 5 ≤ |∑ e : BlkIdx K, (1 : ℝ) * etaE (qBlk K ε) e ω| then 1 else 0
  let E3 : (BlkIdx K → Bool) → ℝ := fun ω =>
    if (1 / 10 : ℝ) * N ^ (-(4:ℝ)/5) ≤
        |∑ e : BlkIdx K, (sgnBlk K e / (mBlk K e : ℝ)) * etaE (qBlk K ε) e ω| then 1 else 0
  let G : ℕ := ⌈((k : ℝ) + 2) * N⌉₊
  let gridPt : ℕ × ℕ → ℂ := fun ij =>
    (((1 / 5 : ℝ) + δ + (ij.1 : ℝ) * (((k : ℝ) + 2) / (G : ℝ)) : ℝ) : ℂ) +
    ((-((k : ℝ) + 2) + (ij.2 : ℝ) * (((k : ℝ) + 2) / (G : ℝ)) : ℝ) : ℂ) * Complex.I
  let gridSet : Finset (ℕ × ℕ) := Finset.range (G + 1) ×ˢ Finset.range (2 * G + 1)
  let E4 : (BlkIdx K → Bool) → ℝ := fun ω =>
    ∑ ij ∈ gridSet,
      ((if (1 / 2 : ℝ) ^ (k + 6) ≤
          |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).re) * etaE (qBlk K ε) e ω|
        then 1 else 0) +
       (if (1 / 2 : ℝ) ^ (k + 6) ≤
          |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).im) * etaE (qBlk K ε) e ω|
        then 1 else 0))
  let cLin : ℕ → ℕ → Finset (BlkIdx K) → ℝ := fun l r J =>
    N ^ (-(l : ℝ) / 5) * ((∏ e ∈ J, sgnBlk K e) *
      (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)) *
      elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r)
  let E5 : (BlkIdx K → Bool) → ℝ := fun ω =>
    ∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l),
      if N ^ (-(ε / 40) * ((l + r : ℕ) : ℝ)) ≤
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            cLin l r J * ∏ e ∈ J, etaE (qBlk K ε) e ω|
      then 1 else 0
  let cInt : ℕ → ℕ → ℕ → Finset (BlkIdx K) → ℝ := fun l r n J =>
    (n : ℝ) ^ (-(1:ℝ)/5) * (∏ e ∈ J, sgnBlk K e) *
      R_EJ (mBlk K) (sgnBlk K) (qBlk K ε) J r ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))
  let E6 : (BlkIdx K → Bool) → ℝ := fun ω =>
    ∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l),
      ∑ n ∈ Finset.Icc 1 ⌊N ^ (2 * (l + r))⌋₊,
        if N ^ (-(ε / 40) * ((l + r : ℕ) : ℝ)) ≤
            |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
              cInt l r n J * ∏ e ∈ J, etaE (qBlk K ε) e ω|
        then 1 else 0
  -- Bound each of the 6 bad event probabilities by `1 / 10`
  have hE1 : probE (qBlk K ε) E1 ≤ 1 / 10 := by
    let S1 : Finset (BlkIdx K) := (Finset.univ : Finset (↥(Q1Set K))).image Sum.inr
    have hsum_eq : ∀ ω : BlkIdx K → Bool, (∑ e ∈ S1, if ω e then (1 : ℝ) else 0) =
        ∑ p : ↥(Q1Set K), if ω (Sum.inr p) then (1 : ℝ) else 0 := fun ω => by
      dsimp only [S1]; rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
    have hq1_eq : ∑ e ∈ S1, qBlk K ε e = ∑ p : ↥(Q1Set K), qBlk K ε (Sum.inr p) := by
      dsimp only [S1]; rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
    have hch := probE_chernoff_lower hqb.hq01 S1 (t := M / 4)
    have hE1_eq : E1 = fun ω => if (∑ e ∈ S1, if ω e then (1 : ℝ) else 0) ≤ M / 4 then 1 else 0 := by
      ext ω; simp [E1, hsum_eq ω]
    rw [hE1_eq]
    refine hch.trans ?_
    rw [hq1_eq]
    have hexp_m1 : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have : Real.exp (-1) ≤ 1 / 2 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) this
      linarith
    have harg : M / 4 - (1 - Real.exp (-1)) * ∑ p : ↥(Q1Set K), qBlk K ε (Sum.inr p) ≤ -10 := by
      have h1 := mul_le_mul hexp_m1 hqb.hq1_lo (by linarith) (by linarith)
      linarith
    refine (Real.exp_le_exp.mpr harg).trans ?_
    rw [Real.exp_neg, show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (10 : ℝ)])
  have hE2 : probE (qBlk K ε) E2 ≤ 1 / 10 := by
    have hch := probE_chebyshev hqb.hq01 (fun _ => (1 : ℝ)) (t := M / 5) (by linarith)
    refine hch.trans ?_
    simp only [one_pow, mul_one]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hqb.hsum_all]
  have hE3 : probE (qBlk K ε) E3 ≤ 1 / 10 := by
    have ht : 0 < (1 / 10 : ℝ) * N ^ (-(4:ℝ)/5) := by positivity
    have hch := probE_chebyshev hqb.hq01 (fun e => sgnBlk K e / (mBlk K e : ℝ)) ht
    refine hch.trans ?_
    have hvar : ∑ e : BlkIdx K, qBlk K ε e * (sgnBlk K e / (mBlk K e : ℝ)) ^ 2 ≤
        3 * N ^ (-(8:ℝ)/5 - ε) := by
      calc _ ≤ ∑ e : BlkIdx K, qBlk K ε e * N ^ (-(2:ℝ)) := by
            refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hqb.hq01 e).1
            rw [div_pow, ← sq_abs, (hbb.2.1 e), one_pow]
            have : (N : ℝ) ^ (2 : ℕ) ≤ (mBlk K e : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ hN_pos.le (hbb.1 e).1 2
            rw [show N ^ (-(2:ℝ)) = (N ^ (2 : ℕ))⁻¹ by rw [Real.rpow_neg hN_pos.le]; norm_cast, one_div]
            exact inv_anti₀ (by positivity) this
        _ = (∑ e : BlkIdx K, qBlk K ε e) * N ^ (-(2:ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (3 * N ^ ((2:ℝ)/5 - ε)) * N ^ (-(2:ℝ)) := mul_le_mul_of_nonneg_right hsum_q_le (by positivity)
        _ = 3 * N ^ (-(8:ℝ)/5 - ε) := by rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
    have hden : ((1 / 10 : ℝ) * N ^ (-(4:ℝ)/5)) ^ 2 = (1 / 100 : ℝ) * N ^ (-(8:ℝ)/5) := by
      rw [mul_pow, ← Real.rpow_natCast (N ^ (-(4:ℝ)/5)) 2, ← Real.rpow_mul hN_pos.le]; norm_num
    rw [hden]
    calc _ ≤ (3 * N ^ (-(8:ℝ)/5 - ε)) / ((1 / 100 : ℝ) * N ^ (-(8:ℝ)/5)) :=
          div_le_div_of_nonneg_right hvar (by positivity)
      _ = 300 * N ^ (-ε) := by
          rw [show N ^ (-(8:ℝ)/5 - ε) = N ^ (-(8:ℝ)/5) * N ^ (-ε) by rw [← Real.rpow_add hN_pos, sub_eq_add_neg]]
          have hne : N ^ (-(8:ℝ)/5) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
          field_simp; ring
      _ ≤ 1 / 10 := by
          have h3000 : (3000 : ℝ) ≤ N ^ ε :=
            hconst_le_N 3000 ε (by norm_num) (by norm_num) (by linarith)
          rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hE4 : probE (qBlk K ε) E4 ≤ 1 / 10 := by
    have hG_pos : (0 : ℝ) < (G : ℝ) :=
      Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity : (0 : ℝ) < ((k : ℝ) + 2) * N))
    have hvar_bd : N ^ (2 * δ) * (∑ e : BlkIdx K, qBlk K ε e * (mBlk K e : ℝ) ^ (-2 * (1 / 5 + δ))) ≤ 1 := by
      have h1 : ∑ e : BlkIdx K, qBlk K ε e * (mBlk K e : ℝ) ^ (-2 * (1 / 5 + δ)) ≤
          3 * N ^ (-ε - 2 * δ) := by
        calc ∑ e : BlkIdx K, qBlk K ε e * (mBlk K e : ℝ) ^ (-2 * (1 / 5 + δ))
            ≤ ∑ e : BlkIdx K, qBlk K ε e * N ^ (-2 * (1 / 5 + δ)) :=
              Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hN_pos (hbb.1 e).1 (by linarith)) (hqb.hq01 e).1
          _ = (∑ e : BlkIdx K, qBlk K ε e) * N ^ (-2 * (1 / 5 + δ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (3 * N ^ ((2:ℝ)/5 - ε)) * N ^ (-2 * (1 / 5 + δ)) :=
              mul_le_mul_of_nonneg_right hsum_q_le (by positivity)
          _ = 3 * N ^ (-ε - 2 * δ) := by rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
      have h3 : (3 : ℝ) ≤ N ^ ε := hconst_le_N 3 ε (by norm_num) (by norm_num) (by linarith)
      calc N ^ (2 * δ) * (∑ e : BlkIdx K, qBlk K ε e * (mBlk K e : ℝ) ^ (-2 * (1 / 5 + δ)))
          ≤ N ^ (2 * δ) * (3 * N ^ (-ε - 2 * δ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 3 * (N ^ (2 * δ) * N ^ (-ε - 2 * δ)) := by ring
        _ = 3 * N ^ (-ε) := by rw [← Real.rpow_add hN_pos]; congr 2; ring
        _ ≤ N ^ ε * N ^ (-ε) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = 1 := by rw [← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
    have hlam_t : 3 * Real.log N + 11 ≤ N ^ δ * (1 / 2 : ℝ) ^ (k + 6) := by
      have hlp := log_pow_le_rpow hN_ge1 (k := 1) (by norm_num) (α := δ / 2) (by linarith)
      simp only [pow_one, Nat.cast_one] at hlp
      have h1 : 3 * Real.log N + 11 ≤ (6 * ((k : ℝ) + 10) + 11) * N ^ (δ / 2) := by
        have h1' : 1 ≤ N ^ (δ / 2) := Real.one_le_rpow hN_ge1 (by linarith)
        have h2' : 1 / (δ / 2) = 2 * ((k : ℝ) + 10) := by rw [ht.hδ_eq]; field_simp
        rw [h2'] at hlp; nlinarith
      have h2 : (6 * ((k : ℝ) + 10) + 11) * (2 : ℝ) ^ (k + 6) ≤ N ^ (δ / 2) := by
        have h100 := h2k_le_N 100 (δ / 2) (by norm_num) (by norm_num) (by linarith)
        have hpow : (2 : ℝ) ^ (k + 6) ≤ (2 : ℝ) ^ (k + 8) := pow_le_pow_right₀ (by norm_num) (by omega)
        calc (6 * ((k : ℝ) + 10) + 11) * (2 : ℝ) ^ (k + 6)
            ≤ (100 * ((k : ℝ) + 20) ^ 2) * (2 : ℝ) ^ (k + 8) :=
              mul_le_mul (by nlinarith [hk_nn]) hpow (by positivity) (by positivity)
          _ = 100 * (2 : ℝ) ^ (k + 8) * 1 * ((k : ℝ) + 20) ^ 2 := by ring
          _ ≤ 100 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB1_ge1 (by positivity)) (by positivity)
          _ ≤ N ^ (δ / 2) := h100
      have hmul : (3 * Real.log N + 11) * (2 : ℝ) ^ (k + 6) ≤ N ^ δ := by
        calc (3 * Real.log N + 11) * (2 : ℝ) ^ (k + 6)
            ≤ ((6 * ((k : ℝ) + 10) + 11) * N ^ (δ / 2)) * (2 : ℝ) ^ (k + 6) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = ((6 * ((k : ℝ) + 10) + 11) * (2 : ℝ) ^ (k + 6)) * N ^ (δ / 2) := by ring
          _ ≤ N ^ (δ / 2) * N ^ (δ / 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = N ^ δ := by rw [← Real.rpow_add hN_pos]; congr 1; ring
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact hmul
    have hpt_bd : ∀ ij ∈ gridSet,
        probE (qBlk K ε) (fun ω =>
          (if (1 / 2 : ℝ) ^ (k + 6) ≤
              |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).re) * etaE (qBlk K ε) e ω|
            then 1 else 0) +
          (if (1 / 2 : ℝ) ^ (k + 6) ≤
              |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).im) * etaE (qBlk K ε) e ω|
            then 1 else 0)) ≤
          4 * Real.exp (-(3 * Real.log N + 10)) := fun ij _ => by
      have hre_ge : 1 / 5 + δ ≤ (gridPt ij).re := by
        dsimp only [gridPt]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, mul_zero, Complex.ofReal_im, mul_one, sub_self, add_zero]
        have : 0 ≤ (ij.1 : ℝ) * (((k : ℝ) + 2) / (G : ℝ)) := by positivity
        linarith
      have hbd_fn : ∀ (f : BlkIdx K → ℝ), (∀ e, |f e| ≤ (mBlk K e : ℝ) ^ (-(1 / 5 + δ))) →
          probE (qBlk K ε) (fun ω => if (1 / 2 : ℝ) ^ (k + 6) ≤ |∑ e, f e * etaE (qBlk K ε) e ω| then 1 else 0) ≤
            2 * Real.exp (-(3 * Real.log N + 10)) := fun f hf => by
        have hlam_bd : ∀ e : BlkIdx K, |N ^ δ * f e| ≤ 1 := fun e => by
          rw [abs_mul, abs_of_pos (by positivity)]
          calc N ^ δ * |f e| ≤ N ^ δ * (mBlk K e : ℝ) ^ (-(1 / 5 + δ)) := mul_le_mul_of_nonneg_left (hf e) (by positivity)
            _ ≤ N ^ δ * N ^ (-(1 / 5 + δ)) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hN_pos (hbb.1 e).1 (by linarith)) (by positivity)
            _ = N ^ (-(1:ℝ)/5) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
            _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
        have hb1 := probE_bernstein_abs hqb.hq01 f (lam := N ^ δ) (t := (1 / 2 : ℝ) ^ (k + 6))
          (by positivity) hlam_bd
        refine hb1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        have hsq : ∑ e : BlkIdx K, qBlk K ε e * f e ^ 2 ≤
            ∑ e : BlkIdx K, qBlk K ε e * (mBlk K e : ℝ) ^ (-2 * (1 / 5 + δ)) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (by
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hf e) 2
            rw [sq_abs] at h1
            refine h1.trans_eq ?_
            have hm_pos : (0 : ℝ) < mBlk K e := lt_of_lt_of_le hN_pos (hbb.1 e).1
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm_pos.le]; congr 1; ring) (hqb.hq01 e).1
        have hv1 : (N ^ δ) ^ 2 * ∑ e : BlkIdx K, qBlk K ε e * f e ^ 2 ≤ 1 := by
          rw [show (N ^ δ) ^ 2 = N ^ (2 * δ) by rw [← Real.rpow_natCast (N ^ δ) 2, ← Real.rpow_mul hN_pos.le]; congr 1; ring]
          exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hvar_bd
        linarith
      have hnorm_e : ∀ e : BlkIdx K, ‖(mBlk K e : ℂ) ^ (-gridPt ij)‖ ≤ (mBlk K e : ℝ) ^ (-(1 / 5 + δ)) := fun e => by
        have hm_pos : 0 < mBlk K e := by
          have : (1 : ℝ) ≤ mBlk K e := hN_ge1.trans (hbb.1 e).1
          exact_mod_cast (show (0 : ℝ) < mBlk K e by linarith)
        rw [Complex.norm_natCast_cpow_of_pos hm_pos, Complex.neg_re]
        exact Real.rpow_le_rpow_of_exponent_le (hN_ge1.trans (hbb.1 e).1) (by linarith)
      have h1 := hbd_fn (fun e => sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).re) fun e => by
        rw [abs_mul, hbb.2.1 e, one_mul]
        exact (Complex.abs_re_le_norm _).trans (hnorm_e e)
      have h2 := hbd_fn (fun e => sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).im) fun e => by
        rw [abs_mul, hbb.2.1 e, one_mul]
        exact (Complex.abs_im_le_norm _).trans (hnorm_e e)
      rw [probE_add]; linarith
    have hcard : (gridSet.card : ℝ) ≤ N ^ 3 := by
      have hkN : 1 ≤ ((k : ℝ) + 2) * N := by nlinarith [hk_nn, hN_ge1]
      have hG_le : (G : ℝ) ≤ 2 * ((k : ℝ) + 2) * N := by
        have h1 := Nat.ceil_lt_add_one (show 0 ≤ ((k : ℝ) + 2) * N by positivity)
        change (G : ℝ) < ((k : ℝ) + 2) * N + 1 at h1; linarith
      have hc : (gridSet.card : ℝ) = ((G : ℝ) + 1) * (2 * (G : ℝ) + 1) := by
        dsimp only [gridSet]; rw [Finset.card_product, Finset.card_range, Finset.card_range]; push_cast; ring
      have h15 : 15 * ((k : ℝ) + 2) ^ 2 ≤ N := by
        have h15' := h2k_le_N 15 1 (by norm_num) (by norm_num) (by linarith)
        rw [Real.rpow_one] at h15'
        calc 15 * ((k : ℝ) + 2) ^ 2
            ≤ 15 * 1 * 1 * ((k : ℝ) + 20) ^ 2 := by nlinarith [hk_nn]
          _ ≤ 15 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left h2k_ge1 (by norm_num)) hB1_ge1 zero_le_one (by positivity))
                (by positivity)
          _ ≤ N := h15'
      rw [hc]
      calc ((G : ℝ) + 1) * (2 * (G : ℝ) + 1)
          ≤ (3 * ((k : ℝ) + 2) * N) * (5 * ((k : ℝ) + 2) * N) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ = (15 * ((k : ℝ) + 2) ^ 2) * N ^ 2 := by ring
        _ ≤ N * N ^ 2 := mul_le_mul_of_nonneg_right h15 (by positivity)
        _ = N ^ 3 := by ring
    dsimp only [E4]; rw [probE_sum]
    calc _ ≤ ∑ _ij ∈ gridSet, 4 * Real.exp (-(3 * Real.log N + 10)) := Finset.sum_le_sum hpt_bd
      _ = (gridSet.card : ℝ) * (4 * Real.exp (-(3 * Real.log N + 10))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N ^ 3 * (4 * Real.exp (-(3 * Real.log N + 10))) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * Real.exp (-10) := by
          rw [show Real.exp (-(3 * Real.log N + 10)) = Real.exp (-(3 * Real.log N)) * Real.exp (-10) by
            rw [← Real.exp_add]; congr 1; ring, Real.exp_neg,
            show Real.exp (3 * Real.log N) = N ^ 3 by
              rw [show (3 : ℝ) * Real.log N = Real.log (N ^ 3) by rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]]
          field_simp
      _ ≤ 1 / 10 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
          have h40 : (40 : ℝ) ≤ Real.exp 10 := by
            have := Real.exp_bound (x := 1) (by norm_num) (n := 1) (by norm_num)
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            calc (40 : ℝ) ≤ 2 ^ (10 : ℕ) := by norm_num
              _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 10
              _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
          linarith
  have hE5 : probE (qBlk K ε) E5 ≤ 1 / 10 := by
    dsimp only [E5]; rw [probE_sum]
    have hpt : ∀ l ∈ Finset.Ico 1 D0, ∀ r ∈ Finset.range (D0 - l),
        probE (qBlk K ε) (fun ω =>
          if N ^ (-(ε / 40) * ((l + r : ℕ) : ℝ)) ≤
              |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                cLin l r J * ∏ e ∈ J, etaE (qBlk K ε) e ω|
          then 1 else 0) ≤ N ^ (-(6 : ℝ) * ((l + r : ℕ) : ℝ)) := fun l hl r hr => by
      have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
      have hlD : l < D0 := (Finset.mem_Ico.mp hl).2
      have hrD : r < D0 - l := Finset.mem_range.mp hr
      refine blk_moment_tail_bound hqb.hq01 hN_ge1 hε0 hl1 hm_mom_pos hm_mom_eps hsum_q_le
        ((mul_le_mul_of_nonneg_left (by exact_mod_cast hlD.le : (l:ℝ) ≤ D0) (Nat.cast_nonneg _)).trans hQ_ge)
        hCm_le (by positivity) le_rfl fun J hJ => ?_
      have hJc : J.card = l := (Finset.mem_powersetCard.mp hJ).2
      have hprod_m : N ^ l ≤ ((J.prod (mBlk K) : ℕ) : ℝ) := by
        calc N ^ l = ∏ _e ∈ J, N := by rw [Finset.prod_const, hJc]
          _ ≤ ∏ e ∈ J, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
          _ = ((J.prod (mBlk K) : ℕ) : ℝ) := by push_cast; rfl
      have hsgn_p : |∏ e ∈ J, sgnBlk K e| = 1 := by
        rw [Finset.abs_prod]; exact Finset.prod_eq_one fun e _ => hbb.2.1 e
      have hrat : N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (lt_of_lt_of_le (by positivity) hprod_m)).mpr hprod_m
      have helem : |elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r| ≤ N ^ (-(ε / 10) * (r : ℝ)) := by
        by_cases hr0 : r = 0
        · subst hr0; simp [elemSymR]
        · have hpr := elemSym_blk_bounds hRH hK_exp hε0 hε1 hK_eps (hJc.le.trans hlD.le) (by omega : 1 ≤ r)
          have h1 : |elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r| =
              ‖elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r 1‖ := by
            rw [elemSym_one_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]
          rw [h1]
          refine hpr.hs1.trans ?_
          have hbase : Real.exp 2 / N ^ ((4:ℝ)/5 + (9:ℝ)/10 * ε) ≤ N ^ (-(ε / 10)) := by
            have he2 : Real.exp 2 ≤ N ^ ((4:ℝ)/5) :=
              (by calc Real.exp 2 ≤ (Real.exp 1) ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
                    _ ≤ (3 : ℝ) ^ (2 : ℕ) := by
                        have : Real.exp 1 ≤ 3 := by
                          have h := Real.exp_bound (x := 1) (by norm_num) (n := 2) (by norm_num)
                          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
                            Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
                            div_one, abs_one] at h
                          push_cast at h; linarith [(abs_le.mp h).2]
                        exact pow_le_pow_left₀ (Real.exp_pos _).le this 2
                    _ = 9 := by norm_num : Real.exp 2 ≤ 9).trans
                (hconst_le_N 9 _ (by norm_num) (by norm_num) (by linarith))
            calc Real.exp 2 / N ^ ((4:ℝ)/5 + (9:ℝ)/10 * ε)
                ≤ N ^ ((4:ℝ)/5) / N ^ ((4:ℝ)/5 + (9:ℝ)/10 * ε) := div_le_div_of_nonneg_right he2 (by positivity)
              _ = N ^ (-(9:ℝ)/10 * ε) := by rw [← Real.rpow_sub hN_pos]; congr 1; ring
              _ ≤ N ^ (-(ε / 10)) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
          exact (pow_le_pow_left₀ (by positivity) hbase r).trans_eq (by
            rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hN_pos.le])
      dsimp only [cLin]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < N ^ (-(l:ℝ)/5)), hsgn_p, one_mul,
        abs_of_pos (div_pos (by positivity) (lt_of_lt_of_le (by positivity) hprod_m))]
      calc N ^ (-(l:ℝ)/5) * (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ) *
              |elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r|)
          ≤ N ^ (-(l:ℝ)/5) * (1 * N ^ (-(ε / 10) * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hrat helem (abs_nonneg _) zero_le_one) (by positivity)
        _ = N ^ (-(l:ℝ)/5 - (ε / 10) * (r : ℝ)) := by rw [one_mul, ← Real.rpow_add hN_pos]; congr 1; ring
    have hsum1 : ∑ l ∈ Finset.Ico 1 D0, probE (qBlk K ε) (fun ω =>
        ∑ r ∈ Finset.range (D0 - l),
          if N ^ (-(ε / 40) * ((l + r : ℕ) : ℝ)) ≤
              |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                cLin l r J * ∏ e ∈ J, etaE (qBlk K ε) e ω|
          then 1 else 0) ≤
        ∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l), (N ^ (-(6:ℝ))) ^ (l + r) := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [probE_sum]
      refine Finset.sum_le_sum fun r hr => (hpt l hl r hr).trans_eq ?_
      rw [← Real.rpow_natCast _ (l + r), ← Real.rpow_mul hN_pos.le]
    have hN6 : N ^ (-(6:ℝ)) ≤ 1 / 40 := by
      rw [Real.rpow_neg hN_pos.le, one_div (40 : ℝ)]
      exact inv_anti₀ (by norm_num) (by
        have h40 : (40 : ℝ) ≤ N := by
          have := hconst_le_N 40 1 (by norm_num) (by norm_num) (by linarith)
          rwa [Real.rpow_one] at this
        exact h40.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num : (1:ℝ) ≤ 6)))
    exact hsum1.trans ((double_sum_geom_le (by positivity) (by linarith) D0).trans (by linarith))
  have hE6 : probE (qBlk K ε) E6 ≤ 1 / 10 := by
    dsimp only [E6]; rw [probE_sum]
    have hpt : ∀ l ∈ Finset.Ico 1 D0, ∀ r ∈ Finset.range (D0 - l), ∀ n ∈ Finset.Icc 1 ⌊N ^ (2 * (l + r))⌋₊,
        probE (qBlk K ε) (fun ω =>
          if N ^ (-(ε / 40) * ((l + r : ℕ) : ℝ)) ≤
              |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                cInt l r n J * ∏ e ∈ J, etaE (qBlk K ε) e ω|
          then 1 else 0) ≤ N ^ (-(6 : ℝ) * ((l + r : ℕ) : ℝ)) := fun l hl r hr n hn => by
      have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
      have hlD : l < D0 := (Finset.mem_Ico.mp hl).2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      refine blk_moment_tail_bound hqb.hq01 hN_ge1 hε0 hl1 hm_mom_pos hm_mom_eps hsum_q_le
        ((mul_le_mul_of_nonneg_left (by exact_mod_cast hlD.le : (l:ℝ) ≤ D0) (Nat.cast_nonneg _)).trans hQ_ge)
        hCm_le (by positivity) le_rfl fun J hJ => ?_
      have hJc : J.card = l := (Finset.mem_powersetCard.mp hJ).2
      have hprod_m : N ^ l ≤ ((J.prod (mBlk K) : ℕ) : ℝ) := by
        calc N ^ l = ∏ _e ∈ J, N := by rw [Finset.prod_const, hJc]
          _ ≤ ∏ e ∈ J, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
          _ = ((J.prod (mBlk K) : ℕ) : ℝ) := by push_cast; rfl
      have hsgn_p : |∏ e ∈ J, sgnBlk K e| = 1 := by
        rw [Finset.abs_prod]; exact Finset.prod_eq_one fun e _ => hbb.2.1 e
      have hR_bd : |R_EJ (mBlk K) (sgnBlk K) (qBlk K ε) J r ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))| ≤
          ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)) ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by
        by_cases hr0 : r = 0
        · subst hr0
          have hR0 : R_EJ (mBlk K) (sgnBlk K) (qBlk K ε) J 0 ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)) =
              (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - (n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ) := by
            simp [R_EJ, elemSymR]
          rw [hR0]; simpa using abs_floor_sub_le_rpow (by positivity)
        · exact R_EJ_blk_bound hRH hK_exp hε0 hε1 hCζ hζ_bd hK_eps hK_ζ (hJc.le.trans hlD.le) (by omega : 1 ≤ r) (by positivity)
      dsimp only [cInt]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (n:ℝ) ^ (-(1:ℝ)/5)), hsgn_p, mul_one]
      calc (n : ℝ) ^ (-(1:ℝ)/5) * |R_EJ (mBlk K) (sgnBlk K) (qBlk K ε) J r ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))|
          ≤ (n : ℝ) ^ (-(1:ℝ)/5) * (((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)) ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hR_bd (by positivity)
        _ = ((J.prod (mBlk K) : ℕ) : ℝ) ^ (-(1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by
            rw [Real.div_rpow hn_pos.le (by positivity),
              show ((J.prod (mBlk K) : ℕ) : ℝ) ^ (-(1:ℝ)/5) = (((J.prod (mBlk K) : ℕ) : ℝ) ^ ((1:ℝ)/5))⁻¹ by
                rw [show (-(1:ℝ)/5 : ℝ) = -((1:ℝ)/5) by ring, Real.rpow_neg (by positivity)],
              show (n : ℝ) ^ (-(1:ℝ)/5) = ((n : ℝ) ^ ((1:ℝ)/5))⁻¹ by
                rw [show (-(1:ℝ)/5 : ℝ) = -((1:ℝ)/5) by ring, Real.rpow_neg hn_pos.le]]
            field_simp
        _ ≤ (N ^ l) ^ (-(1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) hprod_m (by norm_num)) (by positivity)
        _ = N ^ (-(l:ℝ)/5 - (ε / 10) * (r : ℝ)) := by
            rw [← Real.rpow_natCast N l, ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]; congr 1; ring
    have hsum1 : ∑ l ∈ Finset.Ico 1 D0, probE (qBlk K ε) (fun ω =>
        ∑ r ∈ Finset.range (D0 - l),
          ∑ n ∈ Finset.Icc 1 ⌊N ^ (2 * (l + r))⌋₊,
            if N ^ (-(ε / 40) * ((l + r : ℕ) : ℝ)) ≤
                |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                  cInt l r n J * ∏ e ∈ J, etaE (qBlk K ε) e ω|
            then 1 else 0) ≤
        ∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l), (N ^ (-(4:ℝ))) ^ (l + r) := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [probE_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      rw [probE_sum]
      refine (Finset.sum_le_sum (hpt l hl r hr)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      calc (⌊N ^ (2 * (l + r))⌋₊ : ℝ) * N ^ (-(6:ℝ) * ((l + r : ℕ) : ℝ))
          ≤ N ^ (2 * (l + r)) * N ^ (-(6:ℝ) * ((l + r : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
        _ = (N ^ (-(4:ℝ))) ^ (l + r) := by
            rw [← Real.rpow_natCast N (2 * (l + r)), ← Real.rpow_add hN_pos,
              ← Real.rpow_natCast _ (l + r), ← Real.rpow_mul hN_pos.le]
            congr 1; push_cast; ring
    have hN4 : N ^ (-(4:ℝ)) ≤ 1 / 40 := by
      rw [Real.rpow_neg hN_pos.le, one_div (40 : ℝ)]
      exact inv_anti₀ (by norm_num) (by
        have h40 : (40 : ℝ) ≤ N := by
          have := hconst_le_N 40 1 (by norm_num) (by norm_num) (by linarith)
          rwa [Real.rpow_one] at this
        exact h40.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num : (1:ℝ) ≤ 4)))
    exact hsum1.trans ((double_sum_geom_le (by positivity) (by linarith) D0).trans (by linarith))
  -- Pick `ω` where all 6 bad events are `< 1` simultaneously
  have hsum_prob : probE (qBlk K ε) (fun ω => E1 ω + E2 ω + E3 ω + E4 ω + E5 ω + E6 ω) < 1 := by
    simp_rw [probE_add]; linarith
  have hnonneg : ∀ ω, 0 ≤ E1 ω + E2 ω + E3 ω + E4 ω + E5 ω + E6 ω := fun ω => by
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (by dsimp only [E1]; split_ifs <;> norm_num)
      (by dsimp only [E2]; split_ifs <;> norm_num))
      (by dsimp only [E3]; split_ifs <;> norm_num))
      (Finset.sum_nonneg fun _ _ => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hlt1 : probE (qBlk K ε) (fun ω => if 1 ≤ E1 ω + E2 ω + E3 ω + E4 ω + E5 ω + E6 ω then 1 else 0) < 1 := by
    have hm := probE_markov hqb.hq01 hnonneg one_pos
    rw [div_one] at hm
    linarith
  obtain ⟨ω, hω⟩ := probE_exists_of_lt_one hlt1
  push Not at hω
  have hE1_nn : 0 ≤ E1 ω := by dsimp only [E1]; split_ifs <;> norm_num
  have hE2_nn : 0 ≤ E2 ω := by dsimp only [E2]; split_ifs <;> norm_num
  have hE3_nn : 0 ≤ E3 ω := by dsimp only [E3]; split_ifs <;> norm_num
  have hE4_nn : 0 ≤ E4 ω := Finset.sum_nonneg fun _ _ => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  have hE5_nn : 0 ≤ E5 ω := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hE6_nn : 0 ≤ E6 ω := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hgood1 : M / 4 < ∑ p : ↥(Q1Set K), if ω (Sum.inr p) then (1 : ℝ) else 0 := by
    by_contra h; push Not at h
    have : E1 ω = 1 := by dsimp only [E1]; exact ite_eq_left h
    linarith
  have hgood2 : |∑ e : BlkIdx K, etaE (qBlk K ε) e ω| < M / 5 := by
    by_contra h; push Not at h
    have : E2 ω = 1 := by dsimp only [E2]; exact ite_eq_left (by simpa using h)
    linarith
  have hgood3 : |∑ e : BlkIdx K, (sgnBlk K e / (mBlk K e : ℝ)) * etaE (qBlk K ε) e ω| <
      (1 / 10 : ℝ) * N ^ (-(4:ℝ)/5) := by
    by_contra h; push Not at h
    have : E3 ω = 1 := by dsimp only [E3]; exact ite_eq_left h
    linarith
  have hsingle_pair : ∀ (s : Finset (ℕ × ℕ)) (f g : ℕ × ℕ → ℝ) (i : ℕ × ℕ),
      (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, 0 ≤ g x) → i ∈ s → f i + g i ≤ ∑ x ∈ s, (f x + g x) :=
    fun _ _ _ _ hf hg hi => Finset.single_le_sum (fun x hx => add_nonneg (hf x hx) (hg x hx)) hi
  have hite_nn : ∀ (P : Prop), 0 ≤ (if P then (1 : ℝ) else 0) := fun P => by split_ifs <;> norm_num
  have hgood4 : ∀ ij ∈ gridSet,
      ‖∑ e : BlkIdx K, ((etaE (qBlk K ε) e ω * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-gridPt ij)‖ ≤
        (1 / 2 : ℝ) ^ (k + 5) := fun ij hij => by
    have hlt_re : |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).re) * etaE (qBlk K ε) e ω| <
        (1 / 2 : ℝ) ^ (k + 6) := by
      by_contra h; push Not at h
      have hterm : (1 : ℝ) ≤ (if (1 / 2 : ℝ) ^ (k + 6) ≤
          |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).re) * etaE (qBlk K ε) e ω| then 1 else 0) +
        (if (1 / 2 : ℝ) ^ (k + 6) ≤
          |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).im) * etaE (qBlk K ε) e ω| then 1 else 0) := by
        rw [ite_eq_left h]; linarith [hite_nn ((1 / 2 : ℝ) ^ (k + 6) ≤
          |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).im) * etaE (qBlk K ε) e ω|)]
      have : (1 : ℝ) ≤ E4 ω := hterm.trans (hsingle_pair gridSet _ _ ij
        (fun _ _ => hite_nn _) (fun _ _ => hite_nn _) hij)
      linarith
    have hlt_im : |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).im) * etaE (qBlk K ε) e ω| <
        (1 / 2 : ℝ) ^ (k + 6) := by
      by_contra h; push Not at h
      have hterm : (1 : ℝ) ≤ (if (1 / 2 : ℝ) ^ (k + 6) ≤
          |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).re) * etaE (qBlk K ε) e ω| then 1 else 0) +
        (if (1 / 2 : ℝ) ^ (k + 6) ≤
          |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).im) * etaE (qBlk K ε) e ω| then 1 else 0) := by
        rw [ite_eq_left h]; linarith [hite_nn ((1 / 2 : ℝ) ^ (k + 6) ≤
          |∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).re) * etaE (qBlk K ε) e ω|)]
      have : (1 : ℝ) ≤ E4 ω := hterm.trans (hsingle_pair gridSet _ _ ij
        (fun _ _ => hite_nn _) (fun _ _ => hite_nn _) hij)
      linarith
    have hre_eq : (∑ e : BlkIdx K, ((etaE (qBlk K ε) e ω * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-gridPt ij)).re =
        ∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).re) * etaE (qBlk K ε) e ω := by
      simp [Complex.re_sum, mul_comm, mul_left_comm, mul_assoc]
    have him_eq : (∑ e : BlkIdx K, ((etaE (qBlk K ε) e ω * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-gridPt ij)).im =
        ∑ e : BlkIdx K, (sgnBlk K e * ((mBlk K e : ℂ) ^ (-gridPt ij)).im) * etaE (qBlk K ε) e ω := by
      simp [Complex.im_sum, mul_comm, mul_left_comm, mul_assoc]
    calc _ ≤ |(∑ e : BlkIdx K, ((etaE (qBlk K ε) e ω * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-gridPt ij)).re| +
            |(∑ e : BlkIdx K, ((etaE (qBlk K ε) e ω * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-gridPt ij)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (1 / 2 : ℝ) ^ (k + 6) + (1 / 2 : ℝ) ^ (k + 6) := by rw [hre_eq, him_eq]; linarith
      _ = (1 / 2 : ℝ) ^ (k + 5) := by ring
  have hgood5 : ∀ l ∈ Finset.Ico 1 D0, ∀ r ∈ Finset.range (D0 - l),
      |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          cLin l r J * ∏ e ∈ J, etaE (qBlk K ε) e ω| ≤ N ^ (-(ε / 40) * ((l + r : ℕ) : ℝ)) := fun l hl r hr => by
    by_contra h; push Not at h
    have h1 : (1 : ℝ) ≤ E5 ω := by
      dsimp only [E5]
      have hterm : (1 : ℝ) ≤ if N ^ (-(ε / 40) * ((l + r : ℕ) : ℝ)) ≤
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            cLin l r J * ∏ e ∈ J, etaE (qBlk K ε) e ω| then 1 else 0 := by rw [ite_eq_left h.le]
      let g5 : ℕ → ℕ → ℝ := fun l' r' =>
        if N ^ (-(ε / 40) * ((l' + r' : ℕ) : ℝ)) ≤
            |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l',
              cLin l' r' J * ∏ e ∈ J, etaE (qBlk K ε) e ω| then 1 else 0
      have hs1 : g5 l r ≤ ∑ r' ∈ Finset.range (D0 - l), g5 l r' :=
        Finset.single_le_sum (f := g5 l) (fun _ _ => hite_nn _) hr
      have hs2 : (∑ r' ∈ Finset.range (D0 - l), g5 l r') ≤
          ∑ l' ∈ Finset.Ico 1 D0, ∑ r' ∈ Finset.range (D0 - l'), g5 l' r' :=
        Finset.single_le_sum (f := fun l' => ∑ r' ∈ Finset.range (D0 - l'), g5 l' r')
          (fun _ _ => Finset.sum_nonneg fun _ _ => hite_nn _) hl
      exact hterm.trans (hs1.trans hs2)
    linarith
  have hgood6 : ∀ l ∈ Finset.Ico 1 D0, ∀ r ∈ Finset.range (D0 - l),
      ∀ n ∈ Finset.Icc 1 ⌊N ^ (2 * (l + r))⌋₊,
      |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          cInt l r n J * ∏ e ∈ J, etaE (qBlk K ε) e ω| ≤ N ^ (-(ε / 40) * ((l + r : ℕ) : ℝ)) := fun l hl r hr n hn => by
    by_contra h; push Not at h
    have h1 : (1 : ℝ) ≤ E6 ω := by
      dsimp only [E6]
      have hterm : (1 : ℝ) ≤ if N ^ (-(ε / 40) * ((l + r : ℕ) : ℝ)) ≤
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            cInt l r n J * ∏ e ∈ J, etaE (qBlk K ε) e ω| then 1 else 0 := by rw [ite_eq_left h.le]
      let g6 : ℕ → ℕ → ℕ → ℝ := fun l' r' n' =>
        if N ^ (-(ε / 40) * ((l' + r' : ℕ) : ℝ)) ≤
            |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l',
              cInt l' r' n' J * ∏ e ∈ J, etaE (qBlk K ε) e ω| then 1 else 0
      have hs1 : g6 l r n ≤ ∑ n' ∈ Finset.Icc 1 ⌊N ^ (2 * (l + r))⌋₊, g6 l r n' :=
        Finset.single_le_sum (f := g6 l r) (fun _ _ => hite_nn _) hn
      have hs2 : (∑ n' ∈ Finset.Icc 1 ⌊N ^ (2 * (l + r))⌋₊, g6 l r n') ≤
          ∑ r' ∈ Finset.range (D0 - l), ∑ n' ∈ Finset.Icc 1 ⌊N ^ (2 * (l + r'))⌋₊, g6 l r' n' :=
        Finset.single_le_sum (f := fun r' => ∑ n' ∈ Finset.Icc 1 ⌊N ^ (2 * (l + r'))⌋₊, g6 l r' n')
          (fun _ _ => Finset.sum_nonneg fun _ _ => hite_nn _) hr
      have hs3 : (∑ r' ∈ Finset.range (D0 - l), ∑ n' ∈ Finset.Icc 1 ⌊N ^ (2 * (l + r'))⌋₊, g6 l r' n') ≤
          ∑ l' ∈ Finset.Ico 1 D0, ∑ r' ∈ Finset.range (D0 - l'),
            ∑ n' ∈ Finset.Icc 1 ⌊N ^ (2 * (l' + r'))⌋₊, g6 l' r' n' :=
        Finset.single_le_sum (f := fun l' => ∑ r' ∈ Finset.range (D0 - l'),
            ∑ n' ∈ Finset.Icc 1 ⌊N ^ (2 * (l' + r'))⌋₊, g6 l' r' n')
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hite_nn _) hl
      exact hterm.trans (hs1.trans (hs2.trans hs3))
    linarith
  -- Deduce cardinality bound `card(ω = true) ≤ 3 M`
  have hcard_ω : ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) ≤ 3 * M := by
    have hsum_ind : ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) =
        (∑ e : BlkIdx K, qBlk K ε e) + ∑ e : BlkIdx K, etaE (qBlk K ε) e ω := by
      rw [← Finset.sum_add_distrib]
      have : ∀ e : BlkIdx K, qBlk K ε e + etaE (qBlk K ε) e ω = if ω e = true then (1 : ℝ) else 0 := fun e => by
        unfold etaE; cases ω e <;> simp
      simp_rw [this]; rw [Finset.sum_boole]
    have hq_28 : ∑ e : BlkIdx K, qBlk K ε e ≤ (14 / 5 : ℝ) * M := by
      rw [Fintype.sum_sum_type]; linarith [hqb.hq0_hi, hqb.hq1_hi]
    linarith [(abs_lt.mp hgood2).2]

  exact ⟨ω, ⟨hgood1, hgood2, hgood3, hgood4, hgood5, hgood6, hcard_ω⟩⟩

end BN02
end
