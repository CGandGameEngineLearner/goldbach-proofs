import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.SparseChaos2L2A
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.SparseChaos2L2B1
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.SparseChaos2L2B2

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical

set_option maxHeartbeats 800000 in
lemma chaos_l2_max_prob_le (hRH : RiemannHypothesis) {K k : ℕ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hlog : logThresholdBlk k ≤ Real.log ((K ^ 2 : ℕ) : ℝ)) :
    let N : ℝ := ((K ^ 2 : ℕ) : ℝ)
    probE (qBlk K k) (fun ω =>
      if ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ 2⌋₊,
        tIntBlk k 2 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/100) *
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
              ∏ e ∈ J, etaE (qBlk K k) e ω|
      then 1 else 0) ≤ 1 / (1000 * ((C2Blk * (k + 1) : ℕ) : ℝ)) := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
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
  set M : ℝ := (MBlk K k : ℝ)
  have hM_le : M ≤ kp * N ^ ((1:ℝ)/50) / L := hqb.hM_le
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hb.hN_pos _)) (by linarith)) hqb.hM_lo
  set K0 : ℕ := ⌊L / (5 * Real.log 2)⌋₊
  have hK0_ge : 1000 ≤ K0 := by
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have : (1000 : ℝ) ≤ L / (5 * Real.log 2) := (le_div_iff₀ (by positivity [Real.log_pos (by norm_num : (1:ℝ) < 2)])).mpr (by linarith)
    exact_mod_cast (Nat.le_floor this)
  have h2K0_lo : N ^ ((1:ℝ)/5) / 2 < (2 : ℝ) ^ K0 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : L / (5 * Real.log 2) < (K0 : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : L / 5 < ((K0 : ℝ) + 1) * Real.log 2 := by
      have := (div_lt_iff₀ (show 0 < 5 * Real.log 2 by positivity)).mp h1; linarith
    have h3 : N ^ ((1:ℝ)/5) < (2 : ℝ) ^ (K0 + 1) := by
      calc N ^ ((1:ℝ)/5) = Real.exp (L / 5) := by rw [Real.rpow_def_of_pos hb.hN_pos]; congr 1; ring
        _ < Real.exp (((K0 : ℝ) + 1) * Real.log 2) := Real.exp_lt_exp.mpr h2
        _ = (2 : ℝ) ^ (K0 + 1) := by rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), show (K0 : ℝ) + 1 = ((K0 + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    rw [pow_succ] at h3; linarith
  have h2K0_le : (2 : ℝ) ^ K0 ≤ N ^ ((1:ℝ)/5) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : (K0 : ℝ) ≤ L / (5 * Real.log 2) := Nat.floor_le (by positivity)
    have h2 : (K0 : ℝ) * Real.log 2 ≤ L / 5 := by
      have := (le_div_iff₀ (show 0 < 5 * Real.log 2 by positivity)).mp h1; linarith
    calc (2 : ℝ) ^ K0 = Real.exp ((K0 : ℝ) * Real.log 2) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
      _ ≤ Real.exp (L / 5) := Real.exp_le_exp.mpr h2
      _ = N ^ ((1:ℝ)/5) := by rw [Real.rpow_def_of_pos hb.hN_pos]; congr 1; ring
  have hu_range : ∀ e : BlkIdx K, 0 ≤ Real.log ((mBlk K e : ℝ) / N) / 4 ∧ Real.log ((mBlk K e : ℝ) / N) / 4 < 1 := fun e => by
    have hm1 := (hbb.1 e).1; have hm2 := (hbb.1 e).2
    constructor
    · exact div_nonneg (Real.log_nonneg ((one_le_div hb.hN_pos).mpr hm1)) (by norm_num)
    · rw [div_lt_one (by norm_num)]
      have h9 : (9 : ℝ) < Real.exp 4 := by
        have := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 4 by norm_num) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
      exact (Real.log_lt_iff_lt_exp (div_pos (lt_of_lt_of_le hb.hN_pos hm1) hb.hN_pos)).mpr
        ((div_le_iff₀ hb.hN_pos).mpr hm2 |>.trans_lt h9)
  let uBin : (d : ℕ) → BlkIdx K → Fin (2 ^ d) := fun d e =>
    ⟨⌊(2 : ℝ) ^ d * (Real.log ((mBlk K e : ℝ) / N) / 4)⌋₊, by
      have hlt : (2 : ℝ) ^ d * (Real.log ((mBlk K e : ℝ) / N) / 4) < ((2 ^ d : ℕ) : ℝ) := by
        push_cast; nlinarith [(hu_range e).2, pow_pos (by norm_num : (0:ℝ) < 2) d]
      exact Nat.floor_lt (mul_nonneg (by positivity) (hu_range e).1) |>.mpr hlt⟩
  let bReal : (d : ℕ) → ℝ → ℕ := fun d x => ⌊(2 : ℝ) ^ d * x⌋₊
  have hb_half : ∀ d x, 1 ≤ d → 0 ≤ x → bReal d x / 2 = bReal (d - 1) x := fun d x hd hx => by
    dsimp only [bReal]
    have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
      ring
    rw [hpow, mul_assoc]
    have hlo : 2 * ⌊(2 : ℝ) ^ (d - 1) * x⌋₊ ≤ ⌊2 * ((2 : ℝ) ^ (d - 1) * x)⌋₊ :=
      Nat.le_floor (by
        have hfl := Nat.floor_le (a := (2 : ℝ) ^ (d - 1) * x) (mul_nonneg (pow_nonneg (by norm_num) (d - 1)) hx)
        push_cast; linarith)
    have hhi : ⌊2 * ((2 : ℝ) ^ (d - 1) * x)⌋₊ < 2 * ⌊(2 : ℝ) ^ (d - 1) * x⌋₊ + 2 :=
      (Nat.floor_lt (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (by norm_num) (d - 1)) hx))).mpr
        (by push_cast; linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ (d - 1) * x)])
    omega
  set c0 : ℝ := tIntBlk k 2 0 / uCutBlk k
  have hc0_pos : 0 < c0 := by dsimp only [c0]; unfold tIntBlk; have := etaScaleBlk_pos k; have := uCutBlk_ge1 k; positivity
  set C2kp : ℝ := ((C2Blk * (k + 1) : ℕ) : ℝ)
  have hC2kp_eq : C2kp = (10 : ℝ) ^ 8 * kp := by dsimp only [C2kp, kp]; unfold C2Blk; push_cast; ring
  have he1 : 1 ≤ 1 / etaScaleBlk k := by
    unfold etaScaleBlk; rw [one_div, one_div, inv_inv]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
  have hlog_c0 : (10 : ℝ) ^ 30 * kp ^ 26 * (1 / c0) ^ 2 ≤ L := by
    have hc0_inv : 1 / c0 = 16 * uCutBlk k / etaScaleBlk k := by
      dsimp only [c0]; unfold tIntBlk
      field_simp [(etaScaleBlk_pos k).ne', (show uCutBlk k ≠ 0 by linarith [uCutBlk_ge1 k])]; ring
    rw [hc0_inv]; refine le_trans ?_ hlog; unfold logThresholdBlk
    rw [show (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 / etaScaleBlk k ^ 4 =
      (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4 by rw [one_div, inv_pow, div_eq_mul_inv]]
    have h1 : (16 * uCutBlk k / etaScaleBlk k) ^ 2 = 256 * (uCutBlk k) ^ 2 * (1 / etaScaleBlk k) ^ 2 := by ring
    rw [h1]
    have hu : (uCutBlk k) ^ 2 ≤ (uCutBlk k) ^ 4 := pow_le_pow_right₀ (uCutBlk_ge1 k) (by norm_num)
    have he : (1 / etaScaleBlk k) ^ 2 ≤ (1 / etaScaleBlk k) ^ 4 := pow_le_pow_right₀ he1 (by norm_num)
    have hkp : kp ^ 26 ≤ kp ^ 52 := pow_le_pow_right₀ hkp1 (by norm_num)
    have h_l1 : 256 * (10 : ℝ) ^ 30 * (uCutBlk k) ^ 2 ≤ (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 :=
      mul_le_mul (by norm_num) hu (pow_nonneg (by linarith [uCutBlk_ge1 k]) 2) (by norm_num)
    have h_l2 : 256 * (10 : ℝ) ^ 30 * (uCutBlk k) ^ 2 * kp ^ 26 ≤ (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 :=
      mul_le_mul h_l1 hkp (pow_nonneg (by linarith) 26) (mul_nonneg (by norm_num) (pow_nonneg (by linarith [uCutBlk_ge1 k]) 4))
    calc (10 : ℝ) ^ 30 * kp ^ 26 * (256 * (uCutBlk k) ^ 2 * (1 / etaScaleBlk k) ^ 2)
        = 256 * (10 : ℝ) ^ 30 * (uCutBlk k) ^ 2 * kp ^ 26 * (1 / etaScaleBlk k) ^ 2 := by ring
      _ ≤ (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4 :=
        mul_le_mul h_l2 he (pow_nonneg (div_nonneg zero_le_one (etaScaleBlk_pos k).le) 2)
          (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith [uCutBlk_ge1 k]) 4)) (pow_nonneg (by linarith) 52))
  have hc0_inv_le_L : 1 / c0 ≤ L := by
    have h1 : 1 ≤ 1 / c0 := by
      dsimp only [c0]; unfold tIntBlk; rw [one_le_div (by have := etaScaleBlk_pos k; have := uCutBlk_ge1 k; positivity)]
      have he_le1 : etaScaleBlk k ≤ 1 := by
        unfold etaScaleBlk; rw [div_le_one (by positivity)]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
      calc etaScaleBlk k * (1 / 4 : ℝ) ^ 2 / uCutBlk k ≤ 1 * 1 / 1 := by
            have := uCutBlk_ge1 k; gcongr; norm_num
        _ = 1 := by norm_num
    nlinarith [pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 2), one_le_pow₀ hkp1 (n := 26)]
  -- Define the 4 bad events
  let E_all : (BlkIdx K → Bool) → Prop := fun ω =>
    N ^ ((1:ℝ)/50) * (c0 / 8) ≤
      |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
        (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω|
  let E_dy : (BlkIdx K → Bool) → Prop := fun ω =>
    ∃ d ∈ Finset.Icc 1 K0, ∃ jd ∈ Finset.range (2 ^ (d + 1)),
      ∃ p1 : Fin 2, ∃ p2 : Fin 2, ∃ s1 : Bool, ∃ s2 : Bool,
        N ^ ((1:ℝ)/50) * (c0 / (256 * ((d + 1 : ℕ) : ℝ) ^ 2)) ≤
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            if ∃ e1 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p1.val ∧ decide (0 < sgnBlk K e) = s1),
               ∃ e2 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p2.val ∧ decide (0 < sgnBlk K e) = s2),
                 J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
            then (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0|
  let w_bd : ℕ → BlkIdx K → ℝ := fun j e1 =>
    ∑ e2 ∈ Finset.univ.filter (fun e2 : BlkIdx K => e2 ≠ e1 ∧ (uBin K0 e1).val + (uBin K0 e2).val = j), qBlk K k e2
  let E_bd1 : (BlkIdx K → Bool) → Prop := fun ω =>
    ∃ j ∈ Finset.range (2 ^ (K0 + 1)),
      N ^ ((1:ℝ)/50) * (c0 / 128) ≤ |∑ e1 : BlkIdx K, w_bd j e1 * etaE (qBlk K k) e1 ω|
  let E_bd2 : (BlkIdx K → Bool) → Prop := fun ω =>
    ∃ j ∈ Finset.range (2 ^ (K0 + 1)),
      N ^ ((1:ℝ)/50) * (c0 / 64) ≤
        |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
          if ∃ e1 ∈ (Finset.univ : Finset (BlkIdx K)), ∃ e2 ∈ (Finset.univ : Finset (BlkIdx K)),
               J = {e1, e2} ∧ (uBin K0 e1).val + (uBin K0 e2).val = j
          then ∏ e ∈ J, etaE (qBlk K k) e ω else 0|
  have hQ_sum : ∑ e : BlkIdx K, qBlk K k e ≤ 3 * M := hqb.hsum_all
  have hv0_bd : ∀ d ≤ K0, ∀ j : ℕ, ∑ e ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val = j), qBlk K k e ≤
      4000 * M / (2 : ℝ) ^ d := fun d hd j => blk_dyadic_bin_q_le hRH hK hkp_L hd j
  have hM_N50 : M * N ^ (-(1:ℝ)/50) ≤ kp / L := by
    calc M * N ^ (-(1:ℝ)/50) ≤ (kp * N ^ ((1:ℝ)/50) / L) * N ^ (-(1:ℝ)/50) := by gcongr
      _ = (kp / L) * (N ^ ((1:ℝ)/50) * N ^ (-(1:ℝ)/50)) := by ring
      _ = kp / L := by rw [← Real.rpow_add hb.hN_pos]; norm_num
  have hN_L10 : L ^ 10 ≤ N ^ ((1:ℝ)/100) := by
    have hlp := log_pow_le_rpow hb.hN_ge1 (k := 10) (by norm_num) (α := 1 / 200) (by norm_num)
    change L ^ 10 ≤ ((10 : ℝ) / (1 / 200)) ^ 10 * N ^ ((1:ℝ)/200) at hlp
    have hc : ((10 : ℝ) / (1 / 200)) ^ 10 ≤ N ^ ((1:ℝ)/200) := by
      have h1 := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/200)
      rw [← Real.exp_mul, show (40000 : ℝ) * (1 / 200) = 200 by norm_num] at h1
      have h2 : (2000 : ℝ) ^ 10 ≤ Real.exp 200 := by
        calc (2000 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 110 := by norm_num
          _ ≤ (Real.exp 1) ^ 110 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 110
          _ = Real.exp 110 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp 200 := Real.exp_le_exp.mpr (by norm_num)
      exact (by norm_num : ((10:ℝ)/(1/200))^10 = (2000:ℝ)^10).le.trans (h2.trans h1)
    exact hlp.trans ((mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hb.hN_pos.le _)).trans_eq
      (by rw [← Real.rpow_add hb.hN_pos, show (1:ℝ)/200 + (1:ℝ)/200 = (1:ℝ)/100 by norm_num]))
  -- 1. Bound P(E_all) via L² orthogonality
  have hP_all : probE (qBlk K k) (fun ω => if E_all ω then 1 else 0) ≤ 1 / (4000 * C2kp) := by
    have hvar : probE (qBlk K k) (fun ω => (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
        (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω) ^ 2) ≤ (3 * M) ^ 2 / 2 := by
      have hexp : ∀ ω, (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
          (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω) ^ 2 =
          ∑ J1 ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2, ∑ J2 ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            ((∏ e ∈ J1, sgnBlk K e) * (∏ e ∈ J2, sgnBlk K e)) *
              ((∏ e ∈ J1, etaE (qBlk K k) e ω) * (∏ e ∈ J2, etaE (qBlk K k) e ω)) := fun ω => by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hexp, probE_sum, probE_const_mul]
      calc _ ≤ ∑ J1 ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2, ∏ e ∈ J1, qBlk K k e := by
            refine Finset.sum_le_sum fun J1 hJ1 => ?_
            rw [Finset.sum_eq_single J1 (fun J2 _ hne => by
              have hex : ∃ e0, (e0 ∈ J1 ∧ e0 ∉ J2) ∨ (e0 ∈ J2 ∧ e0 ∉ J1) := by
                by_contra hc; push Not at hc
                exact hne (Finset.ext fun e => ⟨(hc e).1, (hc e).2⟩).symm
              obtain ⟨e0, h1 | h2⟩ := hex
              · have hr : (fun ω => (∏ e ∈ J1, etaE (qBlk K k) e ω) * (∏ e ∈ J2, etaE (qBlk K k) e ω)) =
                    fun ω => ((∏ e ∈ J1.erase e0, etaE (qBlk K k) e ω) * (∏ e ∈ J2, etaE (qBlk K k) e ω)) * etaE (qBlk K k) e0 ω := by
                  funext ω; rw [← Finset.mul_prod_erase J1 _ h1.1]; ring
                rw [hr, probE_mul_eta_eq_zero _ e0 _ fun ω b => by
                  congr 1 <;> refine Finset.prod_congr rfl fun e he => by
                    have hne' : e ≠ e0 := by first | exact (Finset.mem_erase.mp he).1 | exact fun heq => h1.2 (heq ▸ he)
                    simp only [etaE, Function.update, hne', dite_false], mul_zero]
              · have hr : (fun ω => (∏ e ∈ J1, etaE (qBlk K k) e ω) * (∏ e ∈ J2, etaE (qBlk K k) e ω)) =
                    fun ω => ((∏ e ∈ J1, etaE (qBlk K k) e ω) * (∏ e ∈ J2.erase e0, etaE (qBlk K k) e ω)) * etaE (qBlk K k) e0 ω := by
                  funext ω; rw [← Finset.mul_prod_erase J2 _ h2.1]; ring
                rw [hr, probE_mul_eta_eq_zero _ e0 _ fun ω b => by
                  congr 1 <;> refine Finset.prod_congr rfl fun e he => by
                    have hne' : e ≠ e0 := by first | exact (Finset.mem_erase.mp he).1 | exact fun heq => h2.2 (heq ▸ he)
                    simp only [etaE, Function.update, hne', dite_false], mul_zero])
              (fun h => absurd hJ1 h)]
            have hs1 : (∏ e ∈ J1, sgnBlk K e) * (∏ e ∈ J1, sgnBlk K e) = 1 := by
              rw [← sq, ← sq_abs, Finset.abs_prod, Finset.prod_eq_one fun e _ => hbb.2.1 e, one_pow]
            rw [hs1, one_mul]
            have hfeq : (fun ω => (∏ e ∈ J1, etaE (qBlk K k) e ω) * (∏ e ∈ J1, etaE (qBlk K k) e ω)) =
                fun ω => ∏ e : BlkIdx K, (if e ∈ J1 then ((if ω e then (1:ℝ) else 0) - qBlk K k e) ^ 2 else 1) := by
              funext ω; rw [← Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
              exact Finset.prod_congr rfl fun e _ => by dsimp only [etaE]; ring
            rw [hfeq, probE_prod_indep (qBlk K k) (fun e b => if e ∈ J1 then ((if b then (1:ℝ) else 0) - qBlk K k e) ^ 2 else 1)]
            have hpt_v : ∀ e : BlkIdx K,
                qBlk K k e * (if e ∈ J1 then ((if true = true then (1:ℝ) else 0) - qBlk K k e) ^ 2 else 1) +
                (1 - qBlk K k e) * (if e ∈ J1 then ((if false = true then (1:ℝ) else 0) - qBlk K k e) ^ 2 else 1) =
                if e ∈ J1 then qBlk K k e * (1 - qBlk K k e) else 1 := fun e => by
              by_cases h : e ∈ J1 <;> simp [h] <;> ring
            rw [Finset.prod_congr rfl fun e _ => hpt_v e, Finset.prod_ite_mem, Finset.univ_inter]
            exact Finset.prod_le_prod₀ (fun e _ => mul_nonneg (hqb.hq01 e).1 (by linarith [(hqb.hq01 e).2]))
              fun e _ => by nlinarith [(hqb.hq01 e).1, (hqb.hq01 e).2]
        _ ≤ (3 * M) ^ 2 / 2 := by
            refine (sum_prod_le_pow_div_fact Finset.univ (qBlk K k) (fun e => (hqb.hq01 e).1) 2).trans ?_
            norm_num [Nat.factorial]
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            have hsum_eq : (∑ a₁ ∈ (QaSet K ×ˢ QbSet K).attach, qBlk K k (Sum.inl a₁) +
                ∑ a₂ ∈ (Q1Set K).attach, qBlk K k (Sum.inr a₂)) = ∑ e : BlkIdx K, qBlk K k e := by
              rw [Fintype.sum_sum_type]; rfl
            rw [hsum_eq]
            exact pow_le_pow_left₀ (Finset.sum_nonneg fun e _ => (hqb.hq01 e).1) hQ_sum 2
    set t_all : ℝ := N ^ ((1:ℝ)/50) * (c0 / 8)
    have ht_pos : 0 < t_all := mul_pos (Real.rpow_pos_of_pos hb.hN_pos _) (div_pos hc0_pos (by norm_num))
    have hmk : probE (qBlk K k) (fun ω => if E_all ω then 1 else 0) ≤
        probE (qBlk K k) (fun ω => (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
          (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω) ^ 2) / t_all ^ 2 :=
      (probE_mono hqb.hq01 fun ω => by
        by_cases h1 : E_all ω
        · have h2 : t_all ^ 2 ≤ (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
              (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω) ^ 2 := by
            conv_rhs => rw [← sq_abs]
            exact pow_le_pow_left₀ ht_pos.le h1 2
          rw [ite_eq_left h1, ite_eq_left h2]
        · rw [ite_eq_right h1]; split_ifs <;> norm_num).trans (probE_markov hqb.hq01 (fun _ => sq_nonneg _) (sq_pos_of_pos ht_pos))
    refine (hmk.trans (div_le_div_of_nonneg_right hvar (sq_nonneg t_all))).trans ?_
    have ht2 : t_all ^ 2 = N ^ ((1:ℝ)/25) * c0 ^ 2 / 64 := by
      dsimp only [t_all]
      rw [mul_pow, ← Real.rpow_natCast (N ^ ((1:ℝ)/50)) 2, ← Real.rpow_mul hb.hN_pos.le,
        show (1:ℝ)/50 * ((2 : ℕ) : ℝ) = (1:ℝ)/25 by norm_num]; ring
    rw [ht2]
    have hM2 : M ^ 2 / N ^ ((1:ℝ)/25) ≤ kp ^ 2 / L ^ 2 := by
      calc M ^ 2 / N ^ ((1:ℝ)/25) = (M * N ^ (-(1:ℝ)/50)) ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast (N ^ _) 2, ← Real.rpow_mul hb.hN_pos.le,
              show -(1:ℝ)/50 * ((2 : ℕ) : ℝ) = -((1:ℝ)/25) by norm_num, Real.rpow_neg hb.hN_pos.le, div_eq_mul_inv]
        _ ≤ (kp / L) ^ 2 := pow_le_pow_left₀ (by positivity) hM_N50 2
        _ = kp ^ 2 / L ^ 2 := div_pow _ _ _
    have hrew_r : ((3 * M) ^ 2 / 2) / (N ^ ((1:ℝ)/25) * c0 ^ 2 / 64) =
        288 * (M ^ 2 / N ^ ((1:ℝ)/25)) * (1 / c0) ^ 2 := by
      have hN0 : N ^ ((1:ℝ)/25) ≠ 0 := (Real.rpow_pos_of_pos hb.hN_pos _).ne'
      field_simp [hN0, hc0_pos.ne']; ring
    rw [hrew_r]
    calc _ ≤ 288 * (kp ^ 2 / L ^ 2) * (1 / c0) ^ 2 := by gcongr
      _ = 288 * kp ^ 2 * (1 / c0) ^ 2 / L ^ 2 := by ring
      _ ≤ 1 / (4000 * C2kp) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) (by rw [hC2kp_eq]; positivity), hC2kp_eq]
          have hL2 : (10 : ℝ) ^ 30 * kp ^ 26 * (1 / c0) ^ 2 ≤ L ^ 2 := hlog_c0.trans (le_self_pow₀ (by linarith) (by norm_num))
          calc 288 * kp ^ 2 * (1 / c0) ^ 2 * (4000 * ((10 : ℝ) ^ 8 * kp))
              = (288 * 4000 * (10 : ℝ) ^ 8) * kp ^ 3 * (1 / c0) ^ 2 := by ring
            _ ≤ (10 : ℝ) ^ 30 * kp ^ 26 * (1 / c0) ^ 2 := by
                have hk3 : kp ^ 3 ≤ kp ^ 26 := pow_le_pow_right₀ hkp1 (by norm_num)
                have hm1 : (288 * 4000 * (10 : ℝ) ^ 8) * kp ^ 3 ≤ (10 : ℝ) ^ 30 * kp ^ 26 :=
                  mul_le_mul (by norm_num) hk3 (pow_nonneg (by linarith) 3) (by norm_num)
                exact mul_le_mul_of_nonneg_right hm1 (pow_nonneg (div_nonneg zero_le_one hc0_pos.le) 2)
            _ ≤ 1 * L ^ 2 := by linarith [hL2]
  have hkp_L_big : (10 : ℝ) ^ 30 * kp ≤ L := by
    have h1c : 1 ≤ 1 / c0 := by
      dsimp only [c0]; unfold tIntBlk; rw [one_le_div (by have := etaScaleBlk_pos k; have := uCutBlk_ge1 k; positivity)]
      have he_le1 : etaScaleBlk k ≤ 1 := by
        unfold etaScaleBlk; rw [div_le_one (by positivity)]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
      calc etaScaleBlk k * (1 / 4 : ℝ) ^ 2 / uCutBlk k ≤ 1 * 1 / 1 := by have := uCutBlk_ge1 k; gcongr; norm_num
        _ = 1 := by norm_num
    have h1 : kp ≤ kp ^ 26 := le_self_pow₀ hkp1 (by norm_num)
    have h2 : (1 : ℝ) ≤ (1 / c0) ^ 2 := one_le_pow₀ h1c
    have hmul : (10 : ℝ) ^ 30 * kp * 1 ≤ (10 : ℝ) ^ 30 * kp ^ 26 * (1 / c0) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 zero_le_one
        (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 26))
    linarith [hmul, hlog_c0]
  have hP_dy_lp : ∀ (d : ℕ) (hdK0 : d ≤ K0) (jd : ℕ) (A B : Finset (BlkIdx K)) (s_val : ℝ)
      (hs_abs : |s_val| = 1) (hAB : A = B ∨ Disjoint A B) (c_frac : ℝ)
      (hc_lo : c0 / (256 * ((d + 1 : ℕ) : ℝ) ^ 2) ≤ c_frac),
      probE (qBlk K k) (fun ω =>
        if N ^ ((1:ℝ)/50) * c_frac ≤
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            if ∃ e1 ∈ A, ∃ e2 ∈ B, J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
            then s_val * ∏ e ∈ J, etaE (qBlk K k) e ω else 0|
        then 1 else 0) ≤ (1 / 4 : ℝ) ^ (4 * (d + k + 200)) := by
    intro d hdK0 jd A B s_val hs_abs hAB c_frac hc_lo
    set m_d : ℕ := 2 * (d + k + 200)
    have hm_pos : 1 ≤ m_d := by omega
    have h2m : 2 * m_d = 4 * (d + k + 200) := by omega
    set t_d : ℝ := N ^ ((1:ℝ)/50) * (c0 / (256 * ((d + 1 : ℕ) : ℝ) ^ 2))
    have ht_pos : 0 < t_d := mul_pos (Real.rpow_pos_of_pos hb.hN_pos _)
      (div_pos hc0_pos (mul_pos (by norm_num) (pow_pos (by exact_mod_cast (Nat.succ_pos d)) 2)))
    let F_d : (BlkIdx K → Bool) → ℝ := fun ω =>
      ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
        if ∃ e1 ∈ A, ∃ e2 ∈ B, J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
        then s_val * ∏ e ∈ J, etaE (qBlk K k) e ω else 0
    have hlp : lpNorm (qBlk K k) m_d F_d ≤
        2 * (8 * (Real.sqrt (2 * (m_d : ℝ) * (3 * M)) + 2 * (m_d : ℝ)) * ((2 ^ d : ℕ) : ℝ) ^ (1 / (2 * (m_d : ℝ)))) *
          (8 * (Real.sqrt (2 * (m_d : ℝ) * (4000 * M / (2 : ℝ) ^ d)) + 2 * (m_d : ℝ))) := by
      have hQ0 : 0 ≤ 3 * M := mul_nonneg (by norm_num) hM_pos.le
      have hv00 : 0 ≤ 4000 * M / (2 : ℝ) ^ d := div_nonneg (mul_nonneg (by norm_num) hM_pos.le) (pow_nonneg (by norm_num) d)
      have hbin_d : ∀ j : ℕ, ∑ e ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val = j), qBlk K k e ≤ 4000 * M / (2 : ℝ) ^ d :=
        fun j => (Finset.sum_congr (by ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]) fun _ _ => rfl).le.trans (hv0_bd d hdK0 j)
      have hlp0 := pair_bin_Lp_le (E := BlkIdx K) (q := qBlk K k) hqb.hq01 (m := m_d) (B_num := 2 ^ d) hm_pos
        (uBin d) jd A B s_val hs_abs (Q := 3 * M) (v0 := 4000 * M / (2 : ℝ) ^ d) hQ0 hv00 hQ_sum hbin_d hAB
      refine (le_of_eq (congrArg (lpNorm (qBlk K k) m_d) (funext fun ω => Finset.sum_congr rfl fun J _ => ?_))).trans hlp0
      split_ifs with h1 h2 h3
      · rfl
      · exfalso; apply h2; obtain ⟨e1, he1, e2, he2, rfl, hs⟩ := h1
        exact ⟨e1, he1, e2, he2, by ext x; simp, hs⟩
      · exfalso; apply h1; obtain ⟨e1, he1, e2, he2, rfl, hs⟩ := h3
        exact ⟨e1, he1, e2, he2, by ext x; simp, hs⟩
      · rfl
    have hB_pow : ((2 ^ d : ℕ) : ℝ) ^ (1 / (2 * (m_d : ℝ))) ≤ 2 := by
      rw [show ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ (d : ℝ) by rw [Real.rpow_natCast]; norm_cast,
        ← Real.rpow_mul (by norm_num)]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by rw [mul_one_div, div_le_one (by positivity)]; exact_mod_cast (by omega : d ≤ 2 * m_d))).trans_eq (Real.rpow_one 2)
    have hratio : lpNorm (qBlk K k) m_d F_d / t_d ≤ 1 / 4 := by
      have hlp' := hlp
      have hmd_le_L : (m_d : ℝ) ≤ L := by
        have hdL : (d : ℝ) ≤ L / (5 * Real.log 2) := (by exact_mod_cast hdK0 : (d:ℝ) ≤ K0).trans (Nat.floor_le (by positivity))
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hd' : (d : ℝ) ≤ 2 * L / 5 := hdL.trans ((div_le_div_of_nonneg_left hL_pos.le (by norm_num : (0:ℝ) < 5/2) (by linarith)).trans_eq (by ring))
        have : (m_d : ℝ) = 2 * ((d : ℝ) + kp + 199) := by dsimp only [m_d, kp]; push_cast; ring
        linarith
      have hmd_pos : (0 : ℝ) < m_d := by exact_mod_cast hm_pos
      have hdp_le : ((d + 1 : ℕ) : ℝ) ^ 2 ≤ (m_d : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : d + 1 ≤ m_d)) 2
      have hfac : 2 * (8 * (Real.sqrt (2 * (m_d : ℝ) * (3 * M)) + 2 * (m_d : ℝ)) * 2) *
          (8 * (Real.sqrt (2 * (m_d : ℝ) * (4000 * M / (2 : ℝ) ^ d)) + 2 * (m_d : ℝ))) * N ^ (-(1:ℝ)/50) ≤ c0 / (1024 * ((d + 1 : ℕ) : ℝ) ^ 2) := by
        have hsum_exp : (Real.sqrt (2 * (m_d : ℝ) * (3 * M)) + 2 * (m_d : ℝ)) *
            (Real.sqrt (2 * (m_d : ℝ) * (4000 * M / (2 : ℝ) ^ d)) + 2 * (m_d : ℝ)) * N ^ (-(1:ℝ)/50) =
            (Real.sqrt (6 * (m_d : ℝ) * M) * Real.sqrt (8000 * (m_d : ℝ) * M / (2 : ℝ) ^ d)) * N ^ (-(1:ℝ)/50) +
            2 * (m_d : ℝ) * Real.sqrt (6 * (m_d : ℝ) * M) * N ^ (-(1:ℝ)/50) +
            2 * (m_d : ℝ) * Real.sqrt (8000 * (m_d : ℝ) * M / (2 : ℝ) ^ d) * N ^ (-(1:ℝ)/50) +
            4 * (m_d : ℝ) ^ 2 * N ^ (-(1:ℝ)/50) := by ring
        rw [show 2 * (8 * (Real.sqrt (2 * (m_d : ℝ) * (3 * M)) + 2 * (m_d : ℝ)) * 2) *
            (8 * (Real.sqrt (2 * (m_d : ℝ) * (4000 * M / (2 : ℝ) ^ d)) + 2 * (m_d : ℝ))) * N ^ (-(1:ℝ)/50) =
            256 * ((Real.sqrt (2 * (m_d : ℝ) * (3 * M)) + 2 * (m_d : ℝ)) *
              (Real.sqrt (2 * (m_d : ℝ) * (4000 * M / (2 : ℝ) ^ d)) + 2 * (m_d : ℝ)) * N ^ (-(1:ℝ)/50)) by ring, hsum_exp]
        have h1c : 1 ≤ 1 / c0 := by
          dsimp only [c0]; unfold tIntBlk; rw [one_le_div (by have := etaScaleBlk_pos k; have := uCutBlk_ge1 k; positivity)]
          have he_le1 : etaScaleBlk k ≤ 1 := by
            unfold etaScaleBlk; rw [div_le_one (by positivity)]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
          calc etaScaleBlk k * (1 / 4 : ℝ) ^ 2 / uCutBlk k ≤ 1 * 1 / 1 := by have := uCutBlk_ge1 k; gcongr; norm_num
            _ = 1 := by norm_num
        have hsum_le := l2_fac_bound hb.hN_pos hb.hN_ge1 hL_ge hL_pos hkp1 hkp_L rfl hM_pos.le hM_N50 hN_L10 hc0_pos hc0_inv_le_L hlog_c0 h1c rfl hmd_pos hmd_le_L
        linarith [show (256 : ℝ) * (c0 / (256 * 1024 * ((d + 1 : ℕ) : ℝ) ^ 2)) = c0 / (1024 * ((d + 1 : ℕ) : ℝ) ^ 2) by ring]
      refine (div_le_iff₀ ht_pos).mpr (hlp'.trans ?_)
      have hstep1 : 2 * (8 * (Real.sqrt (2 * (m_d : ℝ) * (3 * M)) + 2 * (m_d : ℝ)) * ((2 ^ d : ℕ) : ℝ) ^ (1 / (2 * (m_d : ℝ)))) *
          (8 * (Real.sqrt (2 * (m_d : ℝ) * (4000 * M / (2 : ℝ) ^ d)) + 2 * (m_d : ℝ))) ≤
          2 * (8 * (Real.sqrt (2 * (m_d : ℝ) * (3 * M)) + 2 * (m_d : ℝ)) * 2) *
          (8 * (Real.sqrt (2 * (m_d : ℝ) * (4000 * M / (2 : ℝ) ^ d)) + 2 * (m_d : ℝ))) := by gcongr
      refine hstep1.trans ?_
      have hpw : N ^ (-(1:ℝ)/50) * N ^ ((1:ℝ)/50) = 1 := by rw [← Real.rpow_add hb.hN_pos]; norm_num
      have hm := mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg hb.hN_pos.le ((1:ℝ)/50))
      calc _ = _ * (N ^ (-(1:ℝ)/50) * N ^ ((1:ℝ)/50)) := by rw [hpw, mul_one]
        _ = (_ * N ^ (-(1:ℝ)/50)) * N ^ ((1:ℝ)/50) := by ring
        _ ≤ (c0 / (1024 * ((d + 1 : ℕ) : ℝ) ^ 2)) * N ^ ((1:ℝ)/50) := hm
        _ = (1 / 4 : ℝ) * t_d := by dsimp only [t_d]; ring
    have hmono_p : probE (qBlk K k) (fun ω =>
        if N ^ ((1:ℝ)/50) * c_frac ≤
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            if ∃ e1 ∈ A, ∃ e2 ∈ B, J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
            then s_val * ∏ e ∈ J, etaE (qBlk K k) e ω else 0|
        then 1 else 0) ≤
        probE (qBlk K k) (fun ω =>
          if t_d ≤
            |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
              if ∃ e1 ∈ A, ∃ e2 ∈ B, J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
              then s_val * ∏ e ∈ J, etaE (qBlk K k) e ω else 0|
          then 1 else 0) :=
      probE_mono hqb.hq01 fun ω => by
        by_cases h1 : N ^ ((1:ℝ)/50) * c_frac ≤
            |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
              if ∃ e1 ∈ A, ∃ e2 ∈ B, J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
              then s_val * ∏ e ∈ J, etaE (qBlk K k) e ω else 0|
        · have h2 : t_d ≤
              |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
                if ∃ e1 ∈ A, ∃ e2 ∈ B, J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
                then s_val * ∏ e ∈ J, etaE (qBlk K k) e ω else 0| :=
            (mul_le_mul_of_nonneg_left hc_lo (Real.rpow_nonneg hb.hN_pos.le _)).trans h1
          rw [ite_eq_left h1, ite_eq_left h2]
        · rw [ite_eq_right h1]; split_ifs <;> norm_num
    refine hmono_p.trans ((lpNorm_markov hqb.hq01 hm_pos (fun ω =>
      ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
        if ∃ e1 ∈ A, ∃ e2 ∈ B, J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
        then s_val * ∏ e ∈ J, etaE (qBlk K k) e ω else 0) ht_pos).trans
      (by rw [h2m]; exact pow_le_pow_left₀ (div_nonneg (lpNorm_nonneg hqb.hq01 m_d _) ht_pos.le) hratio _))
  -- 2. Bound P(E_dy)
  have hP_dy : probE (qBlk K k) (fun ω => if E_dy ω then 1 else 0) ≤ 1 / (4000 * C2kp) := by
    have hsingle : ∀ d ∈ Finset.Icc 1 K0, ∀ jd ∈ Finset.range (2 ^ (d + 1)),
        ∀ (p1 p2 : Fin 2) (s1 s2 : Bool),
        probE (qBlk K k) (fun ω =>
          if N ^ ((1:ℝ)/50) * (c0 / (256 * ((d + 1 : ℕ) : ℝ) ^ 2)) ≤
            |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
              if ∃ e1 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p1.val ∧ decide (0 < sgnBlk K e) = s1),
                 ∃ e2 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p2.val ∧ decide (0 < sgnBlk K e) = s2),
                   J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
              then (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0|
          then 1 else 0) ≤ (1 / 4 : ℝ) ^ (4 * (d + k + 200)) := by
      intro d hd jd _ p1 p2 s1 s2
      have hdK0 : d ≤ K0 := (Finset.mem_Icc.mp hd).2
      set A := Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p1.val ∧ decide (0 < sgnBlk K e) = s1)
      set B := Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p2.val ∧ decide (0 < sgnBlk K e) = s2)
      set s_val : ℝ := (if s1 then (1:ℝ) else -1) * (if s2 then (1:ℝ) else -1)
      have hs_abs : |s_val| = 1 := by dsimp only [s_val]; cases s1 <;> cases s2 <;> norm_num
      have hAB : A = B ∨ Disjoint A B := by
        by_cases heq : p1 = p2 ∧ s1 = s2
        · left; rcases heq with ⟨rfl, rfl⟩; rfl
        · right; refine Finset.disjoint_left.mpr fun e h1 h2 => heq ?_
          have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
          exact ⟨Fin.ext (by rw [← h1'.1, h2'.1]), h1'.2.symm.trans h2'.2⟩
      have hrew_s : (fun ω : BlkIdx K → Bool => ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
          if ∃ e1 ∈ A, ∃ e2 ∈ B, J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
          then (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0) =
          fun ω => ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            if ∃ e1 ∈ A, ∃ e2 ∈ B, J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
            then s_val * ∏ e ∈ J, etaE (qBlk K k) e ω else 0 := by
        funext ω; refine Finset.sum_congr rfl fun J hJ => ?_
        split_ifs with h
        · obtain ⟨e1, he1, e2, he2, rfl, _⟩ := h
          have hne : e1 ≠ e2 := fun heq => by subst heq; have := (Finset.mem_powersetCard.mp hJ).2; simp at this
          have hs_e : ∀ (e : BlkIdx K) (sb : Bool), decide (0 < sgnBlk K e) = sb → sgnBlk K e = if sb then 1 else -1 := fun e sb hsb => by
            rcases eq_or_eq_neg_of_abs_eq (hbb.2.1 e) with h' | h'
            · rw [h'] at hsb ⊢; simp only [zero_lt_one, decide_true] at hsb; rw [← hsb]; rfl
            · rw [h'] at hsb ⊢
              have hneg : decide (0 < (-1 : ℝ)) = false := by simp
              rw [hneg] at hsb; rw [← hsb]; rfl
          rw [Finset.prod_pair hne, hs_e e1 s1 (Finset.mem_filter.mp he1).2.2, hs_e e2 s2 (Finset.mem_filter.mp he2).2.2]
        · rfl
      refine (probE_mono hqb.hq01 fun ω => ?_).trans (hP_dy_lp d hdK0 jd A B s_val hs_abs hAB _ le_rfl)
      have heq_s := congrFun hrew_s ω
      have hiff_s : (N ^ ((1:ℝ)/50) * (c0 / (256 * ((d + 1 : ℕ) : ℝ) ^ 2)) ≤
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            if ∃ e1 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p1.val ∧ decide (0 < sgnBlk K e) = s1),
               ∃ e2 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p2.val ∧ decide (0 < sgnBlk K e) = s2),
                 J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
            then (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0|) ↔
          (N ^ ((1:ℝ)/50) * (c0 / (256 * ((d + 1 : ℕ) : ℝ) ^ 2)) ≤
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            if ∃ e1 ∈ A, ∃ e2 ∈ B, J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
            then s_val * ∏ e ∈ J, etaE (qBlk K k) e ω else 0|) := by
        have hsum_eq : (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            if ∃ e1 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p1.val ∧ decide (0 < sgnBlk K e) = s1),
               ∃ e2 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p2.val ∧ decide (0 < sgnBlk K e) = s2),
                 J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
            then (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0) =
          (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            if ∃ e1 ∈ A, ∃ e2 ∈ B, J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
            then s_val * ∏ e ∈ J, etaE (qBlk K k) e ω else 0) := by
          convert heq_s
        exact Iff.of_eq (congrArg (fun x : ℝ => N ^ ((1:ℝ)/50) * (c0 / (256 * ((d + 1 : ℕ) : ℝ) ^ 2)) ≤ |x|) hsum_eq)
      exact le_of_eq (if_congr hiff_s rfl rfl)
    have hsum_le : probE (qBlk K k) (fun ω => if E_dy ω then 1 else 0) ≤
        ∑ d ∈ Finset.Icc 1 K0, ∑ _jd ∈ Finset.range (2 ^ (d + 1)),
          ∑ _p1 : Fin 2, ∑ _p2 : Fin 2, ∑ _s1 : Bool, ∑ _s2 : Bool, (1 / 4 : ℝ) ^ (4 * (d + k + 200)) := by
      let gInd : (BlkIdx K → Bool) → ℕ → ℕ → Fin 2 → Fin 2 → Bool → Bool → ℝ :=
        fun ω d jd p1 p2 s1 s2 =>
          if N ^ ((1:ℝ)/50) * (c0 / (256 * ((d + 1 : ℕ) : ℝ) ^ 2)) ≤
            |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
              if ∃ e1 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p1.val ∧ decide (0 < sgnBlk K e) = s1),
                 ∃ e2 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p2.val ∧ decide (0 < sgnBlk K e) = s2),
                   J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
              then (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0|
          then 1 else 0
      have hg_nn : ∀ ω d jd p1 p2 s1 s2, 0 ≤ gInd ω d jd p1 p2 s1 s2 := fun _ _ _ _ _ _ _ => by
        dsimp only [gInd]; split_ifs <;> norm_num
      calc _ ≤ probE (qBlk K k) (fun ω =>
              ∑ d ∈ Finset.Icc 1 K0, ∑ jd ∈ Finset.range (2 ^ (d + 1)),
                ∑ p1 : Fin 2, ∑ p2 : Fin 2, ∑ s1 : Bool, ∑ s2 : Bool, gInd ω d jd p1 p2 s1 s2) :=
            probE_mono hqb.hq01 fun ω => by
              by_cases h : E_dy ω
              · rw [ite_eq_left h]
                obtain ⟨d, hd, jd, hjd, p1, p2, s1, s2, hbd⟩ := h
                have h1 : (1 : ℝ) = gInd ω d jd p1 p2 s1 s2 := (ite_eq_left hbd).symm
                rw [h1]
                exact (Finset.single_le_sum (f := fun s2 => gInd ω d jd p1 p2 s1 s2) (fun _ _ => hg_nn _ _ _ _ _ _ _) (Finset.mem_univ s2)).trans
                  ((Finset.single_le_sum (f := fun s1 => ∑ s2 : Bool, gInd ω d jd p1 p2 s1 s2)
                      (fun _ _ => Finset.sum_nonneg fun _ _ => hg_nn _ _ _ _ _ _ _) (Finset.mem_univ s1)).trans
                  ((Finset.single_le_sum (f := fun p2 => ∑ s1 : Bool, ∑ s2 : Bool, gInd ω d jd p1 p2 s1 s2)
                      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg_nn _ _ _ _ _ _ _) (Finset.mem_univ p2)).trans
                  ((Finset.single_le_sum (f := fun p1 => ∑ p2 : Fin 2, ∑ s1 : Bool, ∑ s2 : Bool, gInd ω d jd p1 p2 s1 s2)
                      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg_nn _ _ _ _ _ _ _) (Finset.mem_univ p1)).trans
                  ((Finset.single_le_sum (f := fun jd => ∑ p1 : Fin 2, ∑ p2 : Fin 2, ∑ s1 : Bool, ∑ s2 : Bool, gInd ω d jd p1 p2 s1 s2)
                      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg_nn _ _ _ _ _ _ _) hjd).trans
                  (Finset.single_le_sum (f := fun d => ∑ jd ∈ Finset.range (2 ^ (d + 1)), ∑ p1 : Fin 2, ∑ p2 : Fin 2, ∑ s1 : Bool, ∑ s2 : Bool, gInd ω d jd p1 p2 s1 s2)
                      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg_nn _ _ _ _ _ _ _) hd)))))
              · rw [ite_eq_right h]
                exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg_nn _ _ _ _ _ _ _
        _ = ∑ d ∈ Finset.Icc 1 K0, ∑ jd ∈ Finset.range (2 ^ (d + 1)),
              ∑ p1 : Fin 2, ∑ p2 : Fin 2, ∑ s1 : Bool, ∑ s2 : Bool, probE (qBlk K k) (fun ω => gInd ω d jd p1 p2 s1 s2) := by
            simp_rw [probE_sum]
        _ ≤ _ := Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun jd hjd =>
            Finset.sum_le_sum fun p1 _ => Finset.sum_le_sum fun p2 _ =>
            Finset.sum_le_sum fun s1 _ => Finset.sum_le_sum fun s2 _ => hsingle d hd jd hjd p1 p2 s1 s2
    refine hsum_le.trans ?_
    have hterm : ∀ d : ℕ, ∑ _jd ∈ Finset.range (2 ^ (d + 1)),
        ∑ _p1 : Fin 2, ∑ _p2 : Fin 2, ∑ _s1 : Bool, ∑ _s2 : Bool, (1 / 4 : ℝ) ^ (4 * (d + k + 200)) ≤
        (1 / 2 : ℝ) ^ (d + 8 * k + 1001) := fun d => by
      simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [show (1 / 4 : ℝ) ^ (4 * (d + k + 200)) = (1 / 2 : ℝ) ^ (8 * d + 8 * k + 1600) by
        conv_rhs => rw [show (8 * d + 8 * k + 1600 : ℕ) = 2 * (4 * (d + k + 200)) by ring, pow_mul,
          show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]]
      calc (2 : ℝ) ^ (d + 1) * (2 * (2 * (2 * (2 * (1 / 2 : ℝ) ^ (8 * d + 8 * k + 1600)))))
          = (2 : ℝ) ^ (d + 5) * (1 / 2 : ℝ) ^ (8 * d + 8 * k + 1600) := by
              rw [show (2 : ℝ) ^ (d + 1) * (2 * (2 * (2 * (2 * (1 / 2 : ℝ) ^ (8 * d + 8 * k + 1600))))) =
                ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ 4) * (1 / 2 : ℝ) ^ (8 * d + 8 * k + 1600) by ring,
                ← pow_add, show d + 1 + 4 = d + 5 by omega]
        _ = (1 / 2 : ℝ) ^ (7 * d + 8 * k + 1595) := by
            rw [show (2 : ℝ) ^ (d + 5) * (1 / 2 : ℝ) ^ (8 * d + 8 * k + 1600) =
              ((2 : ℝ) ^ (d + 5) * (1 / 2 : ℝ) ^ (d + 5)) * (1 / 2 : ℝ) ^ (7 * d + 8 * k + 1595) by
              rw [mul_assoc, ← pow_add, show (d + 5) + (7 * d + 8 * k + 1595) = 8 * d + 8 * k + 1600 by omega]]
            have hc1 : (2 : ℝ) ^ (d + 5) * (1 / 2 : ℝ) ^ (d + 5) = 1 := by rw [← mul_pow]; norm_num
            rw [hc1, one_mul]
        _ ≤ (1 / 2 : ℝ) ^ (d + 8 * k + 1001) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have heval : ∑ d ∈ Finset.Icc 1 K0, (1 / 2 : ℝ) ^ (d + 8 * k + 1001) ≤ (1 / 2 : ℝ) ^ (8 * k + 1000) := by
      calc _ = (1 / 2 : ℝ) ^ (8 * k + 1001) * ∑ d ∈ Finset.Icc 1 K0, (1 / 2 : ℝ) ^ d := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by rw [← pow_add]; congr 1; ring
        _ ≤ (1 / 2 : ℝ) ^ (8 * k + 1001) * ∑ d ∈ Finset.range (K0 + 1), (1 / 2 : ℝ) ^ d :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (fun d hd => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hd).2; omega))
              fun _ _ _ => by positivity) (by positivity)
        _ ≤ (1 / 2 : ℝ) ^ (8 * k + 1001) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            rw [show ((1 / 2 : ℝ) ^ (K0 + 1) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (K0 + 1)) by ring]
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (K0 + 1)]
        _ = (1 / 2 : ℝ) ^ (8 * k + 1000) := by rw [pow_succ]; ring
    refine ((Finset.sum_le_sum fun d _ => hterm d).trans heval).trans ?_
    rw [one_div_pow, one_div_le_one_div (by positivity) (by rw [hC2kp_eq]; positivity), hC2kp_eq]
    have hkp_2 : kp ≤ (2 : ℝ) ^ (8 * k + 1) := by
      calc kp = ((k + 1 : ℕ) : ℝ) := rfl
        _ ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
        _ ≤ (2 : ℝ) ^ (8 * k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4000 : (4000 : ℝ) * (10 : ℝ) ^ 8 ≤ (2 : ℝ) ^ 999 :=
      (by norm_num : (4000 : ℝ) * (10 : ℝ) ^ 8 ≤ (2 : ℝ) ^ 40).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    calc 4000 * ((10 : ℝ) ^ 8 * kp) = (4000 * (10 : ℝ) ^ 8) * kp := by ring
      _ ≤ (2 : ℝ) ^ 999 * (2 : ℝ) ^ (8 * k + 1) := mul_le_mul h4000 hkp_2 (by linarith) (pow_nonneg (by norm_num) 999)
      _ = (2 : ℝ) ^ (8 * k + 1000) := by rw [← pow_add]; congr 1; ring
  -- 3. Bound P(E_bd1) and P(E_bd2)
  have hP_bd1 : probE (qBlk K k) (fun ω => if E_bd1 ω then 1 else 0) ≤ 1 / (4000 * C2kp) := by
    set v0 : ℝ := 4000 * M / (2 : ℝ) ^ K0
    have hv0_pos : 0 < v0 := by positivity
    have hw_bd : ∀ j e1, |w_bd j e1| ≤ v0 := fun j e1 => by
      have hw_nn : 0 ≤ w_bd j e1 := Finset.sum_nonneg fun e2 _ => (hqb.hq01 e2).1
      rw [abs_of_nonneg hw_nn]
      by_cases hle : (uBin K0 e1).val ≤ j
      · calc _ ≤ ∑ e2 ∈ Finset.univ.filter (fun e2 : BlkIdx K => (uBin K0 e2).val = j - (uBin K0 e1).val), qBlk K k e2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun e2 he2 =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp he2).2.2; omega⟩)
                fun e2 _ _ => (hqb.hq01 e2).1
          _ ≤ v0 := hv0_bd K0 le_rfl (j - (uBin K0 e1).val)
      · rw [show w_bd j e1 = 0 from Finset.sum_eq_zero fun e2 he2 => by
          have := (Finset.mem_filter.mp he2).2.2; omega]; exact hv0_pos.le
    set t_b : ℝ := N ^ ((1:ℝ)/50) * (c0 / 128)
    have ht_b_pos : 0 < t_b := mul_pos (Real.rpow_pos_of_pos hb.hN_pos _) (div_pos hc0_pos (by norm_num))
    have hV_bd : ∀ j, ∑ e1 : BlkIdx K, qBlk K k e1 * (w_bd j e1) ^ 2 ≤ 3 * M * v0 ^ 2 := fun j =>
      calc _ ≤ ∑ e1 : BlkIdx K, qBlk K k e1 * v0 ^ 2 := Finset.sum_le_sum fun e1 _ =>
              mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw_bd j e1) 2) (hqb.hq01 e1).1
        _ = (∑ e1 : BlkIdx K, qBlk K k e1) * v0 ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ 3 * M * v0 ^ 2 := mul_le_mul_of_nonneg_right hQ_sum (sq_nonneg v0)
    have hmin : N ^ ((1:ℝ)/10) ≤ min (t_b ^ 2 / (4 * (3 * M * v0 ^ 2))) (t_b / (2 * v0)) := by
      have hv0_le : v0 ≤ 8000 * kp * N ^ (-(9:ℝ)/50) / L := by
        dsimp only [v0]
        calc 4000 * M / (2 : ℝ) ^ K0 ≤ 4000 * (kp * N ^ ((1:ℝ)/50) / L) / (N ^ ((1:ℝ)/5) / 2) :=
              div_le_div₀ (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hb.hN_pos.le _)) hL_pos.le))
                (mul_le_mul_of_nonneg_left hM_le (by norm_num))
                (div_pos (Real.rpow_pos_of_pos hb.hN_pos _) (by norm_num)) h2K0_lo.le
          _ = 8000 * kp * (N ^ ((1:ℝ)/50) / N ^ ((1:ℝ)/5)) / L := by ring
          _ = 8000 * kp * N ^ (-(9:ℝ)/50) / L := by
              rw [← Real.rpow_sub hb.hN_pos, show (1:ℝ)/50 - (1:ℝ)/5 = -(9:ℝ)/50 by norm_num]
      have hratio1 : N ^ ((1:ℝ)/10) ≤ t_b / (2 * v0) := by
        rw [le_div_iff₀ (by positivity)]
        have h1' : 2 * v0 * N ^ ((1:ℝ)/10) ≤ 16000 * (kp / L) * N ^ (-(4:ℝ)/50) := by
          calc _ ≤ 2 * (8000 * kp * N ^ (-(9:ℝ)/50) / L) * N ^ ((1:ℝ)/10) := by gcongr
            _ = 16000 * (kp / L) * (N ^ (-(9:ℝ)/50) * N ^ ((1:ℝ)/10)) := by ring
            _ = _ := by rw [← Real.rpow_add hb.hN_pos, show -(9:ℝ)/50 + (1:ℝ)/10 = -(4:ℝ)/50 by norm_num]
        have h2' : 16000 * (128 / c0) ≤ N ^ ((1:ℝ)/10) := by
          have h1c : 16000 * 128 * (1 / c0) ≤ (10 : ℝ) ^ 10 * L := by
            have : (16000 * 128 : ℝ) ≤ (10 : ℝ) ^ 10 := by norm_num
            nlinarith [hc0_inv_le_L, show 0 ≤ 1 / c0 by positivity]
          have hL_le : (10 : ℝ) ^ 10 * L ≤ L ^ 10 := by
            have : (10 : ℝ) ^ 10 ≤ L ^ 9 := by
              calc (10:ℝ)^10 ≤ (100:ℝ)^9 := by norm_num
                _ ≤ L ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith) 9
            nlinarith
          have heq1 : 16000 * (128 / c0) = 16000 * 128 * (1 / c0) := by ring
          rw [heq1]
          exact (h1c.trans hL_le).trans
            (hN_L10.trans (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by norm_num)))
        calc N ^ ((1:ℝ)/10) * (2 * v0) = 2 * v0 * N ^ ((1:ℝ)/10) := mul_comm _ _
          _ ≤ 16000 * (kp / L) * N ^ (-(4:ℝ)/50) := h1'
          _ ≤ 16000 * 1 * N ^ (-(4:ℝ)/50) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((div_le_one hL_pos).mpr hkp_L) (by norm_num)) (Real.rpow_nonneg hb.hN_pos.le _)
          _ ≤ (c0 / 128) * N ^ ((1:ℝ)/10) * N ^ (-(4:ℝ)/50) := by
              have := mul_le_mul_of_nonneg_left h2' (div_nonneg hc0_pos.le (by norm_num : (0:ℝ) ≤ 128))
              rw [show c0 / 128 * (16000 * (128 / c0)) = 16000 by field_simp [hc0_pos.ne']] at this
              exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hb.hN_pos.le _)
          _ = N ^ ((1:ℝ)/50) * (c0 / 128) := by
              rw [mul_assoc, ← Real.rpow_add hb.hN_pos, show (1:ℝ)/10 + -(4:ℝ)/50 = (1:ℝ)/50 by norm_num]; ring
      have hratio2 : N ^ ((1:ℝ)/10) ≤ t_b ^ 2 / (4 * (3 * M * v0 ^ 2)) := by
        rw [le_div_iff₀ (by positivity)]
        have hM_v2 : M * v0 ^ 2 ≤ 8000 ^ 2 * (kp / L) ^ 3 * N ^ (-(17:ℝ)/50) := by
          calc M * v0 ^ 2 ≤ (kp * N ^ ((1:ℝ)/50) / L) * (8000 * kp * N ^ (-(9:ℝ)/50) / L) ^ 2 := by gcongr
            _ = 8000 ^ 2 * (kp / L) ^ 3 * (N ^ ((1:ℝ)/50) * (N ^ (-(9:ℝ)/50)) ^ 2) := by ring
            _ = _ := by
                rw [← Real.rpow_natCast (N ^ _) 2, ← Real.rpow_mul hb.hN_pos.le, ← Real.rpow_add hb.hN_pos,
                  show (1:ℝ)/50 + -(9:ℝ)/50 * ((2 : ℕ) : ℝ) = -(17:ℝ)/50 by norm_num]
        have h12 : 12 * 8000 ^ 2 * (128 / c0) ^ 2 ≤ N ^ ((28:ℝ)/100) := by
          have h1c : 12 * 8000 ^ 2 * 128 ^ 2 * (1 / c0) ^ 2 ≤ L ^ 10 := by
            have h1 : (12 * 8000 ^ 2 * 128 ^ 2 : ℝ) ≤ L ^ 8 := by
              calc _ ≤ (1000 : ℝ) ^ 8 := by norm_num
                _ ≤ L ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) 8
            have h2 : (1 / c0) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hc0_inv_le_L 2
            nlinarith [pow_nonneg hL_pos.le 2]
          have heq2 : 12 * 8000 ^ 2 * (128 / c0) ^ 2 = 12 * 8000 ^ 2 * 128 ^ 2 * (1 / c0) ^ 2 := by ring
          rw [heq2]
          exact h1c.trans (hN_L10.trans (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by norm_num)))
        calc N ^ ((1:ℝ)/10) * (4 * (3 * M * v0 ^ 2)) = 12 * (M * v0 ^ 2) * N ^ ((1:ℝ)/10) := by ring
          _ ≤ 12 * (8000 ^ 2 * (kp / L) ^ 3 * N ^ (-(17:ℝ)/50)) * N ^ ((1:ℝ)/10) := by gcongr
          _ ≤ 12 * 8000 ^ 2 * 1 * N ^ (-(24:ℝ)/100) := by
              rw [show 12 * (8000 ^ 2 * (kp / L) ^ 3 * N ^ (-(17:ℝ)/50)) * N ^ ((1:ℝ)/10) =
                12 * 8000 ^ 2 * (kp / L) ^ 3 * (N ^ (-(17:ℝ)/50) * N ^ ((1:ℝ)/10)) by ring,
                ← Real.rpow_add hb.hN_pos, show -(17:ℝ)/50 + (1:ℝ)/10 = -(24:ℝ)/100 by norm_num]
              gcongr; exact pow_le_one₀ (by positivity) ((div_le_one hL_pos).mpr hkp_L)
          _ ≤ (c0 / 128) ^ 2 * N ^ ((28:ℝ)/100) * N ^ (-(24:ℝ)/100) := by
              have := mul_le_mul_of_nonneg_left h12 (show 0 ≤ (c0 / 128) ^ 2 by positivity)
              rw [show (c0 / 128) ^ 2 * (12 * 8000 ^ 2 * (128 / c0) ^ 2) = 12 * 8000 ^ 2 by field_simp [hc0_pos.ne']] at this
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = t_b ^ 2 := by
              dsimp only [t_b]; rw [mul_pow, ← Real.rpow_natCast (N ^ _) 2, ← Real.rpow_mul hb.hN_pos.le,
                mul_assoc, ← Real.rpow_add hb.hN_pos,
                show (28:ℝ)/100 + -(24:ℝ)/100 = (1:ℝ)/50 * ((2 : ℕ) : ℝ) by norm_num]; ring
      exact le_min hratio2 hratio1
    have hsum_bd : probE (qBlk K k) (fun ω => if E_bd1 ω then 1 else 0) ≤
        ((2 ^ (K0 + 1) : ℕ) : ℝ) * (2 * Real.exp (-(N ^ ((1:ℝ)/10)))) := by
      let gB : (BlkIdx K → Bool) → ℕ → ℝ := fun ω j =>
        if t_b ≤ |∑ e1 : BlkIdx K, w_bd j e1 * etaE (qBlk K k) e1 ω| then 1 else 0
      have hgB_nn : ∀ ω j, 0 ≤ gB ω j := fun _ _ => by dsimp only [gB]; split_ifs <;> norm_num
      calc _ ≤ probE (qBlk K k) (fun ω => ∑ j ∈ Finset.range (2 ^ (K0 + 1)), gB ω j) :=
            probE_mono hqb.hq01 fun ω => by
              by_cases h : E_bd1 ω
              · rw [ite_eq_left h]
                obtain ⟨j, hj, hbd⟩ := h
                have h1 : (1 : ℝ) = gB ω j := (ite_eq_left hbd).symm
                rw [h1]
                exact Finset.single_le_sum (f := fun j => gB ω j) (fun _ _ => hgB_nn _ _) hj
              · rw [ite_eq_right h]; exact Finset.sum_nonneg fun _ _ => hgB_nn _ _
        _ = ∑ j ∈ Finset.range (2 ^ (K0 + 1)), probE (qBlk K k) (fun ω => gB ω j) := probE_sum _ _ _
        _ ≤ ∑ _j ∈ Finset.range (2 ^ (K0 + 1)), (2 * Real.exp (-(N ^ ((1:ℝ)/10)))) :=
            Finset.sum_le_sum fun j _ =>
              (bernstein_abs_tail hqb.hq01 (w_bd j) hv0_pos (hw_bd j) (by positivity) (hV_bd j) ht_b_pos.le).trans
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine hsum_bd.trans ?_
    have h2K_le : ((2 ^ (K0 + 1) : ℕ) : ℝ) ≤ 2 * N ^ ((1:ℝ)/5) := by push_cast; rw [pow_succ]; linarith
    have hexp_sm : 4 * N ^ ((1:ℝ)/5) * (4000 * C2kp) ≤ Real.exp (N ^ ((1:ℝ)/10)) := by
      have hN10_ge : 4000 * C2kp ≤ N ^ ((1:ℝ)/10) := by
        rw [hC2kp_eq]
        exact (by linarith : 4000 * ((10:ℝ)^8 * kp) ≤ (10:ℝ)^30 * kp).trans
          (hkp_L_big.trans ((le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans
            (hN_L10.trans (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by norm_num)))))
      have hsum4 : (N ^ ((1:ℝ)/10)) ^ 4 / 24 ≤ Real.exp (N ^ ((1:ℝ)/10)) := by
        simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (N ^ ((1:ℝ)/10)) (by positivity) 4
      have hN10_4 : 96 * N ^ ((1:ℝ)/5) * N ^ ((1:ℝ)/10) ≤ (N ^ ((1:ℝ)/10)) ^ 4 := by
        have h96 : (96 : ℝ) ≤ N ^ ((1:ℝ)/10) := by
          have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/10)
          rw [← Real.exp_mul] at h; exact (by linarith [Real.add_one_le_exp (4000 : ℝ)] : (96:ℝ) ≤ Real.exp (40000 * (1/10))).trans h
        rw [show (N ^ ((1:ℝ)/10)) ^ 4 = N ^ ((1:ℝ)/10) * (N ^ ((1:ℝ)/10) * N ^ ((1:ℝ)/10)) * N ^ ((1:ℝ)/10) by ring,
          ← Real.rpow_add hb.hN_pos, show (1:ℝ)/10 + (1:ℝ)/10 = (1:ℝ)/5 by norm_num]; gcongr
      calc 4 * N ^ ((1:ℝ)/5) * (4000 * C2kp) ≤ 4 * N ^ ((1:ℝ)/5) * N ^ ((1:ℝ)/10) := by gcongr
        _ ≤ (N ^ ((1:ℝ)/10)) ^ 4 / 24 := by linarith
        _ ≤ Real.exp (N ^ ((1:ℝ)/10)) := hsum4
    calc _ ≤ 2 * N ^ ((1:ℝ)/5) * (2 * Real.exp (-(N ^ ((1:ℝ)/10)))) := by gcongr
      _ = 4 * N ^ ((1:ℝ)/5) / Real.exp (N ^ ((1:ℝ)/10)) := by rw [Real.exp_neg]; ring
      _ ≤ 1 / (4000 * C2kp) := by rw [div_le_div_iff₀ (Real.exp_pos _) (by rw [hC2kp_eq]; positivity)]; linarith
  have hP_bd2 : probE (qBlk K k) (fun ω => if E_bd2 ω then 1 else 0) ≤ 1 / (4000 * C2kp) := by
    have hsum_le : probE (qBlk K k) (fun ω => if E_bd2 ω then 1 else 0) ≤
        ∑ _j ∈ Finset.range (2 ^ (K0 + 1)), (1 / 4 : ℝ) ^ (4 * (K0 + k + 200)) := by
      calc _ ≤ probE (qBlk K k) (fun ω => ∑ j ∈ Finset.range (2 ^ (K0 + 1)),
              if N ^ ((1:ℝ)/50) * (c0 / 64) ≤
                |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
                  if ∃ e1 ∈ (Finset.univ : Finset (BlkIdx K)), ∃ e2 ∈ (Finset.univ : Finset (BlkIdx K)),
                       J = {e1, e2} ∧ (uBin K0 e1).val + (uBin K0 e2).val = j
                  then (1 : ℝ) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0|
              then 1 else 0) :=
            probE_mono hqb.hq01 fun ω => by
              split_ifs with h
              · obtain ⟨j, hj, hbd⟩ := h
                have hbd' : N ^ ((1:ℝ)/50) * (c0 / 64) ≤
                    |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
                      if ∃ e1 ∈ (Finset.univ : Finset (BlkIdx K)), ∃ e2 ∈ (Finset.univ : Finset (BlkIdx K)),
                           J = {e1, e2} ∧ (uBin K0 e1).val + (uBin K0 e2).val = j
                      then (1 : ℝ) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0| := by
                  simpa only [one_mul] using hbd
                let gB2 : ℕ → ℝ := fun j =>
                  if N ^ ((1:ℝ)/50) * (c0 / 64) ≤
                    |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
                      if ∃ e1 ∈ (Finset.univ : Finset (BlkIdx K)), ∃ e2 ∈ (Finset.univ : Finset (BlkIdx K)),
                           J = {e1, e2} ∧ (uBin K0 e1).val + (uBin K0 e2).val = j
                      then (1 : ℝ) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0|
                  then 1 else 0
                have h1 : (1 : ℝ) = gB2 j := (ite_eq_left hbd').symm
                exact h1.le.trans (Finset.single_le_sum (f := gB2) (fun _ _ => by dsimp only [gB2]; split_ifs <;> norm_num) hj)
              · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        _ = ∑ j ∈ Finset.range (2 ^ (K0 + 1)), probE (qBlk K k) _ := probE_sum _ _ _
        _ ≤ _ := Finset.sum_le_sum fun j _ => hP_dy_lp K0 le_rfl j Finset.univ Finset.univ 1 (by norm_num) (Or.inl rfl) (c0 / 64)
            (div_le_div_of_nonneg_left hc0_pos.le (by norm_num) (by
              have : (1 : ℝ) ≤ ((K0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K0 + 1)
              nlinarith))
    refine hsum_le.trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (1 / 4 : ℝ) ^ (4 * (K0 + k + 200)) = (1 / 2 : ℝ) ^ (8 * K0 + 8 * k + 1600) by
      conv_rhs => rw [show (8 * K0 + 8 * k + 1600 : ℕ) = 2 * (4 * (K0 + k + 200)) by ring, pow_mul,
        show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]]
    have h1 : (2 : ℝ) ^ (K0 + 1) * (1 / 2 : ℝ) ^ (8 * K0 + 8 * k + 1600) ≤ (1 / 2 : ℝ) ^ (8 * k + 1000) := by
      rw [show (2 : ℝ) ^ (K0 + 1) * (1 / 2 : ℝ) ^ (8 * K0 + 8 * k + 1600) =
        ((2 : ℝ) ^ (K0 + 1) * (1 / 2 : ℝ) ^ (K0 + 1)) * (1 / 2 : ℝ) ^ (7 * K0 + 8 * k + 1599) by
        rw [mul_assoc, ← pow_add, show (K0 + 1) + (7 * K0 + 8 * k + 1599) = 8 * K0 + 8 * k + 1600 by omega]]
      have hc1 : (2 : ℝ) ^ (K0 + 1) * (1 / 2 : ℝ) ^ (K0 + 1) = 1 := by rw [← mul_pow]; norm_num
      rw [hc1, one_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    refine h1.trans ?_
    rw [one_div_pow, one_div_le_one_div (by positivity) (by rw [hC2kp_eq]; positivity), hC2kp_eq]
    have hkp_2 : kp ≤ (2 : ℝ) ^ (8 * k + 1) :=
      (by dsimp only [kp]; exact_mod_cast Nat.lt_two_pow_self.le : kp ≤ (2 : ℝ) ^ (k + 1)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have h4000 : (4000 : ℝ) * (10 : ℝ) ^ 8 ≤ (2 : ℝ) ^ 999 :=
      (by norm_num : (4000 : ℝ) * (10 : ℝ) ^ 8 ≤ (2 : ℝ) ^ 40).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    calc 4000 * ((10 : ℝ) ^ 8 * kp) = (4000 * (10 : ℝ) ^ 8) * kp := by ring
      _ ≤ (2 : ℝ) ^ 999 * (2 : ℝ) ^ (8 * k + 1) := mul_le_mul h4000 hkp_2 (by linarith) (pow_nonneg (by norm_num) 999)
      _ = (2 : ℝ) ^ (8 * k + 1000) := by rw [← pow_add]; congr 1; ring
  have hdet : ∀ ω, ¬E_all ω → ¬E_dy ω → ¬E_bd1 ω → ¬E_bd2 ω →
      ¬∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ 2⌋₊,
        tIntBlk k 2 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/100) *
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
              ∏ e ∈ J, etaE (qBlk K k) e ω| := fun ω hna hnd hnb1 hnb2 =>
    l2_det_implication hK hkp_L hqb hbb K0 hK0_ge h2K0_lo hu_range uBin (fun _ _ => rfl) bReal (fun _ _ => rfl) hb_half hQ_sum hv0_bd hN_L10 hc0_inv_le_L ω hna hnd hnb1 hnb2
  have hU : probE (qBlk K k) (fun ω =>
      if ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ 2⌋₊,
        tIntBlk k 2 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/100) *
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
              ∏ e ∈ J, etaE (qBlk K k) e ω|
      then 1 else 0) ≤
      probE (qBlk K k) (fun ω => if E_all ω then 1 else 0) +
      probE (qBlk K k) (fun ω => if E_dy ω then 1 else 0) +
      probE (qBlk K k) (fun ω => if E_bd1 ω then 1 else 0) +
      probE (qBlk K k) (fun ω => if E_bd2 ω then 1 else 0) := by
    rw [← probE_add, ← probE_add, ← probE_add]
    refine probE_mono hqb.hq01 fun ω => ?_
    have hprop : ∀ (P Q R S T : Prop) [Decidable P] [Decidable Q] [Decidable R] [Decidable S] [Decidable T],
        (¬P → ¬Q → ¬R → ¬S → ¬T) →
        (if T then (1 : ℝ) else 0) ≤ (if P then 1 else 0) + (if Q then 1 else 0) + (if R then 1 else 0) + (if S then 1 else 0) :=
      fun P Q R S T _ _ _ _ _ h => by
        by_cases hP : P
        · rw [ite_eq_left hP]; split_ifs <;> linarith
        by_cases hQ : Q
        · rw [ite_eq_right hP, ite_eq_left hQ]; split_ifs <;> linarith
        by_cases hR : R
        · rw [ite_eq_right hP, ite_eq_right hQ, ite_eq_left hR]; split_ifs <;> linarith
        by_cases hS : S
        · rw [ite_eq_right hP, ite_eq_right hQ, ite_eq_right hR, ite_eq_left hS]; split_ifs <;> linarith
        rw [ite_eq_right hP, ite_eq_right hQ, ite_eq_right hR, ite_eq_right hS, ite_eq_right (h hP hQ hR hS)]; norm_num
    exact @hprop (E_all ω) (E_dy ω) (E_bd1 ω) (E_bd2 ω) _ _ _ _ _ (Classical.propDecidable _) (hdet ω)
  calc _ ≤ 1 / (4000 * C2kp) + 1 / (4000 * C2kp) + 1 / (4000 * C2kp) + 1 / (4000 * C2kp) := by linarith
    _ = 1 / (1000 * C2kp) := by ring

end BH04
end