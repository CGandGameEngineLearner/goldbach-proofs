import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.SparseChaos1
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHBlock
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.SparseChaos2A

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical

/-- Helper: `log(2 + a⁻¹) ≤ log N` for `a ≥ N^(-1/4)` and `N ≥ exp 40000`. -/
private lemma log_inv_le_logN {N a : ℝ} (hN_exp : Real.exp 40000 ≤ N) (ha0 : 0 < a)
    (ha_lo : N ^ (-(1:ℝ)/4) ≤ a) : Real.log (2 + a⁻¹) ≤ Real.log N := by
  have hN_pos : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hN_exp
  have hinv : a⁻¹ ≤ N ^ ((1:ℝ)/4) := by
    calc a⁻¹ ≤ (N ^ (-(1:ℝ)/4))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hN_pos _) ha_lo
      _ = N ^ ((1:ℝ)/4) := by rw [show (-(1:ℝ)/4 : ℝ) = -((1:ℝ)/4) by ring, Real.rpow_neg hN_pos.le, inv_inv]
  have hN34 : (2 : ℝ) ≤ N ^ ((3:ℝ)/4) := by
    have h := Real.rpow_le_rpow (Real.exp_pos _).le hN_exp (by norm_num : (0:ℝ) ≤ 3/4)
    rw [← Real.exp_mul] at h
    exact (by linarith [Real.add_one_le_exp (30000 : ℝ)] : (2:ℝ) ≤ Real.exp (40000 * (3/4))).trans h
  have hN14 : N ^ ((1:ℝ)/4) ≤ N / 2 := by
    have hsp : N = N ^ ((1:ℝ)/4) * N ^ ((3:ℝ)/4) := by rw [← Real.rpow_add hN_pos]; norm_num
    nlinarith [Real.rpow_nonneg hN_pos.le ((1:ℝ)/4)]
  have h4 : (4 : ℝ) ≤ N := by linarith [hN_exp, Real.add_one_le_exp (40000 : ℝ)]
  exact Real.log_le_log (by linarith [inv_pos.mpr ha0]) (by linarith)

set_option maxHeartbeats 800000 in
/-- RH dyadic bin `q`-mass bound: elements with `⌊2^d * log(m_e/N)/4⌋ = j` have total `q`-mass `≤ 4000 * M / 2^d`. -/
lemma blk_dyadic_bin_q_le (hRH : RiemannHypothesis) {K k d : ℕ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hkK : ((k + 1 : ℕ) : ℝ) ≤ Real.log ((K ^ 2 : ℕ) : ℝ))
    (hd : d ≤ ⌊Real.log ((K ^ 2 : ℕ) : ℝ) / (5 * Real.log 2)⌋₊) (j : ℕ) :
    ∑ e ∈ Finset.univ.filter (fun e : BlkIdx K =>
      ⌊(2 : ℝ) ^ d * (Real.log ((mBlk K e : ℝ) / ((K ^ 2 : ℕ) : ℝ)) / 4)⌋₊ = j),
      qBlk K k e ≤ 4000 * (MBlk K k : ℝ) / (2 : ℝ) ^ d := by
  have hb := aBox_bounds hK
  have hqb := q_bounds hRH hK hkK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set M : ℝ := (MBlk K k : ℝ)
  have hN_pos : 0 < N := hb.hN_pos
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  by_cases hd6 : d ≤ 6
  · calc _ ≤ ∑ e : BlkIdx K, qBlk K k e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => (hqb.hq01 e).1
      _ ≤ 3 * M := hqb.hsum_all
      _ ≤ 4000 * M / (2 : ℝ) ^ d := by
          rw [le_div_iff₀ h2d_pos]
          have h64 : (2 : ℝ) ^ d ≤ 64 := by
            calc (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (6 : ℕ) := pow_le_pow_right₀ (by norm_num) hd6
              _ = 64 := by norm_num
          nlinarith [Nat.cast_nonneg (α := ℝ) (MBlk K k)]
  push Not at hd6
  have h2d_ge : (128 : ℝ) ≤ (2 : ℝ) ^ d := by
    calc (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2d_le : (2 : ℝ) ^ d ≤ N ^ ((1:ℝ)/5) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : (d : ℝ) ≤ Real.log N / (5 * Real.log 2) :=
      (by exact_mod_cast hd : (d : ℝ) ≤ (⌊Real.log N / (5 * Real.log 2)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    have h2 : (d : ℝ) * Real.log 2 ≤ (1 / 5 : ℝ) * Real.log N := by
      have := (le_div_iff₀ (show 0 < 5 * Real.log 2 by positivity)).mp h1; linarith
    calc (2 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 2) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
      _ ≤ Real.exp ((1 / 5 : ℝ) * Real.log N) := Real.exp_le_exp.mpr h2
      _ = N ^ ((1:ℝ)/5) := by rw [Real.rpow_def_of_pos hN_pos, mul_comm]
  set σ0 : ℝ := 2 / (2 : ℝ) ^ d
  have hσ0_pos : 0 < σ0 := by dsimp only [σ0]; positivity
  have hσ0_le : σ0 ≤ 1 / 64 := by dsimp only [σ0]; rw [div_le_div_iff₀ h2d_pos (by norm_num)]; linarith
  have hσ0_lo : N ^ (-(1:ℝ)/5) ≤ σ0 / 2 := by
    dsimp only [σ0]; rw [show 2 / (2 : ℝ) ^ d / 2 = ((2 : ℝ) ^ d)⁻¹ by ring,
      show (-(1:ℝ)/5 : ℝ) = -((1:ℝ)/5) by ring, Real.rpow_neg hN_pos.le]
    exact inv_anti₀ h2d_pos h2d_le
  set c : ℝ := Real.log N + 4 * ((j : ℝ) + 1 / 2) / (2 : ℝ) ^ d
  have hclose : ∀ e : BlkIdx K,
      ⌊(2 : ℝ) ^ d * (Real.log ((mBlk K e : ℝ) / N) / 4)⌋₊ = j →
      |Real.log (mBlk K e : ℝ) - c| ≤ σ0 := fun e he => by
    have hm_pos : (0 : ℝ) < mBlk K e := lt_of_lt_of_le hN_pos ((blk_basic_bounds hK).1 e).1
    have hnn : 0 ≤ (2 : ℝ) ^ d * (Real.log ((mBlk K e : ℝ) / N) / 4) := by
      have : 1 ≤ (mBlk K e : ℝ) / N := (one_le_div hN_pos).mpr ((blk_basic_bounds hK).1 e).1
      exact mul_nonneg h2d_pos.le (div_nonneg (Real.log_nonneg this) (by norm_num))
    have hlo : (j : ℝ) ≤ (2 : ℝ) ^ d * (Real.log ((mBlk K e : ℝ) / N) / 4) := he ▸ Nat.floor_le hnn
    have hhi : (2 : ℝ) ^ d * (Real.log ((mBlk K e : ℝ) / N) / 4) < (j : ℝ) + 1 := he ▸ Nat.lt_floor_add_one _
    rw [Real.log_div hm_pos.ne' hN_pos.ne'] at hlo hhi
    dsimp only [c, σ0]
    rw [abs_le]; constructor <;>
    · have hm1 := mul_le_mul_of_nonneg_left hlo (div_nonneg (by norm_num : (0:ℝ) ≤ 4) h2d_pos.le)
      have hm2 := mul_le_mul_of_nonneg_left hhi.le (div_nonneg (by norm_num : (0:ℝ) ≤ 4) h2d_pos.le)
      have hne : (2 : ℝ) ^ d ≠ 0 := h2d_pos.ne'
      field_simp [hne] at hm1 hm2 ⊢; linarith
  have hsmall_u : ∀ (L : ℕ) (u : ℝ), (K : ℝ) ≤ u → (K : ℝ) ≤ (L : ℝ) → (L : ℝ) ≤ 10 * N →
      u ≤ 20 * N →
      (7 * 10 ^ 6 : ℝ) * (Real.log u) ^ 2 * Real.log (2 + (σ0 / 2)⁻¹) * u ^ (-(1:ℝ)/2) / (σ0 / 2) +
        512 * (L : ℝ) ^ (-(1:ℝ)/2) * (Real.log (8 * (L : ℝ))) ^ 2 / (3 * (σ0 / 2)) ≤ 1 / 20 := by
    intro L u huK hLK hLN huN
    have hu_pos : 0 < u := lt_of_lt_of_le hb.hK_pos huK
    have hL_pos : 0 < (L : ℝ) := lt_of_lt_of_le hb.hK_pos hLK
    have hN1_le : 1 ≤ Real.log N := by linarith [hb.hlogN]
    have h20 : 20 * N ≤ N ^ 2 := by nlinarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
    have h80 : 8 * (L : ℝ) ≤ N ^ 2 := by nlinarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
    have hlu : Real.log u ≤ 2 * Real.log N := by
      have := Real.log_le_log hu_pos (huN.trans h20); rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hlL : Real.log (8 * (L : ℝ)) ≤ 2 * Real.log N := by
      have := Real.log_le_log (by positivity) h80; rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hlinv : Real.log (2 + (σ0 / 2)⁻¹) ≤ Real.log N :=
      log_inv_le_logN hb.hN_exp (by linarith) ((Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by norm_num : -(1:ℝ)/4 ≤ -(1:ℝ)/5)).trans hσ0_lo)
    have hK_pow : (K : ℝ) ^ (-(1:ℝ)/2) = N ^ (-(1:ℝ)/4) := by
      dsimp only [N]; rw [hb.hN_eq, ← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_mul hb.hK_pos.le]; norm_num
    have hu_p : u ^ (-(1:ℝ)/2) / (σ0 / 2) ≤ N ^ (-(1:ℝ)/20) := by
      calc _ ≤ (K : ℝ) ^ (-(1:ℝ)/2) / N ^ (-(1:ℝ)/5) :=
            div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_nonpos hb.hK_pos huK (by norm_num)) (by positivity) hσ0_lo
        _ = N ^ (-(1:ℝ)/20) := by rw [hK_pow, ← Real.rpow_sub hb.hN_pos]; norm_num; rw [show (K : ℝ) ^ 2 = N by dsimp only [N]; push_cast; rfl]
    have hL_p : (L : ℝ) ^ (-(1:ℝ)/2) / (σ0 / 2) ≤ N ^ (-(1:ℝ)/20) := by
      calc _ ≤ (K : ℝ) ^ (-(1:ℝ)/2) / N ^ (-(1:ℝ)/5) :=
            div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_nonpos hb.hK_pos hLK (by norm_num)) (by positivity) hσ0_lo
        _ = N ^ (-(1:ℝ)/20) := by rw [hK_pow, ← Real.rpow_sub hb.hN_pos]; norm_num; rw [show (K : ℝ) ^ 2 = N by dsimp only [N]; push_cast; rfl]
    have hlog3 : (Real.log N) ^ 3 ≤ N ^ ((1:ℝ)/40) := by
      have hl := log_pow_le_rpow hb.hN_ge1 (k := 3) (by norm_num) (α := 1 / 80) (by norm_num)
      have hc : ((3 : ℝ) / (1 / 80)) ^ 3 ≤ N ^ ((1:ℝ)/80) := by
        have h1 := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/80)
        rw [← Real.exp_mul, show (40000 : ℝ) * (1 / 80) = 500 by norm_num] at h1
        have h2 : ((3 : ℝ) / (1 / 80)) ^ 3 ≤ Real.exp 500 := by
          have := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 500 by norm_num) 4
          norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
        exact h2.trans h1
      calc (Real.log N) ^ 3 ≤ ((3 : ℝ) / (1 / 80)) ^ 3 * N ^ ((1:ℝ)/80) := hl
        _ ≤ N ^ ((1:ℝ)/80) * N ^ ((1:ℝ)/80) := by gcongr
        _ = N ^ ((1:ℝ)/40) := by rw [← Real.rpow_add hb.hN_pos]; norm_num; rw [show (K : ℝ) ^ 2 = N by dsimp only [N]; push_cast; rfl]
    have hN40 : N ^ (-(1:ℝ)/40) ≤ (10 : ℝ) ^ (-(10 : ℤ)) := by
      have h1 := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/40)
      rw [← Real.exp_mul, show (40000 : ℝ) * (1 / 40) = 1000 by norm_num] at h1
      have h2 : (10 : ℝ) ^ 10 ≤ Real.exp 1000 := by
        calc (10 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 35 := by norm_num
          _ ≤ (Real.exp 1) ^ 35 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 35
          _ = Real.exp 35 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp 1000 := Real.exp_le_exp.mpr (by norm_num)
      rw [show (-(1:ℝ)/40 : ℝ) = -((1:ℝ)/40) by ring, Real.rpow_neg hb.hN_pos.le,
        show (10 : ℝ) ^ (-(10 : ℤ)) = ((10 : ℝ) ^ (10 : ℕ))⁻¹ by rw [zpow_neg]; norm_cast]
      exact inv_anti₀ (by positivity) (h2.trans h1)
    have hln_u : 0 ≤ Real.log u := Real.log_nonneg (by linarith [hb.hK_ge])
    have hln_L : 0 ≤ Real.log (8 * (L : ℝ)) := Real.log_nonneg (by linarith [hb.hK_ge])
    have hln_i : 0 ≤ Real.log (2 + (σ0 / 2)⁻¹) := Real.log_nonneg (by linarith [inv_pos.mpr (show 0 < σ0 / 2 by linarith)])
    have ht1 : (7 * 10 ^ 6 : ℝ) * (Real.log u) ^ 2 * Real.log (2 + (σ0 / 2)⁻¹) * u ^ (-(1:ℝ)/2) / (σ0 / 2) ≤
        28 * 10 ^ 6 * N ^ (-(1:ℝ)/40) := by
      calc _ = (7 * 10 ^ 6 : ℝ) * (Real.log u) ^ 2 * Real.log (2 + (σ0 / 2)⁻¹) * (u ^ (-(1:ℝ)/2) / (σ0 / 2)) := by ring
        _ ≤ (7 * 10 ^ 6 : ℝ) * (2 * Real.log N) ^ 2 * Real.log N * N ^ (-(1:ℝ)/20) := by gcongr
        _ = 28 * 10 ^ 6 * (Real.log N) ^ 3 * N ^ (-(1:ℝ)/20) := by ring
        _ ≤ 28 * 10 ^ 6 * N ^ ((1:ℝ)/40) * N ^ (-(1:ℝ)/20) := by gcongr
        _ = 28 * 10 ^ 6 * N ^ (-(1:ℝ)/40) := by rw [mul_assoc, ← Real.rpow_add hb.hN_pos]; norm_num; rw [show (K : ℝ) ^ 2 = N by dsimp only [N]; push_cast; rfl]
    have ht2 : 512 * (L : ℝ) ^ (-(1:ℝ)/2) * (Real.log (8 * (L : ℝ))) ^ 2 / (3 * (σ0 / 2)) ≤
        1000 * N ^ (-(1:ℝ)/40) := by
      calc _ = (512 / 3 : ℝ) * (Real.log (8 * (L : ℝ))) ^ 2 * ((L : ℝ) ^ (-(1:ℝ)/2) / (σ0 / 2)) := by ring
        _ ≤ (512 / 3 : ℝ) * (2 * Real.log N) ^ 2 * N ^ (-(1:ℝ)/20) := by gcongr
        _ ≤ 1000 * (Real.log N) ^ 3 * N ^ (-(1:ℝ)/20) := by
            have : (512 / 3 : ℝ) * (2 * Real.log N) ^ 2 ≤ 1000 * (Real.log N) ^ 3 := by
              nlinarith only [sq_nonneg (Real.log N), hN1_le]
            exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hb.hN_pos.le _)
        _ ≤ 1000 * N ^ ((1:ℝ)/40) * N ^ (-(1:ℝ)/20) := by gcongr
        _ = 1000 * N ^ (-(1:ℝ)/40) := by rw [mul_assoc, ← Real.rpow_add hb.hN_pos]; norm_num; rw [show (K : ℝ) ^ 2 = N by dsimp only [N]; push_cast; rfl]
    have h1 := ht1.trans (mul_le_mul_of_nonneg_left hN40 (by norm_num))
    have h2 := ht2.trans (mul_le_mul_of_nonneg_left hN40 (by norm_num))
    norm_num at h1 h2; linarith
  -- Bound the `Sum.inl` (`Q_a × Q_b`) part
  set u0 : ℝ := Real.exp c
  have hu0_pos : 0 < u0 := Real.exp_pos c
  have hS0 : ∑ ab : ↥(QaSet K ×ˢ QbSet K),
      (if ⌊(2 : ℝ) ^ d * (Real.log ((mBlk K (Sum.inl ab) : ℝ) / N) / 4)⌋₊ = j
       then qBlk K k (Sum.inl ab) else 0) ≤ 60 * M / (2 : ℝ) ^ d := by
    have hinner : ∀ a ∈ QaSet K,
        ∑ b ∈ QbSet K, (if |Real.log ((a * b : ℕ) : ℝ) - c| ≤ σ0 then Real.log (b : ℝ) else 0) ≤
          28 * (K : ℝ) * σ0 := fun a ha => by
      have ha_pr := (Finset.mem_filter.mp ha).2
      have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha_pr.pos
      have haI := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
      set u : ℝ := u0 / (a : ℝ)
      have hu_pos : 0 < u := div_pos hu0_pos ha_pos
      by_cases hrange : 2 * (K : ℝ) * Real.exp (-σ0) ≤ u ∧ u ≤ 4 * (K : ℝ) * Real.exp σ0
      · have hsub : QbSet K ⊆ (Finset.Ico K (8 * K)).filter Nat.Prime := fun b hb' => by
          have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hb').1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, (Finset.mem_filter.mp hb').2⟩
        have hexp1 : Real.exp (-3 * σ0) ≥ 1 / 2 := by linarith [Real.add_one_le_exp (-3 * σ0)]
        have hexp2 : Real.exp (3 * σ0) ≤ 2 := by
          have h1 := Real.exp_bound (x := 3 * σ0) (by rw [abs_of_pos (by linarith)]; linarith) (n := 1) (by norm_num)
          simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
            Nat.succ_eq_add_one, Nat.factorial_one, mul_one] at h1
          rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith))), abs_of_pos (by linarith)] at h1
          push_cast at h1; linarith
        have hu_lo : (K : ℝ) * Real.exp (2 * σ0) ≤ u := by
          have : (K : ℝ) * Real.exp (3 * σ0) ≤ 2 * (K : ℝ) := by nlinarith [hb.hK_pos]
          calc (K : ℝ) * Real.exp (2 * σ0) = ((K : ℝ) * Real.exp (3 * σ0)) * Real.exp (-σ0) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ 2 * (K : ℝ) * Real.exp (-σ0) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
            _ ≤ u := hrange.1
        have hu_hi : u ≤ ((8 * K : ℕ) : ℝ) * Real.exp (-2 * σ0) := by
          push_cast
          have : 4 * (K : ℝ) * Real.exp (3 * σ0) ≤ 8 * (K : ℝ) := by nlinarith [hb.hK_pos]
          calc u ≤ 4 * (K : ℝ) * Real.exp σ0 := hrange.2
            _ = (4 * (K : ℝ) * Real.exp (3 * σ0)) * Real.exp (-2 * σ0) := by
                rw [mul_assoc (4 * (K : ℝ)), ← Real.exp_add]; congr 2; ring
            _ ≤ 8 * (K : ℝ) * Real.exp (-2 * σ0) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        have huK : (K : ℝ) ≤ u := by
          have : (1 / 2 : ℝ) ≤ Real.exp (-σ0) := by linarith [Real.add_one_le_exp (-σ0)]
          nlinarith [hb.hK_pos]
        have huN : u ≤ 20 * N := by
          have : Real.exp σ0 ≤ 2 := (Real.exp_le_exp.mpr (by linarith)).trans hexp2
          dsimp only [N]; rw [hb.hN_eq]; nlinarith [hb.hK_ge]
        have hsip := short_interval_prime_bound hRH hb.hK_10k (by have := hb.hK_10k; omega)
          (by push_cast; linarith) hσ0_pos (by linarith) hu_lo hu_hi
          (hsmall_u K u huK le_rfl (by dsimp only [N]; rw [hb.hN_eq]; nlinarith [hb.hK_ge]) huN)
        calc _ ≤ ∑ b ∈ QbSet K, (4 * (K : ℝ)) *
                (if |Real.log (b : ℝ) - Real.log u| ≤ σ0 then Real.log (b : ℝ) / (b : ℝ) else 0) :=
              Finset.sum_le_sum fun b hb' => by
                have hbI := Finset.mem_Ico.mp (Finset.mem_filter.mp hb').1
                have hb_pr := (Finset.mem_filter.mp hb').2
                have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb_pr.pos
                have heq : Real.log ((a * b : ℕ) : ℝ) - c = Real.log (b : ℝ) - Real.log u := by
                  rw [Nat.cast_mul, Real.log_mul ha_pos.ne' hb_pos.ne', Real.log_div hu0_pos.ne' ha_pos.ne',
                    Real.log_exp]; ring
                rw [heq]; split_ifs
                · have hlb : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast hb_pr.one_lt.le)
                  have hb4 : (b : ℝ) ≤ 4 * (K : ℝ) := by exact_mod_cast hbI.2.le
                  calc Real.log (b : ℝ) = (b : ℝ) * (Real.log (b : ℝ) / (b : ℝ)) := (mul_div_cancel₀ _ hb_pos.ne').symm
                    _ ≤ 4 * (K : ℝ) * (Real.log (b : ℝ) / (b : ℝ)) :=
                        mul_le_mul_of_nonneg_right hb4 (div_nonneg hlb hb_pos.le)
                · simp
          _ = 4 * (K : ℝ) * ∑ b ∈ QbSet K,
                (if |Real.log (b : ℝ) - Real.log u| ≤ σ0 then Real.log (b : ℝ) / (b : ℝ) else 0) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ 4 * (K : ℝ) * (7 * σ0) := mul_le_mul_of_nonneg_left
              ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun b hb' _ => by
                split_ifs
                · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hb').2.one_lt.le)) (Nat.cast_nonneg _)
                · exact le_rfl).trans hsip) (mul_nonneg (by norm_num) hb.hK_pos.le)
          _ = 28 * (K : ℝ) * σ0 := by ring
      · refine le_trans (Finset.sum_eq_zero fun b hb' => ?_).le (mul_nonneg (mul_nonneg (by norm_num) hb.hK_pos.le) hσ0_pos.le)
        have hbI := Finset.mem_Ico.mp (Finset.mem_filter.mp hb').1
        have hb_pos : (0 : ℝ) < b := by exact_mod_cast (Finset.mem_filter.mp hb').2.pos
        have hb_lo : 2 * (K : ℝ) ≤ b := by exact_mod_cast hbI.1
        have hb_hi : (b : ℝ) ≤ 4 * (K : ℝ) := by exact_mod_cast hbI.2.le
        have heq : Real.log ((a * b : ℕ) : ℝ) - c = Real.log (b : ℝ) - Real.log u := by
          rw [Nat.cast_mul, Real.log_mul ha_pos.ne' hb_pos.ne', Real.log_div hu0_pos.ne' ha_pos.ne',
            Real.log_exp]; ring
        rw [heq, ite_eq_right]; intro hcl
        apply hrange; constructor
        · have h1 := Real.exp_le_exp.mpr (abs_le.mp hcl).2
          rw [Real.exp_sub, Real.exp_log hb_pos, Real.exp_log hu_pos, div_le_iff₀ hu_pos] at h1
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-σ0)).le
          rw [mul_right_comm (Real.exp σ0) u, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
          exact (mul_le_mul_of_nonneg_right hb_lo (Real.exp_pos _).le).trans h2
        · have h1 := Real.exp_le_exp.mpr (abs_le.mp hcl).1
          rw [Real.exp_sub, Real.exp_log hb_pos, Real.exp_log hu_pos, le_div_iff₀ hu_pos] at h1
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos σ0).le
          rw [mul_right_comm (Real.exp (-σ0)) u, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
          exact h2.trans (mul_le_mul_of_nonneg_right hb_hi (Real.exp_pos _).le)
    have hSa_hi : ∑ a ∈ QaSet K, Real.log (a : ℝ) ≤ (21 / 20 : ℝ) * (K : ℝ) := by
      have hp := primeSum_zero_approx hRH hb.hK_10k
      have heq : (primeSum K (2 * K) 0).re = ∑ a ∈ QaSet K, Real.log (a : ℝ) := by
        unfold primeSum QaSet; rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [neg_zero, Complex.cpow_zero, mul_one, Complex.ofReal_re]
      rw [heq] at hp
      have hlog := log_pow_le_rpow (x := 8 * (K : ℝ)) (by linarith [hb.hK_ge]) (k := 2) (by norm_num) (α := 1 / 8) (by norm_num)
      have h8 : (8 : ℝ) ^ ((1:ℝ)/8) ≤ 2 := by
        have hr := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 8) (by norm_num : (8:ℝ) ≤ (2:ℝ)^8) (by norm_num : (0:ℝ) ≤ 1/8)
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num)] at hr; norm_num at hr; exact hr
      have hK8 : 4 * 10 ^ 10 * ((2 : ℝ) / (1 / 8)) ^ 2 * 2 ≤ (K : ℝ) ^ ((1:ℝ)/8) := by
        have h := Real.rpow_le_rpow (Real.exp_pos _).le hK (by norm_num : (0:ℝ) ≤ 1/8)
        rw [← Real.exp_mul, show (20000 : ℝ) * (1 / 8) = 2500 by norm_num] at h
        have h2 : (10 : ℝ) ^ 16 ≤ Real.exp 2500 := by
          calc (10 : ℝ) ^ 16 ≤ (2 : ℝ) ^ 55 := by norm_num
            _ ≤ (Real.exp 1) ^ 55 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 55
            _ = Real.exp 55 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ Real.exp 2500 := Real.exp_le_exp.mpr (by norm_num)
        exact (by norm_num : 4 * 10 ^ 10 * ((2 : ℝ) / (1 / 8)) ^ 2 * 2 ≤ (10 : ℝ) ^ 16).trans (h2.trans h)
      rw [Real.mul_rpow (by norm_num) hb.hK_pos.le] at hlog
      have hprod : (K : ℝ) ^ ((3:ℝ)/4) * (K : ℝ) ^ ((1:ℝ)/8) * (K : ℝ) ^ ((1:ℝ)/8) = (K : ℝ) := by
        rw [← Real.rpow_add hb.hK_pos, ← Real.rpow_add hb.hK_pos]; norm_num
      have herr : 2 * 10 ^ 9 * (K : ℝ) ^ ((3:ℝ)/4) * (Real.log (8 * (K : ℝ))) ^ 2 ≤ (1 / 20 : ℝ) * (K : ℝ) :=
        calc _ ≤ 2 * 10 ^ 9 * (K : ℝ) ^ ((3:ℝ)/4) * (((2 : ℝ) / (1 / 8)) ^ 2 * (2 * (K : ℝ) ^ ((1:ℝ)/8))) :=
              mul_le_mul_of_nonneg_left (hlog.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h8 (by positivity)) (by positivity))) (by positivity)
          _ = (1 / 20 : ℝ) * ((K : ℝ) ^ ((3:ℝ)/4) * (4 * 10 ^ 10 * ((2 : ℝ) / (1 / 8)) ^ 2 * 2) * (K : ℝ) ^ ((1:ℝ)/8)) := by ring
          _ ≤ (1 / 20 : ℝ) * ((K : ℝ) ^ ((3:ℝ)/4) * (K : ℝ) ^ ((1:ℝ)/8) * (K : ℝ) ^ ((1:ℝ)/8)) := by gcongr
          _ = (1 / 20 : ℝ) * (K : ℝ) := by rw [hprod]
      linarith [(abs_le.mp hp).2]
    calc _ ≤ ∑ ab : ↥(QaSet K ×ˢ QbSet K),
            (if |Real.log ((ab.1.1 * ab.1.2 : ℕ) : ℝ) - c| ≤ σ0 then qBlk K k (Sum.inl ab) else 0) :=
          Finset.sum_le_sum fun ab _ => by
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd (hclose (Sum.inl ab) h1) h2
            · exact (hqb.hq01 (Sum.inl ab)).1
            · exact le_rfl
      _ = q00Blk K k * ∑ a ∈ QaSet K, Real.log (a : ℝ) *
            ∑ b ∈ QbSet K, (if |Real.log ((a * b : ℕ) : ℝ) - c| ≤ σ0 then Real.log (b : ℝ) else 0) := by
          simp only [qBlk]
          rw [Finset.sum_coe_sort (QaSet K ×ˢ QbSet K) (fun ab =>
            if |Real.log ((ab.1 * ab.2 : ℕ) : ℝ) - c| ≤ σ0 then q00Blk K k * Real.log (ab.1 : ℝ) * Real.log (ab.2 : ℝ) else 0),
            Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      _ ≤ q00Blk K k * ∑ a ∈ QaSet K, Real.log (a : ℝ) * (28 * (K : ℝ) * σ0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha =>
            mul_le_mul_of_nonneg_left (hinner a ha) (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp ha).2.one_lt.le)))
            (by unfold q00Blk; positivity)
      _ = q00Blk K k * (∑ a ∈ QaSet K, Real.log (a : ℝ)) * (28 * (K : ℝ) * σ0) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ q00Blk K k * ((21 / 20 : ℝ) * (K : ℝ)) * (28 * (K : ℝ) * σ0) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hSa_hi (by unfold q00Blk; positivity))
            (by positivity)
      _ = (147 / 5 : ℝ) * q00Blk K k * N * σ0 := by dsimp only [N]; rw [hb.hN_eq]; ring
      _ = (147 / 5 : ℝ) * (M / 2) * (2 / (2 : ℝ) ^ d) := by
          have hdiv : ∀ (x y : ℝ), y ≠ 0 → x / (2 * y) * y = x / 2 := fun x y hy => by
            field_simp [hy]
          have hqN : q00Blk K k * N = M / 2 := by
            rw [q00Blk]; exact hdiv _ _ hN_pos.ne'
          rw [show (147 / 5 : ℝ) * q00Blk K k * N * σ0 = (147 / 5 : ℝ) * (q00Blk K k * N) * σ0 by ring, hqN]
      _ ≤ 60 * M / (2 : ℝ) ^ d := by
          rw [show (147 / 5 : ℝ) * (M / 2) * (2 / (2 : ℝ) ^ d) = (147 / 5 : ℝ) * (M / (2 : ℝ) ^ d) by ring,
            show 60 * M / (2 : ℝ) ^ d = 60 * (M / (2 : ℝ) ^ d) by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  -- Bound the `Sum.inr` (`Q_1`) part using two overlapping `[L, 8L)` windows covering `[N, 9N]`
  have hS1 : ∑ p : ↥(Q1Set K),
      (if ⌊(2 : ℝ) ^ d * (Real.log ((mBlk K (Sum.inr p) : ℝ) / N) / 4)⌋₊ = j
       then qBlk K k (Sum.inr p) else 0) ≤ 3900 * M / (2 : ℝ) ^ d := by
    have hq1_p : ∀ p : ↥(Q1Set K), qBlk K k (Sum.inr p) ≤ 15 * q00Blk K k * (9 * N) * (Real.log (p.1 : ℝ) / (p.1 : ℝ)) := fun p => by
      dsimp only [qBlk]
      have hpos : (0 : ℝ) < p.1 := by exact_mod_cast (Finset.mem_filter.mp p.2).2.pos
      have hsum := inner_boxcar4_sum_le hRH hK p.1
      have hlp : 0 ≤ Real.log (p.1 : ℝ) / (p.1 : ℝ) := div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp p.2).2.one_lt.le)) hpos.le
      have hp_hi : (p.1 : ℝ) ≤ 9 * N := (blk_basic_bounds hK).1 (Sum.inr p) |>.2
      calc _ ≤ q00Blk K k * (Real.log (p.1 : ℝ) / (p.1 : ℝ)) * (15 * (p.1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum (mul_nonneg (by unfold q00Blk; positivity) hlp)
        _ ≤ q00Blk K k * (Real.log (p.1 : ℝ) / (p.1 : ℝ)) * (15 * (9 * N)) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by unfold q00Blk; positivity) hlp)
        _ = _ := by ring
    have hwin : ∀ (L : ℕ), 10000 ≤ L → (K : ℝ) ≤ (L : ℝ) → (L : ℝ) ≤ 10 * N →
        (L : ℝ) * Real.exp (2 * σ0) ≤ u0 → u0 ≤ ((8 * L : ℕ) : ℝ) * Real.exp (-2 * σ0) → u0 ≤ 20 * N →
        ∑ p ∈ (Q1Set K).filter (fun p => p ∈ Finset.Ico L (8 * L)),
          (if |Real.log (p : ℝ) - c| ≤ σ0 then Real.log (p : ℝ) / (p : ℝ) else 0) ≤ 7 * σ0 := by
      intro L hL10 hLK hLN hu_lo hu_hi huN
      have hsip := short_interval_prime_bound hRH hL10 (by omega) (by push_cast; linarith) hσ0_pos (by linarith)
        hu_lo hu_hi (hsmall_u L u0 (hLK.trans (by
          have : 1 ≤ Real.exp (2 * σ0) := Real.one_le_exp (by linarith); nlinarith)) hLK hLN huN)
      rw [show Real.log u0 = c from Real.log_exp c] at hsip
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
        have ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hp2, (Finset.mem_filter.mp hp1).2⟩) fun p hp _ => by
        split_ifs
        · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)) (Nat.cast_nonneg _)
        · exact le_rfl).trans hsip
    have hsum_lp : ∑ p ∈ Q1Set K, (if |Real.log (p : ℝ) - c| ≤ σ0 then Real.log (p : ℝ) / (p : ℝ) else 0) ≤ 7 * σ0 := by
      have hexp2 : Real.exp (2 * σ0) ≤ 2 := by
        have h1 := Real.exp_bound (x := 2 * σ0) (by rw [abs_of_pos (by linarith)]; linarith) (n := 1) (by norm_num)
        simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
          Nat.succ_eq_add_one, Nat.factorial_one, mul_one] at h1
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith))), abs_of_pos (by linarith)] at h1
        push_cast at h1; linarith
      have hexp_n : (1 / 2 : ℝ) ≤ Real.exp (-2 * σ0) := by linarith [Real.add_one_le_exp (-2 * σ0)]
      have hexp_n1 : (19 / 20 : ℝ) ≤ Real.exp (-σ0) := by linarith [Real.add_one_le_exp (-σ0)]
      have hexp_p1 : Real.exp σ0 ≤ 21 / 20 := by
        have h1 := Real.exp_bound (x := σ0) (by rw [abs_of_pos hσ0_pos]; linarith) (n := 1) (by norm_num)
        simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
          Nat.succ_eq_add_one, Nat.factorial_one, mul_one] at h1
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hσ0_pos.le)), abs_of_pos hσ0_pos] at h1
        push_cast at h1; linarith
      by_cases hrange : N * Real.exp (-σ0) ≤ u0 ∧ u0 ≤ 9 * N * Real.exp σ0
      · by_cases hmid : u0 ≤ 3 * N
        · let La : ℕ := K ^ 2 / 2
          have hLa_ge : N / 2 - 1 ≤ (La : ℝ) := by
            have := Nat.div_add_mod (K ^ 2) 2
            have hm : K ^ 2 % 2 < 2 := Nat.mod_lt _ (by norm_num)
            have : K ^ 2 ≤ 2 * La + 1 := by omega
            have : N ≤ 2 * (La : ℝ) + 1 := by dsimp only [N]; exact_mod_cast this
            linarith
          have hLa_le : (La : ℝ) ≤ N / 2 := by
            have : 2 * La ≤ K ^ 2 := by omega
            have : 2 * (La : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast this
            linarith
          have hrest : ∑ p ∈ (Q1Set K).filter (fun p => ¬p ∈ Finset.Ico La (8 * La)),
              (if |Real.log (p : ℝ) - c| ≤ σ0 then Real.log (p : ℝ) / (p : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun p hp => ite_eq_right fun hcl => ?_
            have ⟨hp1, hnp⟩ := Finset.mem_filter.mp hp
            have hp_lo : N ≤ (p : ℝ) := (blk_basic_bounds hK).1 (Sum.inr ⟨p, hp1⟩) |>.1
            have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le hN_pos hp_lo
            have hp_hi : (p : ℝ) ≤ u0 * Real.exp σ0 := by
              have h1 := Real.exp_le_exp.mpr (abs_le.mp hcl).2
              rw [Real.exp_sub, Real.exp_log hp_pos, div_le_iff₀ hu0_pos] at h1
              exact h1.trans_eq (mul_comm _ _)
            have hp_ge_La : La ≤ p := by exact_mod_cast (show (La : ℝ) ≤ p by linarith)
            have hp_lt_8La : p < 8 * La := by
              have h8 : (3 * N * (21 / 20)) < 8 * (N / 2 - 1) := by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
              have : (p : ℝ) < ((8 * La : ℕ) : ℝ) := by push_cast; nlinarith
              exact_mod_cast this
            exact hnp (Finset.mem_Ico.mpr ⟨hp_ge_La, hp_lt_8La⟩)
          have hsplit := (Finset.sum_filter_add_sum_filter_not (Q1Set K) (fun p => p ∈ Finset.Ico La (8 * La))
            (fun p => if |Real.log (p : ℝ) - c| ≤ σ0 then Real.log (p : ℝ) / (p : ℝ) else 0)).symm
          rw [hsplit, hrest, add_zero]
          have hLa10 : 10000 ≤ La := by
            have : (10000 : ℝ) ≤ (La : ℝ) := by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
            exact_mod_cast this
          have hLaK : (K : ℝ) ≤ (La : ℝ) := by dsimp only [N] at hLa_ge; rw [hb.hN_eq] at hLa_ge; nlinarith [hb.hK_ge]
          have hLa_lo : (La : ℝ) * Real.exp (2 * σ0) ≤ u0 := by
            have h1 : (La : ℝ) * Real.exp (2 * σ0) ≤ (N / 2) * (1 + 4 * σ0) := by
              have h2 := Real.exp_bound (x := 2 * σ0) (by rw [abs_of_pos (by linarith)]; linarith) (n := 1) (by norm_num)
              simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
                Nat.succ_eq_add_one, Nat.factorial_one, mul_one] at h2
              rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith))), abs_of_pos (by linarith)] at h2
              push_cast at h2; nlinarith
            nlinarith [hrange.1]
          have hLa_hi : u0 ≤ ((8 * La : ℕ) : ℝ) * Real.exp (-2 * σ0) := by
            push_cast
            have h1 : (1 - 2 * σ0) ≤ Real.exp (-2 * σ0) := by linarith [Real.add_one_le_exp (-2 * σ0)]
            nlinarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
          exact hwin La hLa10 hLaK (by linarith) hLa_lo hLa_hi (by linarith)
        · push Not at hmid
          let Lb : ℕ := 2 * K ^ 2
          have hLb_eq : (Lb : ℝ) = 2 * N := by dsimp only [Lb, N]; push_cast; ring
          have hrest : ∑ p ∈ (Q1Set K).filter (fun p => ¬p ∈ Finset.Ico Lb (8 * Lb)),
              (if |Real.log (p : ℝ) - c| ≤ σ0 then Real.log (p : ℝ) / (p : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun p hp => ite_eq_right fun hcl => ?_
            have ⟨hp1, hnp⟩ := Finset.mem_filter.mp hp
            have hp_lo_N : N ≤ (p : ℝ) := (blk_basic_bounds hK).1 (Sum.inr ⟨p, hp1⟩) |>.1
            have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le hN_pos hp_lo_N
            have hp_hi_N : (p : ℝ) ≤ 9 * N := (blk_basic_bounds hK).1 (Sum.inr ⟨p, hp1⟩) |>.2
            have hp_lo : u0 * Real.exp (-σ0) ≤ (p : ℝ) := by
              have h1 := Real.exp_le_exp.mpr (abs_le.mp hcl).1
              rw [Real.exp_sub, Real.exp_log hp_pos, le_div_iff₀ hu0_pos] at h1
              linarith
            have hp_ge_Lb : Lb ≤ p := by
              have : (Lb : ℝ) ≤ p := by rw [hLb_eq]; nlinarith
              exact_mod_cast this
            have hp_lt_8Lb : p < 8 * Lb := by
              have : (p : ℝ) < ((8 * Lb : ℕ) : ℝ) := by push_cast; rw [hLb_eq]; linarith
              exact_mod_cast this
            exact hnp (Finset.mem_Ico.mpr ⟨hp_ge_Lb, hp_lt_8Lb⟩)
          have hsplit := (Finset.sum_filter_add_sum_filter_not (Q1Set K) (fun p => p ∈ Finset.Ico Lb (8 * Lb))
            (fun p => if |Real.log (p : ℝ) - c| ≤ σ0 then Real.log (p : ℝ) / (p : ℝ) else 0)).symm
          rw [hsplit, hrest, add_zero]
          have hLb10 : 10000 ≤ Lb := by
            have : (10000 : ℝ) ≤ (Lb : ℝ) := by rw [hLb_eq]; linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
            exact_mod_cast this
          have hLbK : (K : ℝ) ≤ (Lb : ℝ) := by rw [hLb_eq]; dsimp only [N]; rw [hb.hN_eq]; nlinarith [hb.hK_ge]
          have hLb_lo : (Lb : ℝ) * Real.exp (2 * σ0) ≤ u0 := by
            rw [hLb_eq]
            have h2 := Real.exp_bound (x := 2 * σ0) (by rw [abs_of_pos (by linarith)]; linarith) (n := 1) (by norm_num)
            simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
              Nat.succ_eq_add_one, Nat.factorial_one, mul_one] at h2
            rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith))), abs_of_pos (by linarith)] at h2
            push_cast at h2; nlinarith
          have hLb_hi : u0 ≤ ((8 * Lb : ℕ) : ℝ) * Real.exp (-2 * σ0) := by
            push_cast; rw [hLb_eq]
            have h1 : (1 - 2 * σ0) ≤ Real.exp (-2 * σ0) := by linarith [Real.add_one_le_exp (-2 * σ0)]
            nlinarith [hrange.2]
          exact hwin Lb hLb10 hLbK (by rw [hLb_eq]; linarith) hLb_lo hLb_hi (by nlinarith [hrange.2])
      · rw [Finset.sum_eq_zero]; positivity
        intro p hp; rw [ite_eq_right]; intro hcl
        have hp_lo := (blk_basic_bounds hK).1 (Sum.inr ⟨p, hp⟩) |>.1
        have hp_hi := (blk_basic_bounds hK).1 (Sum.inr ⟨p, hp⟩) |>.2
        have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le hN_pos hp_lo
        apply hrange; constructor
        · have h1 := Real.exp_le_exp.mpr (abs_le.mp hcl).2
          rw [Real.exp_sub, Real.exp_log hp_pos, div_le_iff₀ hu0_pos] at h1
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-σ0)).le
          rw [mul_right_comm (Real.exp σ0) u0, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
          exact (mul_le_mul_of_nonneg_right hp_lo (Real.exp_pos _).le).trans h2
        · have h1 := Real.exp_le_exp.mpr (abs_le.mp hcl).1
          rw [Real.exp_sub, Real.exp_log hp_pos, le_div_iff₀ hu0_pos] at h1
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos σ0).le
          rw [mul_right_comm (Real.exp (-σ0)) u0, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
          exact h2.trans (mul_le_mul_of_nonneg_right hp_hi (Real.exp_pos _).le)
    calc _ ≤ ∑ p : ↥(Q1Set K),
            (if |Real.log (p.1 : ℝ) - c| ≤ σ0 then 15 * q00Blk K k * (9 * N) * (Real.log (p.1 : ℝ) / (p.1 : ℝ)) else 0) :=
          Finset.sum_le_sum fun p _ => by
            split_ifs with h1 h2
            · exact hq1_p p
            · exact absurd (hclose (Sum.inr p) h1) h2
            · exact mul_nonneg (mul_nonneg (by unfold q00Blk; positivity) (by linarith))
                (div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp p.2).2.one_lt.le))
                  (by exact_mod_cast (Finset.mem_filter.mp p.2).2.pos.le))
            · exact le_rfl
      _ = 135 * q00Blk K k * N * ∑ p ∈ Q1Set K,
            (if |Real.log (p : ℝ) - c| ≤ σ0 then Real.log (p : ℝ) / (p : ℝ) else 0) := by
          rw [Finset.sum_coe_sort (Q1Set K) (fun p =>
            if |Real.log (p : ℝ) - c| ≤ σ0 then 15 * q00Blk K k * (9 * N) * (Real.log (p : ℝ) / (p : ℝ)) else 0),
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
      _ ≤ 135 * q00Blk K k * N * (7 * σ0) := mul_le_mul_of_nonneg_left hsum_lp (by unfold q00Blk; positivity)
      _ = 945 * (M / 2) * (2 / (2 : ℝ) ^ d) := by
          have hdiv : ∀ (x y : ℝ), y ≠ 0 → x / (2 * y) * y = x / 2 := fun x y hy => by field_simp [hy]
          have hqN : q00Blk K k * N = M / 2 := by rw [q00Blk]; exact hdiv _ _ hN_pos.ne'
          rw [show 135 * q00Blk K k * N * (7 * σ0) = 945 * (q00Blk K k * N) * σ0 by ring, hqN]
      _ ≤ 3900 * M / (2 : ℝ) ^ d := by
          rw [show 945 * (M / 2) * (2 / (2 : ℝ) ^ d) = 945 * (M / (2 : ℝ) ^ d) by ring,
            show 3900 * M / (2 : ℝ) ^ d = 3900 * (M / (2 : ℝ) ^ d) by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hrew : ∑ e ∈ Finset.univ.filter (fun e : BlkIdx K =>
      ⌊(2 : ℝ) ^ d * (Real.log ((mBlk K e : ℝ) / N) / 4)⌋₊ = j), qBlk K k e =
      (∑ ab : ↥(QaSet K ×ˢ QbSet K),
        if ⌊(2 : ℝ) ^ d * (Real.log ((mBlk K (Sum.inl ab) : ℝ) / N) / 4)⌋₊ = j
        then qBlk K k (Sum.inl ab) else 0) +
      (∑ p : ↥(Q1Set K),
        if ⌊(2 : ℝ) ^ d * (Real.log ((mBlk K (Sum.inr p) : ℝ) / N) / 4)⌋₊ = j
        then qBlk K k (Sum.inr p) else 0) := by
    rw [Finset.sum_filter, Fintype.sum_sum_type]
  rw [hrew]
  calc _ ≤ 60 * M / (2 : ℝ) ^ d + 3900 * M / (2 : ℝ) ^ d := add_le_add hS0 hS1
    _ = 3960 * (M / (2 : ℝ) ^ d) := by ring
    _ ≤ 4000 * (M / (2 : ℝ) ^ d) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 4000 * M / (2 : ℝ) ^ d := by ring

/-- Helper: `∑_{d=1}^{n} 1 / (d + 1)^2 ≤ 1`. -/
lemma sum_inv_sq_succ_le_one (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ k =>
      have hsp : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have htele : ∀ r : ℕ, ∑ d ∈ Finset.Icc 1 r, ((1 : ℝ) / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ)) =
          1 - 1 / ((r + 1 : ℕ) : ℝ) := fun r => by
        induction r with
        | zero => simp
        | succ r' ihr =>
          have hsp' : Finset.Icc 1 (r' + 1) = insert (r' + 1) (Finset.Icc 1 r') := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp', Finset.sum_insert (by simp), ihr]; ring
      calc ∑ d ∈ Finset.Icc 1 (k + 2), (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2
          ≤ ∑ d ∈ Finset.Icc 1 (k + 2), ((1 : ℝ) / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun d hd => by
              have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
              have hdiff : (1 : ℝ) / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ) = 1 / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
                push_cast; field_simp; ring
              rw [hdiff]; exact div_le_div_of_nonneg_left zero_le_one (by positivity)
                (by push_cast; nlinarith)
        _ = 1 - 1 / ((k + 3 : ℕ) : ℝ) := htele (k + 2)
        _ ≤ 1 := by linarith [show (0 : ℝ) < 1 / ((k + 3 : ℕ) : ℝ) by positivity]

private lemma pair_bin_same_eq {E : Type*} [Fintype E] (q : E → ℝ) {B_num : ℕ}
    (b : E → Fin B_num) (j_tgt : ℕ) (χ : E → Fin 2) :
    (fun ω : E → Bool => ∑ J ∈ (Finset.univ : Finset E).powersetCard 2,
      if (∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2)
      then (if ∑ e ∈ J, (b e).val = j_tgt then (1 : ℝ) else 0) * ∏ e ∈ J, etaE q e ω else 0) =
    fun ω : E → Bool => ∑ t : Fin 2 → E,
      if (∀ i : Fin 2, (χ (t i)).val = i.val) ∧ (∑ i : Fin 2, (b (t i)).val) = j_tgt
      then ∏ i : Fin 2, etaE q (t i) ω else 0 := by
  funext ω
  have hlhs : (∑ J ∈ (Finset.univ : Finset E).powersetCard 2,
      if (∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2)
      then (if ∑ e ∈ J, (b e).val = j_tgt then (1 : ℝ) else 0) * ∏ e ∈ J, etaE q e ω else 0) =
    ∑ J ∈ ((Finset.univ : Finset E).powersetCard 2).filter
      (fun J => (∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2) ∧ ∑ e ∈ J, (b e).val = j_tgt),
      ∏ e ∈ J, etaE q e ω := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h1 : ∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2
    · by_cases h2 : ∑ e ∈ J, (b e).val = j_tgt
      · rw [ite_eq_left h1, ite_eq_left h2, one_mul, ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_left h1, ite_eq_right h2, zero_mul, ite_eq_right (fun h => h2 h.2)]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
  rw [hlhs, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun t _ => Finset.univ.image t) ?_ ?_ ?_ ?_
  · intro t ht
    have ⟨hχt, hbt⟩ := (Finset.mem_filter.mp ht).2
    have hinj : Function.Injective t := fun i j h => Fin.ext (by rw [← hχt i, ← hχt j, h])
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩, ?_, ?_⟩
    · intro e1 he1 e2 he2 heq
      rcases Finset.mem_image.mp he1 with ⟨i1, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨i2, _, rfl⟩
      exact congrArg t (Fin.ext (by rw [← hχt i1, ← hχt i2, heq]))
    · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]; exact hbt
  · intro t1 ht1 t2 ht2 himg
    have h1 := (Finset.mem_filter.mp ht1).2.1
    have h2 := (Finset.mem_filter.mp ht2).2.1
    funext i
    rcases Finset.mem_image.mp (by rw [← himg]; exact Finset.mem_image_of_mem t1 (Finset.mem_univ i)) with ⟨j, _, hj⟩
    rw [← hj, show j = i from Fin.ext (by rw [← h2 j, ← h1 i, hj])]
  · intro J hJ
    have ⟨hJp, hχJ, hsumJ⟩ := Finset.mem_filter.mp hJ
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hJp).2
    have hne : χ x ≠ χ y := fun heq => hxy (hχJ x (by simp) y (by simp) heq)
    have hcases : ((χ x).val = 0 ∧ (χ y).val = 1) ∨ ((χ y).val = 0 ∧ (χ x).val = 1) := by
      have hx2 := (χ x).isLt; have hy2 := (χ y).isLt; have hne' : (χ x).val ≠ (χ y).val := fun h => hne (Fin.ext h); omega
    rcases hcases with ⟨hx0, hy1⟩ | ⟨hy0, hx1⟩
    · refine ⟨![x, y], Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i => by fin_cases i <;> simp [hx0, hy1],
        by rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rwa [Finset.sum_pair hxy] at hsumJ⟩,
        by ext z; simp [Fin.exists_fin_two, eq_comm]⟩
    · refine ⟨![y, x], Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i => by fin_cases i <;> simp [hy0, hx1],
        by rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [Finset.sum_pair hxy] at hsumJ; omega⟩,
        by ext z; simp [Fin.exists_fin_two, eq_comm, or_comm]⟩
  · intro t ht
    have hχt := (Finset.mem_filter.mp ht).2.1
    exact (Finset.prod_image (f := fun e => etaE q e ω)
      fun i _ j _ h => Fin.ext (by rw [← hχt i, ← hχt j, h])).symm

set_option maxHeartbeats 800000 in
/-- Helper: `L^{2m}` bound for a filtered degree-2 hyperplane chaos on `BlkIdx K`. -/
lemma pair_bin_Lp_le {E : Type*} [Fintype E] {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {m B_num : ℕ} (hm : 1 ≤ m)
    (b : E → Fin B_num) (j_tgt : ℕ) (A B : Finset E) (s : ℝ) (hs : |s| = 1)
    {Q v0 : ℝ} (hQ : 0 ≤ Q) (hv0 : 0 ≤ v0) (hsum_q : ∑ e : E, q e ≤ Q)
    (hbin : ∀ j : ℕ, ∑ e ∈ Finset.univ.filter (fun e => (b e).val = j), q e ≤ v0)
    (hAB : A = B ∨ Disjoint A B) :
    lpNorm q m (fun ω => ∑ J ∈ (Finset.univ : Finset E).powersetCard 2,
      if ∃ e1 ∈ A, ∃ e2 ∈ B, J = {e1, e2} ∧ (b e1).val + (b e2).val = j_tgt
      then s * ∏ e ∈ J, etaE q e ω else 0) ≤
      2 * (8 * (Real.sqrt (2 * (m : ℝ) * Q) + 2 * (m : ℝ)) * (B_num : ℝ) ^ (1 / (2 * (m : ℝ)))) *
        (8 * (Real.sqrt (2 * (m : ℝ) * v0) + 2 * (m : ℝ))) := by
  have hpull : ∀ (S : Finset E) (f : (↥S → Bool) → ℝ),
      lpNorm q m (fun ω => f (fun e => ω e.1)) = lpNorm (fun e : ↥S => q e.1) m f := fun S f => by
    unfold lpNorm; congr 1
    let eS : ↥(Finset.univ.filter (· ∈ S)) ≃ ↥S := Equiv.subtypeEquivRight fun e => by simp
    let g : (↥(Finset.univ.filter (· ∈ S)) → Bool) → ℝ := fun ω1 => f (fun e => ω1 (eS.symm e))
    have hsp := probE_split q (fun e => e ∈ S) (fun ω1 _ => (g ω1) ^ (2 * m))
    have heq1 : probE (fun e : ↥(Finset.univ.filter (· ∈ S)) => q e.1)
        (fun ω1 => probE (fun e : ↥(Finset.univ.filter (fun e => ¬e ∈ S)) => q e.1) fun _ => (g ω1) ^ (2 * m)) =
        probE (fun e : ↥(Finset.univ.filter (· ∈ S)) => q e.1) (fun ω1 => (g ω1) ^ (2 * m)) := by
      congr 1; funext ω1; rw [show (fun _ => (g ω1) ^ (2 * m)) = fun _ => (g ω1) ^ (2 * m) * 1 by ext; ring,
        probE_const_mul, probE_one, mul_one]
    have hlhs_eq : (fun ω : E → Bool => (f (fun e => ω e.1)) ^ (2 * m)) =
        (fun ω : E → Bool => (g (fun e => ω e.1)) ^ (2 * m)) := rfl
    rw [hlhs_eq, hsp, heq1]
    unfold probE
    refine Finset.sum_equiv (Equiv.arrowCongr eS (Equiv.refl Bool))
      (fun _ => by simp)
      (fun ω1 _ => ?_)
    have hp : (∏ e : ↥(Finset.univ.filter (· ∈ S)), if ω1 e then q e.1 else 1 - q e.1) =
        ∏ e : ↥S, if ω1 (eS.symm e) then q e.1 else 1 - q e.1 :=
      (Fintype.prod_equiv eS.symm (fun e : ↥S => if ω1 (eS.symm e) then q e.1 else 1 - q e.1)
        (fun e : ↥(Finset.univ.filter (· ∈ S)) => if ω1 e then q e.1 else 1 - q e.1)
        fun e => by simp [eS]).symm
    rw [hp]; rfl
  rcases hAB with rfl | hdisj
  · -- Case A = B: use `chaos_coloring_Lp` (l = 2) + `decoupled_chaos_Lp_bin` on subtype ↥A
    have hrew : (fun ω : E → Bool => ∑ J ∈ (Finset.univ : Finset E).powersetCard 2,
        if ∃ e1 ∈ A, ∃ e2 ∈ A, J = {e1, e2} ∧ (b e1).val + (b e2).val = j_tgt
        then s * ∏ e ∈ J, etaE q e ω else 0) =
        fun ω => s * ∑ J ∈ (Finset.univ : Finset ↥A).powersetCard 2,
          (if ∑ e ∈ J, (b e.1).val = j_tgt then (1 : ℝ) else 0) * ∏ e ∈ J, etaE (fun x : ↥A => q x.1) e (fun x => ω x.1) := by
      funext ω; rw [Finset.mul_sum, ← Finset.sum_filter]
      rw [show (∑ J ∈ (Finset.univ : Finset ↥A).powersetCard 2, s * ((if ∑ e ∈ J, (b e.1).val = j_tgt then (1:ℝ) else 0) * ∏ e ∈ J, etaE (fun x : ↥A => q x.1) e (fun x => ω x.1))) =
        ∑ J ∈ ((Finset.univ : Finset ↥A).powersetCard 2).filter (fun J => ∑ e ∈ J, (b e.1).val = j_tgt), s * ∏ e ∈ J, etaE q e.1 ω by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp [etaE]]
      symm
      refine Finset.sum_bij (fun J _ => J.image Subtype.val) ?_ ?_ ?_ ?_
      · intro J hJ
        have ⟨hJp, hJsum⟩ := Finset.mem_filter.mp hJ
        have hJc : J.card = 2 := (Finset.mem_powersetCard.mp hJp).2
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hJc
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_image_of_injective _ Subtype.val_injective, hJc]
        · exact ⟨x.1, x.2, y.1, y.2, by simp, by rw [Finset.sum_pair hxy] at hJsum; exact hJsum⟩
      · intro J1 _ J2 _ h; ext x
        have := Finset.ext_iff.mp h x.1
        simpa only [Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right, x.2, exists_true_left] using this
      · intro J hJ
        obtain ⟨hJp, e1, h1, e2, h2, rfl, hsum⟩ := Finset.mem_filter.mp hJ
        have hne : e1 ≠ e2 := fun heq => by subst heq; have := (Finset.mem_powersetCard.mp hJp).2; simp at this
        refine ⟨{⟨e1, h1⟩, ⟨e2, h2⟩}, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          Finset.card_pair (fun h => hne (congrArg Subtype.val h))⟩,
          by rw [Finset.sum_pair (fun h => hne (congrArg Subtype.val h))]; exact hsum⟩, by simp⟩
      · intro J _; rw [Finset.prod_image (fun _ _ _ _ h => Subtype.val_injective h)]
    rw [hrew, lpNorm_const_mul hq hm, hs, one_mul,
      hpull A (fun ω' => ∑ J ∈ (Finset.univ : Finset ↥A).powersetCard 2,
        (if ∑ e ∈ J, (b e.1).val = j_tgt then (1 : ℝ) else 0) * ∏ e ∈ J, etaE (fun x : ↥A => q x.1) e ω')]
    have hqA : ∀ e : ↥A, 0 ≤ q e.1 ∧ q e.1 ≤ 1 := fun e => hq e.1
    have hsumA : ∑ e : ↥A, q e.1 ≤ Q := by
      rw [Finset.sum_coe_sort A q]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun e _ _ => (hq e).1).trans hsum_q
    have hcol := chaos_coloring_Lp hqA (l := 2) (by norm_num) hm
      (fun J => if ∑ e ∈ J, (b e.1).val = j_tgt then (1 : ℝ) else 0)
      (B := (8 * (Real.sqrt (2 * (m : ℝ) * Q) + 2 * (m : ℝ)) * (B_num : ℝ) ^ (1 / (2 * (m : ℝ)))) *
        (8 * (Real.sqrt (2 * (m : ℝ) * v0) + 2 * (m : ℝ))))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))) fun χ => by
        have hbinA : ∀ j : ℕ, ∑ e ∈ Finset.univ.filter (fun e : ↥A => (χ e).val = 0 ∧ (b e.1).val = j), q e.1 ≤ v0 := fun j => by
          calc _ ≤ ∑ e ∈ Finset.univ.filter (fun e : ↥A => (b e.1).val = j), q e.1 :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩)
                  fun e _ _ => (hq e.1).1
            _ ≤ ∑ e ∈ Finset.univ.filter (fun e : E => (b e).val = j), q e := by
              rw [show (∑ e ∈ Finset.univ.filter (fun e : ↥A => (b e.1).val = j), q e.1) =
                ∑ e ∈ A.filter (fun e : E => (b e).val = j), q e by
                  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_coe_sort A (fun e => if (b e).val = j then q e else 0)]]
              exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
                fun e _ _ => (hq e).1
            _ ≤ v0 := hbin j
        have hd := decoupled_chaos_Lp_bin hqA (l := 2) (by norm_num) hm χ (fun e : ↥A => b e.1) j_tgt hQ hv0 hsumA hbinA
        have heq_s := pair_bin_same_eq (fun x : ↥A => q x.1) (fun e : ↥A => b e.1) j_tgt χ
        rw [heq_s]
        exact hd.trans_eq (by rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one])
    exact (hcol.trans_eq (by
      rw [show (((2 : ℕ) : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ)) = 2 by norm_num [Nat.factorial], mul_assoc])).trans_eq (by ring)
  · -- Case A ∩ B = ∅: restrict to A ∪ B with fixed coloring χ (A ↦ 0, B ↦ 1)
    let S := A ∪ B
    let χ : ↥S → Fin 2 := fun e => if e.1 ∈ A then ⟨0, by norm_num⟩ else ⟨1, by norm_num⟩
    have hrew : (fun ω : E → Bool => ∑ J ∈ (Finset.univ : Finset E).powersetCard 2,
        if ∃ e1 ∈ A, ∃ e2 ∈ B, J = {e1, e2} ∧ (b e1).val + (b e2).val = j_tgt
        then s * ∏ e ∈ J, etaE q e ω else 0) =
        fun ω => s * ∑ t : Fin 2 → ↥S,
          if (∀ i : Fin 2, (χ (t i)).val = i.val) ∧ (∑ i : Fin 2, (b (t i).1).val) = j_tgt
          then ∏ i : Fin 2, etaE (fun x : ↥S => q x.1) (t i) (fun x => ω x.1) else 0 := by
      funext ω; rw [Finset.mul_sum, ← Finset.sum_filter]
      have hps : (∑ t : Fin 2 → ↥S, s * if (∀ i : Fin 2, (χ (t i)).val = i.val) ∧ (∑ i : Fin 2, (b (t i).1).val) = j_tgt
            then ∏ i : Fin 2, etaE (fun x : ↥S => q x.1) (t i) (fun x => ω x.1) else 0) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin 2 → ↥S => (∀ i : Fin 2, (χ (t i)).val = i.val) ∧ (∑ i : Fin 2, (b (t i).1).val) = j_tgt),
            s * ∏ i : Fin 2, etaE (fun x : ↥S => q x.1) (t i) (fun x => ω x.1) := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hps]; symm
      refine Finset.sum_bij (fun t _ => {(t 0).1, (t 1).1}) ?_ ?_ ?_ ?_
      · intro t ht
        have ⟨hχt, hbt⟩ := (Finset.mem_filter.mp ht).2
        have h0A : (t 0).1 ∈ A := by have h := hχt 0; dsimp only [χ] at h; split_ifs at h with ha <;> [exact ha; (simp at h)]
        have h1nA : (t 1).1 ∉ A := by have h := hχt 1; dsimp only [χ] at h; split_ifs at h with ha <;> [(simp at h); exact ha]
        have h1B : (t 1).1 ∈ B := (Finset.mem_union.mp (t 1).2).resolve_left h1nA
        have hne : (t 0).1 ≠ (t 1).1 := fun heq => h1nA (heq ▸ h0A)
        rw [Fin.sum_univ_two] at hbt
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩,
          (t 0).1, h0A, (t 1).1, h1B, rfl, hbt⟩
      · intro t1 ht1 t2 ht2 himg
        have hχ1 := (Finset.mem_filter.mp ht1).2.1; have hχ2 := (Finset.mem_filter.mp ht2).2.1
        have h0A : ∀ t : Fin 2 → ↥S, (∀ i, (χ (t i)).val = i.val) → (t 0).1 ∈ A := fun t h => by
          have := h 0; dsimp only [χ] at this; split_ifs at this with ha <;> [exact ha; (simp at this)]
        have h1B : ∀ t : Fin 2 → ↥S, (∀ i, (χ (t i)).val = i.val) → (t 1).1 ∈ B := fun t h => by
          have := h 1; dsimp only [χ] at this; split_ifs at this with ha <;> [(simp at this); exact (Finset.mem_union.mp (t 1).2).resolve_left ha]
        have hm0 : (t1 0).1 ∈ ({(t2 0).1, (t2 1).1} : Finset E) := by rw [← himg]; simp
        have hm1 : (t1 1).1 ∈ ({(t2 0).1, (t2 1).1} : Finset E) := by rw [← himg]; simp
        have heq0 : (t1 0).1 = (t2 0).1 := (Finset.mem_insert.mp hm0).resolve_right fun h =>
          Finset.disjoint_left.mp hdisj (h0A t1 hχ1) (Finset.mem_singleton.mp h ▸ h1B t2 hχ2)
        have heq1 : (t1 1).1 = (t2 1).1 := (Finset.mem_singleton.mp ((Finset.mem_insert.mp hm1).resolve_left fun h =>
          Finset.disjoint_left.mp hdisj (h ▸ h0A t2 hχ2) (h1B t1 hχ1)))
        funext i; fin_cases i <;> exact Subtype.ext (by first | exact heq0 | exact heq1)
      · intro J hJ
        obtain ⟨_, e1, h1, e2, h2, rfl, hsum⟩ := Finset.mem_filter.mp hJ
        have h2nA : e2 ∉ A := fun ha => Finset.disjoint_left.mp hdisj ha h2
        refine ⟨![⟨e1, Finset.mem_union_left B h1⟩, ⟨e2, Finset.mem_union_right A h2⟩],
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i => by fin_cases i <;> simp [χ, h1, h2nA],
            by rw [Fin.sum_univ_two]; exact hsum⟩, rfl⟩
      · intro t ht
        have hχt := (Finset.mem_filter.mp ht).2.1
        have h0A : (t 0).1 ∈ A := by have h := hχt 0; dsimp only [χ] at h; split_ifs at h with ha <;> [exact ha; (simp at h)]
        have h1nA : (t 1).1 ∉ A := by have h := hχt 1; dsimp only [χ] at h; split_ifs at h with ha <;> [(simp at h); exact ha]
        have hne : (t 0).1 ≠ (t 1).1 := fun heq => h1nA (heq ▸ h0A)
        rw [Fin.prod_univ_two, Finset.prod_pair hne]; rfl
    rw [hrew, lpNorm_const_mul hq hm, hs, one_mul,
      hpull S (fun ω' => ∑ t : Fin 2 → ↥S,
        if (∀ i : Fin 2, (χ (t i)).val = i.val) ∧ (∑ i : Fin 2, (b (t i).1).val) = j_tgt
        then ∏ i : Fin 2, etaE (fun x : ↥S => q x.1) (t i) ω' else 0)]
    have hqS : ∀ e : ↥S, 0 ≤ q e.1 ∧ q e.1 ≤ 1 := fun e => hq e.1
    have hsumS : ∑ e : ↥S, q e.1 ≤ Q := by
      rw [Finset.sum_coe_sort S q]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun e _ _ => (hq e).1).trans hsum_q
    have hbinS : ∀ j : ℕ, ∑ e ∈ Finset.univ.filter (fun e : ↥S => (χ e).val = 0 ∧ (b e.1).val = j), q e.1 ≤ v0 := fun j => by
      calc _ ≤ ∑ e ∈ Finset.univ.filter (fun e : E => (b e).val = j), q e := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg
              (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩)
              fun e _ _ => (hq e.1).1).trans ?_
            rw [show (∑ e ∈ Finset.univ.filter (fun e : ↥S => (b e.1).val = j), q e.1) =
              ∑ e ∈ S.filter (fun e : E => (b e).val = j), q e by
                rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_coe_sort S (fun e => if (b e).val = j then q e else 0)]]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
              fun e _ _ => (hq e).1
        _ ≤ v0 := hbin j
    have hd := decoupled_chaos_Lp_bin hqS (l := 2) (by norm_num) hm χ (fun e : ↥S => b e.1) j_tgt hQ hv0 hsumS hbinS
    refine (hd.trans_eq (by rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one])).trans ?_
    have hnn : 0 ≤ (8 * (Real.sqrt (2 * (m : ℝ) * Q) + 2 * (m : ℝ)) * (B_num : ℝ) ^ (1 / (2 * (m : ℝ)))) *
        (8 * (Real.sqrt (2 * (m : ℝ) * v0) + 2 * (m : ℝ))) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
    linarith

-- Note: `l = 2, r = 0` maximal inequality continues in `SparseChaos2L2B`.

end BH04
end
