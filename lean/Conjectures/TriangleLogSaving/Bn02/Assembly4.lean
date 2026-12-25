import Mathlib
import Conjectures.TriangleLogSaving.Bn02.Assembly3
import Conjectures.TriangleLogSaving.Bn02.Assembly4A
import Conjectures.TriangleLogSaving.Bn02.Assembly4B
import Conjectures.TriangleLogSaving.Bn02.Assembly4C

noncomputable section
namespace BN02
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

set_option maxHeartbeats 4800000 in
/-- Existence of a single verified block `BlockData k prev_end B1_prev avoid` under `RH`. -/
lemma single_block_exists (hRH : RiemannHypothesis) (k prev_end : ℕ) (B1_prev : ℝ) (avoid : ℕ → Prop)
    (havoid : ∀ L : ℕ, 2 * k + 2 ≤ L → ((Finset.Icc L (L + 2 * k + 1)).filter avoid).card ≤ k) :
    Nonempty (BlockData k prev_end B1_prev avoid) := by
  set ε : ℝ := 1 / ((k : ℝ) + 20)
  set δ : ℝ := 1 / ((k : ℝ) + 10)
  set δ0 : ℝ := ε / 20
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 / 10 := by dsimp only [ε]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hδ0_pos : 0 < δ0 := by dsimp only [δ0]; linarith
  have hδ0_le : δ0 ≤ 1 / 4 := by dsimp only [δ0]; linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hε_lt_δ : ε < δ := by
    dsimp only [ε, δ]; exact div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
  have hε_le_20 : ε ≤ 1 / 20 := by dsimp only [ε]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  set m_mom : ℕ := ⌈40 / ε⌉₊
  have hm_mom_pos : 1 ≤ m_mom := Nat.one_le_iff_ne_zero.mpr (by
    have : (0 : ℝ) < 40 / ε := by positivity
    exact (Nat.ceil_pos.mpr this).ne')
  have hm_mom_eps : 40 ≤ ε * (m_mom : ℝ) := by
    have := Nat.le_ceil (40 / ε)
    have h := mul_le_mul_of_nonneg_left this hε0.le
    rwa [mul_div_cancel₀ _ hε0.ne'] at h
  have hm_mom_le : (m_mom : ℝ) ≤ 41 * ((k : ℝ) + 20) := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 40 / ε by positivity)
    have h2 : 40 / ε = 40 * ((k : ℝ) + 20) := by dsimp only [ε]; field_simp
    change (m_mom : ℝ) < 40 / ε + 1 at h1; linarith
  obtain ⟨C_ζ, hCζ, hζ_bd⟩ := norm_zeta_line_le hRH hδ0_pos hδ0_le
  set C_m : ℝ := (18 * Real.exp 1 * (Real.exp 1 * (m_mom : ℝ)) ^ 2) ^ m_mom
  have hCm_ge1 : 1 ≤ C_m := by
    dsimp only [C_m]
    refine one_le_pow₀ ?_
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hm1 : (1 : ℝ) ≤ (m_mom : ℝ) := by exact_mod_cast hm_mom_pos
    calc (1 : ℝ) ≤ 18 * 1 * 1 ^ 2 := by norm_num
      _ ≤ 18 * Real.exp 1 * (Real.exp 1 * (m_mom : ℝ)) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left he1 (by norm_num))
            (pow_le_pow_left₀ zero_le_one (one_le_mul_of_one_le_of_one_le he1 hm1) 2)
            (by norm_num) (by positivity)
  set α : ℝ := ε / 40
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  set B1 : ℝ := max 1 B1_prev
  have hB1_ge1 : 1 ≤ B1 := le_max_left 1 B1_prev
  set A_big : ℝ := (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * B1 * C_ζ * C_m * (1 / δ0) ^ (20 : ℕ) * ((k : ℝ) + 20) ^ 2
  have hA_ge1 : 1 ≤ A_big := by
    dsimp only [A_big]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 8) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (1 / δ0) ^ (20 : ℕ) := one_le_pow₀ (by rw [one_le_div hδ0_pos]; linarith)
    have h3 : (1 : ℝ) ≤ ((k : ℝ) + 20) ^ 2 := by nlinarith
    have h4 : (1 : ℝ) ≤ (10 : ℝ) ^ 50 := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 h1) hB1_ge1) hCζ) hCm_ge1) h2) h3
  let K0 : ℕ := max (max ⌈Real.exp 20000⌉₊ (max (9 * prev_end + 100) (max 2 k))) (10 ^ 8 * (k + 1) ^ 4) + 1
  obtain ⟨K, hK0, hN_α⟩ := exists_K_for_rpow K0 hα_pos hA_ge1
  have hK_exp : Real.exp 20000 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp 20000⌉₊ ≤ K by omega))
  have hb := aBox_bounds hK_exp
  have hqb := q_bounds hRH hK_exp hε0 hε1
  have hbb := blk_basic_bounds hK_exp
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  have hN_pos : 0 < N := hb.hN_pos
  have hN_ge1 : 1 ≤ N := hb.hN_ge1
  have hlogN_ge1 : 1 ≤ Real.log N := by linarith [hb.hlogN]
  have hgap : 9 * prev_end < ⌊(1 / 8 : ℝ) * N ^ ((4:ℝ)/5)⌋₊ := by
    have h1 : (K : ℝ) ≤ N ^ ((4:ℝ)/5) := by
      have hp : (K : ℝ) ^ (5 : ℕ) ≤ ((K ^ 2 : ℕ) : ℝ) ^ (4 : ℕ) := by
        push_cast; rw [← pow_mul]
        exact pow_le_pow_right₀ (by linarith [hb.hK_ge]) (by norm_num)
      have hr := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hb.hK_pos.le,
        ← Real.rpow_natCast _ 4, ← Real.rpow_mul hN_pos.le] at hr
      norm_num at hr; exact hr
    have hprev : 9 * prev_end + 100 ≤ K := by omega
    have h2 : (((9 * prev_end).succ : ℕ) : ℝ) ≤ (1 / 8 : ℝ) * N ^ ((4:ℝ)/5) := by
      have hsucc : (((9 * prev_end).succ : ℕ) : ℝ) = 9 * (prev_end : ℝ) + 1 := by push_cast; ring
      rw [hsucc]
      have hp : (9 * prev_end + 100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hprev
      have hK8 : 8 * (K : ℝ) ≤ N ^ ((4:ℝ)/5) := by
        have hpow : (8 * (K : ℝ)) ^ (5 : ℕ) ≤ ((K ^ 2 : ℕ) : ℝ) ^ (4 : ℕ) := by
          push_cast; rw [mul_pow, ← pow_mul]
          have h8 : (8 : ℝ) ^ 5 ≤ (K : ℝ) ^ 3 := by
            have hK1 : (10000 : ℝ) ≤ (K : ℝ) := hb.hK_ge
            have hK2 : (10000 : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hK1 2
            calc (8 : ℝ) ^ 5 = 32768 := by norm_num
              _ ≤ 10000 * 10000 ^ 2 := by norm_num
              _ ≤ (K : ℝ) * (K : ℝ) ^ 2 := mul_le_mul hK1 hK2 (by norm_num) (by linarith)
              _ = (K : ℝ) ^ 3 := by ring
          calc (8 : ℝ) ^ 5 * (K : ℝ) ^ 5 ≤ (K : ℝ) ^ 3 * (K : ℝ) ^ 5 :=
                mul_le_mul_of_nonneg_right h8 (by positivity)
            _ = (K : ℝ) ^ 8 := by ring
        have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast _ 4, ← Real.rpow_mul hN_pos.le] at hr
        norm_num at hr; exact hr
      linarith
    exact Nat.lt_of_succ_le (Nat.le_floor h2)
  have hprev_le : max 2 k ≤ 9 * K ^ 2 := by
    have h1 : max 2 k ≤ K := by omega
    have h2 : K ≤ K ^ 2 := by nlinarith [show 1 ≤ K by omega]
    omega
  have hN_tail : 10 ^ 15 * (k + 1) ^ 8 ≤ K ^ 2 := by
    have h1 : 10 ^ 8 * (k + 1) ^ 4 ≤ K := by omega
    have h2 : (10 ^ 8 * (k + 1) ^ 4) ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : 10 ^ 15 * (k + 1) ^ 8 ≤ (10 ^ 8 * (k + 1) ^ 4) ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, show 8 * 2 = 16 by norm_num, show 4 * 2 = 8 by norm_num]
      exact Nat.mul_le_mul_right ((k + 1) ^ 8) (by norm_num)
    exact h3.trans h2
  have hA_le_N : ∀ β : ℝ, α ≤ β → A_big ≤ N ^ β := fun β hβ =>
    hN_α.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 hβ)
  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 8) := one_le_pow₀ (by norm_num)
  have hδ0_inv_ge1 : (1 : ℝ) ≤ (1 / δ0) ^ (20 : ℕ) := one_le_pow₀ (by rw [one_le_div hδ0_pos]; linarith)
  have hk20_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 20) ^ 2 := by nlinarith
  have hconst_le_A : ∀ c : ℝ, 0 ≤ c → c ≤ (10 : ℝ) ^ 50 → c ≤ A_big := fun c hc0 hc => by
    dsimp only [A_big]
    have hprod1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 8) * B1 * C_ζ * C_m * (1 / δ0) ^ (20 : ℕ) * ((k : ℝ) + 20) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2k_ge1 hB1_ge1) hCζ) hCm_ge1)
        hδ0_inv_ge1) hk20_ge1
    calc c = c * 1 := by ring
      _ ≤ c * ((2 : ℝ) ^ (k + 8) * B1 * C_ζ * C_m * (1 / δ0) ^ (20 : ℕ) * ((k : ℝ) + 20) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod1 hc0
      _ ≤ (10 : ℝ) ^ 50 * ((2 : ℝ) ^ (k + 8) * B1 * C_ζ * C_m * (1 / δ0) ^ (20 : ℕ) * ((k : ℝ) + 20) ^ 2) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  have h2k_le_A : ∀ c : ℝ, 0 ≤ c → c ≤ (10 : ℝ) ^ 50 → c * (2 : ℝ) ^ (k + 8) * ((k : ℝ) + 20) ^ 2 ≤ A_big :=
    fun c _ hc => by
      dsimp only [A_big]
      have hprod1 : (1 : ℝ) ≤ B1 * C_ζ * C_m * (1 / δ0) ^ (20 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB1_ge1 hCζ) hCm_ge1) hδ0_inv_ge1
      have : c * (2 : ℝ) ^ (k + 8) * ((k : ℝ) + 20) ^ 2 ≤
          (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * ((k : ℝ) + 20) ^ 2 := by gcongr
      calc c * (2 : ℝ) ^ (k + 8) * ((k : ℝ) + 20) ^ 2
          ≤ (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * ((k : ℝ) + 20) ^ 2 * 1 := by linarith
        _ ≤ (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * ((k : ℝ) + 20) ^ 2 * (B1 * C_ζ * C_m * (1 / δ0) ^ (20 : ℕ)) :=
            mul_le_mul_of_nonneg_left hprod1 (by positivity)
        _ = _ := by ring
  have ht : BlkThresholds K k ε δ C_ζ B1_prev := blk_thresholds rfl rfl hK_exp hCζ hN_α
  have hK_eps := ht.hK_eps; have hK_ζ := ht.hK_ζ; have hM_le := ht.hM_le; have hM_lo := ht.hM_lo
  have hD0_ge := ht.hD0_ge; have hD0_le := ht.hD0_le; have hD0_ge_k := ht.hD0_ge_k
  have hN_eps_ge := ht.hN_eps_ge
  set M : ℝ := (MBlk K ε : ℝ)
  set D0 : ℕ := D0Blk K ε
  obtain ⟨ω, hg⟩ := exists_good_omega hRH hK_exp hCζ hζ_bd ht
  have hgood1 := hg.hgood1; have hgood3 := hg.hgood3; have hcard_ω := hg.hcard_ω
  have hcard_ω_N : ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) ≤ 3 * N ^ ((2:ℝ)/5 - ε) :=
    hcard_ω.trans (mul_le_mul_of_nonneg_left hM_le (by norm_num))
  have hsum_q_le : ∑ e : BlkIdx K, qBlk K ε e ≤ 3 * N ^ ((2:ℝ)/5 - ε) :=
    hqb.hsum_all.trans (mul_le_mul_of_nonneg_left hM_le (by norm_num))
  let G : ℕ := ⌈((k : ℝ) + 2) * N⌉₊
  let gridPt : ℕ × ℕ → ℂ := fun ij =>
    (((1 / 5 : ℝ) + δ + (ij.1 : ℝ) * (((k : ℝ) + 2) / (G : ℝ)) : ℝ) : ℂ) +
    ((-((k : ℝ) + 2) + (ij.2 : ℝ) * (((k : ℝ) + 2) / (G : ℝ)) : ℝ) : ℂ) * Complex.I
  let gridSet : Finset (ℕ × ℕ) := Finset.range (G + 1) ×ˢ Finset.range (2 * G + 1)
  have hgood4 : ∀ ij ∈ gridSet,
      ‖∑ e : BlkIdx K, ((etaE (qBlk K ε) e ω * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-gridPt ij)‖ ≤
        (1 / 2 : ℝ) ^ (k + 5) := hg.hgood4
  -- Define `h_sqf`, `R_sel`, `L_sqf`, `L_pow2`, and call `prime_and_comp_tail`
  let h_sqf : ArithmeticFunction ℝ := hSqf (mBlk K) (sgnBlk K) ω
  let R_sel : Finset ℕ := blkR_sel K ω
  let L_sqf : ℂ → ℂ := blkL_sqf K ω
  let L_pow2 : ℂ → ℂ := blkL_pow2 K ω
  obtain ⟨hL_sqf_an, hpow2_p, hL_pow2_an, hL_sqf_real, hL_pow2_real, hL_sqf_err, h6_small, hδ0_adj_bd, hR_card⟩ :=
    blk_L_sqf_pow2_delta0 hRH hK_exp ht hA_le_N hconst_le_A hcard_ω_N hgood3
  have hm_ge2 : ∀ e : BlkIdx K, 2 ≤ mBlk K e := fun e => by
    have : (2 : ℝ) ≤ (mBlk K e : ℝ) := (by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)] : (2:ℝ) ≤ N).trans (hbb.1 e).1
    exact_mod_cast this
  set δ0_adj : ℝ := (L_sqf 1).re + (L_pow2 1).re
  -- Call `prime_and_comp_tail`
  obtain ⟨p0_s, m_tail, L_adj, hp0_card, hp0_props, hm_props, hm0_ge, hm_double,
    hadj_one, hadj_zero, hadj_L1_sum, hadj_L1_bd, hadj_LS, hadj_exp1⟩ :=
    prime_and_comp_tail (k := k) (N := K ^ 2) (avoid := avoid) (δ0 := δ0_adj) hN_tail havoid hδ0_adj_bd
  let h_adj : ArithmeticFunction ℝ := (p0_s.prod muAF) * hTail m_tail
  let h_pa : ArithmeticFunction ℝ := hPow2 R_sel * h_adj
  let h_blk : ArithmeticFunction ℝ := h_sqf * h_pa
  let L_blk : ℂ → ℂ := fun z => L_sqf z + L_pow2 z + Complex.log (Complex.exp (L_adj z))
  -- Verify `h_pa` properties
  obtain ⟨hpa_one, hX0_ge1, hpa_zero, hsqf_zero, hsqf_one, hblk_one, hblk_zero, hpa_L1_sum, hpa_L1_bd, hblk_L1_sum, hblk_L1_one, hblk_LS⟩ :=
    blk_pa_and_LS_props hRH hK_exp ht hA_le_N hconst_le_A hcard_ω_N hgood3 hadj_one hadj_zero hadj_L1_sum hadj_L1_bd hadj_LS
  have hblk_L_box := blk_L_box_bound hRH hK_exp ht hA_le_N hconst_le_A h2k_le_A hgood4 hcard_ω_N hsum_q_le
    (fun z hz => (hL_sqf_an z hz).1)
    (fun z hz => ⟨(hL_pow2_an z hz).1, (hL_pow2_an z hz).2.2⟩)
    hL_sqf_err
    (fun s hs => ⟨(hadj_LS s hs).2.2.1, (hadj_LS s hs).2.2.2⟩)
  -- `hblk_floor_err` via `combine_sqf_pa_floor_err`
  set η_sqf : ℝ := 6 * N ^ (-(ε / 40)) + 4 * N ^ (-(1:ℝ)/2) + 2 * (1 / 4 : ℝ) ^ D0
  set η_pa : ℝ := 212 * N ^ (-α)
  set η_blk : ℝ := η_sqf * (1 + η_pa) + 3 * η_pa
  have hη_sqf_bd : η_sqf * B1 ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
    have h1 : 6 * N ^ (-(ε / 40)) * B1 ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
      have : 96 * (2 : ℝ) ^ (k + 2) * B1 ≤ N ^ (ε / 40) := by
        have h2 : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (k + 8) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hmul1 : 96 * (2 : ℝ) ^ (k + 2) * B1 ≤ 10 ^ 5 * (2 : ℝ) ^ (k + 8) * B1 * ((k : ℝ) + 20) ^ 2 := by
          calc 96 * (2 : ℝ) ^ (k + 2) * B1
              ≤ 10 ^ 5 * (2 : ℝ) ^ (k + 8) * B1 := mul_le_mul_of_nonneg_right
                (mul_le_mul (by norm_num) h2 (by positivity) (by positivity)) (by linarith only [hB1_ge1])
            _ = 10 ^ 5 * (2 : ℝ) ^ (k + 8) * B1 * 1 := by ring
            _ ≤ 10 ^ 5 * (2 : ℝ) ^ (k + 8) * B1 * ((k : ℝ) + 20) ^ 2 :=
                mul_le_mul_of_nonneg_left hk20_ge1 (by positivity)
        exact hmul1.trans hN_eps_ge
      rw [Real.rpow_neg hN_pos.le, show 6 * (N ^ (ε / 40))⁻¹ * B1 = (6 * B1) / N ^ (ε / 40) by ring,
        show (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) = (16 * (2 : ℝ) ^ (k + 2))⁻¹ by rw [one_div (2 : ℝ), inv_pow]; ring,
        div_le_iff₀ (by positivity)]
      calc 6 * B1 = (16 * (2 : ℝ) ^ (k + 2))⁻¹ * (96 * (2 : ℝ) ^ (k + 2) * B1) := by field_simp; ring
        _ ≤ _ := by gcongr
    have h2 : 4 * N ^ (-(1:ℝ)/2) * B1 ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
      have : 64 * (2 : ℝ) ^ (k + 2) * B1 ≤ N ^ ((1:ℝ)/2) := by
        have h2' : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (k + 8) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hmul1 : 64 * (2 : ℝ) ^ (k + 2) * B1 ≤ 10 ^ 5 * (2 : ℝ) ^ (k + 8) * B1 * ((k : ℝ) + 20) ^ 2 := by
          calc 64 * (2 : ℝ) ^ (k + 2) * B1
              ≤ 10 ^ 5 * (2 : ℝ) ^ (k + 8) * B1 := mul_le_mul_of_nonneg_right
                (mul_le_mul (by norm_num) h2' (by positivity) (by positivity)) (by linarith only [hB1_ge1])
            _ = 10 ^ 5 * (2 : ℝ) ^ (k + 8) * B1 * 1 := by ring
            _ ≤ 10 ^ 5 * (2 : ℝ) ^ (k + 8) * B1 * ((k : ℝ) + 20) ^ 2 :=
                mul_le_mul_of_nonneg_left hk20_ge1 (by positivity)
        exact (hmul1.trans hN_eps_ge).trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [ht.hε_le_20]))
      rw [show (-(1:ℝ)/2 : ℝ) = -((1:ℝ)/2) by ring, Real.rpow_neg hN_pos.le,
        show 4 * (N ^ ((1:ℝ)/2))⁻¹ * B1 = (4 * B1) / N ^ ((1:ℝ)/2) by ring,
        show (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) = (16 * (2 : ℝ) ^ (k + 2))⁻¹ by rw [one_div (2 : ℝ), inv_pow]; ring,
        div_le_iff₀ (by positivity)]
      calc 4 * B1 = (16 * (2 : ℝ) ^ (k + 2))⁻¹ * (64 * (2 : ℝ) ^ (k + 2) * B1) := by field_simp; ring
        _ ≤ _ := by gcongr
    have h3 : 2 * (1 / 4 : ℝ) ^ D0 * B1 ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
      have hB1_pow : B1 ≤ (2 : ℝ) ^ D0 := by
        have hB1_D0 : B1 ≤ N ^ ((1:ℝ)/5 - ε) := by
          have h1 : B1 ≤ 10 ^ 5 * (2 : ℝ) ^ (k + 8) * B1 * ((k : ℝ) + 20) ^ 2 := by
            calc B1 = 1 * 1 * B1 * 1 := by ring
              _ ≤ 10 ^ 5 * (2 : ℝ) ^ (k + 8) * B1 * ((k : ℝ) + 20) ^ 2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right
                    (mul_le_mul (by norm_num) h2k_ge1 zero_le_one (by norm_num)) (by linarith only [hB1_ge1]))
                    hk20_ge1 zero_le_one (by positivity)
          exact (h1.trans hN_eps_ge).trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [ht.hε_le_20]))
        have hD0_ge' : B1 ≤ (D0 : ℝ) := by
          have hnn : 0 ≤ N ^ ((1:ℝ)/5 - ε) := Real.rpow_nonneg hN_pos.le _
          linarith only [hB1_D0, hD0_ge, hnn]
        exact hD0_ge'.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := D0)).le)
      have : (1 / 4 : ℝ) ^ D0 = (1 / 2 : ℝ) ^ (2 * D0) := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      rw [this, show (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ (k + 5) by norm_num; ring]
      have h4 : (1 / 2 : ℝ) ^ (2 * D0) * B1 ≤ (1 / 2 : ℝ) ^ D0 := by
        calc (1 / 2 : ℝ) ^ (2 * D0) * B1 ≤ (1 / 2 : ℝ) ^ (2 * D0) * (2 : ℝ) ^ D0 := by gcongr
          _ = (1 / 2 : ℝ) ^ D0 := by
              rw [show 2 * D0 = D0 + D0 by omega, pow_add, mul_assoc, ← mul_pow]; norm_num
      have h5 : (1 / 2 : ℝ) ^ D0 ≤ (1 / 2 : ℝ) ^ (k + 6) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith only [h4, h5, show 2 * (1 / 2 : ℝ) ^ (k + 6) = (1 / 2 : ℝ) ^ (k + 5) by ring]
    dsimp only [η_sqf]; linarith only [h1, h2, h3]
  have hη_pa_bd : η_pa * B1 ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
    have : 1696 * (2 : ℝ) ^ (k + 2) * B1 ≤ N ^ α := by
      have h2 : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (k + 8) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hmul1 : 1696 * (2 : ℝ) ^ (k + 2) * B1 ≤ 10 ^ 5 * (2 : ℝ) ^ (k + 8) * B1 * ((k : ℝ) + 20) ^ 2 := by
        calc 1696 * (2 : ℝ) ^ (k + 2) * B1
            ≤ 10 ^ 5 * (2 : ℝ) ^ (k + 8) * B1 := mul_le_mul_of_nonneg_right
              (mul_le_mul (by norm_num) h2 (by positivity) (by positivity)) (by linarith only [hB1_ge1])
          _ = 10 ^ 5 * (2 : ℝ) ^ (k + 8) * B1 * 1 := by ring
          _ ≤ 10 ^ 5 * (2 : ℝ) ^ (k + 8) * B1 * ((k : ℝ) + 20) ^ 2 :=
              mul_le_mul_of_nonneg_left hk20_ge1 (by positivity)
      exact hmul1.trans hN_eps_ge
    dsimp only [η_pa]
    rw [Real.rpow_neg hN_pos.le, show 212 * (N ^ α)⁻¹ * B1 = (212 * B1) / N ^ α by ring,
      show (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) = (8 * (2 : ℝ) ^ (k + 2))⁻¹ by rw [one_div (2 : ℝ), inv_pow]; ring,
      div_le_iff₀ (by positivity)]
    calc 212 * B1 = (8 * (2 : ℝ) ^ (k + 2))⁻¹ * (1696 * (2 : ℝ) ^ (k + 2) * B1) := by field_simp; ring
      _ ≤ _ := by gcongr
  have hη_small : η_blk * B1 ≤ (1 / 2 : ℝ) ^ (k + 2) := by
    have h1 : η_pa ≤ 1 := by
      have : η_pa ≤ η_pa * B1 := le_mul_of_one_le_right (by dsimp only [η_pa]; positivity) hB1_ge1
      have : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hη_sqf_nn : 0 ≤ η_sqf * B1 := mul_nonneg (by dsimp only [η_sqf]; positivity) (by linarith only [hB1_ge1])
    dsimp only [η_blk]
    calc (η_sqf * (1 + η_pa) + 3 * η_pa) * B1
        = η_sqf * B1 + (η_sqf * B1) * η_pa + 3 * (η_pa * B1) := by ring
      _ ≤ η_sqf * B1 + (η_sqf * B1) * 1 + 3 * (η_pa * B1) := by gcongr
      _ = 2 * (η_sqf * B1) + 3 * (η_pa * B1) := by ring
      _ ≤ 2 * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 2)) + 3 * ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k + 2)) := by gcongr
      _ ≤ (1 / 2 : ℝ) ^ (k + 2) := by linarith only [show 0 ≤ (1 / 2 : ℝ) ^ (k + 2) by positivity]
  have hsqf_err : ∀ z : ℝ, 1 ≤ z →
      |(∑ m ∈ Finset.Icc 1 ⌊z⌋₊, h_sqf m * (⌊z / (m : ℝ)⌋₊ : ℝ)) - z * (Complex.exp (L_sqf 1)).re -
          ((⌊z⌋₊ : ℝ) - z)| ≤ η_sqf * z ^ ((1:ℝ)/5) := fun z hz => by
    have hH_sqf_eq : (Complex.exp (L_sqf 1)).re = ∏ e : BlkIdx K, (1 + (if ω e then sgnBlk K e else 0) / (mBlk K e : ℝ)) := by
      have hLS := (LSeries_hSqf hm_ge2 (sgnBlk K) ω 1).2
      rw [(hL_sqf_an 1 (by norm_num)).2, hLS]
      have hpr : ∏ e : BlkIdx K, (1 + ((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))) =
          ((∏ e : BlkIdx K, (1 + (if ω e then sgnBlk K e else 0) / (mBlk K e : ℝ)) : ℝ) : ℂ) := by
        push_cast; refine Finset.prod_congr rfl fun e _ => by rw [Complex.cpow_neg_one]; push_cast; ring
      rw [hpr, Complex.ofReal_re]
    rw [hH_sqf_eq]
    exact blk_sqf_floor_err hRH hK_exp hCζ hζ_bd ht hg hz
  have hH_inv : (Complex.exp (L_sqf 1)).re * (LSeries (fun n => (h_pa n : ℂ)) 1).re = 1 := by
    have hLS_pa : LSeries (fun n => (h_pa n : ℂ)) 1 = Complex.exp (L_pow2 1 + L_adj 1) := by
      have h2 := hpow2_p.2.2.2.2.2 1 (by norm_num)
      have h3 := hadj_LS 1 (by norm_num)
      have hconv_pa : LSeries.convolution (fun n => (hPow2 R_sel n : ℂ)) (fun n => (h_adj n : ℂ)) =
          fun n => (h_pa n : ℂ) := by
        ext n; change _ = ((hPow2 R_sel * h_adj) n : ℂ)
        rw [ArithmeticFunction.mul_apply, LSeries.convolution_def]; push_cast; rfl
      rw [← hconv_pa, LSeries_convolution' h2.1 h3.1, ← (hL_pow2_an 1 (by norm_num)).2.1, h3.2.1, Complex.exp_add]
    have hprod1 : Complex.exp (L_sqf 1) * LSeries (fun n => (h_pa n : ℂ)) 1 = 1 := by
      rw [hLS_pa, ← Complex.exp_add]; dsimp only [L_sqf, L_pow2]; rw [hL_sqf_real, hL_pow2_real]
      have : ((L_sqf 1).re : ℂ) + (((L_pow2 1).re : ℂ) + L_adj 1) = L_adj 1 + (δ0_adj : ℂ) := by
        dsimp only [δ0_adj]; push_cast; ring
      rw [this, hadj_exp1]
    have hsqf_r : Complex.exp (L_sqf 1) = ((Complex.exp (L_sqf 1)).re : ℂ) := by
      dsimp only [L_sqf]; rw [hL_sqf_real, ← Complex.ofReal_exp, Complex.ofReal_re]
    have hpa_r : LSeries (fun n => (h_pa n : ℂ)) 1 = ((LSeries (fun n => (h_pa n : ℂ)) 1).re : ℂ) := by
      have hsum1 := (single_pair_L1_le (σ := 1) (by norm_num) hpa_one hpa_L1_sum).1
      have heq : LSeries (fun n => (h_pa n : ℂ)) 1 = ((∑' d : ℕ, h_pa d / (d : ℝ) : ℝ) : ℂ) := by
        unfold LSeries
        have hterm : ∀ d : ℕ, LSeries.term (fun n => (h_pa n : ℂ)) 1 d = ((h_pa d / (d : ℝ) : ℝ) : ℂ) := fun d => by
          by_cases hd : d = 0
          · subst hd; simp [LSeries.term]
          · rw [LSeries.term_of_ne_zero hd, Complex.cpow_one]; push_cast; rfl
        simp_rw [hterm, Complex.ofReal_tsum]
      rw [heq, Complex.ofReal_re]
    rw [hsqf_r, hpa_r, ← Complex.ofReal_mul] at hprod1
    exact_mod_cast hprod1
  have hH_pa_eq : (LSeries (fun n => (h_pa n : ℂ)) 1).re = ∑' d : ℕ, h_pa d / (d : ℝ) := by
    have heq : LSeries (fun n => (h_pa n : ℂ)) 1 = ((∑' d : ℕ, h_pa d / (d : ℝ) : ℝ) : ℂ) := by
      unfold LSeries
      have hterm : ∀ d : ℕ, LSeries.term (fun n => (h_pa n : ℂ)) 1 d = ((h_pa d / (d : ℝ) : ℝ) : ℂ) := fun d => by
        by_cases hd : d = 0
        · subst hd; simp [LSeries.term]
        · rw [LSeries.term_of_ne_zero hd, Complex.cpow_one]; push_cast; rfl
      simp_rw [hterm, Complex.ofReal_tsum]
    rw [heq, Complex.ofReal_re]
  have hH_bd : |(Complex.exp (L_sqf 1)).re| ≤ 2 := by
    have h10 : (10 : ℝ) ≤ N ^ ((4:ℝ)/5) := (hconst_le_A 10 (by norm_num) (by norm_num)).trans (hA_le_N _ (by dsimp only [α]; linarith))
    have hN45 : N ^ (-(4:ℝ)/5) ≤ 1 / 10 := by
      rw [show (-(4:ℝ)/5 : ℝ) = -((4:ℝ)/5) by ring, Real.rpow_neg hN_pos.le, one_div (10 : ℝ)]
      exact inv_anti₀ (by norm_num) h10
    have hLpow1 : |(L_pow2 1).re| ≤ (1 / 10 : ℝ) * N ^ (-(4:ℝ)/5) :=
      (Complex.abs_re_le_norm _).trans (by
        have hp := (hL_pow2_an 1 (by norm_num)).2.2
        simp only [Complex.one_re, show (2:ℝ)/5 - ε - 2 * 1 = -(8:ℝ)/5 - ε by ring] at hp
        exact hp.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith : -(8:ℝ)/5 - ε ≤ -(4:ℝ)/5 - ε)) (by norm_num)).trans h6_small))
    have hLsqf_re : |(L_sqf 1).re| ≤ (3 / 5 : ℝ) * N ^ (-(4:ℝ)/5) := by
      have : (L_sqf 1).re = δ0_adj - (L_pow2 1).re := by dsimp only [δ0_adj]; ring
      rw [this]; linarith [abs_sub δ0_adj (L_pow2 1).re, hδ0_adj_bd, hLpow1]
    have hre : (L_sqf 1).re ≤ 1 / 2 := (le_abs_self _).trans (hLsqf_re.trans (by linarith))
    have hpos : (Complex.exp (L_sqf 1)).re = Real.exp (L_sqf 1).re := by
      conv_lhs => dsimp only [L_sqf]; rw [hL_sqf_real]
      rw [← Complex.ofReal_exp, Complex.ofReal_re]
    rw [hpos, abs_of_pos (Real.exp_pos _)]
    have he12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have : (Real.exp (1 / 2 : ℝ)) ^ (2 : ℕ) = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.exp 1 ≤ 3 := by
        have h := Real.exp_bound (x := 1) (by norm_num) (n := 2) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
          div_one, abs_one] at h
        push_cast at h; linarith [(abs_le.mp h).2]
      nlinarith only [Real.exp_pos (1 / 2 : ℝ), this, h3]
    exact (Real.exp_le_exp.mpr hre).trans he12
  have hpa_tail : ∑' n : ℕ, (if 2 ≤ n then |h_pa n| / (n : ℝ) ^ ((1:ℝ)/5) else 0) ≤ η_pa := by
    rw [tail_eq_tsum_sub_one hpa_one hpa_L1_sum]; linarith
  have hblk_floor_err : ∀ y : ℝ, 1 ≤ y →
      |(∑ m ∈ Finset.Icc 1 ⌊y⌋₊, h_blk m * (⌊y / (m : ℝ)⌋₊ : ℝ)) - (⌊y⌋₊ : ℝ)| ≤ η_blk * y ^ ((1:ℝ)/5) :=
    fun y hy => combine_sqf_pa_floor_err hH_inv hH_bd hH_pa_eq hpa_one hsqf_one hX0_ge1
      hpa_zero hsqf_zero hpa_L1_sum hpa_tail (by dsimp only [η_sqf]; positivity) (by dsimp only [η_pa]; positivity)
      hsqf_err hy
  -- `htv_sum`
  have htv_sum : (9 * N) ^ ((2:ℝ)/5 - ε) ≤
      ∑ p ∈ (Q1Set K).filter (fun p => ∃ p' : ↥(Q1Set K), p'.1 = p ∧ ω (Sum.inr p') = true),
        Real.log (p : ℝ) := by
    have hcard_eq : (((Q1Set K).filter (fun p => ∃ p' : ↥(Q1Set K), p'.1 = p ∧ ω (Sum.inr p') = true)).card : ℝ) =
        ∑ p : ↥(Q1Set K), if ω (Sum.inr p) then (1 : ℝ) else 0 := by
      have hset : (Q1Set K).filter (fun p => ∃ p' : ↥(Q1Set K), p'.1 = p ∧ ω (Sum.inr p') = true) =
          ((Finset.univ : Finset ↥(Q1Set K)).filter (fun p' => ω (Sum.inr p') = true)).image Subtype.val := by
        ext p; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hp, p', heq, hωp⟩; exact ⟨p', hωp, heq⟩
        · rintro ⟨p', hωp, rfl⟩; exact ⟨p'.2, p', rfl, hωp⟩
      rw [hset, Finset.card_image_of_injective _ Subtype.val_injective]
      rw [← Finset.sum_boole]
    calc (9 * N) ^ ((2:ℝ)/5 - ε)
        = (9 : ℝ) ^ ((2:ℝ)/5 - ε) * N ^ ((2:ℝ)/5 - ε) := Real.mul_rpow (by norm_num) hN_pos.le
      _ ≤ 9 * N ^ ((2:ℝ)/5 - ε) := mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hε0] : (2:ℝ)/5 - ε ≤ 1)).trans_eq (Real.rpow_one 9))
          (by positivity)
      _ ≤ (M / 4) * Real.log N := by nlinarith only [hb.hlogN, hM_lo, Real.rpow_nonneg hN_pos.le ((2:ℝ)/5 - ε)]
      _ ≤ (∑ p : ↥(Q1Set K), if ω (Sum.inr p) then (1 : ℝ) else 0) * Real.log N :=
          mul_le_mul_of_nonneg_right hgood1.le (by positivity)
      _ = ∑ _p ∈ (Q1Set K).filter (fun p => ∃ p' : ↥(Q1Set K), p'.1 = p ∧ ω (Sum.inr p') = true), Real.log N := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_eq]
      _ ≤ _ := Finset.sum_le_sum fun p hp =>
          Real.log_le_log hN_pos (hb.hL1_ge_N.trans (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1))
  have hblk_assoc : h_sqf * hPow2 R_sel * h_adj = h_blk := mul_assoc h_sqf (hPow2 R_sel) h_adj
  exact ⟨{
    K := K
    ε := ε
    δ := δ
    ω := ω
    p0_s := p0_s
    m_tail := m_tail
    L_blk := L_blk
    η_blk := η_blk
    hε := rfl
    hδ := rfl
    hK_exp := hK_exp
    hgap := hgap
    hprev_le := hprev_le
    hη_nn := by dsimp only [η_blk, η_sqf, η_pa]; positivity
    hη_small := hη_small
    hp0_card := hp0_card
    hp0_props := hp0_props
    hm_props := hm_props
    hm0_ge := hm0_ge
    hm_double := hm_double
    htv_sum := htv_sum
    hblk_one := by change (h_sqf * hPow2 R_sel * h_adj) 1 = 1; rw [hblk_assoc]; exact hblk_one
    hblk_zero := fun n hn hlt => by change (h_sqf * hPow2 R_sel * h_adj) n = 0; rw [hblk_assoc]; exact hblk_zero n hn hlt
    hblk_L1_sum := by change Summable (fun n : ℕ => |(h_sqf * hPow2 R_sel * h_adj) n| / (n : ℝ) ^ ((1:ℝ)/5)); rw [hblk_assoc]; exact hblk_L1_sum
    hblk_L1_one := by change ∑' n : ℕ, |(h_sqf * hPow2 R_sel * h_adj) n| / (n : ℝ) ≤ _; rw [hblk_assoc]; simpa only [Real.rpow_one] using hblk_L1_one
    hblk_floor_err := fun y hy => by
      change |(∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (h_sqf * hPow2 R_sel * h_adj) m * (⌊y / (m : ℝ)⌋₊ : ℝ)) - (⌊y⌋₊ : ℝ)| ≤ _
      rw [hblk_assoc]; exact hblk_floor_err y hy
    hblk_LS := fun s hs => by
      change LSeriesSummable (fun n => ((h_sqf * hPow2 R_sel * h_adj) n : ℂ)) s ∧
        LSeries (fun n => ((h_sqf * hPow2 R_sel * h_adj) n : ℂ)) s = Complex.exp (L_blk s) ∧
        AnalyticAt ℂ (fun z => Complex.exp (L_blk z)) s
      rw [hblk_assoc]; exact hblk_LS s hs
    hblk_L_box := hblk_L_box
  }⟩

end BN02
end
