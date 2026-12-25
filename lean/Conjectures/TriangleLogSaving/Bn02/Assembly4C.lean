import Mathlib
import Conjectures.TriangleLogSaving.Bn02.Assembly4A

noncomputable section
namespace BN02
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

set_option maxHeartbeats 1200000 in
lemma blk_pa_and_LS_props (hRH : RiemannHypothesis) {K k : ℕ} {ε δ C_ζ B1_prev : ℝ}
    {ω : BlkIdx K → Bool} {p0_s : Finset ℕ} {m_tail : ℕ → ℕ} {L_adj : ℂ → ℂ}
    (hK_exp : Real.exp 20000 ≤ (K : ℝ))
    (ht : BlkThresholds K k ε δ C_ζ B1_prev)
    (hA_le_N : ∀ β : ℝ, ε / 40 ≤ β → (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * C_ζ *
      ((18 * Real.exp 1 * (Real.exp 1 * (⌈40 / ε⌉₊ : ℝ)) ^ 2) ^ ⌈40 / ε⌉₊) *
      (1 / (ε / 20)) ^ (20 : ℕ) * ((k : ℝ) + 20) ^ 2 ≤ ((K ^ 2 : ℕ) : ℝ) ^ β)
    (hconst_le_A : ∀ c : ℝ, 0 ≤ c → c ≤ (10 : ℝ) ^ 50 → c ≤ (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * C_ζ *
      ((18 * Real.exp 1 * (Real.exp 1 * (⌈40 / ε⌉₊ : ℝ)) ^ 2) ^ ⌈40 / ε⌉₊) *
      (1 / (ε / 20)) ^ (20 : ℕ) * ((k : ℝ) + 20) ^ 2)
    (hcard_ω_N : ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) ≤ 3 * ((K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5 - ε))
    (hgood3 : |∑ e : BlkIdx K, (sgnBlk K e / (mBlk K e : ℝ)) * etaE (qBlk K ε) e ω| <
      (1 / 10 : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ (-(4:ℝ)/5))
    (hadj_one : ((p0_s.prod muAF) * hTail m_tail) 1 = 1)
    (hadj_zero : ∀ n : ℕ, 2 ≤ n → (n : ℝ) < (1 / 8 : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) →
      ((p0_s.prod muAF) * hTail m_tail) n = 0)
    (hadj_L1_sum : Summable (fun n : ℕ => |((p0_s.prod muAF) * hTail m_tail) n| / (n : ℝ) ^ ((1:ℝ)/5)))
    (hadj_L1_bd : ∑' n : ℕ, |((p0_s.prod muAF) * hTail m_tail) n| / (n : ℝ) ^ ((1:ℝ)/5) ≤
      1 + 100 * ((K ^ 2 : ℕ) : ℝ) ^ (-(4:ℝ)/25))
    (hadj_LS : ∀ s : ℂ, 1 / 5 < s.re →
      LSeriesSummable (fun n => (((p0_s.prod muAF) * hTail m_tail) n : ℂ)) s ∧
      LSeries (fun n => (((p0_s.prod muAF) * hTail m_tail) n : ℂ)) s = Complex.exp (L_adj s) ∧
      AnalyticAt ℂ (fun z => Complex.exp (L_adj z)) s ∧
      ‖L_adj s‖ ≤ 36 * ((K ^ 2 : ℕ) : ℝ) ^ (-(4:ℝ)/25)) :
    let h_sqf := hSqf (mBlk K) (sgnBlk K) ω
    let R_sel := blkR_sel K ω
    let L_sqf := blkL_sqf K ω
    let L_pow2 := blkL_pow2 K ω
    let h_adj := (p0_s.prod muAF) * hTail m_tail
    let h_pa := hPow2 R_sel * h_adj
    let h_blk := h_sqf * h_pa
    let L_blk := fun z => L_sqf z + L_pow2 z + Complex.log (Complex.exp (L_adj z))
    let N : ℝ := ((K ^ 2 : ℕ) : ℝ)
    h_pa 1 = 1 ∧
    (1 : ℝ) ≤ (1 / 8 : ℝ) * N ^ ((4:ℝ)/5) ∧
    (∀ n : ℕ, 2 ≤ n → (n : ℝ) < (1 / 8 : ℝ) * N ^ ((4:ℝ)/5) → h_pa n = 0) ∧
    (∀ n : ℕ, 2 ≤ n → (n : ℝ) < (1 / 8 : ℝ) * N ^ ((4:ℝ)/5) → h_sqf n = 0) ∧
    h_sqf 1 = 1 ∧
    h_blk 1 = 1 ∧
    (∀ n : ℕ, 2 ≤ n → (n : ℝ) < (1 / 8 : ℝ) * N ^ ((4:ℝ)/5) → h_blk n = 0) ∧
    Summable (fun n : ℕ => |h_pa n| / (n : ℝ) ^ ((1:ℝ)/5)) ∧
    ∑' n : ℕ, |h_pa n| / (n : ℝ) ^ ((1:ℝ)/5) ≤ 1 + 212 * N ^ (-(ε / 40)) ∧
    Summable (fun n : ℕ => |h_blk n| / (n : ℝ) ^ ((1:ℝ)/5)) ∧
    ∑' n : ℕ, |h_blk n| / (n : ℝ) ^ (1 : ℝ) ≤ 1 + (1 / 2 : ℝ) ^ (k + 2) ∧
    (∀ s : ℂ, 1 / 5 < s.re →
      LSeriesSummable (fun n => (h_blk n : ℂ)) s ∧
      LSeries (fun n => (h_blk n : ℂ)) s = Complex.exp (L_blk s) ∧
      AnalyticAt ℂ (fun z => Complex.exp (L_blk z)) s) := by
  have hb := aBox_bounds hK_exp
  have hbb := blk_basic_bounds hK_exp
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set α : ℝ := ε / 40
  set B1 : ℝ := max 1 B1_prev
  have hN_pos : 0 < N := hb.hN_pos
  have hN_ge1 : 1 ≤ N := hb.hN_ge1
  have hε0 := ht.hε0; have hN_eps_ge := ht.hN_eps_ge; have hN_α := ht.hN_α
  have hB1_ge1 : (1 : ℝ) ≤ B1 := le_max_left 1 B1_prev
  have hk20_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 20) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  let h_sqf : ArithmeticFunction ℝ := hSqf (mBlk K) (sgnBlk K) ω
  let R_sel : Finset ℕ := blkR_sel K ω
  let L_sqf : ℂ → ℂ := blkL_sqf K ω
  let L_pow2 : ℂ → ℂ := blkL_pow2 K ω
  obtain ⟨hL_sqf_an, hpow2_p, hL_pow2_an, _, _, _, _, _, hR_card⟩ :=
    blk_L_sqf_pow2_delta0 hRH hK_exp ht hA_le_N hconst_le_A hcard_ω_N hgood3
  have hm_ge2 : ∀ e : BlkIdx K, 2 ≤ mBlk K e := fun e => by
    have : (2 : ℝ) ≤ (mBlk K e : ℝ) := (by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)] : (2:ℝ) ≤ N).trans (hbb.1 e).1
    exact_mod_cast this
  let h_adj : ArithmeticFunction ℝ := (p0_s.prod muAF) * hTail m_tail
  let h_pa : ArithmeticFunction ℝ := hPow2 R_sel * h_adj
  let h_blk : ArithmeticFunction ℝ := h_sqf * h_pa
  let L_blk : ℂ → ℂ := fun z => L_sqf z + L_pow2 z + Complex.log (Complex.exp (L_adj z))
  have hpa_one : h_pa 1 = 1 := by
    change (hPow2 R_sel * h_adj) 1 = 1
    rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one, Finset.sum_singleton, hpow2_p.1, hadj_one, mul_one]
  have hX0_ge1 : (1 : ℝ) ≤ (1 / 8 : ℝ) * N ^ ((4:ℝ)/5) := by
    have : (8 : ℝ) ≤ N ^ ((4:ℝ)/5) := (hconst_le_A 8 (by norm_num) (by norm_num)).trans (hA_le_N _ (by dsimp only [α]; linarith [ht.hε_le_20]))
    linarith
  have hX0_le_N2 : (1 / 8 : ℝ) * N ^ ((4:ℝ)/5) ≤ ((K ^ 2) ^ 2 : ℕ) := by
    have h1 : N ^ ((4:ℝ)/5) ≤ N ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have h2 : N ^ (2 : ℕ) = (((K ^ 2) ^ 2 : ℕ) : ℝ) := by dsimp only [N]; push_cast; ring
    linarith [Real.rpow_nonneg hN_pos.le ((4:ℝ)/5)]
  have hpa_zero : ∀ n : ℕ, 2 ≤ n → (n : ℝ) < (1 / 8 : ℝ) * N ^ ((4:ℝ)/5) → h_pa n = 0 := fun n hn hlt => by
    change (hPow2 R_sel * h_adj) n = 0
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    have ⟨hmul, hne0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hp1 : 0 < p.1 := Nat.pos_of_ne_zero fun h0 => hne0 (by rw [← hmul, h0, zero_mul])
    have hp2 : 0 < p.2 := Nat.pos_of_ne_zero fun h0 => hne0 (by rw [← hmul, h0, mul_zero])
    by_cases h1 : p.1 = 1
    · have hp2_eq : p.2 = n := by rw [h1, one_mul] at hmul; exact hmul
      rw [hp2_eq, hadj_zero n hn hlt, mul_zero]
    · have hlt1 : p.1 < (K ^ 2) ^ 2 := by
        have : (p.1 : ℝ) < (((K ^ 2) ^ 2 : ℕ) : ℝ) :=
          lt_of_le_of_lt (by exact_mod_cast (Nat.le_mul_of_pos_right p.1 hp2 |>.trans_eq hmul)) (lt_of_lt_of_le hlt hX0_le_N2)
        exact_mod_cast this
      rw [hpow2_p.2.2.1 p.1 (by omega) hlt1, zero_mul]
  have hsqf_zero : ∀ n : ℕ, 2 ≤ n → (n : ℝ) < (1 / 8 : ℝ) * N ^ ((4:ℝ)/5) → h_sqf n = 0 := fun n hn hlt => by
    have hlt_N : (n : ℝ) < N := by
      have : N ^ ((4:ℝ)/5) ≤ N := by simpa using Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num : (4:ℝ)/5 ≤ 1)
      linarith
    have hexp := hSqf_prod_expansion Finset.univ (fun e _ => hm_ge2 e) (fun e => if ω e then sgnBlk K e else 0)
    have hsum_ap : ∀ (U : Finset (Finset (BlkIdx K))) (f : Finset (BlkIdx K) → ArithmeticFunction ℝ) (m : ℕ),
        (∑ T ∈ U, f T) m = ∑ T ∈ U, f T m := fun U f m => by
      induction U using Finset.induction_on with
      | empty => simp
      | @insert a U ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
    change (Finset.univ.prod (fun e => sqfFactor (mBlk K e) (if ω e then sgnBlk K e else 0))) n = 0
    rw [hexp, hsum_ap]
    refine Finset.sum_eq_zero fun T _ => ?_
    change (∏ e ∈ T, _) * (if T.prod (mBlk K) ≠ 0 ∧ n = T.prod (mBlk K) then (1:ℝ) else 0) = 0
    by_cases hTe : T = ∅
    · subst hTe; simp [show n ≠ 1 by omega]
    · rcases Finset.nonempty_iff_ne_empty.mpr hTe with ⟨e0, he0⟩
      have hge : N ≤ ((T.prod (mBlk K) : ℕ) : ℝ) := by
        have hpos : ∀ e ∈ T, 1 ≤ mBlk K e := fun e _ => by have := hm_ge2 e; omega
        have hd : mBlk K e0 ≤ T.prod (mBlk K) := by
          rw [← Finset.mul_prod_erase T (mBlk K) he0]
          exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun e he => hpos e (Finset.mem_of_mem_erase he))
        exact (hbb.1 e0).1.trans (by exact_mod_cast hd)
      have hne : n ≠ T.prod (mBlk K) := fun heq => by rw [heq] at hlt_N; linarith
      simp [hne]
  have hsqf_one : h_sqf 1 = 1 := by
    have hprod : ∀ (S : Finset (BlkIdx K)),
        (S.prod (fun e => sqfFactor (mBlk K e) (if ω e then sgnBlk K e else 0))) 1 = 1 := fun S => by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a U ha ih =>
        rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one, Finset.sum_singleton,
          sqfFactor_apply (by have := hm_ge2 a; omega), ite_eq_left rfl, ih, mul_one]
    exact hprod Finset.univ
  have hblk_one : h_blk 1 = 1 := by
    change (h_sqf * h_pa) 1 = 1
    rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one, Finset.sum_singleton, hsqf_one, hpa_one, mul_one]
  have hblk_zero : ∀ n : ℕ, 2 ≤ n → (n : ℝ) < (1 / 8 : ℝ) * N ^ ((4:ℝ)/5) → h_blk n = 0 := fun n hn hlt => by
    change (h_sqf * h_pa) n = 0
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    have ⟨hmul, hne0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hp1 : 0 < p.1 := Nat.pos_of_ne_zero fun h0 => hne0 (by rw [← hmul, h0, zero_mul])
    have hp2 : 0 < p.2 := Nat.pos_of_ne_zero fun h0 => hne0 (by rw [← hmul, h0, mul_zero])
    by_cases h1 : p.1 = 1
    · have hp2_eq : p.2 = n := by rw [h1, one_mul] at hmul; exact hmul
      rw [hp2_eq, hpa_zero n hn hlt, mul_zero]
    · have hlt1 : (p.1 : ℝ) < (1 / 8 : ℝ) * N ^ ((4:ℝ)/5) :=
        lt_of_le_of_lt (by exact_mod_cast (Nat.le_mul_of_pos_right p.1 hp2 |>.trans_eq hmul)) hlt
      rw [hsqf_zero p.1 (by omega) hlt1, zero_mul]
  -- `L¹` bounds
  have hpow2_L1_bd : ∑' n : ℕ, |hPow2 R_sel n| / (n : ℝ) ^ ((1:ℝ)/5) ≤ 1 + 12 * N ^ (-ε) := by
    have heq : (fun n : ℕ => |hPow2 R_sel n| / (n : ℝ) ^ ((1:ℝ)/5)) =
        fun n => hPow2 R_sel n / (n : ℝ) ^ ((1:ℝ)/5) := funext fun n => by rw [abs_of_nonneg (hpow2_p.2.1 n)]
    rw [heq]
    refine hpow2_p.2.2.2.2.1.trans ?_
    have hx1 : 2 * (R_sel.card : ℝ) * N ^ (-(2:ℝ)/5) ≤ 6 * N ^ (-ε) := by
      calc _ ≤ 2 * (3 * N ^ ((2:ℝ)/5 - ε)) * N ^ (-(2:ℝ)/5) := by gcongr
        _ = 6 * N ^ (-ε) := by
            have : N ^ ((2:ℝ)/5 - ε) * N ^ (-(2:ℝ)/5) = N ^ (-ε) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
            linear_combination 6 * this
    have hx1_le1 : 6 * N ^ (-ε) ≤ 1 := by
      have h6 : (6 : ℝ) ≤ N ^ ε := (hconst_le_A 6 (by norm_num) (by norm_num)).trans (hA_le_N ε (by dsimp only [α]; linarith))
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_one (by positivity)]; exact h6
    refine (Real.exp_le_exp.mpr hx1).trans ?_
    linarith [exp_le_one_add_two_mul (show 0 ≤ 6 * N ^ (-ε) by positivity) hx1_le1]
  have hpow2_L1_sum : Summable (fun n : ℕ => |hPow2 R_sel n| / (n : ℝ) ^ ((1:ℝ)/5)) := by
    have heq : (fun n : ℕ => |hPow2 R_sel n| / (n : ℝ) ^ ((1:ℝ)/5)) =
        fun n => hPow2 R_sel n / (n : ℝ) ^ ((1:ℝ)/5) := funext fun n => by rw [abs_of_nonneg (hpow2_p.2.1 n)]
    rw [heq]; exact hpow2_p.2.2.2.1
  have ⟨hpa_L1_sum, hpa_L1_bd'⟩ := conv_weighted_L1_le (by norm_num : (0:ℝ) ≤ 1/5) hpow2_L1_sum hadj_L1_sum
  have hpa_L1_bd : ∑' n : ℕ, |h_pa n| / (n : ℝ) ^ ((1:ℝ)/5) ≤ 1 + 212 * N ^ (-α) := by
    have h12 : N ^ (-ε) ≤ N ^ (-α) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp only [α]; linarith)
    have h425 : N ^ (-(4:ℝ)/25) ≤ N ^ (-α) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp only [α]; linarith [ht.hε_le_20])
    have hα_le1 : 12 * N ^ (-α) ≤ 1 := by
      have : (12 : ℝ) ≤ N ^ α := (hconst_le_A 12 (by norm_num) (by norm_num)).trans hN_α
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_one (by positivity)]; exact this
    calc _ ≤ (1 + 12 * N ^ (-ε)) * (1 + 100 * N ^ (-(4:ℝ)/25)) :=
          hpa_L1_bd'.trans (mul_le_mul hpow2_L1_bd hadj_L1_bd (tsum_nonneg fun _ => by positivity) (by positivity))
      _ ≤ (1 + 12 * N ^ (-α)) * (1 + 100 * N ^ (-α)) := by gcongr
      _ = 1 + 112 * N ^ (-α) + (12 * N ^ (-α)) * (100 * N ^ (-α)) := by ring
      _ ≤ 1 + 112 * N ^ (-α) + 1 * (100 * N ^ (-α)) := by gcongr
      _ = 1 + 212 * N ^ (-α) := by ring
  have hsqf_L1_5 := hSqf_weighted_L1_le hm_ge2 (sgnBlk K) hbb.2.1 ω (σ := 1 / 5) (by norm_num)
  have ⟨hblk_L1_sum, _⟩ := conv_weighted_L1_le (by norm_num : (0:ℝ) ≤ 1/5) hsqf_L1_5.1 hpa_L1_sum
  have hsqf_L1_1 := hSqf_weighted_L1_le hm_ge2 (sgnBlk K) hbb.2.1 ω (σ := 1) (by norm_num)
  have ⟨hpa_L1_1_sum, hpa_L1_1_bd⟩ := single_pair_L1_le (σ := 1) (by norm_num) hpa_one hpa_L1_sum
  have ⟨_, hblk_L1_1_bd⟩ := conv_weighted_L1_le (by norm_num : (0:ℝ) ≤ 1) hsqf_L1_1.1 hpa_L1_1_sum
  have hblk_L1_one : ∑' n : ℕ, |h_blk n| / (n : ℝ) ^ (1 : ℝ) ≤ 1 + (1 / 2 : ℝ) ^ (k + 2) := by
    have hsqf1_bd : ∑' n : ℕ, |h_sqf n| / (n : ℝ) ^ (1 : ℝ) ≤ 1 + 6 * N ^ (-α) := by
      refine hsqf_L1_1.2.trans ?_
      have hprod_exp : ∏ e : BlkIdx K, (1 + if ω e then (mBlk K e : ℝ) ^ (-(1:ℝ)) else 0) ≤
          Real.exp (∑ e : BlkIdx K, if ω e then (mBlk K e : ℝ) ^ (-(1:ℝ)) else 0) := by
        rw [Real.exp_sum]; gcongr with e _; linarith [Real.add_one_le_exp (if ω e = true then (mBlk K e : ℝ) ^ (-(1:ℝ)) else 0)]
      refine hprod_exp.trans ?_
      have hsum_e : ∑ e : BlkIdx K, (if ω e then (mBlk K e : ℝ) ^ (-(1:ℝ)) else 0) ≤ 3 * N ^ (-α) := by
        calc _ ≤ ∑ e : BlkIdx K, (if ω e then N ^ (-(1:ℝ)) else 0) := Finset.sum_le_sum fun e _ => by
              split_ifs
              · exact Real.rpow_le_rpow_of_nonpos hN_pos (hbb.1 e).1 (by norm_num)
              · exact le_rfl
          _ = ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) * N ^ (-(1:ℝ)) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (3 * N ^ ((2:ℝ)/5 - ε)) * N ^ (-(1:ℝ)) := mul_le_mul_of_nonneg_right hcard_ω_N (by positivity)
          _ = 3 * N ^ (-(3:ℝ)/5 - ε) := by rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
          _ ≤ 3 * N ^ (-α) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp only [α]; linarith)) (by norm_num)
      have h3_le1 : 3 * N ^ (-α) ≤ 1 := by
        have : (3 : ℝ) ≤ N ^ α := (hconst_le_A 3 (by norm_num) (by norm_num)).trans hN_α
        rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_one (by positivity)]; exact this
      refine (Real.exp_le_exp.mpr hsum_e).trans ?_
      linarith [exp_le_one_add_two_mul (by positivity) h3_le1]
    have hα_small : 1490 * N ^ (-α) ≤ (1 / 2 : ℝ) ^ (k + 2) := by
      have h1490 : 1490 * (2 : ℝ) ^ (k + 2) ≤ N ^ α := by
        have h2 : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (k + 8) := pow_le_pow_right₀ (by norm_num) (by omega)
        calc 1490 * (2 : ℝ) ^ (k + 2)
            ≤ 10 ^ 5 * (2 : ℝ) ^ (k + 8) := mul_le_mul (by norm_num) h2 (by positivity) (by positivity)
          _ = 10 ^ 5 * (2 : ℝ) ^ (k + 8) * 1 * 1 := by ring
          _ ≤ 10 ^ 5 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hB1_ge1 (by positivity)) hk20_ge1 zero_le_one (by positivity)
          _ ≤ N ^ α := hN_eps_ge
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, one_div, inv_pow, ← one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h6_le1 : 6 * N ^ (-α) ≤ 1 := by
      have : (6 : ℝ) ≤ N ^ α := (hconst_le_A 6 (by norm_num) (by norm_num)).trans hN_α
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_one (by positivity)]; exact this
    calc _ ≤ (1 + 6 * N ^ (-α)) * (1 + 212 * N ^ (-α)) :=
          hblk_L1_1_bd.trans (mul_le_mul hsqf1_bd (hpa_L1_1_bd.trans hpa_L1_bd) (tsum_nonneg fun _ => by positivity) (by positivity))
      _ = 1 + 218 * N ^ (-α) + (6 * N ^ (-α)) * (212 * N ^ (-α)) := by ring
      _ ≤ 1 + 218 * N ^ (-α) + 1 * (212 * N ^ (-α)) := by gcongr
      _ ≤ 1 + 1490 * N ^ (-α) := by linarith [show 0 ≤ N ^ (-α) by positivity]
      _ ≤ 1 + (1 / 2 : ℝ) ^ (k + 2) := by linarith
  -- `LSeries` and `AnalyticAt`
  have hblk_LS : ∀ s : ℂ, 1 / 5 < s.re →
      LSeriesSummable (fun n => (h_blk n : ℂ)) s ∧
      LSeries (fun n => (h_blk n : ℂ)) s = Complex.exp (L_blk s) ∧
      AnalyticAt ℂ (fun z => Complex.exp (L_blk z)) s := fun s hs => by
    have h1 := LSeries_hSqf hm_ge2 (sgnBlk K) ω s
    have h2 := hpow2_p.2.2.2.2.2 s hs
    have h3 := hadj_LS s hs
    have hconv_pa : LSeries.convolution (fun n => (hPow2 R_sel n : ℂ)) (fun n => (h_adj n : ℂ)) =
        fun n => (h_pa n : ℂ) := by
      ext n; change _ = ((hPow2 R_sel * h_adj) n : ℂ)
      rw [ArithmeticFunction.mul_apply, LSeries.convolution_def]; push_cast; rfl
    have hpa_summ : LSeriesSummable (fun n => (h_pa n : ℂ)) s := by rw [← hconv_pa]; exact h2.1.convolution h3.1
    have hpa_eq : LSeries (fun n => (h_pa n : ℂ)) s = LSeries (fun n => (hPow2 R_sel n : ℂ)) s * LSeries (fun n => (h_adj n : ℂ)) s := by
      rw [← hconv_pa, LSeries_convolution' h2.1 h3.1]
    have hconv_blk : LSeries.convolution (fun n => (h_sqf n : ℂ)) (fun n => (h_pa n : ℂ)) =
        fun n => (h_blk n : ℂ) := by
      ext n; change _ = ((h_sqf * h_pa) n : ℂ)
      rw [ArithmeticFunction.mul_apply, LSeries.convolution_def]; push_cast; rfl
    have hlog_exp_id : ∀ z : ℂ, 1 / 5 < z.re → Complex.log (Complex.exp (L_adj z)) = L_adj z := fun z hz => by
      have hbd := (hadj_LS z hz).2.2.2
      have h36 : 36 * N ^ (-(4:ℝ)/25) ≤ 1 / 4 := by
        have : (144 : ℝ) ≤ N ^ ((4:ℝ)/25) := (hconst_le_A 144 (by norm_num) (by norm_num)).trans (hA_le_N _ (by dsimp only [α]; linarith [ht.hε_le_20]))
        rw [show (-(4:ℝ)/25 : ℝ) = -((4:ℝ)/25) by ring, Real.rpow_neg hN_pos.le, ← div_eq_mul_inv,
          div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have him : |(L_adj z).im| < Real.pi :=
        ((Complex.abs_im_le_norm _).trans (hbd.trans h36)).trans_lt (by linarith [Real.pi_gt_three])
      exact Complex.log_exp (by linarith [(abs_lt.mp him).1]) (by linarith [(abs_lt.mp him).2])
    have hexp_eq : Complex.exp (L_blk s) = LSeries (fun n => (h_blk n : ℂ)) s := by
      rw [← hconv_blk, LSeries_convolution' h1.1 hpa_summ, hpa_eq,
        ← (hL_sqf_an s hs).2, ← (hL_pow2_an s hs).2.1, h3.2.1]
      dsimp only [L_blk]
      rw [Complex.exp_add, Complex.exp_add, Complex.exp_log (Complex.exp_ne_zero _)]; ring
    have han_blk : AnalyticAt ℂ (fun z => Complex.exp (L_blk z)) s := by
      have hloc : (fun z => Complex.exp (L_blk z)) =ᶠ[𝓝 s]
          fun z => Complex.exp (L_sqf z) * Complex.exp (L_pow2 z) * Complex.exp (L_adj z) :=
        Filter.Eventually.mono ((isOpen_lt (continuous_const (y := (1:ℝ)/5)) Complex.continuous_re).mem_nhds hs) fun z hz => by
          dsimp only [L_blk]; rw [Complex.exp_add, Complex.exp_add, Complex.exp_log (Complex.exp_ne_zero _)]
      exact (((hL_sqf_an s hs).1.cexp.mul (hL_pow2_an s hs).1.cexp).mul h3.2.2.1).congr hloc.symm
    exact ⟨by rw [← hconv_blk]; exact h1.1.convolution hpa_summ, hexp_eq.symm, han_blk⟩
  -- `L_blk` box analyticity and norm bound
  exact ⟨hpa_one, hX0_ge1, hpa_zero, hsqf_zero, hsqf_one, hblk_one, hblk_zero, hpa_L1_sum, hpa_L1_bd, hblk_L1_sum, hblk_L1_one, hblk_LS⟩

end BN02
end
