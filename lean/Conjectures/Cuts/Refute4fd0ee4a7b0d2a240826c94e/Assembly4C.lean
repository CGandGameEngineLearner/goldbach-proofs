import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Assembly4A

/- Adapted for the quarter exponent from BH04.Assembly4C by @kyndexx
   (commit be9ab8b43, Apache 2.0). -/
noncomputable section
namespace Quarter
open BH04 Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction


set_option maxHeartbeats 1200000 in
lemma blk_pa_and_LS_props (hRH : RiemannHypothesis) {K k : ℕ} {δ B1_prev : ℝ}
    {ω : BlkIdx K → Bool} {p0_s : Finset ℕ} {m_tail : ℕ → ℕ} {L_adj : ℂ → ℂ}
    (hK_exp : minK ≤ (K : ℝ))
    (ht : BlkThresholds K k δ B1_prev)
    (hcard_ω_N : ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) ≤
      3 * ((k + 1 : ℕ) : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/2) / Real.log ((K ^ 2 : ℕ) : ℝ))
    (hgood3 : |∑ e : BlkIdx K, (sgnBlk K e / (mBlk K e : ℝ)) * etaE (qBlk K k) e ω| <
      (1 / 10 : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ (-(2:ℝ)/5))
    (hadj_one : ((p0_s.prod muAF) * hTail m_tail) 1 = 1)
    (hadj_zero : ∀ n : ℕ, 2 ≤ n → (n : ℝ) < (1 / 8 : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5) →
      ((p0_s.prod muAF) * hTail m_tail) n = 0)
    (hadj_L1_sum : Summable (fun n : ℕ => |((p0_s.prod muAF) * hTail m_tail) n| / (n : ℝ) ^ ((1:ℝ)/4)))
    (hadj_L1_bd : ∑' n : ℕ, |((p0_s.prod muAF) * hTail m_tail) n| / (n : ℝ) ^ ((1:ℝ)/4) ≤
      1 + 4000 * ((K ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/250))
    (hadj_LS : ∀ s : ℂ, 1 / 4 < s.re →
      LSeriesSummable (fun n => (((p0_s.prod muAF) * hTail m_tail) n : ℂ)) s ∧
      LSeries (fun n => (((p0_s.prod muAF) * hTail m_tail) n : ℂ)) s = Complex.exp (L_adj s) ∧
      AnalyticAt ℂ (fun z => Complex.exp (L_adj z)) s ∧
      ‖L_adj s‖ ≤ 2048 * ((K ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/250)) :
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
    (1 : ℝ) ≤ (1 / 8 : ℝ) * N ^ ((2:ℝ)/5) ∧
    (∀ n : ℕ, 2 ≤ n → (n : ℝ) < (1 / 8 : ℝ) * N ^ ((2:ℝ)/5) → h_pa n = 0) ∧
    (∀ n : ℕ, 2 ≤ n → (n : ℝ) < (1 / 8 : ℝ) * N ^ ((2:ℝ)/5) → h_sqf n = 0) ∧
    h_sqf 1 = 1 ∧
    h_blk 1 = 1 ∧
    (∀ n : ℕ, 2 ≤ n → (n : ℝ) < (1 / 8 : ℝ) * N ^ ((2:ℝ)/5) → h_blk n = 0) ∧
    Summable (fun n : ℕ => |h_pa n| / (n : ℝ) ^ ((1:ℝ)/4)) ∧
    ∑' n : ℕ, |h_pa n| / (n : ℝ) ^ ((1:ℝ)/4) ≤ 1 + (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) ∧
    Summable (fun n : ℕ => |h_blk n| / (n : ℝ) ^ ((1:ℝ)/4)) ∧
    ∑' n : ℕ, |h_blk n| / (n : ℝ) ^ (1 : ℝ) ≤ 1 + (1 / 2 : ℝ) ^ (k + 2) ∧
    (∀ s : ℂ, 1 / 4 < s.re →
      LSeriesSummable (fun n => (h_blk n : ℂ)) s ∧
      LSeries (fun n => (h_blk n : ℂ)) s = Complex.exp (L_blk s) ∧
      AnalyticAt ℂ (fun z => Complex.exp (L_blk z)) s) := by
  have hb := aBox_bounds hK_exp
  have hbb := blk_basic_bounds hK_exp
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := hb.hN_pos
  have hN_ge1 : 1 ≤ N := hb.hN_ge1
  have hL_pos : 0 < L := by linarith [hb.hlogN]
  have hB1_ge1 : (1 : ℝ) ≤ max 1 B1_prev := le_max_left 1 B1_prev
  have hk20_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 20) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  let h_sqf : ArithmeticFunction ℝ := hSqf (mBlk K) (sgnBlk K) ω
  let R_sel : Finset ℕ := blkR_sel K ω
  let L_sqf : ℂ → ℂ := blkL_sqf K ω
  let L_pow2 : ℂ → ℂ := blkL_pow2 K ω
  obtain ⟨hL_sqf_an, hpow2_p, hL_pow2_an, _, _, _, _, _, hR_card⟩ :=
    blk_L_sqf_pow2_delta0 hRH hK_exp ht hcard_ω_N hgood3
  have hm_ge2 : ∀ e : BlkIdx K, 2 ≤ mBlk K e := fun e => by
    have : (2 : ℝ) ≤ (mBlk K e : ℝ) :=
      (by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)] : (2:ℝ) ≤ N).trans (hbb.1 e).1
    exact_mod_cast this
  let h_adj : ArithmeticFunction ℝ := (p0_s.prod muAF) * hTail m_tail
  let h_pa : ArithmeticFunction ℝ := hPow2 R_sel * h_adj
  let h_blk : ArithmeticFunction ℝ := h_sqf * h_pa
  let L_blk : ℂ → ℂ := fun z => L_sqf z + L_pow2 z + Complex.log (Complex.exp (L_adj z))
  have hpa_one : h_pa 1 = 1 := by
    change (hPow2 R_sel * h_adj) 1 = 1
    rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one, Finset.sum_singleton, hpow2_p.1, hadj_one, mul_one]
  have hX0_ge1 : (1 : ℝ) ≤ (1 / 8 : ℝ) * N ^ ((2:ℝ)/5) := by
    have : (8 : ℝ) ≤ N ^ ((2:ℝ)/5) := ht.hconst_le_N 8 (2 / 5) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hX0_le_N2 : (1 / 8 : ℝ) * N ^ ((2:ℝ)/5) ≤ ((K ^ 2) ^ 2 : ℕ) := by
    have h1 : N ^ ((2:ℝ)/5) ≤ N ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have h2 : N ^ (2 : ℕ) = (((K ^ 2) ^ 2 : ℕ) : ℝ) := by dsimp only [N]; push_cast; ring
    linarith [Real.rpow_nonneg hN_pos.le ((2:ℝ)/5)]
  have hpa_zero : ∀ n : ℕ, 2 ≤ n → (n : ℝ) < (1 / 8 : ℝ) * N ^ ((2:ℝ)/5) → h_pa n = 0 := fun n hn hlt => by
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
  have hsqf_zero : ∀ n : ℕ, 2 ≤ n → (n : ℝ) < (1 / 8 : ℝ) * N ^ ((2:ℝ)/5) → h_sqf n = 0 := fun n hn hlt => by
    have hlt_N : (n : ℝ) < N := by
      have : N ^ ((2:ℝ)/5) ≤ N := by simpa using Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num : (2:ℝ)/5 ≤ 1)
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
  have hblk_zero : ∀ n : ℕ, 2 ≤ n → (n : ℝ) < (1 / 8 : ℝ) * N ^ ((2:ℝ)/5) → h_blk n = 0 := fun n hn hlt => by
    change (h_sqf * h_pa) n = 0
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    have ⟨hmul, hne0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hp1 : 0 < p.1 := Nat.pos_of_ne_zero fun h0 => hne0 (by rw [← hmul, h0, zero_mul])
    have hp2 : 0 < p.2 := Nat.pos_of_ne_zero fun h0 => hne0 (by rw [← hmul, h0, mul_zero])
    by_cases h1 : p.1 = 1
    · have hp2_eq : p.2 = n := by rw [h1, one_mul] at hmul; exact hmul
      rw [hp2_eq, hpa_zero n hn hlt, mul_zero]
    · have hlt1 : (p.1 : ℝ) < (1 / 8 : ℝ) * N ^ ((2:ℝ)/5) :=
        lt_of_le_of_lt (by exact_mod_cast (Nat.le_mul_of_pos_right p.1 hp2 |>.trans_eq hmul)) hlt
      rw [hsqf_zero p.1 (by omega) hlt1, zero_mul]
  -- `L¹` bounds using `kp / L` and `N ^ (-(1:ℝ)/250)`
  have hkpL_small : 12 * (kp / L) ≤ (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
    have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
    have hL_log : (10 : ℝ) ^ 50 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4 ≤ L := by
      refine le_trans ?_ ht.hlog; unfold logThresholdBlk
      rw [show (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 / etaScaleBlk k ^ 4 =
        (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4 by rw [one_div, inv_pow, div_eq_mul_inv]]
      have hu : 1 ≤ (uCutBlk k) ^ 4 := one_le_pow₀ (uCutBlk_ge1 k)
      have hnn : 0 ≤ (1 / etaScaleBlk k) ^ 4 := pow_nonneg (div_nonneg zero_le_one (etaScaleBlk_pos k).le) 4
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (by nlinarith only [hu] : (10 : ℝ) ^ 50 ≤ (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4)
          (pow_nonneg (by linarith) 52)) hnn
    have he_ge : (2 : ℝ) ^ (k + 2) ≤ 1 / etaScaleBlk k := by
      unfold etaScaleBlk; rw [one_div, one_div, inv_inv]
      linarith [pow_pos (by norm_num : (0:ℝ) < 2) (k + 2)]
    rw [show 12 * (kp / L) = 12 * kp / L by ring,
      show (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) = (1000 * (2 : ℝ) ^ (k + 2))⁻¹ by rw [one_div (2 : ℝ), inv_pow]; ring,
      div_le_iff₀ hL_pos]
    calc 12 * kp = (1000 * (2 : ℝ) ^ (k + 2))⁻¹ * (12000 * kp * (2 : ℝ) ^ (k + 2)) := by field_simp; ring
      _ ≤ (1000 * (2 : ℝ) ^ (k + 2))⁻¹ * L := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hk2 : kp ≤ kp ^ 52 := le_self_pow₀ hkp1 (by norm_num)
          have he4 : (2 : ℝ) ^ (k + 2) ≤ (1 / etaScaleBlk k) ^ 4 :=
            he_ge.trans (le_self_pow₀ (by have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith) (by norm_num))
          calc 12000 * kp * (2 : ℝ) ^ (k + 2)
              ≤ (10 : ℝ) ^ 50 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4 := by gcongr; norm_num
            _ ≤ L := hL_log
  have hpow2_L1_bd : ∑' n : ℕ, |hPow2 R_sel n| / (n : ℝ) ^ ((1:ℝ)/4) ≤
      1 + (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
    have heq : (fun n : ℕ => |hPow2 R_sel n| / (n : ℝ) ^ ((1:ℝ)/4)) =
        fun n => hPow2 R_sel n / (n : ℝ) ^ ((1:ℝ)/4) := funext fun n => by rw [abs_of_nonneg (hpow2_p.2.1 n)]
    rw [heq]
    refine hpow2_p.2.2.2.2.1.trans ?_
    have hx1 : 2 * (R_sel.card : ℝ) * N ^ (-(1:ℝ)/2) ≤ 6 * (kp / L) := by
      calc _ ≤ 2 * (3 * kp * N ^ ((1:ℝ)/2) / L) * N ^ (-(1:ℝ)/2) := by gcongr
        _ = 6 * (kp / L) * (N ^ ((1:ℝ)/2) * N ^ (-(1:ℝ)/2)) := by ring
        _ = 6 * (kp / L) := by rw [← Real.rpow_add hN_pos]; norm_num
    have hx1_le1 : 6 * (kp / L) ≤ 1 := by
      have : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hpos : 0 ≤ kp / L := by positivity
      linarith
    exact (Real.exp_le_exp.mpr hx1).trans ((exp_le_one_add_two_mul (by positivity) hx1_le1).trans (by linarith))
  have hadj_small : 4000 * N ^ (-(1:ℝ)/250) ≤ (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
    have hbig : 4 * (10 : ℝ) ^ 6 * (2 : ℝ) ^ (k + 2) ≤ N ^ ((1:ℝ)/250) := by
      have h2p : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (k + 8) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc 4 * (10 : ℝ) ^ 6 * (2 : ℝ) ^ (k + 2)
          ≤ 10 ^ 50 * (2 : ℝ) ^ (k + 8) * 1 * 1 := by
            rw [mul_one, mul_one]; exact mul_le_mul (by norm_num) h2p (by positivity) (by positivity)
        _ ≤ 10 ^ 50 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hB1_ge1 (by positivity)) hk20_ge1 zero_le_one (by positivity)
        _ ≤ N ^ ((1:ℝ)/250) := ht.hN_1000.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num))
    rw [show -(1:ℝ)/250 = -((1:ℝ)/250) by ring, Real.rpow_neg hN_pos.le, ← div_eq_mul_inv,
      show (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) = (1000 * (2 : ℝ) ^ (k + 2))⁻¹ by rw [one_div (2 : ℝ), inv_pow]; ring,
      div_le_iff₀ (by positivity)]
    calc (4000 : ℝ) = (1000 * (2 : ℝ) ^ (k + 2))⁻¹ * (4 * (10 : ℝ) ^ 6 * (2 : ℝ) ^ (k + 2)) := by field_simp; ring
      _ ≤ (1000 * (2 : ℝ) ^ (k + 2))⁻¹ * N ^ ((1:ℝ)/250) := by gcongr
  have hpow2_L1_sum : Summable (fun n : ℕ => |hPow2 R_sel n| / (n : ℝ) ^ ((1:ℝ)/4)) := by
    have heq : (fun n : ℕ => |hPow2 R_sel n| / (n : ℝ) ^ ((1:ℝ)/4)) =
        fun n => hPow2 R_sel n / (n : ℝ) ^ ((1:ℝ)/4) := funext fun n => by rw [abs_of_nonneg (hpow2_p.2.1 n)]
    rw [heq]; exact hpow2_p.2.2.2.1
  have ⟨hpa_L1_sum, hpa_L1_bd'⟩ := conv_weighted_L1_le (by norm_num : (0:ℝ) ≤ 1/4) hpow2_L1_sum hadj_L1_sum
  have hpa_L1_bd : ∑' n : ℕ, |h_pa n| / (n : ℝ) ^ ((1:ℝ)/4) ≤ 1 + (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
    set u : ℝ := (1 / 2 : ℝ) ^ (k + 2)
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc _ ≤ (1 + (1 / 1000 : ℝ) * u) * (1 + (1 / 1000 : ℝ) * u) :=
          hpa_L1_bd'.trans (mul_le_mul hpow2_L1_bd (hadj_L1_bd.trans (by linarith)) (tsum_nonneg fun _ => by positivity) (by positivity))
      _ = 1 + (2 / 1000 : ℝ) * u + (1 / 1000000 : ℝ) * u * u := by ring
      _ ≤ 1 + (2 / 1000 : ℝ) * u + (1 / 1000000 : ℝ) * u * 1 := by gcongr
      _ ≤ 1 + (1 / 100 : ℝ) * u := by linarith
  have hsqf_L1_100 := hSqf_weighted_L1_le hm_ge2 (sgnBlk K) hbb.2.1 ω (σ := 1 / 4) (by norm_num)
  have ⟨hblk_L1_sum, _⟩ := conv_weighted_L1_le (by norm_num : (0:ℝ) ≤ 1/4) hsqf_L1_100.1 hpa_L1_sum
  have hsqf_L1_1 := hSqf_weighted_L1_le hm_ge2 (sgnBlk K) hbb.2.1 ω (σ := 1) (by norm_num)
  have ⟨hpa_L1_1_sum, hpa_L1_1_bd⟩ := single_pair_L1_le (σ := 1) (by norm_num) hpa_one hpa_L1_sum
  have ⟨_, hblk_L1_1_bd⟩ := conv_weighted_L1_le (by norm_num : (0:ℝ) ≤ 1) hsqf_L1_1.1 hpa_L1_1_sum
  have hblk_L1_one : ∑' n : ℕ, |h_blk n| / (n : ℝ) ^ (1 : ℝ) ≤ 1 + (1 / 2 : ℝ) ^ (k + 2) := by
    have hcard_plain : ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) ≤ 3 * N ^ ((1:ℝ)/2) := by
      refine hcard_ω_N.trans ?_
      rw [show 3 * kp * N ^ ((1:ℝ)/2) / L = 3 * (kp / L) * N ^ ((1:ℝ)/2) by ring]
      have : kp / L ≤ 1 := (div_le_one hL_pos).mpr ht.hkp_L
      nlinarith [show 0 ≤ N ^ ((1:ℝ)/2) by positivity]
    have hsqf1_bd : ∑' n : ℕ, |h_sqf n| / (n : ℝ) ^ (1 : ℝ) ≤ 1 + 6 * N ^ (-(1:ℝ)/2) := by
      refine hsqf_L1_1.2.trans ?_
      have hprod_exp : ∏ e : BlkIdx K, (1 + if ω e then (mBlk K e : ℝ) ^ (-(1:ℝ)) else 0) ≤
          Real.exp (∑ e : BlkIdx K, if ω e then (mBlk K e : ℝ) ^ (-(1:ℝ)) else 0) := by
        rw [Real.exp_sum]; gcongr with e _
        linarith [Real.add_one_le_exp (if ω e = true then (mBlk K e : ℝ) ^ (-(1:ℝ)) else 0)]
      refine hprod_exp.trans ?_
      have hsum_e : ∑ e : BlkIdx K, (if ω e then (mBlk K e : ℝ) ^ (-(1:ℝ)) else 0) ≤ 3 * N ^ (-(1:ℝ)/2) := by
        calc _ ≤ ∑ e : BlkIdx K, (if ω e then N ^ (-(1:ℝ)) else 0) := Finset.sum_le_sum fun e _ => by
              split_ifs
              · exact Real.rpow_le_rpow_of_nonpos hN_pos (hbb.1 e).1 (by norm_num)
              · exact le_rfl
          _ = ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) * N ^ (-(1:ℝ)) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (3 * N ^ ((1:ℝ)/2)) * N ^ (-(1:ℝ)) := mul_le_mul_of_nonneg_right hcard_plain (by positivity)
          _ = 3 * N ^ (-(1:ℝ)/2) := by rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
          _ ≤ 3 * N ^ (-(1:ℝ)/2) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)) (by norm_num)
      have h3_le1 : 3 * N ^ (-(1:ℝ)/2) ≤ 1 := by
        have : (3 : ℝ) ≤ N ^ ((1:ℝ)/2) := ht.hconst_le_N 3 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
        rw [show -(1:ℝ)/2 = -((1:ℝ)/2) by ring, Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_one (by positivity)]; exact this
      refine (Real.exp_le_exp.mpr hsum_e).trans ?_
      linarith [exp_le_one_add_two_mul (by positivity) h3_le1]
    have h6_small : 6 * N ^ (-(1:ℝ)/2) ≤ (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
      have hbig : 600 * (2 : ℝ) ^ (k + 2) ≤ N ^ ((1:ℝ)/2) := by
        have h2p : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (k + 8) := pow_le_pow_right₀ (by norm_num) (by omega)
        calc 600 * (2 : ℝ) ^ (k + 2)
            ≤ 10 ^ 50 * (2 : ℝ) ^ (k + 8) * 1 * 1 := by
              rw [mul_one, mul_one]; exact mul_le_mul (by norm_num) h2p (by positivity) (by positivity)
          _ ≤ 10 ^ 50 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hB1_ge1 (by positivity)) hk20_ge1 zero_le_one (by positivity)
          _ ≤ N ^ ((1:ℝ)/2) := ht.hN_1000.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num))
      rw [show -(1:ℝ)/2 = -((1:ℝ)/2) by ring, Real.rpow_neg hN_pos.le, ← div_eq_mul_inv,
        show (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) = (100 * (2 : ℝ) ^ (k + 2))⁻¹ by rw [one_div (2 : ℝ), inv_pow]; ring,
        div_le_iff₀ (by positivity)]
      calc (6 : ℝ) = (100 * (2 : ℝ) ^ (k + 2))⁻¹ * (600 * (2 : ℝ) ^ (k + 2)) := by field_simp; ring
        _ ≤ (100 * (2 : ℝ) ^ (k + 2))⁻¹ * N ^ ((1:ℝ)/2) := by gcongr
    set u : ℝ := (1 / 2 : ℝ) ^ (k + 2)
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc _ ≤ (1 + (1 / 100 : ℝ) * u) * (1 + (1 / 100 : ℝ) * u) :=
          hblk_L1_1_bd.trans (mul_le_mul (hsqf1_bd.trans (by linarith)) (hpa_L1_1_bd.trans hpa_L1_bd)
            (tsum_nonneg fun _ => by positivity) (by positivity))
      _ = 1 + (2 / 100 : ℝ) * u + (1 / 10000 : ℝ) * u * u := by ring
      _ ≤ 1 + (2 / 100 : ℝ) * u + (1 / 10000 : ℝ) * u * 1 := by gcongr
      _ ≤ 1 + u := by linarith
  -- `LSeries` and `AnalyticAt`
  have hblk_LS : ∀ s : ℂ, 1 / 4 < s.re →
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
    have hexp_eq : Complex.exp (L_blk s) = LSeries (fun n => (h_blk n : ℂ)) s := by
      rw [← hconv_blk, LSeries_convolution' h1.1 hpa_summ, hpa_eq,
        ← (hL_sqf_an s hs).2, ← (hL_pow2_an s hs).2.1, h3.2.1]
      dsimp only [L_blk]
      rw [Complex.exp_add, Complex.exp_add, Complex.exp_log (Complex.exp_ne_zero _)]; ring
    have han_blk : AnalyticAt ℂ (fun z => Complex.exp (L_blk z)) s := by
      have hloc : (fun z => Complex.exp (L_blk z)) =ᶠ[𝓝 s]
          fun z => Complex.exp (L_sqf z) * Complex.exp (L_pow2 z) * Complex.exp (L_adj z) :=
        Filter.Eventually.mono ((isOpen_lt (continuous_const (y := (1:ℝ)/4)) Complex.continuous_re).mem_nhds hs) fun z hz => by
          dsimp only [L_blk]; rw [Complex.exp_add, Complex.exp_add, Complex.exp_log (Complex.exp_ne_zero _)]
      exact (((hL_sqf_an s hs).1.cexp.mul (hL_pow2_an s hs).1.cexp).mul h3.2.2.1).congr hloc.symm
    exact ⟨by rw [← hconv_blk]; exact h1.1.convolution hpa_summ, hexp_eq.symm, han_blk⟩
  exact ⟨hpa_one, hX0_ge1, hpa_zero, hsqf_zero, hsqf_one, hblk_one, hblk_zero, hpa_L1_sum, hpa_L1_bd, hblk_L1_sum, hblk_L1_one, hblk_LS⟩

end Quarter
end