import Mathlib
import Conjectures.EdgePublic.TothJointBridgesEndPieces.LayeredNetwork
import Conjectures.EdgePublic.TothJointBridgesEndPieces.ExposureKernel
import Conjectures.EdgePublic.TothJointBridgesEndPieces.ExposureSchur
import Conjectures.EdgePublic.TothJointBridgesEndPieces.DiscreteHeat
import Conjectures.EdgePublic.TothJointBridgesEndPieces.NashDecay
import Conjectures.EdgePublic.TothJointBridgesEndPieces.ConfinedExit
import Conjectures.EdgePublic.TothJointBridgesEndPieces.SliceFlows
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TorusBootstrap
import Conjectures.EdgePublic.TothJointBridgesEndPieces.DelayedTail
import Conjectures.EdgePublic.TothJointBridgesEndPieces.FlipEntropy
import Conjectures.EdgePublic.TothJointBridgesEndPieces.SinglePathComp
import Conjectures.EdgePublic.TothJointBridgesEndPieces.SinglePathShort

/-!
# Section 16.3 Single-Path Delayed-Return Upper Bound & Finite-Torus `(D4)` Bound

Combines `SinglePathShort.single_path_short_hit_lower`, `SinglePathComp`, `DelayedTail`, and
`FlipEntropy.cfgProb_total_hit_gt_le` to prove `single_path_delay_upper` and `finite_torus_D4_bound`.
-/

namespace TothJBE

open scoped Matrix Classical

noncomputable section

/-! ## Section 3: Single-Path Delayed Upper Bound & Finite-Torus `(D4)` Bound -/

/-- Helper: dual-flow torus size bound `L^(-d/2) * sqrt(C_D * β^(-d/2) / q) ≤ sqrt(C_D) * β^(-2*d)`. -/
private lemma dual_lq_sqrt_le {d : ℕ} (hd3 : 3 ≤ d) {L : ℕ} {β q C_D : ℝ}
    (hβ1 : 1 ≤ β) (hq0 : 0 < q) (hq1 : q < 1) (hCD_pos : 0 < C_D)
    (hLq : β ^ (2 * d) / q ≤ (L : ℝ)) :
    (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C_D * β ^ (-(d : ℝ) / 2) / q) ≤
      Real.sqrt C_D * β ^ (-(2 * (d : ℝ))) := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    have : 0 < β ^ (2 * d) / q := div_pos (pow_pos hβpos _) hq0
    linarith only [hLq, this]
  have hLd_q : β ^ (4 * d) ≤ (L : ℝ) ^ d * q := by
    have hpow_q : (β ^ (2 * d) / q) ^ d ≤ (L : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hLq d
    have hq_le1 : q ^ (d - 1) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hmul_q : (β ^ (2 * d) / q) ^ d * q = (β ^ (2 * d)) ^ d / q ^ (d - 1) := by
      rw [div_pow, div_mul_eq_mul_div]
      have hqd : q ^ d = q ^ (d - 1) * q := by conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      rw [hqd, mul_div_mul_right _ _ hq0.ne']
    have hβ_pow : β ^ (4 * d) ≤ (β ^ (2 * d)) ^ d := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hβ1 (by nlinarith only [hd3])
    have hdiv_ge : (β ^ (2 * d)) ^ d ≤ (β ^ (2 * d)) ^ d / q ^ (d - 1) :=
      le_div_self (by positivity) (pow_pos hq0 _) hq_le1
    have hmul_L := mul_le_mul_of_nonneg_right hpow_q hq0.le
    rw [hmul_q] at hmul_L; linarith only [hβ_pow, hdiv_ge, hmul_L]
  have h1' : (L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q ≤ β ^ (-(2 * (d : ℝ))) := by
    have hsq : ((L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q) ^ 2 ≤ (β ^ (-(2 * (d : ℝ)))) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hq0.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hLpos.le,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hβpos.le]
      have he1' : (-(d : ℝ) / 2) * (2 : ℕ) = -(d : ℝ) := by push_cast; ring
      have he2' : (-(2 * (d : ℝ))) * (2 : ℕ) = -((4 * d : ℕ) : ℝ) := by push_cast; ring
      rw [he1', he2', Real.rpow_neg hLpos.le, Real.rpow_neg hβpos.le, Real.rpow_natCast,
        Real.rpow_natCast, div_eq_mul_inv, ← mul_inv, inv_eq_one_div, inv_eq_one_div,
        div_le_div_iff₀ (mul_pos (pow_pos hLpos d) hq0) (pow_pos hβpos (4 * d)), one_mul, one_mul]
      exact hLd_q
    have hnn1 : 0 ≤ (L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q := by positivity
    have hnn2 : 0 ≤ β ^ (-(2 * (d : ℝ))) := Real.rpow_nonneg hβpos.le _
    nlinarith only [hsq, hnn1, hnn2]
  have hsqrt_split : Real.sqrt (C_D * β ^ (-(d : ℝ) / 2) / q) =
      Real.sqrt C_D * Real.sqrt (β ^ (-(d : ℝ) / 2)) / Real.sqrt q := by
    rw [Real.sqrt_div (mul_nonneg hCD_pos.le (Real.rpow_nonneg hβpos.le _)), Real.sqrt_mul hCD_pos.le]
  have hβ_sqrt_le1 : Real.sqrt (β ^ (-(d : ℝ) / 2)) ≤ 1 := by
    have hle1 : β ^ (-(d : ℝ) / 2) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hdR] : -(d : ℝ) / 2 ≤ 0)).trans (by simp)
    have h1eq : (1 : ℝ) = Real.sqrt 1 := by simp
    rw [h1eq]; exact Real.sqrt_le_sqrt hle1
  rw [hsqrt_split]
  calc (L : ℝ) ^ (-(d : ℝ) / 2) * (Real.sqrt C_D * Real.sqrt (β ^ (-(d : ℝ) / 2)) / Real.sqrt q)
      = Real.sqrt C_D * Real.sqrt (β ^ (-(d : ℝ) / 2)) * ((L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q) := by ring
    _ ≤ Real.sqrt C_D * 1 * β ^ (-(2 * (d : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hβ_sqrt_le1 (Real.sqrt_nonneg _)) h1' (by positivity) (by positivity)
    _ = Real.sqrt C_D * β ^ (-(2 * (d : ℝ))) := by ring

/-- Helper: algebraic recombination `(1 - r) * (S0 - LA - LB)` with zero `isDefEq` unfolding. -/
private lemma lin_short_expand (r S0 LA LB : ℝ) :
    (1 - r) * (S0 - LA - LB) = S0 - r * S0 - (1 - r) * LA - (1 - r) * LB := by ring

/-- Single-path delayed-return upper bound on the finite layered torus:
for `1 ≤ n₀ ≤ β ^ (δ / 4)` with `δ = (d/2 - 1) / (4 * (d/2) * (m + 3))`,
`P(hit T₀ from a ∧ hitStep > n₀ * (S + 1)) ≤ C_tail * β ^ (-d/2) * n₀ ^ (1 - d/2)`. -/
theorem single_path_delay_upper {d : ℕ} (hd3 : 3 ≤ d) (m : ℕ) (hm1 : 1 ≤ m)
    (bt : BootToolkit d) {C₁ A₀_rw C_rw : ℝ}
    (hC₁ : 0 < C₁) (hA0rw : 1 ≤ A₀_rw) (hCrw : 0 < C_rw) :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N), 6 ∣ N →
        ∀ {β q : ℝ} (hβ1 : 1 ≤ β) (hq0 : 0 < q) (hq1 : q < 1),
        q ≤ β ^ (-(2 * (d : ℝ))) →
        max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ (2 * d)) ≤ (N : ℝ) →
        β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp →
        β ^ (2 * d) / q ≤ (L : ℝ) →
        (∀ (ω : SwCfg d L N bt.hd) (x₀ : Fin d → ℤ) {A : ℝ}, A₀_rw ≤ A →
          ∀ {R_lift : ℕ}, A + 2 ≤ (R_lift : ℝ) → (R_lift : ℝ) < (L : ℝ) / 2 →
          ∀ (s_start : Fin (numLayers d N)) {R : ℕ}, 2 ≤ R →
          ∀ x ∈ boxT x₀ A, ∀ y ∈ boxT x₀ A,
            extSegBox hL bt.hd hN β Finset.univ ω x₀ A s_start (2 * d * R) y x ≤
              C_rw * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)) →
        (∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
          F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
          cfgProb (L := L) (N := N) (hd := bt.hd) β q
            (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F.card) →
        (∀ (s : Fin (numLayers d N)) (x : Tor d L),
          cfgProb (L := L) (N := N) (hd := bt.hd) β q
            (fun ω => x ∈ blockedEAt hL bt.hd hN s ω) ≤ C₁ * β ^ (-(d : ℝ) / 2)) →
        (∀ (s : Fin (numLayers d N)) (T : Finset (Tor d L)), T.Nonempty → T.card ≤ 2 →
          returnRate hL bt.hd hN β q s T ≤ C₁ * β ^ (-(d : ℝ) / 2)) →
        ∀ (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty), T₀.card ≤ m →
        (cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
          dirichletT hL bt.hd hN β q ⟨0, numLayers_pos bt.hd hN⟩ T₀ ω
            ((mkKilledData hL bt.hd hN (lt_of_lt_of_le zero_lt_one hβ1) hq0 hq1
              ⟨0, numLayers_pos bt.hd hN⟩ T₀ hT₀ ω).f - etaT T₀)) ≤
          2 * C₁ * ((m : ℝ) ^ 2) * β ^ (-(d : ℝ) / 2)) →
        ∀ (n₀ : ℕ), 1 ≤ n₀ →
        let s : ℝ := (d : ℝ) / 2
        let δ : ℝ := (s - 1) / (4 * s * ((m : ℝ) + 3))
        (n₀ : ℝ) ≤ β ^ (δ / 4) →
        100 * (((n₀ ^ 2 : ℕ) : ℝ) * (max (max bt.A₀_all A₀_rw) bt.C_prop * β) + 1) ≤ (L : ℝ) →
        ∀ a ∈ T₀,
        let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos bt.hd hN⟩
        let P := softPins d L N ∪ testPins s₀ T₀
        cfgProb (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
          nextPinV hL bt.hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀ ∧
          n₀ * (numLayers d N + 1) < hitStep hL bt.hd hN P ω (Sum.inl (s₀, a))) ≤
        C_tail * β ^ (-s) * (n₀ : ℝ) ^ (1 - s) := by
  let hd := bt.hd
  let s : ℝ := (d : ℝ) / 2
  let δ : ℝ := (s - 1) / (4 * s * ((m : ℝ) + 3))
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hs_gt1 : 1 < s := by unfold s; linarith only [hdR]
  have hs_pos : 0 < s := by linarith only [hs_gt1]
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have hδ_le : δ ≤ 1 / 12 := by
    unfold δ
    have hm3 : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith only [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hs_gt1, hm3]
  let C_A : ℝ := max (max bt.A₀_all A₀_rw) bt.C_prop
  have hCA1 : 1 ≤ C_A := le_trans bt.hC_prop (le_max_right _ _)
  let C_D : ℝ := 2 * C₁ * ((m : ℝ) ^ 2)
  have hCD_pos : 0 < C_D := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    unfold C_D; positivity
  obtain ⟨C_e1, hCe1, he1⟩ := exists_C_exp_neg_rpow_le bt.hc_prop zero_lt_one (show 0 ≤ (d : ℝ) / 2 by positivity)
  obtain ⟨C_ex, hCex, hex⟩ := exists_C_exp_neg_rpow_le bt.hc_prop zero_lt_one (show 0 ≤ 4 * (d : ℝ) + 1 by positivity)
  obtain ⟨C_spe, hCspe, hspe⟩ := exists_C_exp_neg_rpow_le bt.fc.hc_sp bt.fc.hξ_sp (show 0 ≤ 2 * (d : ℝ) by positivity)
  let C_exit : ℝ := (3 * C_A) ^ d * C_ex
  let M_pt_c : ℝ := C_rw + C_exit
  let M_3_c : ℝ := C_rw * (3 : ℝ) ^ s + C_e1
  let C_cmp : ℝ := 12 * (d : ℝ) * C₁ * (bt.C_pt + C_rw) * (2 : ℝ) ^ s
  let C_err : ℝ := 1 + bt.fc.C_sp * C_A ^ d + bt.fc.C_sp * C_spe
  let C_tail : ℝ :=
    (m : ℝ) +
    (m : ℝ) ^ 2 * M_pt_c ^ 2 +
    8 * (d : ℝ) * (m : ℝ) * M_3_c ^ 2 +
    (m : ℝ) * C_rw * (s - 1)⁻¹ +
    (m : ℝ) * C_cmp +
    (3 * (m : ℝ) + 1) * C_exit +
    (10 * (m : ℝ) + 11) * C_err +
    Real.sqrt (12 * bt.fc.C_dual * C_D) +
    bt.fc.C_dual * Real.sqrt C_D
  have hCtail_pos : 0 < C_tail := by
    have h1 := bt.hC_pt; have h2 := bt.fc.hC_sp; have h3 := bt.fc.hC_dual
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hs1 : 0 < s - 1 := by linarith only [hs_gt1]
    unfold C_tail C_exit M_pt_c M_3_c C_cmp C_err; positivity
  refine ⟨C_tail, hCtail_pos, ?_⟩
  intro L N _ hL hN hN6 β q hβ1 hq0 hq1 hq_le hN_ge hp_le hLq hRwNash hBoot_all hBlk1 hRet2
    T₀ hT₀ hTm hD_le n₀ hn₀ s' δ' hn₀_le hLA_n1 a ha s₀ P
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ) := (le_max_left _ _).trans hN_ge
  have hN_huge : (d : ℝ) * (L : ℝ) ^ d * β * β ^ (2 * d) ≤ (N : ℝ) := (le_max_right _ _).trans hN_ge
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn₀_ge1 : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
  let n₁ : ℕ := n₀ ^ 2
  have hn₁_ge1 : 1 ≤ n₁ := by dsimp only [n₁]; nlinarith only [hn₀]
  have hn₀_le_n₁ : n₀ ≤ n₁ := by dsimp only [n₁]; nlinarith only [hn₀]
  have hn₁_cast : (n₁ : ℝ) = (n₀ : ℝ) ^ 2 := by dsimp only [n₁]; push_cast; rfl
  have hn₁_le : (n₁ : ℝ) ≤ β ^ (δ / 2) := by
    rw [hn₁_cast]
    calc (n₀ : ℝ) ^ 2 ≤ (β ^ (δ / 4)) ^ 2 := pow_le_pow_left₀ hn₀_pos.le hn₀_le 2
      _ = β ^ (δ / 2) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hβpos.le]; congr 1; push_cast; ring
  have hn₁_le_β : (n₁ : ℝ) ≤ β := hn₁_le.trans (by
    calc β ^ (δ / 2) ≤ β ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hδ_le])
      _ = β := Real.rpow_one β)
  -- Target scale `base := β ^ (-s) * n₀ ^ (1 - s)`:
  set base : ℝ := β ^ (-s) * (n₀ : ℝ) ^ (1 - s)
  have hbase_pos : 0 < base := by positivity
  -- Key domination inequalities against `base`:
  have hβ2d_le_base : β ^ (-(2 * (d : ℝ))) ≤ base := by
    have hn0_pow : (n₀ : ℝ) ^ (1 - s) ≥ β ^ ((1 - s) * (δ / 4)) := by
      have h1 : (β ^ (δ / 4)) ^ (1 - s) ≤ (n₀ : ℝ) ^ (1 - s) :=
        (Real.rpow_le_rpow_iff_of_neg (Real.rpow_pos_of_pos hβpos _) hn₀_pos (by linarith only [hs_gt1])).mpr hn₀_le
      rw [← Real.rpow_mul hβpos.le, mul_comm (δ / 4)] at h1; exact h1
    have hmul : β ^ (-s + (1 - s) * (δ / 4)) ≤ base := by
      rw [Real.rpow_add hβpos]; exact mul_le_mul_of_nonneg_left hn0_pow (Real.rpow_nonneg hβpos.le _)
    have hexp : -(2 * (d : ℝ)) ≤ -s + (1 - s) * (δ / 4) := by
      unfold s; nlinarith only [hdR, hδ_pos, hδ_le]
    exact (Real.rpow_le_rpow_of_exponent_le hβ1 hexp).trans hmul
  have hβ_1_2d_le_base : β ^ (1 - 2 * (d : ℝ)) ≤ base := by
    have hn0_pow : β ^ ((1 - s) * (δ / 4)) ≤ (n₀ : ℝ) ^ (1 - s) := by
      have h1 : (β ^ (δ / 4)) ^ (1 - s) ≤ (n₀ : ℝ) ^ (1 - s) :=
        (Real.rpow_le_rpow_iff_of_neg (Real.rpow_pos_of_pos hβpos _) hn₀_pos (by linarith only [hs_gt1])).mpr hn₀_le
      rw [← Real.rpow_mul hβpos.le, mul_comm (δ / 4)] at h1; exact h1
    have hmul : β ^ (-s + (1 - s) * (δ / 4)) ≤ base := by
      rw [Real.rpow_add hβpos]; exact mul_le_mul_of_nonneg_left hn0_pow (Real.rpow_nonneg hβpos.le _)
    have hexp : 1 - 2 * (d : ℝ) ≤ -s + (1 - s) * (δ / 4) := by
      unfold s; nlinarith only [hdR, hδ_pos, hδ_le]
    exact (Real.rpow_le_rpow_of_exponent_le hβ1 hexp).trans hmul
  have hn0_pow_dom : ∀ k : ℕ, k ≤ 4 → (n₀ : ℝ) ^ k * β ^ (1 - 2 * s) ≤ base := by
    intro k hk
    have hkR : (k : ℝ) ≤ 4 := by exact_mod_cast hk
    have hpow_le : (n₀ : ℝ) ^ (k : ℝ) * (n₀ : ℝ) ^ (s - 1) ≤ β ^ (s - 1) := by
      rw [← Real.rpow_add hn₀_pos]
      calc (n₀ : ℝ) ^ ((k : ℝ) + (s - 1))
          ≤ (β ^ (δ / 4)) ^ ((k : ℝ) + (s - 1)) :=
            Real.rpow_le_rpow hn₀_pos.le hn₀_le (by linarith only [hs_gt1, show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k])
        _ = β ^ ((δ / 4) * ((k : ℝ) + (s - 1))) := by rw [← Real.rpow_mul hβpos.le]
        _ ≤ β ^ (s - 1) := by
            apply Real.rpow_le_rpow_of_exponent_le hβ1
            have hks : (k : ℝ) + (s - 1) ≤ 3 * s + 1 := by linarith only [hkR, hs_gt1]
            have hks' : (k : ℝ) + (s - 1) ≤ 4 * s := by unfold s at *; linarith only [hkR, hdR]
            unfold δ
            have hden : (0 : ℝ) < 4 * s * ((m : ℝ) + 3) := by positivity
            have hm3 : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith only [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
            calc (s - 1) / (4 * s * ((m : ℝ) + 3)) / 4 * ((k : ℝ) + (s - 1))
                ≤ (s - 1) / (4 * s * ((m : ℝ) + 3)) / 4 * (4 * s) :=
                  mul_le_mul_of_nonneg_left hks' (by positivity)
              _ = (s - 1) / (4 * ((m : ℝ) + 3)) := by field_simp
              _ ≤ s - 1 := div_le_self (by linarith only [hs_gt1]) (by linarith only [hm3])
    have hsplit : (n₀ : ℝ) ^ k * β ^ (1 - 2 * s) =
        ((n₀ : ℝ) ^ (k : ℝ) * (n₀ : ℝ) ^ (s - 1) * β ^ (1 - s)) * base := by
      unfold base
      rw [Real.rpow_natCast]
      have h1 : (n₀ : ℝ) ^ (s - 1) * (n₀ : ℝ) ^ (1 - s) = 1 := by
        rw [← Real.rpow_add hn₀_pos, show s - 1 + (1 - s) = 0 by ring, Real.rpow_zero]
      have h2 : β ^ (1 - s) * β ^ (-s) = β ^ (1 - 2 * s) := by
        rw [← Real.rpow_add hβpos]; congr 1; ring
      calc (n₀ : ℝ) ^ k * β ^ (1 - 2 * s)
          = (n₀ : ℝ) ^ k * 1 * (β ^ (1 - s) * β ^ (-s)) := by rw [mul_one, h2]
        _ = (n₀ : ℝ) ^ k * ((n₀ : ℝ) ^ (s - 1) * (n₀ : ℝ) ^ (1 - s)) * (β ^ (1 - s) * β ^ (-s)) := by rw [h1]
        _ = ((n₀ : ℝ) ^ k * (n₀ : ℝ) ^ (s - 1) * β ^ (1 - s)) * (β ^ (-s) * (n₀ : ℝ) ^ (1 - s)) := by ring
    rw [hsplit]
    have hfac1 : (n₀ : ℝ) ^ (k : ℝ) * (n₀ : ℝ) ^ (s - 1) * β ^ (1 - s) ≤ 1 := by
      calc (n₀ : ℝ) ^ (k : ℝ) * (n₀ : ℝ) ^ (s - 1) * β ^ (1 - s)
          ≤ β ^ (s - 1) * β ^ (1 - s) := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hβpos.le _)
        _ = 1 := by rw [← Real.rpow_add hβpos, show s - 1 + (1 - s) = 0 by ring, Real.rpow_zero]
    nlinarith only [hfac1, hbase_pos]
  -- Define `A_{n₁}`, `exit_{n₁}`, `p`, and bound all error pieces cleanly!
  let A_n1 : ℝ := (n₁ : ℝ) * (C_A * β)
  let exit_n1 : ℝ := (n₁ : ℝ) * ((2 * Nat.floor A_n1 + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β)
  let p : ℝ := β ^ (-(9 : ℝ) / 10)
  have hexit_n1_le : exit_n1 ≤ C_exit * β ^ (-(2 * (d : ℝ))) := by
    have hAn1_nn : 0 ≤ A_n1 := by unfold A_n1; positivity
    have hfl : ((2 * Nat.floor A_n1 + 1 : ℕ) : ℝ) ≤ 3 * C_A * β ^ 2 := by
      have h1 : (Nat.floor A_n1 : ℝ) ≤ A_n1 := Nat.floor_le hAn1_nn
      have h2 : A_n1 ≤ C_A * β ^ 2 := by
        unfold A_n1
        have h := mul_le_mul_of_nonneg_right hn₁_le_β (show 0 ≤ C_A * β by positivity)
        nlinarith only [h]
      have h3 : (1 : ℝ) ≤ C_A * β ^ 2 := by nlinarith only [hCA1, hβ1]
      push_cast; linarith only [h1, h2, h3]
    have hpow : ((2 * Nat.floor A_n1 + 1 : ℕ) : ℝ) ^ d ≤ (3 * C_A) ^ d * β ^ (2 * (d : ℝ)) := by
      calc ((2 * Nat.floor A_n1 + 1 : ℕ) : ℝ) ^ d ≤ (3 * C_A * β ^ 2) ^ d :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hfl d
        _ = (3 * C_A) ^ d * (β ^ 2) ^ d := mul_pow _ _ _
        _ = (3 * C_A) ^ d * β ^ (2 * (d : ℝ)) := by
            rw [← pow_mul, ← Real.rpow_natCast β (2 * d)]; congr 2; push_cast; ring
    have hex' : Real.exp (-bt.c_prop * β) ≤ C_ex * β ^ (-(4 * (d : ℝ) + 1)) := by
      have h := hex β hβ1; simpa [Real.rpow_one, neg_mul] using h
    have hβcomb : β * β ^ (2 * (d : ℝ)) * β ^ (-(4 * (d : ℝ) + 1)) = β ^ (-(2 * (d : ℝ))) := by
      rw [show β * β ^ (2 * (d : ℝ)) = β ^ (1 : ℝ) * β ^ (2 * (d : ℝ)) by rw [Real.rpow_one],
        ← Real.rpow_add hβpos, ← Real.rpow_add hβpos]; congr 1; ring
    calc exit_n1 ≤ β * ((3 * C_A) ^ d * β ^ (2 * (d : ℝ))) * (C_ex * β ^ (-(4 * (d : ℝ) + 1))) :=
          mul_le_mul (mul_le_mul hn₁_le_β hpow (by positivity) hβpos.le) hex'
            (Real.exp_pos _).le (by positivity)
      _ = C_exit * (β * β ^ (2 * (d : ℝ)) * β ^ (-(4 * (d : ℝ) + 1))) := by unfold C_exit; ring
      _ = C_exit * β ^ (-(2 * (d : ℝ))) := by rw [hβcomb]
  have hn1_exit_le : (n₁ : ℝ) * exit_n1 ≤ C_exit * base := by
    calc (n₁ : ℝ) * exit_n1 ≤ β * (C_exit * β ^ (-(2 * (d : ℝ)))) :=
          mul_le_mul hn₁_le_β hexit_n1_le (by unfold exit_n1; positivity) hβpos.le
      _ = C_exit * (β ^ (1 : ℝ) * β ^ (-(2 * (d : ℝ)))) := by rw [Real.rpow_one]; ring
      _ = C_exit * β ^ (1 - 2 * (d : ℝ)) := by rw [← Real.rpow_add hβpos, ← sub_eq_add_neg]
      _ ≤ C_exit * base := mul_le_mul_of_nonneg_left hβ_1_2d_le_base (by unfold C_exit; positivity)
  have hexit_le_base : exit_n1 ≤ C_exit * base :=
    hexit_n1_le.trans (mul_le_mul_of_nonneg_left hβ2d_le_base (by unfold C_exit; positivity))
  have herr_n1_le : (n₁ : ℝ) * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
      bt.fc.C_sp * A_n1 ^ d * p ^ (2 * d) +
      bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_n1 ^ bt.fc.ξ_sp)) ≤ C_err * base := by
    have h1' : (n₁ : ℝ) * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ)) ≤ 1 * base := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hdiv : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) ≤ β ^ (-(2 * (d : ℝ))) := by
        rw [div_le_iff₀ hNpos, Real.rpow_neg hβpos.le,
          show (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
          mul_comm ((β ^ (2 * d))⁻¹), ← div_eq_mul_inv, le_div_iff₀ (pow_pos hβpos (2 * d))]
        exact hN_huge
      calc (n₁ : ℝ) * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ))
          ≤ β * β ^ (-(2 * (d : ℝ))) := mul_le_mul hn₁_le_β hdiv (by positivity) hβpos.le
        _ = β ^ (1 - 2 * (d : ℝ)) := by
            rw [show β * β ^ (-(2 * (d : ℝ))) = β ^ (1 : ℝ) * β ^ (-(2 * (d : ℝ))) by rw [Real.rpow_one],
              ← Real.rpow_add hβpos, ← sub_eq_add_neg]
        _ ≤ 1 * base := by rw [one_mul]; exact hβ_1_2d_le_base
    have h2' : (n₁ : ℝ) * (bt.fc.C_sp * A_n1 ^ d * p ^ (2 * d)) ≤ bt.fc.C_sp * C_A ^ d * base := by
      have hA_pow : A_n1 ^ d = C_A ^ d * (n₁ : ℝ) ^ d * β ^ (d : ℝ) := by
        unfold A_n1; rw [mul_pow, mul_pow, Real.rpow_natCast]; ring
      have hp2d : p ^ (2 * d) = β ^ (-9 * (d : ℝ) / 5) := by
        unfold p; rw [← Real.rpow_natCast _ (2 * d), ← Real.rpow_mul hβpos.le]; congr 1; push_cast; ring
      have hn1_d1 : (n₁ : ℝ) * (n₁ : ℝ) ^ d ≤ β ^ (((d : ℝ) + 1) * (δ / 2)) := by
        rw [← pow_succ']
        calc (n₁ : ℝ) ^ (d + 1) ≤ (β ^ (δ / 2)) ^ (d + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hn₁_le _
          _ = β ^ (((d : ℝ) + 1) * (δ / 2)) := by
              rw [← Real.rpow_natCast _ (d + 1), ← Real.rpow_mul hβpos.le]; congr 1; push_cast; ring
      have hn0_pow : β ^ ((1 - s) * (δ / 4)) ≤ (n₀ : ℝ) ^ (1 - s) := by
        have h1 : (β ^ (δ / 4)) ^ (1 - s) ≤ (n₀ : ℝ) ^ (1 - s) :=
          (Real.rpow_le_rpow_iff_of_neg (Real.rpow_pos_of_pos hβpos _) hn₀_pos (by linarith only [hs_gt1])).mpr hn₀_le
        rw [← Real.rpow_mul hβpos.le, mul_comm (δ / 4)] at h1; exact h1
      have hβ_exp : β ^ (((d : ℝ) + 1) * (δ / 2)) * (β ^ (d : ℝ) * β ^ (-9 * (d : ℝ) / 5)) ≤ base := by
        rw [← Real.rpow_add hβpos, ← Real.rpow_add hβpos]
        have hle_exp : ((d : ℝ) + 1) * (δ / 2) + ((d : ℝ) + -9 * (d : ℝ) / 5) ≤ -s + (1 - s) * (δ / 4) := by
          unfold s; nlinarith only [hdR, hδ_pos, hδ_le]
        calc β ^ (((d : ℝ) + 1) * (δ / 2) + ((d : ℝ) + -9 * (d : ℝ) / 5))
            ≤ β ^ (-s + (1 - s) * (δ / 4)) := Real.rpow_le_rpow_of_exponent_le hβ1 hle_exp
          _ = β ^ (-s) * β ^ ((1 - s) * (δ / 4)) := Real.rpow_add hβpos _ _
          _ ≤ base := mul_le_mul_of_nonneg_left hn0_pow (Real.rpow_nonneg hβpos.le _)
      rw [hA_pow, hp2d]
      calc (n₁ : ℝ) * (bt.fc.C_sp * (C_A ^ d * (n₁ : ℝ) ^ d * β ^ (d : ℝ)) * β ^ (-9 * (d : ℝ) / 5))
          = bt.fc.C_sp * C_A ^ d * (((n₁ : ℝ) * (n₁ : ℝ) ^ d) * (β ^ (d : ℝ) * β ^ (-9 * (d : ℝ) / 5))) := by ring
        _ ≤ bt.fc.C_sp * C_A ^ d * (β ^ (((d : ℝ) + 1) * (δ / 2)) * (β ^ (d : ℝ) * β ^ (-9 * (d : ℝ) / 5))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn1_d1 (by positivity))
              (by have := bt.fc.hC_sp.le; positivity)
        _ ≤ bt.fc.C_sp * C_A ^ d * base :=
            mul_le_mul_of_nonneg_left hβ_exp (by have := bt.fc.hC_sp.le; positivity)
    have h3' : (n₁ : ℝ) * (bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_n1 ^ bt.fc.ξ_sp)) ≤
        bt.fc.C_sp * C_spe * base := by
      have hAn1_ge : β ≤ A_n1 := by
        have h1 : β ≤ C_A * β := le_mul_of_one_le_left hβpos.le hCA1
        exact h1.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn₁_ge1))
      have hexp_mono : Real.exp (-bt.fc.c_sp * A_n1 ^ bt.fc.ξ_sp) ≤
          Real.exp (-bt.fc.c_sp * β ^ bt.fc.ξ_sp) := by
        apply Real.exp_le_exp.mpr
        have hpow := Real.rpow_le_rpow hβpos.le hAn1_ge bt.fc.hξ_sp.le
        nlinarith only [hpow, bt.fc.hc_sp]
      have hsp := hspe β hβ1
      calc (n₁ : ℝ) * (bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_n1 ^ bt.fc.ξ_sp))
          ≤ β * (bt.fc.C_sp * (C_spe * β ^ (-(2 * (d : ℝ))))) :=
            mul_le_mul hn₁_le_β (mul_le_mul_of_nonneg_left (hexp_mono.trans hsp) bt.fc.hC_sp.le)
              (by have := bt.fc.hC_sp.le; positivity) hβpos.le
        _ = bt.fc.C_sp * C_spe * (β ^ (1 : ℝ) * β ^ (-(2 * (d : ℝ)))) := by rw [Real.rpow_one]; ring
        _ = bt.fc.C_sp * C_spe * β ^ (1 - 2 * (d : ℝ)) := by rw [← Real.rpow_add hβpos, ← sub_eq_add_neg]
        _ ≤ bt.fc.C_sp * C_spe * base := mul_le_mul_of_nonneg_left hβ_1_2d_le_base
              (by have := bt.fc.hC_sp.le; positivity)
    unfold C_err; linarith only [h1', h2', h3']
  have herr_n1_single : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
      bt.fc.C_sp * A_n1 ^ d * p ^ (2 * d) +
      bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_n1 ^ bt.fc.ξ_sp) ≤ C_err * base := by
    have hnn : 0 ≤ (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A_n1 ^ d * p ^ (2 * d) +
        bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_n1 ^ bt.fc.ξ_sp) := by
      have := bt.fc.hC_sp.le; unfold A_n1 p; positivity
    exact (le_mul_of_one_le_left hnn (by exact_mod_cast hn₁_ge1)).trans herr_n1_le
  -- Step A: Upper bound on `P(hit T₀ from a)` via `single_return_eq_cfgExp_ip_Uf` + `ip_Uext_f_le_sum_Kext_pow`:
  have hHit_upper : cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀) ≤
      (∑ j ∈ Finset.Icc 1 n₁, ∑ y ∈ T₀,
        cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((Kext hL hd hN β s₀ T₀ ω) ^ j) y a)) +
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ipT (((Kext hL hd hN β s₀ T₀ ω) ^ n₁) *ᵥ etaT {a})
          ((mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀)) := by
    rw [single_return_eq_cfgExp_ip_Uf hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ha]
    refine (cfgExp_mono hβpos hN hq0.le hq1.le (fun ω =>
      ip_Uext_f_le_sum_Kext_pow hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω a n₁ hn₁_ge1)).trans ?_
    rw [cfgExp_add]
    have hsum_exp : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ∑ j ∈ Finset.Icc 1 n₁, ∑ y ∈ T₀, ((Kext hL hd hN β s₀ T₀ ω) ^ j) y a) =
        ∑ j ∈ Finset.Icc 1 n₁, ∑ y ∈ T₀,
          cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((Kext hL hd hN β s₀ T₀ ω) ^ j) y a) := by
      unfold cfgExp; simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
      exact Finset.sum_comm
    rw [hsum_exp]
  -- Step B: Split `∑_{j=1}^{n₁}` into `j ≤ n₀` (matched by `single_path_short_hit_lower`!) and `n₀ < j ≤ n₁` (RW tail):
  have hCmp_all : ∀ j ∈ Finset.Icc 1 n₁, ∀ y ∈ T₀,
      ((rwPeriodMat (L := L) hd hN β ^ j) y a ≤ C_rw * ((j : ℝ) * β) ^ (-s) + exit_n1) ∧
      (cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ((Kext hL hd hN β s₀ T₀ ω) ^ j) y a) - ((rwPeriodMat (L := L) hd hN β) ^ j) y a ≤
        C_cmp * (n₁ : ℝ) * β ^ (1 - 2 * s) + 2 * exit_n1 +
        10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
          bt.fc.C_sp * A_n1 ^ d * p ^ (2 * d) +
          bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_n1 ^ bt.fc.ξ_sp))) := by
    intro j hj y hy
    have h := cfgExp_Kext_pow_sub_rwPeriodMat_le_any bt hL hN hN6 hβ1 hq0 hq1 hN_big hp_le
      hC₁ hA0rw hCrw hRwNash hBoot_all hBlk1 hRet2 T₀ ha hy n₁ j
      (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 hLA_n1
    have hneg_s : -(d : ℝ) / 2 = -s := by unfold s; ring
    have h12s : 1 - (d : ℝ) = 1 - 2 * s := by unfold s; ring
    refine ⟨by simpa [hneg_s, exit_n1, A_n1, C_A] using h.1, ?_⟩
    have hsub_le : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ((Kext hL hd hN β s₀ T₀ ω) ^ j) y a) - ((rwPeriodMat (L := L) hd hN β) ^ j) y a ≤
        cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          |((Kext hL hd hN β s₀ T₀ ω) ^ j) y a - ((rwPeriodMat (L := L) hd hN β) ^ j) y a|) := by
      have hconst : cfgExp (L := L) (N := N) (hd := hd) β q (fun _ => ((rwPeriodMat (L := L) hd hN β) ^ j) y a) =
          ((rwPeriodMat (L := L) hd hN β) ^ j) y a := by
        unfold cfgExp; rw [← Finset.sum_mul, sum_cfgMass β q, one_mul]
      have hsub_eq : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          ((Kext hL hd hN β s₀ T₀ ω) ^ j) y a) - ((rwPeriodMat (L := L) hd hN β) ^ j) y a =
          cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            ((Kext hL hd hN β s₀ T₀ ω) ^ j) y a - ((rwPeriodMat (L := L) hd hN β) ^ j) y a) := by
        conv_lhs => rw [← hconst]
        unfold cfgExp; rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro ω _; ring
      rw [hsub_eq]
      exact cfgExp_mono hβpos hN hq0.le hq1.le (fun ω => le_abs_self _)
    refine hsub_le.trans ?_
    simpa [C_cmp, s, h12s, exit_n1, A_n1, C_A, p] using h.2
  -- Step C: Bound `delayed_return_tail_bound` at `n₁ = n₀^2`:
  have hDel_tail : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      ipT (((Kext hL hd hN β s₀ T₀ ω) ^ n₁) *ᵥ etaT {a})
        ((mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀)) ≤
      (Real.sqrt (12 * bt.fc.C_dual * C_D) + C_exit + 11 * C_err + bt.fc.C_dual * Real.sqrt C_D) * base := by
    have hLA_dt : 100 * ((n₁ : ℝ) * (max bt.A₀_all bt.C_prop * β) + 1) ≤ (L : ℝ) := by
      have hmax : max bt.A₀_all bt.C_prop ≤ C_A :=
        max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)
      have hmul : (n₁ : ℝ) * (max bt.A₀_all bt.C_prop * β) ≤ (n₁ : ℝ) * (C_A * β) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmax hβpos.le) (Nat.cast_nonneg _)
      linarith only [hLA_n1, hmul]
    have hdt := delayed_return_tail_bound bt hL hN hN6 hβ1 hq0 hq1 hN_big hp_le hCD_pos
      hBoot_all T₀ hT₀ ha hD_le n₁ hn₁_ge1 hLA_dt
    dsimp only at hdt
    have hpow_n1 : (n₁ : ℝ) ^ ((2 - (d : ℝ)) / 4) = (n₀ : ℝ) ^ (1 - s) := by
      rw [hn₁_cast, ← Real.rpow_natCast (n₀ : ℝ) 2, ← Real.rpow_mul hn₀_pos.le]
      congr 1; unfold s; push_cast; ring
    have hneg_s : -(d : ℝ) / 2 = -s := by unfold s; ring
    have hmain_dt : Real.sqrt (12 * bt.fc.C_dual * C_D) * (n₁ : ℝ) ^ ((2 - (d : ℝ)) / 4) * β ^ (-(d : ℝ) / 2) =
        Real.sqrt (12 * bt.fc.C_dual * C_D) * base := by
      rw [hpow_n1, hneg_s]; unfold base; ring
    -- Compare `A_dt ≤ A_n1`:
    let A_dt : ℝ := (n₁ : ℝ) * (max bt.A₀_all bt.C_prop * β)
    have hAdt_le : A_dt ≤ A_n1 := by
      have hmax : max bt.A₀_all bt.C_prop ≤ C_A :=
        max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmax hβpos.le) (Nat.cast_nonneg _)
    have hexit_dt : (n₁ : ℝ) * ((2 * Nat.floor A_dt + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β) ≤
        C_exit * base := by
      have hfl : Nat.floor A_dt ≤ Nat.floor A_n1 := Nat.floor_mono hAdt_le
      have h1 : (n₁ : ℝ) * ((2 * Nat.floor A_dt + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β) ≤ exit_n1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show 2 * Nat.floor A_dt + 1 ≤ 2 * Nat.floor A_n1 + 1 by omega)) d)
          (Nat.cast_nonneg _)) (Real.exp_pos _).le
      exact h1.trans hexit_le_base
    have herr_dt : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A_dt ^ d * p ^ (2 * d) +
        bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_dt ^ bt.fc.ξ_sp) ≤ C_err * base := by
      have hAdt_nn : 0 ≤ A_dt := by
        have : 1 ≤ max bt.A₀_all bt.C_prop := le_trans bt.hC_prop (le_max_right _ _)
        unfold A_dt; positivity
      have hAdt_ge_β : β ≤ A_dt := by
        have h1 : 1 ≤ max bt.A₀_all bt.C_prop := le_trans bt.hC_prop (le_max_right _ _)
        have h2 : β ≤ max bt.A₀_all bt.C_prop * β := le_mul_of_one_le_left hβpos.le h1
        exact h2.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn₁_ge1))
      have hAdt_pow : A_dt ^ d ≤ A_n1 ^ d := pow_le_pow_left₀ hAdt_nn hAdt_le d
      have ht2_le : bt.fc.C_sp * A_dt ^ d * p ^ (2 * d) ≤ bt.fc.C_sp * A_n1 ^ d * p ^ (2 * d) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAdt_pow bt.fc.hC_sp.le) (show 0 ≤ p ^ (2 * d) by unfold p; positivity)
      have hexp_mono : Real.exp (-bt.fc.c_sp * A_dt ^ bt.fc.ξ_sp) ≤ Real.exp (-bt.fc.c_sp * β ^ bt.fc.ξ_sp) := by
        apply Real.exp_le_exp.mpr
        have hpow := Real.rpow_le_rpow hβpos.le hAdt_ge_β bt.fc.hξ_sp.le
        nlinarith only [hpow, bt.fc.hc_sp]
      have ht3_le : bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_dt ^ bt.fc.ξ_sp) ≤ bt.fc.C_sp * C_spe * base := by
        calc bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_dt ^ bt.fc.ξ_sp)
            ≤ bt.fc.C_sp * (C_spe * β ^ (-(2 * (d : ℝ)))) :=
              mul_le_mul_of_nonneg_left (hexp_mono.trans (hspe β hβ1)) bt.fc.hC_sp.le
          _ = bt.fc.C_sp * C_spe * β ^ (-(2 * (d : ℝ))) := by ring
          _ ≤ bt.fc.C_sp * C_spe * base := mul_le_mul_of_nonneg_left hβ2d_le_base (by have := bt.fc.hC_sp.le; positivity)
      have hN_term : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) ≤ 1 * base := by
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hdiv : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) ≤ β ^ (-(2 * (d : ℝ))) := by
          rw [div_le_iff₀ hNpos, Real.rpow_neg hβpos.le,
            show (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
            mul_comm ((β ^ (2 * d))⁻¹), ← div_eq_mul_inv, le_div_iff₀ (pow_pos hβpos (2 * d))]
          exact hN_huge
        rw [one_mul]; exact hdiv.trans hβ2d_le_base
      have h2_term : bt.fc.C_sp * A_n1 ^ d * p ^ (2 * d) ≤ bt.fc.C_sp * C_A ^ d * base := by
        have hA_pow : A_n1 ^ d = C_A ^ d * (n₁ : ℝ) ^ d * β ^ (d : ℝ) := by
          unfold A_n1; rw [mul_pow, mul_pow, Real.rpow_natCast]; ring
        have hp2d : p ^ (2 * d) = β ^ (-9 * (d : ℝ) / 5) := by
          unfold p; rw [← Real.rpow_natCast _ (2 * d), ← Real.rpow_mul hβpos.le]; congr 1; push_cast; ring
        have hn1_d : (n₁ : ℝ) ^ d ≤ β ^ ((d : ℝ) * (δ / 2)) := by
          calc (n₁ : ℝ) ^ d ≤ (β ^ (δ / 2)) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hn₁_le _
            _ = β ^ ((d : ℝ) * (δ / 2)) := by rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hβpos.le]; congr 1; ring
        have hn0_pow : β ^ ((1 - s) * (δ / 4)) ≤ (n₀ : ℝ) ^ (1 - s) := by
          have h1 : (β ^ (δ / 4)) ^ (1 - s) ≤ (n₀ : ℝ) ^ (1 - s) :=
            (Real.rpow_le_rpow_iff_of_neg (Real.rpow_pos_of_pos hβpos _) hn₀_pos (by linarith only [hs_gt1])).mpr hn₀_le
          rw [← Real.rpow_mul hβpos.le, mul_comm (δ / 4)] at h1; exact h1
        have hβ_exp : β ^ ((d : ℝ) * (δ / 2)) * (β ^ (d : ℝ) * β ^ (-9 * (d : ℝ) / 5)) ≤ base := by
          rw [← Real.rpow_add hβpos, ← Real.rpow_add hβpos]
          have hle_exp : (d : ℝ) * (δ / 2) + ((d : ℝ) + -9 * (d : ℝ) / 5) ≤ -s + (1 - s) * (δ / 4) := by
            unfold s; nlinarith only [hdR, hδ_pos, hδ_le]
          calc β ^ ((d : ℝ) * (δ / 2) + ((d : ℝ) + -9 * (d : ℝ) / 5))
              ≤ β ^ (-s + (1 - s) * (δ / 4)) := Real.rpow_le_rpow_of_exponent_le hβ1 hle_exp
            _ = β ^ (-s) * β ^ ((1 - s) * (δ / 4)) := Real.rpow_add hβpos _ _
            _ ≤ base := mul_le_mul_of_nonneg_left hn0_pow (Real.rpow_nonneg hβpos.le _)
        rw [hA_pow, hp2d]
        calc bt.fc.C_sp * (C_A ^ d * (n₁ : ℝ) ^ d * β ^ (d : ℝ)) * β ^ (-9 * (d : ℝ) / 5)
            = bt.fc.C_sp * C_A ^ d * ((n₁ : ℝ) ^ d * (β ^ (d : ℝ) * β ^ (-9 * (d : ℝ) / 5))) := by ring
          _ ≤ bt.fc.C_sp * C_A ^ d * (β ^ ((d : ℝ) * (δ / 2)) * (β ^ (d : ℝ) * β ^ (-9 * (d : ℝ) / 5))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn1_d (by positivity))
                (by have := bt.fc.hC_sp.le; positivity)
          _ ≤ bt.fc.C_sp * C_A ^ d * base :=
              mul_le_mul_of_nonneg_left hβ_exp (by have := bt.fc.hC_sp.le; positivity)
      unfold C_err; linarith only [hN_term, ht2_le, h2_term, ht3_le]
    have hLq_dt : bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C_D * β ^ (-(d : ℝ) / 2) / q) ≤
        bt.fc.C_dual * Real.sqrt C_D * base := by
      rw [mul_assoc]
      calc bt.fc.C_dual * ((L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C_D * β ^ (-(d : ℝ) / 2) / q))
          ≤ bt.fc.C_dual * (Real.sqrt C_D * β ^ (-(2 * (d : ℝ)))) :=
            mul_le_mul_of_nonneg_left (dual_lq_sqrt_le hd3 hβ1 hq0 hq1 hCD_pos hLq) bt.fc.hC_dual.le
        _ = bt.fc.C_dual * Real.sqrt C_D * β ^ (-(2 * (d : ℝ))) := by ring
        _ ≤ bt.fc.C_dual * Real.sqrt C_D * base :=
            mul_le_mul_of_nonneg_left hβ2d_le_base (by have := bt.fc.hC_dual.le; positivity)
    dsimp only [A_dt, C_D, p] at hdt hmain_dt hexit_dt herr_dt hLq_dt ⊢
    linarith only [hdt, hmain_dt, hexit_dt, herr_dt, hLq_dt]
  -- Step D: Lower bound on short returns `hitStep ≤ n₀ * (S + 1)` via `single_path_short_hit_lower`:
  have hMpt_all : ∀ j ∈ Finset.Icc 1 n₀, ∀ u v : Tor d L,
      ((rwPeriodMat (L := L) hd hN β) ^ j) u v ≤ M_pt_c * β ^ (-s) := by
    intro j hj u v
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hjn := (Finset.mem_Icc.mp hj).2
    have hjN2 : 2 ≤ j * N := by
      obtain ⟨k6, hk6⟩ := hN6; have hN6' : 6 ≤ N := by omega
      nlinarith only [hj1, hN6']
    rw [rwPeriodMat_pow_eq_rwSegMat hL]
    have hA1_prop : bt.C_prop * β ≤ C_A * β := mul_le_mul_of_nonneg_right (le_max_right _ _) hβpos.le
    have hA_rw : A₀_rw ≤ A_n1 := by
      have h1 : A₀_rw ≤ C_A := (le_max_right _ _).trans (le_max_left _ _)
      have h2 : C_A ≤ C_A * β := le_mul_of_one_le_right (by linarith only [hCA1]) hβ1
      exact h1.trans (h2.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn₁_ge1)))
    have hA1 : 1 ≤ A_n1 := hA0rw.trans hA_rw
    have hbd := rwSegMat_entry_le_of_long hL hd hN hβpos hq0.le hq1.le hA_rw hA1 hCrw hLA_n1
      hRwNash s₀ (R := j * N) (k := 2 * d * (j * N)) hjN2 le_rfl
      (fun x₀ => by
        simpa [A_n1, exit_n1, C_A] using
          (bt.hExitMulti hL hN hβ1 hq0.le hq1.le Finset.univ x₀ hA1_prop s₀ n₁
            (Nat.mul_le_mul_right N (hjn.trans hn₀_le_n₁))).1) u v
    have hratio : ((j * N : ℕ) : ℝ) * β / (N : ℝ) = (j : ℝ) * β := by
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      push_cast; field_simp
    have hneg_s : -(d : ℝ) / 2 = -s := by unfold s; ring
    have hjβ : ((j : ℝ) * β) ^ (-s) ≤ β ^ (-s) := by
      have h1 : β ≤ (j : ℝ) * β := le_mul_of_one_le_left hβpos.le (by exact_mod_cast hj1)
      exact (Real.rpow_le_rpow_iff_of_neg (by positivity) hβpos (by linarith only [hs_pos])).mpr h1
    have hex_eq : (n₁ : ℝ) * (2 * (Nat.floor A_n1 : ℝ) + 1) ^ d * Real.exp (-(bt.c_prop * β)) = exit_n1 := by
      unfold exit_n1; push_cast; rw [neg_mul]
    have hex_β : exit_n1 ≤ C_exit * β ^ (-s) :=
      hexit_n1_le.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hβ1 (by unfold s; linarith only [hdR])) (by unfold C_exit; positivity))
    rw [hratio, hneg_s, hex_eq] at hbd
    unfold M_pt_c
    have h1 := mul_le_mul_of_nonneg_left hjβ hCrw.le
    linarith only [hbd, h1, hex_β]
  have hM3_all : ∀ (s' : Fin (numLayers d N)) {k : ℕ}, 2 * d * (N / 3) ≤ k →
      ∀ u v : Tor d L, rwSegMat (L := L) hd β s' k u v ≤ M_3_c * β ^ (-s) := by
    intro s' k hk u v
    have hR2 : 2 ≤ N / 3 := by obtain ⟨k6, hk6⟩ := hN6; omega
    have hR_le : N / 3 ≤ N := Nat.div_le_self N 3
    have hA1_prop : bt.C_prop * β ≤ A_n1 := by
      have h1 : bt.C_prop * β ≤ C_A * β := mul_le_mul_of_nonneg_right (le_max_right _ _) hβpos.le
      exact h1.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn₁_ge1))
    have hA_rw : A₀_rw ≤ A_n1 := by
      have h1 : A₀_rw ≤ C_A := (le_max_right _ _).trans (le_max_left _ _)
      have h2 : C_A ≤ C_A * β := le_mul_of_one_le_right (by linarith only [hCA1]) hβ1
      exact h1.trans (h2.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn₁_ge1)))
    have hbd := rwSegMat_entry_le_of_long hL hd hN hβpos hq0.le hq1.le hA_rw (hA0rw.trans hA_rw) hCrw hLA_n1
      hRwNash s' hR2 hk (fun x₀ => (bt.hExitOne hL hN hβ1 hq0.le hq1.le Finset.univ x₀ hA1_prop s' hR_le).1) u v
    have hratio : ((N / 3 : ℕ) : ℝ) * β / (N : ℝ) = β / 3 := by
      obtain ⟨k6, hk6⟩ := hN6
      have h3 : 3 * (N / 3) = N := by omega
      have hcast : 3 * ((N / 3 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast h3
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp; linarith only [hcast]
    have hneg_s : -(d : ℝ) / 2 = -s := by unfold s; ring
    have hdiv3 : (β / 3) ^ (-s) = (3 : ℝ) ^ s * β ^ (-s) := by
      rw [Real.div_rpow hβpos.le (by norm_num : (0 : ℝ) ≤ 3),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm]
    have he1' : Real.exp (-bt.c_prop * β) ≤ C_e1 * β ^ (-s) := by
      have h := he1 β hβ1; simpa [Real.rpow_one, s] using h
    rw [hratio, hneg_s, hdiv3] at hbd
    have hassoc : C_rw * ((3 : ℝ) ^ s * β ^ (-s)) = C_rw * (3 : ℝ) ^ s * β ^ (-s) := by ring
    unfold M_3_c; linarith only [hbd, he1', hassoc]
  have hnq_le1 : (n₀ : ℝ) * q ≤ 1 := by
    have hn0_le_β : (n₀ : ℝ) ≤ β := (by exact_mod_cast hn₀_le_n₁ : (n₀ : ℝ) ≤ (n₁ : ℝ)).trans hn₁_le_β
    calc (n₀ : ℝ) * q ≤ β * β ^ (-(2 * (d : ℝ))) := mul_le_mul hn0_le_β hq_le hq0.le hβpos.le
      _ = β ^ (1 - 2 * (d : ℝ)) := by
          rw [show β * β ^ (-(2 * (d : ℝ))) = β ^ (1 : ℝ) * β ^ (-(2 * (d : ℝ))) by rw [Real.rpow_one],
            ← Real.rpow_add hβpos, ← sub_eq_add_neg]
      _ ≤ 1 := (Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hdR] : 1 - 2 * (d : ℝ) ≤ 0)).trans (by simp)
  have hShort := single_path_short_hit_lower hL hd3 hN hN6 hβpos hq0.le hq1.le
    (by unfold M_pt_c C_exit; positivity) (by unfold M_3_c; positivity)
    T₀ ha n₀ hnq_le1 hMpt_all hM3_all
  -- Step E: Combine `P(hit ∧ > n₀*(S+1)) = P(hit) - P(hit ∧ ≤ n₀*(S+1))`!
  have hP_split : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀ ∧
      n₀ * (numLayers d N + 1) < hitStep hL hd hN P ω (Sum.inl (s₀, a))) =
    cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀) -
    cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀ ∧
      hitStep hL hd hN P ω (Sum.inl (s₀, a)) ≤ n₀ * (numLayers d N + 1)) := by
    unfold cfgProb; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro ω _
    by_cases h1 : nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀
    · by_cases h2 : hitStep hL hd hN P ω (Sum.inl (s₀, a)) ≤ n₀ * (numLayers d N + 1)
      · simp [h1, h2, not_lt.mpr h2]
      · simp [h1, h2, lt_of_not_ge h2]
    · simp [h1]
  rw [hP_split]
  -- Split `∑_{j=1}^{n₁}` into `∑_{j=1}^{n₀}` and `∑_{j=n₀+1}^{n₁}`:
  have hIcc_split : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.Icc 1 n₁, f j =
      (∑ j ∈ Finset.Icc 1 n₀, f j) + ∑ j ∈ Finset.Icc (n₀ + 1) n₁, f j := by
    intro f
    have hunion : Finset.Icc 1 n₁ = Finset.Icc 1 n₀ ∪ Finset.Icc (n₀ + 1) n₁ := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 n₀) (Finset.Icc (n₀ + 1) n₁) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
  -- Bound each of the 6 residual sums by a constant multiple of `base`:
  have hTcardR : (T₀.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hTm
  -- (1) `n₀ * q * ∑_{j=1}^{n₀} ∑_{y∈T₀} (rw^j) y a ≤ m * base`:
  have hRes1 : (n₀ : ℝ) * q * (∑ j ∈ Finset.Icc 1 n₀, ∑ y ∈ T₀, ((rwPeriodMat (L := L) hd hN β) ^ j) y a) ≤
      (m : ℝ) * base := by
    have hsum_le : ∑ j ∈ Finset.Icc 1 n₀, ∑ y ∈ T₀, ((rwPeriodMat (L := L) hd hN β) ^ j) y a ≤ (n₀ : ℝ) * (m : ℝ) := by
      calc _ ≤ ∑ _j ∈ Finset.Icc 1 n₀, ∑ _y ∈ T₀, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro j _; apply Finset.sum_le_sum; intro y _
            rw [rwPeriodMat_pow_eq_rwSegMat hL]
            have hds := rwSegMat_doubly_stoch hL hd hN hβpos ⟨0, numLayers_pos hd hN⟩ (2 * d * (j * N))
            have h1 := Finset.single_le_sum (fun z _ => hds.1 z a) (Finset.mem_univ y)
            rw [hds.2.2 a] at h1; exact h1
        _ = (n₀ : ℝ) * (T₀.card : ℝ) := by
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
            rw [show n₀ + 1 - 1 = n₀ by omega]
        _ ≤ (n₀ : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hTcardR (Nat.cast_nonneg _)
    calc _ ≤ (n₀ : ℝ) * q * ((n₀ : ℝ) * (m : ℝ)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (m : ℝ) * ((n₁ : ℝ) * q) := by rw [hn₁_cast]; ring
      _ ≤ (m : ℝ) * (β * β ^ (-(2 * (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hn₁_le_β hq_le hq0.le hβpos.le) (Nat.cast_nonneg _)
      _ = (m : ℝ) * β ^ (1 - 2 * (d : ℝ)) := by
          rw [show β * β ^ (-(2 * (d : ℝ))) = β ^ (1 : ℝ) * β ^ (-(2 * (d : ℝ))) by rw [Real.rpow_one],
            ← Real.rpow_add hβpos, ← sub_eq_add_neg]
      _ ≤ (m : ℝ) * base := mul_le_mul_of_nonneg_left hβ_1_2d_le_base (Nat.cast_nonneg _)
  -- (2) `LossA ≤ m^2 * M_pt_c^2 * base`:
  have hRes2 : (1 - (n₀ : ℝ) * q) * ((T₀.card : ℝ) ^ 2 * (n₀ : ℝ) ^ 2 * (M_pt_c * β ^ (-s)) ^ 2) ≤
      (m : ℝ) ^ 2 * M_pt_c ^ 2 * base := by
    have h1q : 1 - (n₀ : ℝ) * q ≤ 1 := by nlinarith only [hn₀_pos, hq0]
    have hβ_pow : (β ^ (-s)) ^ 2 ≤ β ^ (1 - 2 * s) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hβpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hβ1 (by push_cast; linarith only [hs_pos])
    have hdom2 := hn0_pow_dom 2 (by omega)
    calc (1 - (n₀ : ℝ) * q) * ((T₀.card : ℝ) ^ 2 * (n₀ : ℝ) ^ 2 * (M_pt_c * β ^ (-s)) ^ 2)
        ≤ 1 * ((m : ℝ) ^ 2 * (n₀ : ℝ) ^ 2 * (M_pt_c ^ 2 * β ^ (1 - 2 * s))) := by
          apply mul_le_mul h1q _ (by positivity) zero_le_one
          rw [mul_pow]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hTcardR 2) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hβ_pow (sq_nonneg _)) (by positivity) (by positivity)
      _ = (m : ℝ) ^ 2 * M_pt_c ^ 2 * ((n₀ : ℝ) ^ 2 * β ^ (1 - 2 * s)) := by ring
      _ ≤ (m : ℝ) ^ 2 * M_pt_c ^ 2 * base := mul_le_mul_of_nonneg_left hdom2 (by positivity)
  -- (3) `LossB ≤ 8 * d * m * M_3_c^2 * base`:
  have hRes3 : (1 - (n₀ : ℝ) * q) * (8 * (d : ℝ) * (T₀.card : ℝ) * (n₀ : ℝ) ^ 3 * β * (M_3_c * β ^ (-s)) ^ 2) ≤
      8 * (d : ℝ) * (m : ℝ) * M_3_c ^ 2 * base := by
    have h1q : 1 - (n₀ : ℝ) * q ≤ 1 := by nlinarith only [hn₀_pos, hq0]
    have hβ_pow : β * (β ^ (-s)) ^ 2 = β ^ (1 - 2 * s) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hβpos.le,
        show β * β ^ (-s * (2 : ℕ)) = β ^ (1 : ℝ) * β ^ (-s * (2 : ℕ)) by rw [Real.rpow_one],
        ← Real.rpow_add hβpos]; congr 1; push_cast; ring
    have hdom3 := hn0_pow_dom 3 (by omega)
    calc _ ≤ 1 * (8 * (d : ℝ) * (m : ℝ) * (n₀ : ℝ) ^ 3 * β * (M_3_c * β ^ (-s)) ^ 2) := by
          apply mul_le_mul h1q _ (by positivity) zero_le_one
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTcardR (by positivity)) (by positivity))
            hβpos.le) (sq_nonneg _)
      _ = 8 * (d : ℝ) * (m : ℝ) * M_3_c ^ 2 * ((n₀ : ℝ) ^ 3 * (β * (β ^ (-s)) ^ 2)) := by rw [mul_pow]; ring
      _ = 8 * (d : ℝ) * (m : ℝ) * M_3_c ^ 2 * ((n₀ : ℝ) ^ 3 * β ^ (1 - 2 * s)) := by rw [hβ_pow]
      _ ≤ 8 * (d : ℝ) * (m : ℝ) * M_3_c ^ 2 * base := mul_le_mul_of_nonneg_left hdom3 (by positivity)
  -- (4) RW tail `∑_{j=n₀+1}^{n₁} ∑_{y∈T₀} (rw^j) y a ≤ (m * C_rw * (s - 1)⁻¹ + m * C_exit) * base`:
  have hRes4 : ∑ j ∈ Finset.Icc (n₀ + 1) n₁, ∑ y ∈ T₀, ((rwPeriodMat (L := L) hd hN β) ^ j) y a ≤
      ((m : ℝ) * C_rw * (s - 1)⁻¹ + (m : ℝ) * C_exit) * base := by
    have hterm : ∀ j ∈ Finset.Icc (n₀ + 1) n₁,
        ∑ y ∈ T₀, ((rwPeriodMat (L := L) hd hN β) ^ j) y a ≤
          (m : ℝ) * (C_rw * β ^ (-s) * (j : ℝ) ^ (-s) + exit_n1) := by
      intro j hj
      have hj1 : j ∈ Finset.Icc 1 n₁ := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩
      calc ∑ y ∈ T₀, ((rwPeriodMat (L := L) hd hN β) ^ j) y a
          ≤ ∑ _y ∈ T₀, (C_rw * ((j : ℝ) * β) ^ (-s) + exit_n1) :=
            Finset.sum_le_sum (fun y hy => (hCmp_all j hj1 y hy).1)
        _ = (T₀.card : ℝ) * (C_rw * β ^ (-s) * (j : ℝ) ^ (-s) + exit_n1) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            rw [Real.mul_rpow (Nat.cast_nonneg j) hβpos.le]; ring
        _ ≤ (m : ℝ) * (C_rw * β ^ (-s) * (j : ℝ) ^ (-s) + exit_n1) :=
            mul_le_mul_of_nonneg_right hTcardR (by unfold exit_n1; positivity)
    calc ∑ j ∈ Finset.Icc (n₀ + 1) n₁, ∑ y ∈ T₀, ((rwPeriodMat (L := L) hd hN β) ^ j) y a
        ≤ ∑ j ∈ Finset.Icc (n₀ + 1) n₁, (m : ℝ) * (C_rw * β ^ (-s) * (j : ℝ) ^ (-s) + exit_n1) :=
          Finset.sum_le_sum hterm
      _ = (m : ℝ) * C_rw * β ^ (-s) * (∑ j ∈ Finset.Icc (n₀ + 1) n₁, (j : ℝ) ^ (-s)) +
            (m : ℝ) * (((Finset.Icc (n₀ + 1) n₁).card : ℝ) * exit_n1) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ (m : ℝ) * C_rw * β ^ (-s) * ((s - 1)⁻¹ * (n₀ : ℝ) ^ (1 - s)) + (m : ℝ) * ((n₁ : ℝ) * exit_n1) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left (sum_rpow_neg_tail_le hs_gt1 n₀ n₁ hn₀) (by positivity))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (by exact_mod_cast (show (Finset.Icc (n₀ + 1) n₁).card ≤ n₁ by simp))
              (by unfold exit_n1; positivity)) (Nat.cast_nonneg _))
      _ ≤ (m : ℝ) * C_rw * (s - 1)⁻¹ * base + (m : ℝ) * (C_exit * base) := by
          have hrew : (m : ℝ) * C_rw * β ^ (-s) * ((s - 1)⁻¹ * (n₀ : ℝ) ^ (1 - s)) =
              (m : ℝ) * C_rw * (s - 1)⁻¹ * base := by unfold base; ring
          rw [hrew]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hn1_exit_le (Nat.cast_nonneg _))
      _ = ((m : ℝ) * C_rw * (s - 1)⁻¹ + (m : ℝ) * C_exit) * base := by ring
  -- (5) Comparison error `∑_{j=1}^{n₁} ∑_{y∈T₀} (E[(K^j) y a] - (rw^j) y a) ≤ (m*C_cmp + 2*m*C_exit + 10*m*C_err) * base`:
  have hRes5 : ∑ j ∈ Finset.Icc 1 n₁, ∑ y ∈ T₀,
      (cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((Kext hL hd hN β s₀ T₀ ω) ^ j) y a) -
       ((rwPeriodMat (L := L) hd hN β) ^ j) y a) ≤
      ((m : ℝ) * C_cmp + 2 * (m : ℝ) * C_exit + 10 * (m : ℝ) * C_err) * base := by
    let err_term := (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A_n1 ^ d * p ^ (2 * d) +
        bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_n1 ^ bt.fc.ξ_sp)
    have h1 : ∑ j ∈ Finset.Icc 1 n₁, ∑ y ∈ T₀,
        (cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((Kext hL hd hN β s₀ T₀ ω) ^ j) y a) -
         ((rwPeriodMat (L := L) hd hN β) ^ j) y a) ≤
        (n₁ : ℝ) * (T₀.card : ℝ) * (C_cmp * (n₁ : ℝ) * β ^ (1 - 2 * s) + 2 * exit_n1 + 10 * err_term) := by
      calc _ ≤ ∑ _j ∈ Finset.Icc 1 n₁, ∑ _y ∈ T₀,
              (C_cmp * (n₁ : ℝ) * β ^ (1 - 2 * s) + 2 * exit_n1 + 10 * err_term) :=
            Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun y hy => (hCmp_all j hj y hy).2))
        _ = (n₁ : ℝ) * (T₀.card : ℝ) * (C_cmp * (n₁ : ℝ) * β ^ (1 - 2 * s) + 2 * exit_n1 + 10 * err_term) := by
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            rw [show n₁ + 1 - 1 = n₁ by omega]; ring
    have hnn_rhs : 0 ≤ C_cmp * (n₁ : ℝ) * β ^ (1 - 2 * s) + 2 * exit_n1 + 10 * err_term := by
      have := bt.hC_pt.le; have := bt.fc.hC_sp.le
      unfold C_cmp exit_n1 err_term A_n1 p; positivity
    have h2 : (n₁ : ℝ) * (T₀.card : ℝ) * (C_cmp * (n₁ : ℝ) * β ^ (1 - 2 * s) + 2 * exit_n1 + 10 * err_term) ≤
        (m : ℝ) * (C_cmp * ((n₀ : ℝ) ^ 4 * β ^ (1 - 2 * s)) + 2 * ((n₁ : ℝ) * exit_n1) + 10 * ((n₁ : ℝ) * err_term)) := by
      have hT := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTcardR (Nat.cast_nonneg n₁)) hnn_rhs
      have heq : (n₁ : ℝ) * (m : ℝ) * (C_cmp * (n₁ : ℝ) * β ^ (1 - 2 * s) + 2 * exit_n1 + 10 * err_term) =
          (m : ℝ) * (C_cmp * ((n₀ : ℝ) ^ 4 * β ^ (1 - 2 * s)) + 2 * ((n₁ : ℝ) * exit_n1) + 10 * ((n₁ : ℝ) * err_term)) := by
        rw [hn₁_cast]; ring
      linarith only [hT, heq]
    have hdom4 := hn0_pow_dom 4 le_rfl
    have h3 : C_cmp * ((n₀ : ℝ) ^ 4 * β ^ (1 - 2 * s)) + 2 * ((n₁ : ℝ) * exit_n1) + 10 * ((n₁ : ℝ) * err_term) ≤
        (C_cmp + 2 * C_exit + 10 * C_err) * base := by
      have ha' : C_cmp * ((n₀ : ℝ) ^ 4 * β ^ (1 - 2 * s)) ≤ C_cmp * base :=
        mul_le_mul_of_nonneg_left hdom4 (by have := bt.hC_pt.le; unfold C_cmp; positivity)
      linarith only [ha', hn1_exit_le, herr_n1_le]
    have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg m)
    linarith only [h1, h2, h4]
  -- Assemble all pieces!
  have hdiff_id : (∑ j ∈ Finset.Icc 1 n₁, ∑ y ∈ T₀,
        cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((Kext hL hd hN β s₀ T₀ ω) ^ j) y a)) =
      (∑ j ∈ Finset.Icc 1 n₀, ∑ y ∈ T₀, ((rwPeriodMat (L := L) hd hN β) ^ j) y a) +
      (∑ j ∈ Finset.Icc (n₀ + 1) n₁, ∑ y ∈ T₀, ((rwPeriodMat (L := L) hd hN β) ^ j) y a) +
      (∑ j ∈ Finset.Icc 1 n₁, ∑ y ∈ T₀,
        (cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((Kext hL hd hN β s₀ T₀ ω) ^ j) y a) -
         ((rwPeriodMat (L := L) hd hN β) ^ j) y a)) := by
    rw [← hIcc_split (fun j => ∑ y ∈ T₀, ((rwPeriodMat (L := L) hd hN β) ^ j) y a)]
    simp_rw [Finset.sum_sub_distrib]
    exact (add_sub_cancel _ _).symm
  have hShort_exp := lin_short_expand ((n₀ : ℝ) * q)
    (∑ j ∈ Finset.Icc 1 n₀, ∑ y ∈ T₀, ((rwPeriodMat (L := L) hd hN β) ^ j) y a)
    ((T₀.card : ℝ) ^ 2 * (n₀ : ℝ) ^ 2 * (M_pt_c * β ^ (-s)) ^ 2)
    (8 * (d : ℝ) * (T₀.card : ℝ) * (n₀ : ℝ) ^ 3 * β * (M_3_c * β ^ (-s)) ^ 2)
  unfold C_tail
  linarith only [hHit_upper, hShort, hShort_exp, hdiff_id, hDel_tail, hRes1, hRes2, hRes3, hRes4, hRes5]

/-- Finite-torus multi-path entropy tail `(D4)`:
combines `FlipEntropy.cfgProb_total_hit_gt_le` with `single_path_delay_upper` and `hEq18`. -/
theorem finite_torus_D4_bound {d : ℕ} (hd3 : 3 ≤ d) (m : ℕ) (hm1 : 1 ≤ m)
    (bt : BootToolkit d) {C₁ A₀_rw C_rw : ℝ}
    (hC₁ : 0 < C₁) (hA0rw : 1 ≤ A₀_rw) (hCrw : 0 < C_rw) :
    ∃ C_D4 : ℝ, 0 < C_D4 ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N), 6 ∣ N →
        ∀ {β q : ℝ} (hβ1 : 1 ≤ β) (hq0 : 0 < q) (hq1 : q < 1),
        q ≤ β ^ (-(2 * (d : ℝ))) →
        max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ (2 * d)) ≤ (N : ℝ) →
        β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp →
        β ^ (2 * d) / q ≤ (L : ℝ) →
        (∀ (ω : SwCfg d L N bt.hd) (x₀ : Fin d → ℤ) {A : ℝ}, A₀_rw ≤ A →
          ∀ {R_lift : ℕ}, A + 2 ≤ (R_lift : ℝ) → (R_lift : ℝ) < (L : ℝ) / 2 →
          ∀ (s_start : Fin (numLayers d N)) {R : ℕ}, 2 ≤ R →
          ∀ x ∈ boxT x₀ A, ∀ y ∈ boxT x₀ A,
            extSegBox hL bt.hd hN β Finset.univ ω x₀ A s_start (2 * d * R) y x ≤
              C_rw * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)) →
        (∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
          F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
          cfgProb (L := L) (N := N) (hd := bt.hd) β q
            (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F.card) →
        (∀ (s : Fin (numLayers d N)) (x : Tor d L),
          cfgProb (L := L) (N := N) (hd := bt.hd) β q
            (fun ω => x ∈ blockedEAt hL bt.hd hN s ω) ≤ C₁ * β ^ (-(d : ℝ) / 2)) →
        (∀ (s : Fin (numLayers d N)) (T : Finset (Tor d L)), T.Nonempty → T.card ≤ 2 →
          returnRate hL bt.hd hN β q s T ≤ C₁ * β ^ (-(d : ℝ) / 2)) →
        ∀ (T₀ A₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty), T₀.card ≤ m → A₀ ⊆ T₀ → A₀.Nonempty →
        (cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
          ipT (Uext hL bt.hd hN β q ⟨0, numLayers_pos bt.hd hN⟩ T₀ ω *ᵥ etaT T₀)
            (mkKilledData hL bt.hd hN (lt_of_lt_of_le zero_lt_one hβ1) hq0 hq1
              ⟨0, numLayers_pos bt.hd hN⟩ T₀ hT₀ ω).f) / (T₀.card : ℝ) +
         cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
          dirichletT hL bt.hd hN β q ⟨0, numLayers_pos bt.hd hN⟩ T₀ ω
            ((mkKilledData hL bt.hd hN (lt_of_lt_of_le zero_lt_one hβ1) hq0 hq1
              ⟨0, numLayers_pos bt.hd hN⟩ T₀ hT₀ ω).f - etaT T₀)) / (2 * (T₀.card : ℝ)) ≤
          C₁ * (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2)) →
        ∀ (N_ent : ℕ), m ≤ N_ent →
        let s : ℝ := (d : ℝ) / 2
        let δ : ℝ := (s - 1) / (4 * s * ((m : ℝ) + 3))
        (N_ent : ℝ) ≤ β ^ (δ / 4) →
        100 * (((N_ent ^ 2 : ℕ) : ℝ) * (max (max bt.A₀_all A₀_rw) bt.C_prop * β) + 1) ≤ (L : ℝ) →
        let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos bt.hd hN⟩
        let P := softPins d L N ∪ testPins s₀ T₀
        cfgProb (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
          (∀ a ∈ A₀, nextPinV hL bt.hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀) ∧
          N_ent * (numLayers d N + 1) < ∑ a ∈ A₀, hitStep hL bt.hd hN P ω (Sum.inl (s₀, a))) ≤
        C_D4 * β ^ (-((A₀.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s) := by
  let hd := bt.hd
  let s : ℝ := (d : ℝ) / 2
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hs_gt1 : 1 < s := by unfold s; linarith only [hdR]
  obtain ⟨C_tail, hCtail, hTail⟩ := single_path_delay_upper hd3 m hm1 bt hC₁ hA0rw hCrw
  let M_fac : ℝ := max 1 (C₁ * ((m : ℝ) ^ 2) + C_tail * (2 * (m : ℝ)) ^ (s - 1))
  have hM1 : 1 ≤ M_fac := le_max_left _ _
  refine ⟨M_fac ^ m, by positivity, ?_⟩
  intro L N _ hL hN hN6 β q hβ1 hq0 hq1 hq_le hN_ge hp_le hLq hRwNash hBoot_all hBlk1 hRet2
    T₀ A₀ hT₀ hTm hAT hAne hEq18 N_ent hNm s' δ' hN_le hLA_N s₀ P
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hN1 : 1 ≤ N_ent := hm1.trans hNm
  have hNpos : (0 : ℝ) < (N_ent : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNge1 : (1 : ℝ) ≤ (N_ent : ℝ) := by exact_mod_cast hN1
  let c : ℝ := (N_ent : ℝ) ^ (s - 1)
  have hc1 : 1 ≤ c := Real.one_le_rpow hNge1 (by linarith only [hs_gt1])
  have hc_inv : c⁻¹ = (N_ent : ℝ) ^ (1 - s) := by
    unfold c; rw [← Real.rpow_neg hNpos.le]; congr 1; ring
  have hAcard_pos : 0 < A₀.card := hAne.card_pos
  have hAcard_le : A₀.card ≤ m := (Finset.card_le_card hAT).trans hTm
  set n₀ : ℕ := N_ent / A₀.card
  have hn₀_ge1 : 1 ≤ n₀ := Nat.div_pos (hAcard_le.trans hNm) hAcard_pos
  have hn₀_le_N : n₀ ≤ N_ent := Nat.div_le_self N_ent A₀.card
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  -- `N_ent < A₀.card * (n₀ + 1) ≤ 2 * m * n₀`:
  have hN_le_2mn : (N_ent : ℝ) ≤ 2 * (m : ℝ) * (n₀ : ℝ) := by
    have hlt : N_ent < A₀.card * (n₀ + 1) := by
      have h1 := Nat.div_add_mod N_ent A₀.card
      have h2 := Nat.mod_lt N_ent hAcard_pos
      dsimp only [n₀]; linarith
    have h1 : N_ent ≤ 2 * m * n₀ := by nlinarith only [hlt, hAcard_le, hn₀_ge1]
    exact_mod_cast h1
  -- Extract both `|T₀| * returnRate s₀ T₀ ≤ C₁ * m^2 * β^(-s)` and `D ≤ 2 * C₁ * m^2 * β^(-s)` from `hEq18`:
  have hTcard_pos : (0 : ℝ) < (T₀.card : ℝ) := Nat.cast_pos.mpr hT₀.card_pos
  have hTcard_le : (T₀.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hTm
  have hrate_nn : 0 ≤ cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT T₀)
        (mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).f) / (T₀.card : ℝ) := by
    apply div_nonneg _ hTcard_pos.le
    apply cfgExp_nonneg hβpos hN hq0.le hq1.le; intro ω
    apply Finset.sum_nonneg; intro z _
    apply mul_nonneg _ ((mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hf_bounds z).1
    simp only [Matrix.mulVec, dotProduct, Uext, UextP, Matrix.smul_apply, smul_eq_mul, etaT]
    exact Finset.sum_nonneg (fun w _ => mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hq1.le) ((Kext_doubly_stoch hL hd hN hβpos s₀ T₀ ω).1 z w))
      (by split_ifs <;> norm_num))
  have hD_nn : 0 ≤ cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      dirichletT hL hd hN β q s₀ T₀ ω
        ((mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀)) / (2 * (T₀.card : ℝ)) := by
    apply div_nonneg _ (by positivity)
    apply cfgExp_nonneg hβpos hN hq0.le hq1.le; intro ω
    have hsq : normSqT ((mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀) =
        ipT ((mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀)
          ((mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀) := by
      unfold normSqT ipT; simp_rw [sq]
    exact le_trans (mul_nonneg hq0.le (hsq ▸ normSqT_nonneg _))
      ((mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hD_coercive _)
  have hD_le : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      dirichletT hL hd hN β q s₀ T₀ ω
        ((mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀)) ≤
      2 * C₁ * ((m : ℝ) ^ 2) * β ^ (-(d : ℝ) / 2) := by
    have hdiv : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        dirichletT hL hd hN β q s₀ T₀ ω
          ((mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀)) / (2 * (T₀.card : ℝ)) ≤
        C₁ * (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2) := by linarith only [hEq18, hrate_nn]
    have hmul := (div_le_iff₀ (show (0 : ℝ) < 2 * (T₀.card : ℝ) by positivity)).mp hdiv
    calc _ ≤ C₁ * (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2) * (2 * (T₀.card : ℝ)) := hmul
      _ = 2 * C₁ * ((T₀.card : ℝ) ^ 2) * β ^ (-(d : ℝ) / 2) := by ring
      _ ≤ 2 * C₁ * ((m : ℝ) ^ 2) * β ^ (-(d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTcard_pos.le hTcard_le 2) (by positivity))
            (Real.rpow_nonneg hβpos.le _)
  have hret_single : ∀ a ∈ A₀,
      cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀) ≤
      C₁ * ((m : ℝ) ^ 2) * β ^ (-s) := by
    intro a ha
    have hrate_eq := card_mul_returnRate_eq_cfgExp_ip_Uf hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀
    have h1 : returnRate hL hd hN β q s₀ T₀ ≤ C₁ * (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2) := by
      have hdiv : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT T₀)
            (mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).f) / (T₀.card : ℝ) ≤
          C₁ * (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2) := by linarith only [hEq18, hD_nn]
      rw [← hrate_eq, mul_div_cancel_left₀ _ hTcard_pos.ne'] at hdiv; exact hdiv
    have hret_sum : (T₀.card : ℝ) * returnRate hL hd hN β q s₀ T₀ =
        ∑ z ∈ T₀, cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
          nextPinV hL hd hN P ω (Sum.inl (s₀, z)) ∈ testPins s₀ T₀) := by
      unfold returnRate; exact mul_div_cancel₀ _ hTcard_pos.ne'
    have hsingle : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀) ≤
        (T₀.card : ℝ) * returnRate hL hd hN β q s₀ T₀ := by
      rw [hret_sum]
      exact Finset.single_le_sum
        (f := fun z => cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
          nextPinV hL hd hN P ω (Sum.inl (s₀, z)) ∈ testPins s₀ T₀))
        (fun z _ => cfgProb_nonneg hβpos hN hq0.le hq1.le _) (hAT ha)
    have hneg_s : -(d : ℝ) / 2 = -s := by unfold s; ring
    refine hsingle.trans ?_
    calc (T₀.card : ℝ) * returnRate hL hd hN β q s₀ T₀
        ≤ (T₀.card : ℝ) * (C₁ * (T₀.card : ℝ) * β ^ (-s)) :=
          mul_le_mul_of_nonneg_left (hneg_s ▸ h1) hTcard_pos.le
      _ = C₁ * ((T₀.card : ℝ) ^ 2) * β ^ (-s) := by ring
      _ ≤ C₁ * ((m : ℝ) ^ 2) * β ^ (-s) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTcard_pos.le hTcard_le 2) hC₁.le)
            (Real.rpow_nonneg hβpos.le _)
  -- Apply `FlipEntropy.cfgProb_total_hit_gt_le`!
  have hflip := cfgProb_total_hit_gt_le hL hd hN hβpos hq0.le hq1.le s₀ T₀ A₀ hAT N_ent hc1
  have hfactor : ∀ a ∈ A₀,
      cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀) +
      (c - 1) * cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀ ∧
        n₀ * (numLayers d N + 1) < hitStep hL hd hN P ω (Sum.inl (s₀, a))) ≤
      M_fac * β ^ (-s) := by
    intro a ha
    have h1 := hret_single a ha
    have hLA_n0 : 100 * (((n₀ ^ 2 : ℕ) : ℝ) * (max (max bt.A₀_all A₀_rw) bt.C_prop * β) + 1) ≤ (L : ℝ) := by
      have hsq : ((n₀ ^ 2 : ℕ) : ℝ) ≤ ((N_ent ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_left hn₀_le_N 2
      have hCA_nn : 0 ≤ max (max bt.A₀_all A₀_rw) bt.C_prop * β :=
        mul_nonneg (le_trans zero_le_one (le_trans bt.hC_prop (le_max_right _ _))) hβpos.le
      nlinarith only [hLA_N, hsq, hCA_nn]
    have h2 := hTail hL hN hN6 hβ1 hq0 hq1 hq_le hN_ge hp_le hLq hRwNash hBoot_all hBlk1 hRet2
      T₀ hT₀ hTm hD_le n₀ hn₀_ge1 ((by exact_mod_cast hn₀_le_N : (n₀ : ℝ) ≤ (N_ent : ℝ)).trans hN_le)
      hLA_n0 a (hAT ha)
    have hc_mul : (c - 1) * (C_tail * β ^ (-s) * (n₀ : ℝ) ^ (1 - s)) ≤
        C_tail * (2 * (m : ℝ)) ^ (s - 1) * β ^ (-s) := by
      have hc_le : c - 1 ≤ c := by linarith
      have hratio : c * (n₀ : ℝ) ^ (1 - s) ≤ (2 * (m : ℝ)) ^ (s - 1) := by
        unfold c
        have h1' : (N_ent : ℝ) ^ (s - 1) * (n₀ : ℝ) ^ (1 - s) = ((N_ent : ℝ) / (n₀ : ℝ)) ^ (s - 1) := by
          rw [Real.div_rpow hNpos.le hn₀_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn₀_pos.le]; congr 2; ring
        rw [h1']
        exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hn₀_pos).mpr hN_le_2mn) (by linarith only [hs_gt1])
      calc (c - 1) * (C_tail * β ^ (-s) * (n₀ : ℝ) ^ (1 - s))
          ≤ c * (C_tail * β ^ (-s) * (n₀ : ℝ) ^ (1 - s)) :=
            mul_le_mul_of_nonneg_right hc_le (by positivity)
        _ = C_tail * (c * (n₀ : ℝ) ^ (1 - s)) * β ^ (-s) := by ring
        _ ≤ C_tail * (2 * (m : ℝ)) ^ (s - 1) * β ^ (-s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hCtail.le) (Real.rpow_nonneg hβpos.le _)
    have h2' := (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hc1)).trans hc_mul
    have hMge : (C₁ * ((m : ℝ) ^ 2) + C_tail * (2 * (m : ℝ)) ^ (s - 1)) * β ^ (-s) ≤ M_fac * β ^ (-s) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hβpos.le _)
    linarith only [h1, h2', hMge]
  have hprod_le : ∀ (S' : Finset (Tor d L)) (f g : Tor d L → ℝ),
      (∀ x ∈ S', 0 ≤ f x) → (∀ x ∈ S', f x ≤ g x) → ∏ x ∈ S', f x ≤ ∏ x ∈ S', g x := by
    intro S' f g hf hfg
    induction S' using Finset.induction_on with
    | empty => simp
    | @insert x s' hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      exact mul_le_mul (hfg x (Finset.mem_insert_self x s'))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
        ((hf x (Finset.mem_insert_self x s')).trans (hfg x (Finset.mem_insert_self x s')))
  refine hflip.trans ?_
  calc c⁻¹ * ∏ a ∈ A₀,
        (cfgProb (L := L) (N := N) (hd := hd) β q
          (fun ω => nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀) +
         (c - 1) * cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
          nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀ ∧
          n₀ * (numLayers d N + 1) < hitStep hL hd hN P ω (Sum.inl (s₀, a))))
      ≤ c⁻¹ * ∏ _a ∈ A₀, (M_fac * β ^ (-s)) :=
        mul_le_mul_of_nonneg_left (hprod_le A₀ _ _
          (fun a _ => add_nonneg (cfgProb_nonneg hβpos hN hq0.le hq1.le _)
            (mul_nonneg (sub_nonneg.mpr hc1) (cfgProb_nonneg hβpos hN hq0.le hq1.le _))) hfactor)
          (inv_nonneg.mpr (by linarith only [hc1]))
    _ = (N_ent : ℝ) ^ (1 - s) * (M_fac ^ A₀.card * (β ^ (-s)) ^ A₀.card) := by
        rw [hc_inv, Finset.prod_const, mul_pow]
    _ ≤ M_fac ^ m * β ^ (-((A₀.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s) := by
        have hpow_β : (β ^ (-s)) ^ A₀.card = β ^ (-((A₀.card : ℝ) * s)) := by
          rw [← Real.rpow_natCast _ A₀.card, ← Real.rpow_mul hβpos.le]; congr 1; ring
        rw [hpow_β]
        have hMpow : M_fac ^ A₀.card ≤ M_fac ^ m := pow_le_pow_right₀ hM1 hAcard_le
        calc (N_ent : ℝ) ^ (1 - s) * (M_fac ^ A₀.card * β ^ (-((A₀.card : ℝ) * s)))
            = M_fac ^ A₀.card * β ^ (-((A₀.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s) := by ring
          _ ≤ M_fac ^ m * β ^ (-((A₀.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hMpow (Real.rpow_nonneg hβpos.le _))
                (Real.rpow_nonneg hNpos.le _)

end
end TothJBE
