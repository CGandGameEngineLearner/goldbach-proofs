import Mathlib
import Conjectures.EdgePublic.TothIntermediateArcExclusion
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
import Conjectures.EdgePublic.TothWeightedMultipleArcs.InfiniteVolumeMatch

/-!
  Step 5 for `TothWeightedMultipleArcs` (`AsymptoticAssembly`):
  1. Elementary asymptotic helpers (`tendsto_Z_fn_nat_atTop`, `exists_Q30_small`,
     `tendsto_box_escape_zero`, `tendsto_inv_sqrt_k_param_zero`, `tendsto_k_param_atTop`).
  2. `partTotalWeight_L2_tendsto_zero`: Step C1 + C2 + C3 combined (`L^2` convergence of
     `partTotalWeight` to the infinite-volume partition weight `μ_Pt`).
  3. `cutMass_L2_tendsto_zero_and_eta_ge`: applies `partTotalWeight_L2_tendsto_zero` to
     `j = 1, a = ![0], Y ≡ 1, u = 1/V` to prove BOTH `cutAvg ((cutMass - η)^2) → 0` AND
     `1 / 8 ≤ η ∧ η ≤ 1`.
  4. `coordSeg_and_uncut_tendsto_zero`: drives the two overlap terms to `0` using `OverlapDecay`,
     `Q30`, and `WindowParamsSpec`.
  5. `nonneg_multiArcDev_L2_tendsto_zero`: drives `∫ (multiArcDev)^2 ∂ρ → 0` for any nonnegative
     `Y ∈ [0, M]` satisfying `(∀ l, T l = β) ∨ (∀ p, Y p = 1) ∨ (∀ p, Y p = 0)`.
  6. `rhs_eq_sum_finPart`: partitions `rhs l I` over `Pt : FinPart j` and splits `Y = Y₊ - Y₋`.
-/

namespace TothWeightedMultipleArcs.AsymptoticAssembly

open Finset MeasureTheory
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
open Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgBridgePrep
open TothWeightedMultipleArcs.EditReduction
open TothWeightedMultipleArcs.MultiArcBound
open TothWeightedMultipleArcs.MultiArcRewireMain
open TothWeightedMultipleArcs.OverlapDecay
open TothWeightedMultipleArcs.TimeSplitLaw
open TothWeightedMultipleArcs.TimeSplitRewire
open TothWeightedMultipleArcs.LocalBoxCoupling
open TothWeightedMultipleArcs.LocalLimitMatch
open TothWeightedMultipleArcs.LocalBoxEscape
open TothWeightedMultipleArcs.InfiniteVolumeMatch
open scoped BigOperators Classical

noncomputable section

section ElementaryAsymptotics

lemma tendsto_Z_fn_nat_atTop :
    Filter.Tendsto (fun n : ℕ => Z_fn (n : ℝ)) Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (Real.exp 1 + (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have hsqrt : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) * Real.sqrt (Real.log (Real.exp 1 + (n : ℝ))))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_sqrt_atTop.comp hlog)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hsqrt
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp (Real.exp 1)))] with n hn
  exact Z_fn_ge_half_sqrt_log ((Nat.le_ceil _).trans (by exact_mod_cast hn))

lemma tendsto_Phi_nat_zero {d : ℕ} (hd : 3 ≤ d) :
    Filter.Tendsto (fun n : ℕ => (Z_fn (n : ℝ)) ^ (2 - (d : ℝ))) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun n : ℕ => (Z_fn (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_Z_fn_nat_atTop
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => Real.rpow_nonneg (Z_fn_pos (Nat.cast_nonneg n)).le _) ?_ hinv
  filter_upwards [tendsto_Z_fn_nat_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn
  have hexp : 2 - (d : ℝ) ≤ (-1 : ℝ) := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  calc (Z_fn (n : ℝ)) ^ (2 - (d : ℝ))
      ≤ (Z_fn (n : ℝ)) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn hexp
    _ = (Z_fn (n : ℝ))⁻¹ := Real.rpow_neg_one _

lemma exists_Q30_small {d : ℕ} (hd : 3 ≤ d) {C A δ : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hδ : 0 < δ) (_hδ4 : δ < 1 / 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n₀ : ℕ) (δ₁ : ℝ), 1 ≤ n₀ ∧ 0 < δ₁ ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ x : ℝ, 0 ≤ x → x < δ₁ →
        let u := (Z_fn (n : ℝ)) ^ (2 - (d : ℝ)) + x
        u < δ ∧ C * (Real.log (Real.log (1 / u))) ^ A / Real.log (1 / u) < ε := by
  set α : ℝ := 1 / (2 * A)
  have hα : 0 < α := by positivity
  set B_const : ℝ := C * (2 * A) ^ A
  have hB_pos : 0 < B_const := by positivity
  set Y₀ : ℝ := max (Real.exp 1) ((B_const / ε) ^ 2 + 1)
  have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le (Real.exp_pos 1) (le_max_left _ _)
  set u₀ : ℝ := min δ (Real.exp (-Y₀))
  have hu₀_pos : 0 < u₀ := lt_min hδ (Real.exp_pos _)
  have hΦ0 := Metric.tendsto_atTop.mp (tendsto_Phi_nat_zero hd) (u₀ / 2) (by positivity)
  rcases hΦ0 with ⟨N₀, hN₀⟩
  refine ⟨max 1 N₀, u₀ / 2, le_max_left 1 N₀, by positivity, fun n hn x hx0 hx_lt => ?_⟩
  intro u
  have hΦ_lt : (Z_fn (n : ℝ)) ^ (2 - (d : ℝ)) < u₀ / 2 := by
    have h1 := hN₀ n (le_trans (le_max_right 1 N₀) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (Z_fn_pos (Nat.cast_nonneg n)).le _)] at h1
    exact h1
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.rpow_pos_of_pos (Z_fn_pos (Nat.cast_nonneg n)) _) (by linarith)
  have hu_lt_u0 : u < u₀ := by dsimp only [u]; linarith
  have hu_lt_δ : u < δ := lt_of_lt_of_le hu_lt_u0 (min_le_left _ _)
  refine ⟨hu_lt_δ, ?_⟩
  have hu_lt_exp : u < Real.exp (-Y₀) := lt_of_lt_of_le hu_lt_u0 (min_le_right _ _)
  set y : ℝ := Real.log (1 / u)
  have hy_gt : Y₀ < y := by
    dsimp only [y]
    have h1 : Real.exp Y₀ < 1 / u := by
      rw [lt_div_iff₀ hu_pos]
      have h2 := mul_lt_mul_of_pos_left hu_lt_exp (Real.exp_pos Y₀)
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    calc Y₀ = Real.log (Real.exp Y₀) := (Real.log_exp Y₀).symm
      _ < Real.log (1 / u) := Real.log_lt_log (Real.exp_pos Y₀) h1
  have hy_pos : 0 < y := lt_trans hY₀_pos hy_gt
  have hlogy_pos : 0 < Real.log y := by
    have he : Real.exp 1 < y := lt_of_le_of_lt (le_max_left _ _) hy_gt
    have h1 : (1 : ℝ) < Real.log y := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log y := Real.log_lt_log (Real.exp_pos 1) he
    linarith
  have hlog_le : Real.log y ≤ y ^ α / α := log_le_rpow_div hy_pos hα
  have hpow_le : (Real.log y) ^ A ≤ (2 * A) ^ A * Real.sqrt y := by
    have h1 := Real.rpow_le_rpow hlogy_pos.le hlog_le hA.le
    have h2 : (y ^ α / α) ^ A = (2 * A) ^ A * Real.sqrt y := by
      rw [Real.div_rpow (Real.rpow_nonneg hy_pos.le α) hα.le, ← Real.rpow_mul hy_pos.le,
        show α * A = 1 / 2 by dsimp only [α]; field_simp [hA.ne'],
        ← Real.sqrt_eq_rpow, show α = (2 * A)⁻¹ from one_div _, Real.inv_rpow (by positivity),
        div_inv_eq_mul, mul_comm]
    rwa [h2] at h1
  have hdiv_le : C * (Real.log y) ^ A / y ≤ B_const / Real.sqrt y := by
    calc C * (Real.log y) ^ A / y
        ≤ C * ((2 * A) ^ A * Real.sqrt y) / y :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC.le) hy_pos.le
      _ = B_const / Real.sqrt y := by
          dsimp only [B_const]
          have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
          have hrt_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
          field_simp [hy_pos.ne', hrt_ne]; linarith
  have hrt_gt : B_const / ε < Real.sqrt y := by
    have hsq_lt : (B_const / ε) ^ 2 < y := lt_of_le_of_lt (le_trans (by linarith) (le_max_right _ _)) hy_gt
    have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    rwa [Real.sqrt_sq (by positivity)] at this
  have hB_lt : B_const / Real.sqrt y < ε := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hy_pos)]
    have h1 := (div_lt_iff₀ hε).mp hrt_gt
    linarith
  exact lt_of_le_of_lt hdiv_le hB_lt

lemma tendsto_box_escape_zero (d R_a n₀ : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Filter.Tendsto (fun L : ℕ =>
      ((2 * (R_a + (n₀ + 1) * L) + 1 : ℝ) ^ d) * c ^ L / (L.factorial : ℝ))
      Filter.atTop (nhds 0) := by
  let A : ℝ := 2 * (R_a : ℝ) + 2 * ((n₀ : ℝ) + 1) + 1
  let B : ℝ := (2 : ℝ) ^ d * c
  have htop : Filter.Tendsto (fun L : ℕ => A ^ d * (B ^ L / (L.factorial : ℝ))) Filter.atTop (nhds 0) := by
    simpa using (Real.summable_pow_div_factorial B).tendsto_atTop_zero.const_mul (A ^ d)
  refine squeeze_zero (fun L => by positivity) (fun L => ?_) htop
  have hlin : (2 * (R_a + (n₀ + 1) * L) + 1 : ℝ) ≤ A * (2 : ℝ) ^ L := by
    have hL2 : (L : ℝ) + 1 ≤ (2 : ℝ) ^ L := by
      have h1 : L + 1 ≤ 2 ^ L := by
        induction L with
        | zero => norm_num
        | succ L ih =>
          have : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
          omega
      exact_mod_cast h1
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
    dsimp only [A]
    nlinarith [Nat.cast_nonneg (α := ℝ) R_a, Nat.cast_nonneg (α := ℝ) n₀, Nat.cast_nonneg (α := ℝ) L]
  have hpow : (2 * (R_a + (n₀ + 1) * L) + 1 : ℝ) ^ d ≤ A ^ d * ((2 : ℝ) ^ d) ^ L := by
    have h1 := pow_le_pow_left₀ (by positivity) hlin d
    rw [mul_pow, ← pow_mul, mul_comm L d, pow_mul] at h1
    exact h1
  calc ((2 * (R_a + (n₀ + 1) * L) + 1 : ℝ) ^ d) * c ^ L / (L.factorial : ℝ)
      ≤ (A ^ d * ((2 : ℝ) ^ d) ^ L) * c ^ L / (L.factorial : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (pow_nonneg hc L)) (Nat.cast_nonneg _)
    _ = A ^ d * (B ^ L / (L.factorial : ℝ)) := by dsimp only [B]; rw [mul_pow]; ring

lemma tendsto_V_atTop {d : ℕ} (hd : 3 ≤ d) :
    Filter.Tendsto (fun l : ℕ => (V d l : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun l => ?_) tendsto_natCast_atTop_atTop
  have h1 : l ≤ V d l := by
    unfold V
    calc l ≤ l + 3 := by omega
      _ = (l + 3) ^ 1 := (pow_one _).symm
      _ ≤ (l + 3) ^ d := Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast h1

lemma tendsto_inv_sqrt_k_param_zero {d : ℕ} (hd : 3 ≤ d) {C_p : ℝ}
    {N_p : ℕ} (hinv : ∀ l ≥ N_p, 1 / Real.sqrt (k_param d l : ℝ) ≤ C_p * (Z_fn (V d l : ℝ)) ^ (-chi_exp d)) :
    Filter.Tendsto (fun l : ℕ => 1 / Real.sqrt (k_param d l : ℝ)) Filter.atTop (nhds 0) := by
  have hV_nat : Filter.Tendsto (fun l : ℕ => V d l) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun l => ?_) Filter.tendsto_id
    unfold V
    calc l ≤ l + 3 := by omega
      _ = (l + 3) ^ 1 := (pow_one _).symm
      _ ≤ (l + 3) ^ d := Nat.pow_le_pow_right (by omega) (by omega)
  have hZV_atTop : Filter.Tendsto (fun l : ℕ => Z_fn (V d l : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_Z_fn_nat_atTop.comp hV_nat
  have hrpow : Filter.Tendsto (fun l : ℕ => C_p * (Z_fn (V d l : ℝ)) ^ (-chi_exp d)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-chi_exp d)) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (chi_exp_pos hd)
    simpa using (h1.comp hZV_atTop).const_mul C_p
  refine squeeze_zero' (Filter.Eventually.of_forall fun l => by positivity) ?_ hrpow
  filter_upwards [Filter.eventually_ge_atTop N_p] with l hl
  exact hinv l hl

lemma tendsto_k_param_atTop {d : ℕ} (hd : 3 ≤ d) {C_p : ℝ}
    {N_p : ℕ} (hinv : ∀ l ≥ N_p, 1 / Real.sqrt (k_param d l : ℝ) ≤ C_p * (Z_fn (V d l : ℝ)) ^ (-chi_exp d)) :
    Filter.Tendsto (fun l : ℕ => (k_param d l : ℝ)) Filter.atTop Filter.atTop := by
  have hrt : Filter.Tendsto (fun l : ℕ => Real.sqrt (k_param d l : ℝ)) Filter.atTop Filter.atTop := by
    have h0 := tendsto_inv_sqrt_k_param_zero hd hinv
    have hpos : ∀ l, 0 < 1 / Real.sqrt (k_param d l : ℝ) := fun l => by
      have := k_param_ge_16 d l; positivity
    have hinv_top := Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
      (Filter.Eventually.of_forall fun l => hpos l))
    have heq : (fun l => 1 / Real.sqrt (k_param d l : ℝ))⁻¹ = (fun l => Real.sqrt (k_param d l : ℝ)) :=
      funext fun l => by simp [Pi.inv_apply, one_div]
    rwa [heq] at hinv_top
  refine Filter.tendsto_atTop_mono (fun l => ?_) hrt
  have hk16 : (1 : ℝ) ≤ (k_param d l : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 16) (k_param_ge_16 d l)
  nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (k_param d l : ℝ)), Real.sqrt_nonneg (k_param d l : ℝ)]

/-- Fourth-root scale `m₀ l = max 1 (floor (V / √(√k)))` satisfies all required asymptotic ratios! -/
def m0Param (d l : ℕ) : ℕ :=
  max 1 (Nat.floor ((V d l : ℝ) / Real.sqrt (Real.sqrt (k_param d l : ℝ))))

lemma m0Param_asymptotics {d : ℕ} (hd : 3 ≤ d) {C_p : ℝ} (hCp : 0 < C_p) {N_p : ℕ}
    (hinv : ∀ l ≥ N_p, 1 / Real.sqrt (k_param d l : ℝ) ≤ C_p * (Z_fn (V d l : ℝ)) ^ (-chi_exp d))
    (hk_div_V : ∀ l ≥ N_p, (k_param d l : ℝ) / (V d l : ℝ) ≤ 1 / (k_param d l : ℝ)) :
    Filter.Tendsto (fun l => (m0Param d l : ℝ) / (V d l : ℝ)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun l => (m0Param d l : ℝ)) Filter.atTop Filter.atTop ∧
    (∀ᶠ l in Filter.atTop, m0Param d l ≤ V d l) ∧
    Filter.Tendsto (fun l => ((V d l : ℝ) / (m0Param d l : ℝ)) ^ 2 * (C_p / (k_param d l : ℝ)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun l => ((V d l : ℝ) / (m0Param d l : ℝ)) * (C_p / Real.sqrt (k_param d l : ℝ)))
      Filter.atTop (nhds 0) := by
  have hrt_k : Filter.Tendsto (fun l => Real.sqrt (k_param d l : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_k_param_atTop hd hinv)
  have hq : Filter.Tendsto (fun l => Real.sqrt (Real.sqrt (k_param d l : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp hrt_k
  have hV_top := tendsto_V_atTop hd
  have hinv_q : Filter.Tendsto (fun l => 1 / Real.sqrt (Real.sqrt (k_param d l : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hq
  have hinv_V : Filter.Tendsto (fun l => (1 : ℝ) / (V d l : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hV_top
  -- `V / q ≥ √V` once `k / V ≤ 1 / k` (since `q ≤ k ≤ √V`), so `m0Param → ∞` and `V / m0 ≤ 2 * q`!
  have hVq_atTop : Filter.Tendsto (fun l => (V d l : ℝ) / Real.sqrt (Real.sqrt (k_param d l : ℝ)))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (Real.tendsto_sqrt_atTop.comp hV_top)
    filter_upwards [Filter.eventually_ge_atTop N_p] with l hl
    have hk_pos : (0 : ℝ) < (k_param d l : ℝ) := Nat.cast_pos.mpr (by have := k_param_ge_16 d l; omega)
    have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
    have hq_pos : 0 < Real.sqrt (Real.sqrt (k_param d l : ℝ)) := by positivity
    have hk2 : (k_param d l : ℝ) ^ 2 ≤ (V d l : ℝ) := by
      have h1 := hk_div_V l hl
      rw [div_le_div_iff₀ hV_pos hk_pos] at h1
      nlinarith
    have hq_le_k : Real.sqrt (Real.sqrt (k_param d l : ℝ)) ≤ (k_param d l : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k_param d l : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 16) (k_param_ge_16 d l)
      have h1 : Real.sqrt (k_param d l : ℝ) ≤ (k_param d l : ℝ) := by
        nlinarith [Real.mul_self_sqrt hk_pos.le, Real.sqrt_nonneg (k_param d l : ℝ)]
      have h2 : Real.sqrt (Real.sqrt (k_param d l : ℝ)) ≤ Real.sqrt (k_param d l : ℝ) := by
        have hrt1 : 1 ≤ Real.sqrt (k_param d l : ℝ) := by
          simpa using Real.sqrt_le_sqrt hk1
        nlinarith [Real.mul_self_sqrt (Real.sqrt_nonneg (k_param d l : ℝ)), Real.sqrt_nonneg (Real.sqrt (k_param d l : ℝ))]
      linarith
    have hq_le_rtV : Real.sqrt (Real.sqrt (k_param d l : ℝ)) ≤ Real.sqrt (V d l : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hk2
      rw [Real.sqrt_sq hk_pos.le] at h1
      exact hq_le_k.trans h1
    rw [le_div_iff₀ hq_pos]
    exact (mul_le_mul_of_nonneg_left hq_le_rtV (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hV_pos.le)
  have hm0_top : Filter.Tendsto (fun l => (m0Param d l : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun l => ?_) (Filter.tendsto_atTop_add_const_right _ (-1 : ℝ) hVq_atTop)
    have h1 : (V d l : ℝ) / Real.sqrt (Real.sqrt (k_param d l : ℝ)) - 1 ≤
        (Nat.floor ((V d l : ℝ) / Real.sqrt (Real.sqrt (k_param d l : ℝ))) : ℝ) := by
      linarith [Nat.lt_floor_add_one ((V d l : ℝ) / Real.sqrt (Real.sqrt (k_param d l : ℝ)))]
    have h2 : (Nat.floor ((V d l : ℝ) / Real.sqrt (Real.sqrt (k_param d l : ℝ))) : ℝ) ≤ (m0Param d l : ℝ) := by
      unfold m0Param; exact_mod_cast le_max_right 1 _
    linarith
  have hm0_div_V : Filter.Tendsto (fun l => (m0Param d l : ℝ) / (V d l : ℝ)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun l => by positivity) (fun l => ?_) (by have h := hinv_q.add hinv_V; rwa [add_zero] at h)
    have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
    have hq_pos : 0 < Real.sqrt (Real.sqrt (k_param d l : ℝ)) := by
      have := k_param_ge_16 d l; positivity
    have hle : (m0Param d l : ℝ) ≤ (V d l : ℝ) / Real.sqrt (Real.sqrt (k_param d l : ℝ)) + 1 := by
      unfold m0Param
      rcases le_total 1 (Nat.floor ((V d l : ℝ) / Real.sqrt (Real.sqrt (k_param d l : ℝ)))) with h | h
      · rw [max_eq_right h]
        linarith [Nat.floor_le (div_nonneg hV_pos.le hq_pos.le)]
      · rw [max_eq_left h, Nat.cast_one]; linarith [div_nonneg hV_pos.le hq_pos.le]
    calc (m0Param d l : ℝ) / (V d l : ℝ)
        ≤ ((V d l : ℝ) / Real.sqrt (Real.sqrt (k_param d l : ℝ)) + 1) / (V d l : ℝ) :=
          div_le_div_of_nonneg_right hle hV_pos.le
      _ = 1 / Real.sqrt (Real.sqrt (k_param d l : ℝ)) + 1 / (V d l : ℝ) := by
          field_simp [hV_pos.ne', hq_pos.ne']
  have hm0_le_V : ∀ᶠ l in Filter.atTop, m0Param d l ≤ V d l := by
    filter_upwards [hm0_div_V.eventually (Iio_mem_nhds zero_lt_one)] with l hl
    have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
    have h1 : (m0Param d l : ℝ) ≤ (V d l : ℝ) := le_of_lt ((div_lt_one hV_pos).mp hl)
    exact_mod_cast h1
  have hV_div_m0 : ∀ᶠ l in Filter.atTop, (V d l : ℝ) / (m0Param d l : ℝ) ≤ 2 * Real.sqrt (Real.sqrt (k_param d l : ℝ)) := by
    filter_upwards [hVq_atTop.eventually (Filter.eventually_ge_atTop (2 : ℝ))] with l hl
    have hq_pos : 0 < Real.sqrt (Real.sqrt (k_param d l : ℝ)) := by
      have := k_param_ge_16 d l; positivity
    have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
    have hm_ge : (V d l : ℝ) / (2 * Real.sqrt (Real.sqrt (k_param d l : ℝ))) ≤ (m0Param d l : ℝ) := by
      have hfl : (V d l : ℝ) / Real.sqrt (Real.sqrt (k_param d l : ℝ)) - 1 ≤ (m0Param d l : ℝ) := by
        have h1 : (V d l : ℝ) / Real.sqrt (Real.sqrt (k_param d l : ℝ)) - 1 ≤
            (Nat.floor ((V d l : ℝ) / Real.sqrt (Real.sqrt (k_param d l : ℝ))) : ℝ) := by
          linarith [Nat.lt_floor_add_one ((V d l : ℝ) / Real.sqrt (Real.sqrt (k_param d l : ℝ)))]
        exact h1.trans (by unfold m0Param; exact_mod_cast le_max_right 1 _)
      have hhalf : (V d l : ℝ) / (2 * Real.sqrt (Real.sqrt (k_param d l : ℝ))) ≤
          (V d l : ℝ) / Real.sqrt (Real.sqrt (k_param d l : ℝ)) - 1 := by
        have : (V d l : ℝ) / (2 * Real.sqrt (Real.sqrt (k_param d l : ℝ))) =
            ((V d l : ℝ) / Real.sqrt (Real.sqrt (k_param d l : ℝ))) / 2 := by ring
        linarith
      exact hhalf.trans hfl
    have hm_pos : (0 : ℝ) < (m0Param d l : ℝ) := by unfold m0Param; positivity
    rw [div_le_iff₀ hm_pos]
    have h1 := (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (Real.sqrt (k_param d l : ℝ)))).mp hm_ge
    linarith
  have hterm1 : Filter.Tendsto (fun l => ((V d l : ℝ) / (m0Param d l : ℝ)) ^ 2 * (C_p / (k_param d l : ℝ)))
      Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun l => 4 * C_p * (1 / Real.sqrt (k_param d l : ℝ))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_sqrt_k_param_zero hd hinv).const_mul (4 * C_p)
    refine squeeze_zero' (Filter.Eventually.of_forall fun l => by positivity) ?_ hlim
    filter_upwards [hV_div_m0] with l hl
    have hk_pos : (0 : ℝ) < (k_param d l : ℝ) := Nat.cast_pos.mpr (by have := k_param_ge_16 d l; omega)
    have hsq := pow_le_pow_left₀ (by positivity) hl 2
    have hq2 : (2 * Real.sqrt (Real.sqrt (k_param d l : ℝ))) ^ 2 = 4 * Real.sqrt (k_param d l : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; ring
    rw [hq2] at hsq
    calc ((V d l : ℝ) / (m0Param d l : ℝ)) ^ 2 * (C_p / (k_param d l : ℝ))
        ≤ (4 * Real.sqrt (k_param d l : ℝ)) * (C_p / (k_param d l : ℝ)) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = 4 * C_p * (1 / Real.sqrt (k_param d l : ℝ)) := by
          have hrt_pos : 0 < Real.sqrt (k_param d l : ℝ) := Real.sqrt_pos.mpr hk_pos
          have hmul : Real.sqrt (k_param d l : ℝ) * Real.sqrt (k_param d l : ℝ) = (k_param d l : ℝ) :=
            Real.mul_self_sqrt hk_pos.le
          field_simp [hk_pos.ne', hrt_pos.ne']; linarith
  have hterm2 : Filter.Tendsto (fun l => ((V d l : ℝ) / (m0Param d l : ℝ)) * (C_p / Real.sqrt (k_param d l : ℝ)))
      Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun l => 2 * C_p * (1 / Real.sqrt (Real.sqrt (k_param d l : ℝ))))
        Filter.atTop (nhds 0) := by
      simpa using hinv_q.const_mul (2 * C_p)
    refine squeeze_zero' (Filter.Eventually.of_forall fun l => by positivity) ?_ hlim
    filter_upwards [hV_div_m0] with l hl
    have hk_pos : (0 : ℝ) < (k_param d l : ℝ) := Nat.cast_pos.mpr (by have := k_param_ge_16 d l; omega)
    have hrt_pos : 0 < Real.sqrt (k_param d l : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hq_pos : 0 < Real.sqrt (Real.sqrt (k_param d l : ℝ)) := Real.sqrt_pos.mpr hrt_pos
    calc ((V d l : ℝ) / (m0Param d l : ℝ)) * (C_p / Real.sqrt (k_param d l : ℝ))
        ≤ (2 * Real.sqrt (Real.sqrt (k_param d l : ℝ))) * (C_p / Real.sqrt (k_param d l : ℝ)) :=
          mul_le_mul_of_nonneg_right hl (by positivity)
      _ = 2 * C_p * (1 / Real.sqrt (Real.sqrt (k_param d l : ℝ))) := by
          have hmul : Real.sqrt (Real.sqrt (k_param d l : ℝ)) * Real.sqrt (Real.sqrt (k_param d l : ℝ)) =
              Real.sqrt (k_param d l : ℝ) := Real.mul_self_sqrt hrt_pos.le
          field_simp [hrt_pos.ne', hq_pos.ne']; linarith
  exact ⟨hm0_div_V, hm0_top, hm0_le_V, hterm1, hterm2⟩

end ElementaryAsymptotics

section PartTotalWeightConvergence

set_option maxHeartbeats 800000 in
/-- Master Step C theorem: for any nonnegative `Y ∈ [0, M]` with either `(∀ l, T l = β)` or
`(∀ p, Y p = 1)`, the cut-averaged `L^2(ρ)` error of `partTotalWeight` converges to `0`. -/
theorem partTotalWeight_L2_tendsto_zero {d j r : ℕ} (hd : 3 ≤ d)
    {b_0 b_q30 β : ℝ} (hβ_pos : 0 < β) (hb0_lt : b_0 < β) (hbq_lt : b_q30 < β)
    {C_p c_lam_lo : ℝ} {N_p : ℕ} (hCp : 0 < C_p)
    (hWP : ∀ (l : ℕ) (a : ℝ), N_p ≤ l → b_0 ≤ a → a ≤ β + 1 →
      WindowParamsSpec d l hd a (β + 1) C_p c_lam_lo)
    {C_30 A_30 δ_30 : ℝ} (hC30 : 0 < C_30) (hA30 : 0 < A_30) (hδ30 : 0 < δ_30) (hδ30_4 : δ_30 < 1 / 4)
    (hQ30 : ∀ a' : ℝ, b_q30 ≤ a' → a' ≤ β + 1 → ∀ (l n m : ℕ), 1 ≤ n → n ≤ m → m ≤ V d l →
      let u := (Z_fn (n : ℝ)) ^ (2 - (d : ℝ)) + (m : ℝ) / (V d l : ℝ)
      u < δ_30 → ∀ x y : X d l,
        avg d l a' (fun σ =>
          if ∃ k : ℕ, n ≤ k ∧ k ≤ m ∧ (σ : X d l → X d l)^[k] x = y ∧
            ∀ t' : ℕ, 0 < t' → t' < k → (σ : X d l → X d l)^[t'] x ≠ y
          then (1 : ℝ) else 0) ≤ C_30 * (Real.log (Real.log (1 / u))) ^ A_30 / Real.log (1 / u))
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatE d → Ω → Finset ℝ)
    (hBells_rng : ∀ ed ω, ∀ u ∈ bells ed ω, 0 < u ∧ u ≤ β)
    (hCount_meas : ∀ ed s t', Measurable (fun ω => ((bells ed ω).filter (fun u => s < u ∧ u ≤ t')).card))
    (hPoiss_μ : ∀ (n : ℕ) (edge : Fin n → LatE d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / ((k i).factorial : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (LatV d))
    (hπ_meas : ∀ t x, Measurable (fun ω => π t ω x))
    (hπ_ae : μ {ω | ¬ (∀ x y, π β ω x = y ↔
      (∃ a' : ℝ, a' ≤ β ∧
        Relation.ReflTransGen (fun (p q : ℝ × LatV d) =>
          p.1 < q.1 ∧
          (∀ e, latTouches e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < q.1 → False) ∧
          ∃ e, q.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ q.2 = latTip e) ∨ (p.2 = latTip e ∧ q.2 = e.1)))
          (0, x) (a', y) ∧
        ∀ e, latTouches e y → ∀ u ∈ bells e ω, u ≤ β → u ≤ a'))} = 0)
    (T : ℕ → ℝ) (hT_pos : ∀ l, 0 < T l) (hT_lim : Filter.Tendsto T Filter.atTop (nhds β))
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : ℕ → W0 → ℕ) (e : ∀ l, W0 → ℕ → E d l) (t : ℕ → W0 → ℕ → ℝ)
    (hOrd : ∀ l w k, k < N l w → 0 < t l w k ∧ t l w k ≤ T l ∧ ∀ j, j < k → t l w j < t l w k)
    (hMeas : ∀ l u A, MeasurableSet A →
      Measurable (fun w => ((Finset.range (N l w)).filter (fun k => e l w k = u ∧ t l w k ∈ A)).card))
    (hPoiss : ∀ l (n : ℕ) (u : Fin n → E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 (T l)) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, ((Finset.range (N l w)).filter (fun r => e l w r = u i ∧ t l w r ∈ A i)).card = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ))
    (a : Fin j → LatV d) (ha_inj : Function.Injective a)
    (b : Fin r → LatE d)
    (Y : (Fin r → ℚ → ℕ) → ℝ) (hY_meas : Measurable Y)
    {M : ℝ} (hM_pos : 0 < M) (hY_nn : ∀ p, 0 ≤ Y p) (hY_le : ∀ p, Y p ≤ M)
    (hCase : (∀ l, T l = β) ∨ (∀ p, Y p = 1))
    (u : ∀ l, X d l → ℝ) (hu_nn : ∀ l z, 0 ≤ u l z) (hu_sum : ∀ l, ∑ z : X d l, u l z = 1)
    (hu_diff : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in Filter.atTop, ∀ z : X d l, u l z < ε)
    (Pt : FinPart j) :
    let endp := fun l w => ((List.range (N l w)).map (fun i => step d l (e l w i))).reverse.prod
    let localY := fun l w z => Y (fun i q => ((Finset.range (N l w)).filter (fun k =>
      e l w k = shiftEdge z (b i) ∧ t l w k ∈ Set.Ioc 0 (q : ℝ))).card)
    let infY := fun ω => Y (fun i q => ((bells (b i) ω).filter (fun u' => 0 < u' ∧ u' ≤ (q : ℝ))).card)
    let free := fun ω x => ∀ k : ℕ, 0 < k → (π β ω : LatV d → LatV d)^[k] x ≠ x
    let same := fun ω x y => ∃ m n : ℕ, (π β ω : LatV d → LatV d)^[m] x = (π β ω : LatV d → LatV d)^[n] y
    let blocks := fun ω => Finset.univ.image (fun i : Fin j => Finset.univ.filter (fun k : Fin j => same ω (a i) (a k)))
    let μ_Pt : ℝ := ∫ ω, (if (∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val then infY ω else 0) ∂μ
    Filter.Tendsto (fun l =>
      (1 / (V d l : ℝ)) * ∑ z₀ : X d l,
        boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
            (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Pt) ^ 2 ∂ρ))
      Filter.atTop (nhds 0) := by
  intro endp localY infY free same blocks μ_Pt
  have hd0 : 0 < d := by omega
  let R_a : ℕ := Finset.univ.sup (fun i : Fin j => Finset.univ.sup (fun c : Fin d => (a i c).natAbs))
  have ha_box : ∀ i : Fin j, a i ∈ boxVerts d R_a := fun i => by
    rw [mem_boxVerts_iff]; intro c
    have h1 : (a i c).natAbs ≤ R_a :=
      le_trans (Finset.le_sup (f := fun c' : Fin d => (a i c').natAbs) (Finset.mem_univ c))
        (Finset.le_sup (f := fun i' : Fin j => Finset.univ.sup (fun c' : Fin d => (a i' c').natAbs)) (Finset.mem_univ i))
    omega
  let R_b : ℕ := Finset.univ.sup (fun i : Fin r => Finset.univ.sup (fun c : Fin d => ((b i).1 c).natAbs))
  have hb_box : ∀ i : Fin r, b i ∈ boxEdges d R_b := fun i => by
    rw [boxEdges, Finset.mem_product]; refine ⟨?_, Finset.mem_univ _⟩
    rw [mem_boxVerts_iff]; intro c
    have h1 : ((b i).1 c).natAbs ≤ R_b :=
      le_trans (Finset.le_sup (f := fun c' : Fin d => ((b i).1 c').natAbs) (Finset.mem_univ c))
        (Finset.le_sup (f := fun i' : Fin r => Finset.univ.sup (fun c' : Fin d => ((b i').1 c').natAbs)) (Finset.mem_univ i))
    omega
  let q_top : ℚ := (Nat.ceil (β + 1) : ℚ)
  have hβ1_le_q : β + 1 ≤ (q_top : ℝ) := by dsimp only [q_top]; push_cast; exact Nat.le_ceil (β + 1)
  have hβ_le_q : β ≤ (q_top : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (q_top : ℝ) := by linarith
  -- Parameter asymptotics from `hWP` at `a = β`:
  have hinv_k : ∀ l ≥ N_p, 1 / Real.sqrt (k_param d l : ℝ) ≤ C_p * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) :=
    fun l hl => (hWP l β hl hb0_lt.le (by linarith)).hinv_sqrt_k
  have hk_div_V : ∀ l ≥ N_p, (k_param d l : ℝ) / (V d l : ℝ) ≤ 1 / (k_param d l : ℝ) := fun l hl => by
    have hco := (hWP l β hl hb0_lt.le (by linarith)).hcut_ovl
    have ha1 : (1 : ℝ) ≤ ((LocalRateAndBoxQ3.a_loc l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
    have h1 : (k_param d l : ℝ) / (V d l : ℝ) ≤ (k_param d l : ℝ) * ((LocalRateAndBoxQ3.a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ) :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) ha1) hV_pos.le
    exact h1.trans hco
  obtain ⟨hm0_div_V, hm0_top, hm0_le_V, hm0_wsq, hm0_uncut⟩ := m0Param_asymptotics hd hCp hinv_k hk_div_V
  have hT_win : ∀ᶠ l in Filter.atTop, max b_0 b_q30 ≤ T l ∧ T l ≤ β + 1 := by
    have h1 : max b_0 b_q30 < β := max_lt hb0_lt hbq_lt
    have hlo := hT_lim.eventually (Ioi_mem_nhds h1)
    have hhi := hT_lim.eventually (Iio_mem_nhds (by linarith : β < β + 1))
    filter_upwards [hlo, hhi] with l h1' h2'
    exact ⟨le_of_lt h1', le_of_lt h2'⟩
  -- Prove convergence via `Metric.tendsto_atTop`:
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Choose `n₀` large enough for BOTH `inf_noBox_tendsto_target` and `Q30`!
  set ε₁ : ℝ := Real.sqrt (ε / 108)
  have hε₁_pos : 0 < ε₁ := Real.sqrt_pos.mpr (by positivity)
  have hnoBox_lim := inf_noBox_tendsto_target (β := β) μ bells hCount_meas π hπ_meas a b Y hY_meas hY_nn hY_le Pt
  obtain ⟨N_n1, hN_n1⟩ := Metric.tendsto_atTop.mp hnoBox_lim ε₁ hε₁_pos
  set ε_q30 : ℝ := ε / (60 * M ^ 2 * ((j : ℝ) ^ 2 + 1))
  have hε_q30 : 0 < ε_q30 := by positivity
  obtain ⟨N_n2, δ₁, hNn2_ge1, hδ₁_pos, hQ30_small⟩ := exists_Q30_small hd hC30 hA30 hδ30 hδ30_4 hε_q30
  set n₀ : ℕ := max N_n1 N_n2
  have hn₀_ge1 : 1 ≤ n₀ := le_trans hNn2_ge1 (le_max_right _ _)
  have hnoBox_err : |∫ ω, (if indLocPerm n₀ a Pt (π β ω) then infY ω else 0) ∂μ - μ_Pt| < ε₁ := by
    simpa [Real.dist_eq] using hN_n1 n₀ (le_max_left _ _)
  -- Step 2: Choose `L` (and `R₀ := R_a + (n₀ + 1) * L`, `R_tot := max R₀ R_b`) for BOTH `inf_box_tendsto_noBox` and escape tail!
  have hbox_lim := inf_box_tendsto_noBox (n₀ := n₀) hd0 hβ_pos hβ_le_q μ bells hBells_rng hCount_meas hPoiss_μ
    π hπ_meas hπ_ae a ha_box b hb_box Y hY_meas hY_nn hY_le Pt
  obtain ⟨R_lim, hR_lim⟩ := Metric.tendsto_atTop.mp hbox_lim ε₁ hε₁_pos
  have hesc_lim := tendsto_box_escape_zero d R_a n₀ (c := 2 * (d : ℝ) * (β + 1)) (by positivity)
  obtain ⟨L_esc, hL_esc⟩ := Metric.tendsto_atTop.mp hesc_lim (ε / (60 * M ^ 2)) (by positivity)
  set L : ℕ := max 1 (max L_esc R_lim)
  have hL_ge1 : 1 ≤ L := le_max_left _ _
  set R₀ : ℕ := R_a + (n₀ + 1) * L
  set R_tot : ℕ := max R₀ R_b
  have hR₀_ge : R_lim ≤ R₀ := by
    have h1 : R_lim ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : L ≤ (n₀ + 1) * L := Nat.le_mul_of_pos_left L (by omega)
    omega
  have hbox_err : |∫ ω, (if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot (le_max_left R₀ R_b) q_top
        (fun ed q => ((bells ed.1 ω).filter (fun u' => 0 < u' ∧ u' ≤ (q : ℝ))).card)) then infY ω else 0) ∂μ -
      ∫ ω, (if indLocPerm n₀ a Pt (π β ω) then infY ω else 0) ∂μ| < ε₁ := by
    simpa [Real.dist_eq, R_tot] using hR_lim R₀ hR₀_ge
  have hesc_err : ((2 * R₀ + 1 : ℝ) ^ d) * (2 * (d : ℝ) * (β + 1)) ^ L / (L.factorial : ℝ) < ε / (60 * M ^ 2) := by
    have h1 := hL_esc L (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    simpa [R₀] using h1
  -- Step 3: Collect all eventual `l` conditions!
  have hev_cut : ∀ᶠ l in Filter.atTop,
      (k_param d l : ℝ) * ((j : ℝ) * ((n₀ : ℝ) + 1)) / (V d l : ℝ) < ε / (60 * M ^ 2) := by
    have h0 : Filter.Tendsto (fun l => (k_param d l : ℝ) * ((j : ℝ) * ((n₀ : ℝ) + 1)) / (V d l : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun l => (1 / (k_param d l : ℝ)) * ((j : ℝ) * ((n₀ : ℝ) + 1)))
          Filter.atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_k_param_atTop hd hinv_k)).mul_const ((j : ℝ) * ((n₀ : ℝ) + 1))
      refine squeeze_zero' (Filter.Eventually.of_forall fun l => by positivity) ?_ h1
      filter_upwards [Filter.eventually_ge_atTop N_p] with l hl
      calc (k_param d l : ℝ) * ((j : ℝ) * ((n₀ : ℝ) + 1)) / (V d l : ℝ)
          = ((k_param d l : ℝ) / (V d l : ℝ)) * ((j : ℝ) * ((n₀ : ℝ) + 1)) := by ring
        _ ≤ (1 / (k_param d l : ℝ)) * ((j : ℝ) * ((n₀ : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (hk_div_V l hl) (by positivity)
    exact h0.eventually (Iio_mem_nhds (by positivity))
  have hev_wsq : ∀ᶠ l in Filter.atTop,
      ((V d l : ℝ) / (m0Param d l : ℝ)) ^ 2 * (C_p / (k_param d l : ℝ)) < ε / (60 * M ^ 2) :=
    hm0_wsq.eventually (Iio_mem_nhds (by positivity))
  have hev_unc : ∀ᶠ l in Filter.atTop,
      ((V d l : ℝ) / (m0Param d l : ℝ)) * (C_p / Real.sqrt (k_param d l : ℝ)) < ε / (60 * M ^ 2) :=
    hm0_uncut.eventually (Iio_mem_nhds (by positivity))
  have hev_m0_ge : ∀ᶠ l in Filter.atTop, n₀ ≤ m0Param d l := by
    filter_upwards [hm0_top.eventually (Filter.eventually_ge_atTop (n₀ : ℝ))] with l hl
    exact_mod_cast hl
  have hev_m0_div : ∀ᶠ l in Filter.atTop, (m0Param d l : ℝ) / (V d l : ℝ) < δ₁ :=
    hm0_div_V.eventually (Iio_mem_nhds hδ₁_pos)
  have hev_u : ∀ᶠ l in Filter.atTop, ∀ z : X d l,
      u l z < ε / (12 * M ^ 2 * ((4 * R_tot + 1 : ℝ) ^ d)) :=
    hu_diff _ (by positivity)
  have hev_T_close : ∀ᶠ l in Filter.atTop, ((boxEdges d R₀).card : ℝ) * |T l - β| < ε₁ := by
    have h0 : Filter.Tendsto (fun l => ((boxEdges d R₀).card : ℝ) * |T l - β|) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun l => |T l - β|) Filter.atTop (nhds 0) := by
        simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hT_lim
      simpa using h1.const_mul ((boxEdges d R₀).card : ℝ)
    exact h0.eventually (Iio_mem_nhds hε₁_pos)
  have hev_all : ∀ᶠ l in Filter.atTop,
      N_p ≤ l ∧ 2 * (R_tot + 1) + 1 ≤ l + 2 ∧
      (max b_0 b_q30 ≤ T l ∧ T l ≤ β + 1) ∧
      n₀ ≤ m0Param d l ∧ m0Param d l ≤ V d l ∧ (m0Param d l : ℝ) / (V d l : ℝ) < δ₁ ∧
      (k_param d l : ℝ) * ((j : ℝ) * ((n₀ : ℝ) + 1)) / (V d l : ℝ) < ε / (60 * M ^ 2) ∧
      ((V d l : ℝ) / (m0Param d l : ℝ)) ^ 2 * (C_p / (k_param d l : ℝ)) < ε / (60 * M ^ 2) ∧
      ((V d l : ℝ) / (m0Param d l : ℝ)) * (C_p / Real.sqrt (k_param d l : ℝ)) < ε / (60 * M ^ 2) ∧
      (∀ z : X d l, u l z < ε / (12 * M ^ 2 * ((4 * R_tot + 1 : ℝ) ^ d))) ∧
      ((boxEdges d R₀).card : ℝ) * |T l - β| < ε₁ := by
    filter_upwards [Filter.eventually_ge_atTop N_p, Filter.eventually_ge_atTop (2 * (R_tot + 1)),
      hT_win, hev_m0_ge, hm0_le_V, hev_m0_div, hev_cut, hev_wsq, hev_unc, hev_u, hev_T_close] with
      l h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨h1, by omega, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  rcases Filter.eventually_atTop.mp hev_all with ⟨N_tot, hN_tot⟩
  refine ⟨N_tot, fun l hl => ?_⟩
  obtain ⟨hl_Np, hfit, ⟨hT_lo, hT_hi⟩, hm0_ge, hm0_le, hm0_lt_δ, hcut_lt, hwsq_lt, hunc_lt, hu_lt, hT_cl⟩ := hN_tot l hl
  have hwp := hWP l (T l) hl_Np (le_trans (le_max_left _ _) hT_lo) hT_hi
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hbi_pos : 0 < (Fintype.card (BoxInj d l (r_param d l) (k_param d l)) : ℝ) :=
    Nat.cast_pos.mpr (card_boxInj_pos hwp.hr_le hwp.hkr)
  -- Nonnegativity of LHS:
  have hLHS_nn : 0 ≤ (1 / (V d l : ℝ)) * ∑ z₀ : X d l,
      boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
        ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
          (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Pt) ^ 2 ∂ρ) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z₀ _ => ?_)
    unfold boxInjAvg
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun tb _ => integral_nonneg fun _ => sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hLHS_nn]
  -- Apply Step C1 (`partTotalWeight_vs_local_L2_le`), Step C2 (`local_sum_mean_and_var`), Step C3 (`InfiniteVolumeMatch`)!
  have hQ30_l := hQ30_small n₀ (le_max_right _ _) ((m0Param d l : ℝ) / (V d l : ℝ)) (by positivity) hm0_lt_δ
  have hC1 := partTotalWeight_vs_local_L2_le hd0 hwp.hr_le hwp.hkr hn₀_ge1 hL_ge1 (le_refl R₀) (le_refl R_tot) hfit
    (hT_pos l) hq_pos (hT_hi.trans hβ1_le_q) ρ (N l) (e l) (t l) (hOrd l) (hMeas l) (hPoiss l)
    a ha_inj ha_box b hb_box Y hY_meas hY_nn hY_le (u l) (hu_nn l) (hu_sum l) Pt
    (show 0 < m0Param d l by unfold m0Param; positivity) (q30_bd := ε_q30) hε_q30.le
    (fun x y => (hQ30 (T l) (le_trans (le_max_right _ _) hT_lo) hT_hi l n₀ (m0Param d l) hn₀_ge1 hm0_ge hm0_le hQ30_l.1 x y).trans hQ30_l.2.le)
  let Φ : X d l → W0 → (boxEdges d R_tot → ℚ → ℕ) := fun z w ed q =>
    ((Finset.range (N l w)).filter (fun k => e l w k = shiftEdge z ed.1 ∧ t l w k ∈ Set.Ioc 0 (q : ℝ))).card
  let gLoc : (boxEdges d R_tot → ℚ → ℕ) → ℝ := fun f =>
    if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot (le_max_left R₀ R_b) q_top f) then
      Y (fun i q => f ⟨b i, boxEdges_mono (le_max_right R₀ R_b) (hb_box i)⟩ q)
    else 0
  let W_loc : W0 → ℝ := fun w => ∑ z : X d l, u l z * gLoc (Φ z w)
  let E0 : ℝ := ∫ w, gLoc (Φ 0 w) ∂ρ
  have hC2 := local_sum_mean_and_var (R := R_tot) (by omega) (hT_pos l) ρ (N l) (e l) (t l)
    (hOrd l) (hMeas l) (hPoiss l) gLoc hC1.1 hC1.2.1 hC1.2.2.1 (u l) (hu_nn l) (hu_sum l)
    (u_max := ε / (12 * M ^ 2 * ((4 * R_tot + 1 : ℝ) ^ d))) (fun z => (hu_lt z).le)
  -- Bound Term 1 (`E[(partTotalWeight - W_loc)^2] < ε / 12`):
  have hT1_lt : (1 / (V d l : ℝ)) * ∑ z₀ : X d l,
      boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
        ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
          (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - W_loc w) ^ 2 ∂ρ) < ε / 12 := by
    have hesc_l : ((2 * R₀ + 1 : ℝ) ^ d) * (2 * (d : ℝ) * T l) ^ L / (L.factorial : ℝ) < ε / (60 * M ^ 2) := by
      refine lt_of_le_of_lt ?_ hesc_err
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by have := hT_pos l; positivity) (by have := hT_pos l; nlinarith [hT_hi]) L) (by positivity)) (Nat.cast_nonneg _)
    have hq30_term : (j : ℝ) ^ 2 * ε_q30 < ε / (60 * M ^ 2) := by
      dsimp only [ε_q30]
      have hden_pos : 0 < 60 * M ^ 2 * ((j : ℝ) ^ 2 + 1) := by positivity
      have hlt : (j : ℝ) ^ 2 < (j : ℝ) ^ 2 + 1 := by linarith
      calc (j : ℝ) ^ 2 * (ε / (60 * M ^ 2 * ((j : ℝ) ^ 2 + 1)))
          < ((j : ℝ) ^ 2 + 1) * (ε / (60 * M ^ 2 * ((j : ℝ) ^ 2 + 1))) :=
            mul_lt_mul_of_pos_right hlt (by positivity)
        _ = ε / (60 * M ^ 2) := by field_simp [(by positivity : (j : ℝ) ^ 2 + 1 ≠ 0), (by positivity : M ≠ 0)]
    have hwsq_term : ((V d l : ℝ) / (m0Param d l : ℝ)) ^ 2 *
        ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          avg d l (T l) (fun σ => ∑ x : Fin (k_param d l),
            (segWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) x) ^ 2))) < ε / (60 * M ^ 2) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hwp.hwsq (sq_nonneg _)) hwsq_lt
    have hunc_term : ((V d l : ℝ) / (m0Param d l : ℝ)) *
        ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          avg d l (T l) (fun σ => maxUncut σ (shiftedCut tb z₀)))) < ε / (60 * M ^ 2) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hwp.huncut (by positivity)) hunc_lt
    have hsum5 : ((2 * R₀ + 1 : ℝ) ^ d) * (2 * (d : ℝ) * T l) ^ L / (L.factorial : ℝ) +
        (k_param d l : ℝ) * ((j : ℝ) * ((n₀ : ℝ) + 1)) / (V d l : ℝ) +
        (j : ℝ) ^ 2 * ε_q30 +
        ((V d l : ℝ) / (m0Param d l : ℝ)) ^ 2 *
          ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => ∑ x : Fin (k_param d l),
              (segWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) x) ^ 2))) +
        ((V d l : ℝ) / (m0Param d l : ℝ)) *
          ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => maxUncut σ (shiftedCut tb z₀)))) <
        5 * (ε / (60 * M ^ 2)) := by linarith
    have hmul := mul_lt_mul_of_pos_left hsum5 (sq_pos_of_pos hM_pos)
    have hsimp : M ^ 2 * (5 * (ε / (60 * M ^ 2))) = ε / 12 := by field_simp [hM_pos.ne']; ring
    rw [hsimp] at hmul
    exact lt_of_le_of_lt hC1.2.2.2.2 hmul
  -- Bound Term 2 (`Var_ρ(W_loc) ≤ ε / 12`):
  have hT2_le : ∫ w, (W_loc w - E0) ^ 2 ∂ρ ≤ ε / 12 := by
    have h1 := hC2.2.2.2
    have hsimp : M ^ 2 * ((4 * R_tot + 1 : ℝ) ^ d) * (ε / (12 * M ^ 2 * ((4 * R_tot + 1 : ℝ) ^ d))) = ε / 12 := by
      have hpos1 : (4 * R_tot + 1 : ℝ) ^ d ≠ 0 := by positivity
      field_simp [hM_pos.ne', hpos1]
    exact h1.trans_eq hsimp
  -- Bound Term 3 (`|E0 - μ_Pt| < 3 * ε₁`, so `3 * (E0 - μ_Pt)^2 < ε / 4`):
  have hE0_close : |E0 - μ_Pt| < 3 * ε₁ := by
    let E_μ_box : ℝ := ∫ ω, (if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot (le_max_left R₀ R_b) q_top
      (fun ed q => ((bells ed.1 ω).filter (fun u' => 0 < u' ∧ u' ≤ (q : ℝ))).card)) then infY ω else 0) ∂μ
    have htor_inf : |E0 - E_μ_box| < ε₁ := by
      rcases hCase with hT_eq | hY_one
      · have heq := local_expectation_torus_eq_inf (R_tot := R_tot) (by omega) hβ_pos ρ (N l) (e l) (t l)
          (by simpa [hT_eq l] using hOrd l) (hMeas l) (by simpa [hT_eq l] using hPoiss l)
          μ bells hBells_rng hCount_meas hPoiss_μ gLoc hC1.1
        have hE_eq : E0 = E_μ_box := heq
        rw [hE_eq, sub_self, abs_zero]; exact hε₁_pos
      · have hcl := local_expectation_torus_close_inf_const (n₀ := n₀) hd0 (le_max_left R₀ R_b) (by omega)
          (hT_pos l) hβ_pos (hT_hi.trans hβ1_le_q) hβ_le_q ρ (N l) (e l) (t l)
          (hOrd l) (hMeas l) (hPoiss l) μ bells hBells_rng hCount_meas hPoiss_μ a Pt
        have hg_eq1 : (fun w => gLoc (Φ 0 w)) = fun w =>
            if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot (le_max_left R₀ R_b) q_top (Φ 0 w)) then (1 : ℝ) else 0 := by
          funext w; dsimp only [gLoc]; simp [hY_one]
        have hg_eq2 : (fun ω => if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot (le_max_left R₀ R_b) q_top
              (fun ed q => ((bells ed.1 ω).filter (fun u' => 0 < u' ∧ u' ≤ (q : ℝ))).card)) then infY ω else 0) =
            fun ω => if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot (le_max_left R₀ R_b) q_top
              (fun ed q => ((bells ed.1 ω).filter (fun u' => 0 < u' ∧ u' ≤ (q : ℝ))).card)) then (1 : ℝ) else 0 := by
          funext ω; dsimp only [infY]; simp [hY_one]
        have hE0_eq : E0 = ∫ w, (if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot (le_max_left R₀ R_b) q_top (Φ 0 w))
            then (1 : ℝ) else 0) ∂ρ := by dsimp only [E0]; rw [hg_eq1]
        have hEμ_eq : E_μ_box = ∫ ω, (if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot (le_max_left R₀ R_b) q_top
            (fun ed q => ((bells ed.1 ω).filter (fun u' => 0 < u' ∧ u' ≤ (q : ℝ))).card))
            then (1 : ℝ) else 0) ∂μ := by dsimp only [E_μ_box]; rw [hg_eq2]
        rw [hE0_eq, hEμ_eq]
        exact lt_of_le_of_lt hcl hT_cl
    have htri := abs_sub_le E0 E_μ_box μ_Pt
    have htri2 := abs_sub_le E_μ_box (∫ ω, (if indLocPerm n₀ a Pt (π β ω) then infY ω else 0) ∂μ) μ_Pt
    linarith
  have hT3_lt : (E0 - μ_Pt) ^ 2 < ε / 12 := by
    have h1 := pow_lt_pow_left₀ hE0_close (abs_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at h1
    linarith
  -- Combine via `(A - μ)^2 ≤ 3 * (A - W_loc)^2 + 3 * (W_loc - E0)^2 + 3 * (E0 - μ)^2`!
  have hper : ∀ (z₀ : X d l) (tb : BoxInj d l (r_param d l) (k_param d l)),
      ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
        (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Pt) ^ 2 ∂ρ ≤
      3 * ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
        (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - W_loc w) ^ 2 ∂ρ +
      3 * ∫ w, (W_loc w - E0) ^ 2 ∂ρ + 3 * (E0 - μ_Pt) ^ 2 := by
    intro z₀ tb
    have hpt3 : ∀ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
          (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Pt) ^ 2 ≤
        3 * (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
          (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - W_loc w) ^ 2 +
        3 * (W_loc w - E0) ^ 2 + 3 * (E0 - μ_Pt) ^ 2 := fun w => by
      have h1 : ∀ a' b' c' : ℝ, (a' + b' + c') ^ 2 ≤ 3 * a' ^ 2 + 3 * b' ^ 2 + 3 * c' ^ 2 := fun a' b' c' => by
        nlinarith [sq_nonneg (a' - b'), sq_nonneg (b' - c'), sq_nonneg (c' - a')]
      have h := h1 (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
          (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - W_loc w)
        (W_loc w - E0) (E0 - μ_Pt)
      convert h using 2; ring
    have hint_L : Integrable (fun w => (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
        (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Pt) ^ 2) ρ := by
      have hsub := ((hC1.2.2.2.1 z₀ tb).const_mul 3).add (hC2.2.2.1.const_mul 3) |>.add (integrable_const (3 * (E0 - μ_Pt) ^ 2))
      have hmeas_ptw : AEStronglyMeasurable (fun w => (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
          (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Pt) ^ 2) ρ := by
        -- Write `A - μ = (A - W_loc) + (W_loc - μ)`!
        have hAW_m : Measurable (fun w => partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
            (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt) := by
          have hendp_m : ∀ τ : Equiv.Perm (X d l), MeasurableSet {w | endp l w = τ} := fun τ => by
            have heq : ∀ w, endp l w = ((List.finRange (N l w)).map (fun i => step d l (e l w i.val))).reverse.prod := fun w => by
              dsimp only [endp]; congr 2; exact List.ext_getElem (by simp) fun _ _ _ => by simp
            have hset : {w | endp l w = τ} =
                ⋃ p : {p : Σ n : ℕ, Fin n → E d l //
                  ((List.finRange p.1).map (fun i => step d l (p.2 i))).reverse.prod = τ},
                {w | N l w = p.1.1 ∧ ∀ i : Fin p.1.1, e l w i.val = p.1.2 i} := by
              ext w; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
              constructor
              · intro h; exact ⟨⟨⟨N l w, fun i => e l w i.val⟩, by rw [← heq w]; exact h⟩, rfl, fun _ => rfl⟩
              · rintro ⟨⟨⟨n, fn⟩, hτ⟩, rfl, he⟩
                rw [heq w, ← hτ]; congr 3; funext i; exact congrArg (step d l) (he i)
            rw [hset]
            exact MeasurableSet.iUnion fun p =>
              (Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonCylinder.poisson_word_law hd0 (hT_pos l) ρ (N l) (e l) (t l) (hOrd l) (hMeas l) (hPoiss l) p.1.1 p.1.2).1
          have hloc_m : ∀ z, Measurable (fun w => localY l w z) := fun z =>
            hY_meas.comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => by
              convert hMeas l (shiftEdge z (b i)) (Set.Ioc 0 (q : ℝ)) measurableSet_Ioc using 1
              funext w; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _).symm)
          have hsum : (fun w => partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
              (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt) =
              fun w => ∑ τ : Equiv.Perm (X d l), if endp l w = τ then
                partTotalWeight τ (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
                  (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt else 0 := by funext w; simp
          rw [hsum]
          refine Finset.measurable_sum Finset.univ fun τ _ => Measurable.ite (hendp_m τ) ?_ measurable_const
          simp_rw [partTotalWeight_eq_sum_partInd]
          refine Finset.measurable_sum Finset.univ fun z _ => ?_
          split_ifs; exact measurable_const.mul (hloc_m z); exact measurable_const
        exact ((hAW_m.sub measurable_const).pow_const 2).aestronglyMeasurable
      exact Integrable.mono' hsub hmeas_ptw (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt3 w)
    have hI1 : Integrable (fun w =>
        3 * (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
          (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - W_loc w) ^ 2) ρ :=
      (hC1.2.2.2.1 z₀ tb).const_mul 3
    have hI2 : Integrable (fun w => 3 * (W_loc w - E0) ^ 2) ρ := hC2.2.2.1.const_mul 3
    have hI12 : Integrable (fun w =>
        3 * (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
          (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - W_loc w) ^ 2 +
        3 * (W_loc w - E0) ^ 2) ρ := hI1.add hI2
    have hint_R : Integrable (fun w =>
        3 * (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
          (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - W_loc w) ^ 2 +
        3 * (W_loc w - E0) ^ 2 + 3 * (E0 - μ_Pt) ^ 2) ρ := hI12.add (integrable_const _)
    have hm := integral_mono hint_L hint_R hpt3
    rw [integral_add hI12 (integrable_const _), integral_add hI1 hI2,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at hm
    exact hm
  have havg_const : ∀ c : ℝ,
      (1 / (V d l : ℝ)) * ∑ _z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun _ => c) = c := fun c => by
    have h1 : boxInjAvg d l (r_param d l) (k_param d l) (fun _ => c) = c := by
      unfold boxInjAvg; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hbi_pos.ne']
    have hcardV : Fintype.card (X d l) = V d l := by simp [X, V, ZMod.card]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]; field_simp [hV_pos.ne']
  have havg_le : (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
        ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
          (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Pt) ^ 2 ∂ρ) ≤
      3 * ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
        ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
          (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - W_loc w) ^ 2 ∂ρ)) +
      3 * (∫ w, (W_loc w - E0) ^ 2 ∂ρ) + 3 * (E0 - μ_Pt) ^ 2 := by
    calc _ ≤ (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          3 * ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
            (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - W_loc w) ^ 2 ∂ρ +
          (3 * ∫ w, (W_loc w - E0) ^ 2 ∂ρ + 3 * (E0 - μ_Pt) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z₀ _ => ?_) (by positivity)
          unfold boxInjAvg
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun tb _ => by linarith [hper z₀ tb]) (by positivity)
      _ = _ := by
          have hsum_lin : ∀ (F G : X d l → BoxInj d l (r_param d l) (k_param d l) → ℝ),
              (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb => F z₀ tb + G z₀ tb) =
              (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb => F z₀ tb) +
              (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb => G z₀ tb) := by
            intro F G; simp only [boxInjAvg, Finset.sum_add_distrib, mul_add]
          have hmul_lin : ∀ (a' : ℝ) (F : X d l → BoxInj d l (r_param d l) (k_param d l) → ℝ),
              (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb => a' * F z₀ tb) =
              a' * ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb => F z₀ tb)) := by
            intro a' F; simp_rw [boxInjAvg, ← Finset.mul_sum]; ring
          rw [hsum_lin, hmul_lin, havg_const]; ring
  linarith [havg_le, hT1_lt, hT2_le, hT3_lt]

/-- Corollary of `partTotalWeight_L2_tendsto_zero` at `j = 1, a = ![0], Y ≡ 1, u = 1/V`:
proves BOTH `cutAvg ((cutMass - η)^2) → 0` AND `1 / 8 ≤ η ∧ η ≤ 1`! -/
theorem cutMass_L2_tendsto_zero_and_eta_bounds {d : ℕ} (hd : 3 ≤ d)
    {b_0 b_q30 β : ℝ} (hβ_pos : 0 < β) (hb0_lt : b_0 < β) (hbq_lt : b_q30 < β)
    {C_p c_lam_lo : ℝ} {N_p : ℕ} (hCp : 0 < C_p)
    (hWP : ∀ (l : ℕ) (a : ℝ), N_p ≤ l → b_0 ≤ a → a ≤ β + 1 →
      WindowParamsSpec d l hd a (β + 1) C_p c_lam_lo)
    {C_30 A_30 δ_30 : ℝ} (hC30 : 0 < C_30) (hA30 : 0 < A_30) (hδ30 : 0 < δ_30) (hδ30_4 : δ_30 < 1 / 4)
    (hQ30 : ∀ a' : ℝ, b_q30 ≤ a' → a' ≤ β + 1 → ∀ (l n m : ℕ), 1 ≤ n → n ≤ m → m ≤ V d l →
      let u := (Z_fn (n : ℝ)) ^ (2 - (d : ℝ)) + (m : ℝ) / (V d l : ℝ)
      u < δ_30 → ∀ x y : X d l,
        avg d l a' (fun σ =>
          if ∃ k : ℕ, n ≤ k ∧ k ≤ m ∧ (σ : X d l → X d l)^[k] x = y ∧
            ∀ t' : ℕ, 0 < t' → t' < k → (σ : X d l → X d l)^[t'] x ≠ y
          then (1 : ℝ) else 0) ≤ C_30 * (Real.log (Real.log (1 / u))) ^ A_30 / Real.log (1 / u))
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatE d → Ω → Finset ℝ)
    (hBells_rng : ∀ ed ω, ∀ u ∈ bells ed ω, 0 < u ∧ u ≤ β)
    (hCount_meas : ∀ ed s t', Measurable (fun ω => ((bells ed ω).filter (fun u => s < u ∧ u ≤ t')).card))
    (hPoiss_μ : ∀ (n : ℕ) (edge : Fin n → LatE d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / ((k i).factorial : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (LatV d))
    (hπ_meas : ∀ t x, Measurable (fun ω => π t ω x))
    (hπ_ae : μ {ω | ¬ (∀ x y, π β ω x = y ↔
      (∃ a' : ℝ, a' ≤ β ∧
        Relation.ReflTransGen (fun (p q : ℝ × LatV d) =>
          p.1 < q.1 ∧
          (∀ e, latTouches e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < q.1 → False) ∧
          ∃ e, q.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ q.2 = latTip e) ∨ (p.2 = latTip e ∧ q.2 = e.1)))
          (0, x) (a', y) ∧
        ∀ e, latTouches e y → ∀ u ∈ bells e ω, u ≤ β → u ≤ a'))} = 0)
    (T : ℕ → ℝ) (hT_pos : ∀ l, 0 < T l) (hT_lim : Filter.Tendsto T Filter.atTop (nhds β))
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : ℕ → W0 → ℕ) (e : ∀ l, W0 → ℕ → E d l) (t : ℕ → W0 → ℕ → ℝ)
    (hOrd : ∀ l w k, k < N l w → 0 < t l w k ∧ t l w k ≤ T l ∧ ∀ j, j < k → t l w j < t l w k)
    (hMeas : ∀ l u A, MeasurableSet A →
      Measurable (fun w => ((Finset.range (N l w)).filter (fun k => e l w k = u ∧ t l w k ∈ A)).card))
    (hPoiss : ∀ l (n : ℕ) (u : Fin n → E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 (T l)) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, ((Finset.range (N l w)).filter (fun r => e l w r = u i ∧ t l w r ∈ A i)).card = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ)) :
    let free := fun ω x => ∀ k : ℕ, 0 < k → (π β ω : LatV d → LatV d)^[k] x ≠ x
    let η : ℝ := (μ {ω | free ω 0}).toReal
    (1 / 8 ≤ η ∧ η ≤ 1) ∧
    Filter.Tendsto (fun l =>
      (1 / (V d l : ℝ)) * ∑ z₀ : X d l,
        boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          avg d l (T l) (fun σ =>
            (cutMass σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) - η) ^ 2)))
      Filter.atTop (nhds 0) := by
  intro free η
  have hd0 : 0 < d := by omega
  let Pt1 : FinPart 1 :=
    ⟨{(Finset.univ : Finset (Fin 1))},
      ⟨fun B hB => by rw [Finset.mem_singleton.mp hB]; exact ⟨0, Finset.mem_univ 0⟩,
       fun i => ⟨Finset.univ, ⟨Finset.mem_singleton_self _, Finset.mem_univ i⟩,
         fun B ⟨hB, _⟩ => Finset.mem_singleton.mp hB⟩⟩⟩
  have hconv := partTotalWeight_L2_tendsto_zero (j := 1) (r := 0) hd hβ_pos hb0_lt hbq_lt hCp hWP
    hC30 hA30 hδ30 hδ30_4 hQ30 μ bells hBells_rng hCount_meas hPoiss_μ π hπ_meas hπ_ae
    T hT_pos hT_lim ρ N e t hOrd hMeas hPoiss
    (a := fun _ => (0 : LatV d)) (fun i₁ i₂ _ => Subsingleton.elim i₁ i₂)
    (b := Fin.elim0) (Y := fun _ => (1 : ℝ)) measurable_const (M := 1) zero_lt_one
    (fun _ => zero_le_one) (fun _ => le_rfl) (Or.inr fun _ => rfl)
    (u := fun l _ => 1 / (V d l : ℝ)) (fun _ _ => by positivity)
    (fun l => by
      have hcardV : Fintype.card (X d l) = V d l := by simp [X, V, ZMod.card]
      have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
      rw [Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]; field_simp [hV_pos.ne'])
    (fun ε hε => by
      have h0 : Filter.Tendsto (fun l => (1 : ℝ) / (V d l : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_V_atTop hd)
      filter_upwards [h0.eventually (Iio_mem_nhds hε)] with l hl _
      exact hl)
    Pt1
  -- Identify `μ_Pt1 = η`!
  have hfree0_meas : MeasurableSet {ω | free ω 0} := by
    have hiter_m : ∀ (m : ℕ) (x : LatV d), Measurable (fun ω => (π β ω : LatV d → LatV d)^[m] x) := by
      intro m; induction m with
      | zero => intro _; exact measurable_const
      | succ m ih =>
        intro x; haveI : MeasurableSingletonClass (LatV d) := inferInstance
        intro s _
        have hpre : (fun ω => (π β ω : LatV d → LatV d)^[m + 1] x) ⁻¹' s =
            ⋃ y : LatV d, {ω | (π β ω : LatV d → LatV d)^[m] x = y} ∩ {ω | π β ω y ∈ s} := by
          ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, Function.iterate_succ_apply']
          exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨y, hy, hs⟩ => hy ▸ hs⟩
        rw [hpre]
        exact MeasurableSet.iUnion fun y =>
          (ih x (measurableSet_singleton y)).inter (hπ_meas β y MeasurableSet.of_discrete)
    have heq : {ω | free ω 0} = ⋂ k : {k : ℕ // 0 < k}, {ω | (π β ω : LatV d → LatV d)^[k.1] 0 ≠ 0} := by
      ext ω; simp [free]
    rw [heq]
    exact MeasurableSet.iInter fun k => (hiter_m k.1 0 (measurableSet_singleton 0)).compl
  have hμ_eq_η : (∫ ω, (if (∀ i : Fin 1, free ω 0) ∧
        (Finset.univ.image (fun i : Fin 1 => Finset.univ.filter (fun k : Fin 1 =>
          ∃ m n : ℕ, (π β ω : LatV d → LatV d)^[m] 0 = (π β ω : LatV d → LatV d)^[n] 0))) = Pt1.val
      then (1 : ℝ) else 0) ∂μ) = η := by
    have hfun : (fun ω => if (∀ i : Fin 1, free ω 0) ∧
          (Finset.univ.image (fun i : Fin 1 => Finset.univ.filter (fun k : Fin 1 =>
            ∃ m n : ℕ, (π β ω : LatV d → LatV d)^[m] 0 = (π β ω : LatV d → LatV d)^[n] 0))) = Pt1.val
        then (1 : ℝ) else 0) = ({ω | free ω 0}).indicator (fun _ => (1 : ℝ)) := by
      funext ω
      have hblk : (Finset.univ.image (fun i : Fin 1 => Finset.univ.filter (fun k : Fin 1 =>
          ∃ m n : ℕ, (π β ω : LatV d → LatV d)^[m] 0 = (π β ω : LatV d → LatV d)^[n] 0))) = Pt1.val := by
        ext B; simp only [Pt1, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hfilt1 : Finset.univ.filter (fun k : Fin 1 =>
            ∃ m n : ℕ, (π β ω : LatV d → LatV d)^[m] 0 = (π β ω : LatV d → LatV d)^[n] 0) = Finset.univ := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact ⟨0, 0, rfl⟩
        exact ⟨fun ⟨_, h⟩ => h.symm.trans hfilt1, fun h => ⟨0, hfilt1.trans h.symm⟩⟩
      by_cases hf : free ω 0
      · rw [Set.indicator_of_mem hf, ite_eq_left ⟨fun _ => hf, hblk⟩]
      · rw [Set.indicator_of_notMem hf, ite_eq_right (fun h => hf (h.1 0))]
    rw [hfun, integral_indicator hfree0_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  -- Identify `partTotalWeight ... Pt1 = cutMass`!
  have hptw_eq_cm : ∀ (l : ℕ) (σ : Equiv.Perm (X d l)) (T' : Fin (k_param d l) → X d l) (hT' : Function.Injective T'),
      partTotalWeight σ T' hT' (fun z _ => shiftLat z (0 : LatV d)) (fun _ => 1 / (V d l : ℝ) * 1) Pt1 =
        cutMass σ T' hT' := by
    intro l σ T' hT'
    rw [partTotalWeight_eq_sum_partInd]
    have hshift0 : ∀ z : X d l, shiftLat z (0 : LatV d) = z := fun z => by
      funext c; simp [shiftLat]
    have hind_iff : ∀ z : X d l, partInd σ T' hT' (fun z' _ => shiftLat z' 0) Pt1 z ↔
        ∃ s : Fin (k_param d l), z ∈ inArc σ T' hT' s := fun z => by
      unfold partInd; constructor
      · rintro ⟨s, _, hmem⟩
        have hB : (partEnum Pt1 ⟨0, by simp [Pt1]⟩).val = Finset.univ :=
          Finset.mem_singleton.mp (partEnum Pt1 ⟨0, by simp [Pt1]⟩).property
        exact ⟨s ⟨0, by simp [Pt1]⟩, by simpa [hshift0] using hmem ⟨0, by simp [Pt1]⟩ 0 (hB.symm ▸ Finset.mem_univ 0)⟩
      · rintro ⟨s₀, hs₀⟩
        refine ⟨fun _ => s₀, fun b₁ b₂ _ => ?_, fun b i _ => by simpa [hshift0] using hs₀⟩
        have hcard : Pt1.val.card = 1 := by simp [Pt1]
        exact Fin.ext (by omega)
    have hsum1 : (∑ z : X d l, if partInd σ T' hT' (fun z' _ => shiftLat z' 0) Pt1 z then 1 / (V d l : ℝ) * 1 else 0) =
        ∑ s : Fin (k_param d l), ∑ z : X d l, if z ∈ inArc σ T' hT' s then 1 / (V d l : ℝ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hex : ∃ s : Fin (k_param d l), z ∈ inArc σ T' hT' s
      · rw [ite_eq_left ((hind_iff z).mpr hex), mul_one]
        rcases hex with ⟨s₀, hs₀⟩
        rw [Finset.sum_eq_single s₀]
        · exact (ite_eq_left hs₀).symm
        · intro s _ hne; exact ite_eq_right fun hs => hne (inArc_unique σ T' hT' hs hs₀)
        · intro h; exact absurd (Finset.mem_univ s₀) h
      · rw [ite_eq_right (fun h => hex ((hind_iff z).mp h))]
        symm; exact Finset.sum_eq_zero fun s _ => ite_eq_right fun hs => hex ⟨s, hs⟩
    rw [hsum1]
    unfold cutMass segWeight
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun z : X d l => z ∈ inArc σ T' hT' s) = inArc σ T' hT' s := by
      ext z; simp
    rw [hfilt, Finset.sum_const, card_inArc, nsmul_eq_mul, mul_one_div]
  have hcm_tendsto : Filter.Tendsto (fun l =>
      (1 / (V d l : ℝ)) * ∑ z₀ : X d l,
        boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          avg d l (T l) (fun σ => (cutMass σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) - η) ^ 2)))
      Filter.atTop (nhds 0) := by
    refine hconv.congr fun l => ?_
    congr 1; refine Finset.sum_congr rfl fun z₀ _ => ?_
    unfold boxInjAvg; congr 1; refine Finset.sum_congr rfl fun tb _ => ?_
    rw [hμ_eq_η]
    simp_rw [hptw_eq_cm l _ (shiftedCut tb z₀) (shiftedCut_injective tb z₀)]
    exact (integral_endp_eq_avg hd0 (hT_pos l) ρ (N l) (e l) (t l) (hOrd l) (hMeas l) (hPoiss l)
      (fun σ => (cutMass σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) - η) ^ 2) (fun _ => sq_nonneg _)).2
  -- Derive `1 / 8 ≤ η ∧ η ≤ 1`!
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]
    have h1 : μ {ω | free ω 0} ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
  have hη_ge : 1 / 8 ≤ η := by
    have hinv_k : ∀ l ≥ N_p, 1 / Real.sqrt (k_param d l : ℝ) ≤ C_p * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) :=
      fun l hl => (hWP l β hl hb0_lt.le (by linarith)).hinv_sqrt_k
    have hT_win : ∀ᶠ l in Filter.atTop, b_0 ≤ T l ∧ T l ≤ β + 1 := by
      filter_upwards [hT_lim.eventually (Ioi_mem_nhds hb0_lt), hT_lim.eventually (Iio_mem_nhds (by linarith : β < β + 1))]
        with l h1 h2; exact ⟨h1.le, h2.le⟩
    have hsmall_k : ∀ᶠ l in Filter.atTop, C_p / Real.sqrt (k_param d l : ℝ) < 1 / 32 := by
      have h0 : Filter.Tendsto (fun l => C_p * (1 / Real.sqrt (k_param d l : ℝ))) Filter.atTop (nhds 0) := by
        simpa using (tendsto_inv_sqrt_k_param_zero hd hinv_k).const_mul C_p
      filter_upwards [h0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32))] with l hl
      simpa [div_eq_mul_inv] using hl
    have hsmall_cm : ∀ᶠ l in Filter.atTop,
        (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          avg d l (T l) (fun σ => (cutMass σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) - η) ^ 2)) < 1 / 128 :=
      hcm_tendsto.eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨l, hl_Np, ⟨hTlo, hThi⟩, hsk, hscm⟩ :=
      (Filter.eventually_ge_atTop N_p |>.and (hT_win.and (hsmall_k.and hsmall_cm))).exists
    have hwp := hWP l (T l) hl_Np hTlo hThi
    have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
    have hbi_pos : 0 < (Fintype.card (BoxInj d l (r_param d l) (k_param d l)) : ℝ) :=
      Nat.cast_pos.mpr (card_boxInj_pos hwp.hr_le hwp.hkr)
    have havg_const : ∀ c : ℝ,
        (1 / (V d l : ℝ)) * ∑ _z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun _ => c) = c := fun c => by
      have h1 : boxInjAvg d l (r_param d l) (k_param d l) (fun _ => c) = c := by
        unfold boxInjAvg; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hbi_pos.ne']
      have hcardV : Fintype.card (X d l) = V d l := by simp [X, V, ZMod.card]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]; field_simp [hV_pos.ne']
    -- Pointwise: `|eta_L - η| ≤ |cutMass - eta_L| + |cutMass - η| ≤ |cutMass - eta_L| + 4*(cutMass - η)^2 + 1/16`!
    have hpt : ∀ (z₀ : X d l) (tb : BoxInj d l (r_param d l) (k_param d l)) (σ : Equiv.Perm (X d l)),
        |LocalRateAndBoxQ3.eta_L d l (T l) - η| ≤
        |cutMass σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) - LocalRateAndBoxQ3.eta_L d l (T l)| +
        4 * (cutMass σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) - η) ^ 2 + 1 / 16 := by
      intro z₀ tb σ
      set x := cutMass σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
      have h1 : |LocalRateAndBoxQ3.eta_L d l (T l) - η| ≤
          |x - LocalRateAndBoxQ3.eta_L d l (T l)| + |x - η| := by
        rw [abs_sub_comm x (LocalRateAndBoxQ3.eta_L d l (T l))]; exact abs_sub_le _ x _
      have h2 : |x - η| ≤ 4 * (x - η) ^ 2 + 1 / 16 := by
        nlinarith [sq_nonneg (2 * |x - η| - 1 / 4), sq_abs (x - η)]
      linarith
    have havg_ineq : |LocalRateAndBoxQ3.eta_L d l (T l) - η| ≤
        (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          avg d l (T l) (fun σ => |cutMass σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) - LocalRateAndBoxQ3.eta_L d l (T l)|)) +
        4 * ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          avg d l (T l) (fun σ => (cutMass σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) - η) ^ 2))) + 1 / 16 := by
      have hper : ∀ (z₀ : X d l) (tb : BoxInj d l (r_param d l) (k_param d l)), |LocalRateAndBoxQ3.eta_L d l (T l) - η| ≤
          avg d l (T l) (fun σ => |cutMass σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) - LocalRateAndBoxQ3.eta_L d l (T l)|) +
          4 * avg d l (T l) (fun σ => (cutMass σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) - η) ^ 2) + 1 / 16 := by
        intro z₀ tb
        have h1 := avg_mono d l (T l) (hT_pos l).le _ _ (hpt z₀ tb)
        rwa [avg_const, PoissonInsertion.avg_add, PoissonInsertion.avg_add, PoissonInsertion.avg_mul_const, avg_const] at h1
      calc |LocalRateAndBoxQ3.eta_L d l (T l) - η|
          = (1 / (V d l : ℝ)) * ∑ _z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l)
              (fun _ => |LocalRateAndBoxQ3.eta_L d l (T l) - η|) := (havg_const _).symm
        _ ≤ (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
              avg d l (T l) (fun σ => |cutMass σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) - LocalRateAndBoxQ3.eta_L d l (T l)|) +
              (4 * avg d l (T l) (fun σ => (cutMass σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) - η) ^ 2) + 1 / 16)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z₀ _ => ?_) (by positivity)
            unfold boxInjAvg
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun tb _ => by linarith [hper z₀ tb]) (by positivity)
        _ = _ := by
            have hlin : ∀ F G : X d l → BoxInj d l (r_param d l) (k_param d l) → ℝ, ∀ c : ℝ,
                (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb => F z₀ tb + (4 * G z₀ tb + c)) =
                (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb => F z₀ tb) +
                4 * ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb => G z₀ tb)) + c := by
              intro F G c
              have hsum_lin : ∀ (A B : X d l → BoxInj d l (r_param d l) (k_param d l) → ℝ),
                  (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb => A z₀ tb + B z₀ tb) =
                  (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb => A z₀ tb) +
                  (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb => B z₀ tb) := by
                intro A B; simp only [boxInjAvg, Finset.sum_add_distrib, mul_add]
              have hmul_lin : ∀ (a' : ℝ) (A : X d l → BoxInj d l (r_param d l) (k_param d l) → ℝ),
                  (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb => a' * A z₀ tb) =
                  a' * ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb => A z₀ tb)) := by
                intro a' A; simp_rw [boxInjAvg, ← Finset.mul_sum]; ring
              rw [hsum_lin, hsum_lin, hmul_lin, havg_const]; ring
            exact hlin _ _ _
    have hdiff_le : |LocalRateAndBoxQ3.eta_L d l (T l) - η| < 1 / 8 := by
      linarith [havg_ineq, hwp.hmass, hsk, hscm]
    have hlo := (abs_lt.mp hdiff_le).2
    linarith [hwp.heta_lo]
  exact ⟨⟨hη_ge, hη_le1⟩, hcm_tendsto⟩

end PartTotalWeightConvergence

end

end TothWeightedMultipleArcs.AsymptoticAssembly
