import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BridgeDefs
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.SpectralEwCr
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.SpectralDyadicCount

/-
Spectral truncation and short-cycle count bounds (Ch. 23, sections 2-3):
- (Ar6): Expected cycle count bound via Cooling.all_cells with q' = 3.
- (Ar3)-(Ar4): Dyadic open-box and periodic torus per-irrep eigenvalue counting.
- (Fn2)-(Fn5), (Cr3)-(Cr4), (Ew4), (Ar5): Low-degree VPerm truncation of
  the right-translated heat kernel averaged over the pointwise stabilizer stab r.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Filter Topology Matrix
open scoped Classical ComplexOrder

/-! ### Part 1: `(Ar6)` expected total cycle count bound -/

private lemma uScale_pos {β : ℕ → ℝ} (hβ : ∀ l, 0 < β l) (l : ℕ) : 0 < uScale β l := by
  unfold uScale
  exact lt_min zero_lt_one (div_pos (hβ l) (sq_pos_of_pos (R_pos l)))

private lemma uScale_le_one (β : ℕ → ℝ) (l : ℕ) : uScale β l ≤ 1 :=
  min_le_left _ _

private lemma V_ge_27 (l : ℕ) : 27 ≤ V l := by
  unfold V
  have h : 3 ≤ l + 3 := by omega
  calc 27 = 3 ^ 3 := by norm_num
    _ ≤ (l + 3) ^ 3 := Nat.pow_le_pow_left h 3

private lemma one_le_log_V (l : ℕ) : 1 ≤ Real.log (V l : ℝ) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast V_pos l)]
  have h27 : (27 : ℝ) ≤ (V l : ℝ) := by exact_mod_cast V_ge_27 l
  linarith [Real.exp_one_lt_d9]

private lemma V_eq_R_cube (l : ℕ) : (V l : ℝ) = (R l) ^ 3 := by
  unfold V R; push_cast; rfl

private lemma bg_three_pow_cyc_eq_trace (l : ℕ) [NeZero (l + 3)] (t : ℝ) :
    bg l t (fun σ => (3 : ℝ) ^ (cycCount σ)) =
      Matrix.trace (FDD.hk (FCT.GW 2 (FSM.tau (l + 3))) t) := by
  have hrep := FCT.tr_rep 2 (l + 3) t
  have htot : tot l t (fun σ => (3 : ℝ) ^ (cycCount σ)) =
      FSM.totf (FSM.tau (l + 3)) (t / 2)
        (fun σ => ∑ w : FCT.Wd (FSM.Tor (l + 3)) 2, if w ∘ ⇑σ = w then (1 : ℝ) else 0) := by
    unfold tot FSM.totf
    refine tsum_congr fun n => congrArg _ (Finset.sum_congr (by congr 1) fun e _ => ?_)
    have htilt := Cooling.tilt_eq 2 (net e)
    have h3 : Cooling.tilt 2 (net e) = (3 : ℝ) ^ (cycCount (net e)) := by
      unfold Cooling.tilt
      rw [← Real.rpow_natCast, ← sum_inv_len_eq_cycCount (net e),
        Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 3)]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [len_eq_minimalPeriod]; norm_num
    exact h3.symm.trans htilt
  have htr : Matrix.trace (FDD.hk (FCT.GW 2 (FSM.tau (l + 3))) t) =
      ∑ w : FCT.Wd (FSM.Tor (l + 3)) 2, FDD.hk (FCT.GW 2 (FSM.tau (l + 3))) t w w := by
    unfold Matrix.trace Matrix.diag
    exact Finset.sum_congr (by congr 1) fun _ _ => rfl
  rw [htr, ← hrep]
  unfold bg
  have hV_eq : (V l : ℝ) = (((l + 3) ^ 3 : ℕ) : ℝ) := rfl
  rw [hV_eq, htot]

/-- `(Ar6)`: Under `Ar β`, the expected total cycle count is `O(u^{-3/2} (log V)^{5/2})`. -/
theorem short_cycle_count_bound
    (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (har : Ar β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l in atTop,
      av0 l (β l) (fun σ => (cycCount σ : ℝ)) ≤
        C * (uScale β l) ^ (-(3 : ℝ) / 2) * (Real.log (V l)) ^ ((5 : ℝ) / 2) := by
  let M : ℕ → ℕ := fun l =>
    Nat.floor (Real.sqrt (221184 * Real.log (V l : ℝ) / uScale β l)) + 1
  -- Under `Ar β`, `(221184 * log V / (u * R^2)) → 0`, hence `2 * M l ≤ l + 3` eventually.
  have hsmall_sq : Tendsto (fun l => 221184 * Real.log (V l : ℝ) / (uScale β l * (R l) ^ 2))
      atTop (nhds 0) := by
    have hcube : Tendsto (fun l => (221184 * Real.log (V l : ℝ) / (uScale β l * (R l) ^ 2)) ^ 3)
        atTop (nhds 0) := by
      have hhar' : Tendsto (fun l => (221184 : ℝ) ^ 3 *
          ((uScale β l) ^ (-(11 : ℝ) / 2) * (Real.log (V l : ℝ)) ^ 8 / (V l : ℝ))) atTop (nhds 0) := by
        simpa [uScale] using har.const_mul ((221184 : ℝ) ^ 3)
      refine squeeze_zero (fun l => by
          have hu := uScale_pos hβ l
          have hl := one_le_log_V l
          have hR := R_pos l
          positivity) (fun l => ?_) hhar'
      have hu := uScale_pos hβ l
      have hu1 := uScale_le_one β l
      have hlog1 := one_le_log_V l
      have hVpos : (0 : ℝ) < (V l : ℝ) := by exact_mod_cast V_pos l
      have hV1 : (1 : ℝ) ≤ (V l : ℝ) := by
        have := V_ge_27 l; exact_mod_cast (by omega : 1 ≤ V l)
      have hRpos := R_pos l
      have hpow : (221184 * Real.log (V l : ℝ) / (uScale β l * (R l) ^ 2)) ^ 3 =
          (221184 : ℝ) ^ 3 * ((uScale β l) ^ (-(3 : ℝ)) * (Real.log (V l : ℝ)) ^ 3 / (V l : ℝ) ^ 2) := by
        rw [div_pow, mul_pow, mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul,
          ← V_eq_R_cube l, Real.rpow_neg hu.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        field_simp [hu.ne', hVpos.ne']
      rw [hpow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hu_cmp : (uScale β l) ^ (-(3 : ℝ)) ≤ (uScale β l) ^ (-(11 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num)
      have hlog_cmp : (Real.log (V l : ℝ)) ^ 3 ≤ (Real.log (V l : ℝ)) ^ 8 :=
        pow_le_pow_right₀ hlog1 (by norm_num)
      have hV_cmp : (V l : ℝ) ≤ (V l : ℝ) ^ 2 := by nlinarith
      calc (uScale β l) ^ (-(3 : ℝ)) * (Real.log (V l : ℝ)) ^ 3 / (V l : ℝ) ^ 2
          ≤ (uScale β l) ^ (-(3 : ℝ)) * (Real.log (V l : ℝ)) ^ 3 / (V l : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hVpos hV_cmp
        _ ≤ (uScale β l) ^ (-(11 : ℝ) / 2) * (Real.log (V l : ℝ)) ^ 8 / (V l : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul hu_cmp hlog_cmp (by positivity) (by positivity)) hVpos.le
    rw [Metric.tendsto_atTop] at hcube ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcube (ε ^ 3) (pow_pos hε 3)
    refine ⟨N, fun n hn => ?_⟩
    have hnn : 0 ≤ 221184 * Real.log (V n : ℝ) / (uScale β n * (R n) ^ 2) := by
      have hu := uScale_pos hβ n
      have hl := one_le_log_V n
      have hR := R_pos n
      positivity
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hnn 3)] at hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact lt_of_pow_lt_pow_left₀ 3 hε.le hlt
  have h2M : ∀ᶠ l in atTop, 2 * M l ≤ l + 3 := by
    filter_upwards [hsmall_sq.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num)),
      eventually_ge_atTop 1] with l hl hge1
    have hRpos := R_pos l
    have hR4 : (4 : ℝ) ≤ R l := by unfold R; exact_mod_cast (by omega : 4 ≤ l + 3)
    have hsq_le : Real.sqrt (221184 * Real.log (V l : ℝ) / uScale β l) ≤ R l / 4 := by
      have h1 : 221184 * Real.log (V l : ℝ) / uScale β l ≤ (R l / 4) ^ 2 := by
        have hu := uScale_pos hβ l
        have hlt' : 221184 * Real.log (V l : ℝ) / (uScale β l * (R l) ^ 2) < 1 / 16 := hl
        rw [div_lt_iff₀ (by positivity)] at hlt'
        rw [div_le_iff₀ hu]
        nlinarith
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith))
    have hM_le : (M l : ℝ) ≤ R l / 4 + 1 := by
      dsimp only [M]; push_cast
      have hfl := Nat.floor_le (Real.sqrt_nonneg (221184 * Real.log (V l : ℝ) / uScale β l))
      linarith
    have h2M_R : ((2 * M l : ℕ) : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by
      have hR_eq : ((l + 3 : ℕ) : ℝ) = R l := by unfold R; push_cast; rfl
      rw [hR_eq]; push_cast; linarith
    exact_mod_cast h2M_R
  -- Explicit constant for `(Ar6)`
  refine ⟨3 * (48 * (221184 : ℝ) ^ ((3 : ℝ) / 2) + 1), by positivity, ?_⟩
  filter_upwards [h2M] with l hM_le
  haveI : NeZero (l + 3) := ⟨by omega⟩
  haveI : NeZero (M l) := ⟨by dsimp only [M]; omega⟩
  have hβ_pos := hβ l
  have hu := uScale_pos hβ l
  have hu1 := uScale_le_one β l
  have hlog1 := one_le_log_V l
  have hVpos : (0 : ℝ) < (V l : ℝ) := by exact_mod_cast V_pos l
  have hRpos := R_pos l
  -- Check the cell-contraction hypothesis `hc` of `Cooling.all_cells 2 (l + 3) (M l)`
  have hhc : (1 + 3 * (2 : ℝ) * ((l + 3 : ℕ) : ℝ) ^ 3) *
      Real.exp (-(β l * (M l : ℝ) ^ 2 / (18432 * (2 + 1) * ((l + 3 : ℕ) : ℝ) ^ 2))) ≤ 1 / 2 := by
    have hM_ge : Real.sqrt (221184 * Real.log (V l : ℝ) / uScale β l) ≤ (M l : ℝ) := by
      dsimp only [M]; push_cast
      exact (Nat.lt_floor_add_one _).le
    have hM_sq : 221184 * Real.log (V l : ℝ) / uScale β l ≤ (M l : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hM_ge 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hR_cast : ((l + 3 : ℕ) : ℝ) = R l := by unfold R; push_cast; rfl
    have hV_cast : ((l + 3 : ℕ) : ℝ) ^ 3 = (V l : ℝ) := by rw [hR_cast, V_eq_R_cube l]
    rw [hV_cast, hR_cast]
    have hu_le_ratio : uScale β l ≤ β l / (R l) ^ 2 := min_le_right _ _
    have hexp_arg : 4 * Real.log (V l : ℝ) ≤
        β l * (M l : ℝ) ^ 2 / (18432 * (2 + 1) * (R l) ^ 2) := by
      have h1 : β l * (M l : ℝ) ^ 2 / (18432 * (2 + 1) * (R l) ^ 2) =
          (β l / (R l) ^ 2) * (M l : ℝ) ^ 2 / 55296 := by ring
      rw [h1]
      have h2 : uScale β l * (221184 * Real.log (V l : ℝ) / uScale β l) ≤
          (β l / (R l) ^ 2) * (M l : ℝ) ^ 2 :=
        mul_le_mul hu_le_ratio hM_sq (by positivity) (by positivity)
      rw [mul_div_cancel₀ _ hu.ne'] at h2
      linarith
    have hexp_le : Real.exp (-(β l * (M l : ℝ) ^ 2 / (18432 * (2 + 1) * (R l) ^ 2))) ≤
        ((V l : ℝ) ^ 4)⁻¹ := by
      calc Real.exp (-(β l * (M l : ℝ) ^ 2 / (18432 * (2 + 1) * (R l) ^ 2)))
          ≤ Real.exp (-(4 * Real.log (V l : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log ((V l : ℝ) ^ 4)))⁻¹ := by
            rw [Real.exp_neg, Real.log_pow]; norm_num
        _ = ((V l : ℝ) ^ 4)⁻¹ := by rw [Real.exp_log (by positivity)]
    have h27 : (27 : ℝ) ≤ (V l : ℝ) := by exact_mod_cast V_ge_27 l
    calc (1 + 3 * 2 * (V l : ℝ)) * Real.exp (-(β l * (M l : ℝ) ^ 2 / (18432 * (2 + 1) * (R l) ^ 2)))
        ≤ (7 * (V l : ℝ)) * ((V l : ℝ) ^ 4)⁻¹ :=
          mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by positivity)
      _ = 7 / (V l : ℝ) ^ 3 := by field_simp [hVpos.ne']
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          have h3 : (27 : ℝ) ^ 3 ≤ (V l : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h27 3
          nlinarith
  have hcells := Cooling.all_cells 2 (l + 3) (M l) hM_le hβ_pos.le hhc
  rw [← bg_three_pow_cyc_eq_trace l (β l)] at hcells
  have hV_cast : ((l + 3 : ℕ) : ℝ) ^ 3 = (V l : ℝ) := by unfold V; push_cast; rfl
  rw [hV_cast] at hcells
  -- Jensen inequality on `exp (log (3/2) * cycCount)` under `Ferro_prob l (β l)`
  have hbg_ge1 : 1 ≤ bg l (β l) wt0 := bg_wt0_ge_one l hβ_pos.le
  have hbg_pos : 0 < bg l (β l) wt0 := lt_of_lt_of_le zero_lt_one hbg_ge1
  have hav_eq : av0 l (β l) (fun σ => (cycCount σ : ℝ)) =
      ∑ σ : Equiv.Perm (X l), Ferro_prob l (β l) σ * (cycCount σ : ℝ) := by
    unfold av0 Ferro_prob
    rw [bg_eq_sum_p0, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => by ring
  have hjensen := convexOn_exp.map_sum_le
    (t := (Finset.univ : Finset (Equiv.Perm (X l))))
    (w := Ferro_prob l (β l))
    (p := fun σ => Real.log (3 / 2 : ℝ) * (cycCount σ : ℝ))
    (fun σ _ => Ferro_prob_nonneg l hβ_pos.le σ)
    (Ferro_prob_sum_eq_one l hβ_pos.le)
    (fun _ _ => Set.mem_univ _)
  have hsum_lhs : ∑ σ : Equiv.Perm (X l),
      Ferro_prob l (β l) σ • (Real.log (3 / 2 : ℝ) * (cycCount σ : ℝ)) =
      Real.log (3 / 2 : ℝ) * av0 l (β l) (fun σ => (cycCount σ : ℝ)) := by
    rw [hav_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by simp only [smul_eq_mul]; ring
  have hsum_rhs : ∑ σ : Equiv.Perm (X l),
      Ferro_prob l (β l) σ • Real.exp (Real.log (3 / 2 : ℝ) * (cycCount σ : ℝ)) ≤
      ((V l : ℝ) + 1) ^ (M l ^ 3 * (2 + 1)) * 2 := by
    have hterm : ∀ σ : Equiv.Perm (X l),
        Ferro_prob l (β l) σ • Real.exp (Real.log (3 / 2 : ℝ) * (cycCount σ : ℝ)) =
        p0 l (β l) σ * (3 : ℝ) ^ (cycCount σ) / bg l (β l) wt0 := fun σ => by
      simp only [smul_eq_mul, Ferro_prob]
      rw [mul_comm (Real.log (3 / 2 : ℝ)), Real.exp_nat_mul, Real.exp_log (by norm_num),
        wt0_eq_two_pow_cyc]
      have h32 : (2 : ℝ) ^ (cycCount σ) * (3 / 2 : ℝ) ^ (cycCount σ) = (3 : ℝ) ^ (cycCount σ) := by
        rw [← mul_pow]; norm_num
      calc p0 l (β l) σ * (2 : ℝ) ^ (cycCount σ) / bg l (β l) wt0 * (3 / 2 : ℝ) ^ (cycCount σ)
          = p0 l (β l) σ * ((2 : ℝ) ^ (cycCount σ) * (3 / 2 : ℝ) ^ (cycCount σ)) / bg l (β l) wt0 := by ring
        _ = _ := by rw [h32]
    simp_rw [hterm, ← Finset.sum_div, ← bg_eq_sum_p0]
    exact (div_le_self (bg_eq_sum_p0 l (β l) _ ▸ Finset.sum_nonneg fun σ _ =>
      mul_nonneg (p0_nonneg l hβ_pos.le σ) (by positivity)) hbg_ge1).trans hcells
  rw [hsum_lhs] at hjensen
  have hlog_bd : Real.log (3 / 2 : ℝ) * av0 l (β l) (fun σ => (cycCount σ : ℝ)) ≤
      ((M l ^ 3 * 3 : ℕ) : ℝ) * Real.log ((V l : ℝ) + 1) + Real.log 2 := by
    have h1 := Real.log_le_log (Real.exp_pos _) (hjensen.trans hsum_rhs)
    rw [Real.log_exp, Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h1
    exact h1
  -- Bound `M l`, `log (V l + 1)`, and `log (3/2) ≥ 1/3`
  have hlog32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    linarith
  have hM_up : (M l : ℝ) ≤ 2 * Real.sqrt (221184 * Real.log (V l : ℝ) / uScale β l) := by
    have hge1 : (1 : ℝ) ≤ Real.sqrt (221184 * Real.log (V l : ℝ) / uScale β l) := by
      rw [Real.one_le_sqrt, one_le_div hu]; linarith
    dsimp only [M]; push_cast
    linarith [Nat.floor_le (Real.sqrt_nonneg (221184 * Real.log (V l : ℝ) / uScale β l))]
  have hM_cube : (M l : ℝ) ^ 3 ≤
      8 * (221184 : ℝ) ^ ((3 : ℝ) / 2) * (uScale β l) ^ (-(3 : ℝ) / 2) *
        (Real.log (V l : ℝ)) ^ ((3 : ℝ) / 2) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_up 3
    have hsq3 : (Real.sqrt (221184 * Real.log (V l : ℝ) / uScale β l)) ^ 3 =
        (221184 : ℝ) ^ ((3 : ℝ) / 2) * (uScale β l) ^ (-(3 : ℝ) / 2) *
          (Real.log (V l : ℝ)) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (3 : ℕ) = (3 : ℝ) / 2 by norm_num,
        Real.div_rpow (by positivity) hu.le, Real.mul_rpow (by norm_num) (by linarith),
        div_eq_mul_inv, ← Real.rpow_neg hu.le, neg_div]
      ring
    rw [mul_pow, hsq3] at h1
    linarith
  have hlogV1 : Real.log ((V l : ℝ) + 1) ≤ 2 * Real.log (V l : ℝ) := by
    have h27 : (27 : ℝ) ≤ (V l : ℝ) := by exact_mod_cast V_ge_27 l
    have h1 : (V l : ℝ) + 1 ≤ (V l : ℝ) ^ (2 : ℕ) := by nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at h2
  have hlog2 : Real.log 2 ≤ (uScale β l) ^ (-(3 : ℝ) / 2) * (Real.log (V l : ℝ)) ^ ((5 : ℝ) / 2) := by
    have h2V : Real.log 2 ≤ Real.log (V l : ℝ) := by
      have h27 : (27 : ℝ) ≤ (V l : ℝ) := by exact_mod_cast V_ge_27 l
      exact Real.log_le_log (by norm_num) (by linarith)
    have hu_ge1 : (1 : ℝ) ≤ (uScale β l) ^ (-(3 : ℝ) / 2) := by
      rw [neg_div, Real.rpow_neg hu.le, one_le_inv₀ (by positivity)]
      exact Real.rpow_le_one hu.le hu1 (by norm_num)
    have hlog_ge : Real.log (V l : ℝ) ≤ (Real.log (V l : ℝ)) ^ ((5 : ℝ) / 2) := by
      conv_lhs => rw [← Real.rpow_one (Real.log (V l : ℝ))]
      exact Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
    nlinarith
  have hlog52 : (Real.log (V l : ℝ)) ^ ((3 : ℝ) / 2) * Real.log (V l : ℝ) =
      (Real.log (V l : ℝ)) ^ ((5 : ℝ) / 2) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (Real.log (V l : ℝ))]
    rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
  have hmain : ((M l ^ 3 * 3 : ℕ) : ℝ) * Real.log ((V l : ℝ) + 1) ≤
      48 * (221184 : ℝ) ^ ((3 : ℝ) / 2) * (uScale β l) ^ (-(3 : ℝ) / 2) *
        (Real.log (V l : ℝ)) ^ ((5 : ℝ) / 2) := by
    have hcast : ((M l ^ 3 * 3 : ℕ) : ℝ) = 3 * (M l : ℝ) ^ 3 := by push_cast; ring
    rw [hcast]
    calc 3 * (M l : ℝ) ^ 3 * Real.log ((V l : ℝ) + 1)
        ≤ 3 * (8 * (221184 : ℝ) ^ ((3 : ℝ) / 2) * (uScale β l) ^ (-(3 : ℝ) / 2) *
            (Real.log (V l : ℝ)) ^ ((3 : ℝ) / 2)) * (2 * Real.log (V l : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hM_cube (by norm_num)) hlogV1
            (Real.log_nonneg (by linarith)) (by positivity)
      _ = 48 * (221184 : ℝ) ^ ((3 : ℝ) / 2) * (uScale β l) ^ (-(3 : ℝ) / 2) *
            ((Real.log (V l : ℝ)) ^ ((3 : ℝ) / 2) * Real.log (V l : ℝ)) := by ring
      _ = _ := by rw [hlog52]
  have hav_nn : 0 ≤ av0 l (β l) (fun σ => (cycCount σ : ℝ)) := by
    rw [hav_eq]
    exact Finset.sum_nonneg fun σ _ => mul_nonneg (Ferro_prob_nonneg l hβ_pos.le σ) (Nat.cast_nonneg _)
  nlinarith

/-! ### Part 2: Heat-kernel Fourier coefficients, `Q2_prob` & root-orbit averaging -/

/-- Exact matrix-exponential identity for the torus heat kernel on any representation `ρ`:
`∑ σ, p0 l v σ • ρ(σ) = hermFunc (evalAlg_isHermitian ρ (torusLapAlg_symm l)) (exp (-v * ·))`. -/
private lemma sum_p0_smul_mat_eq_hermFunc (l : ℕ) (v : ℝ) (ρ : URep (Equiv.Perm (X l))) :
    (∑ σ : Equiv.Perm (X l), (p0 l v σ : ℂ) • ρ.mat σ) =
      hermFunc (URep.evalAlg_isHermitian ρ (torusLapAlg_symm l)) (fun x => Real.exp (-v * x)) := by
  let A : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ := ∑ e : E l, ρ.mat (step e)
  have hnet_pow : ∀ n : ℕ, (∑ e : Fin n → E l, ρ.mat (net e)) = A ^ n := by
    intro n; induction n with
    | zero =>
      simp only [pow_zero, net, List.finRange_zero, List.foldl_nil, Fintype.sum_unique, ρ.map_one]
    | succ n ih =>
      let eqv : (E l × (Fin n → E l)) ≃ (Fin (n + 1) → E l) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => E l)
      rw [← Fintype.sum_equiv eqv (fun p : E l × (Fin n → E l) => ρ.mat (net p.2) * ρ.mat (step p.1)) _ (fun p => ?_)]
      · rw [Fintype.sum_prod_type, pow_succ]
        simp_rw [← Finset.sum_mul, ih]
        rw [← Finset.mul_sum]
      · have hnet : net (eqv p) = net p.2 * step p.1 := by
          change (List.finRange (n + 1)).foldl (fun a i => a.trans (step (eqv p i))) 1 =
            ((List.finRange n).foldl (fun a i => a.trans (step (p.2 i))) 1) * step p.1
          rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
          have h1 : (1 : Equiv.Perm (X l)).trans (step (eqv p 0)) = step p.1 :=
            Equiv.ext fun _ => rfl
          have hfn_eq : (fun (b : Equiv.Perm (X l)) (i : Fin n) => b.trans (step (eqv p i.succ))) =
              (fun b i => b.trans (step (p.2 i))) := rfl
          have hfold : ∀ (a : Equiv.Perm (X l)) (L : List (Fin n)),
              L.foldl (fun b i => b.trans (step (p.2 i))) a =
                (L.foldl (fun b i => b.trans (step (p.2 i))) 1) * a := by
            intro a L; induction L generalizing a with
            | nil => ext x; simp
            | cons hd tl ihL =>
              simp only [List.foldl_cons]
              have ha1 : a.trans (step (p.2 hd)) = step (p.2 hd) * a := rfl
              have h1s : (1 : Equiv.Perm (X l)).trans (step (p.2 hd)) = step (p.2 hd) :=
                Equiv.ext fun _ => rfl
              rw [ha1, h1s, ihL (step (p.2 hd) * a), ihL (step (p.2 hd)), mul_assoc]
          rw [hfn_eq, hfold, h1]
        rw [hnet, ρ.map_mul]
  have hH_eq : (-v : ℂ) • URep.evalAlg ρ (torusLapAlg l) =
      ((-(3 * (V l : ℝ) * v / 2) : ℝ) : ℂ) • (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) +
        (((v / 2 : ℝ) : ℂ)) • A := by
    rw [torusLapAlg, evalAlg_graphLapAlg]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_E l, nsmul_eq_mul, A, step, ← Finset.mul_sum]
    push_cast
    ring
  rw [hermFunc_exp, hH_eq]
  have hcomm : Commute (((-(3 * (V l : ℝ) * v / 2) : ℝ) : ℂ) • (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ))
      (((v / 2 : ℝ) : ℂ) • A) :=
    (Commute.one_left A).smul_left _ |>.smul_right _
  rw [Matrix.exp_add_of_commute _ _ hcomm]
  have hexp1 : NormedSpace.exp (((-(3 * (V l : ℝ) * v / 2) : ℝ) : ℂ) • (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) =
      ((Real.exp (-3 * (V l : ℝ) * v / 2) : ℝ) : ℂ) • (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal, ← Matrix.diagonal_smul]
    congr 1; funext i
    simp [Pi.coe_exp, Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
    congr 1; push_cast; ring
  rw [hexp1, smul_mul_assoc, Matrix.one_mul]
  -- Entrywise summability of the heat-kernel series
  have hsummC_all : ∀ (i j : Fin ρ.dim), Summable fun n : ℕ =>
      (((v / 2) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * ∑ e : Fin n → E l, ρ.mat (net e) i j := by
    intro i j
    have hbd : Summable fun n : ℕ => (|v| / 2 * (3 * (V l : ℝ))) ^ n / (n.factorial : ℝ) :=
      Real.summable_pow_div_factorial _
    refine Summable.of_norm_bounded hbd fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial),
      mul_pow, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hunit : ∀ σ : Equiv.Perm (X l), ‖ρ.mat σ i j‖ ≤ 1 := fun σ => by
      have h1 := congrArg (fun M : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ => M j j) (ρ.unitary σ)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hre1 : ∑ r : Fin ρ.dim, ‖ρ.mat σ r j‖ ^ 2 = 1 := by
        have h2 : ∑ r : Fin ρ.dim, star (ρ.mat σ r j) * ρ.mat σ r j = (1 : ℂ) := h1
        have h3 : (((∑ r : Fin ρ.dim, ‖ρ.mat σ r j‖ ^ 2 : ℝ) : ℂ)) = ((1 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum, Complex.ofReal_one, ← h2]
          refine Finset.sum_congr rfl fun r _ => by
            rw [← complex_mul_star_eq_norm_sq, mul_comm]
        exact Complex.ofReal_injective h3
      have hle : ‖ρ.mat σ i j‖ ^ 2 ≤ 1 := by
        rw [← hre1]
        exact Finset.single_le_sum (f := fun r => ‖ρ.mat σ r j‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [norm_nonneg (ρ.mat σ i j)]
    calc ‖∑ e : Fin n → E l, ρ.mat (net e) i j‖
        ≤ ∑ e : Fin n → E l, ‖ρ.mat (net e) i j‖ := norm_sum_le _ _
      _ ≤ ∑ _e : Fin n → E l, (1 : ℝ) := Finset.sum_le_sum fun e _ => hunit _
      _ = (3 * (V l : ℝ)) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_E l, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  -- Compare entrywise using `bg_eq_sum_p0` and `NormedSpace.exp_eq_tsum`
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  have hexpA : (NormedSpace.exp (((v / 2 : ℝ) : ℂ) • A)) i j =
      ∑' n : ℕ, (((v / 2) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * (A ^ n) i j := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    have hsummM : Summable fun n : ℕ =>
        ((n.factorial : ℂ)⁻¹) • ((((v / 2 : ℝ) : ℂ) • A) ^ n) := by
      change Summable fun n : ℕ =>
        (fun (r c : Fin ρ.dim) => (((n.factorial : ℂ)⁻¹) • ((((v / 2 : ℝ) : ℂ) • A) ^ n)) r c)
      rw [Pi.summable]; intro r
      rw [Pi.summable]; intro c
      refine (hsummC_all r c).congr fun n => ?_
      simp only [smul_pow, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_natCast]
      rw [← hnet_pow n, Matrix.sum_apply]
      ring
    let proj : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ρ.dim => ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ρ.dim => Fin ρ.dim → ℂ) i)
    have hts := (hsummM.hasSum.map proj proj.continuous).tsum_eq
    change proj (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • ((((v / 2 : ℝ) : ℂ) • A) ^ n)) = _
    rw [← hts]
    refine tsum_congr fun n => ?_
    change (((n.factorial : ℂ)⁻¹) • ((((v / 2 : ℝ) : ℂ) • A) ^ n)) i j = _
    simp only [smul_pow, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    ring
  rw [hexpA]
  have hL : ∑ σ : Equiv.Perm (X l), ((p0 l v σ : ℂ) • ρ.mat σ) i j =
      ((Real.exp (-3 * (V l : ℝ) * v / 2) : ℝ) : ℂ) *
        ∑' n : ℕ, (((v / 2) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) *
          (∑ e : Fin n → E l, ρ.mat (net e) i j) := by
    have hre : (∑ σ : Equiv.Perm (X l), p0 l v σ * (ρ.mat σ i j).re) =
        Real.exp (-3 * (V l : ℝ) * v / 2) *
          ∑' n : ℕ, (v / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E l, (ρ.mat (net e) i j).re := by
      rw [← bg_eq_sum_p0 l v (fun σ => (ρ.mat σ i j).re)]; rfl
    have him : (∑ σ : Equiv.Perm (X l), p0 l v σ * (ρ.mat σ i j).im) =
        Real.exp (-3 * (V l : ℝ) * v / 2) *
          ∑' n : ℕ, (v / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E l, (ρ.mat (net e) i j).im := by
      rw [← bg_eq_sum_p0 l v (fun σ => (ρ.mat σ i j).im)]; rfl
    have hsummC := hsummC_all i j
    apply Complex.ext
    · simp only [Matrix.smul_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre]; congr 1
      change _ = Complex.reCLM _
      rw [← (hsummC.hasSum.map Complex.reCLM Complex.reCLM.continuous).tsum_eq]
      refine tsum_congr fun n => ?_
      change _ = ((((v / 2) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * ∑ e : Fin n → E l, ρ.mat (net e) i j).re
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
    · simp only [Matrix.smul_apply, smul_eq_mul, Complex.im_sum, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [him]; congr 1
      change _ = Complex.imCLM _
      rw [← (hsummC.hasSum.map Complex.imCLM Complex.imCLM.continuous).tsum_eq]
      refine tsum_congr fun n => ?_
      change _ = ((((v / 2) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * ∑ e : Fin n → E l, ρ.mat (net e) i j).im
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.im_sum]
  rw [hL]
  congr 1
  refine tsum_congr fun n => ?_
  rw [← hnet_pow n, Matrix.sum_apply]

/-- Fourier coefficient of `L_heat l v` at any irrep `ρ`. -/
private lemma fourierCoeff_L_heat (l : ℕ) (v : ℝ) (ρ : URep (Equiv.Perm (X l))) :
    URep.fourierCoeff ρ (fun σ => (L_heat l v σ : ℂ)) =
      ((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) •
        hermFunc (URep.evalAlg_isHermitian ρ (torusLapAlg_symm l)) (fun x => Real.exp (-v * x)) := by
  unfold URep.fourierCoeff L_heat
  have hG : (Fintype.card (Equiv.Perm (X l)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← sum_p0_smul_mat_eq_hermFunc l v ρ, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  push_cast
  field_simp [hG]

/-- Peter-Weyl expansion of `conjAvg r (fun σ => L_heat l v (σ * W))`. -/
private lemma conjAvg_L_heat_eq_sum {l b : ℕ} (v : ℝ) (r : Fin b → X l)
    (W π : Equiv.Perm (X l)) :
    conjAvg r (fun σ => L_heat l v (σ * W)) π =
      ∑ k : Fin (URep.irrCount (Equiv.Perm (X l))),
        (URep.matEntry (URep.irrRep (Equiv.Perm (X l)) k)
          (URep.conjAvgMat (URep.irrRep (Equiv.Perm (X l)) k) (stab r)
            (((Real.sqrt ((URep.irrRep (Equiv.Perm (X l)) k).dim : ℝ) : ℝ) : ℂ) •
              (hermFunc (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k)
                (torusLapAlg_symm l)) (fun x => Real.exp (-v * x)) *
                ((URep.irrRep (Equiv.Perm (X l)) k).mat W)ᴴ))) π).re := by
  unfold conjAvg
  have hterm : ∀ γ : stab r,
      L_heat l v (γ.1 * π * γ.1⁻¹ * W) =
      ∑ k : Fin (URep.irrCount (Equiv.Perm (X l))),
        (URep.matEntry (URep.irrRep (Equiv.Perm (X l)) k)
          (((URep.irrRep (Equiv.Perm (X l)) k).mat γ.1)ᴴ *
            (((Real.sqrt ((URep.irrRep (Equiv.Perm (X l)) k).dim : ℝ) : ℝ) : ℂ) •
              (hermFunc (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k)
                (torusLapAlg_symm l)) (fun x => Real.exp (-v * x)) *
                ((URep.irrRep (Equiv.Perm (X l)) k).mat W)ᴴ)) *
            (URep.irrRep (Equiv.Perm (X l)) k).mat γ.1) π).re := fun γ => by
    have hpw := congrArg Complex.re
      (URep.peter_weyl_decomp (fun σ : Equiv.Perm (X l) => (L_heat l v σ : ℂ)) (γ.1 * π * γ.1⁻¹ * W))
    simp only [Complex.ofReal_re, Complex.re_sum] at hpw
    rw [hpw]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fourierCoeff_L_heat, URep.matEntry_mul_right, URep.matEntry_conj, Matrix.smul_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold URep.conjAvgMat
  rw [URep.matEntry_smul, URep.matEntry_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]

/-- Exact 2-block subgroup-conjugate average representation of `Q2_prob l` for `(Ew4)`. -/
private lemma sum_Q2_prob_eq_twoBlock_avg (l : ℕ) (F : Equiv.Perm (X l) → ℝ) :
    let eX : X l ≃ Fin (V l) := Fintype.equivFinOfCardEq (card_X l)
    let w_m : Fin (V l + 1) → (X l → Fin 2) := fun m x => if (eX x).1 < m.1 then 0 else 1
    (∑ π : Equiv.Perm (X l), Q2_prob l π * F π) =
      (1 / ((V l : ℝ) + 1)) * ∑ m : Fin (V l + 1),
        (1 / ((Fintype.card (Equiv.Perm (X l)) : ℝ) * (Fintype.card (partSubgroup (w_m m)) : ℝ))) *
          ∑ g : Equiv.Perm (X l), ∑ h : partSubgroup (w_m m), F (g * h.1 * g⁻¹) := by
  intro eX w_m
  let G := Equiv.Perm (X l)
  -- For each `m`, `w_m m` has exact count `m` of color `0`
  have hw_cnt : ∀ m : Fin (V l + 1), (Finset.univ.filter fun x : X l => w_m m x = 0).card = m.1 := by
    intro m
    have hbij : (Finset.univ.filter fun x : X l => w_m m x = 0).card =
        (Finset.univ.filter fun i : Fin (V l) => i.1 < m.1).card := by
      refine Finset.card_bij (fun x _ => eX x) ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w_m] at hx ⊢
        split_ifs at hx with h; exact h; cases hx
      · intro x₁ _ x₂ _ h; exact eX.injective h
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨eX.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [w_m, hi]⟩, by simp⟩
    rw [hbij]
    have hrange : (Finset.univ.filter fun i : Fin (V l) => i.1 < m.1).card = (Finset.range m.1).card := by
      refine Finset.card_bij (fun i _ => i.1)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.lt_succ_iff.mp m.2)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    rw [hrange, Finset.card_range]
  -- Transitivity of `G` on words of fixed 0-count `m`
  have horbit : ∀ (m : Fin (V l + 1)) (w : X l → Fin 2),
      (Finset.univ.filter fun x : X l => w x = 0).card = m.1 →
      ∃ g0 : G, w_m m ∘ ⇑g0⁻¹ = w := by
    intro m w hw
    let S0 := Finset.univ.filter fun x : X l => w_m m x = 0
    let S := Finset.univ.filter fun x : X l => w x = 0
    have hcardS : Fintype.card {x : X l // x ∈ S} = Fintype.card {x : X l // x ∈ S0} := by
      rw [Fintype.card_coe, Fintype.card_coe, hw_cnt m, hw]
    have hcardSc : Fintype.card {x : X l // x ∉ S} = Fintype.card {x : X l // x ∉ S0} := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (X l))) (p := fun x => x ∈ S)
      have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (X l))) (p := fun x => x ∈ S0)
      have hc1 : (Finset.univ.filter fun x : X l => x ∈ S).card = m.1 := by
        simpa [Finset.filter_mem_eq_inter] using hw
      have hc2 : (Finset.univ.filter fun x : X l => x ∈ S0).card = m.1 := by
        simpa [Finset.filter_mem_eq_inter] using hw_cnt m
      have hsub1 : Fintype.card {x : X l // x ∉ S} = (Finset.univ.filter fun x : X l => x ∉ S).card :=
        Fintype.card_subtype _
      have hsub2 : Fintype.card {x : X l // x ∉ S0} = (Finset.univ.filter fun x : X l => x ∉ S0).card :=
        Fintype.card_subtype _
      omega
    let ein : {x : X l // x ∈ S} ≃ {x : X l // x ∈ S0} := Fintype.equivOfCardEq hcardS
    let eout : {x : X l // x ∉ S} ≃ {x : X l // x ∉ S0} := Fintype.equivOfCardEq hcardSc
    let g_inv : Equiv.Perm (X l) :=
      { toFun := fun x => if hx : x ∈ S then (ein ⟨x, hx⟩).1 else (eout ⟨x, hx⟩).1
        invFun := fun y => if hy : y ∈ S0 then (ein.symm ⟨y, hy⟩).1 else (eout.symm ⟨y, hy⟩).1
        left_inv := fun x => by
          by_cases hx : x ∈ S
          · simp [hx, (ein ⟨x, hx⟩).2]
          · simp [hx, (eout ⟨x, hx⟩).2]
        right_inv := fun y => by
          by_cases hy : y ∈ S0
          · simp [hy, (ein.symm ⟨y, hy⟩).2]
          · simp [hy, (eout.symm ⟨y, hy⟩).2] }
    refine ⟨g_inv⁻¹, funext fun x => ?_⟩
    have hgx : (g_inv⁻¹)⁻¹ x = if hx : x ∈ S then (ein ⟨x, hx⟩).1 else (eout ⟨x, hx⟩).1 := by
      rw [inv_inv]; rfl
    simp only [Function.comp_apply, hgx]
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceDIte]
      have h1 : w x = 0 := (Finset.mem_filter.mp hx).2
      have h2 : w_m m (ein ⟨x, hx⟩).1 = 0 := (Finset.mem_filter.mp (ein ⟨x, hx⟩).2).2
      rw [h1, h2]
    · simp only [hx, ↓reduceDIte]
      have h1 : w x ≠ 0 := fun h0 => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      have h2 : w_m m (eout ⟨x, hx⟩).1 ≠ 0 := fun h0 =>
        (eout ⟨x, hx⟩).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      have hfin2 : ∀ a b : Fin 2, a ≠ 0 → b ≠ 0 → a = b := by decide
      exact hfin2 _ _ h2 h1
  -- For each `m`, fiber count gives exact double-sum identity
  have hlayer : ∀ m : Fin (V l + 1),
      (1 / (Fintype.card (partSubgroup (w_m m)) : ℝ)) *
        ∑ g : G, ∑ h : partSubgroup (w_m m), F (g * h.1 * g⁻¹) =
      ∑ π : G, F π * ∑ w ∈ Finset.univ.filter (fun w : X l → Fin 2 =>
          (Finset.univ.filter fun x : X l => w x = 0).card = m.1),
        if w ∘ ⇑π = w then (1 : ℝ) else 0 := by
    intro m
    let J := partSubgroup (w_m m)
    have hcardJ : (0 : ℝ) < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
    have hlhs : ∑ g : G, ∑ h : J, F (g * h.1 * g⁻¹) =
        ∑ π : G, F π * ∑ g : G, if (w_m m ∘ ⇑g⁻¹) ∘ ⇑π = w_m m ∘ ⇑g⁻¹ then (1 : ℝ) else 0 := by
      have hinner : ∀ g : G, ∑ h : J, F (g * h.1 * g⁻¹) =
          ∑ π : G, if (w_m m ∘ ⇑g⁻¹) ∘ ⇑π = w_m m ∘ ⇑g⁻¹ then F π else 0 := fun g => by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun h _ => g * h.1 * g⁻¹) ?_ ?_ ?_ ?_
        · intro h _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun x => ?_⟩
          have h1 : g⁻¹ ((g * h.1 * g⁻¹) x) = h.1 (g⁻¹ x) := by
            change (g⁻¹ * (g * h.1 * g⁻¹)) x = (h.1 * g⁻¹) x
            rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
          simp only [Function.comp_apply, h1]
          exact h.2 (g⁻¹ x)
        · intro h₁ _ h₂ _ heq
          apply Subtype.ext
          exact mul_left_cancel (mul_right_cancel heq)
        · intro π hπ
          have hfix := (Finset.mem_filter.mp hπ).2
          have hmem : g⁻¹ * π * g ∈ J := fun x => by
            have hx := congr_fun hfix (g x)
            simp only [Function.comp_apply] at hx
            have h1 : (g⁻¹ * π * g) x = g⁻¹ (π (g x)) := rfl
            have h2 : g⁻¹ (g x) = x := by
              change (g⁻¹ * g) x = x; rw [inv_mul_cancel]; rfl
            rw [h1, hx, h2]
          refine ⟨⟨g⁻¹ * π * g, hmem⟩, Finset.mem_univ _, ?_⟩
          group
        · intro _ _; rfl
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
    have hfiber : ∀ π : G,
        (∑ g : G, if (w_m m ∘ ⇑g⁻¹) ∘ ⇑π = w_m m ∘ ⇑g⁻¹ then (1 : ℝ) else 0) =
        (Fintype.card J : ℝ) * ∑ w ∈ Finset.univ.filter (fun w : X l → Fin 2 =>
          (Finset.univ.filter fun x : X l => w x = 0).card = m.1),
          if w ∘ ⇑π = w then (1 : ℝ) else 0 := by
      intro π
      let Wm := Finset.univ.filter fun w : X l → Fin 2 =>
        (Finset.univ.filter fun x : X l => w x = 0).card = m.1
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Wm)
        (g := fun g : G => w_m m ∘ ⇑g⁻¹) (fun g _ => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hw_cnt m]
          refine Finset.card_bij (fun x _ => g⁻¹ x) ?_ ?_ ?_
          · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hx ⊢; exact hx
          · intro x₁ _ x₂ _ h; exact g⁻¹.injective h
          · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            have hgy : g⁻¹ (g y) = y := by change (g⁻¹ * g) y = y; rw [inv_mul_cancel]; rfl
            exact ⟨g y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Function.comp_apply, hgy]; exact hy⟩, hgy⟩)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      obtain ⟨g0, hg0⟩ := horbit m w (Finset.mem_filter.mp hw).2
      have hconst : ∀ g ∈ Finset.univ.filter (fun g : G => w_m m ∘ ⇑g⁻¹ = w),
          (if (w_m m ∘ ⇑g⁻¹) ∘ ⇑π = w_m m ∘ ⇑g⁻¹ then (1 : ℝ) else 0) =
          (if w ∘ ⇑π = w then (1 : ℝ) else 0) := fun g hg => by rw [(Finset.mem_filter.mp hg).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard_fib : (Finset.univ.filter fun g : G => w_m m ∘ ⇑g⁻¹ = w).card = Fintype.card J := by
        refine (Finset.card_bij (fun h _ => g0 * h.1) ?_ ?_ ?_).symm
        · intro h _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hg0]; funext x
          have hinv : (g0 * h.1)⁻¹ = h.1⁻¹ * g0⁻¹ := by group
          have hinv_x : (g0 * h.1)⁻¹ x = h.1⁻¹ (g0⁻¹ x) := by rw [hinv]; rfl
          simp only [Function.comp_apply, hinv_x]
          exact J.inv_mem h.2 (g0⁻¹ x)
        · intro h₁ _ h₂ _ heq; exact Subtype.ext (mul_left_cancel heq)
        · intro g hg
          have hgw : w_m m ∘ ⇑g⁻¹ = w_m m ∘ ⇑g0⁻¹ := (Finset.mem_filter.mp hg).2.trans hg0.symm
          have hmem : g0⁻¹ * g ∈ J := by
            have hinv_mem : g⁻¹ * g0 ∈ J := fun x => by
              have hx := congr_fun hgw (g0 x)
              simp only [Function.comp_apply] at hx
              have h1 : (g⁻¹ * g0) x = g⁻¹ (g0 x) := rfl
              have h2 : g0⁻¹ (g0 x) = x := by change (g0⁻¹ * g0) x = x; rw [inv_mul_cancel]; rfl
              rw [h1, hx, h2]
            have heq : (g⁻¹ * g0)⁻¹ = g0⁻¹ * g := by group
            rw [← heq]; exact J.inv_mem hinv_mem
          exact ⟨⟨g0⁻¹ * g, hmem⟩, Finset.mem_univ _, by group⟩
      exact_mod_cast hcard_fib
    rw [hlhs]
    simp_rw [hfiber]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    dsimp only [J] at *
    field_simp [hcardJ.ne']
  -- Sum `hlayer` over `m : Fin (V l + 1)` and divide by `|G| * (V l + 1)`
  have hsum_m :
      (1 / ((V l : ℝ) + 1)) * ∑ m : Fin (V l + 1),
        (1 / ((Fintype.card G : ℝ) * (Fintype.card (partSubgroup (w_m m)) : ℝ))) *
          ∑ g : G, ∑ h : partSubgroup (w_m m), F (g * h.1 * g⁻¹) =
      (1 / ((Fintype.card G : ℝ) * ((V l : ℝ) + 1))) * ∑ π : G, F π * wt0 π := by
    have h1 : ∀ m : Fin (V l + 1),
        (1 / ((Fintype.card G : ℝ) * (Fintype.card (partSubgroup (w_m m)) : ℝ))) *
          ∑ g : G, ∑ h : partSubgroup (w_m m), F (g * h.1 * g⁻¹) =
        (1 / (Fintype.card G : ℝ)) *
          ((1 / (Fintype.card (partSubgroup (w_m m)) : ℝ)) *
            ∑ g : G, ∑ h : partSubgroup (w_m m), F (g * h.1 * g⁻¹)) := fun m => by ring
    simp_rw [h1, hlayer, ← Finset.mul_sum]
    rw [← mul_assoc, one_div_mul_one_div, mul_comm ((V l : ℝ) + 1), Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [wt0_eq_tilt, Cooling.tilt_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (Finset.univ : Finset (Fin (V l + 1))))
      (g := fun w : X l → Fin 2 => ⟨(Finset.univ.filter fun x : X l => w x = 0).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (card_X l))⟩) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr (by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => Fin.ext h, fun h => congr_arg Fin.val h⟩) fun _ _ => rfl
  rw [hsum_m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  unfold Q2_prob; ring

/-- Uniform average over distinct `b`-tuples `r : Fin b ↪ X l` equals the `Perm (X l)` average
over conjugates `r0.trans g.toEmbedding`. -/
private lemma avg_embedding_eq_avg_perm {l b : ℕ} (r0 : Fin b ↪ X l)
    (Φ : (Fin b ↪ X l) → ℝ) :
    (1 / (((V l).descFactorial b : ℕ) : ℝ)) * ∑ r : Fin b ↪ X l, Φ r =
      (1 / (Fintype.card (Equiv.Perm (X l)) : ℝ)) *
        ∑ g : Equiv.Perm (X l), Φ (r0.trans g.toEmbedding) := by
  let G := Equiv.Perm (X l)
  have htrans : ∀ r : Fin b ↪ X l, ∃ g0 : G, r0.trans g0.toEmbedding = r := by
    intro r
    let S0 := Finset.univ.image r0
    let S := Finset.univ.image r
    have hc0 : S0.card = b := by rw [Finset.card_image_of_injective _ r0.injective]; simp
    have hc : S.card = b := by rw [Finset.card_image_of_injective _ r.injective]; simp
    have hcardSc : Fintype.card {x : X l // x ∉ S0} = Fintype.card {x : X l // x ∉ S} := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (X l))) (p := fun x => x ∈ S0)
      have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (X l))) (p := fun x => x ∈ S)
      have hs1 : (Finset.univ.filter fun x : X l => x ∈ S0).card = b := by
        simpa [Finset.filter_mem_eq_inter] using hc0
      have hs2 : (Finset.univ.filter fun x : X l => x ∈ S).card = b := by
        simpa [Finset.filter_mem_eq_inter] using hc
      rw [Fintype.card_subtype, Fintype.card_subtype]; omega
    let ein : {x : X l // x ∈ S0} ≃ {x : X l // x ∈ S} :=
      { toFun := fun x =>
          have h := Finset.mem_image.mp x.2
          ⟨r (Classical.choose h), Finset.mem_image.mpr ⟨Classical.choose h, Finset.mem_univ _, rfl⟩⟩
        invFun := fun y =>
          have h := Finset.mem_image.mp y.2
          ⟨r0 (Classical.choose h), Finset.mem_image.mpr ⟨Classical.choose h, Finset.mem_univ _, rfl⟩⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext; dsimp only
          have h1 := (Classical.choose_spec (Finset.mem_image.mp hx)).2
          set i := Classical.choose (Finset.mem_image.mp hx)
          have h2 := (Classical.choose_spec (Finset.mem_image.mp
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩ : r i ∈ S))).2
          rw [r.injective h2]; exact h1
        right_inv := fun ⟨y, hy⟩ => by
          apply Subtype.ext; dsimp only
          have h1 := (Classical.choose_spec (Finset.mem_image.mp hy)).2
          set i := Classical.choose (Finset.mem_image.mp hy)
          have h2 := (Classical.choose_spec (Finset.mem_image.mp
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩ : r0 i ∈ S0))).2
          rw [r0.injective h2]; exact h1 }
    let eout : {x : X l // x ∉ S0} ≃ {x : X l // x ∉ S} := Fintype.equivOfCardEq hcardSc
    let g0 : G :=
      { toFun := fun x => if hx : x ∈ S0 then (ein ⟨x, hx⟩).1 else (eout ⟨x, hx⟩).1
        invFun := fun y => if hy : y ∈ S then (ein.symm ⟨y, hy⟩).1 else (eout.symm ⟨y, hy⟩).1
        left_inv := fun x => by
          by_cases hx : x ∈ S0
          · simp [hx, (ein ⟨x, hx⟩).2]
          · simp [hx, (eout ⟨x, hx⟩).2]
        right_inv := fun y => by
          by_cases hy : y ∈ S
          · simp [hy, (ein.symm ⟨y, hy⟩).2]
          · simp [hy, (eout.symm ⟨y, hy⟩).2] }
    refine ⟨g0, Function.Embedding.ext fun i => ?_⟩
    have hmem : r0 i ∈ S0 := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, g0, Equiv.coe_fn_mk, hmem,
      ↓reduceDIte, ein]
    have h2 := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
    rw [r0.injective h2]
  have hsum_eq : ∀ Ψ : (Fin b ↪ X l) → ℝ,
      ∑ g : G, Ψ (r0.trans g.toEmbedding) =
        (Fintype.card (stab r0) : ℝ) * ∑ r : Fin b ↪ X l, Ψ r := by
    intro Ψ
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun g : G => r0.trans g.toEmbedding) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    obtain ⟨g0, hg0⟩ := htrans r
    have hconst : ∀ g ∈ Finset.univ.filter (fun g : G => r0.trans g.toEmbedding = r),
        Ψ (r0.trans g.toEmbedding) = Ψ r := fun g hg => by rw [(Finset.mem_filter.mp hg).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter fun g : G => r0.trans g.toEmbedding = r).card =
        Fintype.card (stab r0) := by
      refine (Finset.card_bij (fun h _ => g0 * h.1) ?_ ?_ ?_).symm
      · intro h _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.Embedding.ext fun i => ?_⟩
        have hh : h.1 (r0 i) = r0 i := h.2 i
        have hg : g0 (r0 i) = r i := congr_arg (fun f : Fin b ↪ X l => f i) hg0
        change g0 (h.1 (r0 i)) = r i
        rw [hh, hg]
      · intro h₁ _ h₂ _ heq; exact Subtype.ext (mul_left_cancel heq)
      · intro g hg
        have hgr : r0.trans g.toEmbedding = r0.trans g0.toEmbedding :=
          (Finset.mem_filter.mp hg).2.trans hg0.symm
        have hmem : g0⁻¹ * g ∈ stab r0 := fun i => by
          have hi : g (r0 i) = g0 (r0 i) := congr_arg (fun f : Fin b ↪ X l => f i) hgr
          change g0⁻¹ (g (r0 i)) = r0 i
          rw [hi]
          change (g0⁻¹ * g0) (r0 i) = r0 i
          rw [inv_mul_cancel]; rfl
        exact ⟨⟨g0⁻¹ * g, hmem⟩, Finset.mem_univ _, by group⟩
    exact_mod_cast hcard
  have hcard_emb : Fintype.card (Fin b ↪ X l) = (V l).descFactorial b := by
    rw [Fintype.card_embedding_eq, card_X l, Fintype.card_fin]
  have hcard_rel : (Fintype.card G : ℝ) =
      (Fintype.card (stab r0) : ℝ) * (((V l).descFactorial b : ℕ) : ℝ) := by
    have h1 := hsum_eq (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_emb] at h1
    exact h1
  have hstab_pos : (0 : ℝ) < (Fintype.card (stab r0) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hdesc_pos : (0 : ℝ) < (((V l).descFactorial b : ℕ) : ℝ) := by
    rw [← hcard_emb]
    haveI : Nonempty (Fin b ↪ X l) := ⟨r0⟩
    exact_mod_cast Fintype.card_pos (α := Fin b ↪ X l)
  rw [hsum_eq Φ, hcard_rel]
  field_simp [hstab_pos.ne', hdesc_pos.ne']

/-- Pointwise stabilizer `stab (r0.trans g.toEmbedding)` equals the conjugate subgroup
`(stab r0).map (MulAut.conj g).toMonoidHom`. -/
private lemma stab_trans_eq_conj {l b : ℕ} (r0 : Fin b ↪ X l) (g : Equiv.Perm (X l)) :
    stab (r0.trans g.toEmbedding) = (stab r0).map (MulAut.conj g).toMonoidHom := by
  ext γ
  simp only [stab, Subgroup.mem_mk, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hγ
    refine ⟨g⁻¹ * γ * g, fun i => ?_, by group⟩
    have hi : γ (g (r0 i)) = g (r0 i) := hγ i
    simp only [Equiv.Perm.mul_apply, hi, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  · rintro ⟨h, hh, rfl⟩ i
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply, hh i]

/-- Pointwise stabilizer `stab r0` is a `(b + 1)`-block partition subgroup. -/
private lemma stab_eq_partSubgroup {l b : ℕ} (r0 : Fin b ↪ X l) :
    ∃ P : X l → Fin (b + 1), stab r0 = partSubgroup P := by
  let P : X l → Fin (b + 1) := fun x =>
    if h : ∃ i : Fin b, r0 i = x then
      ⟨(Classical.choose h).1, Nat.lt_succ_of_lt (Classical.choose h).2⟩
    else ⟨b, Nat.lt_succ_self b⟩
  have hP_r0 : ∀ i : Fin b, P (r0 i) = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := fun i => by
    have hex : ∃ j : Fin b, r0 j = r0 i := ⟨i, rfl⟩
    simp only [P, hex, ↓reduceDIte]
    have hch : Classical.choose hex = i := r0.injective (Classical.choose_spec hex)
    exact Fin.ext (congr_arg (Fin.val (n := b)) hch)
  refine ⟨P, ?_⟩
  ext γ
  constructor
  · intro hγ x
    by_cases hex : ∃ i : Fin b, r0 i = x
    · obtain ⟨i, rfl⟩ := hex
      rw [hγ i]
    · have hex' : ¬ ∃ i : Fin b, r0 i = γ x := by
        rintro ⟨i, hi⟩
        apply hex; refine ⟨i, γ.injective ?_⟩
        rw [hγ i, hi]
      simp [P, hex, hex']
  · intro hγ i
    have h1 := hγ (r0 i)
    rw [hP_r0 i] at h1
    by_cases hex : ∃ j : Fin b, r0 j = γ (r0 i)
    · simp only [P, hex, ↓reduceDIte] at h1
      have hj : Classical.choose hex = i := Fin.ext (congr_arg (Fin.val (n := b + 1)) h1)
      have hspec := Classical.choose_spec hex
      rw [hj] at hspec
      exact hspec.symm
    · simp only [P, hex, ↓reduceDIte] at h1
      have hval := congr_arg Fin.val h1
      dsimp only at hval
      have := i.2; omega

/-! ### Part 3: `(Ar5)` + `(Ar6)` combined truncation theorem `exists_trunc_degree` -/

private lemma actLin_sub_norm_sq_le_four {G : Type*} [Group G] (ρ : URep G)
    (g : G) (v : EuclideanSpace ℂ (Fin ρ.dim)) (hv : ‖v‖ = 1) :
    ‖ρ.actLin g v - v‖ ^ 2 ≤ 4 := by
  have hact : ‖ρ.actLin g v‖ = 1 := by
    have h1 : ‖ρ.actLin g v‖ ^ 2 = ‖v‖ ^ 2 := by
      have h2 : RCLike.re (inner ℂ (ρ.actLin g v) (ρ.actLin g v)) = RCLike.re (inner ℂ v v) :=
        congrArg RCLike.re (ρ.actLin_inner g v v)
      rwa [inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq (𝕜 := ℂ)] at h2
    rw [hv] at h1
    nlinarith [norm_nonneg (ρ.actLin g v)]
  have htri : ‖ρ.actLin g v - v‖ ≤ 2 := by
    calc ‖ρ.actLin g v - v‖ ≤ ‖ρ.actLin g v‖ + ‖v‖ := norm_sub_le _ _
      _ = 2 := by rw [hact, hv]; norm_num
  nlinarith [norm_nonneg (ρ.actLin g v - v)]

/-- Eigenvalues of the torus graph Laplacian on any representation `ρ` lie in `[0, 3 * V l]`. -/
private lemma torusLapAlg_eigenvalue_bounds (l : ℕ) (ρ : URep (Equiv.Perm (X l)))
    (i : Fin ρ.dim) :
    0 ≤ (URep.evalAlg_isHermitian ρ (torusLapAlg_symm l)).eigenvalues i ∧
    (URep.evalAlg_isHermitian ρ (torusLapAlg_symm l)).eigenvalues i ≤ 3 * (V l : ℝ) := by
  let hH := URep.evalAlg_isHermitian ρ (torusLapAlg_symm l)
  let v : EuclideanSpace ℂ (Fin ρ.dim) := hH.eigenvectorBasis i
  have hv1 : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hq : (star v.ofLp ⬝ᵥ (URep.evalAlg ρ (torusLapAlg l) *ᵥ v.ofLp)).re = hH.eigenvalues i := by
    rw [herm_quad_eq_sum_eigenvalues hH v, Finset.sum_eq_single i]
    · have h1 : inner ℂ (hH.eigenvectorBasis i) v = 1 := by
        simpa [v] using (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) i i
      simp [h1]
    · intro j _ hj
      have h0 : inner ℂ (hH.eigenvectorBasis j) v = 0 := by
        simpa [v, hj] using (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) j i
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hquad := evalAlg_graphLapAlg_quad ρ (fun e : E l => (e.1, tip e)) v
  have hM_eq : URep.evalAlg ρ (torusLapAlg l) =
      URep.evalAlg ρ (graphLapAlg (fun e : E l => (e.1, tip e))) := by
    unfold URep.evalAlg torusLapAlg
    exact Finset.sum_congr (by congr 1) fun g _ => by congr 2
  have hq2 : hH.eigenvalues i =
      (1 / 4 : ℝ) * ∑ e : E l, ‖ρ.actLin (Equiv.swap e.1 (tip e)) v - v‖ ^ 2 :=
    hq.symm.trans ((congrArg (fun M => (star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)).re) hM_eq).trans hquad)
  rw [hq2]
  refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _), ?_⟩
  calc (1 / 4 : ℝ) * ∑ e : E l, ‖ρ.actLin (Equiv.swap e.1 (tip e)) v - v‖ ^ 2
      ≤ (1 / 4 : ℝ) * ∑ _e : E l, (4 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun e _ => actLin_sub_norm_sq_le_four ρ (Equiv.swap e.1 (tip e)) v hv1)
          (by norm_num)
    _ = 3 * (V l : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, card_E l, nsmul_eq_mul]; push_cast; ring

set_option maxHeartbeats 800000 in
/-- `(Ar5)` + `(Ar6)` combined interface:
Under `Ar β`, there exists a truncation degree `K : ℕ → ℕ` such that:
1. `K l / V l → 0`,
2. `E_{Ferro_l}[shortCycleMass (2 * K l)] → 0`,
3. For every `b ≤ 4` and every `a_frac > 0`, eventually for all `v ∈ [a_frac * β l, β l]`
   there is a low-degree stabilizer-invariant approximation `g_fn r W ∈ VPerm l (K l)`
   whose average `L¹(Q2)` error over uniform distinct `b`-tuples `r` and worst-case `W` is `≤ (V l)^{-10}`. -/
theorem exists_trunc_degree
    (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (har : Ar β) :
    ∃ K : ℕ → ℕ,
      Tendsto (fun l => (K l : ℝ) / (V l : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun l => av0 l (β l) (shortCycleMass l (2 * K l))) atTop (nhds 0) ∧
      ∀ (b : ℕ), b ≤ 4 → ∀ (a_frac : ℝ), 0 < a_frac →
        ∀ᶠ l in atTop, ∀ (v : ℝ), a_frac * β l ≤ v → v ≤ β l →
          ∃ g_fn : (Fin b ↪ X l) → Equiv.Perm (X l) → (Equiv.Perm (X l) → ℝ),
            (∀ (r : Fin b ↪ X l) (W : Equiv.Perm (X l)),
              g_fn r W ∈ VPerm l (K l)) ∧
            (∀ (r : Fin b ↪ X l) (W : Equiv.Perm (X l)) (γ : stab r) (π : Equiv.Perm (X l)),
              g_fn r W (γ.1 * π * γ.1⁻¹) = g_fn r W π) ∧
            ∀ W_choice : (Fin b ↪ X l) → Equiv.Perm (X l),
              (1 / (((V l).descFactorial b : ℕ) : ℝ)) *
                ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l),
                  Q2_prob l π *
                    |conjAvg r (fun σ => L_heat l v (σ * W_choice r)) π - g_fn r (W_choice r) π|
                ≤ (V l : ℝ) ^ (-(10 : ℤ)) := by
  let K : ℕ → ℕ := fun l =>
    Nat.floor ((uScale β l) ^ (-(4 : ℝ)) * (Real.log (V l : ℝ)) ^ 5)
  refine ⟨K, ?_, ?_, ?_⟩
  -- Condition (1): `K l / V l → 0`
  · refine squeeze_zero (fun l => by positivity) (fun l => ?_) har
    have hu := uScale_pos hβ l
    have hu1 := uScale_le_one β l
    have hlog1 := one_le_log_V l
    have hVpos : (0 : ℝ) < (V l : ℝ) := by exact_mod_cast V_pos l
    have hK_le : (K l : ℝ) ≤ (uScale β l) ^ (-(4 : ℝ)) * (Real.log (V l : ℝ)) ^ 5 :=
      Nat.floor_le (by positivity)
    have hu_cmp : (uScale β l) ^ (-(4 : ℝ)) ≤ (uScale β l) ^ (-(11 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num)
    have hlog_cmp : (Real.log (V l : ℝ)) ^ 5 ≤ (Real.log (V l : ℝ)) ^ 8 :=
      pow_le_pow_right₀ hlog1 (by norm_num)
    exact div_le_div_of_nonneg_right
      (hK_le.trans (mul_le_mul hu_cmp hlog_cmp (pow_nonneg (by linarith) 5) (Real.rpow_nonneg hu.le _))) hVpos.le
  -- Condition (2): `av0 l (β l) (shortCycleMass l (2 * K l)) → 0`
  · obtain ⟨C, hC_pos, hC_ev⟩ := short_cycle_count_bound β hβ har
    have hharC : Tendsto (fun l => (2 * C) *
        ((uScale β l) ^ (-(11 : ℝ) / 2) * (Real.log (V l : ℝ)) ^ 8 / (V l : ℝ))) atTop (nhds 0) := by
      simpa [uScale] using har.const_mul (2 * C)
    refine squeeze_zero' (Eventually.of_forall fun l => ?_) ?_ hharC
    · unfold av0 shortCycleMass
      refine div_nonneg ?_ (bg_wt0_pos l (hβ l).le).le
      rw [bg_eq_sum_p0]
      exact Finset.sum_nonneg fun σ _ => mul_nonneg (p0_nonneg l (hβ l).le σ)
        (mul_nonneg (wt0_pos σ).le (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)))
    · filter_upwards [hC_ev] with l hl
      have hu := uScale_pos hβ l
      have hlog1 := one_le_log_V l
      have hVpos : (0 : ℝ) < (V l : ℝ) := by exact_mod_cast V_pos l
      -- Pointwise: `shortCycleMass l (2 * K l) σ ≤ (2 * K l / V l) * cycCount σ`
      have hpt : ∀ σ : Equiv.Perm (X l),
          shortCycleMass l (2 * K l) σ ≤ ((2 * (K l : ℝ)) / (V l : ℝ)) * (cycCount σ : ℝ) := by
        intro σ
        unfold shortCycleMass
        rw [← sum_inv_len_eq_cycCount σ]
        have hrhs : (2 * (K l : ℝ) / (V l : ℝ)) * ∑ x : X l, (1 : ℝ) / (len σ x : ℝ) =
            (1 / (V l : ℝ)) * ∑ x : X l, (2 * (K l : ℝ)) / (len σ x : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hrhs]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
        have hlen_pos : (0 : ℝ) < (len σ x : ℝ) := by exact_mod_cast len_pos σ x
        split_ifs with hle
        · have hleR : (len σ x : ℝ) ≤ 2 * (K l : ℝ) := by exact_mod_cast hle
          rw [one_le_div hlen_pos]; exact hleR
        · positivity
      have hav_le : av0 l (β l) (shortCycleMass l (2 * K l)) ≤
          ((2 * (K l : ℝ)) / (V l : ℝ)) * av0 l (β l) (fun σ => (cycCount σ : ℝ)) := by
        unfold av0
        simp only [bg_eq_sum_p0]
        rw [← mul_div_assoc, Finset.mul_sum]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_) (by
          simpa [bg_eq_sum_p0] using (bg_wt0_pos l (hβ l).le).le)
        have h1 := mul_le_mul_of_nonneg_left (hpt σ) (mul_nonneg (p0_nonneg l (hβ l).le σ) (wt0_pos σ).le)
        linarith
      have hK_le : (K l : ℝ) ≤ (uScale β l) ^ (-(4 : ℝ)) * (Real.log (V l : ℝ)) ^ 5 :=
        Nat.floor_le (by positivity)
      have hu_comb : (uScale β l) ^ (-(4 : ℝ)) * (uScale β l) ^ (-(3 : ℝ) / 2) =
          (uScale β l) ^ (-(11 : ℝ) / 2) := by
        rw [← Real.rpow_add hu]; congr 1; norm_num
      have hlog_comb : (Real.log (V l : ℝ)) ^ 5 * (Real.log (V l : ℝ)) ^ ((5 : ℝ) / 2) ≤
          (Real.log (V l : ℝ)) ^ 8 := by
        rw [← Real.rpow_natCast (Real.log (V l : ℝ)) 5, ← Real.rpow_add (by linarith),
          ← Real.rpow_natCast (Real.log (V l : ℝ)) 8]
        exact Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
      calc av0 l (β l) (shortCycleMass l (2 * K l))
          ≤ ((2 * (K l : ℝ)) / (V l : ℝ)) *
              (C * (uScale β l) ^ (-(3 : ℝ) / 2) * (Real.log (V l : ℝ)) ^ ((5 : ℝ) / 2)) :=
            hav_le.trans (mul_le_mul_of_nonneg_left hl (by positivity))
        _ ≤ ((2 * ((uScale β l) ^ (-(4 : ℝ)) * (Real.log (V l : ℝ)) ^ 5)) / (V l : ℝ)) *
              (C * (uScale β l) ^ (-(3 : ℝ) / 2) * (Real.log (V l : ℝ)) ^ ((5 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hVpos.le) (by positivity)
        _ = (2 * C) * (((uScale β l) ^ (-(4 : ℝ)) * (uScale β l) ^ (-(3 : ℝ) / 2)) *
              ((Real.log (V l : ℝ)) ^ 5 * (Real.log (V l : ℝ)) ^ ((5 : ℝ) / 2)) / (V l : ℝ)) := by ring
        _ ≤ (2 * C) * ((uScale β l) ^ (-(11 : ℝ) / 2) * (Real.log (V l : ℝ)) ^ 8 / (V l : ℝ)) := by
            rw [hu_comb]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_comb (by positivity)) hVpos.le) (by positivity)
  -- Condition (3): Low-degree stabilizer-invariant spectral truncation `(Ar5)`
  · intro b hb a_frac ha_pos
    let C_shell : ℝ := (3 * C_ar4 + 23000) / 2
    have hCshell_pos : 0 < C_shell := by dsimp only [C_shell]; linarith [C_ar4_pos]
    have hlogV_top : Tendsto (fun l => Real.log (V l : ℝ)) atTop atTop := by
      have hV_top : Tendsto (fun l : ℕ => (V l : ℝ)) atTop atTop := by
        have hR : Tendsto (fun l : ℕ => (l : ℝ) + 3) atTop atTop :=
          Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        have hfun : (fun l : ℕ => (V l : ℝ)) = (fun x : ℝ => x ^ 3) ∘ (fun l : ℕ => (l : ℝ) + 3) :=
          funext fun l => by rw [V_eq_R_cube l]; rfl
        rw [hfun]
        exact (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hR
      exact Real.tendsto_log_atTop.comp hV_top
    -- Eventually `log V` is large enough that `(a_frac / 2) * (1/24)^(1/4) * (log V)^(1/4) ≥ 8 * C_shell`
    -- and `(a_frac / 48) * (log V)^4 ≥ 14` and `(log V)^5 ≥ 48`.
    let L_req : ℝ := max 48 (max ((16 * C_shell / (a_frac * ((1 / 24 : ℝ) ^ ((1 : ℝ) / 4)))) ^ 4)
      ((672 / a_frac) ^ ((1 : ℝ) / 4) + 1))
    filter_upwards [hlogV_top.eventually (eventually_ge_atTop L_req)] with l hl_log
    intro v hv_lo _hv_hi
    have hu := uScale_pos hβ l
    have hu1 := uScale_le_one β l
    have hlog1 := one_le_log_V l
    have hVpos : (0 : ℝ) < (V l : ℝ) := by exact_mod_cast V_pos l
    have hRpos := R_pos l
    have hv_pos : 0 < v := lt_of_lt_of_le (mul_pos ha_pos (hβ l)) hv_lo
    have hlog_ge48 : (48 : ℝ) ≤ Real.log (V l : ℝ) := le_trans (le_max_left _ _) hl_log
    -- Define `g_fn r W`: sum over irreps `k ∈ LowK` whose lowest torus eigenvalue is `≤ K l / (12 * R^2)`
    let LowK : Finset (Fin (URep.irrCount (Equiv.Perm (X l)))) :=
      Finset.univ.filter fun k =>
        0 < eigCount (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k) (torusLapAlg_symm l))
          ((K l : ℝ) / (12 * (R l) ^ 2))
    let g_fn : (Fin b ↪ X l) → Equiv.Perm (X l) → (Equiv.Perm (X l) → ℝ) := fun r W π =>
      ∑ k ∈ LowK,
        (URep.matEntry (URep.irrRep (Equiv.Perm (X l)) k)
          (URep.conjAvgMat (URep.irrRep (Equiv.Perm (X l)) k) (stab r)
            (((Real.sqrt ((URep.irrRep (Equiv.Perm (X l)) k).dim : ℝ) : ℝ) : ℂ) •
              (hermFunc (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k)
                (torusLapAlg_symm l)) (fun x => Real.exp (-v * x)) *
                ((URep.irrRep (Equiv.Perm (X l)) k).mat W)ᴴ))) π).re
    refine ⟨g_fn, ?_, ?_, ?_⟩
    -- (3a) `g_fn r W ∈ VPerm l (K l)`
    · intro r W
      have hfn : g_fn r W = ∑ k ∈ LowK,
          (fun π : Equiv.Perm (X l) =>
            (URep.matEntry (URep.irrRep (Equiv.Perm (X l)) k)
              (URep.conjAvgMat (URep.irrRep (Equiv.Perm (X l)) k) (stab r)
                (((Real.sqrt ((URep.irrRep (Equiv.Perm (X l)) k).dim : ℝ) : ℝ) : ℂ) •
                  (hermFunc (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k)
                    (torusLapAlg_symm l)) (fun x => Real.exp (-v * x)) *
                    ((URep.irrRep (Equiv.Perm (X l)) k).mat W)ᴴ))) π).re) := by
        ext π; simp [g_fn]
      rw [hfn]
      refine Submodule.sum_mem _ fun k hk => ?_
      exact irrep_torus_lowEnergy_matEntry_mem_VPerm (URep.irrRep_isIrred _ k)
        (Finset.mem_filter.mp hk).2 _
    -- (3b) `stab r`-conjugation invariance of `g_fn r W`
    · intro r W γ π
      dsimp only [g_fn]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [URep.matEntry_conj]
      congr 2
      have hcomm := URep.conjAvgMat_comm (URep.irrRep (Equiv.Perm (X l)) k) (stab r)
        (((Real.sqrt ((URep.irrRep (Equiv.Perm (X l)) k).dim : ℝ) : ℝ) : ℂ) •
          (hermFunc (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k)
            (torusLapAlg_symm l)) (fun x => Real.exp (-v * x)) *
            ((URep.irrRep (Equiv.Perm (X l)) k).mat W)ᴴ)) γ
      rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc,
        (URep.irrRep (Equiv.Perm (X l)) k).unitary γ.1, Matrix.one_mul]
    -- (3c) Average `L¹(Q2_prob)` error bound `≤ (V l)^(-10)`
    · intro W_choice
      -- Split the remainder `k ∉ LowK` into dyadic-free integer energy shells `j ∈ Ico j0 Jmax`
      let j0 : ℕ := K l / 12
      let Jmax : ℕ := 3 * V l * (l + 3) ^ 2 + 1
      let ShellAct : ℕ → Finset (Fin (URep.irrCount (Equiv.Perm (X l)))) := fun j =>
        Finset.univ.filter fun k =>
          0 < eigCount (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k)
            (torusLapAlg_symm l)) (((j + 1 : ℕ) : ℝ) / (R l) ^ 2)
      let Smat : (k : Fin (URep.irrCount (Equiv.Perm (X l)))) → ℕ →
          Matrix (Fin (URep.irrRep (Equiv.Perm (X l)) k).dim)
            (Fin (URep.irrRep (Equiv.Perm (X l)) k).dim) ℂ := fun k j =>
        hermFunc (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k) (torusLapAlg_symm l))
          (fun x => if (j : ℝ) / (R l) ^ 2 ≤ x ∧ x < ((j + 1 : ℕ) : ℝ) / (R l) ^ 2
            then Real.exp (-(v / 2) * x) else 0)
      have hSmat_h : ∀ k j, (Smat k j)ᴴ = Smat k j := fun k j => hermFunc_conjTranspose _ _
      have hSmat_sq : ∀ k j, Smat k j * Smat k j =
          hermFunc (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k) (torusLapAlg_symm l))
            (fun x => if (j : ℝ) / (R l) ^ 2 ≤ x ∧ x < ((j + 1 : ℕ) : ℝ) / (R l) ^ 2
              then Real.exp (-v * x) else 0) := fun k j => by
        dsimp only [Smat]
        rw [hermFunc_mul]
        congr 1; funext x
        split_ifs
        · rw [← Real.exp_add]; congr 1; ring
        · ring
      have hSmat_sum : ∀ k, k ∉ LowK →
          ∑ j ∈ Finset.Ico j0 Jmax, Smat k j * Smat k j =
            hermFunc (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k) (torusLapAlg_symm l))
              (fun x => Real.exp (-v * x)) := by
        intro k hk_not
        simp_rw [hSmat_sq]
        rw [← hermFunc_sum]
        unfold hermFunc
        congr 2; ext a b
        by_cases hab : a = b
        · subst hab
          simp only [Matrix.diagonal_apply_eq]
          congr 1
          set lam := (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k)
            (torusLapAlg_symm l)).eigenvalues a
          have hlam_gt : (K l : ℝ) / (12 * (R l) ^ 2) < lam := by
            by_contra hle; push Not at hle
            apply hk_not
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨a, ?_⟩⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
          have hlam_le : lam ≤ 3 * (V l : ℝ) := (torusLapAlg_eigenvalue_bounds l _ a).2
          let j_star : ℕ := Nat.floor (lam * (R l) ^ 2)
          have hj_mem : j_star ∈ Finset.Ico j0 Jmax := by
            rw [Finset.mem_Ico]
            have h1 : (j0 : ℝ) < lam * (R l) ^ 2 := by
              have hj0_le : (j0 : ℝ) ≤ (K l : ℝ) / 12 := by
                have hnat : 12 * j0 ≤ K l := Nat.mul_div_le (K l) 12
                have hR : (12 : ℝ) * (j0 : ℝ) ≤ (K l : ℝ) := by exact_mod_cast hnat
                linarith
              have hr2 : (0 : ℝ) < (R l) ^ 2 := sq_pos_of_pos hRpos
              have hlt' : (K l : ℝ) / 12 < lam * (R l) ^ 2 := by
                rw [← div_div] at hlam_gt
                exact (div_lt_iff₀ hr2).mp hlam_gt
              linarith
            have hj_ge : j0 ≤ j_star := Nat.le_floor h1.le
            have hj_lt : j_star < Jmax := by
              have hfl : (j_star : ℝ) ≤ lam * (R l) ^ 2 := Nat.floor_le (by
                exact mul_nonneg (torusLapAlg_eigenvalue_bounds l _ a).1 (sq_nonneg _))
              have hR2 : ((l + 3) ^ 2 : ℕ) = (l + 3) ^ 2 := rfl
              have hmaxR : 3 * (V l : ℝ) * (R l) ^ 2 < (Jmax : ℝ) := by
                dsimp only [Jmax]; unfold R; push_cast; linarith
              have hltR : (j_star : ℝ) < (Jmax : ℝ) := by nlinarith [sq_nonneg (R l)]
              exact_mod_cast hltR
            exact ⟨hj_ge, hj_lt⟩
          rw [Finset.sum_eq_single j_star]
          · have hlo : (j_star : ℝ) / (R l) ^ 2 ≤ lam := by
              rw [div_le_iff₀ (sq_pos_of_pos hRpos)]
              exact Nat.floor_le (mul_nonneg (torusLapAlg_eigenvalue_bounds l _ a).1 (sq_nonneg _))
            have hhi : lam < ((j_star + 1 : ℕ) : ℝ) / (R l) ^ 2 := by
              rw [lt_div_iff₀ (sq_pos_of_pos hRpos)]; push_cast
              exact Nat.lt_floor_add_one _
            rw [if_pos ⟨hlo, hhi⟩]
          · intro j _ hne
            have hnot : ¬ ((j : ℝ) / (R l) ^ 2 ≤ lam ∧ lam < ((j + 1 : ℕ) : ℝ) / (R l) ^ 2) := by
              rintro ⟨hlo, hhi⟩
              rw [div_le_iff₀ (sq_pos_of_pos hRpos)] at hlo
              rw [lt_div_iff₀ (sq_pos_of_pos hRpos)] at hhi
              have hge : j ≤ j_star := Nat.le_floor hlo
              have hlt : j_star < j + 1 := by
                have hfl : (j_star : ℝ) ≤ lam * (R l) ^ 2 :=
                  Nat.floor_le (mul_nonneg (torusLapAlg_eigenvalue_bounds l _ a).1 (sq_nonneg _))
                exact_mod_cast (lt_of_le_of_lt hfl hhi)
              omega
            rw [if_neg hnot]
          · intro h; exact absurd hj_mem h
        · simp [hab]
      have hSmat_zero : ∀ k j, k ∉ ShellAct j → Smat k j * Smat k j = 0 := by
        intro k j hnot
        rw [hSmat_sq]
        unfold hermFunc
        have hdiag0 : Matrix.diagonal (fun i =>
            ((if (j : ℝ) / (R l) ^ 2 ≤
                (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k) (torusLapAlg_symm l)).eigenvalues i ∧
                (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k) (torusLapAlg_symm l)).eigenvalues i <
                  ((j + 1 : ℕ) : ℝ) / (R l) ^ 2
              then Real.exp (-v * (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k) (torusLapAlg_symm l)).eigenvalues i)
              else 0 : ℝ) : ℂ)) = 0 := by
          ext a b
          by_cases hab : a = b
          · subst hab
            simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
            set lam := (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k) (torusLapAlg_symm l)).eigenvalues a
            have hgt : ((j + 1 : ℕ) : ℝ) / (R l) ^ 2 < lam := by
              by_contra hle; push Not at hle
              apply hnot
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩⟩
            have hcond : ¬ ((j : ℝ) / (R l) ^ 2 ≤ lam ∧ lam < ((j + 1 : ℕ) : ℝ) / (R l) ^ 2) :=
              fun h => not_lt_of_ge hgt.le h.2
            rw [ite_eq_right_iff.mpr fun h => absurd h hcond, Complex.ofReal_zero]
          · simp [hab]
        rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul]
      -- Express remainder as sum of shells `err_j`
      let err : ℕ → (Fin b ↪ X l) → Equiv.Perm (X l) → ℝ := fun j r π =>
        ∑ k ∈ ShellAct j,
          if k ∉ LowK then
            (URep.matEntry (URep.irrRep (Equiv.Perm (X l)) k)
              (URep.conjAvgMat (URep.irrRep (Equiv.Perm (X l)) k) (stab r)
                (((Real.sqrt ((URep.irrRep (Equiv.Perm (X l)) k).dim : ℝ) : ℝ) : ℂ) •
                  (Smat k j * Smat k j *
                    ((URep.irrRep (Equiv.Perm (X l)) k).mat (W_choice r))ᴴ))) π).re
          else 0
      have hrem_eq : ∀ (r : Fin b ↪ X l) (π : Equiv.Perm (X l)),
          conjAvg r (fun σ => L_heat l v (σ * W_choice r)) π - g_fn r (W_choice r) π =
            ∑ j ∈ Finset.Ico j0 Jmax, err j r π := by
        intro r π
        rw [conjAvg_L_heat_eq_sum]
        dsimp only [g_fn]
        rw [← Finset.sum_sdiff (Finset.subset_univ LowK)]
        simp only [add_sub_cancel_right]
        have hterm_k : ∀ k ∈ Finset.univ \ LowK,
            (URep.matEntry (URep.irrRep (Equiv.Perm (X l)) k)
              (URep.conjAvgMat (URep.irrRep (Equiv.Perm (X l)) k) (stab r)
                (((Real.sqrt ((URep.irrRep (Equiv.Perm (X l)) k).dim : ℝ) : ℝ) : ℂ) •
                  (hermFunc (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k)
                    (torusLapAlg_symm l)) (fun x => Real.exp (-v * x)) *
                    ((URep.irrRep (Equiv.Perm (X l)) k).mat (W_choice r))ᴴ))) π).re =
            ∑ j ∈ Finset.Ico j0 Jmax,
              (URep.matEntry (URep.irrRep (Equiv.Perm (X l)) k)
                (URep.conjAvgMat (URep.irrRep (Equiv.Perm (X l)) k) (stab r)
                  (((Real.sqrt ((URep.irrRep (Equiv.Perm (X l)) k).dim : ℝ) : ℝ) : ℂ) •
                    (Smat k j * Smat k j *
                      ((URep.irrRep (Equiv.Perm (X l)) k).mat (W_choice r))ᴴ))) π).re := by
          intro k hk
          have hnot : k ∉ LowK := (Finset.mem_sdiff.mp hk).2
          rw [← hSmat_sum k hnot, Finset.sum_mul, Finset.smul_sum]
          unfold URep.conjAvgMat
          simp_rw [Matrix.mul_sum, Matrix.sum_mul]
          rw [Finset.sum_comm, Finset.smul_sum, URep.matEntry_sum, Complex.re_sum]
        rw [Finset.sum_congr rfl hterm_k, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [err]
        rw [← Finset.sum_filter]
        have hsub : (ShellAct j).filter (fun k => k ∉ LowK) ⊆ Finset.univ \ LowK := fun k hk =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
        symm
        refine Finset.sum_subset hsub fun k hk hnot => ?_
        have hnot_sh : k ∉ ShellAct j := fun hsh =>
          hnot (Finset.mem_filter.mpr ⟨hsh, (Finset.mem_sdiff.mp hk).2⟩)
        rw [hSmat_zero k j hnot_sh, Matrix.zero_mul, smul_zero]
        simp [URep.conjAvgMat, URep.matEntry]
      -- Pick a canonical embedding `r0 : Fin b ↪ X l` (exists since `b ≤ 4 < 27 ≤ V l`)
      let eX : X l ≃ Fin (V l) := Fintype.equivFinOfCardEq (card_X l)
      have hb_le_V : b ≤ V l := le_trans hb (le_trans (by norm_num : 4 ≤ 27) (V_ge_27 l))
      let r0 : Fin b ↪ X l :=
        ⟨fun i => eX.symm ⟨i.1, lt_of_lt_of_le i.2 hb_le_V⟩,
         fun i₁ i₂ h => Fin.ext (congr_arg (Fin.val (n := V l)) (eX.symm.injective h))⟩
      obtain ⟨P_r0, hP_r0⟩ := stab_eq_partSubgroup r0
      -- Per-shell L¹(Q2) bound via Cauchy-Schwarz + `(Ew4)` + `(Cr4)` + `(Fn2)` + `(Ar4)`
      have hshell_bd : ∀ j ∈ Finset.Ico j0 Jmax,
          (1 / (((V l).descFactorial b : ℕ) : ℝ)) *
            ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l), Q2_prob l π * |err j r π| ≤
          Real.exp (C_shell * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ)) -
            a_frac * uScale β l * (j : ℝ)) := by
        intro j _
        let L1j : ℝ := (1 / (((V l).descFactorial b : ℕ) : ℝ)) *
          ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l), Q2_prob l π * |err j r π|
        have hL1j_nn : 0 ≤ L1j := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => mul_nonneg (Q2_prob_nonneg l _) (abs_nonneg _))
        -- Step 1: Cauchy-Schwarz on the probability measure `(1 / descFact) * Q2_prob`
        have hcs1 : L1j ^ 2 ≤ (1 / (((V l).descFactorial b : ℕ) : ℝ)) *
            ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l), Q2_prob l π * (err j r π) ^ 2 := by
          let w : (Fin b ↪ X l) × Equiv.Perm (X l) → ℝ := fun p =>
            (1 / (((V l).descFactorial b : ℕ) : ℝ)) * Q2_prob l p.2
          have hw_nn : ∀ p, 0 ≤ w p := fun p => mul_nonneg (by positivity) (Q2_prob_nonneg l p.2)
          have hw_sum : ∑ p : (Fin b ↪ X l) × Equiv.Perm (X l), w p = 1 := by
            rw [Fintype.sum_prod_type]
            have h1 : ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l), w (r, π) =
                ∑ _r : Fin b ↪ X l, (1 / (((V l).descFactorial b : ℕ) : ℝ)) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              dsimp only [w]
              rw [← Finset.mul_sum, Q2_prob_sum_eq_one l, mul_one]
            rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, card_X l,
              Fintype.card_fin, nsmul_eq_mul]
            have hdesc_pos : (0 : ℝ) < (((V l).descFactorial b : ℕ) : ℝ) := by
              have h2 : 0 < (V l).descFactorial b := Nat.descFactorial_pos.mpr hb_le_V
              exact_mod_cast h2
            field_simp [hdesc_pos.ne']
          have hL1_eq : L1j = ∑ p : (Fin b ↪ X l) × Equiv.Perm (X l),
              Real.sqrt (w p) * (Real.sqrt (w p) * |err j p.1 p.2|) := by
            rw [Fintype.sum_prod_type]
            dsimp only [L1j]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun π _ => ?_
            symm
            rw [← mul_assoc, Real.mul_self_sqrt (hw_nn (r, π))]; dsimp only [w]; ring
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq
            (Finset.univ : Finset ((Fin b ↪ X l) × Equiv.Perm (X l)))
            (fun p => Real.sqrt (w p)) (fun p => Real.sqrt (w p) * |err j p.1 p.2|)
          have hsq1 : ∑ p : (Fin b ↪ X l) × Equiv.Perm (X l), (Real.sqrt (w p)) ^ 2 = 1 := by
            simp_rw [Real.sq_sqrt (hw_nn _)]; exact hw_sum
          have hsq2 : ∑ p : (Fin b ↪ X l) × Equiv.Perm (X l), (Real.sqrt (w p) * |err j p.1 p.2|) ^ 2 =
              (1 / (((V l).descFactorial b : ℕ) : ℝ)) *
                ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l), Q2_prob l π * (err j r π) ^ 2 := by
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun π _ => ?_
            rw [mul_pow, Real.sq_sqrt (hw_nn (r, π)), sq_abs]; dsimp only [w]; ring
          rw [← hL1_eq, hsq1, hsq2, one_mul] at hcs
          exact hcs
        -- Step 2: Cauchy-Schwarz over `k ∈ ShellAct j`
        have hcs2 : ∀ (r : Fin b ↪ X l) (π : Equiv.Perm (X l)),
            (err j r π) ^ 2 ≤ ((ShellAct j).card : ℝ) * ∑ k ∈ ShellAct j,
              ‖URep.matEntry (URep.irrRep (Equiv.Perm (X l)) k)
                (URep.conjAvgMat (URep.irrRep (Equiv.Perm (X l)) k) (stab r)
                  (((Real.sqrt ((URep.irrRep (Equiv.Perm (X l)) k).dim : ℝ) : ℝ) : ℂ) •
                    (Smat k j * Smat k j *
                      ((URep.irrRep (Equiv.Perm (X l)) k).mat (W_choice r))ᴴ))) π‖ ^ 2 := by
          intro r π
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (ShellAct j)
            (fun _ => (1 : ℝ)) (fun k => if k ∉ LowK then
              (URep.matEntry (URep.irrRep (Equiv.Perm (X l)) k)
                (URep.conjAvgMat (URep.irrRep (Equiv.Perm (X l)) k) (stab r)
                  (((Real.sqrt ((URep.irrRep (Equiv.Perm (X l)) k).dim : ℝ) : ℝ) : ℂ) •
                    (Smat k j * Smat k j *
                      ((URep.irrRep (Equiv.Perm (X l)) k).mat (W_choice r))ᴴ))) π).re
            else 0)
          simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
          refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _))
          by_cases hk : k ∉ LowK
          · simp only [hk, ↓reduceIte]
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
          · simp only [hk, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0)]
            positivity
        -- Step 3: Apply `(Ew4)` (`q = 2`) and `(Cr4)` (`q = b + 1 ≤ 5`) for each `k ∈ ShellAct j`
        have hk_avg : ∀ k ∈ ShellAct j,
            (1 / (((V l).descFactorial b : ℕ) : ℝ)) *
              ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l), Q2_prob l π *
                ‖URep.matEntry (URep.irrRep (Equiv.Perm (X l)) k)
                  (URep.conjAvgMat (URep.irrRep (Equiv.Perm (X l)) k) (stab r)
                    (((Real.sqrt ((URep.irrRep (Equiv.Perm (X l)) k).dim : ℝ) : ℝ) : ℂ) •
                      (Smat k j * Smat k j *
                        ((URep.irrRep (Equiv.Perm (X l)) k).mat (W_choice r))ᴴ))) π‖ ^ 2 ≤
            Real.exp (23000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) *
              ((Smat k j * Smat k j).trace.re) ^ 2 := by
          intro k hk
          let ρ := URep.irrRep (Equiv.Perm (X l)) k
          have hirr := URep.irrRep_isIrred (Equiv.Perm (X l)) k
          have hpos_k : 0 < eigCount (URep.evalAlg_isHermitian ρ (torusLapAlg_symm l))
              (((j + 1 : ℕ) : ℝ) / (R l) ^ 2) := (Finset.mem_filter.mp hk).2
          have h1j : (1 : ℝ) + ((j + 1 : ℕ) : ℝ) = 2 + (j : ℝ) := by push_cast; ring
          have h2j : (2 : ℝ) + ((j + 1 : ℕ) : ℝ) = 3 + (j : ℝ) := by push_cast; ring
          have hlog2_le : Real.log 2 ≤ 1 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
          have hnn_f : 0 ≤ (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ)) :=
            mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
          -- Inner `(Ew4)` bound for each fixed `r : Fin b ↪ X l`
          have hew_r : ∀ r : Fin b ↪ X l,
              ∑ π : Equiv.Perm (X l), Q2_prob l π *
                ‖URep.matEntry ρ
                  (URep.conjAvgMat ρ (stab r)
                    (((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) •
                      (Smat k j * Smat k j * (ρ.mat (W_choice r))ᴴ))) π‖ ^ 2 ≤
              Real.exp (11000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) *
                ((ρ.dim : ℝ) * hsNormSq (URep.conjAvgMat ρ (stab r)
                  (Smat k j * Smat k j * (ρ.mat (W_choice r))ᴴ))) := by
            intro r
            let B := URep.conjAvgMat ρ (stab r)
              (((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) • (Smat k j * Smat k j * (ρ.mat (W_choice r))ᴴ))
            rw [sum_Q2_prob_eq_twoBlock_avg l]
            let w_m : Fin (V l + 1) → (X l → Fin 2) := fun m x => if (eX x).1 < m.1 then 0 else 1
            have hterm_m : ∀ m : Fin (V l + 1),
                (1 / ((Fintype.card (Equiv.Perm (X l)) : ℝ) * (Fintype.card (partSubgroup (w_m m)) : ℝ))) *
                  ∑ g : Equiv.Perm (X l), ∑ h : partSubgroup (w_m m),
                    ‖URep.matEntry ρ B (g * h.1 * g⁻¹)‖ ^ 2 ≤
                Real.exp (11000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) * hsNormSq B := by
              intro m
              have hew := URep.ew4_bound hirr (partSubgroup (w_m m)) B
              have hfn2 := irrep_torus_lowEnergy_end_bound (by norm_num : 1 ≤ 2) (w_m m) hirr
                (Nat.cast_nonneg (j + 1)) hpos_k
              rw [h1j, h2j] at hfn2
              have hlog4804 : Real.log (2402 * (2 : ℝ)) ≤ 13 := by
                have hle : 2402 * (2 : ℝ) ≤ (2 : ℝ) ^ (13 : ℕ) := by norm_num
                have hl := Real.log_le_log (by norm_num) hle
                rw [Real.log_pow] at hl; push_cast at hl; linarith
              have hcoef : 20 * ((2 : ℕ) : ℝ) + 768 * (Real.log (2402 * ((2 : ℕ) : ℝ)) + 1) ≤ 11000 := by
                push_cast; linarith
              have hfn2' : (Module.finrank ℂ (URep.EndRep (ρ.restrict (partSubgroup (w_m m)))) : ℝ) ≤
                  Real.exp (11000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) :=
                hfn2.trans (Real.exp_le_exp.mpr (by
                  rw [mul_assoc, mul_assoc]
                  exact mul_le_mul_of_nonneg_right hcoef hnn_f))
              exact hew.trans (mul_le_mul_of_nonneg_right hfn2' (hsNormSq_nonneg B))
            have hhs_B : hsNormSq B = (ρ.dim : ℝ) * hsNormSq (URep.conjAvgMat ρ (stab r)
                (Smat k j * Smat k j * (ρ.mat (W_choice r))ᴴ)) := by
              have hB_smul : B = ((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) •
                  URep.conjAvgMat ρ (stab r) (Smat k j * Smat k j * (ρ.mat (W_choice r))ᴴ) := by
                dsimp only [B]; unfold URep.conjAvgMat
                simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
                rw [smul_comm]
              rw [hB_smul]
              unfold hsNormSq
              simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
                Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.mul_sum]
            rw [← hhs_B]
            calc (1 / ((V l : ℝ) + 1)) * ∑ m : Fin (V l + 1), _
                ≤ (1 / ((V l : ℝ) + 1)) * ∑ _m : Fin (V l + 1),
                    (Real.exp (11000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) * hsNormSq B) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hterm_m m) (by positivity)
              _ = Real.exp (11000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) * hsNormSq B := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  push_cast
                  have hV1 : (0 : ℝ) < (V l : ℝ) + 1 := by positivity
                  field_simp [hV1.ne']
          -- Average over `r` via `avg_embedding_eq_avg_perm` and apply `URep.cr4_avg_bound`!
          have hcr_avg : (1 / (((V l).descFactorial b : ℕ) : ℝ)) *
              ∑ r : Fin b ↪ X l, (ρ.dim : ℝ) *
                hsNormSq (URep.conjAvgMat ρ (stab r) (Smat k j * Smat k j * (ρ.mat (W_choice r))ᴴ)) ≤
              Real.exp (12000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) *
                ((Smat k j * Smat k j).trace.re) ^ 2 := by
            rw [avg_embedding_eq_avg_perm r0]
            have hconj_rw : ∀ g : Equiv.Perm (X l),
                hsNormSq (URep.conjAvgMat ρ (stab (r0.trans g.toEmbedding))
                  (Smat k j * Smat k j * (ρ.mat (W_choice (r0.trans g.toEmbedding)))ᴴ)) =
                hsNormSq (URep.conjAvgMat ρ ((stab r0).map (MulAut.conj g).toMonoidHom)
                  (Smat k j * Smat k j * (ρ.mat (W_choice (r0.trans g.toEmbedding)))ᴴ)) := fun g => by
              rw [stab_trans_eq_conj r0 g]
            simp_rw [hconj_rw]
            have hcr := URep.cr4_avg_bound hirr (stab r0) (Smat k j) (hSmat_h k j)
              (fun g => (ρ.mat (W_choice (r0.trans g.toEmbedding)))ᴴ)
              (fun g => by rw [Matrix.conjTranspose_conjTranspose]; exact ρ.mat_mul_conjTranspose _)
            have hfn2 := irrep_torus_lowEnergy_end_bound (Nat.succ_pos b) P_r0 hirr
              (Nat.cast_nonneg (j + 1)) hpos_k
            rw [← hP_r0, h1j, h2j] at hfn2
            have hb5 : ((b + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : b + 1 ≤ 5)
            have hlog5 : Real.log (2402 * ((b + 1 : ℕ) : ℝ)) ≤ 14 := by
              have hle : 2402 * ((b + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ) := by linarith
              have hl := Real.log_le_log (by positivity) hle
              rw [Real.log_pow] at hl
              have h14 : ((14 : ℕ) : ℝ) * Real.log 2 ≤ 14 := by
                have : ((14 : ℕ) : ℝ) = 14 := by norm_num
                rw [this]; linarith
              exact hl.trans h14
            have hcoef : 20 * ((b + 1 : ℕ) : ℝ) +
                768 * (Real.log (2402 * ((b + 1 : ℕ) : ℝ)) + 1) ≤ 12000 := by linarith
            have hfn2' : (Module.finrank ℂ (URep.EndRep (ρ.restrict (stab r0))) : ℝ) ≤
                Real.exp (12000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) :=
              hfn2.trans (Real.exp_le_exp.mpr (by
                rw [mul_assoc, mul_assoc]
                exact mul_le_mul_of_nonneg_right hcoef hnn_f))
            exact hcr.trans (mul_le_mul_of_nonneg_right hfn2' (sq_nonneg _))
          calc (1 / (((V l).descFactorial b : ℕ) : ℝ)) * ∑ r : Fin b ↪ X l, _
              ≤ (1 / (((V l).descFactorial b : ℕ) : ℝ)) * ∑ r : Fin b ↪ X l,
                  (Real.exp (11000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) *
                    ((ρ.dim : ℝ) * hsNormSq (URep.conjAvgMat ρ (stab r)
                      (Smat k j * Smat k j * (ρ.mat (W_choice r))ᴴ)))) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hew_r r) (by positivity)
            _ = Real.exp (11000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) *
                  ((1 / (((V l).descFactorial b : ℕ) : ℝ)) * ∑ r : Fin b ↪ X l,
                    (ρ.dim : ℝ) * hsNormSq (URep.conjAvgMat ρ (stab r)
                      (Smat k j * Smat k j * (ρ.mat (W_choice r))ᴴ))) := by
                rw [← Finset.mul_sum]; ring
            _ ≤ Real.exp (11000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) *
                  (Real.exp (12000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) *
                    ((Smat k j * Smat k j).trace.re) ^ 2) :=
                mul_le_mul_of_nonneg_left hcr_avg (Real.exp_pos _).le
            _ = Real.exp (23000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) *
                  ((Smat k j * Smat k j).trace.re) ^ 2 := by
                rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        -- Step 4: Bound `∑_{k ∈ ShellAct j} (tr(S_{k,j}^2))^2 ≤ exp(-2 v j / R^2) * (torusD l (j+1))^2`
        have htr_k : ∀ k ∈ ShellAct j,
            0 ≤ (Smat k j * Smat k j).trace.re ∧
            (Smat k j * Smat k j).trace.re ≤ Real.exp (-v * (j : ℝ) / (R l) ^ 2) *
              (eigCount (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k) (torusLapAlg_symm l))
                (((j + 1 : ℕ) : ℝ) / (R l) ^ 2) : ℝ) := by
          intro k _
          rw [hSmat_sq, hermFunc_trace_re]
          constructor
          · exact Finset.sum_nonneg fun i _ => by split_ifs; exact (Real.exp_pos _).le; exact le_rfl
          · have h1 : ∀ i : Fin (URep.irrRep (Equiv.Perm (X l)) k).dim,
                (if (j : ℝ) / (R l) ^ 2 ≤
                    (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k) (torusLapAlg_symm l)).eigenvalues i ∧
                    (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k) (torusLapAlg_symm l)).eigenvalues i <
                      ((j + 1 : ℕ) : ℝ) / (R l) ^ 2
                  then Real.exp (-v * (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k) (torusLapAlg_symm l)).eigenvalues i)
                  else 0) ≤
                if (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k) (torusLapAlg_symm l)).eigenvalues i ≤
                    ((j + 1 : ℕ) : ℝ) / (R l) ^ 2
                then Real.exp (-v * (j : ℝ) / (R l) ^ 2) else 0 := fun i => by
              split_ifs with h1 h2
              · have hmul : v * ((j : ℝ) / (R l) ^ 2) ≤
                    v * (URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k) (torusLapAlg_symm l)).eigenvalues i :=
                  mul_le_mul_of_nonneg_left h1.1 hv_pos.le
                exact Real.exp_le_exp.mpr (by
                  have hrew : -v * (j : ℝ) / (R l) ^ 2 = -(v * ((j : ℝ) / (R l) ^ 2)) := by ring
                  linarith)
              · exact absurd h1.2.le h2
              · exact (Real.exp_pos _).le
              · exact le_rfl
            refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
        have hsum_tr_sq : ∑ k ∈ ShellAct j, ((Smat k j * Smat k j).trace.re) ^ 2 ≤
            Real.exp (-2 * v * (j : ℝ) / (R l) ^ 2) * (torusD l ((j + 1 : ℕ) : ℝ) : ℝ) ^ 2 := by
          let hkH := fun k : Fin (URep.irrCount (Equiv.Perm (X l))) =>
            URep.evalAlg_isHermitian (URep.irrRep (Equiv.Perm (X l)) k) (torusLapAlg_symm l)
          have hsq_sum : ∑ k ∈ ShellAct j,
              (eigCount (hkH k) (((j + 1 : ℕ) : ℝ) / (R l) ^ 2) : ℝ) ^ 2 ≤
              (∑ k ∈ ShellAct j,
                (eigCount (hkH k) (((j + 1 : ℕ) : ℝ) / (R l) ^ 2) : ℝ)) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.cast_nonneg _
          have hle_D : ∑ k ∈ ShellAct j,
              (eigCount (hkH k) (((j + 1 : ℕ) : ℝ) / (R l) ^ 2) : ℝ) ≤ (torusD l ((j + 1 : ℕ) : ℝ) : ℝ) := by
            unfold torusD; rw [Nat.cast_sum]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
          calc ∑ k ∈ ShellAct j, ((Smat k j * Smat k j).trace.re) ^ 2
              ≤ ∑ k ∈ ShellAct j, (Real.exp (-v * (j : ℝ) / (R l) ^ 2) *
                  (eigCount (hkH k) (((j + 1 : ℕ) : ℝ) / (R l) ^ 2) : ℝ)) ^ 2 :=
                Finset.sum_le_sum fun k hk =>
                  pow_le_pow_left₀ (htr_k k hk).1 (htr_k k hk).2 2
            _ = (Real.exp (-v * (j : ℝ) / (R l) ^ 2)) ^ 2 *
                  ∑ k ∈ ShellAct j, (eigCount (hkH k) (((j + 1 : ℕ) : ℝ) / (R l) ^ 2) : ℝ) ^ 2 := by
                simp_rw [mul_pow, ← Finset.mul_sum]
            _ ≤ Real.exp (-2 * v * (j : ℝ) / (R l) ^ 2) * (torusD l ((j + 1 : ℕ) : ℝ) : ℝ) ^ 2 := by
                have hexp2 : (Real.exp (-v * (j : ℝ) / (R l) ^ 2)) ^ 2 =
                    Real.exp (-2 * v * (j : ℝ) / (R l) ^ 2) := by
                  rw [sq, ← Real.exp_add]; congr 1; ring
                rw [hexp2]
                refine mul_le_mul_of_nonneg_left (hsq_sum.trans (pow_le_pow_left₀
                  (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hle_D 2)) (Real.exp_pos _).le
        have hShell_card : ((ShellAct j).card : ℝ) ≤ (torusD l ((j + 1 : ℕ) : ℝ) : ℝ) := by
          have hnat : (ShellAct j).card ≤ torusD l ((j + 1 : ℕ) : ℝ) := by
            unfold torusD
            calc (ShellAct j).card = ∑ _k ∈ ShellAct j, 1 := by simp
              _ ≤ ∑ k ∈ ShellAct j, eigCount _ (((j + 1 : ℕ) : ℝ) / (R l) ^ 2) :=
                  Finset.sum_le_sum fun k hk => (Finset.mem_filter.mp hk).2
              _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          exact_mod_cast hnat
        -- Combine Steps 1-4 and take square root!
        have hD_bd : (torusD l ((j + 1 : ℕ) : ℝ) : ℝ) ≤
            Real.exp (C_ar4 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) := by
          have h1 := torusD_bound l (Nat.cast_nonneg (j + 1))
          have h1j : (1 : ℝ) + ((j + 1 : ℕ) : ℝ) = 2 + (j : ℝ) := by push_cast; ring
          have h2j : (2 : ℝ) + ((j + 1 : ℕ) : ℝ) = 3 + (j : ℝ) := by push_cast; ring
          rwa [h1j, h2j] at h1
        have hv_ratio : a_frac * uScale β l ≤ v / (R l) ^ 2 := by
          have hu_le : uScale β l ≤ β l / (R l) ^ 2 := min_le_right _ _
          have h1 : a_frac * (β l / (R l) ^ 2) ≤ v / (R l) ^ 2 := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hv_lo (sq_nonneg _)
          exact (mul_le_mul_of_nonneg_left hu_le ha_pos.le).trans h1
        have hL1j_sq : L1j ^ 2 ≤
            (Real.exp (C_shell * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ)) -
              a_frac * uScale β l * (j : ℝ))) ^ 2 := by
          have hstep1 : L1j ^ 2 ≤ ((ShellAct j).card : ℝ) * ∑ k ∈ ShellAct j,
              ((1 / (((V l).descFactorial b : ℕ) : ℝ)) *
                ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l), Q2_prob l π *
                  ‖URep.matEntry (URep.irrRep (Equiv.Perm (X l)) k)
                    (URep.conjAvgMat (URep.irrRep (Equiv.Perm (X l)) k) (stab r)
                      (((Real.sqrt ((URep.irrRep (Equiv.Perm (X l)) k).dim : ℝ) : ℝ) : ℂ) •
                        (Smat k j * Smat k j *
                          ((URep.irrRep (Equiv.Perm (X l)) k).mat (W_choice r))ᴴ))) π‖ ^ 2) := by
            refine hcs1.trans ?_
            have h1 : (1 / (((V l).descFactorial b : ℕ) : ℝ)) *
                ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l), Q2_prob l π * (err j r π) ^ 2 ≤
                (1 / (((V l).descFactorial b : ℕ) : ℝ)) *
                  ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l), Q2_prob l π *
                    (((ShellAct j).card : ℝ) * ∑ k ∈ ShellAct j,
                      ‖URep.matEntry (URep.irrRep (Equiv.Perm (X l)) k)
                        (URep.conjAvgMat (URep.irrRep (Equiv.Perm (X l)) k) (stab r)
                          (((Real.sqrt ((URep.irrRep (Equiv.Perm (X l)) k).dim : ℝ) : ℝ) : ℂ) •
                            (Smat k j * Smat k j *
                              ((URep.irrRep (Equiv.Perm (X l)) k).mat (W_choice r))ᴴ))) π‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun π _ =>
                mul_le_mul_of_nonneg_left (hcs2 r π) (Q2_prob_nonneg l π)) (by positivity)
            refine h1.trans_eq ?_
            simp_rw [mul_left_comm (Q2_prob l _) ((ShellAct j).card : ℝ), ← Finset.mul_sum,
              mul_left_comm (1 / (((V l).descFactorial b : ℕ) : ℝ)) ((ShellAct j).card : ℝ)]
            congr 1
            have hpush : ∀ (r : Fin b ↪ X l) (π : Equiv.Perm (X l)),
                Q2_prob l π * ∑ k ∈ ShellAct j,
                  ‖URep.matEntry (URep.irrRep (Equiv.Perm (X l)) k)
                    (URep.conjAvgMat (URep.irrRep (Equiv.Perm (X l)) k) (stab r)
                      (((Real.sqrt ((URep.irrRep (Equiv.Perm (X l)) k).dim : ℝ) : ℝ) : ℂ) •
                        (Smat k j * Smat k j *
                          ((URep.irrRep (Equiv.Perm (X l)) k).mat (W_choice r))ᴴ))) π‖ ^ 2 =
                ∑ k ∈ ShellAct j, Q2_prob l π *
                  ‖URep.matEntry (URep.irrRep (Equiv.Perm (X l)) k)
                    (URep.conjAvgMat (URep.irrRep (Equiv.Perm (X l)) k) (stab r)
                      (((Real.sqrt ((URep.irrRep (Equiv.Perm (X l)) k).dim : ℝ) : ℝ) : ℂ) •
                        (Smat k j * Smat k j *
                          ((URep.irrRep (Equiv.Perm (X l)) k).mat (W_choice r))ᴴ))) π‖ ^ 2 := fun _ _ =>
              Finset.mul_sum _ _ _
            simp_rw [hpush]
            have hswap : ∀ r : Fin b ↪ X l,
                ∑ π : Equiv.Perm (X l), ∑ k ∈ ShellAct j, Q2_prob l π *
                  ‖URep.matEntry (URep.irrRep (Equiv.Perm (X l)) k)
                    (URep.conjAvgMat (URep.irrRep (Equiv.Perm (X l)) k) (stab r)
                      (((Real.sqrt ((URep.irrRep (Equiv.Perm (X l)) k).dim : ℝ) : ℝ) : ℂ) •
                        (Smat k j * Smat k j *
                          ((URep.irrRep (Equiv.Perm (X l)) k).mat (W_choice r))ᴴ))) π‖ ^ 2 =
                ∑ k ∈ ShellAct j, ∑ π : Equiv.Perm (X l), Q2_prob l π *
                  ‖URep.matEntry (URep.irrRep (Equiv.Perm (X l)) k)
                    (URep.conjAvgMat (URep.irrRep (Equiv.Perm (X l)) k) (stab r)
                      (((Real.sqrt ((URep.irrRep (Equiv.Perm (X l)) k).dim : ℝ) : ℝ) : ℂ) •
                        (Smat k j * Smat k j *
                          ((URep.irrRep (Equiv.Perm (X l)) k).mat (W_choice r))ᴴ))) π‖ ^ 2 := fun _ =>
              Finset.sum_comm
            simp_rw [hswap]
            rw [Finset.sum_comm, Finset.mul_sum]
          have hstep2 : L1j ^ 2 ≤
              (torusD l ((j + 1 : ℕ) : ℝ) : ℝ) ^ 3 *
                Real.exp (23000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) *
                Real.exp (-2 * v * (j : ℝ) / (R l) ^ 2) := by
            have hsum_k : ∑ k ∈ ShellAct j,
                ((1 / (((V l).descFactorial b : ℕ) : ℝ)) * ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l),
                  Q2_prob l π *
                    ‖URep.matEntry (URep.irrRep (Equiv.Perm (X l)) k)
                      (URep.conjAvgMat (URep.irrRep (Equiv.Perm (X l)) k) (stab r)
                        (((Real.sqrt ((URep.irrRep (Equiv.Perm (X l)) k).dim : ℝ) : ℝ) : ℂ) •
                          (Smat k j * Smat k j *
                            ((URep.irrRep (Equiv.Perm (X l)) k).mat (W_choice r))ᴴ))) π‖ ^ 2) ≤
                Real.exp (23000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) *
                  (Real.exp (-2 * v * (j : ℝ) / (R l) ^ 2) * (torusD l ((j + 1 : ℕ) : ℝ) : ℝ) ^ 2) :=
              (Finset.sum_le_sum hk_avg).trans
                (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_tr_sq (Real.exp_pos _).le)
            calc L1j ^ 2
                ≤ ((ShellAct j).card : ℝ) *
                    (Real.exp (23000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) *
                      (Real.exp (-2 * v * (j : ℝ) / (R l) ^ 2) * (torusD l ((j + 1 : ℕ) : ℝ) : ℝ) ^ 2)) :=
                  hstep1.trans (mul_le_mul_of_nonneg_left hsum_k (Nat.cast_nonneg _))
              _ ≤ (torusD l ((j + 1 : ℕ) : ℝ) : ℝ) *
                    (Real.exp (23000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) *
                      (Real.exp (-2 * v * (j : ℝ) / (R l) ^ 2) * (torusD l ((j + 1 : ℕ) : ℝ) : ℝ) ^ 2)) :=
                  mul_le_mul_of_nonneg_right hShell_card (by positivity)
              _ = _ := by ring
          refine hstep2.trans ?_
          have hD3 : (torusD l ((j + 1 : ℕ) : ℝ) : ℝ) ^ 3 ≤
              Real.exp (3 * C_ar4 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) := by
            calc (torusD l ((j + 1 : ℕ) : ℝ) : ℝ) ^ 3
                ≤ (Real.exp (C_ar4 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ)))) ^ 3 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) hD_bd 3
              _ = Real.exp (3 * C_ar4 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) := by
                  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          have hv_exp : Real.exp (-2 * v * (j : ℝ) / (R l) ^ 2) ≤
              Real.exp (-2 * a_frac * uScale β l * (j : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : -2 * v * (j : ℝ) / (R l) ^ 2 = -2 * (v / (R l) ^ 2) * (j : ℝ) := by ring
            rw [h1]
            nlinarith [hv_ratio, Nat.cast_nonneg (α := ℝ) j]
          calc (torusD l ((j + 1 : ℕ) : ℝ) : ℝ) ^ 3 *
                Real.exp (23000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) *
                Real.exp (-2 * v * (j : ℝ) / (R l) ^ 2)
              ≤ Real.exp (3 * C_ar4 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) *
                  Real.exp (23000 * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))) *
                  Real.exp (-2 * a_frac * uScale β l * (j : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hD3 (Real.exp_pos _).le) hv_exp
                  (Real.exp_pos _).le (by positivity)
            _ = (Real.exp (C_shell * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ)) -
                  a_frac * uScale β l * (j : ℝ))) ^ 2 := by
                rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]
                congr 1; dsimp only [C_shell]; ring
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Real.exp_pos _).le hL1j_sq
      -- Sum `hshell_bd` over `j ∈ Finset.Ico j0 Jmax` and compare against `(V l)^(-10)`!
      have hj0_lo : (1 / 24 : ℝ) * (uScale β l) ^ (-(4 : ℝ)) * (Real.log (V l : ℝ)) ^ 5 ≤ (j0 : ℝ) := by
        have hX_ge : (48 : ℝ) ≤ (uScale β l) ^ (-(4 : ℝ)) * (Real.log (V l : ℝ)) ^ 5 := by
          have hu4 : (1 : ℝ) ≤ (uScale β l) ^ (-(4 : ℝ)) := by
            rw [Real.rpow_neg hu.le, one_le_inv₀ (by positivity)]
            exact Real.rpow_le_one hu.le hu1 (by norm_num)
          have hl5 : (48 : ℝ) ≤ (Real.log (V l : ℝ)) ^ 5 :=
            hlog_ge48.trans (le_self_pow₀ hlog1 (by norm_num))
          nlinarith
        have hK_ge : (uScale β l) ^ (-(4 : ℝ)) * (Real.log (V l : ℝ)) ^ 5 - 1 ≤ (K l : ℝ) := by
          have h := Nat.lt_floor_add_one ((uScale β l) ^ (-(4 : ℝ)) * (Real.log (V l : ℝ)) ^ 5)
          dsimp only [K]; linarith
        have hj0_div : (K l : ℝ) / 12 - 1 ≤ (j0 : ℝ) := by
          have hnat : K l < 12 * (j0 + 1) := by dsimp only [j0]; omega
          have hR : (K l : ℝ) < 12 * ((j0 : ℝ) + 1) := by exact_mod_cast hnat
          linarith
        linarith
      have hj0_ge2 : 2 ≤ j0 := by
        have hu4 : (1 : ℝ) ≤ (uScale β l) ^ (-(4 : ℝ)) := by
          rw [Real.rpow_neg hu.le, one_le_inv₀ (by positivity)]
          exact Real.rpow_le_one hu.le hu1 (by norm_num)
        have hl5 : (48 : ℝ) ≤ (Real.log (V l : ℝ)) ^ 5 :=
          hlog_ge48.trans (le_self_pow₀ hlog1 (by norm_num))
        have h2 : (2 : ℝ) ≤ (j0 : ℝ) := by nlinarith
        exact_mod_cast h2
      have hterm_exp : ∀ j ∈ Finset.Ico j0 Jmax,
          Real.exp (C_shell * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ)) -
            a_frac * uScale β l * (j : ℝ)) ≤
          Real.exp (-(a_frac / 48) * (Real.log (V l : ℝ)) ^ 5) := by
        intro j hj
        obtain ⟨hj_ge, hj_lt⟩ := Finset.mem_Ico.mp hj
        have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (hj0_ge2.trans hj_ge)
        have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
        -- `log (3 + j) ≤ 4 * log V` since `3 + j ≤ 3 + Jmax ≤ V^4`
        have hlog3j : Real.log (3 + (j : ℝ)) ≤ 4 * Real.log (V l : ℝ) := by
          have h27 : (27 : ℝ) ≤ (V l : ℝ) := by exact_mod_cast V_ge_27 l
          have hR2_le : (R l) ^ 2 ≤ (V l : ℝ) := by
            rw [V_eq_R_cube l]
            have hR1 : (1 : ℝ) ≤ R l := by unfold R; linarith [Nat.cast_nonneg (α := ℝ) l]
            nlinarith [sq_nonneg (R l)]
          have hj_le_Jmax : (j : ℝ) ≤ (Jmax : ℝ) := by exact_mod_cast hj_lt.le
          have hJmax_le : (Jmax : ℝ) ≤ 3 * (V l : ℝ) ^ 2 + 1 := by
            dsimp only [Jmax]
            have hR_eq : (l : ℝ) + 3 = R l := rfl
            push_cast; rw [hR_eq]; nlinarith
          have hV2 : (27 : ℝ) ^ 2 ≤ (V l : ℝ) ^ 2 := by nlinarith
          have hV4 : (V l : ℝ) ^ (4 : ℕ) = (V l : ℝ) ^ 2 * (V l : ℝ) ^ 2 := by ring
          have hleV4 : 3 + (j : ℝ) ≤ (V l : ℝ) ^ (4 : ℕ) := by nlinarith
          have h1 := Real.log_le_log (by positivity) hleV4
          simpa [Real.log_pow] using h1
        -- `(2 + j)^(3/4) ≤ 2 * j^(3/4)`
        have h2j34 : (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) ≤ 2 * (j : ℝ) ^ ((3 : ℝ) / 4) := by
          have h1 : 2 + (j : ℝ) ≤ 2 * (j : ℝ) := by linarith
          have h2 : (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) ≤ (2 * (j : ℝ)) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          rw [Real.mul_rpow (by norm_num) hj_pos.le] at h2
          have h2p : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
            conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          nlinarith [Real.rpow_nonneg hj_pos.le ((3 : ℝ) / 4)]
        -- `8 * C_shell * log V ≤ (a_frac / 2) * u * j^(1/4)`
        have hdom : 8 * C_shell * Real.log (V l : ℝ) ≤
            (a_frac / 2) * uScale β l * (j : ℝ) ^ ((1 : ℝ) / 4) := by
          have hj0_rpow : ((1 / 24 : ℝ) ^ ((1 : ℝ) / 4)) * (uScale β l) ^ (-(1 : ℝ)) *
              (Real.log (V l : ℝ)) ^ ((5 : ℝ) / 4) ≤ (j0 : ℝ) ^ ((1 : ℝ) / 4) := by
            have h1 := Real.rpow_le_rpow (by positivity) hj0_lo (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hu.le, ← Real.rpow_natCast (Real.log (V l : ℝ)) 5,
              ← Real.rpow_mul (by linarith)] at h1
            have ha1 : (-(4 : ℝ)) * ((1 : ℝ) / 4) = -(1 : ℝ) := by norm_num
            have ha2 : ((5 : ℕ) : ℝ) * ((1 : ℝ) / 4) = (5 : ℝ) / 4 := by norm_num
            rw [ha1, ha2] at h1
            exact h1
          have huj0 : ((1 / 24 : ℝ) ^ ((1 : ℝ) / 4)) * (Real.log (V l : ℝ)) ^ ((5 : ℝ) / 4) ≤
              uScale β l * (j0 : ℝ) ^ ((1 : ℝ) / 4) := by
            have h1 := mul_le_mul_of_nonneg_left hj0_rpow hu.le
            have hcancel : uScale β l * (((1 / 24 : ℝ) ^ ((1 : ℝ) / 4)) * (uScale β l) ^ (-(1 : ℝ)) *
                (Real.log (V l : ℝ)) ^ ((5 : ℝ) / 4)) =
                ((1 / 24 : ℝ) ^ ((1 : ℝ) / 4)) * (Real.log (V l : ℝ)) ^ ((5 : ℝ) / 4) := by
              rw [Real.rpow_neg_one]; field_simp [hu.ne']
            linarith
          have huj : uScale β l * (j0 : ℝ) ^ ((1 : ℝ) / 4) ≤
              uScale β l * (j : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj_ge) (by norm_num)) hu.le
          have hreq1 : ((16 * C_shell / (a_frac * ((1 / 24 : ℝ) ^ ((1 : ℝ) / 4)))) ^ 4) ≤
              Real.log (V l : ℝ) :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hl_log)
          have hreq_rpow : 16 * C_shell / (a_frac * ((1 / 24 : ℝ) ^ ((1 : ℝ) / 4))) ≤
              (Real.log (V l : ℝ)) ^ ((1 : ℝ) / 4) := by
            have h1 := Real.rpow_le_rpow (by positivity) hreq1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rwa [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
              show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at h1
          have h54 : (Real.log (V l : ℝ)) ^ ((5 : ℝ) / 4) =
              Real.log (V l : ℝ) * (Real.log (V l : ℝ)) ^ ((1 : ℝ) / 4) := by
            conv_rhs => arg 1; rw [← Real.rpow_one (Real.log (V l : ℝ))]
            rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
          have hden_pos : 0 < a_frac * ((1 / 24 : ℝ) ^ ((1 : ℝ) / 4)) := by positivity
          have hmul_req : 16 * C_shell ≤
              a_frac * ((1 / 24 : ℝ) ^ ((1 : ℝ) / 4)) * (Real.log (V l : ℝ)) ^ ((1 : ℝ) / 4) :=
            ((div_le_iff₀ hden_pos).mp hreq_rpow).trans_eq (mul_comm _ _)
          have hmul_log : 8 * C_shell * Real.log (V l : ℝ) ≤
              (a_frac / 2) * (((1 / 24 : ℝ) ^ ((1 : ℝ) / 4)) * (Real.log (V l : ℝ)) ^ ((5 : ℝ) / 4)) := by
            rw [h54]
            have h1 := mul_le_mul_of_nonneg_right hmul_req (by linarith : 0 ≤ Real.log (V l : ℝ))
            linarith
          have hmul_a : (a_frac / 2) * (((1 / 24 : ℝ) ^ ((1 : ℝ) / 4)) * (Real.log (V l : ℝ)) ^ ((5 : ℝ) / 4)) ≤
              (a_frac / 2) * (uScale β l * (j : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left (huj0.trans huj) (by positivity)
          linarith
        -- Combine: exponent `≤ -(a_frac / 2) * u * j ≤ -(a_frac / 48) * (log V)^5`
        refine Real.exp_le_exp.mpr ?_
        have hj34_14 : (j : ℝ) ^ ((1 : ℝ) / 4) * (j : ℝ) ^ ((3 : ℝ) / 4) = (j : ℝ) := by
          rw [← Real.rpow_add hj_pos]; norm_num
        have hpart1 : C_shell * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ)) ≤
            (a_frac / 2) * uScale β l * (j : ℝ) := by
          calc C_shell * (2 + (j : ℝ)) ^ ((3 : ℝ) / 4) * Real.log (3 + (j : ℝ))
              ≤ C_shell * (2 * (j : ℝ) ^ ((3 : ℝ) / 4)) * (4 * Real.log (V l : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h2j34 hCshell_pos.le) hlog3j
                  (Real.log_nonneg (by linarith)) (by positivity)
            _ = (8 * C_shell * Real.log (V l : ℝ)) * (j : ℝ) ^ ((3 : ℝ) / 4) := by ring
            _ ≤ ((a_frac / 2) * uScale β l * (j : ℝ) ^ ((1 : ℝ) / 4)) * (j : ℝ) ^ ((3 : ℝ) / 4) :=
                mul_le_mul_of_nonneg_right hdom (Real.rpow_nonneg hj_pos.le _)
            _ = (a_frac / 2) * uScale β l * ((j : ℝ) ^ ((1 : ℝ) / 4) * (j : ℝ) ^ ((3 : ℝ) / 4)) := by ring
            _ = (a_frac / 2) * uScale β l * (j : ℝ) := by rw [hj34_14]
        have hu3 : (1 : ℝ) ≤ (uScale β l) ^ (-(3 : ℝ)) := by
          rw [Real.rpow_neg hu.le, one_le_inv₀ (by positivity)]
          exact Real.rpow_le_one hu.le hu1 (by norm_num)
        have huj_ge : (1 / 24 : ℝ) * (Real.log (V l : ℝ)) ^ 5 ≤ uScale β l * (j : ℝ) := by
          have hj_ge_R : (j0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge
          have h1 : uScale β l * ((1 / 24 : ℝ) * (uScale β l) ^ (-(4 : ℝ)) * (Real.log (V l : ℝ)) ^ 5) ≤
              uScale β l * (j : ℝ) :=
            mul_le_mul_of_nonneg_left (hj0_lo.trans hj_ge_R) hu.le
          have h2 : uScale β l * ((1 / 24 : ℝ) * (uScale β l) ^ (-(4 : ℝ)) * (Real.log (V l : ℝ)) ^ 5) =
              (1 / 24 : ℝ) * (uScale β l) ^ (-(3 : ℝ)) * (Real.log (V l : ℝ)) ^ 5 := by
            have h3 : uScale β l * (uScale β l) ^ (-(4 : ℝ)) = (uScale β l) ^ (-(3 : ℝ)) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (uScale β l)]
              rw [← Real.rpow_add hu]; congr 1; norm_num
            calc uScale β l * ((1 / 24 : ℝ) * (uScale β l) ^ (-(4 : ℝ)) * (Real.log (V l : ℝ)) ^ 5)
                = (1 / 24 : ℝ) * (uScale β l * (uScale β l) ^ (-(4 : ℝ))) * (Real.log (V l : ℝ)) ^ 5 := by ring
              _ = _ := by rw [h3]
          rw [h2] at h1
          have h3 : (1 / 24 : ℝ) * (Real.log (V l : ℝ)) ^ 5 ≤
              (1 / 24 : ℝ) * (uScale β l) ^ (-(3 : ℝ)) * (Real.log (V l : ℝ)) ^ 5 := by
            nlinarith [pow_nonneg (by linarith : 0 ≤ Real.log (V l : ℝ)) 5]
          exact h3.trans h1
        nlinarith [ha_pos]
      -- Triangle inequality over `j ∈ Finset.Ico j0 Jmax`
      have htri : (1 / (((V l).descFactorial b : ℕ) : ℝ)) *
            ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l),
              Q2_prob l π *
                |conjAvg r (fun σ => L_heat l v (σ * W_choice r)) π - g_fn r (W_choice r) π| ≤
          ∑ j ∈ Finset.Ico j0 Jmax,
            ((1 / (((V l).descFactorial b : ℕ) : ℝ)) *
              ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l), Q2_prob l π * |err j r π|) := by
        simp_rw [hrem_eq]
        have h1 : ∀ (r : Fin b ↪ X l) (π : Equiv.Perm (X l)),
            Q2_prob l π * |∑ j ∈ Finset.Ico j0 Jmax, err j r π| ≤
            ∑ j ∈ Finset.Ico j0 Jmax, Q2_prob l π * |err j r π| := fun r π => by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Q2_prob_nonneg l π)
        calc (1 / (((V l).descFactorial b : ℕ) : ℝ)) *
              ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l),
                Q2_prob l π * |∑ j ∈ Finset.Ico j0 Jmax, err j r π|
            ≤ (1 / (((V l).descFactorial b : ℕ) : ℝ)) *
              ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l),
                ∑ j ∈ Finset.Ico j0 Jmax, Q2_prob l π * |err j r π| :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun π _ => h1 r π)
                (by positivity)
          _ = ∑ j ∈ Finset.Ico j0 Jmax,
              ((1 / (((V l).descFactorial b : ℕ) : ℝ)) *
                ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l), Q2_prob l π * |err j r π|) := by
              have hswap : ∀ r : Fin b ↪ X l,
                  ∑ π : Equiv.Perm (X l), ∑ j ∈ Finset.Ico j0 Jmax, Q2_prob l π * |err j r π| =
                  ∑ j ∈ Finset.Ico j0 Jmax, ∑ π : Equiv.Perm (X l), Q2_prob l π * |err j r π| := fun _ =>
                Finset.sum_comm
              simp_rw [hswap]
              rw [Finset.sum_comm, Finset.mul_sum]
      refine htri.trans ?_
      have hsum_shells : ∑ j ∈ Finset.Ico j0 Jmax,
            ((1 / (((V l).descFactorial b : ℕ) : ℝ)) *
              ∑ r : Fin b ↪ X l, ∑ π : Equiv.Perm (X l), Q2_prob l π * |err j r π|) ≤
          ((Finset.Ico j0 Jmax).card : ℝ) * Real.exp (-(a_frac / 48) * (Real.log (V l : ℝ)) ^ 5) :=
        (Finset.sum_le_sum fun j hj => (hshell_bd j hj).trans (hterm_exp j hj)).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
      refine hsum_shells.trans ?_
      have hcard_le : ((Finset.Ico j0 Jmax).card : ℝ) ≤ 4 * (V l : ℝ) ^ 2 := by
        have hnat : (Finset.Ico j0 Jmax).card ≤ Jmax := by rw [Nat.card_Ico]; omega
        have hR : ((Finset.Ico j0 Jmax).card : ℝ) ≤ (Jmax : ℝ) := by exact_mod_cast hnat
        have h27 : (27 : ℝ) ≤ (V l : ℝ) := by exact_mod_cast V_ge_27 l
        have hR2_le : (R l) ^ 2 ≤ (V l : ℝ) := by
          rw [V_eq_R_cube l]
          have hR1 : (1 : ℝ) ≤ R l := by unfold R; linarith [Nat.cast_nonneg (α := ℝ) l]
          nlinarith [sq_nonneg (R l)]
        have hJmax_le : (Jmax : ℝ) ≤ 3 * (V l : ℝ) ^ 2 + 1 := by
          dsimp only [Jmax]
          have hR_eq : (l : ℝ) + 3 = R l := rfl
          push_cast; rw [hR_eq]; nlinarith
        nlinarith
      have hzpow_inv : ∀ (n : ℕ), (V l : ℝ) ^ (-(n : ℤ)) = ((V l : ℝ) ^ n)⁻¹ := fun n => by
        have h1 : (V l : ℝ) ^ ((0 : ℤ) - (n : ℤ)) = (V l : ℝ) ^ (0 : ℤ) / (V l : ℝ) ^ (n : ℤ) :=
          zpow_sub₀ hVpos.ne' 0 n
        simpa [zpow_natCast, one_div] using h1
      have hexp_14 : Real.exp (-(a_frac / 48) * (Real.log (V l : ℝ)) ^ 5) ≤ (V l : ℝ) ^ (-(14 : ℤ)) := by
        have hreq2 : (672 / a_frac) ^ ((1 : ℝ) / 4) ≤ Real.log (V l : ℝ) := by
          have h1 : (672 / a_frac) ^ ((1 : ℝ) / 4) + 1 ≤ Real.log (V l : ℝ) :=
            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hl_log)
          linarith
        have hpow4 : 672 / a_frac ≤ (Real.log (V l : ℝ)) ^ 4 := by
          have h1 := pow_le_pow_left₀ (by positivity) hreq2 4
          rwa [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
            show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h1
        have h14 : 14 * Real.log (V l : ℝ) ≤ (a_frac / 48) * (Real.log (V l : ℝ)) ^ 5 := by
          have h1 : 672 ≤ a_frac * (Real.log (V l : ℝ)) ^ 4 :=
            ((div_le_iff₀ ha_pos).mp hpow4).trans_eq (mul_comm _ _)
          have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ Real.log (V l : ℝ))
          have h5 : (Real.log (V l : ℝ)) ^ 4 * Real.log (V l : ℝ) = (Real.log (V l : ℝ)) ^ 5 := by ring
          linarith
        calc Real.exp (-(a_frac / 48) * (Real.log (V l : ℝ)) ^ 5)
            ≤ Real.exp (-(14 * Real.log (V l : ℝ))) := Real.exp_le_exp.mpr (by linarith)
          _ = ((V l : ℝ) ^ (14 : ℕ))⁻¹ := by
              rw [Real.exp_neg,
                show (14 : ℝ) * Real.log (V l : ℝ) = ((14 : ℕ) : ℝ) * Real.log (V l : ℝ) by norm_num,
                ← Real.log_pow, Real.exp_log (by positivity)]
          _ = (V l : ℝ) ^ (-(14 : ℤ)) := (hzpow_inv 14).symm
      have h27 : (27 : ℝ) ≤ (V l : ℝ) := by exact_mod_cast V_ge_27 l
      have hzpow14 : (V l : ℝ) ^ (-(14 : ℤ)) = ((V l : ℝ) ^ (14 : ℕ))⁻¹ := hzpow_inv 14
      have hzpow10 : (V l : ℝ) ^ (-(10 : ℤ)) = ((V l : ℝ) ^ (10 : ℕ))⁻¹ := hzpow_inv 10
      calc ((Finset.Ico j0 Jmax).card : ℝ) * Real.exp (-(a_frac / 48) * (Real.log (V l : ℝ)) ^ 5)
          ≤ (4 * (V l : ℝ) ^ 2) * (V l : ℝ) ^ (-(14 : ℤ)) :=
            mul_le_mul hcard_le hexp_14 (Real.exp_pos _).le (by positivity)
        _ = (4 / (V l : ℝ) ^ 2) * (V l : ℝ) ^ (-(10 : ℤ)) := by
            rw [hzpow14, hzpow10]
            field_simp [hVpos.ne']
        _ ≤ 1 * (V l : ℝ) ^ (-(10 : ℤ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one (by positivity)]; nlinarith
        _ = (V l : ℝ) ^ (-(10 : ℤ)) := one_mul _

end FerroBridge
