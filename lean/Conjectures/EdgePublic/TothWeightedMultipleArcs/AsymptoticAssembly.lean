import Mathlib
import Conjectures.EdgePublic.TothIntermediateArcExclusion
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
import Conjectures.EdgePublic.TothWeightedMultipleArcs.AsymptoticPartWeight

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


section OverlapAndMainBound

set_option maxHeartbeats 600000 in
/-- Both cut-segment overlap (`coordSegWeight^2`) and uncut-cycle overlap (`uncutCycleSq`)
vanish as `l → ∞` under diffuse weights `u l`. -/
theorem coordSeg_and_uncut_tendsto_zero {d j : ℕ} (hd : 3 ≤ d)
    {b_0 b_q30 β : ℝ} (hb0_lt : b_0 < β) (hbq_lt : b_q30 < β)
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
    (T : ℕ → ℝ) (hT_pos : ∀ l, 0 < T l) (hT_lim : Filter.Tendsto T Filter.atTop (nhds β))
    (a : Fin j → LatV d)
    (u : ∀ l, X d l → ℝ) (hu_nn : ∀ l z, 0 ≤ u l z) (hu_sum : ∀ l, ∑ z : X d l, u l z = 1)
    (hu_diff : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in Filter.atTop, ∀ z : X d l, u l z < ε) :
    Filter.Tendsto (fun l =>
      (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
        avg d l (T l) (fun σ => ∑ i : Fin j, ∑ x : Fin (k_param d l),
          (coordSegWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
            (fun z i' => shiftLat z (a i')) (u l) i x) ^ 2)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun l =>
      (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
        avg d l (T l) (fun σ => ∑ i : Fin j,
          uncutCycleSq σ (shiftedCut tb z₀) (fun z i' => shiftLat z (a i')) (u l) i)))
      Filter.atTop (nhds 0) := by
  have hinv_k : ∀ l ≥ N_p, 1 / Real.sqrt (k_param d l : ℝ) ≤ C_p * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) :=
    fun l hl => (hWP l β hl hb0_lt.le (by linarith)).hinv_sqrt_k
  have hk_div_V : ∀ l ≥ N_p, (k_param d l : ℝ) / (V d l : ℝ) ≤ 1 / (k_param d l : ℝ) := fun l hl => by
    have hco := (hWP l β hl hb0_lt.le (by linarith)).hcut_ovl
    have ha1 : (1 : ℝ) ≤ ((LocalRateAndBoxQ3.a_loc l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
    exact (div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) ha1) hV_pos.le).trans hco
  obtain ⟨hm0_div_V, hm0_top, hm0_le_V, hm0_wsq, hm0_uncut⟩ := m0Param_asymptotics hd hCp hinv_k hk_div_V
  have hT_win : ∀ᶠ l in Filter.atTop, max b_0 b_q30 ≤ T l ∧ T l ≤ β + 1 := by
    filter_upwards [hT_lim.eventually (Ioi_mem_nhds (max_lt hb0_lt hbq_lt)),
      hT_lim.eventually (Iio_mem_nhds (by linarith : β < β + 1))] with l h1 h2
    exact ⟨h1.le, h2.le⟩
  have hshift_inj : ∀ l (i : Fin j), Function.Injective (fun z : X d l => shiftLat z (a i)) := by
    intro l i z₁ z₂ heq; funext c
    exact add_right_cancel (congrFun heq c)
  have hboth : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in Filter.atTop,
      ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
        avg d l (T l) (fun σ => ∑ i : Fin j, ∑ x : Fin (k_param d l),
          (coordSegWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
            (fun z i' => shiftLat z (a i')) (u l) i x) ^ 2)) < ε) ∧
      ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
        avg d l (T l) (fun σ => ∑ i : Fin j,
          uncutCycleSq σ (shiftedCut tb z₀) (fun z i' => shiftLat z (a i')) (u l) i)) < ε) := by
    intro ε hε
    set ε' : ℝ := ε / (6 * ((j : ℝ) + 1))
    have hε' : 0 < ε' := by positivity
    obtain ⟨n₀, δ₁, hn₀_ge1, hδ₁_pos, hQ30_small⟩ := exists_Q30_small hd hC30 hA30 hδ30 hδ30_4 hε'
    have hev_u := hu_diff (ε' / (2 * (n₀ : ℝ))) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop N_p, hT_win,
      hm0_top.eventually (Filter.eventually_ge_atTop (n₀ : ℝ)), hm0_le_V,
      hm0_div_V.eventually (Iio_mem_nhds hδ₁_pos),
      hm0_wsq.eventually (Iio_mem_nhds hε'), hm0_uncut.eventually (Iio_mem_nhds hε'), hev_u] with
      l hl_Np ⟨hTlo, hThi⟩ hm0_ge_r hm0_le hm0_lt_δ hwsq_lt hunc_lt hu_lt
    have hm0_ge : n₀ ≤ m0Param d l := by exact_mod_cast hm0_ge_r
    have hm0_pos : 0 < m0Param d l := by unfold m0Param; positivity
    have hwp := hWP l (T l) hl_Np (le_trans (le_max_left _ _) hTlo) hThi
    have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
    have hbi_pos : 0 < (Fintype.card (BoxInj d l (r_param d l) (k_param d l)) : ℝ) :=
      Nat.cast_pos.mpr (card_boxInj_pos hwp.hr_le hwp.hkr)
    have havg_const : ∀ c : ℝ,
        (1 / (V d l : ℝ)) * ∑ _z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun _ => c) = c := fun c => by
      have h1 : boxInjAvg d l (r_param d l) (k_param d l) (fun _ => c) = c := by
        unfold boxInjAvg; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hbi_pos.ne']
      have hcardV : Fintype.card (X d l) = V d l := by simp [X, V, ZMod.card]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]; field_simp [hV_pos.ne']
    have hQ30_l := hQ30_small n₀ le_rfl ((m0Param d l : ℝ) / (V d l : ℝ)) (by positivity) hm0_lt_δ
    have hite_or : ∀ (P Q : Prop), (if P ∨ Q then (1 : ℝ) else 0) ≤ (if P then 1 else 0) + (if Q then 1 else 0) :=
      fun P Q => by by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
    have hMid_avg : ∀ i : Fin j,
        avg d l (T l) (fun σ => ∑ z₁ : X d l, ∑ z₂ : X d l, u l z₁ * u l z₂ *
          if (∃ r' : ℕ, n₀ ≤ r' ∧ r' ≤ m0Param d l ∧ (σ : X d l → X d l)^[r'] (shiftLat z₁ (a i)) = shiftLat z₂ (a i) ∧
                ∀ t' : ℕ, 0 < t' → t' < r' → (σ : X d l → X d l)^[t'] (shiftLat z₁ (a i)) ≠ shiftLat z₂ (a i)) ∨
             (∃ r' : ℕ, n₀ ≤ r' ∧ r' ≤ m0Param d l ∧ (σ : X d l → X d l)^[r'] (shiftLat z₂ (a i)) = shiftLat z₁ (a i) ∧
                ∀ t' : ℕ, 0 < t' → t' < r' → (σ : X d l → X d l)^[t'] (shiftLat z₂ (a i)) ≠ shiftLat z₁ (a i))
          then (1 : ℝ) else 0) ≤ 2 * ε' := by
      intro i
      rw [PoissonInsertion.avg_sum]
      calc _ ≤ ∑ z₁ : X d l, u l z₁ * (2 * ε') := by
            refine Finset.sum_le_sum fun z₁ _ => ?_
            rw [PoissonInsertion.avg_sum]
            calc _ ≤ ∑ z₂ : X d l, u l z₁ * u l z₂ * (2 * ε') := by
                  refine Finset.sum_le_sum fun z₂ _ => ?_
                  rw [PoissonInsertion.avg_mul_const]
                  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hu_nn l z₁) (hu_nn l z₂))
                  have h1 := avg_mono d l (T l) (hT_pos l).le _ _ (fun σ => hite_or
                    (∃ r' : ℕ, n₀ ≤ r' ∧ r' ≤ m0Param d l ∧ (σ : X d l → X d l)^[r'] (shiftLat z₁ (a i)) = shiftLat z₂ (a i) ∧
                      ∀ t' : ℕ, 0 < t' → t' < r' → (σ : X d l → X d l)^[t'] (shiftLat z₁ (a i)) ≠ shiftLat z₂ (a i))
                    (∃ r' : ℕ, n₀ ≤ r' ∧ r' ≤ m0Param d l ∧ (σ : X d l → X d l)^[r'] (shiftLat z₂ (a i)) = shiftLat z₁ (a i) ∧
                      ∀ t' : ℕ, 0 < t' → t' < r' → (σ : X d l → X d l)^[t'] (shiftLat z₂ (a i)) ≠ shiftLat z₁ (a i)))
                  rw [PoissonInsertion.avg_add] at h1
                  have hq1 := (hQ30 (T l) (le_trans (le_max_right _ _) hTlo) hThi l n₀ (m0Param d l) hn₀_ge1 hm0_ge hm0_le hQ30_l.1 (shiftLat z₁ (a i)) (shiftLat z₂ (a i))).trans hQ30_l.2.le
                  have hq2 := (hQ30 (T l) (le_trans (le_max_right _ _) hTlo) hThi l n₀ (m0Param d l) hn₀_ge1 hm0_ge hm0_le hQ30_l.1 (shiftLat z₂ (a i)) (shiftLat z₁ (a i))).trans hQ30_l.2.le
                  linarith
              _ = u l z₁ * (2 * ε') := by
                  have : ∑ z₂ : X d l, u l z₁ * u l z₂ * (2 * ε') = u l z₁ * (∑ z₂ : X d l, u l z₂) * (2 * ε') := by
                    rw [← Finset.sum_mul, ← Finset.mul_sum]
                  rw [this, hu_sum l, mul_one]
        _ = 2 * ε' := by rw [← Finset.sum_mul, hu_sum l, one_mul]
    have h2nu : 2 * (n₀ : ℝ) * (ε' / (2 * (n₀ : ℝ))) = ε' := by
      have : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [this]
    have hj_lt : (j : ℝ) * (4 * ε') < ε := by
      dsimp only [ε']
      have h1 : (j : ℝ) < (j : ℝ) + 1 := by linarith
      calc (j : ℝ) * (4 * (ε / (6 * ((j : ℝ) + 1))))
          < ((j : ℝ) + 1) * (4 * (ε / (6 * ((j : ℝ) + 1)))) := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = (2 / 3 : ℝ) * ε := by field_simp [(by positivity : (j : ℝ) + 1 ≠ 0)]; ring
        _ < ε := by linarith
    constructor
    · -- Bound `coordSegWeight^2`:
      have hper : ∀ (z₀ : X d l) (tb : BoxInj d l (r_param d l) (k_param d l)), avg d l (T l) (fun σ => ∑ i : Fin j, ∑ x : Fin (k_param d l),
            (coordSegWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
              (fun z i' => shiftLat z (a i')) (u l) i x) ^ 2) ≤
          (j : ℝ) * (3 * ε') +
          (j : ℝ) * (((V d l : ℝ) / (m0Param d l : ℝ)) ^ 2 *
            avg d l (T l) (fun σ => ∑ x : Fin (k_param d l),
              (segWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) x) ^ 2)) := by
        intro z₀ tb
        rw [PoissonInsertion.avg_sum]
        calc _ ≤ ∑ _i : Fin j, (3 * ε' + ((V d l : ℝ) / (m0Param d l : ℝ)) ^ 2 *
              avg d l (T l) (fun σ => ∑ x : Fin (k_param d l),
                (segWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) x) ^ 2)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 := avg_mono d l (T l) (hT_pos l).le _ _ (fun σ =>
                (coordSegWeight_sq_three_way σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
                  (fun z i' => shiftLat z (a i')) (hshift_inj l) (u l) (hu_nn l) (hu_sum l)
                  (fun z => (hu_lt z).le) i n₀ (m0Param d l) hn₀_ge1).trans
                (add_le_add (le_refl _) (ind_exists_inLen_gt_le σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) hm0_pos)))
              rw [PoissonInsertion.avg_add, PoissonInsertion.avg_add, avg_const, PoissonInsertion.avg_mul_const, h2nu] at h1
              linarith [h1, hMid_avg i]
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have havg_le : (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => ∑ i : Fin j, ∑ x : Fin (k_param d l),
              (coordSegWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
                (fun z i' => shiftLat z (a i')) (u l) i x) ^ 2)) ≤
          (j : ℝ) * (3 * ε') + (j : ℝ) * (((V d l : ℝ) / (m0Param d l : ℝ)) ^ 2 * (C_p / (k_param d l : ℝ))) := by
        have h1 : (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
              avg d l (T l) (fun σ => ∑ i : Fin j, ∑ x : Fin (k_param d l),
                (coordSegWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
                  (fun z i' => shiftLat z (a i')) (u l) i x) ^ 2)) ≤
            (j : ℝ) * (3 * ε') + (j : ℝ) * (((V d l : ℝ) / (m0Param d l : ℝ)) ^ 2 *
              ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
                avg d l (T l) (fun σ => ∑ x : Fin (k_param d l),
                  (segWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) x) ^ 2)))) := by
          calc _ ≤ (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
                (j : ℝ) * (3 * ε') + (j : ℝ) * (((V d l : ℝ) / (m0Param d l : ℝ)) ^ 2 *
                  avg d l (T l) (fun σ => ∑ x : Fin (k_param d l),
                    (segWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) x) ^ 2))) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z₀ _ => ?_) (by positivity)
                unfold boxInjAvg
                exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun tb _ => hper z₀ tb) (by positivity)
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
                rw [hsum_lin, havg_const, hmul_lin, hmul_lin]
        refine h1.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwp.hwsq (sq_nonneg _)) (Nat.cast_nonneg _)))
      have hmul : (j : ℝ) * (((V d l : ℝ) / (m0Param d l : ℝ)) ^ 2 * (C_p / (k_param d l : ℝ))) ≤ (j : ℝ) * ε' :=
        mul_le_mul_of_nonneg_left hwsq_lt.le (Nat.cast_nonneg _)
      linarith [havg_le, hmul, hj_lt]
    · -- Bound `uncutCycleSq`:
      have hper : ∀ (z₀ : X d l) (tb : BoxInj d l (r_param d l) (k_param d l)), avg d l (T l) (fun σ => ∑ i : Fin j,
            uncutCycleSq σ (shiftedCut tb z₀) (fun z i' => shiftLat z (a i')) (u l) i) ≤
          (j : ℝ) * (3 * ε') +
          (j : ℝ) * (((V d l : ℝ) / (m0Param d l : ℝ)) *
            avg d l (T l) (fun σ => maxUncut σ (shiftedCut tb z₀))) := by
        intro z₀ tb
        rw [PoissonInsertion.avg_sum]
        calc _ ≤ ∑ _i : Fin j, (3 * ε' + ((V d l : ℝ) / (m0Param d l : ℝ)) *
              avg d l (T l) (fun σ => maxUncut σ (shiftedCut tb z₀))) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 := avg_mono d l (T l) (hT_pos l).le _ _ (fun σ =>
                (uncutCycleSq_three_way σ (shiftedCut tb z₀)
                  (fun z i' => shiftLat z (a i')) (hshift_inj l) (u l) (hu_nn l) (hu_sum l)
                  (fun z => (hu_lt z).le) i n₀ (m0Param d l) hn₀_ge1).trans
                (add_le_add (le_refl _) (ind_maxUncut_gt_le σ (shiftedCut tb z₀) hm0_pos)))
              rw [PoissonInsertion.avg_add, PoissonInsertion.avg_add, avg_const, PoissonInsertion.avg_mul_const, h2nu] at h1
              linarith [h1, hMid_avg i]
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have havg_le : (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => ∑ i : Fin j,
              uncutCycleSq σ (shiftedCut tb z₀) (fun z i' => shiftLat z (a i')) (u l) i)) ≤
          (j : ℝ) * (3 * ε') + (j : ℝ) * (((V d l : ℝ) / (m0Param d l : ℝ)) * (C_p / Real.sqrt (k_param d l : ℝ))) := by
        have h1 : (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
              avg d l (T l) (fun σ => ∑ i : Fin j,
                uncutCycleSq σ (shiftedCut tb z₀) (fun z i' => shiftLat z (a i')) (u l) i)) ≤
            (j : ℝ) * (3 * ε') + (j : ℝ) * (((V d l : ℝ) / (m0Param d l : ℝ)) *
              ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
                avg d l (T l) (fun σ => maxUncut σ (shiftedCut tb z₀))))) := by
          calc _ ≤ (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
                (j : ℝ) * (3 * ε') + (j : ℝ) * (((V d l : ℝ) / (m0Param d l : ℝ)) *
                  avg d l (T l) (fun σ => maxUncut σ (shiftedCut tb z₀)))) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z₀ _ => ?_) (by positivity)
                unfold boxInjAvg
                exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun tb _ => hper z₀ tb) (by positivity)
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
                rw [hsum_lin, havg_const, hmul_lin, hmul_lin]
        refine h1.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwp.huncut (by positivity)) (Nat.cast_nonneg _)))
      have hmul : (j : ℝ) * (((V d l : ℝ) / (m0Param d l : ℝ)) * (C_p / Real.sqrt (k_param d l : ℝ))) ≤ (j : ℝ) * ε' :=
        mul_le_mul_of_nonneg_left hunc_lt.le (Nat.cast_nonneg _)
      linarith [havg_le, hmul, hj_lt]
  constructor
  · rw [Metric.tendsto_atTop]; intro ε hε
    rcases Filter.eventually_atTop.mp (hboth ε hε) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun l hl => ?_⟩
    have hnn : 0 ≤ (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
        avg d l (T l) (fun σ => ∑ i : Fin j, ∑ x : Fin (k_param d l),
          (coordSegWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
            (fun z i' => shiftLat z (a i')) (u l) i x) ^ 2)) := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ?_)
      unfold boxInjAvg
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        PoissonInsertion.avg_nonneg d l (hT_pos l).le fun _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (hN₀ l hl).1
  · rw [Metric.tendsto_atTop]; intro ε hε
    rcases Filter.eventually_atTop.mp (hboth ε hε) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun l hl => ?_⟩
    have hnn : 0 ≤ (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
        avg d l (T l) (fun σ => ∑ i : Fin j,
          uncutCycleSq σ (shiftedCut tb z₀) (fun z i' => shiftLat z (a i')) (u l) i)) := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ?_)
      unfold boxInjAvg
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        PoissonInsertion.avg_nonneg d l (hT_pos l).le fun _ =>
          Finset.sum_nonneg fun i _ => by
            unfold uncutCycleSq
            exact Finset.sum_nonneg fun z₁ _ => Finset.sum_nonneg fun z₂ _ => by
              split_ifs; exact mul_nonneg (hu_nn l z₁) (hu_nn l z₂); exact le_rfl)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (hN₀ l hl).2

set_option maxHeartbeats 600000 in
/-- Drives `∫ w, (multiArcDev (endp l w) shiftA (u l * localY l w) η μ_Y)^2 ∂ρ → 0` for any
nonnegative `Y ∈ [0, M]` satisfying `(∀ l, T l = β) ∨ (∀ p, Y p = 1) ∨ (∀ p, Y p = 0)`. -/
theorem nonneg_multiArcDev_L2_tendsto_zero {d j r : ℕ} (hd : 3 ≤ d)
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
    (a : Fin j → LatV d) (ha_inj : Function.Injective a) (b : Fin r → LatE d)
    (Y : (Fin r → ℚ → ℕ) → ℝ) (hY_meas : Measurable Y)
    {M : ℝ} (hM_pos : 0 < M) (hY_nn : ∀ p, 0 ≤ Y p) (hY_le : ∀ p, Y p ≤ M)
    (hCase : ((∀ l, T l = β) ∨ (∀ p, Y p = 1)) ∨ (∀ p, Y p = 0))
    (u : ∀ l, X d l → ℝ) (hu_nn : ∀ l z, 0 ≤ u l z) (hu_sum : ∀ l, ∑ z : X d l, u l z = 1)
    (hu_diff : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in Filter.atTop, ∀ z : X d l, u l z < ε) :
    let endp := fun l w => ((List.range (N l w)).map (fun i => step d l (e l w i))).reverse.prod
    let localY := fun l w z => Y (fun i q => ((Finset.range (N l w)).filter (fun k =>
      e l w k = shiftEdge z (b i) ∧ t l w k ∈ Set.Ioc 0 (q : ℝ))).card)
    let infY := fun ω => Y (fun i q => ((bells (b i) ω).filter (fun u' => 0 < u' ∧ u' ≤ (q : ℝ))).card)
    let free := fun ω x => ∀ k : ℕ, 0 < k → (π β ω : LatV d → LatV d)^[k] x ≠ x
    let same := fun ω x y => ∃ m n : ℕ, (π β ω : LatV d → LatV d)^[m] x = (π β ω : LatV d → LatV d)^[n] y
    let blocks := fun ω => Finset.univ.image (fun i : Fin j => Finset.univ.filter (fun k : Fin j => same ω (a i) (a k)))
    let η : ℝ := (μ {ω | free ω 0}).toReal
    let μ_Y : FinPart j → ℝ := fun Pt =>
      ∫ ω, (if (∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val then infY ω else 0) ∂μ
    Filter.Tendsto (fun l => ∫ w, (multiArcDev (endp l w) (fun z i => shiftLat z (a i))
      (fun z => u l z * localY l w z) η μ_Y) ^ 2 ∂ρ) Filter.atTop (nhds 0) := by
  intro endp localY infY free same blocks η μ_Y
  rcases hCase with hCase_active | hY_zero
  · -- Active case: `(∀ l, T l = β) ∨ (∀ p, Y p = 1)`
    have hd0 : 0 < d := by omega
    obtain ⟨⟨hη_lo, hη_hi⟩, hcm_lim⟩ := cutMass_L2_tendsto_zero_and_eta_bounds hd hβ_pos hb0_lt hbq_lt hCp hWP
      hC30 hA30 hδ30 hδ30_4 hQ30 μ bells hBells_rng hCount_meas hPoiss_μ π hπ_meas hπ_ae
      T hT_pos hT_lim ρ N e t hOrd hMeas hPoiss
    obtain ⟨hcoord_lim, huncut_lim⟩ := coordSeg_and_uncut_tendsto_zero hd hb0_lt hbq_lt hCp hWP
      hC30 hA30 hδ30 hδ30_4 hQ30 T hT_pos hT_lim a u hu_nn hu_sum hu_diff
    obtain ⟨N_q, hNq⟩ := exists_N_q25_at_u_q hd
    have hinv_k : ∀ l ≥ N_p, 1 / Real.sqrt (k_param d l : ℝ) ≤ C_p * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) :=
      fun l hl => (hWP l β hl hb0_lt.le (by linarith)).hinv_sqrt_k
    have hinv_rt_lim := tendsto_inv_sqrt_k_param_zero hd hinv_k
    have hinv_k_lim : Filter.Tendsto (fun l => 1 / (k_param d l : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_k_param_atTop hd hinv_k)
    have hpart_lim : Filter.Tendsto (fun l =>
        (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          ∑ Pt : FinPart j, ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
            (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Y Pt) ^ 2 ∂ρ))
        Filter.atTop (nhds 0) := by
      have hswapPt : ∀ l,
          ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            ∑ Pt : FinPart j, ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
              (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Y Pt) ^ 2 ∂ρ)) =
          ∑ Pt : FinPart j, (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
              (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Y Pt) ^ 2 ∂ρ) := by
        intro l
        simp_rw [boxInjAvg, Finset.mul_sum]
        trans ∑ z₀ : X d l, ∑ Pt : FinPart j, ∑ tb : BoxInj d l (r_param d l) (k_param d l),
            (1 / (V d l : ℝ)) * ((1 / (Fintype.card (BoxInj d l (r_param d l) (k_param d l)) : ℝ)) *
              ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
                (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Y Pt) ^ 2 ∂ρ)
        · exact Finset.sum_congr rfl fun z₀ _ => Finset.sum_comm
        · exact Finset.sum_comm
      simp_rw [hswapPt]
      have heach : ∀ Pt : FinPart j, Filter.Tendsto (fun l =>
          (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
              (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Y Pt) ^ 2 ∂ρ))
          Filter.atTop (nhds 0) := fun Pt =>
        partTotalWeight_L2_tendsto_zero hd hβ_pos hb0_lt hbq_lt hCp hWP hC30 hA30 hδ30 hδ30_4 hQ30
          μ bells hBells_rng hCount_meas hPoiss_μ π hπ_meas hπ_ae T hT_pos hT_lim ρ N e t hOrd hMeas hPoiss
          a ha_inj b Y hY_meas hM_pos hY_nn hY_le hCase_active u hu_nn hu_sum hu_diff Pt
      have hsum_t : ∀ s : Finset (FinPart j), Filter.Tendsto (fun l =>
          ∑ Pt ∈ s, (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
              (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Y Pt) ^ 2 ∂ρ))
          Filter.atTop (nhds 0) := fun s => Finset.induction_on s (by simp) fun a' s' ha' ih => by
        simp_rw [Finset.sum_insert ha']; simpa using (heach a').add ih
      exact hsum_t Finset.univ
    -- Check `∑ Pt, |μ_Y Pt| ≤ M`:
    have hμ_sum : ∑ Pt : FinPart j, |μ_Y Pt| ≤ M := by
      have hnn : ∀ Pt : FinPart j, 0 ≤ μ_Y Pt := fun Pt =>
        integral_nonneg fun ω => by split_ifs; exact hY_nn _; exact le_rfl
      have hsum_int : ∑ Pt : FinPart j, |μ_Y Pt| =
          ∫ ω, ∑ Pt : FinPart j, (if (∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val then infY ω else 0) ∂μ := by
        simp_rw [fun Pt => abs_of_nonneg (hnn Pt)]
        symm
        refine integral_finset_sum Finset.univ fun Pt _ => ?_
        -- Measurability of `if free ∧ blocks = Pt then infY else 0` via `inf_noBox_tendsto_target` or direct!
        -- Even easier: `hiter_m` gives measurability of `{ω | (∀ i, free ω (a i)) ∧ blocks ω = Pt.val}`!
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
        have hsame_m : ∀ i₁ i₂ : Fin j, MeasurableSet {ω | same ω (a i₁) (a i₂)} := fun i₁ i₂ => by
          have heq : {ω | same ω (a i₁) (a i₂)} =
              ⋃ m : ℕ, ⋃ n : ℕ, ⋃ y : LatV d,
                {ω | (π β ω : LatV d → LatV d)^[m] (a i₁) = y} ∩ {ω | (π β ω : LatV d → LatV d)^[n] (a i₂) = y} := by
            ext ω; simp only [same, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
            exact ⟨fun ⟨m, n, h⟩ => ⟨m, n, _, rfl, h.symm⟩, fun ⟨m, n, _, h1, h2⟩ => ⟨m, n, h1.trans h2.symm⟩⟩
          rw [heq]
          exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun y =>
            (hiter_m m (a i₁) (measurableSet_singleton y)).inter (hiter_m n (a i₂) (measurableSet_singleton y))
        have hset_m : MeasurableSet {ω | (∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val} := by
          have h1 : MeasurableSet {ω | ∀ i : Fin j, free ω (a i)} := by
            have : {ω | ∀ i : Fin j, free ω (a i)} =
                ⋂ i : Fin j, ⋂ k : {k : ℕ // 0 < k}, {ω | (π β ω : LatV d → LatV d)^[k.1] (a i) ≠ a i} := by
              ext ω; simp [free]
            rw [this]
            exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
              (hiter_m k.1 (a i) (measurableSet_singleton (a i))).compl
          have h2 : MeasurableSet {ω | blocks ω = Pt.val} := by
            have heq : {ω | blocks ω = Pt.val} =
                ⋂ i₁ : Fin j, ⋂ i₂ : Fin j,
                  if ∃ B ∈ Pt.val, i₁ ∈ B ∧ i₂ ∈ B then {ω | same ω (a i₁) (a i₂)}
                  else {ω | same ω (a i₁) (a i₂)}ᶜ := by
              ext ω; simp only [Set.mem_setOf_eq, Set.mem_iInter]
              have hsame_refl : ∀ i : Fin j, same ω (a i) (a i) := fun i => ⟨0, 0, rfl⟩
              have hsame_symm : ∀ {i₁ i₂ : Fin j}, same ω (a i₁) (a i₂) → same ω (a i₂) (a i₁) :=
                fun ⟨m, n, h⟩ => ⟨n, m, h.symm⟩
              have hsame_trans : ∀ {i₁ i₂ i₃ : Fin j}, same ω (a i₁) (a i₂) → same ω (a i₂) (a i₃) → same ω (a i₁) (a i₃) := by
                rintro i₁ i₂ i₃ ⟨m₁, n₁, h1⟩ ⟨m₂, n₂, h2⟩
                refine ⟨m₁ + m₂, n₁ + n₂, ?_⟩
                rw [add_comm m₁ m₂, Function.iterate_add_apply, h1, ← Function.iterate_add_apply, add_comm m₂ n₁,
        Function.iterate_add_apply, h2, ← Function.iterate_add_apply]
              constructor
              · intro hEq i₁ i₂
                by_cases hB : ∃ B ∈ Pt.val, i₁ ∈ B ∧ i₂ ∈ B
                · rw [ite_eq_left hB]
                  rcases hB with ⟨B, hB, hi₁, hi₂⟩
                  rw [← hEq] at hB
                  rcases Finset.mem_image.mp hB with ⟨i₀, _, rfl⟩
                  exact hsame_trans (hsame_symm (Finset.mem_filter.mp hi₁).2) (Finset.mem_filter.mp hi₂).2
                · rw [ite_eq_right hB]; intro hs; apply hB
                  refine ⟨Finset.univ.filter (fun k : Fin j => same ω (a i₁) (a k)),
                    hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i₁),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame_refl i₁⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
              · intro h
                ext B; simp only [blocks, Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨i, rfl⟩
                  obtain ⟨B₀, ⟨hB₀, hiB₀⟩, _⟩ := Pt.property.2 i
                  have hBeq : Finset.univ.filter (fun k : Fin j => same ω (a i) (a k)) = B₀ := by
                    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    have hik := h i k
                    by_cases hB : ∃ B' ∈ Pt.val, i ∈ B' ∧ k ∈ B'
                    · rw [ite_eq_left hB] at hik
                      rcases hB with ⟨B', hB', hi', hk'⟩
                      have hB'0 := (Pt.property.2 i).unique ⟨hB', hi'⟩ ⟨hB₀, hiB₀⟩
                      exact iff_of_true hik (hB'0 ▸ hk')
                    · rw [ite_eq_right hB] at hik
                      exact iff_of_false hik fun hk0 => hB ⟨B₀, hB₀, hiB₀, hk0⟩
                  rwa [hBeq]
                · intro hB
                  obtain ⟨i, hi⟩ := Pt.property.1 B hB
                  refine ⟨i, ?_⟩
                  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  have hik := h i k
                  by_cases hB' : ∃ B' ∈ Pt.val, i ∈ B' ∧ k ∈ B'
                  · rw [ite_eq_left hB'] at hik
                    rcases hB' with ⟨B', hB', hi', hk'⟩
                    have hB'0 := (Pt.property.2 i).unique ⟨hB', hi'⟩ ⟨hB, hi⟩
                    exact iff_of_true hik (hB'0 ▸ hk')
                  · rw [ite_eq_right hB'] at hik
                    exact iff_of_false hik fun hk => hB' ⟨B, hB, hi, hk⟩
            rw [heq]
            exact MeasurableSet.iInter fun i₁ => MeasurableSet.iInter fun i₂ => by
              split_ifs; exact hsame_m i₁ i₂; exact (hsame_m i₁ i₂).compl
          exact h1.inter h2
        have hinfY_m : Measurable infY :=
          hY_meas.comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => hCount_meas (b i) 0 (q : ℝ))
        exact Integrable.of_bound (Measurable.ite hset_m hinfY_m measurable_const).aestronglyMeasurable M
          (Filter.Eventually.of_forall fun ω => by
            split_ifs
            · rw [Real.norm_of_nonneg (hY_nn _)]; exact hY_le _
            · rw [norm_zero]; exact hM_pos.le)
      rw [hsum_int]
      have hpt_le : ∀ ω, (∑ Pt : FinPart j,
          if (∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val then infY ω else 0) ≤ M := by
        intro ω
        by_cases hex : ∃ Pt₀ : FinPart j, blocks ω = Pt₀.val
        · rcases hex with ⟨Pt₀, hPt₀⟩
          rw [Finset.sum_eq_single Pt₀]
          · split_ifs; exact hY_le _; exact hM_pos.le
          · intro Pt _ hne; exact ite_eq_right fun h => hne (Subtype.ext (h.2.symm.trans hPt₀))
          · intro h; exact absurd (Finset.mem_univ Pt₀) h
        · have h0 : (∑ Pt : FinPart j, if (∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val then infY ω else 0) = 0 :=
            Finset.sum_eq_zero fun Pt _ => ite_eq_right fun h => hex ⟨Pt, h.2⟩
          linarith
      calc _ ≤ ∫ _ω, M ∂μ := integral_mono (integrable_finset_sum _ fun Pt _ => by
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
            have hsame_m : ∀ i₁ i₂ : Fin j, MeasurableSet {ω | same ω (a i₁) (a i₂)} := fun i₁ i₂ => by
              have heq : {ω | same ω (a i₁) (a i₂)} =
                  ⋃ m : ℕ, ⋃ n : ℕ, ⋃ y : LatV d,
                    {ω | (π β ω : LatV d → LatV d)^[m] (a i₁) = y} ∩ {ω | (π β ω : LatV d → LatV d)^[n] (a i₂) = y} := by
                ext ω; simp only [same, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
                exact ⟨fun ⟨m, n, h⟩ => ⟨m, n, _, rfl, h.symm⟩, fun ⟨m, n, _, h1, h2⟩ => ⟨m, n, h1.trans h2.symm⟩⟩
              rw [heq]
              exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun y =>
                (hiter_m m (a i₁) (measurableSet_singleton y)).inter (hiter_m n (a i₂) (measurableSet_singleton y))
            have hset_m : MeasurableSet {ω | (∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val} := by
              have h1 : MeasurableSet {ω | ∀ i : Fin j, free ω (a i)} := by
                have : {ω | ∀ i : Fin j, free ω (a i)} =
                    ⋂ i : Fin j, ⋂ k : {k : ℕ // 0 < k}, {ω | (π β ω : LatV d → LatV d)^[k.1] (a i) ≠ a i} := by
                  ext ω; simp [free]
                rw [this]
                exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
                  (hiter_m k.1 (a i) (measurableSet_singleton (a i))).compl
              have h2 : MeasurableSet {ω | blocks ω = Pt.val} := by
                have heq : {ω | blocks ω = Pt.val} =
                    ⋂ i₁ : Fin j, ⋂ i₂ : Fin j,
                      if ∃ B ∈ Pt.val, i₁ ∈ B ∧ i₂ ∈ B then {ω | same ω (a i₁) (a i₂)}
                      else {ω | same ω (a i₁) (a i₂)}ᶜ := by
                  ext ω; simp only [Set.mem_setOf_eq, Set.mem_iInter]
                  have hsame_refl : ∀ i : Fin j, same ω (a i) (a i) := fun i => ⟨0, 0, rfl⟩
                  have hsame_symm : ∀ {i₁ i₂ : Fin j}, same ω (a i₁) (a i₂) → same ω (a i₂) (a i₁) :=
                    fun ⟨m, n, h⟩ => ⟨n, m, h.symm⟩
                  have hsame_trans : ∀ {i₁ i₂ i₃ : Fin j}, same ω (a i₁) (a i₂) → same ω (a i₂) (a i₃) → same ω (a i₁) (a i₃) := by
                    rintro i₁ i₂ i₃ ⟨m₁, n₁, h1⟩ ⟨m₂, n₂, h2⟩
                    refine ⟨m₁ + m₂, n₁ + n₂, ?_⟩
                    rw [add_comm m₁ m₂, Function.iterate_add_apply, h1, ← Function.iterate_add_apply, add_comm m₂ n₁,
                       Function.iterate_add_apply, h2, ← Function.iterate_add_apply]
                  constructor
                  · intro hEq i₁ i₂
                    by_cases hB : ∃ B ∈ Pt.val, i₁ ∈ B ∧ i₂ ∈ B
                    · rw [ite_eq_left hB]
                      rcases hB with ⟨B, hB, hi₁, hi₂⟩; rw [← hEq] at hB
                      rcases Finset.mem_image.mp hB with ⟨i₀, _, rfl⟩
                      exact hsame_trans (hsame_symm (Finset.mem_filter.mp hi₁).2) (Finset.mem_filter.mp hi₂).2
                    · rw [ite_eq_right hB]; intro hs; apply hB
                      refine ⟨Finset.univ.filter (fun k : Fin j => same ω (a i₁) (a k)),
                        hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i₁),
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame_refl i₁⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
                  · intro h; ext B; simp only [blocks, Finset.mem_image, Finset.mem_univ, true_and]
                    constructor
                    · rintro ⟨i, rfl⟩
                      obtain ⟨B₀, ⟨hB₀, hiB₀⟩, _⟩ := Pt.property.2 i
                      have hBeq : Finset.univ.filter (fun k : Fin j => same ω (a i) (a k)) = B₀ := by
                        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                        have hik := h i k
                        by_cases hB : ∃ B' ∈ Pt.val, i ∈ B' ∧ k ∈ B'
                        · rw [ite_eq_left hB] at hik; rcases hB with ⟨B', hB', hi', hk'⟩
                          exact iff_of_true hik (((Pt.property.2 i).unique ⟨hB', hi'⟩ ⟨hB₀, hiB₀⟩) ▸ hk')
                        · rw [ite_eq_right hB] at hik; exact iff_of_false hik fun hk0 => hB ⟨B₀, hB₀, hiB₀, hk0⟩
                      rwa [hBeq]
                    · intro hB; obtain ⟨i, hi⟩ := Pt.property.1 B hB; refine ⟨i, ?_⟩
                      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      have hik := h i k
                      by_cases hB' : ∃ B' ∈ Pt.val, i ∈ B' ∧ k ∈ B'
                      · rw [ite_eq_left hB'] at hik; rcases hB' with ⟨B', hB', hi', hk'⟩
                        exact iff_of_true hik (((Pt.property.2 i).unique ⟨hB', hi'⟩ ⟨hB, hi⟩) ▸ hk')
                      · rw [ite_eq_right hB'] at hik; exact iff_of_false hik fun hk => hB' ⟨B, hB, hi, hk⟩
                rw [heq]
                exact MeasurableSet.iInter fun i₁ => MeasurableSet.iInter fun i₂ => by
                  split_ifs; exact hsame_m i₁ i₂; exact (hsame_m i₁ i₂).compl
              exact h1.inter h2
            have hinfY_m : Measurable infY :=
              hY_meas.comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => hCount_meas (b i) 0 (q : ℝ))
            exact Integrable.of_bound (Measurable.ite hset_m hinfY_m measurable_const).aestronglyMeasurable M
              (Filter.Eventually.of_forall fun ω => by
                split_ifs
                · rw [Real.norm_of_nonneg (hY_nn _)]; exact hY_le _
                · rw [norm_zero]; exact hM_pos.le)) (integrable_const M) hpt_le
        _ = M := by rw [integral_const, probReal_univ, one_smul]
    -- Now prove `Tendsto ... (nhds 0)` via `Metric.tendsto_atTop`:
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Choose `G : ℕ` (`0 < G`) so the `1 / G^2` term is `< ε / 4`!
    set C_G : ℝ := 1000 * ((j : ℝ) + 1) ^ 2 * (M + 1) ^ 2 * (64 : ℝ) ^ j
    obtain ⟨G, hG_gt⟩ := exists_nat_gt (Real.sqrt (8 * C_G / ε) + 1)
    have hG_pos : 0 < G := by
      have : (0 : ℝ) < (G : ℝ) := lt_of_le_of_lt (by positivity) hG_gt
      exact_mod_cast this
    have hG_term : C_G / (G : ℝ) ^ 2 < ε / 8 := by
      have h1 : Real.sqrt (8 * C_G / ε) < (G : ℝ) := by linarith
      have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
      rw [Real.sq_sqrt (by positivity)] at h2
      have hG2_pos : (0 : ℝ) < (G : ℝ) ^ 2 := by positivity
      rw [div_lt_iff₀ hG2_pos]
      have h3 : 8 * C_G < (G : ℝ) ^ 2 * ε := (div_lt_iff₀ hε).mp h2
      have h4 : ε / 8 * (G : ℝ) ^ 2 = ((G : ℝ) ^ 2 * ε) / 8 := by ring
      linarith
    set R_c : ℝ := rewireConst j G M
    have hRc_pos : 0 < R_c := by unfold R_c rewireConst; positivity
    set K_edit : ℝ := 2 * (M + M * (8 : ℝ) ^ j + 1) ^ 2
    -- All terms multiplied by `R_c` (and the `3/√k` and `r * u_q` terms) converge to `0`!
    have hT_win : ∀ᶠ l in Filter.atTop, max b_0 b_q30 ≤ T l ∧ T l ≤ β + 1 := by
      filter_upwards [hT_lim.eventually (Ioi_mem_nhds (max_lt hb0_lt hbq_lt)),
        hT_lim.eventually (Iio_mem_nhds (by linarith : β < β + 1))] with l h1 h2
      exact ⟨h1.le, h2.le⟩
    have hev_k_big : ∀ᶠ l in Filter.atTop, 8 * (max 1 j) ^ 2 ≤ k_param d l := by
      filter_upwards [(tendsto_k_param_atTop hd hinv_k).eventually (Filter.eventually_ge_atTop ((8 * (max 1 j) ^ 2 : ℕ) : ℝ))]
        with l hl; exact_mod_cast hl
    have hev_uq : ∀ᶠ l in Filter.atTop, u_q_param d l < T l := by
      filter_upwards [hinv_rt_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < β / 2)),
        hT_lim.eventually (Ioi_mem_nhds (by linarith : β / 2 < β))] with l h1 h2
      exact lt_of_le_of_lt (u_q_param_le_inv_sqrt_k hd) (lt_trans h1 h2)
    set P_s : ℝ := ((r : ℝ) + 1) * ((Fintype.card (FinPart j) : ℝ) + 1) * (C_p + 1)
    have hPs_pos : 0 < P_s := by positivity
    have hδ_rem : 0 < ε / (50 * (R_c + K_edit + 1) * (M ^ 2 + 1) * P_s) := by positivity
    set δ_s := ε / (50 * (R_c + K_edit + 1) * (M ^ 2 + 1) * P_s)
    have hev_all : ∀ᶠ l in Filter.atTop,
        N_p ≤ l ∧ N_q ≤ l ∧ (max b_0 b_q30 ≤ T l ∧ T l ≤ β + 1) ∧
        8 * (max 1 j) ^ 2 ≤ k_param d l ∧ u_q_param d l < T l ∧
        1 / Real.sqrt (k_param d l : ℝ) < δ_s ∧
        1 / (k_param d l : ℝ) < δ_s ∧
        ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          avg d l (T l) (fun σ => (cutMass σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) - η) ^ 2))) < δ_s ∧
        ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          avg d l (T l) (fun σ => ∑ i : Fin j, ∑ x : Fin (k_param d l),
            (coordSegWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
              (fun z i' => shiftLat z (a i')) (u l) i x) ^ 2))) < δ_s ∧
        ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          avg d l (T l) (fun σ => ∑ i : Fin j,
            uncutCycleSq σ (shiftedCut tb z₀) (fun z i' => shiftLat z (a i')) (u l) i))) < δ_s ∧
        ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          ∑ Pt : FinPart j, ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
            (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Y Pt) ^ 2 ∂ρ)) < δ_s := by
      filter_upwards [Filter.eventually_ge_atTop N_p, Filter.eventually_ge_atTop N_q, hT_win,
        hev_k_big, hev_uq, hinv_rt_lim.eventually (Iio_mem_nhds hδ_rem),
        hinv_k_lim.eventually (Iio_mem_nhds hδ_rem), hcm_lim.eventually (Iio_mem_nhds hδ_rem),
        hcoord_lim.eventually (Iio_mem_nhds hδ_rem), huncut_lim.eventually (Iio_mem_nhds hδ_rem),
        hpart_lim.eventually (Iio_mem_nhds hδ_rem)] with l h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    rcases Filter.eventually_atTop.mp hev_all with ⟨N_tot, hN_tot⟩
    refine ⟨N_tot, fun l hl => ?_⟩
    obtain ⟨hl_Np, hl_Nq, ⟨hTlo, hThi⟩, hk_big, huq_lt, hrt_lt, hk_lt, hcm_lt, hco_lt, hun_lt, hpt_lt⟩ := hN_tot l hl
    have hwp := hWP l (T l) hl_Np (le_trans (le_max_left _ _) hTlo) hThi
    have hq25 := (hNq l hl_Nq).2.2
    have hrew := integral_multiArcDev_sq_rewire_bound hd hG_pos huq_lt hk_big hwp.hr_le hwp.hkr hq25
      ρ (N l) (e l) (t l) (hOrd l) (hMeas l) (hPoiss l)
      (fun z i => shiftLat z (a i)) (fun z i => shiftEdge z (b i)) Y hY_meas hY_nn hY_le
      (u l) (hu_nn l) (hu_sum l) hη_lo hη_hi μ_Y hμ_sum
    have hnn_int : 0 ≤ ∫ w, (multiArcDev (endp l w) (fun z i => shiftLat z (a i))
        (fun z => u l z * localY l w z) η μ_Y) ^ 2 ∂ρ := integral_nonneg fun _ => sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_int]
    -- Bound `cutAvg (maxUncut^2) ≤ cutAvg (maxUncut) ≤ C_p / √k`:
    have hmaxUnc_sq_le : (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
        avg d l (T l) (fun σ => (maxUncut σ (shiftedCut tb z₀)) ^ 2)) ≤ C_p / Real.sqrt (k_param d l : ℝ) := by
      refine le_trans ?_ hwp.huncut
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z₀ _ => ?_) (by positivity)
      unfold boxInjAvg
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun tb _ => ?_) (by positivity)
      refine avg_mono d l (T l) (hT_pos l).le _ _ fun σ => ?_
      have hnn : 0 ≤ maxUncut σ (shiftedCut tb z₀) := by unfold maxUncut; positivity
      have hle1 : maxUncut σ (shiftedCut tb z₀) ≤ 1 := by
        unfold maxUncut
        have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
        rw [div_le_one hV_pos]
        have hsup : (Finset.univ.filter (fun v : X d l =>
              ∀ x : Fin (k_param d l), shiftedCut tb z₀ x ∉ CyclicFourierFejer.cycleFinset σ v)).sup
            (len d l σ) ≤ V d l :=
          Finset.sup_le fun v _ => TorusModel.len_le_V d l σ v
        exact_mod_cast hsup
      nlinarith only [hnn, hle1]
    have huq_le : u_q_param d l ≤ δ_s := (u_q_param_le_inv_sqrt_k hd).trans hrt_lt.le
    have hR_simp : (R_c + K_edit + 1) * (M ^ 2 + 1) * P_s * δ_s = ε / 50 := by
      dsimp only [δ_s]; field_simp [(by positivity : (R_c + K_edit + 1) ≠ 0),
        (by positivity : M ^ 2 + 1 ≠ 0), hPs_pos.ne']
    have hPs_ge1 : (1 : ℝ) ≤ P_s := by
      have ha : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
      have hb : (1 : ℝ) ≤ (Fintype.card (FinPart j) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (FinPart j))]
      have hc : (1 : ℝ) ≤ C_p + 1 := by linarith
      dsimp only [P_s]
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ ((r : ℝ) + 1) * ((Fintype.card (FinPart j) : ℝ) + 1) * (C_p + 1) :=
            mul_le_mul (mul_le_mul ha hb zero_le_one (by positivity)) hc zero_le_one (by positivity)
    have hPs_ge_r : (r : ℝ) ≤ P_s := by
      have ha : (r : ℝ) ≤ (r : ℝ) + 1 := by linarith
      have hb : (1 : ℝ) ≤ (Fintype.card (FinPart j) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (FinPart j))]
      have hc : (1 : ℝ) ≤ C_p + 1 := by linarith
      dsimp only [P_s]
      calc (r : ℝ) = (r : ℝ) * 1 * 1 := by ring
        _ ≤ ((r : ℝ) + 1) * ((Fintype.card (FinPart j) : ℝ) + 1) * (C_p + 1) :=
            mul_le_mul (mul_le_mul ha hb zero_le_one (by positivity)) hc zero_le_one (by positivity)
    have hPs_ge_Cp : C_p ≤ P_s := by
      have ha : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
      have hb : (1 : ℝ) ≤ (Fintype.card (FinPart j) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (FinPart j))]
      have hc : C_p ≤ C_p + 1 := by linarith
      dsimp only [P_s]
      calc C_p = 1 * 1 * C_p := by ring
        _ ≤ ((r : ℝ) + 1) * ((Fintype.card (FinPart j) : ℝ) + 1) * (C_p + 1) :=
            mul_le_mul (mul_le_mul ha hb zero_le_one (by positivity)) hc hCp.le (by positivity)
    have hPs_ge_prod : (r : ℝ) * (Fintype.card (FinPart j) : ℝ) ≤ P_s := by
      have ha : (r : ℝ) ≤ (r : ℝ) + 1 := by linarith
      have hb : (Fintype.card (FinPart j) : ℝ) ≤ (Fintype.card (FinPart j) : ℝ) + 1 := by linarith
      have hc : (1 : ℝ) ≤ C_p + 1 := by linarith
      dsimp only [P_s]
      calc (r : ℝ) * (Fintype.card (FinPart j) : ℝ) = (r : ℝ) * (Fintype.card (FinPart j) : ℝ) * 1 := by ring
        _ ≤ ((r : ℝ) + 1) * ((Fintype.card (FinPart j) : ℝ) + 1) * (C_p + 1) :=
            mul_le_mul (mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)) hc zero_le_one (by positivity)
    -- Assemble all terms!
    have hbound1 : 2 * (M ^ 2 * (r : ℝ) * u_q_param d l) +
        2 * ((M + M * (8 : ℝ) ^ j + 1) ^ 2 * (3 / Real.sqrt (k_param d l : ℝ))) ≤ 5 * (ε / 50) := by
      have h1 : 2 * (M ^ 2 * (r : ℝ) * u_q_param d l) ≤ 2 * (ε / 50) := by
        have hfac : M ^ 2 * (r : ℝ) ≤ (R_c + K_edit + 1) * (M ^ 2 + 1) * P_s := by
          have ha : (1 : ℝ) ≤ R_c + K_edit + 1 := by dsimp only [K_edit]; linarith [sq_nonneg (M + M * (8 : ℝ) ^ j + 1)]
          have hb : M ^ 2 ≤ M ^ 2 + 1 := by linarith
          calc M ^ 2 * (r : ℝ) = 1 * M ^ 2 * (r : ℝ) := by ring
            _ ≤ (R_c + K_edit + 1) * (M ^ 2 + 1) * P_s :=
                mul_le_mul (mul_le_mul ha hb (sq_nonneg _) (by positivity)) hPs_ge_r (Nat.cast_nonneg _) (by positivity)
        have hprod := mul_le_mul hfac huq_le (u_q_param_pos hd).le (by positivity)
        rw [hR_simp] at hprod; linarith only [hprod]
      have h2 : 2 * ((M + M * (8 : ℝ) ^ j + 1) ^ 2 * (3 / Real.sqrt (k_param d l : ℝ))) ≤ 3 * (ε / 50) := by
        have hfac : K_edit ≤ (R_c + K_edit + 1) * (M ^ 2 + 1) * P_s := by
          have ha : K_edit ≤ R_c + K_edit + 1 := by linarith
          have hb : (1 : ℝ) ≤ M ^ 2 + 1 := by linarith [sq_nonneg M]
          calc K_edit = K_edit * 1 * 1 := by ring
            _ ≤ (R_c + K_edit + 1) * (M ^ 2 + 1) * P_s :=
                mul_le_mul (mul_le_mul ha hb zero_le_one (by positivity)) hPs_ge1 zero_le_one (by positivity)
        have hprod := mul_le_mul hfac hrt_lt.le (by positivity) (by positivity)
        rw [hR_simp] at hprod
        have hrew' : 2 * ((M + M * (8 : ℝ) ^ j + 1) ^ 2 * (3 / Real.sqrt (k_param d l : ℝ))) =
            3 * (K_edit * (1 / Real.sqrt (k_param d l : ℝ))) := by dsimp only [K_edit]; ring
        linarith only [hprod, hrew']
      linarith only [h1, h2]
    have hbound2 : 2 * R_c * (
        1 / (k_param d l : ℝ) +
        (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          avg d l (T l) (fun σ => (maxUncut σ (shiftedCut tb z₀)) ^ 2)) +
        (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          avg d l (T l) (fun σ => (cutMass σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) - η) ^ 2)) +
        (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          avg d l (T l) (fun σ => ∑ x : Fin (k_param d l), (segWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) x) ^ 2)) +
        M ^ 2 * ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          avg d l (T l) (fun σ => ∑ i : Fin j, ∑ x : Fin (k_param d l),
            (coordSegWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) (fun z i' => shiftLat z (a i')) (u l) i x) ^ 2))) +
        M ^ 2 * ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          avg d l (T l) (fun σ => ∑ i : Fin j, uncutCycleSq σ (shiftedCut tb z₀) (fun z i' => shiftLat z (a i')) (u l) i))) +
        2 * (Fintype.card (FinPart j) : ℝ) * (M ^ 2 * (r : ℝ) * u_q_param d l) +
        2 * (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
          ∑ Pt : FinPart j, ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
            (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Y Pt) ^ 2 ∂ρ)) ≤ 20 * (ε / 50) := by
      have hinner : 1 / (k_param d l : ℝ) +
          (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => (maxUncut σ (shiftedCut tb z₀)) ^ 2)) +
          (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => (cutMass σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) - η) ^ 2)) +
          (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => ∑ x : Fin (k_param d l), (segWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) x) ^ 2)) +
          M ^ 2 * ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => ∑ i : Fin j, ∑ x : Fin (k_param d l),
              (coordSegWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) (fun z i' => shiftLat z (a i')) (u l) i x) ^ 2))) +
          M ^ 2 * ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => ∑ i : Fin j, uncutCycleSq σ (shiftedCut tb z₀) (fun z i' => shiftLat z (a i')) (u l) i))) +
          2 * (Fintype.card (FinPart j) : ℝ) * (M ^ 2 * (r : ℝ) * u_q_param d l) +
          2 * (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            ∑ Pt : FinPart j, ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
              (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Y Pt) ^ 2 ∂ρ) ≤
          10 * ((M ^ 2 + 1) * P_s * δ_s) := by
        have hS_ge1 : (1 : ℝ) ≤ (M ^ 2 + 1) * P_s := by
          have ha : (1 : ℝ) ≤ M ^ 2 + 1 := by linarith [sq_nonneg M]
          nlinarith only [ha, hPs_ge1]
        have hCp_le : C_p ≤ (M ^ 2 + 1) * P_s := by
          have ha : (1 : ℝ) ≤ M ^ 2 + 1 := by linarith [sq_nonneg M]
          nlinarith only [ha, hPs_ge_Cp, hCp]
        have hM2_le : M ^ 2 ≤ (M ^ 2 + 1) * P_s := by
          nlinarith only [hPs_ge1, sq_nonneg M]
        have h1 : 1 / (k_param d l : ℝ) ≤ (M ^ 2 + 1) * P_s * δ_s := by
          nlinarith only [hk_lt, hS_ge1, hδ_rem]
        have h2 : (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => (maxUncut σ (shiftedCut tb z₀)) ^ 2)) ≤ (M ^ 2 + 1) * P_s * δ_s := by
          have h2a : C_p / Real.sqrt (k_param d l : ℝ) = C_p * (1 / Real.sqrt (k_param d l : ℝ)) := by ring
          have h2b : C_p * (1 / Real.sqrt (k_param d l : ℝ)) ≤ C_p * δ_s := mul_le_mul_of_nonneg_left hrt_lt.le hCp.le
          have h2c : C_p * δ_s ≤ (M ^ 2 + 1) * P_s * δ_s := mul_le_mul_of_nonneg_right hCp_le hδ_rem.le
          linarith only [hmaxUnc_sq_le, h2a, h2b, h2c]
        have h3 : (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => (cutMass σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) - η) ^ 2)) ≤
            (M ^ 2 + 1) * P_s * δ_s := by nlinarith only [hcm_lt, hS_ge1, hδ_rem]
        have h4 : (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => ∑ x : Fin (k_param d l), (segWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) x) ^ 2)) ≤
            (M ^ 2 + 1) * P_s * δ_s := by
          have h4a : C_p / (k_param d l : ℝ) = C_p * (1 / (k_param d l : ℝ)) := by ring
          have h4b : C_p * (1 / (k_param d l : ℝ)) ≤ C_p * δ_s := mul_le_mul_of_nonneg_left hk_lt.le hCp.le
          have h4c : C_p * δ_s ≤ (M ^ 2 + 1) * P_s * δ_s := mul_le_mul_of_nonneg_right hCp_le hδ_rem.le
          linarith only [hwp.hwsq, h4a, h4b, h4c]
        have h5 : M ^ 2 * ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => ∑ i : Fin j, ∑ x : Fin (k_param d l),
              (coordSegWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) (fun z i' => shiftLat z (a i')) (u l) i x) ^ 2))) ≤
            (M ^ 2 + 1) * P_s * δ_s := by
          have h5a := mul_le_mul_of_nonneg_left hco_lt.le (sq_nonneg M)
          have h5b := mul_le_mul_of_nonneg_right hM2_le hδ_rem.le
          linarith only [h5a, h5b]
        have h6 : M ^ 2 * ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => ∑ i : Fin j, uncutCycleSq σ (shiftedCut tb z₀) (fun z i' => shiftLat z (a i')) (u l) i))) ≤
            (M ^ 2 + 1) * P_s * δ_s := by
          have h6a := mul_le_mul_of_nonneg_left hun_lt.le (sq_nonneg M)
          have h6b := mul_le_mul_of_nonneg_right hM2_le hδ_rem.le
          linarith only [h6a, h6b]
        have h7 : 2 * (Fintype.card (FinPart j) : ℝ) * (M ^ 2 * (r : ℝ) * u_q_param d l) ≤
            2 * ((M ^ 2 + 1) * P_s * δ_s) := by
          have h7a : (Fintype.card (FinPart j) : ℝ) * (M ^ 2 * (r : ℝ)) =
              M ^ 2 * ((r : ℝ) * (Fintype.card (FinPart j) : ℝ)) := by ring
          have h7b : M ^ 2 * ((r : ℝ) * (Fintype.card (FinPart j) : ℝ)) ≤ (M ^ 2 + 1) * P_s :=
            mul_le_mul (by linarith) hPs_ge_prod (by positivity) (by positivity)
          have h7c := mul_le_mul (h7a ▸ h7b) huq_le (u_q_param_pos hd).le (by positivity)
          have h7d : 2 * (Fintype.card (FinPart j) : ℝ) * (M ^ 2 * (r : ℝ) * u_q_param d l) =
              2 * ((Fintype.card (FinPart j) : ℝ) * (M ^ 2 * (r : ℝ)) * u_q_param d l) := by ring
          linarith only [h7c, h7d]
        have h8 : 2 * (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            ∑ Pt : FinPart j, ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
              (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Y Pt) ^ 2 ∂ρ) ≤
            2 * ((M ^ 2 + 1) * P_s * δ_s) := by
          have h8a : 2 * (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
              ∑ Pt : FinPart j, ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
                (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Y Pt) ^ 2 ∂ρ) =
              2 * ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
              ∑ Pt : FinPart j, ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
                (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Y Pt) ^ 2 ∂ρ)) := by ring
          nlinarith only [h8a, hpt_lt, hS_ge1, hδ_rem]
        linarith only [h1, h2, h3, h4, h5, h6, h7, h8]
      calc _ ≤ 2 * R_c * (10 * ((M ^ 2 + 1) * P_s * δ_s)) :=
            mul_le_mul_of_nonneg_left hinner (by linarith [hRc_pos])
        _ ≤ 2 * (R_c + K_edit + 1) * (10 * ((M ^ 2 + 1) * P_s * δ_s)) :=
            mul_le_mul_of_nonneg_right (by dsimp only [K_edit]; linarith [sq_nonneg (M + M * (8 : ℝ) ^ j + 1)]) (by positivity)
        _ = 20 * (ε / 50) := by linarith only [hR_simp]
    have hG2 : 2 * (1000 * ((j : ℝ) + 1) ^ 2 * (M + 1) ^ 2 * (64 : ℝ) ^ j / (G : ℝ) ^ 2) < 2 * (ε / 8) := by
      dsimp only [C_G] at hG_term; linarith only [hG_term]
    have hsum12 := add_lt_add_of_le_of_lt hbound1 hG2
    have h123 := add_lt_add_of_lt_of_le hsum12 hbound2
    have hrew_eq : ∫ w, (multiArcDev (endp l w) (fun z i => shiftLat z (a i))
        (fun z => u l z * localY l w z) η μ_Y) ^ 2 ∂ρ ≤
        (2 * (M ^ 2 * (r : ℝ) * u_q_param d l) +
          2 * ((M + M * (8 : ℝ) ^ j + 1) ^ 2 * (3 / Real.sqrt (k_param d l : ℝ)))) +
        2 * (1000 * ((j : ℝ) + 1) ^ 2 * (M + 1) ^ 2 * (64 : ℝ) ^ j / (G : ℝ) ^ 2) +
        2 * R_c * (
          1 / (k_param d l : ℝ) +
          (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => (maxUncut σ (shiftedCut tb z₀)) ^ 2)) +
          (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => (cutMass σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) - η) ^ 2)) +
          (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => ∑ x : Fin (k_param d l), (segWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) x) ^ 2)) +
          M ^ 2 * ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => ∑ i : Fin j, ∑ x : Fin (k_param d l),
              (coordSegWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) (fun z i' => shiftLat z (a i')) (u l) i x) ^ 2))) +
          M ^ 2 * ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            avg d l (T l) (fun σ => ∑ i : Fin j, uncutCycleSq σ (shiftedCut tb z₀) (fun z i' => shiftLat z (a i')) (u l) i))) +
          2 * (Fintype.card (FinPart j) : ℝ) * (M ^ 2 * (r : ℝ) * u_q_param d l) +
          2 * (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l (r_param d l) (k_param d l) (fun tb =>
            ∑ Pt : FinPart j, ∫ w, (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
              (fun z i => shiftLat z (a i)) (fun z => u l z * localY l w z) Pt - μ_Y Pt) ^ 2 ∂ρ)) := by
      refine le_trans (le_of_eq ?_) (hrew.2.trans_eq ?_)
      · refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        refine congrArg (fun W => (multiArcDev (endp l w) (fun z i => shiftLat z (a i)) W η μ_Y) ^ 2) ?_
        funext z; refine congrArg (fun y => u l z * Y y) ?_
        funext i q; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _).symm
      · refine congrArg (fun x => _ + 2 * R_c * (_ + 2 * (1 / (V d l : ℝ)) * x)) ?_
        refine Finset.sum_congr rfl fun z₀ _ => ?_
        refine congrArg (fun x => (1 / (Fintype.card (BoxInj d l (r_param d l) (k_param d l)) : ℝ)) * x) ?_
        refine Finset.sum_congr rfl fun tb _ => Finset.sum_congr rfl fun Pt _ => ?_
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        refine congrArg (fun W => (partTotalWeight (endp l w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
          (fun z i => shiftLat z (a i)) W Pt - μ_Y Pt) ^ 2) ?_
        funext z; refine congrArg (fun y => u l z * Y y) ?_
        funext i q; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
    exact lt_of_le_of_lt hrew_eq (h123.trans_le (by linarith only [hε]))
  · -- Degenerate case `∀ p, Y p = 0`: `multiArcDev = 0` identically!
    have hzero : ∀ l, ∫ w, (multiArcDev (endp l w) (fun z i => shiftLat z (a i))
        (fun z => u l z * localY l w z) η μ_Y) ^ 2 ∂ρ = 0 := by
      intro l
      have hμ0 : ∀ Pt : FinPart j, μ_Y Pt = 0 := fun Pt => by
        dsimp only [μ_Y, infY]; simp [hY_zero]
      have hdev0 : ∀ w, multiArcDev (endp l w) (fun z i => shiftLat z (a i))
          (fun z => u l z * localY l w z) η μ_Y = 0 := fun w => by
        unfold multiArcDev
        have hS : {v : ℝ | ∃ (xs : Fin j → X d l) (ns : Fin j → ℕ),
            (∀ i, ns i ≤ TorusModel.len d l (endp l w) (xs i)) ∧
            let I := fun i => arcP d l (endp l w) (xs i) (ns i)
            v = |(∑ z : X d l, if ∀ i, shiftLat z (a i) ∈ I i then u l z * localY l w z else 0) -
                 (∑ Pt : FinPart j, μ_Y Pt * ∏ B ∈ Pt.val,
                   ((Finset.univ.filter (fun x : X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) / (η * (V d l : ℝ)))|} = {0} := by
          ext v; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨_, _, _, rfl⟩; simp [localY, hY_zero, hμ0]
          · rintro rfl; exact ⟨fun _ => 0, fun _ => 0, fun _ => Nat.zero_le _, by simp [localY, hY_zero, hμ0]⟩
        rw [hS, csSup_singleton]
      simp [hdev0]
    simp_rw [hzero]
    exact tendsto_const_nhds

/-- Partitions the infinite-volume integral `rhs` over `Pt : FinPart j` and splits `Y = Y₊ - Y₋`. -/
theorem rhs_eq_sum_finPart {d l j r : ℕ} {β η : ℝ}
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatE d → Ω → Finset ℝ)
    (hCount_meas : ∀ ed s t', Measurable (fun ω => ((bells ed ω).filter (fun u => s < u ∧ u ≤ t')).card))
    (π : ℝ → Ω → Equiv.Perm (LatV d))
    (hπ_meas : ∀ t x, Measurable (fun ω => π t ω x))
    (a : Fin j → LatV d) (b : Fin r → LatE d)
    (Y : (Fin r → ℚ → ℕ) → ℝ) (hY_meas : Measurable Y)
    {M : ℝ} (hY_bd : ∀ p, |Y p| ≤ M)
    (I : Fin j → Finset (X d l)) :
    let free := fun ω x => ∀ k : ℕ, 0 < k → (π β ω : LatV d → LatV d)^[k] x ≠ x
    let same := fun ω x y => ∃ m n : ℕ, (π β ω : LatV d → LatV d)^[m] x = (π β ω : LatV d → LatV d)^[n] y
    let blocks := fun ω => Finset.univ.image (fun i : Fin j => Finset.univ.filter (fun k : Fin j => same ω (a i) (a k)))
    let infY := fun ω => Y (fun i q => ((bells (b i) ω).filter (fun u' => 0 < u' ∧ u' ≤ (q : ℝ))).card)
    let infY_pos := fun ω => max (infY ω) 0
    let infY_neg := fun ω => max (-infY ω) 0
    let μ_pos : FinPart j → ℝ := fun Pt =>
      ∫ ω, (if (∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val then infY_pos ω else 0) ∂μ
    let μ_neg : FinPart j → ℝ := fun Pt =>
      ∫ ω, (if (∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val then infY_neg ω else 0) ∂μ
    (∫ ω, (if ∀ i : Fin j, free ω (a i) then infY ω *
        ∏ B ∈ blocks ω, ((Finset.univ.filter (fun x : X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) / (η * (V d l : ℝ))
      else 0) ∂μ) =
    ∑ Pt : FinPart j, (μ_pos Pt - μ_neg Pt) *
      ∏ B ∈ Pt.val, ((Finset.univ.filter (fun x : X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) / (η * (V d l : ℝ)) := by
  intro free same blocks infY infY_pos infY_neg μ_pos μ_neg
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hY_bd (fun _ _ => 0))
  -- For EVERY `ω`, `blocks ω` is the `.val` of a `FinPart j`!
  have hblk_part : ∀ ω : Ω, ∃ Pt : FinPart j, blocks ω = Pt.val := by
    intro ω
    have hsame_refl : ∀ i : Fin j, same ω (a i) (a i) := fun i => ⟨0, 0, rfl⟩
    have hsame_symm : ∀ {i₁ i₂ : Fin j}, same ω (a i₁) (a i₂) → same ω (a i₂) (a i₁) :=
      fun ⟨m, n, h⟩ => ⟨n, m, h.symm⟩
    have hsame_trans : ∀ {i₁ i₂ i₃ : Fin j}, same ω (a i₁) (a i₂) → same ω (a i₂) (a i₃) → same ω (a i₁) (a i₃) := by
      rintro i₁ i₂ i₃ ⟨m₁, n₁, h1⟩ ⟨m₂, n₂, h2⟩
      refine ⟨m₁ + m₂, n₁ + n₂, ?_⟩
      rw [add_comm m₁ m₂, Function.iterate_add_apply, h1, ← Function.iterate_add_apply, add_comm m₂ n₁,
         Function.iterate_add_apply, h2, ← Function.iterate_add_apply]
    refine ⟨⟨blocks ω, ⟨?_, ?_⟩⟩, rfl⟩
    · intro B hB; rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame_refl i⟩⟩
    · intro i
      refine ⟨Finset.univ.filter (fun k : Fin j => same ω (a i) (a k)),
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame_refl i⟩⟩,
        fun B ⟨hB, hiB⟩ => ?_⟩
      rcases Finset.mem_image.mp hB with ⟨i₀, _, rfl⟩
      have hs : same ω (a i₀) (a i) := (Finset.mem_filter.mp hiB).2
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hsame_trans (hsame_symm hs) h, fun h => hsame_trans hs h⟩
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
  have hsame_m : ∀ i₁ i₂ : Fin j, MeasurableSet {ω | same ω (a i₁) (a i₂)} := fun i₁ i₂ => by
    have heq : {ω | same ω (a i₁) (a i₂)} =
        ⋃ m : ℕ, ⋃ n : ℕ, ⋃ y : LatV d,
          {ω | (π β ω : LatV d → LatV d)^[m] (a i₁) = y} ∩ {ω | (π β ω : LatV d → LatV d)^[n] (a i₂) = y} := by
      ext ω; simp only [same, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun ⟨m, n, h⟩ => ⟨m, n, _, rfl, h.symm⟩, fun ⟨m, n, _, h1, h2⟩ => ⟨m, n, h1.trans h2.symm⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun y =>
      (hiter_m m (a i₁) (measurableSet_singleton y)).inter (hiter_m n (a i₂) (measurableSet_singleton y))
  have hset_m : ∀ Pt : FinPart j, MeasurableSet {ω | (∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val} := fun Pt => by
    have h1 : MeasurableSet {ω | ∀ i : Fin j, free ω (a i)} := by
      have : {ω | ∀ i : Fin j, free ω (a i)} =
          ⋂ i : Fin j, ⋂ k : {k : ℕ // 0 < k}, {ω | (π β ω : LatV d → LatV d)^[k.1] (a i) ≠ a i} := by
        ext ω; simp [free]
      rw [this]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
        (hiter_m k.1 (a i) (measurableSet_singleton (a i))).compl
    have h2 : MeasurableSet {ω | blocks ω = Pt.val} := by
      have heq : {ω | blocks ω = Pt.val} =
          ⋂ i₁ : Fin j, ⋂ i₂ : Fin j,
            if ∃ B ∈ Pt.val, i₁ ∈ B ∧ i₂ ∈ B then {ω | same ω (a i₁) (a i₂)}
            else {ω | same ω (a i₁) (a i₂)}ᶜ := by
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_iInter]
        have hsame_refl : ∀ i : Fin j, same ω (a i) (a i) := fun i => ⟨0, 0, rfl⟩
        have hsame_symm : ∀ {i₁ i₂ : Fin j}, same ω (a i₁) (a i₂) → same ω (a i₂) (a i₁) :=
          fun ⟨m, n, h⟩ => ⟨n, m, h.symm⟩
        have hsame_trans : ∀ {i₁ i₂ i₃ : Fin j}, same ω (a i₁) (a i₂) → same ω (a i₂) (a i₃) → same ω (a i₁) (a i₃) := by
          rintro i₁ i₂ i₃ ⟨m₁, n₁, h1⟩ ⟨m₂, n₂, h2⟩
          refine ⟨m₁ + m₂, n₁ + n₂, ?_⟩
          rw [add_comm m₁ m₂, Function.iterate_add_apply, h1, ← Function.iterate_add_apply, add_comm m₂ n₁,
             Function.iterate_add_apply, h2, ← Function.iterate_add_apply]
        constructor
        · intro hEq i₁ i₂
          by_cases hB : ∃ B ∈ Pt.val, i₁ ∈ B ∧ i₂ ∈ B
          · rw [ite_eq_left hB]
            rcases hB with ⟨B, hB, hi₁, hi₂⟩; rw [← hEq] at hB
            rcases Finset.mem_image.mp hB with ⟨i₀, _, rfl⟩
            exact hsame_trans (hsame_symm (Finset.mem_filter.mp hi₁).2) (Finset.mem_filter.mp hi₂).2
          · rw [ite_eq_right hB]; intro hs; apply hB
            refine ⟨Finset.univ.filter (fun k : Fin j => same ω (a i₁) (a k)),
              hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i₁),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame_refl i₁⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
        · intro h; ext B; simp only [blocks, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            obtain ⟨B₀, ⟨hB₀, hiB₀⟩, _⟩ := Pt.property.2 i
            have hBeq : Finset.univ.filter (fun k : Fin j => same ω (a i) (a k)) = B₀ := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hik := h i k
              by_cases hB : ∃ B' ∈ Pt.val, i ∈ B' ∧ k ∈ B'
              · rw [ite_eq_left hB] at hik; rcases hB with ⟨B', hB', hi', hk'⟩
                exact iff_of_true hik (((Pt.property.2 i).unique ⟨hB', hi'⟩ ⟨hB₀, hiB₀⟩) ▸ hk')
              · rw [ite_eq_right hB] at hik; exact iff_of_false hik fun hk0 => hB ⟨B₀, hB₀, hiB₀, hk0⟩
            rwa [hBeq]
          · intro hB; obtain ⟨i, hi⟩ := Pt.property.1 B hB; refine ⟨i, ?_⟩
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hik := h i k
            by_cases hB' : ∃ B' ∈ Pt.val, i ∈ B' ∧ k ∈ B'
            · rw [ite_eq_left hB'] at hik; rcases hB' with ⟨B', hB', hi', hk'⟩
              exact iff_of_true hik (((Pt.property.2 i).unique ⟨hB', hi'⟩ ⟨hB, hi⟩) ▸ hk')
            · rw [ite_eq_right hB'] at hik; exact iff_of_false hik fun hk => hB' ⟨B, hB, hi, hk⟩
      rw [heq]
      exact MeasurableSet.iInter fun i₁ => MeasurableSet.iInter fun i₂ => by
        split_ifs; exact hsame_m i₁ i₂; exact (hsame_m i₁ i₂).compl
    exact h1.inter h2
  have hinfY_m : Measurable infY :=
    hY_meas.comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => hCount_meas (b i) 0 (q : ℝ))
  have hint_pos : ∀ Pt : FinPart j,
      Integrable (fun ω => if (∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val then infY_pos ω else 0) μ := fun Pt =>
    Integrable.of_bound (Measurable.ite (hset_m Pt) (hinfY_m.max measurable_const) measurable_const).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω => by
        split_ifs
        · rw [Real.norm_of_nonneg (le_max_right _ _)]
          exact max_le (le_trans (le_abs_self _) (hY_bd _)) hM_nn
        · rw [norm_zero]; exact hM_nn)
  have hint_neg : ∀ Pt : FinPart j,
      Integrable (fun ω => if (∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val then infY_neg ω else 0) μ := fun Pt =>
    Integrable.of_bound (Measurable.ite (hset_m Pt) (hinfY_m.neg.max measurable_const) measurable_const).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω => by
        split_ifs
        · rw [Real.norm_of_nonneg (le_max_right _ _)]
          exact max_le (le_trans (neg_le_abs _) (hY_bd _)) hM_nn
        · rw [norm_zero]; exact hM_nn)
  have hpt_decomp : ∀ ω,
      (if ∀ i : Fin j, free ω (a i) then infY ω *
          ∏ B ∈ blocks ω, ((Finset.univ.filter (fun x : X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) / (η * (V d l : ℝ))
        else 0) =
      ∑ Pt : FinPart j,
        ((if (∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val then infY_pos ω else 0) -
         (if (∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val then infY_neg ω else 0)) *
        ∏ B ∈ Pt.val, ((Finset.univ.filter (fun x : X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) / (η * (V d l : ℝ)) := by
    intro ω
    obtain ⟨Pt₀, hPt₀⟩ := hblk_part ω
    rw [Finset.sum_eq_single Pt₀]
    · by_cases hf : ∀ i : Fin j, free ω (a i)
      · rw [ite_eq_left hf, ite_eq_left ⟨hf, hPt₀⟩, ite_eq_left ⟨hf, hPt₀⟩, hPt₀]
        congr 1; dsimp only [infY_pos, infY_neg]
        rcases le_total (infY ω) 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
      · rw [ite_eq_right hf, ite_eq_right (fun h => hf h.1), ite_eq_right (fun h => hf h.1)]; ring
    · intro Pt _ hne
      rw [ite_eq_right (fun h => hne (Subtype.ext (h.2.symm.trans hPt₀))),
        ite_eq_right (fun h => hne (Subtype.ext (h.2.symm.trans hPt₀)))]; ring
    · intro h; exact absurd (Finset.mem_univ Pt₀) h
  simp_rw [hpt_decomp]
  have hint_term : ∀ Pt : FinPart j, Integrable (fun ω =>
      ((if (∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val then infY_pos ω else 0) -
       (if (∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val then infY_neg ω else 0)) *
      ∏ B ∈ Pt.val, ((Finset.univ.filter (fun x : X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) / (η * (V d l : ℝ))) μ :=
    fun Pt => ((hint_pos Pt).sub (hint_neg Pt)).mul_const _
  rw [integral_finset_sum _ fun Pt _ => hint_term Pt]
  refine Finset.sum_congr rfl fun Pt _ => ?_
  rw [integral_mul_const, integral_sub (hint_pos Pt) (hint_neg Pt)]

end OverlapAndMainBound

end

end TothWeightedMultipleArcs.AsymptoticAssembly
