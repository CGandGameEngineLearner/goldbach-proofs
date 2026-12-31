import Mathlib
import Conjectures.EdgePublic.TothHiddenClockThreshold.HistPairPoint

/-
Adapted from WindowCouplingQ31.lean by overmanou, Goldbach Proofs.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/d7fe2572877fd86179f6aa395225273a0256fbf7/lean/Conjectures/EdgePublic/TothEarlyWindowSharpCovariance
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Changes: Average a split word with two continuations on a common initial
configuration. The new paired_pointwise estimate takes the place of
the initial/final two-time estimate.
-/
namespace History726

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LatticeNashFlows
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcTail
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BallDecouplingQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowGoodEventQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SegmentSwapRanks
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingQ31
noncomputable section

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance

private lemma maxUncut_nonneg {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) :
    0 ≤ maxUncut σ T := by
  unfold maxUncut; positivity

private lemma maxUncut_le_one {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) :
    maxUncut σ T ≤ 1 := by
  unfold maxUncut
  rw [div_le_one (Nat.cast_pos.mpr (V_pos d l))]
  have hsup : (Finset.univ.filter (fun v : X d l => ∀ j : Fin k, T j ∉ CyclicFourierFejer.cycleFinset σ v)).sup
      (len d l σ) ≤ V d l :=
    Finset.sup_le fun v _ => (len_spec d l σ v).2.1
  exact_mod_cast hsup

lemma abs_unifK_le {k : ℕ} (f : Equiv.Perm (Fin k) → ℝ) :
    |unifK k f| ≤ unifK k (fun π => |f π|) := by
  unfold unifK; rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

open Classical in
/-- Fixed-`h` (`h ≤ √k / 4`) integrated error between real two-copy average and Binomial(`h`, `lam`) average of `K_op^m`. -/
lemma fixed_pair {d l h i j : ℕ} (hij : i+j=h) (hd : 3 ≤ d) {a M C_p c_lam_lo : ℝ}
    (ha0 : 0 ≤ a) (spec : WindowParamsSpec d l hd a M C_p c_lam_lo)
    (hh : (h : ℝ) ≤ Real.sqrt (k_param d l : ℝ) / 4)
    (g : (ℕ → ℝ) → ℝ) (hg : bl g) :
    let r := r_param d l
    let k := k_param d l
    let R := R_ball_param l
    let ah := a_loc l
    let lam := lambda_ball d l (by omega) R ah a
    let η := eta_L d l a
    let F_K := fun π : Equiv.Perm (Fin k) => g (fun i => η * ranksK k π i)
    let Φ_K (m : ℕ) := unifK k (fun π => F_K π * ((K_op k)^[m] F_K π))
    |boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (fun σ =>
        unifK k (fun τ =>
          g (ranks d l ((σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ) * leftNet d l hij e)) *
          g (ranks d l ((σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ) * rightNet d l hij e)))))) -
      ∑ m ∈ Finset.range (h + 1), (Nat.choose h m : ℝ) * lam ^ m * (1 - lam) ^ (h - m) * Φ_K m| ≤
      (12 * C_p + 12) * (1 + (h : ℝ)) / Real.sqrt (k : ℝ) := by
  intro r k R ah lam η F_K Φ_K
  change (h : ℝ) ≤ Real.sqrt (k : ℝ) / 4 at hh
  have hd1 : 1 ≤ d := by omega
  have hk1 : 1 ≤ k := by have := spec.hk_ge16; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hη0 : 0 ≤ η := by linarith [spec.heta_lo]
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
  have hinv_k_le : 1 / (k : ℝ) ≤ 1 / Real.sqrt (k : ℝ) := by
    have hsq : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by nlinarith [Real.mul_self_sqrt hk_pos.le]
    exact div_le_div_of_nonneg_left zero_le_one hsqrtk_pos hsq
  have h4h2_le : 4 * (h : ℝ) ^ 2 / (k : ℝ) ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
    have hksq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    have h4h : 4 * (h : ℝ) ≤ Real.sqrt (k : ℝ) := by linarith only [hh]
    have hstep : 4 * (h : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by nlinarith only [h4h, hksq, hsqrtk_pos]
    rw [div_le_div_iff₀ hk_pos hsqrtk_pos]
    nlinarith only [hstep, Nat.cast_nonneg (α := ℝ) h]
  have hΦ_bd : ∀ m, |Φ_K m| ≤ 1 := fun m => by
    dsimp only [Φ_K]
    refine (abs_unifK_le _).trans ((unifK_mono fun π => ?_).trans_eq (unifK_const k 1))
    rw [abs_mul]
    have hK := K_op_iter_abs_le k F_K zero_le_one (fun τ => hg.1 _) m π
    calc |F_K π| * |(K_op k)^[m] F_K π| ≤ 1 * 1 := mul_le_mul (hg.1 _) hK (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  set B_2 : ℝ := ∑ m ∈ Finset.range (h + 1), (Nat.choose h m : ℝ) * lam ^ m * (1 - lam) ^ (h - m) * Φ_K m
  have hB2_bd : |B_2| ≤ 1 := by
    have hlam0 : 0 ≤ lam := (lambda_ball_bounds hd1 R ah ha0).1
    have hlam1 : 0 ≤ 1 - lam := by linarith [spec.hlam_hi]
    calc |B_2| ≤ ∑ m ∈ Finset.range (h + 1), |(Nat.choose h m : ℝ) * lam ^ m * (1 - lam) ^ (h - m) * Φ_K m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range (h + 1), (Nat.choose h m : ℝ) * lam ^ m * (1 - lam) ^ (h - m) * 1 := by
          apply Finset.sum_le_sum; intro m _
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hΦ_bd m) (by positivity)
      _ = (lam + (1 - lam)) ^ h := by
          simp_rw [mul_one]; rw [add_pow]
          apply Finset.sum_congr rfl; intro m _; ring
      _ = 1 := by simp
  -- Bound the error inside `(z, t, e)` uniformly:
  let ψ_real (z : X d l) (t : BoxInj d l r k) (e : Fin h → E d l) (σ : Equiv.Perm (X d l)) : ℝ :=
    unifK k (fun τ =>
      g (ranks d l ((σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ) * leftNet d l hij e)) *
      g (ranks d l ((σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ) * rightNet d l hij e)))
  have hψ_bd : ∀ z t e σ, |ψ_real z t e σ| ≤ 1 := fun z t e σ => by
    dsimp only [ψ_real]
    refine (abs_unifK_le _).trans ((unifK_mono fun τ => ?_).trans_eq (unifK_const k 1))
    rw [abs_mul]
    calc |g _| * |g _| ≤ 1 * 1 := mul_le_mul (hg.1 _) (hg.1 _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hper_e : ∀ z t e,
      |avg d l a (ψ_real z t e) - B_2| ≤
      2 * (if PairSep d l R h e then (0 : ℝ) else 1) +
      2 * seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
      2 * avg d l a (fun σ => maxUncut σ (shiftedCut t z)) +
      2 * avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|) +
      2 * avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) +
      avg d l a (fun σ => ∑ i : Fin h,
        (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
         segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))) +
      ((h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 4 * (h : ℝ) ^ 2 / (k : ℝ)) := by
    intro z t e
    let sat (σ : Equiv.Perm (X d l)) : ℝ := ∑ i : Fin h,
      (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
       segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))
    have hsat_nn : ∀ σ, 0 ≤ sat σ := fun σ =>
      Finset.sum_nonneg fun _ _ => add_nonneg (segWeightAt_nonneg _ _ _ _) (segWeightAt_nonneg _ _ _ _)
    by_cases hsep : PairSep d l R h e
    · rw [if_pos hsep, mul_zero, zero_add]
      have hB2_eq : B_2 = seqAvg d l a (fun n w => Φ_K (ballEffCount d l R ah h e n w)) :=
        (seqAvg_ball_count_eq_binom (R := R) (a_h := ah) hd1 ha0 e hsep Φ_K).symm
      rw [avg_eq_seqAvg, hB2_eq, ← seqAvg_sub d l a (B := 1) zero_le_one (fun n w => hψ_bd z t e _) (fun n w => hΦ_bd _)]
      let errFun (n : ℕ) (w : Fin n → E d l) : ℝ :=
        2 * (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
        2 * maxUncut (net d l n w) (shiftedCut t z) +
        2 * |cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η| +
        2 * Real.sqrt (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) +
        sat (net d l n w) +
        ((h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 4 * (h : ℝ) ^ 2 / (k : ℝ))
      have hpt : ∀ n w, |ψ_real z t e (net d l n w) - Φ_K (ballEffCount d l R ah h e n w)| ≤ errFun n w := by
        intro n w
        by_cases hgood : GoodH d l r k R ah h z t e n w
        · dsimp only [errFun, sat]; rw [if_pos hgood, mul_zero, zero_add]
          have h1 := paired_pointwise hij hk1 spec.hR_ge8 hsep hgood hη0 g hg
          linarith
        · dsimp only [errFun]; rw [if_neg hgood, mul_one]
          have h2 : |ψ_real z t e (net d l n w) - Φ_K (ballEffCount d l R ah h e n w)| ≤ 2 := by
            calc |ψ_real z t e (net d l n w) - Φ_K (ballEffCount d l R ah h e n w)|
                ≤ |ψ_real z t e (net d l n w)| + |Φ_K (ballEffCount d l R ah h e n w)| := abs_sub _ _
              _ ≤ 1 + 1 := add_le_add (hψ_bd z t e _) (hΦ_bd _)
              _ = 2 := by norm_num
          have hmu_nn : 0 ≤ maxUncut (net d l n w) (shiftedCut t z) := maxUncut_nonneg _ _
          have hsum_nn : 0 ≤ sat (net d l n w) := hsat_nn _
          have habs_nn : 0 ≤ |cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η| := abs_nonneg _
          have hrt_nn : 0 ≤ Real.sqrt (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) :=
            Real.sqrt_nonneg _
          have hrem_nn : 0 ≤ (h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 4 * (h : ℝ) ^ 2 / (k : ℝ) := by positivity
          linarith
      let B_e : ℝ := 10 + 2 * (k : ℝ) + 2 * (h : ℝ) * (k : ℝ) + (h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 4 * (h : ℝ) ^ 2 / (k : ℝ)
      have hBe0 : 0 ≤ B_e := by positivity
      have hsw_le1 : ∀ σ j, segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j ≤ 1 := fun σ j => by
        unfold segWeight
        rw [div_le_one (Nat.cast_pos.mpr (V_pos d l))]
        have h1 : inLen σ (shiftedCut t z) (shiftedCut_injective t z) j ≤ V d l :=
          (inLen_le_len _ _ _ _).trans (len_spec d l σ _).2.1
        exact_mod_cast h1
      have hsw_nn : ∀ σ j, 0 ≤ segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j := fun σ j => by
        unfold segWeight; positivity
      have hmu_bd : ∀ σ, |maxUncut σ (shiftedCut t z)| ≤ 1 := fun σ => by
        rw [abs_of_nonneg (maxUncut_nonneg _ _)]; exact maxUncut_le_one _ _
      have hcm_bd : ∀ σ, |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η| ≤ (k : ℝ) + 1 := fun σ => by
        have h1 : |cutMass σ (shiftedCut t z) (shiftedCut_injective t z)| ≤ (k : ℝ) := by
          unfold cutMass
          rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => hsw_nn σ j)]
          calc ∑ j : Fin k, segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j
              ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => hsw_le1 σ j
            _ = (k : ℝ) := by simp
        have h2 : |η| ≤ 1 := by rw [abs_of_nonneg hη0]; exact spec.heta_hi
        linarith [abs_sub (cutMass σ (shiftedCut t z) (shiftedCut_injective t z)) η]
      have hrt_bd : ∀ σ, |Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)| ≤ (k : ℝ) := fun σ => by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsq : ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2 ≤ (k : ℝ) ^ 2 := by
          calc ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2
              ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                have := hsw_le1 σ j; have := hsw_nn σ j; nlinarith
            _ = (k : ℝ) := by simp
            _ ≤ (k : ℝ) ^ 2 := by
                have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
                nlinarith
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Nat.cast_nonneg k))
      have hsat_bd : ∀ σ, |sat σ| ≤ 2 * (h : ℝ) * (k : ℝ) := fun σ => by
        rw [abs_of_nonneg (hsat_nn σ)]
        have hv_le : ∀ v, segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) v ≤ (k : ℝ) := fun v => by
          unfold segWeightAt
          calc ∑ j : Fin k, _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                split_ifs; exact hsw_le1 σ j; norm_num
            _ = (k : ℝ) := by simp
        calc sat σ ≤ ∑ _i : Fin h, (2 * (k : ℝ)) :=
              Finset.sum_le_sum fun i _ => by linarith [hv_le (e i).1, hv_le (edgeEnd2 (e i))]
          _ = 2 * (h : ℝ) * (k : ℝ) := by simp; ring
      have hhk_nn : (0 : ℝ) ≤ (h : ℝ) * (k : ℝ) := by positivity
      have hrem_nn : (0 : ℝ) ≤ (h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 4 * (h : ℝ) ^ 2 / (k : ℝ) := by positivity
      have herr_bd : ∀ n w, |errFun n w| ≤ 2 * B_e := fun n w => by
        have hnn : 0 ≤ errFun n w := by
          dsimp only [errFun]
          have h1 : 0 ≤ maxUncut (net d l n w) (shiftedCut t z) := maxUncut_nonneg _ _
          have h2 : 0 ≤ sat (net d l n w) := hsat_nn _
          have h3 : 0 ≤ (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by split_ifs <;> norm_num
          have h4 : 0 ≤ |cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η| := abs_nonneg _
          have h5 : 0 ≤ Real.sqrt (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) :=
            Real.sqrt_nonneg _
          linarith
        rw [abs_of_nonneg hnn]; dsimp only [errFun, B_e]
        have h0 : (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
        have h1 := (abs_le.mp (hmu_bd (net d l n w))).2
        have h2 := hcm_bd (net d l n w)
        have h3 := (abs_le.mp (hrt_bd (net d l n w))).2
        have h4 := (abs_le.mp (hsat_bd (net d l n w))).2
        linarith [hrem_nn, hhk_nn]
      have habs_seq : |seqAvg d l a (fun n w => ψ_real z t e (net d l n w) - Φ_K (ballEffCount d l R ah h e n w))| ≤
          seqAvg d l a errFun := by
        have hdiff_bd : ∀ n w, |ψ_real z t e (net d l n w) - Φ_K (ballEffCount d l R ah h e n w)| ≤ 2 * B_e := fun n w => by
          have h2 := (abs_sub (ψ_real z t e (net d l n w)) (Φ_K (ballEffCount d l R ah h e n w))).trans
            (add_le_add (hψ_bd z t e (net d l n w)) (hΦ_bd (ballEffCount d l R ah h e n w)))
          dsimp only [B_e]
          linarith [Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn]
        have hupper := seqAvg_le_seqAvg d l ha0 (B := 2 * B_e) (by positivity)
          hdiff_bd herr_bd (fun n w => (le_abs_self _).trans (hpt n w))
        have hlower : -seqAvg d l a errFun ≤
            seqAvg d l a (fun n w => ψ_real z t e (net d l n w) - Φ_K (ballEffCount d l R ah h e n w)) := by
          have hneg : -seqAvg d l a errFun = seqAvg d l a (fun n w => -errFun n w) := by
            rw [show -seqAvg d l a errFun = (-1 : ℝ) * seqAvg d l a errFun by ring,
              ← seqAvg_mul_const d l a (-1) errFun]
            congr 1; funext n w; ring
          rw [hneg]
          exact seqAvg_le_seqAvg d l ha0 (B := 2 * B_e) (by positivity)
            (fun n w => by rw [abs_neg]; exact herr_bd n w) hdiff_bd
            (fun n w => by linarith [(abs_le.mp (hpt n w)).1])
        exact abs_le.mpr ⟨hlower, hupper⟩
      refine habs_seq.trans_eq ?_
      dsimp only [errFun]
      rw [seqAvg_add d l a (B := 2 * B_e) (by positivity)
        (fun n w => by
          have h1 := hmu_bd (net d l n w); have h2 := hcm_bd (net d l n w); have h3 := hrt_bd (net d l n w)
          have h4 := hsat_bd (net d l n w)
          have h0 : |(if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
          have hnn : 0 ≤ 2 * (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
            2 * maxUncut (net d l n w) (shiftedCut t z) +
            2 * |cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η| +
            2 * Real.sqrt (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) +
            sat (net d l n w) := by
            have hmu_nn := maxUncut_nonneg (net d l n w) (shiftedCut t z)
            have hs_nn := hsat_nn (net d l n w)
            have h0_nn : 0 ≤ (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by split_ifs <;> norm_num
            linarith [abs_nonneg (cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η), Real.sqrt_nonneg (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)]
          rw [abs_of_nonneg hnn]; dsimp only [B_e]
          linarith [abs_le.mp h0, abs_le.mp h1, abs_le.mp h2, abs_le.mp h3, abs_le.mp h4, hhk_nn, hrem_nn])
        (fun _ _ => by
          rw [abs_of_nonneg hrem_nn]; dsimp only [B_e]
          linarith [Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn])]
      rw [seqAvg_add d l a (B := 2 * B_e) (by positivity)
        (fun n w => by
          have h1 := hmu_bd (net d l n w); have h2 := hcm_bd (net d l n w); have h3 := hrt_bd (net d l n w)
          have h0 : |(if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
          have hnn : 0 ≤ 2 * (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
            2 * maxUncut (net d l n w) (shiftedCut t z) +
            2 * |cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η| +
            2 * Real.sqrt (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) := by
            have hmu_nn := maxUncut_nonneg (net d l n w) (shiftedCut t z)
            have h0_nn : 0 ≤ (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by split_ifs <;> norm_num
            linarith [abs_nonneg (cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η), Real.sqrt_nonneg (∑ j : Fin k, (segWeight (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)]
          rw [abs_of_nonneg hnn]; dsimp only [B_e]
          linarith [abs_le.mp h0, abs_le.mp h1, abs_le.mp h2, abs_le.mp h3, hhk_nn, hrem_nn])
        (fun n w => (hsat_bd (net d l n w)).trans (by dsimp only [B_e]; linarith [Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn]))]
      rw [seqAvg_add d l a (B := 2 * B_e) (by positivity)
        (fun n w => by
          have h1 := hmu_bd (net d l n w); have h2 := hcm_bd (net d l n w)
          have h0 : |(if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
          have hnn : 0 ≤ 2 * (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
            2 * maxUncut (net d l n w) (shiftedCut t z) +
            2 * |cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η| := by
            have hmu_nn := maxUncut_nonneg (net d l n w) (shiftedCut t z)
            have h0_nn : 0 ≤ (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by split_ifs <;> norm_num
            linarith [abs_nonneg (cutMass (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) - η)]
          rw [abs_of_nonneg hnn]; dsimp only [B_e]
          linarith [abs_le.mp h0, abs_le.mp h1, abs_le.mp h2, hhk_nn, hrem_nn])
        (fun n w => by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
          have := hrt_bd (net d l n w); dsimp only [B_e]
          linarith [hhk_nn, hrem_nn])]
      rw [seqAvg_add d l a (B := 2 * B_e) (by positivity)
        (fun n w => by
          have h1 := hmu_bd (net d l n w)
          have h0 : |(if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
          have hnn : 0 ≤ 2 * (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
            2 * maxUncut (net d l n w) (shiftedCut t z) := by
            have hmu_nn := maxUncut_nonneg (net d l n w) (shiftedCut t z)
            have h0_nn : 0 ≤ (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by split_ifs <;> norm_num
            linarith
          rw [abs_of_nonneg hnn]; dsimp only [B_e]
          linarith [abs_le.mp h0, abs_le.mp h1, Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn])
        (fun n w => by
          rw [abs_mul, abs_of_nonneg (by norm_num), abs_abs]
          have := hcm_bd (net d l n w); dsimp only [B_e]
          linarith [hhk_nn, hrem_nn])]
      rw [seqAvg_add d l a (B := 2 * B_e) (by positivity)
        (fun n w => by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
          have h0 : |(if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
          dsimp only [B_e]
          linarith [Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn])
        (fun n w => by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
          have := hmu_bd (net d l n w); dsimp only [B_e]
          linarith [Nat.cast_nonneg (α := ℝ) k, hhk_nn, hrem_nn])]
      simp only [seqAvg_mul_const, seqAvg_const]
      rw [← avg_eq_seqAvg d l a (fun σ => maxUncut σ (shiftedCut t z)),
        ← avg_eq_seqAvg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|),
        ← avg_eq_seqAvg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)),
        ← avg_eq_seqAvg d l a sat]
    · rw [if_neg hsep, mul_one]
      have h2 : |avg d l a (ψ_real z t e) - B_2| ≤ 2 := by
        have havg_bd : |avg d l a (ψ_real z t e)| ≤ 1 :=
          (avg_abs_le d l ha0 _).trans ((avg_mono d l a ha0 _ (fun _ => 1) (hψ_bd z t e)).trans_eq (avg_const d l a 1))
        linarith [abs_sub (avg d l a (ψ_real z t e)) B_2]
      have hnn_good : 0 ≤ seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by
        calc (0 : ℝ) = seqAvg d l a (fun _ _ => 0) := (seqAvg_const d l a 0).symm
          _ ≤ _ := seqAvg_le_seqAvg d l ha0 (B := 1) zero_le_one (fun _ _ => by simp)
              (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
      have hnn_mu : 0 ≤ avg d l a (fun σ => maxUncut σ (shiftedCut t z)) := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ fun σ => maxUncut_nonneg _ _
      have hnn_cm : 0 ≤ avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|) := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ fun _ => abs_nonneg _
      have hnn_rt : 0 ≤ avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ fun _ => Real.sqrt_nonneg _
      have hnn_sat : 0 ≤ avg d l a sat := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ hsat_nn
      have hnn_rem : 0 ≤ (h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 4 * (h : ℝ) ^ 2 / (k : ℝ) := by positivity
      linarith
  -- Average `hper_e` over `(z, t, e)`:
  have hconst_B2 : B_2 = boxCutAvg d l r k (fun _ _ => edgeAvg d l h (fun _ => B_2)) := by
    rw [edgeAvg_const d l h hd1, boxCutAvg_const spec.hr_le spec.hkr]
  rw [hconst_B2, ← boxCutAvg_sub]
  have hsep_bd : edgeAvg d l h (fun e =>
      if PairSep d l R h e then (0 : ℝ) else 1) ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
    calc edgeAvg d l h (fun e => if PairSep d l R h e then (0 : ℝ) else 1)
        ≤ (h : ℝ) ^ 2 * (((4 * R + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)) := edgeAvg_not_pairSep_le hd1
      _ ≤ (h : ℝ) ^ 2 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left spec.hball_ovl (sq_nonneg _)
      _ = (h : ℝ) ^ 2 / (k : ℝ) := by ring
      _ ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
          have hnn : 0 ≤ (h : ℝ) ^ 2 / (k : ℝ) := by positivity
          have h4eq : 4 * (h : ℝ) ^ 2 / (k : ℝ) = 4 * ((h : ℝ) ^ 2 / (k : ℝ)) := by ring
          linarith only [h4h2_le, hnn, h4eq]
  have hCp_nn : 0 ≤ C_p := by
    have h0 : (0 : ℝ) ≤ boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) := by
      calc (0 : ℝ) = boxCutAvg d l r k (fun _ _ => 0) := (boxCutAvg_const spec.hr_le spec.hkr 0).symm
        _ ≤ _ := boxCutAvg_mono fun z t => by
            calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
              _ ≤ _ := avg_mono d l a ha0 _ _ fun σ => maxUncut_nonneg _ _
    have h1 : (0 : ℝ) ≤ C_p / Real.sqrt (k : ℝ) := h0.trans spec.huncut
    by_contra hc; push Not at hc
    have hneg : C_p / Real.sqrt (k : ℝ) < 0 := div_neg_of_neg_of_pos hc hsqrtk_pos
    linarith only [h1, hneg]
  have hsat_avg : boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e =>
      avg d l a (fun σ => ∑ i : Fin h,
        (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
         segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))))) ≤
      2 * C_p * (h : ℝ) / Real.sqrt (k : ℝ) := by
    have hzt : ∀ (z : X d l) (t : BoxInj d l r k), edgeAvg d l h (fun e => avg d l a (fun σ => ∑ i : Fin h,
          (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
           segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i))))) =
        (2 * (h : ℝ)) * avg d l a (fun σ =>
          ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) := fun z t => by
      have hcomm : edgeAvg d l h (fun e => avg d l a (fun σ => ∑ i : Fin h,
            (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
             segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i))))) =
          avg d l a (fun σ => edgeAvg d l h (fun e => ∑ i : Fin h,
            (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
             segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i))))) := by
        unfold edgeAvg; rw [← avg_sum, ← avg_mul_const]
      rw [hcomm, ← avg_mul_const]
      apply congrArg (avg d l a); funext σ
      exact edgeAvg_sum_segWeightAt hd1 σ (shiftedCut t z) (shiftedCut_injective t z)
    simp_rw [hzt]; rw [boxCutAvg_smul]
    calc (2 * (h : ℝ)) * boxCutAvg d l r k (fun z t => avg d l a _)
        ≤ (2 * (h : ℝ)) * (C_p / (k : ℝ)) := mul_le_mul_of_nonneg_left spec.hwsq (by positivity)
      _ = (2 * C_p * (h : ℝ)) * (1 / (k : ℝ)) := by ring
      _ ≤ (2 * C_p * (h : ℝ)) * (1 / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_k_le (by positivity)
      _ = 2 * C_p * (h : ℝ) / Real.sqrt (k : ℝ) := by ring
  have hgood_bd := prob_not_goodH_le hd ha0 spec hh
  have hineff_bd : (h : ℝ) * (ah : ℝ) / (V d l : ℝ) ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
    calc (h : ℝ) * (ah : ℝ) / (V d l : ℝ)
        = (h : ℝ) * ((ah : ℝ) / (V d l : ℝ)) := by ring
      _ ≤ (h : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left spec.hineff_shift (Nat.cast_nonneg h)
      _ ≤ (h : ℝ) * (1 / Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left hinv_k_le (Nat.cast_nonneg h)
      _ = (h : ℝ) / Real.sqrt (k : ℝ) := by ring
  calc |boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (ψ_real z t e)) -
          edgeAvg d l h (fun _ => B_2))|
      ≤ boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => |avg d l a (ψ_real z t e) - B_2|)) := by
        refine (boxCutAvg_abs_le _).trans (boxCutAvg_mono fun z t => ?_)
        rw [← edgeAvg_sub]; exact edgeAvg_abs_le _
    _ ≤ boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e =>
          2 * (if PairSep d l R h e then (0 : ℝ) else 1) +
          2 * seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
          2 * avg d l a (fun σ => maxUncut σ (shiftedCut t z)) +
          2 * avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|) +
          2 * avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) +
          avg d l a (fun σ => ∑ i : Fin h,
            (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
             segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))) +
          ((h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 4 * (h : ℝ) ^ 2 / (k : ℝ)))) :=
        boxCutAvg_mono fun z t => edgeAvg_mono (hper_e z t)
    _ = 2 * edgeAvg d l h (fun e => if PairSep d l R h e then (0 : ℝ) else 1) +
        2 * boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e =>
          seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1))) +
        2 * boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) +
        2 * boxCutAvg d l r k (fun z t => avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|)) +
        2 * boxCutAvg d l r k (fun z t => avg d l a (fun σ =>
          Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) +
        boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (fun σ => ∑ i : Fin h,
          (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
           segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))))) +
        ((h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 4 * (h : ℝ) ^ 2 / (k : ℝ)) := by
        have hr_le : r ≤ l + 3 := spec.hr_le
        have hkr : k ≤ r ^ d := spec.hkr
        simp only [edgeAvg_add, edgeAvg_smul, edgeAvg_const d l h hd1]
        simp only [boxCutAvg_add, boxCutAvg_smul, boxCutAvg_const hr_le hkr]
    _ ≤ 2 * ((h : ℝ) / Real.sqrt (k : ℝ)) +
        2 * ((2 * C_p + 4) * (h : ℝ) / Real.sqrt (k : ℝ)) +
        2 * (C_p / Real.sqrt (k : ℝ)) +
        2 * (C_p / Real.sqrt (k : ℝ)) +
        2 * (C_p / Real.sqrt (k : ℝ)) +
        2 * C_p * (h : ℝ) / Real.sqrt (k : ℝ) +
        ((h : ℝ) / Real.sqrt (k : ℝ) + (h : ℝ) / Real.sqrt (k : ℝ)) := by
        have h1 : boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) ≤ C_p / Real.sqrt (k : ℝ) := spec.huncut
        have h2 : boxCutAvg d l r k (fun z t => avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|)) ≤ C_p / Real.sqrt (k : ℝ) := spec.hmass
        have h3 : boxCutAvg d l r k (fun z t => avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) ≤ C_p / Real.sqrt (k : ℝ) := spec.hsqrt_wsq
        change boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1))) ≤ (2 * C_p + 4) * (h : ℝ) / Real.sqrt (k : ℝ) at hgood_bd
        linarith only [hsep_bd, hgood_bd, h1, h2, h3, hsat_avg, hineff_bd, h4h2_le]
    _ = (6 * C_p + (6 * C_p + 12) * (h : ℝ)) / Real.sqrt (k : ℝ) := by ring
    _ ≤ (12 * C_p + 12) * (1 + (h : ℝ)) / Real.sqrt (k : ℝ) := by
        apply div_le_div_of_nonneg_right _ hsqrtk_pos.le
        nlinarith [Nat.cast_nonneg (α := ℝ) h]


end
end History726
