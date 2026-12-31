import Conjectures.EdgePublic.TothConditionalHistoryPath.GoodFork

/- The path-switching argument adapts Usha411 in
   Conjectures.EdgePublic.TothQuantitativePrefixLaw, by ushuaia05,
   commit 46f2727af48528cbd27dba887d5f64981926c550 (Apache-2.0),
   and the earlier TothEarlyWindowSharpCovariance argument by overmanou.
   Here the path functional is arbitrary, the two edge words share one
   initial permutation, and the comparison is centered conditionally. -/

namespace Path765
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Finset Usha411

lemma fixed_fork {d l j : ℕ} (hd : 3 ≤ d) {a M C_p c_lam_lo : ℝ}
    (ha0 : 0 ≤ a) (spec : WindowParamsSpec d l hd a M C_p c_lam_lo)
    (hh : ((j+j:ℕ) : ℝ) ≤ Real.sqrt (k_param d l : ℝ) / 4)
    (F : List (ℕ → ℝ) → ℝ) (hf : observable F) :
    let h := j+j
    let r := r_param d l
    let k := k_param d l
    let R := R_ball_param l
    let ah := a_loc l
    let lam := lambda_ball d l (by omega) R ah a
    let η := eta_L d l a
    |boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (fun σ =>
        unifK k (fun τ => realBoth η lam F e
          (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ)
          (segPerm σ (shiftedCut t z) (shiftedCut_injective t z) * τ))))) - 0| ≤
      (12 * C_p + 14) * (1 + (h : ℝ)) / Real.sqrt (k : ℝ) := by
  intro h r k R ah lam η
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
  have hq : 0 ≤ lam := (lambda_ball_bounds hd1 R ah ha0).1
  have hq' : lam ≤ 1 := spec.hlam_hi
  have hΦ_bd : ∀ p : Fin h → Bool, |maskBoth k η lam F (h:=j) p| ≤ 1 :=
    maskBoth_bound hk1 η lam hq hq' F hf
  let B_2 : ℝ := 0
  have hB2_bd : |B_2| ≤ 1 := by unfold B_2; norm_num
  let ψ_real (z : X d l) (t : BoxInj d l r k) (e : Fin h → E d l) (σ : Equiv.Perm (X d l)) : ℝ :=
    unifK k (fun τ => realBoth η lam F e
      (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ)
      (segPerm σ (shiftedCut t z) (shiftedCut_injective t z) * τ))
  have hψ_bd : ∀ z t e σ, |ψ_real z t e σ| ≤ 1 :=
    fun _ _ _ _ => prefU fun _ => realBoth_bound hk1 η lam hq hq' F hf _ _ _
  have hper_e : ∀ z t e,
      |avg d l a (ψ_real z t e) - B_2| ≤
      2 * (if PairSep d l R h e then (0 : ℝ) else 1) +
      2 * seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
      2 * avg d l a (fun σ => maxUncut σ (shiftedCut t z)) +
      2 * avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|) +
      ((h:ℝ)+2) * avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) +
      avg d l a (fun σ => ∑ i : Fin h,
        (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
         segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))) +
      ((h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 8 * (h : ℝ) ^ 2 / (k : ℝ)) := by
    intro z t e
    let sat (σ : Equiv.Perm (X d l)) : ℝ := ∑ i : Fin h,
      (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
       segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))
    have hsat_nn : ∀ σ, 0 ≤ sat σ := fun σ =>
      Finset.sum_nonneg fun _ _ => add_nonneg (segWeightAt_nonneg _ _ _ _) (segWeightAt_nonneg _ _ _ _)
    by_cases hsep : PairSep d l R h e
    · rw [ite_eq_left hsep, mul_zero, zero_add]
      have hB2_eq : B_2 = seqAvg d l a (fun n w => maskBoth k η lam F (maskOf R ah e n w)) :=
        (maskBoth_zero hk1 η lam F j).symm.trans (prefBall hd1 ha0 e hsep _ hΦ_bd).symm
      rw [hB2_eq, avg_eq_seqAvg]
      let D (σ : Equiv.Perm (X d l)) :=
        2 * maxUncut σ (shiftedCut t z) +
        2 * |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η| +
        ((h:ℝ)+2) * Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) +
        sat σ + ((h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 8 * (h : ℝ)^2/k)
      have hpt : ∀ n w, |ψ_real z t e (net d l n w) - maskBoth k η lam F (maskOf R ah e n w)| ≤
          2 * (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) + D (net d l n w) := by
        intro n w
        by_cases hg : GoodH d l r k R ah h z t e n w
        · rw [ite_eq_left hg, mul_zero, zero_add]
          unfold D
          rw [← add_assoc]
          exact good_fork hk1 spec.hR_ge8 hsep hg hη0 hq hq' F hf
        · rw [ite_eq_right hg, mul_one]
          have hnn : 0 ≤ D (net d l n w) := by
            have hmu' := maxUncut_nonneg (net d l n w) (shiftedCut t z)
            have := hsat_nn (net d l n w)
            unfold D
            positivity
          exact (abs_sub _ _).trans (by
            linarith only [hψ_bd z t e (net d l n w), hΦ_bd (maskOf R ah e n w), hnn])
      refine (seqTransfer ha0 (fun n w => ψ_real z t e (net d l n w))
        (fun n w => maskBoth k η lam F (maskOf R ah e n w))
        (fun n w => if GoodH d l r k R ah h z t e n w then (0:ℝ) else 1) D
        (fun _ _ => hψ_bd z t e _) (fun _ _ => hΦ_bd _) (by intros; split <;> norm_num) hpt).trans_eq ?_
      unfold D
      simp only [avg_add, avg_mul_const, avg_const, add_assoc, sat]
    · rw [ite_eq_right hsep, mul_one]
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
      have hnn_rem : 0 ≤ (h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 8 * (h : ℝ) ^ 2 / (k : ℝ) := by positivity
      have hnn_rt' := mul_nonneg (show 0 ≤ (h:ℝ)+2 by positivity) hnn_rt
      unfold sat at hnn_sat
      linarith only [h2, hnn_good, hnn_mu, hnn_cm, hnn_rt', hnn_sat, hnn_rem]
  -- Average `hper_e` over `(z, t, e)`:
  have hconst_B2 : B_2 = boxCutAvg d l r k (fun _ _ => edgeAvg d l h (fun _ => B_2)) := by
    rw [edgeAvg_const d l h hd1, boxCutAvg_const spec.hr_le spec.hkr]
  change |boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (ψ_real z t e))) - B_2| ≤ _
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
          ((h:ℝ)+2) * avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) +
          avg d l a (fun σ => ∑ i : Fin h,
            (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
             segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))) +
          ((h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 8 * (h : ℝ) ^ 2 / (k : ℝ)))) :=
        boxCutAvg_mono fun z t => edgeAvg_mono (hper_e z t)
    _ = 2 * edgeAvg d l h (fun e => if PairSep d l R h e then (0 : ℝ) else 1) +
        2 * boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e =>
          seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1))) +
        2 * boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) +
        2 * boxCutAvg d l r k (fun z t => avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|)) +
        ((h:ℝ)+2) * boxCutAvg d l r k (fun z t => avg d l a (fun σ =>
          Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) +
        boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (fun σ => ∑ i : Fin h,
          (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
           segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))))) +
        ((h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 8 * (h : ℝ) ^ 2 / (k : ℝ)) := by
        have hr_le : r ≤ l + 3 := spec.hr_le
        have hkr : k ≤ r ^ d := spec.hkr
        simp only [edgeAvg_add, edgeAvg_smul, edgeAvg_const d l h hd1]
        simp only [boxCutAvg_add, boxCutAvg_smul, boxCutAvg_const hr_le hkr]
    _ ≤ 2 * ((h : ℝ) / Real.sqrt (k : ℝ)) +
        2 * ((2 * C_p + 4) * (h : ℝ) / Real.sqrt (k : ℝ)) +
        2 * (C_p / Real.sqrt (k : ℝ)) +
        2 * (C_p / Real.sqrt (k : ℝ)) +
        ((h:ℝ)+2) * (C_p / Real.sqrt (k : ℝ)) +
        2 * C_p * (h : ℝ) / Real.sqrt (k : ℝ) +
        ((h : ℝ) / Real.sqrt (k : ℝ) + 2 * (h : ℝ) / Real.sqrt (k : ℝ)) := by
        have h1 : boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) ≤ C_p / Real.sqrt (k : ℝ) := spec.huncut
        have h2 : boxCutAvg d l r k (fun z t => avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|)) ≤ C_p / Real.sqrt (k : ℝ) := spec.hmass
        have h3 : boxCutAvg d l r k (fun z t => avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) ≤ C_p / Real.sqrt (k : ℝ) := spec.hsqrt_wsq
        change boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1))) ≤ (2 * C_p + 4) * (h : ℝ) / Real.sqrt (k : ℝ) at hgood_bd
        have h3' := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (h:ℝ)+2 by positivity)
        linarith only [hsep_bd, hgood_bd, h1, h2, h3', hsat_avg, hineff_bd, h4h2_le, show 8 * (h : ℝ)^2 / k = 2 * (4 * (h : ℝ)^2 / k) by ring, show 2 * (h:ℝ) / Real.sqrt k = 2 * ((h:ℝ) / Real.sqrt k) by ring]
    _ = (6 * C_p + (7 * C_p + 13) * (h : ℝ)) / Real.sqrt (k : ℝ) := by ring
    _ ≤ (12 * C_p + 14) * (1 + (h : ℝ)) / Real.sqrt (k : ℝ) := by
        apply div_le_div_of_nonneg_right _ hsqrtk_pos.le
        nlinarith [Nat.cast_nonneg (α := ℝ) h]


end
end Path765
