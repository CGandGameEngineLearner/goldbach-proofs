import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SepPair

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783
open History726

variable {d l h i j R K a m n : ℕ} {β M P c : ℝ} {f : (ℕ → ℝ) → ℝ}

lemma sep_cost_nn {root : Fin h → X d l} (σ : Perm (X d l))
    (T : Fin (k_param d l) → X d l) (hT : Function.Injective T) :
    0 ≤ cost root a n m 0 2 (eta_L d l β) β σ T hT := by
  have := scale_pos d l
  exact add_nonneg (add_nonneg (loss_nn le_rfl (by norm_num) _ _ _) (by positivity))
    (mul_nonneg (by norm_num) (add_nonneg (pin_nn _ _ _) (add_nonneg
      (med_nn _ _ _ _) (by unfold maxUncut size; positivity))))

lemma sep_finite {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd β M P c) (hβ : 0 ≤ β)
    (hij : i+j=h) {e : Fin h → E d l} (hf : bl f) (hR : 8 ≤ R)
    (hsep : PairSep d l R h e) (hfit : 1 + (a+1)*K < R) (ha : a ≤ a_loc l)
    (hm : ⌊(V d l:ℝ) / scale (k_param d l)⌋₊ ≤ m) :
    |avg d l β (sepObs hij e f) - sepMean hd l h R a β f| ≤
      3 / Real.sqrt (k_param d l:ℝ) + (2 * ((h:ℝ) * hopLoss d R K β) +
        (sepSmall h (k_param d l) a (V d l) + total h (sepN h) (k_param d l)
          0 2 P 0 (avg d l β (med (sepRoot e) a m)))) := by
  let k := k_param d l
  let r := r_param d l
  let F := sepObs hij e f
  let B := sepMean hd l h R a β f
  let ψ (z : X d l) (t : BoxInj d l r k) (σ : Perm (X d l)) :=
    unifK k (fun τ => F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))
  let W (z : X d l) (t : BoxInj d l r k) (σ : Perm (X d l)) :=
    cost (sepRoot e) a m h 0 2 (eta_L d l β) β σ (shiftedCut t z) (shiftedCut_injective t z)
  have hrec : |avg d l β F - recon β F| ≤ 3 / Real.sqrt (k:ℝ) := by
    rw [abs_sub_comm, recon_eq]
    exact sp.hQ25 F (sep_obs_bd hij e hf)
  refine (abs_sub_le _ (recon β F) _).trans (add_le_add hrec ?_)
  have heq : B = seqAvg d l β (fun n w =>
      sepKernel d l β f (ballEffCount d l R a h e n w)) :=
    (seqAvg_ball_count_eq_binom (a_h:=a) (by omega : 1 ≤ d) hβ e hsep (sepKernel d l β f)).symm
  have hpt (z) (t : BoxInj d l r k) :
      |avg d l β (ψ z t) - B| ≤ 2 * ((h:ℝ) * hopLoss d R K β) +
        (sepSmall h k a (V d l) + avg d l β (W z t)) := by
    rw [heq]
    have hb (σ : Perm (X d l)) : |ψ z t σ| ≤ 1 := by
      apply abs_le.mpr
      exact ⟨(unifK_const k (-1)).symm.le.trans (unifK_mono fun π =>
        (abs_le.mp (sep_obs_bd hij e hf _)).1), (unifK_mono fun π =>
        (abs_le.mp (sep_obs_bd hij e hf _)).2).trans (unifK_const k 1).le⟩
    have hc := sep_seq (R:=R) (K:=K) hβ e (ψ z t) (fun n w =>
      sepKernel d l β f (ballEffCount d l R a h e n w))
      (fun σ => sepSmall h k a (V d l) + W z t σ)
      hb (fun _ _ => sep_kernel_bd _ _ _ hf _)
      (fun σ => add_nonneg (by unfold sepSmall; positivity) (sep_cost_nn σ _ _))
      (fun _ _ hc => sep_point sp hij hf hR hsep hfit ha hm (z:=z) (t:=t) hc)
    simpa only [avg_add, avg_const] using hc
  change |boxCutAvg d l r k (fun z t => avg d l β (ψ z t)) - B| ≤ _
  rw [← boxCutAvg_const sp.hr_le sp.hkr B, ← boxCutAvg_sub]
  refine (boxCutAvg_abs_le _).trans ((boxCutAvg_mono hpt).trans ?_)
  rw [boxCutAvg_add,boxCutAvg_const sp.hr_le sp.hkr,boxCutAvg_add,
    boxCutAvg_const sp.hr_le sp.hkr]
  have hw := cost_bound (root:=sepRoot e) (m:=h) (s:=a) (n:=m) (ε:=0) (η:=eta_L d l β)
    sp (by norm_num : (0:ℝ) ≤ 2)
  simp only [sub_self, abs_zero] at hw
  exact add_le_add le_rfl (add_le_add le_rfl hw)

end
end Hide801
