import Conjectures.EdgePublic.TothHiddenClockThreshold.MarkLoss
import Conjectures.EdgePublic.TothHiddenClockThreshold.MarkPin
namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l r k m s n : ℕ} {β η ε L I M P c : ℝ}
variable {root : Fin r → X d l} {a b : Fin m → Fin r}
  {τ : Perm (Fin m)} {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
  {g : (Fin r → Fin r → ℕ) → ℝ}

def cost (root : Fin r → X d l) (s n m : ℕ) (ε L η β : ℝ) (σ : Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) :=
  loss m ε L (eta_L d l β) σ T hT + L * |eta_L d l β - η| +
    2 * (pin root σ T + (med root s n σ + scale k * (maxUncut σ T + size σ T hT)))

lemma pointwise (he : 0 ≤ ε) (hL : 0 ≤ L) (hf : ∀ x y, |f x y| ≤ 1) (hI : |I| ≤ 1)
    (hg : ∀ j, |g j| ≤ 1) (H : Recomb d l root s a b τ f I ε L η)
    (hs : s ≤ a_loc l) (hn : ⌊(V d l:ℝ) / scale (k_param d l)⌋₊ ≤ n)
    (σ : Perm (X d l)) (T : Fin (k_param d l) → X d l) (hT : Function.Injective T) :
    |unifK (k_param d l) (fun π => obs root s a b τ f I g (σ * liftPerm T hT π))| ≤
      cost root s n m ε L η β σ T hT := by
  unfold cost
  have hsc := scale_pos d l
  have htail : 0 ≤ med root s n σ + scale (k_param d l) * (maxUncut σ T + size σ T hT) :=
    le_add_of_le_of_nonneg (med_nn _ _ _ _) (by unfold maxUncut size; positivity)
  by_cases h : Safe root s σ T
  · refine (safe_obs he hL hg H hT h).trans (le_add_of_le_of_nonneg ?_
      (mul_nonneg (by norm_num) (add_nonneg (pin_nn _ _ _) htail)))
    unfold loss
    conv_rhs => rw [add_assoc, ← mul_add, add_assoc _ (|cutMass σ T hT - eta_L d l β|)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (abs_sub_le _ _ _)) hL)
  refine (unif_le_two _ (fun π => obs_le hf hI hg _)).trans
    (le_add_of_nonneg_of_le (add_nonneg (loss_nn he hL _ _ _) (by positivity)) ?_)
  apply le_mul_of_one_le_right (by norm_num)
  unfold Safe at h
  rcases not_and_or.mp h with h|h
  · push Not at h
    obtain ⟨i,t,ht,hit⟩ := h
    exact le_add_of_le_of_nonneg (pin_one i (ht.trans hs) hit) htail
  · push Not at h
    obtain ⟨i,hi,nohit⟩ := h
    exact le_add_of_nonneg_of_le (pin_nn _ _ _) (tail_large hT hsc hn i hi nohit)

def total (m r k : ℕ) (ε L P bias medium : ℝ) :=
  2*ε + L * ((2*(m:ℝ)+12) * (P / Real.sqrt (k:ℝ)) +
    P / Real.sqrt (k:ℝ) + P / Real.sqrt (k:ℝ)) + L * bias +
    2 * ((r:ℝ) / k + (medium + scale k * (P / Real.sqrt (k:ℝ) + P / Real.sqrt (k:ℝ))))

lemma cost_bound {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd β M P c) (hL : 0 ≤ L) :
    boxCutAvg d l (r_param d l) (k_param d l) (fun z t => avg d l β (fun σ =>
      cost root s n m ε L η β σ (shiftedCut t z) (shiftedCut_injective t z))) ≤
    total m r (k_param d l) ε L P |eta_L d l β - η| (avg d l β (med root s n)) := by
  have hp := pin_le sp root
  have hu := sp.huncut
  have hw := sp.hsqrt_wsq
  have hm := sp.hmass
  have hk := scale_pos d l
  unfold cost loss size total
  simp only [avg_add, avg_mul_const, avg_const, boxCutAvg_add, boxCutAvg_smul,
    boxCutAvg_const sp.hr_le sp.hkr]
  refine add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hw (by positivity)) hu) hm) hL)) le_rfl)
    (mul_le_mul_of_nonneg_left (add_le_add hp (add_le_add le_rfl
       (mul_le_mul_of_nonneg_left (add_le_add hu hw) hk.le))) (by norm_num))

lemma finite_bound {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd β M P c)
    (hβ : 0 ≤ β) (he : 0 ≤ ε) (hL : 0 ≤ L) (hf : ∀ x y, |f x y| ≤ 1) (hI : |I| ≤ 1)
    (hg : ∀ j, |g j| ≤ 1) (H : Recomb d l root s a b τ f I ε L η)
    {cut : ℕ} (hs : s ≤ a_loc l) (hsc : s ≤ cut) (hcn : cut ≤ n)
    (hn : ⌊(V d l:ℝ) / scale (k_param d l)⌋₊ ≤ n) :
    |avg d l β (obs root cut a b τ f I g)| ≤
      4 * avg d l β (med root s n) + (6 / Real.sqrt (k_param d l:ℝ) +
        total m r (k_param d l) ε L P |eta_L d l β - η| (avg d l β (med root s n))) := by
  refine (reduce_cut hβ hf hI hg hsc hcn).trans (add_le_add le_rfl
    ((reconnect sp _ (obs_le hf hI hg)).trans (add_le_add le_rfl ?_)))
  unfold recon
  refine (boxCutAvg_abs_le _).trans (le_trans ?_ (cost_bound sp hL))
  exact boxCutAvg_mono fun z t => (avg_abs_le _ _ hβ _).trans
    (avg_mono d l β hβ _ _ fun σ => pointwise he hL hf hI hg H hs hn σ _ _)

end
end Mark783
