import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.EBound
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PFinish
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SEnd
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RAsymptotic
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MixClaim
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.Scales

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l r m k p : ℕ}
open Hide801
private lemma mark_scale_zero {d : ℕ} (hd : 3 ≤ d) {β M P c : ℝ}
    (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    {a : ℕ → ℕ} (ha' : ∀ᶠ l in atTop, a l ≤ a_loc l) :
    Tendsto (fun l => (a l:ℝ) / V d l) atTop (𝓝 0) := by
  have hk : Tendsto (fun l => (k_param d l:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (kInf hd)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hk) (Eventually.of_forall fun l => by positivity)
  filter_upwards [sp,ha'] with l hl ha
  refine le_trans ?_ hl.hcut_ovl
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast ((ha.trans (Nat.le_succ _)).trans
    (Nat.le_mul_of_pos_left _ (by have := hl.hk_ge16; omega)))
set_option maxHeartbeats 800000 in
theorem maskedMix {d : ℕ} {β M D c η : ℝ} (hd : 3 ≤ d) (hβ : 0 ≤ β) (hh : HitSmall d β) (_hD : 0 ≤ D) (hc : 0 < c)
    (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M D c)
    (hη : Tendsto (fun l => avg d l β
      (fun σ => if l+3 ≤ len d l σ 0 then (1:ℝ) else 0)) atTop (𝓝 η)) :
    MixClaim d β η := by
  intro W _ ρ _ r m root cut u v τ f I S g D' b δ hu hv hr hc' hcv hcont hf hI hR hs hg hb hδ hd' hw hsh
  have hpb (l) : Prob (D' l) := ⟨fun i => (hd' l i).1, hw l⟩
  have hn (l) : 0 ≤ b l := (hd' l (0,⟨0,by omega⟩)).1.trans (hd' l _).2
  have hbd (l i) : D' l i ≤ b l := (hd' l i).2
  obtain ⟨a,K,R,ha,ha',hR',hfit,hball,hthin⟩ := scales hd β hn hb
  apply shift_end hβ hh hc' hcv ha (mark_scale_zero hd sp ha') hf hI hs hg hδ hpb hsh
  apply halfSmall hd hβ hc sp ha' hfit hball hthin hn hpb hbd
    (fun l σ => p_err_two hf hI (root l) u v τ σ)
  · exact rsmall hd hβ hh sp hη hu hv hr ha ha' hf hI hR
  · exact mid_limit hd hβ hh sp ha ha' hR' hfit hball hthin hn hpb hbd root u v τ hcont hf hI

end
end Mask847
