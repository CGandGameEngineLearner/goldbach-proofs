import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RCoarse
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup5
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.REstimate

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783 CyclicFourierFejer

variable {d l r m k p : ℕ}


lemma r_finite {β M D c η ε L : ℝ} {hd : 3 ≤ d} (hβ : 0 ≤ β)
    (sp : WindowParamsSpec d l hd β M D c)
    {root : Fin r → X d l} {s n : ℕ} {F : Perm (X d l) → ℝ}
    (hp : 1 ≤ p) (hk : p ≤ k_param d l) (he : 0 ≤ ε) (hL : 0 ≤ L)
    (hB : CoarseBound root s m F ε L η) (hF : ∀ σ, |F σ| ≤ 2) (hs : s ≤ a_loc l)
    (hn : ⌊(V d l:ℝ) / scale (k_param d l)⌋₊ ≤ n) :
    rnorm d l p β F ≤ 2 * (total m r (k_param d l) ε L D |eta_L d l β - η|
      (avg d l β (med root s n)) + residue p m r L) := by
  unfold rnorm
  refine (boxCutAvg_mono (fun z t => avg_mono d l β hβ _ _ fun σ =>
    r_point (β:=β) hp hk he hL hB hF hs hn σ (shiftedCut_injective t z))).trans ?_
  simp only [avg_mul_const,avg_add,avg_const,boxCutAvg_smul,boxCutAvg_add,
    boxCutAvg_const sp.hr_le sp.hkr]
  exact mul_le_mul_of_nonneg_left (add_le_add (cost_bound sp hL) le_rfl) (by norm_num)

lemma residue_limit (m r : ℕ) (L : ℝ) :
    Tendsto (fun p => residue p m r L) atTop (𝓝 0) := by
  have hk : Tendsto (fun p : ℕ => (p:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu := ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hk).sqrt
  have hv := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hk
  have hw := (tendsto_const_nhds (x := (r:ℝ)^2)).div_atTop hk
  simpa only [residue,Real.sqrt_zero,mul_zero,add_zero] using
    ((((hu.const_mul (2*(m:ℝ)+12)).add (hv.const_mul 2)).const_mul L).add (hw.const_mul 2))

private lemma r_a_zero {d : ℕ} (hd : 3 ≤ d) {β M P c : ℝ}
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

theorem rsmall {β M D c η I : ℝ} (hd : 3 ≤ d) (hβ : 0 ≤ β) (hh : HitSmall d β)
    (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M D c)
    (hη : Tendsto (fun l => avg d l β
      (fun σ => if l+3 ≤ len d l σ 0 then (1:ℝ) else 0)) atTop (𝓝 η))
    {a b : Fin m → Fin r} (ha : Function.Injective a) (hb : Function.Injective b)
    {root : ∀ l, Fin r → X d l} (hr : ∀ᶠ l in atTop, Function.Injective (root l))
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hs' : ∀ᶠ l in atTop, s l ≤ a_loc l)
    {τ : Perm (Fin m)} {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ} (hf : ∀ x y, |f x y| ≤ 1)
    (hI : |I| ≤ 1) (hR : REst m η f I) :
    ∀ ε : ℝ, 0 < ε → ∃ p : ℕ, 1 ≤ p ∧ ∀ᶠ l in atTop,
      rnorm d l p β (err (root l) (s l) a b τ f I) ≤ ε := by
  intro ε hε
  have he : 0 < ε/16 := by positivity
  obtain ⟨L,hL,hc⟩ := coarse_exists hR hf hI ha hb τ he
  have hp : ∀ᶠ p : ℕ in atTop, residue p m r L < ε/4 :=
    (residue_limit m r L).eventually (gt_mem_nhds (by positivity))
  obtain ⟨p,hp,hpos⟩ := (hp.and (eventually_ge_atTop 1)).exists
  refine ⟨p,hpos,?_⟩
  have hu : Tendsto (fun l => |eta_L d l β - η|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using ((eta_zero hd hh hη).sub_const η).abs
  have hv : Tendsto (fun l => avg d l β (med (root l) (s l) (large d s l))) atTop (𝓝 0) := by
    apply (medium_limit hd hh root hs (r_a_zero hd sp hs')).congr'
    filter_upwards [hs'] with l h
    rw [small,min_eq_left h]
  have hbnd := (total_limit hd m r (ε/16) L D hu hv).eventually
    (gt_mem_nhds (show 2 * (ε / 16) < ε / 4 by linarith))
  filter_upwards [sp,hr,hs',hbnd,(kInf hd).eventually (eventually_ge_atTop p)]
    with l hl hlr hls hz hk
  have hF (σ : Perm (X d l)) : |err (root l) (s l) a b τ f I σ| ≤ 2 := by
    simpa only [obs,one_mul] using obs_le (root:=root l) (s:=s l) (a:=a) (b:=b) (τ:=τ)
      (g:=fun _ => 1) hf hI (fun _ => by norm_num) σ
  refine (r_finite hβ hl hpos hk he.le hL (hc hlr) hF hls
    (show _ ≤ large d s l from Nat.le_add_left _ _)).trans ?_
  have hm := avg_nonneg d l hβ (med_nn (root l) (s l) (large d s l))
  have hq : (0:ℝ) ≤ 6 / Real.sqrt (k_param d l:ℝ) := by positivity
  linarith only [hp,hz,hm,hq]

end
end Mask847
