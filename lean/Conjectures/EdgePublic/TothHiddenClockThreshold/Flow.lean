import Conjectures.EdgePublic.TothHiddenClockThreshold.PoissonWalk
import Conjectures.EdgePublic.TothHiddenClockThreshold.HistVariance
import Conjectures.EdgePublic.TothHiddenClockThreshold.HistTransfer
namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l n i j : ℕ} {β : ℝ}

open History726

def future (d l : ℕ) (β T : ℝ) := β + T / ((d:ℝ)* V d l)
def lossRate (d l : ℕ) := Z_fn (V d l:ℝ) ^ (-chi_exp d / 3)

lemma rate_zero (hd : 3 ≤ d) : Tendsto (lossRate d) atTop (𝓝 0) := by
  have hp := div_pos (chi_exp_pos hd) (by norm_num : (0:ℝ) < 3)
  unfold lossRate
  simpa only [neg_div, Function.comp_def] using
    (tendsto_rpow_neg_atTop hp).comp (Mark783.zInf.comp (Mark783.volInf hd))

lemma clock_scale (hd : 3 ≤ d) (l : ℕ) (β T : ℝ) :
    (d:ℝ) * V d l * (future d l β T - β) = T := by
  have hd' : (0:ℝ) < d := by exact_mod_cast show 0 < d by omega
  have hv := Mark783.volP d l
  unfold future
  rw [add_sub_cancel_left]
  field_simp

lemma future_lim (hd : 3 ≤ d) (β T : ℝ) :
    Tendsto (fun l => future d l β T) atTop (𝓝 β) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast show 0 < d by omega
  simpa only [future,add_zero] using
    (((tendsto_const_nhds (x:=T)).div_atTop ((Mark783.volInf hd).const_mul_atTop hd')).const_add β)

lemma future_ge (d l : ℕ) (β : ℝ) {T : ℝ} (ht : 0 ≤ T) : β ≤ future d l β T :=
  le_add_of_nonneg_right (by positivity)

lemma avg_bound (d l : ℕ) {t : ℝ} (ht : 0 ≤ t) (F : Perm (X d l) → ℝ)
    (hF : ∀ σ, |F σ| ≤ 1) : |avg d l t F| ≤ 1 :=
  (avg_abs_le _ _ ht _).trans (avg_le_const _ _ _ _ ht _ hF)

def meanRank (d l : ℕ) (t : ℝ) (f : (ℕ → ℝ) → ℝ) :=
  avg d l t fun σ => f (ranks d l σ)

def Decay (d : ℕ) (β C : ℝ) : Prop :=
  ∀ l T, 0 ≤ T → future d l β T ≤ β+1 →
  ∀ f, bl f →
  Real.sqrt (err d l β (future d l β T) f (meanRank d l (future d l β T) f)) ≤
    C * ((1 + T)⁻¹ + lossRate d l)

lemma decay_exists (hd : 3 ≤ d) : ∃ b : ℝ, 1 < b ∧
    ∀ β : ℝ, b ≤ β → ∃ C : ℝ, 0 < C ∧ Decay d β C := by
  obtain ⟨b,hb,h⟩ := transfer hd (var_approx hd)
  refine ⟨b,hb,?_⟩
  intro β hβ
  obtain ⟨C,hC,hc⟩ := h (β+1) (by linarith) 1 one_pos
  refine ⟨C,hC,?_⟩
  intro l T hT ht f hf
  have ht' := future_ge d l β hT
  have hb0 : 0 ≤ β := by linarith
  have hh := hc _ (hβ.trans ht') ht l β f (meanRank d l (future d l β T) f) hb0 ht' hf
    (avg_bound _ _ (hb0.trans ht') _ (fun _ => hf.1 _)) (by
       unfold meanRank; rw [sub_self,abs_zero]
       exact mul_nonneg zero_le_one (Real.rpow_nonneg (Z_fn_pos (by positivity)).le _))
  rw [clock_scale hd] at hh
  exact hh

lemma decorrelated (hd : 3 ≤ d) (hβ : 0 ≤ β) {C T : ℝ} (hC : Decay d β C)
    (hT : 0 ≤ T) (ht : future d l β T ≤ β+1)
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {S : W → Perm (X d l)} {g : W → ℝ} (hs : Law β ρ S) (hg : TestBound g)
    (hz : (∫ w, g w ∂ρ) = 0) {f : (ℕ → ℝ) → ℝ} (hf : bl f) :
    |∑' n : ℕ, po T n * weigh ρ S g (walk (flat d l) n f)| ≤
      C * ((1+T)⁻¹ + lossRate d l) := by
  let t := future d l β T
  let F (σ : Perm (X d l)) := avg d l (t-β) (fun τ => f (ranks d l (τ*σ)))
  let G (_ : Perm (X d l)) := meanRank d l t f
  have h1 (σ) : |F σ| ≤ 1 := avg_bound _ _
    (sub_nonneg.mpr (future_ge d l β hT)) _ fun _ => hf.1 _
  have h2 (σ) : |G σ| ≤ 1 := avg_bound _ _
    (hβ.trans (future_ge d l β hT)) _ fun _ => hf.1 _
  have hzero : weigh ρ S g G = 0 := by
    unfold weigh G
    rw [integral_mul_const, hz, zero_mul]
  have hh := (weigh_diff hβ hs hg h1 h2).trans (hC l T hT ht f hf)
  rw [hzero,sub_zero] at hh
  rw [← weigh_walk hd hs hg hf hT (clock_scale hd l β T)]
  exact hh

end
end Hide801
