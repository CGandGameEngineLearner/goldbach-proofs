import Conjectures.EdgePublic.TothHiddenClockThreshold.Smooth
import Conjectures.EdgePublic.TothHiddenClockThreshold.Flow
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

variable {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
  {S : ∀ l, W → Perm (X d l)} {g : ℕ → W → ℝ} {D : ∀ l, E d l → ℝ}
  {b δ : ℕ → ℝ} {M P c C : ℝ} {f : (ℕ → ℝ) → ℝ}

lemma decor_limit (hd : 3 ≤ d) (hβ : 0 ≤ β)
    (h : Mark783.HitSmall d β) (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    (hC : Decay d β C)
    (hs : ∀ l, Law β ρ (S l)) (hg : ∀ l, TestBound (g l))
    (hz : ∀ l, (∫ w, g l w ∂ρ) = 0)
    (hp : ∀ l, Prob (D l)) (hb : Tendsto b atTop (𝓝 0)) (hD : ∀ l e, D l e ≤ b l)
    (hδ : Tendsto δ atTop (𝓝 0)) (hi : ∀ l, Shift ρ (S l) (g l) (D l) (δ l))
    (hf : bl f) :
    Tendsto (fun l => signal ρ (S l) (g l) f) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hsmall : Tendsto (fun T : ℝ => C * (1+T)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Pi.inv_apply,id_eq] using
      (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id).inv_tendsto_atTop.const_mul C
  obtain ⟨T,hT,ht⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hsmall.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)))).exists
  have hx : Tendsto (fun l => C * ((1+T)⁻¹ + lossRate d l)) atTop (𝓝 (C * (1+T)⁻¹)) := by
    simpa only [add_zero] using ((rate_zero hd).const_add ((1+T)⁻¹)).const_mul C
  have hq := blend_limit hd hβ h sp hs hg hp hb hD hδ hi hf hT
  filter_upwards [hx.eventually (gt_mem_nhds ht),
    (future_lim hd β T).eventually (gt_mem_nhds (by linarith : β < β+1)),
    Metric.tendsto_nhds.mp hq (ε/2) (by positivity)] with l h₁ h₂ h₃
  rw [Real.dist_eq,sub_zero] at h₃ ⊢
  have h₄ := (decorrelated hd hβ hC hT h₂.le (hs l) (hg l) (hz l) hf).trans_lt h₁
  rw [abs_lt]
  constructor <;> linarith only [(abs_lt.mp h₃).1,(abs_lt.mp h₃).2,(abs_lt.mp h₄).1,(abs_lt.mp h₄).2]

end
end Hide801
