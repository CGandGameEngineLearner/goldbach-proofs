import Conjectures.EdgePublic.TothHiddenClockThreshold.Testing
import Conjectures.EdgePublic.TothHiddenClockThreshold.HistPairPoisson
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

open History726

theorem weigh_walk {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} {W : Type} [MeasurableSpace W]
    {ρ : Measure W} [IsProbabilityMeasure ρ] {S : W → Perm (X d l)} {g : W → ℝ}
    (hs : Law β ρ S) (hg : TestBound g) {f : (ℕ → ℝ) → ℝ} (hf : bl f)
    {t T : ℝ} (hT : 0 ≤ T) (he : (d:ℝ) * (V d l:ℝ) * (t-β) = T) :
    weigh ρ S g (fun σ => avg d l (t-β) (fun τ => f (ranks d l (τ*σ)))) =
      ∑' i : ℕ, History726.po T i * weigh ρ S g (walk (flat d l) i f) := by
  have h1 (σ : Perm (X d l)) : avg d l (t-β) (fun τ => f (ranks d l (τ*σ))) =
      ∑' i : ℕ, po T i * walk (flat d l) i f σ := by
    rw [avg_eq_poisson_edgeAvg d l (by omega), ← tsum_mul_left]
    apply tsum_congr
    intro i
    simp only [po,he,walk_flat,mul_assoc,ranks_mul_comm d l σ]
  let F (i : ℕ) (w : W) := po T i * (g w * walk (flat d l) i f (S w))
  have hi (i) : Integrable (F i) ρ :=
    (test_int hs hg (walk_le (flat_prob hd l) hf.1 i)).const_mul _
  have hh : Summable fun i => ∫ w, ‖F i w‖ ∂ρ := by
    refine Summable.of_norm_bounded (po_summable T) fun i => ?_
    have hb : ∀ᵐ w ∂ρ, ‖‖F i w‖‖ ≤ po T i := by
      refine ae_of_all _ fun w => ?_
      rw [norm_norm,Real.norm_eq_abs]
      unfold F
      rw [abs_mul,abs_of_nonneg (po_nonneg hT i)]
      exact mul_le_of_le_one_right (po_nonneg hT i)
        (test_mul (S:=S) hg (walk_le (flat_prob hd l) hf.1 i) w)
    simpa using norm_integral_le_of_norm_le_const hb
  trans ∫ w, ∑' i, F i w ∂ρ
  · unfold weigh
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only [F]
    rw [h1,← tsum_mul_left]
    exact tsum_congr fun i => mul_left_comm _ _ _
  rw [← integral_tsum_of_summable_integral_norm hi hh]
  exact tsum_congr fun i => integral_const_mul _ _

end
end Hide801
