import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SChoose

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
lemma cover_limit {β : ℝ} {W : Type} [MeasurableSpace W] {ρ : Measure W}
    [IsProbabilityMeasure ρ] {S A P : ∀ l, W → Perm (X d l)} {g : ℕ → W → ℝ}
    {u : ∀ l, Fin r → X d l} (F : ∀ l, (Fin r → X d l) → Perm (X d l) → ℝ)
    (hs : ∀ l, Law β ρ (S l)) (ha : ∀ l, Law β ρ (A l)) (hg : ∀ l, TestBound (g l))
    (he : ∀ l w, S l w = P l w * A l w * (P l w)⁻¹)
    (hm : ∀ l (F : Perm (X d l) → ℝ), Measurable (fun w => F (P l w)))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ l, ∃ T : Finset (Fin r → X d l),
      T.card ≤ L ∧ ρ.real {w | P l w ∘ u l ∉ T} ≤ ε)
    (hF : ∀ l v σ, |F l v σ| ≤ 2)
    (hc : ∀ l (π σ : Perm (X d l)), F l (π ∘ u l) (π * σ * π⁻¹) = F l (u l) σ)
    (hu : ∀ᶠ l in atTop, Function.Injective (u l))
    (hv : ∀ v : ∀ l, Fin r → X d l, (∀ᶠ l in atTop, Function.Injective (v l)) →
      Tendsto (fun l => weigh ρ (S l) (mark (u l) (v l) (P l) (g l)) (F l (v l))) atTop (𝓝 0)) :
    Tendsto (fun l => weigh ρ (A l) (g l) (F l (u l))) atTop (𝓝 0) := by
  choose v hvi hb using fun l => choose_best (u l) (S l) (P l) (g l) ρ (F l)
  have hl := hv v (hu.mono fun l h => hvi l h)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨L,hL⟩ := ht (ε/4) (by positivity)
  have hz := hl.abs.const_mul (L:ℝ)
  rw [abs_zero,mul_zero] at hz
  filter_upwards [hz.eventually (gt_mem_nhds (half_pos hε))] with l heps
  rw [Real.dist_eq,sub_zero]
  obtain ⟨T,hT,hT'⟩ := hL l
  refine lt_of_le_of_lt (weigh_cover (F:=F l) (hs l) (ha l) (hg l) (he l) (hm l)
    (u l) T (hF l) (hc l)) ?_
  have hl' := (sum_le_sum (s:=T) (fun i _ => hb l i))
  rw [sum_const,nsmul_eq_mul] at hl'
  have hl'' := hl'.trans_lt ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT)
    (abs_nonneg _)).trans_lt heps)
  linarith only [hT',hl'']

end
end Mask847
