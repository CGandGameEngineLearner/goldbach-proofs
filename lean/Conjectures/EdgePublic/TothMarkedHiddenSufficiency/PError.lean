import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PDist
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup0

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




variable {root : Fin r → X d l} {σ τ : Perm (X d l)} {s : ℕ} {u v : Fin m → Fin r}

lemma p_event_iff (ht : ∀ i n, n ≤ s → d0 σ (root i) n = d0 τ (root i) n) :
    event root s u v σ ↔ event root s u v τ := by
  have hi (i : Fin r) : gap root σ i ≤ s ↔ gap root τ i ≤ s :=
    ⟨fun h => (gap_agree i (fun n hn => (ht i n hn).symm) h).trans_le h,
      fun h => (gap_agree i (ht i) h).trans_le h⟩
  have hh : J root s σ = J root s τ := by
    funext i j
    unfold J ends
    simp only [hi]
    by_cases hj : gap root τ i ≤ s
    · rw [gap_agree i (ht i) hj, ht i _ hj]
      congr 1
    · simp [hj]
  unfold event
  simp only [hh, ← not_le, hi]

lemma PClose.diff {D ε L : ℝ} (hc : PClose root σ τ D) (hD : 0 ≤ D)
    (he : event root s u v σ ↔ event root s u v τ)
    (γ : Perm (Fin m)) {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
    (I : ℝ) (hε : 0 ≤ ε) (hL : 0 ≤ L) (hmod : ModTest f ε L) :
    |err root s u v γ f I σ - err root s u v γ f I τ| ≤ ε + L * D := by
  unfold err
  simp only [he,hc.ends_eq]
  split
  · rw [sub_sub_sub_cancel_right]
    split
    · exact hmod _ _ _ _ (fun i => gap_mem root σ (u i)) (fun i => gap_mem root τ (u i))
        (residual_mem _ _) (residual_mem _ _) D hD (fun i => hc.gaps _) hc.res
    · simpa using add_nonneg hε (mul_nonneg hL hD)
  · simpa using add_nonneg hε (mul_nonneg hL hD)

end
end Mask847
