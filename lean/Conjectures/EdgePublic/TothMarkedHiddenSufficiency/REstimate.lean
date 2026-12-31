import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RBase
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup8
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup3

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


theorem rest_of_data {m : ℕ}
    {W : Type} [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
    {q : W → Fin (m+1) → ℝ} (hq : Measurable q)
    (hs : ∀ w, (∀ i, 0 ≤ q w i) ∧ ∑ i, q w i = 1)
    (hM : ∀ k : Fin (m+1) → ℕ, (∫ w, ∏ i, (q w i)^(k i) ∂κ) =
      (m.factorial:ℝ)*(∏ i, ((k i).factorial:ℝ))/((m+∑ i, k i).factorial:ℝ))
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {S P : Θ → ℕ → ℝ} (hU : Measurable S) (hP : Measurable P)
    (hu : ∀ θ i, 0 < S θ i ∧ S θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, S θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = S θ (e i) * ∏ j ∈ Finset.range (e i), (1-S θ j))
    {η : ℝ} (hη : 0 ≤ η) (ht : η ≤ 1)
    {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
    (hf : Continuous (Function.uncurry f)) (hb : ∀ x y, |f x y| ≤ 1)
    : REst m η f ((∫ r, ∫ θ, f (fun i => η*q r i.castSucc)
          (fun j => η*q r (Fin.last m)*P θ j) ∂ν ∂κ) / (m.factorial:ℝ)) := by
  intro ε hε
  obtain ⟨L,hL,hm⟩ := exists_mod f hf hb hε
  refine ⟨L,hL,?_⟩
  intro d l r k root hroot a b ha hb' s σ T hT h he τ
  exact safe_unif hq hs hM hU hP hu hlaw hp hη ht hf hb hε.le hL hm hroot ha hb' hT h he τ

end
end Mask847
