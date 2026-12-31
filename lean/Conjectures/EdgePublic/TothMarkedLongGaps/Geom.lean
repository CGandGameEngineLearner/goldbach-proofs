import Conjectures.EdgePublic.TothMarkedLongGaps.Gaps
import Conjectures.EdgePublic.TothMarkedLongGaps.ResidualGeom

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset CyclicFourierFejer

variable {d l r m k : ℕ}

theorem geom {root : Fin r → X d l} (hroot : Function.Injective root)
    {a b : Fin m → Fin r} (ha : Function.Injective a) (hb : Function.Injective b)
    {cut : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l} (hT : Function.Injective T)
    (h : Safe root cut σ T) (he : event root cut a b σ) :
    ∃ (start stop : Fin m → Fin k) (hs : Function.Injective start) (ht : Function.Injective stop)
      (hr : Set.range start = Set.range stop),
      ∀ (c : U start → Fin (m+1)) (γ : Perm (Fin m)) (o : BOrd c) (ρ : Perm (Fin (N c))),
      let π := encode start stop hs ht hr c γ o ρ
      let σ' := σ * liftPerm T hT ((segPerm σ T hT)⁻¹ * π)
      let w := fun x : U start => segWeight σ T hT x.val
      let v := fun i => w (tailEq c i).val
      (∀ τ : Perm (Fin m), (∀ i, ends root σ' (a i) (b (τ i))) ↔ γ = τ) ∧
      (∀ i, |(gap root σ' (a i) : ℝ) / V d l - bucket w c i.castSucc| ≤
        2 * Real.sqrt (∑ j : Fin k, (segWeight σ T hT j)^2)) ∧
      (∀ j, |residual root σ' j - bucket w c (Fin.last m) * ranksK (N c) ρ j| ≤
        maxUncut σ T + dev (N c) ρ v) := by
  obtain ⟨start,stop,hs,ht,hr,hmark,hsx,htx⟩ := ports hroot ha hT h he
  refine ⟨start,stop,hs,ht,hr,?_⟩
  intro c γ o ρ π σ' w v
  have H := gaps_aux h he start stop hs ht hr hmark hsx htx c γ o ρ
  exact ⟨match_ends hroot hb γ (fun i => (H i).1),fun i => (H i).2,
    residualGeom hT start stop hs ht hr hmark c γ o ρ⟩

end
end Mark783
