import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.Testing
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RBase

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
-- open Hide801 Mark783, namespace Mask847
def MixClaim (d : ℕ) (β η : ℝ) : Prop :=
  ∀ {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {r m : ℕ} {root : ∀ l, Fin r → X d l} {cut : ℕ → ℕ}
    {a b : Fin m → Fin r} {τ : Perm (Fin m)} {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
    {I : ℝ} {S : ∀ l, W → Perm (X d l)} {g : ℕ → W → ℝ}
    {D : ∀ l, E d l → ℝ} {v δ : ℕ → ℝ},
    Function.Injective a → Function.Injective b →
    (∀ᶠ l in atTop, Function.Injective (root l)) →
    Tendsto cut atTop atTop → Tendsto (fun l => (cut l:ℝ)/V d l) atTop (𝓝 0) →
    Continuous (Function.uncurry f) → (∀ x y, |f x y| ≤ 1) → |I| ≤ 1 → REst m η f I →
    (∀ l, Law β ρ (S l)) → (∀ l, TestBound (g l)) →
    Tendsto v atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ l i, 0 ≤ D l i ∧ D l i ≤ v l) → (∀ l, ∑ i, D l i = 1) →
    (∀ l, Shift ρ (S l) (g l) (D l) (δ l)) →
    Tendsto (fun l => weigh ρ (S l) (g l) (err (root l) (cut l) a b τ f I)) atTop (𝓝 0)

end
end Mask847
