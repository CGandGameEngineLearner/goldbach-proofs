import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.Spec
import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.Part
import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.WalkContract

namespace HC10
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory Filter Topology Air495

def FinishGoal : Prop :=
  ∀ {d b : ℕ} {β lam v : ℝ} {w : ℝ → ℝ} {f : Air495.Y → ℝ}
    {m : ℕ → ℕ} {a : Fin b → ℝ},
    3 ≤ d → 0 < β → 0 < v → (∀ x, 0 ≤ w x) →
    IntegrableOn w (Set.Icc (0:ℝ) 2) → WalkFacts d β lam v w f →
    ∀ (q : ∀ l, E d l × ℝ → Fin (m l)) (c : ∀ l, Fin (m l) → Fin b),
    (∀ l, Measurable (q l)) →
    let D := fun l => vol d l β
    let size := fun l => mass (mark d l β) (D l) (q l)
    let μ := fun l => cells (mark d l β) (D l) (q l)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ i, size l i < ε) →
    (∀ i, Tendsto (fun l => (∑ j, if c l j = i then size l j else 0) / D l)
      atTop (𝓝 (a i))) →
    Tendsto (fun l => rms (μ l) (liftF f)) atTop (𝓝 v) ∧
      Sp.done c (fun l => share (μ l) (liftF f)) D w a lam

end HC10
