module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.SpectralRepresentation
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.RealIsFiniteMeasure
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.MemOfPred
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.Closed

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime]
theorem constCountableGe {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (e : ∀ l : ℝ≥0, 0 < l → (BoundedWeight.const (p := p) l).measureLogbPrime m = (BoundedWeight.const (p := p) l).measureLogbPrime m') : m = m' :=
  IsFiniteMeasureLogbTheory.constCountableGe h h' e
theorem countableGe (m : Measure ℝ) [IsFiniteMeasure m] : {l : ℝ≥0 | ¬LogbPrimePrimeCondition p m l}.Countable :=
  IsFiniteMeasureLogbTheory.countableGe m
theorem tendstoConst (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {l : ℝ≥0}
    (hl : LogbPrimePrimeCondition p m l) (γ : BoundedWeight (p := p)) :
    Tendsto (fun ε : ℝ≥0 => (((BoundedWeight.const l).add (γ.smul ε)).measureLogbPrime m + ((BoundedWeight.const l).logbPrime (γ.smul ε)).measureLogbPrime m -
      2 * (BoundedWeight.const (p := p) l).measureLogbPrime m) / ε) (𝓝[>] 0) (𝓝 0) :=
  IsFiniteMeasureLogbTheory.tendstoConst m h hl γ
theorem smulNeg (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (R : BoundedWeight (p := p) → BoundedWeight (p := p) → Prop)
    (congr : ∀ γ γ' δ δ', (∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) → R γ γ' → R δ δ')
    (add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ'))
    (smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)) (neg : ∀ γ γ', R γ γ' → R γ' γ)
    (pos : ∀ γ γ', R γ γ' → R (γ.logbPrime γ') (.const 0))
    (lim : ∀ γ γ', (∀ ε > 0, ∃ δ δ', R δ δ' ∧
      ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε) → R γ γ')
    (one : R (.const 1) (.const 0))
    (star : ∀ l, 0 < l → R ((BoundedWeight.const l).logbPrimeSmul.add (BoundedWeight.const l).smulLogbPrime) (.const 0)) (γ γ') : R γ γ' :=
  lim γ γ' fun _ hε => IsFiniteMeasureLogbTheory.ClosedImpl.genEqAeval ⟨add, smul, neg, pos, one, star⟩ h γ γ' hε

end ArithmeticProofFramework.ResidueGeometry
