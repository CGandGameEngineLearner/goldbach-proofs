import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg

section

noncomputable section
namespace Arithmetic.WittVectorMethod.Core
open Arithmetic

def CardCondition_11 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, IntegerPrimeVanishingCriterion ι κ φ n s k J₀ Q

end Arithmetic.WittVectorMethod.Core
