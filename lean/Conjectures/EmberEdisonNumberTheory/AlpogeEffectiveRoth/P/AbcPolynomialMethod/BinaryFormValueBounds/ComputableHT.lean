import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.LinearIndependentIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.AbcStatementComputableRelativeAbc

section

namespace Arithmetic
open modularFormCard

def lamIdentityBlockSize (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (d t : ℕ) : ℕ := powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) (memSupportIffCoeffSum (lamIdentity s d t)) (kf (lamIdentity s d t))

def CardCondition_5 (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → IntegerPrimeVanishingCriterion ι κ φ n s k (B k) (B k)
def MvPolynomialMonicCondition (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) : Prop := ∀ l, IsDomainIsUnitCondition s l (memSupportIffCoeffSum l) (kf l)

theorem IntegerPrimeVanishingCriterion.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : IntegerPrimeVanishingCriterion ι κ φ n s k J₀ Q) (hJImpl : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : IntegerPrimeVanishingCriterion ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 h6Impl
  have castNonnegDivNonneg : ∀ {f : MvPolynomial ι ℤ}, CharZeroCondition k Q₁ J f → CharZeroCondition k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (valueNonneg_15 _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 hJImpl).trans h1) h2 (fun i => ⟨castNonnegDivNonneg (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨castNonnegDivNonneg ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 h6Impl

end Arithmetic
