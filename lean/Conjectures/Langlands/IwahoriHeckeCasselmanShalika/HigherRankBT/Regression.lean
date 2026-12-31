
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Fields
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Panels


namespace LanglandsGroups.HigherRankBT.Regression
open Weyl IsLocalRing
noncomputable section

variable {n : ℕ} {R : Type*} [CommRing R] {π : R}
  (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F] (hp : Irreducible π)

/-- Count actual cosets by projecting the double coset in GL, independently of
the formula for the length. -/
def count (w : Extended n) : ℕ :=
  Nat.card (QuotientGroup.mk '' DoubleCoset.doubleCoset (mono F hp w)
    (iw π F n hp) (iw π F n hp) : Set (_ ⧸ iw π F n hp))

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem count_local {q : ℕ} [NeZero q] (e : ResidueField R ≃+* ZMod q) (w : Extended n) :
    count F hp w = q ^ length w := by
  have : Finite (ResidueField R) := Finite.of_equiv _ e.toEquiv.symm
  have c : Nat.card (ResidueField R) = q := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod q)
  rw [count,(rules F hp n).card_doubleCoset (panels F hp n),c]

theorem laurent_counts_two :
    count F₂ ht a₂ = 2 ∧ count F₂ ht b₂ = 2 ∧ count F₂ ht (a₂*b₂) = 4 ∧
    count F₂ ht (shift 1) = 1 := by
  obtain ⟨a,b,c⟩ := lengths_two
  simp [count_local F₂ ht PowerSeries.residueFieldOfPowerSeries, a,b,c,shift_zero]

theorem laurent_counts_three :
    count F₂ ht a₃ = 2 ∧ count F₂ ht b₃ = 2 ∧ count F₂ ht c₃ = 2 ∧
    count F₂ ht (a₃*b₃*c₃) = 8 ∧ count F₂ ht (shift 2) = 1 := by
  obtain ⟨a,b,c,d⟩ := lengths_three
  simp [count_local F₂ ht PowerSeries.residueFieldOfPowerSeries, a,b,c,d,shift_zero]

theorem padic_counts_two :
    count ℚ_[3] h₃ a₂ = 3 ∧ count ℚ_[3] h₃ b₂ = 3 ∧ count ℚ_[3] h₃ (a₂*b₂) = 9 ∧
    count ℚ_[3] h₃ (shift 1) = 1 := by
  obtain ⟨a,b,c⟩ := lengths_two
  simp [count_local ℚ_[3] h₃ PadicInt.residueField, a,b,c,shift_zero]

theorem padic_counts_three :
    count ℚ_[3] h₃ a₃ = 3 ∧ count ℚ_[3] h₃ b₃ = 3 ∧ count ℚ_[3] h₃ c₃ = 3 ∧
    count ℚ_[3] h₃ (a₃*b₃*c₃) = 27 ∧ count ℚ_[3] h₃ (shift 2) = 1 := by
  obtain ⟨a,b,c,d⟩ := lengths_three
  simp [count_local ℚ_[3] h₃ PadicInt.residueField, a,b,c,d,shift_zero]

end
end LanglandsGroups.HigherRankBT.Regression
