import New.Congruences.FirstOrder.RitterWeissFundamentalCocycles
import New.Congruences.FirstOrder.RitterWeissFundamentalClasses

/-! # Cohomology on the normalized local fundamental class of the canonical square -/

noncomputable section
namespace New.OddPart.RitterWeiss.Tate
open NumberField
open scoped DiscreteCoefficients Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K]

/-- The global idèle-class representative is the one chosen by the receiver. -/
theorem formationGlobalCocycle_eq_receiver :
    formationGlobalCocycle (New.globalFundamentalClass F K) = globalFundamentalCocycle F K := by
  rfl

/-- At both finite and infinite places the two chosen cochains agree pointwise. -/
theorem formationLocalCocycle_eq_receiver (w : RWPlace K) :
    formationLocalCocycle (F := F) w = localFundamentalCocycle F w := by
  cases w <;> rfl

/-- Restriction to any subgroup of a marked stabilizer preserves vanishing
in both degrees on the chosen representative used by the canonical square. -/
theorem formationLocal_vanishing {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] (w : RWPlace K) [Fintype (MulAction.stabilizer (K ≃ₐ[F] K) w)]
    (Q : Subgroup (MulAction.stabilizer (K ≃ₐ[F] K) w)) :
    let V := Representation.asModule ((action (formationLocalCocycle (F := F) w)).comp Q.subtype)
    New.Selmer.H1Vanishes ℤ Q V ∧ New.Selmer.H2Vanishes ℤ Q V := by
  rw [formationLocalCocycle_eq_receiver]
  exact ⟨h1_localTateAction_eq_zero F w Q, h2_localTateAction_eq_zero F w Q⟩

end New.OddPart.RitterWeiss.Tate
