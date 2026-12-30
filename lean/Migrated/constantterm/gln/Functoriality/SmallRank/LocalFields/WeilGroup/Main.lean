-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.LocalFields.WeilGroup.DecompositionGroupRepresentations
namespace WeilDeligneTheory
theorem mainW : T.Weil ∧ GaloisComparison.Kummer ∧ T.GrothendieckMonodromyTheorem ∧ (∀ m, 0 < m → T.SteinbergProperties m) ∧ (∀ m, T.Tame' m) ∧
    (∀ m, 0 < m → T.ChrFin m) ∧ ∀ m, AutomorphyLiftingStatement.IndLift m :=
  ⟨weil, kummer, groth, spFacts, tame', fun _ => chrFin, indLift⟩
end WeilDeligneTheory
