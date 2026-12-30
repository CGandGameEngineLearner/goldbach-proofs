-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HasseNorm
import Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneTheorems
import Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main
namespace ClassFieldsTheory
theorem reciprocity_main_statements : WeilDeligneTheory.WeilDeligneInputs :=
  ⟨classFieldTheory_of_reciprocity.lr, classFieldTheory_of_reciprocity.le, classFieldTheory_of_reciprocity.gr, classFieldTheory_of_reciprocity.ge, chebotarev_holds₂, deligne41, deligne511, locAlg classFieldTheory_of_reciprocity⟩
theorem main : WeilDeligneTheory.WeilDeligneInputs ∧ DefiniteUnitaryGroup.HasseNorm := ⟨reciprocity_main_statements, hasseNorm⟩
end ClassFieldsTheory
