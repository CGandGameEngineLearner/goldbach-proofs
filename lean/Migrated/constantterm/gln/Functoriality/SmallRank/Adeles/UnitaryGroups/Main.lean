-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.Adeles.UnitaryGroups.SiegelSets
import Functoriality.SmallRank.Adeles.UnitaryGroups.UnimodularityFromLattice
import Functoriality.SmallRank.Adeles.UnitaryGroups.RapidDecay
import Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.ConditionalContinuation
import Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.HeckeOperators
import Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.MaximalCompactSubgroups
import Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.ConjugateDualRepresentation
namespace UnitaryWhittaker
theorem tMeas' : UnitaryMeasureAll := tMeas tSieg
theorem unitaryAuxiliaryBoundAll_holds : UnitaryAuxiliaryBoundAll := tD4 iwasawaDecompositionAll_holds tSieg tHt tMeas'
theorem tDec' : TDec := tDec iwasawaDecompositionAll_holds tSieg tHt tMeas' unitaryAuxiliaryBoundAll_holds
theorem base : Base := ⟨iwasawaDecompositionAll_holds, tSieg, tHt, tMeas', unitaryAuxiliaryBoundAll_holds, tDec'⟩
end UnitaryWhittaker
