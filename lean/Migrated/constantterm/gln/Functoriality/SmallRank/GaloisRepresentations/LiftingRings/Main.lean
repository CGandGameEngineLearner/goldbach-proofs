-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.MultisetTilings
import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.AutomorphicTheorems
import Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.EigenformCharacter
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.CyclicDivisionAlgebra

namespace TameTaylorWilesSystems.M
theorem primeRankTameTypeExistence₃ (hup : UnitaryBaseChange.UnitaryBaseChangeAscent) (hdn : UnitaryBaseChange.UnitaryBaseChangeDescent) (hJL : SimpleTraceFormula.LocalJacquetLanglandsTransfer) (hab : BaseChangeAndInduction.DepthZeroTypeSupercuspidal) (hc : BaseChangeAndInduction.B3c) (hG : PolarisedDeformation.GaloisRepresentationAtSplitPlace) (hC : PolarisedDeformation.ClozelAlgebraicConjugates) (hA : PolarisedDeformation.K.At) (hLo : PolarisedDeformation.K.Lo) :
    PolarisedDeformation.PrimeRankTameTypeExistence := TameTaylorWilesSystems.primeRankTameTypeExistence₂ hup hdn hJL hab hc hG hC hA hLo
theorem exB : UnitaryBaseChange.ExB := TameTaylorWilesSystems.exB
end TameTaylorWilesSystems.M
