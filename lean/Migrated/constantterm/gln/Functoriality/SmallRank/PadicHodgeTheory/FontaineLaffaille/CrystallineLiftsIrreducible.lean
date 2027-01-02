-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.FamilyOfLifts
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLattices

namespace TameTaylorWilesSystems
theorem fLirr : T.FontaineLaffailleIrreducible := FontaineLaffailleLifts.fLirr_of fun p _ => fLess' p
end TameTaylorWilesSystems
