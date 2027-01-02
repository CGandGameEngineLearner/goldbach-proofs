-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.SemisimpleRanks
import Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.PrimitiveElements

namespace TameTaylorWilesSystems.TameRingJordanTypes
theorem chiRk : ChiRk := fun K _ a s n c σ hc hχ hσ I => TameTaylorWilesSystems.Tc.chiRk K a s n c σ hc hχ hσ I
theorem galoisStableZariskiDensity₂ : GaloisStableZariskiDensity := fun _ _ E R Z _ hZ c hc => TameTaylorWilesSystems.Tc.vanishes_on_closure_of_galoisStable E R Z hZ c hc
end TameTaylorWilesSystems.TameRingJordanTypes
