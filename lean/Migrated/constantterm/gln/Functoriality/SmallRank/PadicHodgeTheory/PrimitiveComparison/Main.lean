-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.PadicHodgeTheory.PrimitiveComparison.ReductionModP
import Functoriality.SmallRank.PadicHodgeTheory.PrimitiveComparison.SemilinearAction
import Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.TotalComplexes
import Functoriality.SmallRank.PadicHodgeTheory.PrimitiveComparison.BaseCase

namespace PerfectRingCohomology
variable (p : ℕ) [Fact p.Prime]
theorem Q.acts : Q.Acts p := fun ι _ f =>
  ⟨fun g i _ _ h x => CohomologyGaloisAction.act_r ι f g i h x, CohomologyGaloisAction.act_smul ι f, CohomologyGaloisAction.act_mul ι f, CohomologyGaloisAction.act_one ι f,
    Q.u_act ι f, Q.amaxCohomology_act_smul ι f⟩
theorem pc3 (h : T.CohomologyAlmostFiniteness p) : T.ComparisonDataExists p := Q.primitiveComparison_of_modP p h (Q.primitiveComparisonModP_holds p) (Q.acts p)
end PerfectRingCohomology
