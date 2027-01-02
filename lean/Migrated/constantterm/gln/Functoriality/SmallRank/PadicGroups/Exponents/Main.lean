-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.PadicGroups.Exponents.GeneralLinear
namespace SymplecticTransfer
theorem t5ExpGL : SymplecticTransfer.T5ExpGL := fun _ _ _ _ _ _ _ _ _ _ _ h5 b _ _ => G2.exponentsGL_of_primitiveLocalInputs h5 b.2.2.1
theorem t5ExpG : SymplecticTransfer.T5ExpG := fun _ _ _ _ _ _ _ _ _ _ _ h5 hm _ _ h => G2.exponentsSp_of_subInduced h5 hm h
end SymplecticTransfer
