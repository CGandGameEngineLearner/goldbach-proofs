-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.GeneralLinearBounds
import Functoriality.SmallRank.Statements.SymplecticTransfer.FlatSectionStatements
namespace SymplecticTransfer
theorem tMat : SymplecticTransfer.MatrixObligation := fun _ _ _ _ _ _ _ hn hc hψ _ _ =>
  ⟨fun 𝒲 => ⟨LB.stMatG 𝒲 hc hψ, LB.whittakerBoundSp_of_ne_one 𝒲 hc hψ⟩, fun _ => ⟨LB.stMatGL hc hψ, LB.whittakerBoundGL_of_ne_one hn hc hψ⟩⟩
end SymplecticTransfer
