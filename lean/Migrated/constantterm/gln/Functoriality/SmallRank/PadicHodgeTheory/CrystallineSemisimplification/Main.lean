-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.Statements.UnitaryShimura.TowerCohomology
import Functoriality.SmallRank.PadicHodgeTheory.CrystallineSemisimplification.BrauerNesbitt

namespace UnitarySimilitudeShimura

theorem crystallineSemisimplificationTwist_holds : CrystallineSemisimplificationTwist := fun _ _ _ _ _ _ _ _ hr hr' hc =>
  ⟨fun hs ht => Cr.partI hr hr' hc hs ht, fun χ m hm h hu => Cr.partII hr' hc χ m hm h hu⟩

end UnitarySimilitudeShimura
