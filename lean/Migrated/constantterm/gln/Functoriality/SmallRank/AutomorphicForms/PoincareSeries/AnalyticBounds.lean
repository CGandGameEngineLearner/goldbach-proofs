-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.RealGroups.HarishChandraXi.UnipotentIntegralBound
import Functoriality.SmallRank.Heights.RationalPoints.BoundedHeightCount
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GammaFactorGrowth
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.KernelNonvanishing
example : SymplecticTransfer.TSm := SymplecticTransfer.tSm
example : SymplecticTransfer.TestWhittakerDecayObligation := SymplecticTransfer.testWhittakerDecay_holds
example : SymplecticTransfer.GammaObligation := SymplecticTransfer.tGam
example : SymplecticTransfer.LocalDataObligation := SymplecticTransfer.tK
example : SymplecticTransfer.TCount := SymplecticTransfer.tCount
