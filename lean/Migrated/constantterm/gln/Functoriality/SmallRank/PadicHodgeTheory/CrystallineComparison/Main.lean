-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.TopClass
import Functoriality.SmallRank.PadicHodgeTheory.PrimitiveComparison.Main
import Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.Main

namespace PerfectRingCohomology
theorem cris : T.Cris := Z.cris_of_pc3 fun p _ => pc3 p (almostFiniteness_holds p)
theorem cris' (l : ℕ) [Fact l.Prime] (W : UnitarySimilitudeShimura.Coh l) (h : UnitarySimilitudeShimura.WeilCoh W) (h' : EtIn W) : W.Cris :=
  cris l W h h'
theorem dimAll : T.DimTan ∧ T.DimTanGe ∧ T.DimLe ∧ T.DimEq ∧ T.BoxCrystallineQuotientExists ∧ T.Disj ∧ T.BoxEta :=
  ⟨dimTan, dimTanGe, dimLe, dimEq, boxCrystallineQuotientExists_holds, disj, boxEta⟩
end PerfectRingCohomology
