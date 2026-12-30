-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.Adeles.UnitaryGroups.Main
import Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.BruhatDecomposition
namespace UnitaryWhittaker
theorem stEis (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (n : ℕ) (hu : UnitaryLift.Unr E) (hn : 1 ≤ n) : StEis E n :=
  tEis tH tAdmL tBasic tHecke tBruhat tLevi' base E n hu hn
end UnitaryWhittaker
