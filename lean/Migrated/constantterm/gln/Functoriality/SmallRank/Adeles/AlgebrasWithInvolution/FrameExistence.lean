-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.Discreteness
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
theorem soft : Soft := fun _ _ _ _ _ _ _ _ _ _ _ A hN =>
  ⟨Sf.topRing, Sf.cont_star, Sf.locallyCompactGroup_finiteAdelicUnits, Sf.locallyCompactGroup_finiteAdelicUnitaryGroup, Sf.locallyProfinite_finAdelicUnits, Sf.locallyProfinite_finAdelicUnitary, Sf.rat_inj,
    fun μ h1 h2 => Sf.unimodular_haar_finAdelicUnits μ h1 h2, fun μ h1 h2 => Sf.unimodular_haar_finAdelicUnitary μ h1 h2,
    fun Q c hQ => Sf.fin_disc hN A Q c hQ⟩

end UnitaryBaseChange
