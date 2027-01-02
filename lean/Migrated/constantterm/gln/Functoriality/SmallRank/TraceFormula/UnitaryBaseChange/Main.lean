-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.Assembly.UnitaryBaseChange.DefiniteUnitaryGroups
import Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.SmoothExtensions
namespace UnitaryBaseChange
theorem uLift (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) (ms : RankinSelbergTheory.ArchimedeanComponentProperty) (h2 : RankinSelbergTheory.H2) : ULiftK := ulift_of smo gl ms h2 globalUnitary_holds
theorem main (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) (ms : RankinSelbergTheory.ArchimedeanComponentProperty) (h2 : RankinSelbergTheory.H2) : UnitaryBaseChangeAscent ∧ UnitaryBaseChangeDescent ∧ Mult1U ∧ ClozelU ∧ ULiftK :=
  ⟨definiteUnitary_ascent smo gl ms h2, definiteUnitary_descent smo gl ms h2, mult1U smo gl ms h2, clozel smo gl ms h2, uLift smo gl ms h2⟩
end UnitaryBaseChange
