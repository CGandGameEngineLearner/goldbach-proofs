import DirectSound
import DirectS16R0N4Entries
import FixedTape1positiveFormula
open ScaledGrid GoldbachEnergy
namespace DirectS16R0N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar0 : (capFormula 1 false false).real (fun i => val (v0 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked0 236 (by decide +kernel) _ FixedTape1positive.formula cap0
theorem scalar1 : (capFormula 1 false false).real (fun i => val (v1 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked1 236 (by decide +kernel) _ FixedTape1positive.formula cap1
theorem scalar2 : (capFormula 1 false false).real (fun i => val (v2 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked2 236 (by decide +kernel) _ FixedTape1positive.formula cap2
theorem scalar3 : (capFormula 1 false false).real (fun i => val (v3 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked3 236 (by decide +kernel) _ FixedTape1positive.formula cap3
#print axioms scalar0
end DirectS16R0N4
