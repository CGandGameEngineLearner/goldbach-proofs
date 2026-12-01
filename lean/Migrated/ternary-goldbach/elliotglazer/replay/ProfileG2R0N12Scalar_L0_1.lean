import DirectSound
import ProfileG2R0N12Entries
import ProfileTape1positiveFormula
import ProfileTape1touchingFormula
open ScaledGrid GoldbachEnergy
namespace ProfileG2R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem scalar8 : (profilePriceExpr 1 false).real (fun i => val (v8 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked8 184 (by decide +kernel) _ ProfileTape1positive.formula cap8
theorem scalar9 : (profilePriceExpr 1 false).real (fun i => val (v9 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked9 184 (by decide +kernel) _ ProfileTape1positive.formula cap9
theorem scalar10 : (profilePriceExpr 1 false).real (fun i => val (v10 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked10 184 (by decide +kernel) _ ProfileTape1positive.formula cap10
theorem scalar11 : (profilePriceExpr 1 false).real (fun i => val (v11 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked11 184 (by decide +kernel) _ ProfileTape1positive.formula cap11
end ProfileG2R0N12
