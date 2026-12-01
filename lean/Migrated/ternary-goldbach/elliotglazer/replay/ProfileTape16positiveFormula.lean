import ProfileTape16positive
import ScaledBinding
import ProfileFormula
open ScaledGrid GoldbachEnergy
namespace ProfileTape16positive
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem formula : expression tape.fetch 656 = profilePriceExpr 16 false := by decide +kernel
#print axioms formula
end ProfileTape16positive
