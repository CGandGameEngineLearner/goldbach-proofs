import ProfileTape4positive
import ScaledBinding
import ProfileFormula
open ScaledGrid GoldbachEnergy
namespace ProfileTape4positive
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem formula : expression tape.fetch 286 = profilePriceExpr 4 false := by decide +kernel
#print axioms formula
end ProfileTape4positive
