import FixedTape1positive
import ScaledBinding
import CappedFormula
open ScaledGrid GoldbachEnergy
namespace FixedTape1positive
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem formula : expression tape.fetch 236 = capFormula 1 false false := by decide +kernel
#print axioms formula
end FixedTape1positive
