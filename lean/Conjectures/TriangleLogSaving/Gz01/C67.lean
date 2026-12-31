import Conjectures.TriangleLogSaving.Gz01.CertBase
import Conjectures.TriangleLogSaving.Gz01.Sp00
import Conjectures.TriangleLogSaving.Gz01.Sp01

namespace Gz01

set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
theorem ok_m2_p15 : ∃ cs, checkShift 2 U128 U128 Ulist false 15 cs = true := ⟨p_ok_m2_p15_0 ++ p_ok_m2_p15_1, rfl⟩

end Gz01
