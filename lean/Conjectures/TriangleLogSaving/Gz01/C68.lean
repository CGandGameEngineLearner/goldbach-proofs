import Conjectures.TriangleLogSaving.Gz01.CertBase
import Conjectures.TriangleLogSaving.Gz01.Sp02
import Conjectures.TriangleLogSaving.Gz01.Sp03

namespace Gz01

set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
theorem ok_m1_p6 : ∃ cs, checkShift 1 B128 I128 Blist false 6 cs = true := ⟨p_ok_m1_p6_0 ++ p_ok_m1_p6_1, rfl⟩

end Gz01
