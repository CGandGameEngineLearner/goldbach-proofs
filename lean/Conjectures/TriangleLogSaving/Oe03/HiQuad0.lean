import Conjectures.TriangleLogSaving.Oe03.HiQData

namespace O3.Hi
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
theorem four_at0 : fourBlock 0 4 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
theorem four_at4 : fourBlock 4 5 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
theorem four_at9 : fourBlock 9 7 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
theorem four_at16 : fourBlock 16 11 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
theorem four_at27 : fourBlock 27 2 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
theorem four_at29 : fourBlock 29 2 = true := by decide +kernel
end O3.Hi
