import Conjectures.TriangleLogSaving.Pa03.Matrix
namespace PA3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
theorem rows182 : (List.range 4).all (checked 182) = true := by decide +kernel
end PA3
