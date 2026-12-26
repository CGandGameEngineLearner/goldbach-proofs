import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries48 : List (ℕ × ℕ × ℕ) := [(0x4000000000000000000000000080000100000000000,233280,1064), (0x4000000000000000000000040000000100000000000,233280,1206), (0x4000000000000000000000080000000100000000000,233280,744), (0x400000000000001000000000000100000000000,207360,746)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test48 : entries48.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
