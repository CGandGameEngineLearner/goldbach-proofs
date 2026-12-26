import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries12 : List (ℕ × ℕ × ℕ) := [(0x4000000000000000000000000000000200000000200,233280,820), (0x4000000000000000000000000080000000000000200,233280,1113), (0x4000000000000000000000040000000000000000200,233280,1183), (0x4000000000000000000000080000000000000000200,233280,737)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test12 : entries12.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
