import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries72 : List (ℕ × ℕ × ℕ) := [(0x10001800000000000000000000000,207360,531), (0x10000200800000000000000000000000,0,0)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test72 : entries72.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
