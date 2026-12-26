import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries16 : List (ℕ × ℕ × ℕ) := [(0x400000000000001000000000000000000000200,207360,804), (0x400000000010000000000000000000000000200,207360,879), (0x200400000400,155520,81), (0x80000000400000400,155520,137)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test16 : entries16.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
