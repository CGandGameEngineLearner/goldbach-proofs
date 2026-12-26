import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries60 : List (ℕ × ℕ × ℕ) := [(0x400000010000000000000000008000000000000,311040,1102), (0x200000000082000000000000000,311040,68), (0x10000000000000082000000000000000,311040,215), (0x200000040002000000000000000,311040,88)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test60 : entries60.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
