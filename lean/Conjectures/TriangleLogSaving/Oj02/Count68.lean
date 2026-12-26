import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries68 : List (ℕ × ℕ × ℕ) := [(0x800080080000000000000000,155520,436), (0x400000000000200000020000000000000000000,311040,790), (0x400000010000000000020000000000000000000,311040,1193), (0x8000c0000000000000000000,155520,516)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test68 : entries68.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
