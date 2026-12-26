import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries8 : List (ℕ × ℕ × ℕ) := [(0x200000000000000000000000600,0,0), (0x10000000000000000000000000000600,0,0), (0x2000000400000200,311040,106), (0x800000000000100000000200,0,0)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test8 : entries8.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
