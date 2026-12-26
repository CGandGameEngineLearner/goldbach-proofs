import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries20 : List (ℕ × ℕ × ℕ) := [(0x40000000000400000400,155520,211), (0x80000000000400000400,155520,107), (0x1000000000000010000000400,120960,103), (0x10000000000000000010000000400,120960,146)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test20 : entries20.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
