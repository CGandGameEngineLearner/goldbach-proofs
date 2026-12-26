import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries24 : List (ℕ × ℕ × ℕ) := [(0x200000000000000100000000400,0,0), (0x10000000000000000000100000000400,0,0), (0x1000000000008000000000400,120960,164), (0x10000000000000008000000000400,120960,226)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test24 : entries24.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
