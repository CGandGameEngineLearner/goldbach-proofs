import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries0 : List (ℕ × ℕ × ℕ) := [(0x400000000000000000000000000000000000280,207360,680), (0x10000000480,120960,105), (0x8000000000480,120960,166), (0x20000000000000000480,120960,109)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test0 : entries0.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
