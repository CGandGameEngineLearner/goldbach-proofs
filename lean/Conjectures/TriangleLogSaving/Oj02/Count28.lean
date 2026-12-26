import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries28 : List (ℕ × ℕ × ℕ) := [(0x4000000000000000000000000002000000000000400,777600,697), (0x1000020000000000000000400,120960,107), (0x10000000020000000000000000400,120960,154), (0x2000100400000000,311040,142)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test28 : entries28.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
