import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries32 : List (ℕ × ℕ × ℕ) := [(0x4000000000000000200000000000000000400000000,311040,696), (0x4000000000010000000000000000000000400000000,311040,1146), (0x2000018000000000,259200,159), (0x400000000000000000000000000208000000000,155520,367)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test32 : entries32.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
