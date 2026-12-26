import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries44 : List (ℕ × ℕ × ℕ) := [(0x800020000000010000000000,259200,677), (0x400000000000200000000000000010000000000,311040,659), (0x400000010000000000000000000010000000000,311040,952), (0x4000000000000000000000000000000300000000000,233280,851)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test44 : entries44.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
