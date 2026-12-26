import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries56 : List (ℕ × ℕ × ℕ) := [(0x800040000000200000000000,155520,543), (0x800080000000200000000000,155520,383), (0x800020000008000000000000,259200,875), (0x400000000000200000000000008000000000000,311040,807)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test56 : entries56.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
