import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries52 : List (ℕ × ℕ × ℕ) := [(0x400000000010000000000000000100000000000,207360,870), (0x200000000002000200000000000,311040,56), (0x10000000000000002000200000000000,311040,176), (0x800000080000200000000000,155520,455)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test52 : entries52.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
