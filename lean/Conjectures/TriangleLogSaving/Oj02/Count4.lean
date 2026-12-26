import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries4 : List (ℕ × ℕ × ℕ) := [(0x4000000000000000000000000000000008000000080,259200,667), (0x400000000000000000000000000100000000080,207360,671), (0x1800000000000000000000080,207360,409), (0x10000800000000000000000000080,207360,407)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test4 : entries4.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
