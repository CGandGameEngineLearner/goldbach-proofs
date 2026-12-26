import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries36 : List (ℕ × ℕ × ℕ) := [(0x2008008000000000,259200,244), (0x20002000008000000000,259200,177), (0x400000000000000000000080000008000000000,155520,431), (0x400000000000000000040000000008000000000,155520,407)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test36 : entries36.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
