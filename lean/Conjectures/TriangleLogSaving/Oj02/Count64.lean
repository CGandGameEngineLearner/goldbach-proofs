import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries64 : List (ℕ × ℕ × ℕ) := [(0x10000000000040002000000000000000,311040,452), (0x200000080002000000000000000,311040,88), (0x10000000000080002000000000000000,311040,222), (0x800040080000000000000000,155520,665)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test64 : entries64.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
