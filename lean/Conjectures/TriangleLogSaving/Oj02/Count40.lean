import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
def entries40 : List (ℕ × ℕ × ℕ) := [(0x400000000000000000080000000008000000000,155520,333), (0x4000000000000000001000000000000008000000000,259200,806), (0x4000000000000010000000000000000008000000000,259200,851), (0x800000000008010000000000,259200,746)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem test40 : entries40.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true := by decide +kernel
end OJ.Alg
