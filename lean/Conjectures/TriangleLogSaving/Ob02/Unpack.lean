import Conjectures.TriangleLogSaving.Ob02.RankCheck
namespace OBTwo
open OBPack
def unpack : ℕ → ℕ → Sparse
 | 0, _ => []
 | m+1, v => (v % 256, (↑(v/256 % 65536) : ℤ)-32768) :: unpack m (v/16777216)
end OBTwo
