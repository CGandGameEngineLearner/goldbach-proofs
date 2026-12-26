import Conjectures.TriangleLogSaving.Oy01.Grid
namespace OY1.SafeQuads
open F Finset
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
lemma checked2 : ∀ S ∈ blocks (nodes 2),
    ∃ u ∈ S, ∃ v ∈ S,
      (u.1 = F.code 2 ∨ u.1 = F.code 127 ∨ u.2 = 25) ∧
      (v.1 = F.code 11 ∨ v.1 = F.code 146 ∨ v.2 = 23) ∧
      codes S = ({word 2 0,word 2 1,u.1,v.1} : Finset ℕ) := by decide +kernel
end OY1.SafeQuads
