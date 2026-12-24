import Conjectures.TriangleLogSaving.Nx06.Inv

namespace XFour
open Finset
def u (i : ℕ) : ℤ := adj 171 i + 17*adj 172 i + 169*adj 173 i + 1729*adj 174 i
def v (i : ℕ) : ℤ := 13*adj 171 i + 257*adj 172 i + 827*adj 173 i + 11*adj 174 i
def minor (i j : ℕ) : ℤ := u i * v j - u j * v i

set_option maxRecDepth 32768 in
set_option maxHeartbeats 35000000 in
lemma full : ∀ i ∈ I, u i ≠ 0 := by decide +kernel
end XFour
