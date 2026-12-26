import Conjectures.TriangleLogSaving.Ou01.Relations

namespace PairErasure
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem minors : ∀ i ∈ I, i ∉ fam → ∀ j ∈ I, i ≠ j →
    ∃ b ∈ checks, z (pivot i) i * z b j ≠ z (pivot i) j * z b i :=
  by decide +kernel

end PairErasure
