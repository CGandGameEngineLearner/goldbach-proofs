import Conjectures.TriangleLogSaving.Ou02.Rank
import Conjectures.TriangleLogSaving.Ou02.TwoPairs

namespace OU02
open Finset
open scoped Classical

theorem obstruction {C : Finset ℕ} (hc : C ∈ fixes) (i : ℕ) (hi : i < 2) :
    ∑ x ∈ C, weight i x ≠ 0 := by
  obtain ⟨_,hs,_,ho,_,hd⟩ := mem_filter.mp hc
  exact obstruct_aux hs.1 ((double_iff hs.1 ho).mp hd) i hi

end OU02
