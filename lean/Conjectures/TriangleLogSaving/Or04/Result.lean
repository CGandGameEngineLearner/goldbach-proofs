import Conjectures.TriangleLogSaving.Or04.LowerBounds
import Conjectures.TriangleLogSaving.Or04.Lower
import Conjectures.TriangleLogSaving.Or04.Witness

namespace OR04
open Finset
open scoped Classical

set_option maxRecDepth 16384 in
theorem result :
    sharp (fun M => valid M ∧ free (B ∪ M) ∧ three (B ∪ M)) 9 ∧
    sharp (fun M => valid M ∧ free (B ∪ M) ∧ four (B ∪ M)) 7 ∧
    (∃ M, best M ∧ gaps4 M = 2) ∧ ∀ M, best M → 2 ≤ gaps4 M := by
  have a : best (H true) :=
    ⟨(feasible true).1,(feasible true).2.1,(feasible true).2.2,witness3.1⟩
  exact ⟨⟨⟨H true,⟨a.1,a.2.2⟩,a.2.1⟩,fun M ⟨v,f,h⟩ => least_three M v f h⟩,
    ⟨⟨H false,⟨(feasible false).1,(feasible false).2.2,witness4⟩,(feasible false).2.1⟩,
      fun M ⟨v,f,h⟩ => least_four M v f h⟩,
    ⟨H true,a,le_antisymm witness3.2 (deficit _ a)⟩,deficit⟩

end OR04
