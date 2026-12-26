import Conjectures.TriangleLogSaving.Or04.Base

namespace OR04
open Finset

set_option maxRecDepth 8192 in
private lemma distinguished : ∀ t : Bool, ∀ i ∈ ix t, ∀ j ∈ ix t,
    mark (cand i) = mark (cand j) → i = j := by
  decide +kernel

theorem hinj (t : Bool) : Set.InjOn cand ↑(ix t) := by
  intro i hi j hj he
  exact distinguished t i hi j hj (congrArg mark he)

end OR04
