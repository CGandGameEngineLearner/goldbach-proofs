import Conjectures.TriangleLogSaving.Os02.Waste
import Conjectures.TriangleLogSaving.Os02.Separate

namespace OS02
open Finset
open scoped Classical

private lemma best {n k : ℕ} (hn : n ∈ budgets)
    (hw : ((ix n).filter fun i => 10 ≤ i).card = k)
    (lim : ∀ w : ℕ, 17 ≤ 2*n+w → 19 ≤ 2*n+2*w → k ≤ w) : cost n k := by
  refine ⟨⟨H n, basicH hn, ⟨Lower.safe hn, separated hn⟩, sizes hn, (waste_eq hn).trans hw⟩, ?_⟩
  intro M b c s
  have z := constraints M b c
  rw [s] at z
  exact lim _ z.1 z.2

theorem result : cost 6 5 ∧ cost 7 3 ∧ cost 8 2 ∧ cost 9 1 := by
  refine ⟨best (by decide) (by decide) ?_, best (by decide) (by decide) ?_,
    best (by decide) (by decide) ?_, best (by decide) (by decide) ?_⟩ <;> intro w <;> omega

end OS02
