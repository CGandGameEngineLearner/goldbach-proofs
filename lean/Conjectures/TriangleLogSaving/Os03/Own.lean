import Mathlib
import Conjectures.TriangleLogSaving.Os03.Core

namespace F
open Finset
open scoped Classical
def live := fun C => ∃ d : ℕ → ℝ, (∀ U ∈ B, lin U d = 0) ∧ lin C d ≠ 0
noncomputable def act := fun H : Finset (Finset ℕ) => H.filter live
noncomputable def profile := fun (p : Finset (Finset ℕ) → Prop) (k : ℕ) =>
  (E.powersetCard k).filter fun A => ∃ H, p H ∧ act H = A
def ten := fun H : Finset (Finset ℕ) => H ⊆ E ∧ H.card = 10 ∧ sep (B ∪ H)
noncomputable def P := profile ten 2
end F
