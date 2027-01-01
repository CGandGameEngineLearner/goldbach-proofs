import Mathlib
namespace MF
def SS {k H L : Type} [Field k] [Fintype L] (A : H → Matrix L L k) :=
  let stable := fun W : Submodule k (L → k) => ∀ g, ∀ x ∈ W, (A g).mulVec x ∈ W
  ∀ W, stable W → ∃ W', stable W' ∧ IsCompl W W'
end MF
