import Mathlib

/-!
# `Conjectures.Cuts.Task7f6d6abf694db5384e669320`

Existence of a positive natural threshold: `∃ x1 : ℕ, 0 < x1`.

The witness is `x1 = 1`; positivity is `Nat.one_pos`.  No analytic input is needed.
-/

namespace Conjectures.Cuts.Task7f6d6abf694db5384e669320_aux

theorem positive_threshold_exists : ∃ (x1 : ℕ), (0 : ℕ) < x1 := ⟨1, Nat.one_pos⟩

end Conjectures.Cuts.Task7f6d6abf694db5384e669320_aux

theorem Conjectures.Cuts.Task7f6d6abf694db5384e669320 :
    ∃ (x1 : ℕ), (0 : ℕ) < x1 :=
  Conjectures.Cuts.Task7f6d6abf694db5384e669320_aux.positive_threshold_exists
