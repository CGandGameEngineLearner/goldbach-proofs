import Conjectures.TriangleLogSaving.Lc06.Upper
import Mathlib.Data.Fintype.Powerset

namespace LC06
open Finset

lemma read_card : ∀ b : Bits,
    b.card = bit 0 b + bit 1 b + bit 2 b + bit 3 b + bit 4 b := by
  decide +kernel

lemma read_pass_R : ∀ b : Bits,
    (if 5 ≤ b.card then 1 else 0 : ℕ) =
    if bit 0 b + bit 1 b + bit 2 b + bit 3 b * bit 4 b = 4 then 1 else 0 := by
  decide +kernel

lemma read_pass_T : ∀ b : Bits,
    (if 5 ≤ b.card then 1 else 0 : ℕ) =
    if bit 0 b * bit 2 b + bit 1 b + bit 3 b * bit 4 b = 3 then 1 else 0 := by
  decide +kernel

end LC06
