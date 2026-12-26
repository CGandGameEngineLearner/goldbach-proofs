import Conjectures.TriangleLogSaving.Oe02.ModelData

namespace O3
open OE Finset

structure Model (U Y : ℕ → ℕ) (S : Finset ℕ) : Prop extends Profile U where
  ybound : ∀ i < 16, Y i < 2^175
  yxor : ∀ i < 16, ∀ j < 16, Y (i ^^^ j) = Y i ^^^ Y j
  ssub : S ⊆ I
  small : S.card ≤ 6
  sub : ∀ i < 16, support (Y i) ⊆ S
  lift : ∀ i < 16, ∀ l : List ℕ, l.Nodup → l.toFinset = support (Y i) →
    (∃ c < 8, U i = fold G l ^^^ C c) ∧ fold ep l = 0

end O3
