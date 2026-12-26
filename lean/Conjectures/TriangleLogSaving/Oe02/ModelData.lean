import Conjectures.TriangleLogSaving.Oe02.Arrays

namespace OE
open Finset

def support (y : ℕ) := I.filter fun i => y.testBit i

def fold (A : ℕ → ℕ) (l : List ℕ) : ℕ := l.foldr (fun i r => A i ^^^ r) 0

structure Model (U Y : ℕ → ℕ) (S : Finset ℕ) : Prop extends Profile U where
  ybound : ∀ i < 16, Y i < 2^175
  yxor : ∀ i < 16, ∀ j < 16, Y (i ^^^ j) = Y i ^^^ Y j
  ssub : S ⊆ I
  small : S.card ≤ 5
  sub : ∀ i < 16, support (Y i) ⊆ S
  lift : ∀ i < 16, ∀ l : List ℕ, l.Nodup → l.toFinset = support (Y i) →
    (∃ c < 8, U i = fold G l ^^^ C c) ∧ fold ep l = 0

end OE
