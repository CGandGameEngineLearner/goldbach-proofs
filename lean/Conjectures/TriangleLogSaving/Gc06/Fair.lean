import Conjectures.TriangleLogSaving.Gc06.Mass
import Conjectures.TriangleLogSaving.Gc06.Prime
import Conjectures.TriangleLogSaving.Gc06.Mist

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

open GreenTao
def heads (w : ℕ) (a : Bool) : ℕ := if a then gtW w - 1 else 1
def Fair (l w N : ℕ) [NeZero N] (c : ℝ) (s d : ZMod N) : Prop :=
  ∀ a : Bool, ∀ P Q T : Finset ℤ, P ⊆ window l → Q ⊆ window l → T ⊆ window l → Disjoint P T →
    let v := massX l P Q T (pw (dim l) w N (heads w a)) (pw (dim l) w N (heads w (!a)))
      (fog (dim l) w N (heads w a)) s d
    c*N ≤ v ∧
    massX l P Q T (gtNu (dim l) w N (heads w a)) (gtNu (dim l) w N (heads w (!a)))
      (fog (dim l) w N (heads w a)) s d ≤ 2*N

end TileC
