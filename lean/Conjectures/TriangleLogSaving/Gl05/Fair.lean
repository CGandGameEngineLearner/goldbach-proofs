import Conjectures.TriangleLogSaving.Gl05.Mass
import Conjectures.TriangleLogSaving.Gl05.Prime

-- Adapted from our GQ03 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PeakGL

open scoped Topology

open GreenTao
def heads (w : ℕ) (a : Bool) : ℕ := if a then gtW w - 1 else 1
def Fair (l w N : ℕ) [NeZero N] (c : ℝ) (s d : ZMod N) : Prop :=
  ∀ a : Bool, ∀ P Q : Finset ℤ, P ⊆ window l → Q ⊆ window l →
    let v := mass l P Q (pw (dim l) w N (heads w a)) (pw (dim l) w N (heads w (!a))) s d
    c*N ≤ v ∧
    mass l P Q (gtNu (dim l) w N (heads w a)) (gtNu (dim l) w N (heads w (!a))) s d ≤ 2*N


end PeakGL
