import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Cross
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Size
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.BridgeBase

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AsymG

open scoped Topology


def fits (n : ℕ) (X : Finset ℕ) := ∀ x ∈ X, x ≤ n
def cost (n : ℕ) (f : ℤ → ℝ) := ∑ d ∈ W n, (f d)^2
def eng (n : ℕ) (X Y : Finset ℕ) := cost n (cross X Y)
def evenPart (X Y : Finset ℕ) (d : ℤ) := cross X Y d + cross X Y (-d)
def gain (X Y : Finset ℕ) (d : ℤ) := cross X X d - cross Y Y d +
    cross X Y d - cross Y X d
def drift (n D : ℕ) (d : ℤ) := cross (move n D) (core n) (D-d) - cross (move n D) (core n) (-d)

end AsymG
