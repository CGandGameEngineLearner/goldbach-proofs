import Conjectures.TriangleLogSaving.Gc06.Frame

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

open GreenTao
def loc {N : ℕ} (l : ℕ) (x z d : ZMod N) : Prop :=
    0 < d.val ∧ 10*l*d.val ≤ (x-z).val ∧ 10*(x-z).val ≤ N

def test {N : ℕ} (l : ℕ) (P Q : Finset ℤ) (f g : ZMod N → ℝ) (x z d : ZMod N) : ℝ :=
  if loc l x z d then (∏ i ∈ P, f (x+i*d)) * ∏ i ∈ Q, g (z+i*d) else 0

def mass {N : ℕ} [NeZero N] (l : ℕ) (P Q : Finset ℤ) (f g : ZMod N → ℝ) (s d : ZMod N) : ℝ :=
  ∑ x : ZMod N, test l P Q f g x (s-x) d

def allPairs (N : ℕ) [NeZero N] := (univ : Finset (ZMod N × ZMod N))

def testX {N : ℕ} (l : ℕ) (P Q T : Finset ℤ) (f g zeta : ZMod N → ℝ) (x z d : ZMod N) : ℝ :=
  if loc l x z d then ((∏ i ∈ P, f (x+i*d)) * ∏ i ∈ T, zeta (x+i*d)) *
    ∏ i ∈ Q, g (z+i*d) else 0

def massX {N : ℕ} [NeZero N] (l : ℕ) (P Q T : Finset ℤ) (f g zeta : ZMod N → ℝ) (s d : ZMod N) : ℝ :=
  ∑ x : ZMod N, testX l P Q T f g zeta x (s-x) d

def keyed {N : ℕ} (F H : ℕ → ZMod N → ℝ) (b : Bool × ℕ) : ZMod N → ℝ :=
  if b.1 then H b.2 else F b.2

end TileC
