import Conjectures.TriangleLogSaving.Gl05.Frame

-- Adapted from our GQ03 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PeakGL

open scoped Topology

open GreenTao
def loc {N : ℕ} (l : ℕ) (x z d : ZMod N) : Prop :=
    0 < d.val ∧ 10*l*d.val ≤ (x-z).val ∧ 10*(x-z).val ≤ N

def test {N : ℕ} (l : ℕ) (P Q : Finset ℤ) (f g : ZMod N → ℝ) (x z d : ZMod N) : ℝ :=
  if loc l x z d then (∏ i ∈ P, f (x+i*d)) * ∏ i ∈ Q, g (z+i*d) else 0

def mass {N : ℕ} [NeZero N] (l : ℕ) (P Q : Finset ℤ) (f g : ZMod N → ℝ) (s d : ZMod N) : ℝ :=
  ∑ x : ZMod N, test l P Q f g x (s-x) d

def allPairs (N : ℕ) [NeZero N] := (univ : Finset (ZMod N × ZMod N))

end PeakGL
