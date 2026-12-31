import Conjectures.TriangleLogSaving.Dc05

-- Adapted from our earlier DB12 estimates and geometry.
-- Adapted from our earlier DC07 estimates and geometry.
-- We use our verified DC05 prime rectangles, exceptional set and geometry.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lanes

open scoped Topology

open Wdg
def fine (N : ℕ) :=
  let I := (Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
  let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
  R.filter fun x => ¬∃ r : ℕ, r^2 = x

def gold (N : ℕ) := (fine N).filter Nat.Prime
def ends (N D : ℕ) := (fine N).filter fun x => ¬x.Prime ∧ D < x/x.minFac
def hit (N K D t : ℕ) :=
  ∃ S T : Finset ℕ, S ⊆ fine N ∧ T ⊆ fine N ∧ Disjoint S T ∧
    (∀ d ∈ Finset.Icc 1 D, (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card) ∧
    0 < t ∧ (S.filter Nat.Prime).card = t ∧ (T.filter Nat.Prime).card = 0 ∧
    S.card = (K+1)*t ∧ T.card = S.card

structure Site (K Z N D : ℕ) (X V d δ : ℝ) : Prop extends Geo Z N D X V d δ where
  k : 1000000 ≤ K
  l : (K:ℝ) ≤ log Z
  u : log Z ≤ 4*(K:ℝ)
  dy : d = 2^(K-1)*V
  lowD : 10*D < N
  good : Nice Z N
  freq : Kind Z
  one : 1 ≤ sg N
  room : (log Z)^8 ≤ V

def tiles (N : ℕ) (U V : ℝ) :=
  ((Icc 1 N ×ˢ Icc 1 N).filter fun e => e.1.Prime ∧ e.2.Prime ∧
    N ≤ 4*(e.1*e.2) ∧ (N-e.1*e.2).Prime ∧ (e.1:ℝ) ≤ U ∧ (e.2:ℝ) ≤ V)

end Lanes
