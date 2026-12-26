import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.CellProof

/-
Routing and pricing for the bit grid, Grid.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Grid.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Contract of a spliced grid
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open scoped Classical

variable {c : Scale}

namespace Stage
variable (s : Stage c)

abbrev Descriptor := s.Pos → s.CellScore
abbrev GridInput (r : Rep s.src) := s.Pos → Frame s.src r.key
abbrev GridWire := s.Pos × s.Wire

def gridMass := 2 ^ shield 60 * s.cells * s.src.mass
def gridCost := 2 ^ shield 60 * s.cells * s.src.cost
def gridBase :=
  (2 * c.k * (s.cells * s.src.B)) * s.L +
    512 * radixExtra * (s.cells * s.src.volume)

def terminal (t : TipV3 c.k) : PointV3 c.k := (s.L : ℝ) • poleV3 t

def farView (π : c.Partition) : EViewV3 (PointV3 c.k) (c.Tick → c.Socket) :=
  (c.socketView π).map (fun y => (s.L : ℝ) • y)

end Stage

/-- Grid substitution. Returns product of block values; no catalysts needed.
Price quote uses commands for these blocks: given these and fixing settings,
we price a coefficient as a function of socket inputs present at far terminals. -/
structure Spliced (π : c.Partition) (s : Stage c) (r : Rep s.src) where
  coeff : s.Descriptor → s.GridInput r → ℚ
  contract (y) : Contract c s.gridMass aggregate (fun d => coeff d y)
    (∏ a, r.block (y a))
  price (d) (cmd : s.Pos → Command s.src r.key) (z) : PaidV3 (s.farView π)
    (fun x => coeff d (fun a => (cmd a).frame (populate z x)))
    (s.gridBase + fee c s.dst.hop (aggregate d))

  bank : Bank
  small : width bank.α ≤ s.gridMass
  run : s.Descriptor × s.GridInput r × bank.α → Finish s.focus.b s.focus.w s.GridWire
  gates : Gates run s.gridCost
  spec (d y) : coeff d y = ∑ u, weight (run (d, y, u))
  visited (d y u) : weight (run (d, y, u)) ≠ 0 →
    visits (run (d, y, u)) ≤ (aggregate d).room.val

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
