import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Refine
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Contract
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Advance

/-
Assembly of the single-cell witness and its local resources.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Cell.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# After substituting the catalyst boxes: cell specification
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open scoped Classical

namespace Stage
variable {c : Scale} (s : Stage c)

/-! Catalyst inputs for this cell: regrouped by bundles (of B bits).
This is the shape useful in splicing with rail inputs. -/

/-- Positions for B bits (time in block, page within tip, slot within page,
bit within chunk) -/
abbrev Mark :=
  s.src.Time × Fin (c.P / c.q / c.T) × Fin c.T × Fin c.q

abbrev Bundle := s.Mark → Bool
abbrev Ports := TipV3 c.k → Fin s.Q → s.Bundle

abbrev CellInput (r : Rep s.src) := Frame s.src r.key × s.Ports

/-- Original frame input at zero; catalyst bits on contact points -/
def cellView (r : Rep s.src) : EViewV3 (PointV3 c.k) (s.CellInput r) :=
  (EViewV3.atom 0 _).prod (s.layout.portView _)

/-! Scores, budgets, quotation -/

abbrev cellM := Nat.card s.Slot * boxScore s.focus
abbrev cellP := Nat.card s.Slot * slots c

abbrev CellScore := Score s.cellM s.cellP

def cellMass := 2 ^ 40 * s.src.mass
def cellCost := 2 ^ 40 * s.src.cost

def cellBase :=
  2 * s.layout.M * c.k * (s.Q * s.src.B) + 256 * (radixExtra * s.src.volume)

end Stage

/-- Substitution within a cell. Expands block value times catalyst identity.
As in `Box`: per-score quotation and implementation by guess-and-check
with destination-level queries; visits within room on contributing guesses. -/
structure Cell {c : Scale} (s : Stage c) (r : Rep s.src) where
  coeff : s.CellScore → s.CellInput r → ℚ
  contract (x) : Contract c s.cellMass id (fun k => coeff k x)
    (r.block x.1 * returnRailV3 x.2)
  price (k) : PaidV3 (s.cellView r) (coeff k) (s.cellBase + fee c s.dst.hop k)

  bank : Bank
  small : width bank.α ≤ s.cellMass
  run : s.CellScore × s.CellInput r × bank.α → Finish s.focus.b s.focus.w s.Wire
  gates : Gates run s.cellCost
  spec (k x) : coeff k x = ∑ u, weight (run (k, x, u))
  visited (k x u) : weight (run (k, x, u)) ≠ 0 → visits (run (k, x, u)) ≤ k.room.val

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
