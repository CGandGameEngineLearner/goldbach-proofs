import Conjectures.TriangleLogSaving.Oe03.HiFour
import Conjectures.TriangleLogSaving.Oe03.HiLine
import Conjectures.TriangleLogSaving.Oe03.HiPlane

namespace O3
open OE Finset

/-!
A point that has not moved gives the same bit in U and T for every label.
The differences for all labels are therefore supported on a common set M.

If Y has two distinct nonzero values then its zero fiber has size at most
four. We use different reductions for its possible sizes.

With only the zero label in the fiber, delete one coordinate from the
support of each word of weight at most two. Translating the family of
sixteen by the remaining unit vectors gives disjoint copies inside the
powerset of the six active rows. Hence at least three short words are
needed. Their lifts cannot form a mutually compatible triple.

With two labels in the fiber, choose the least representative modulo the
positive one. There are only two possible pairs of distinct short values
when the supports meet or the first has size at most two. These pairs
form a matching. The weight bound forces more members than it permits.

With two independent zero labels, the extra restriction on moved points
rules out words of weight one and two. This forces two different nonzero
values of weight at most four. For a set of four rows we index pairs of
rows by their common parity check. The eight possible lifts have a
weight profile compatible with a plane on only 423 supports. Two
distinct values from the surviving lists cannot extend the same plane.
-/
theorem higher {U Y : ℕ → ℕ} {S M : Finset ℕ} (h : Model U Y S)
    (hm : M.card ≤ 81)
    (hmov : ∀ i < 16, D.filter (fun j => (U i ^^^ T i).testBit j) ⊆ M) :
    ∀ i < 16, ∀ j < 16, Y i ≠ 0 → Y j ≠ 0 → Y i = Y j := by
  intro i hi j hj hni hnj
  by_contra hd
  have m : Hi.Moves U M := ⟨hm,hmov⟩
  have hu := Hi.small_kernel h hi hj hni hnj hd
  have hp : 0 < (OE.Hi.Z Y).card :=
    card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_range.mpr (by decide),Hi.yi0 h⟩⟩
  by_cases h1 : (OE.Hi.Z Y).card = 1
  · exact Hi.no_rank_four h m h1
  by_cases h2 : (OE.Hi.Z Y).card = 2
  · exact Hi.no_rank_three h m h2
  exact Hi.no_rank_two h m (by omega) hu

end O3
