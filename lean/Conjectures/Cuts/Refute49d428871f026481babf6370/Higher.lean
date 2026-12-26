import Conjectures.Cuts.Refute49d428871f026481babf6370.HiPlane
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiGridProof
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiLine
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiChecked
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiTinyProof
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiLast
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiFourthPass

/-!
The six active rows support no image of dimension at least two. The proof
uses the profile and lifts of OE02 and OE03, with no movement restriction.

For a two-dimensional image, compare both nonzero words against a common
plane in the kernel. Supports of length four are indexed by the parity of
their two halves. The only possible shorter word with at most two entries
uses rows 27 and 116. Adding that word reduces a fifth entry to a fixed
first entry, so the same four-entry search applies.

For a three-dimensional image, fix the nonzero kernel label. A checked
list records the words of weight at most three and their incidence at
each row. Compatible neighbors cannot supply a third independent short
word. The weight sum forces at least two words of weight at most two,
and their span must have a complementary word of weight four. Checking
the common row of their supports and this word rules out that case.

For a four-dimensional image the sphere bound supplies three independent
words of weight at most two. A minimum-weight representative outside their
span has weight at most three. The remaining check uses all four words.
-/
namespace RH
open OE Finset

theorem higher {U Y : ℕ → ℕ} {S : Finset ℕ} (h : O3.Model U Y S) :
    ∀ i < 16, ∀ j < 16, Y i ≠ 0 → Y j ≠ 0 → Y i = Y j := by
  intro i hi j hj hni hnj
  by_contra hd
  have hu := O3.Hi.small_kernel h hi hj hni hnj hd
  have hp : 0 < (OE.Hi.Z Y).card :=
    card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_range.mpr (by decide),O3.Hi.yi0 h⟩⟩
  by_cases h1 : (OE.Hi.Z Y).card = 1
  · exact Hi.no_rank_four h Hi.fourth_pass h1
  by_cases h2 : (OE.Hi.Z Y).card = 2
  · exact Hi.no_rank_three h Hi.checked Hi.completeTiny h2
  exact Hi.no_rank_two h Hi.done (by omega) hu

end RH

