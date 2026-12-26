import Conjectures.TriangleLogSaving.Oe02.HiFilter
import Conjectures.TriangleLogSaving.Oe02.HiLine
import Conjectures.TriangleLogSaving.Oe02.HiPlane

namespace OE
open Hi

/-!
The sixteen labels have total syndrome weight at most forty. If Z is
the zero fiber and F is the set of labels of weight one or two, at most
eight labels have odd weight, so 64 ≤ 40 + 4 |Z| + 2 |F| + 8.

Each element of F must occur among the short candidates in HiFast.
Pairwise weight preservation makes these labels a clique. HiFilter
rules out cliques of size five, giving |Z| ≥ 2. Two distinct nonzero
values would imply |Z| ≤ 4 by translation.

For |Z| = 2, HiChoose produces two different short values together
with a third independent value of weight at most three. HiLine tests
these relative to the lone positive label in Z.

When |Z| ≥ 3 we use the two least positive labels in Z. The other two
values have weights at most three and four. If four occurs, the first
has weight at most two. HiPlane shows that its support is then exactly
{27,116}. A set of four rows must meet this pair to fit inside the five
active rows. Removing the intersection point reduces enumeration to
triples even in this last case.
-/
theorem higher {U Y : ℕ → ℕ} {S : Finset ℕ} (h : Model U Y S) :
    ∀ i < 16, ∀ j < 16, Y i ≠ 0 → Y j ≠ 0 → Y i = Y j := by
  intro i hi j hj hni hnj
  by_contra hd
  have hz := small_kernel h hi hj hni hnj hd
  have hl := short_lb h
  have hf := few_two_bound h
  by_cases hh : (Z Y).card = 2
  · exact no_line h (choose_line h hh)
  have h3 : 3 ≤ (Z Y).card := by omega
  exact no_plane h h3 (choose_plane h h3 hz)

end OE
