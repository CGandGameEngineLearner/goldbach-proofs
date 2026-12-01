/-
Copyright (c) 2026 Ember Edison <NanachiKyubey@users.noreply.github.com>.
Released under the Apache License 2.0 license as described in the file LICENSE.
Authored by: Ember Edison <NanachiKyubey@users.noreply.github.com>
Co-authored by: MiniMax <model@minimax.io>
-/

import BuchstabSwitchingK2.External.CitedPremisesK2
import ProductPrefix564386325504
import TernaryGoldbach.MainTheorems

/-!
# Bridge: elliotglazer/ternary-goldbach's small-even certificate ⟶ k2's finite two-prime premise

`elliotglazer/ternary-goldbach` replays a kernel-checked certificate of binary Goldbach on the
initial interval `4 ≤ n ≤ 564386325504` (`SmallGoldbach.ProductPrefix564386325504.binaryGoldbachUpTo`,
the largest of its fifteen `binaryGoldbachUpTo` prefixes; the certified statement is
`∀ n, Even n → 4 ≤ n → n ≤ 564386325504 → ∃ p q, p.Prime ∧ q.Prime ∧ p + q = n`).

`Visio-Vanitas/buchstab-switching` k2 needs the same kind of statement, but on
`4 ≤ N < finiteCutoff` with `finiteCutoff := 4 * 10 ^ 18`
(`BuchstabSwitchingK2.External.SmallEvenPremise`), and proves only `[4, 200)` in its own kernel
(`CitedPremises.smallEven_below_200`), reducing the rest to
`CitedPremises.SmallEvenRangePremise 200 finiteCutoff` (`CitedPremises.finiteSmallEven_of_tail`).

This file supplies the part of that interval the certificate actually covers, in k2's own
`SmallEvenRangePremise lo hi` shape, and reduces k2's remaining external obligation to
`SmallEvenRangePremise 564386325505 finiteCutoff`.

**This does not close k2's small-even gap.** `564386325504 ≈ 5.6·10¹¹` is a factor of about
`7.1·10⁶` below `4·10¹⁸`; the residual interval `[564386325505, 4·10¹⁸)` still has to come from
the published computation of Oliveira e Silva–Herzog–Pardi, and unlike the ternary case there is
no descent that could extend a verified binary prefix (for even `N` and an odd prime `p`, `N - p`
is odd, so it cannot be a sum of two primes). What the certificate does buy is a kernel-checked,
`native_decide`-free verification of `[4, 564386325505)` — k2's own kernel proof stops at `200`.
-/

namespace TernaryGoldbach

/-- k2's range premise on `[4, 564386325505)`, from elliotglazer's binary prefix certificate. -/
theorem smallEvenRange_elliott :
    BuchstabSwitchingK2.CitedPremises.SmallEvenRangePremise 4 564386325505 := by
  intro N hEven h4 hlt
  exact SmallGoldbach.ProductPrefix564386325504.binaryGoldbachUpTo N hEven h4 (by omega)

/-- k2's full `SmallEvenPremise` from the certified prefix plus the residual interval
`[564386325505, 4·10¹⁸)`. -/
theorem smallEvenPremise_of_elliott_and_tail
    (hTail : BuchstabSwitchingK2.CitedPremises.SmallEvenRangePremise 564386325505
      BuchstabSwitchingK2.External.finiteCutoff) :
    BuchstabSwitchingK2.External.SmallEvenPremise := by
  intro N hEven h4 hfin
  rcases lt_or_ge N 564386325505 with h | h
  · exact smallEvenRange_elliott N hEven h4 h
  · exact hTail N hEven h hfin

/-- calr3's `BinaryGoldbachUpTo` at the certified height. -/
theorem binaryGoldbachUpTo_elliott : BinaryGoldbachUpTo 564386325504 :=
  SmallGoldbach.ProductPrefix564386325504.binaryGoldbachUpTo

end TernaryGoldbach

#print axioms TernaryGoldbach.smallEvenRange_elliott
#print axioms TernaryGoldbach.smallEvenPremise_of_elliott_and_tail
#print axioms TernaryGoldbach.binaryGoldbachUpTo_elliott
