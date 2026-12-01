/-
Copyright (c) 2026 Ember Edison <NanachiKyubey@users.noreply.github.com>.
Released under the Apache License 2.0 license as described in the file LICENSE.
Authored by: Ember Edison <NanachiKyubey@users.noreply.github.com>
Co-authored by: MiniMax <model@minimax.io>
-/

import CompletedGoldbach
import TernaryGoldbach.MainTheorems

/-!
# Adapter: ternary Goldbach with no external computational hypothesis

`Adapter/GRH.lean` derives calr3's `Statement` from our own GRH, but still takes
`BinaryGoldbachInput` — binary Goldbach up to `4·10¹⁸` (Oliveira e Silva–Herzog–Pardi) — as an
explicit argument, because that computation is not formalized.

`elliotglazer/ternary-goldbach` closes the ternary statement by a different route: its replayed
certificate verifies binary Goldbach only up to `564386325504` and covers the remaining odd
inputs by certified prime-gap profiles, so its final theorem
`CompletedGoldbach.ternary_goldbach : TernaryGoldbach.Statement` needs nothing beyond our own
`grh_show_term` (`ReleaseInputs`). This file re-exports it, which makes the ternary Goldbach
target unconditional in this development.
-/

namespace TernaryGoldbach

/-- Ternary Goldbach (every odd `n > 5` is a sum of three primes), with no external
computational hypothesis. -/
theorem ternary_goldbach_unconditional : Statement := CompletedGoldbach.ternary_goldbach

end TernaryGoldbach

#print axioms TernaryGoldbach.ternary_goldbach_unconditional
