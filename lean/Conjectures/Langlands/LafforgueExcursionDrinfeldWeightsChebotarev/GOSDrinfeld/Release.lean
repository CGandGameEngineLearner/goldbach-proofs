
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Stalks
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Permutation
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Regression
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Examples
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Generators
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Translations

/-! # Volume III, Chapter 2
The local calculation starts at `hilbert_different`. Use `stalkIso` and
`invariantCohomology` for the two exactness steps. The inputs to
`Boundary.from_intersections` give `Boundary.CompactTrace`, which exports
`gos_open`, `gos_compact` and `integral_genus`. The curve regressions are
`as_regression`, `kummer_regression` and `kummer_infinity`.

The operator construction `fromOperators` is compatible with a given
synchronized action by `Sync.extend_synchronized`. See `drinfeld` for the
equivalence and `Legs.unique_continuous` for profinite extension.
`SimpleRep.decompose` and `SimpleRep.unique` concern ordered simple factors.
`diagonalPi` and `permute_partial` give the indexed tensor operations.
-/
