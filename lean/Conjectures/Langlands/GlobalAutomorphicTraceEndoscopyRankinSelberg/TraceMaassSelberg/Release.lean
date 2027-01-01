
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.SmallQuotients
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.RayRegression
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.Level
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.Family

/-!
# Compact quotients and rank-one truncation

* `compact_quotient_selberg` uses counting Haar measure on a discrete group
  with finite-index lattice and arbitrary finite support. `selberg_level`
  descends to the double quotient and the irreducible K-fixed spaces.
* `exact_maass_selberg` uses column coupling to an arbitrary finite
  Hermitian core. `diagonal_norm` takes the removable limit.
* `pole_location` and `eigenvalue_real` give independent positivity and
  point-spectrum obstructions. The scalar eigenvalue is normalized to u+1/u.
* `Examples.wrong_mixed_denominator` and `Examples.no_constant_rescaling`
  guard the shift in the cross terms.
-/
