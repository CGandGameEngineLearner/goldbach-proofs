# Which algebras detect a faithful family of torus characters?

[Issue #16475](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/16475)
identified an independent-universe problem in
`L-edge-public-hc-cocharacter-filtrations-apartment` (statement hash
`3137097d38f806fc2d95704400bd67ab4ab283cc0341940117f94ac4bd956e7d`).
This note gives an exact criterion for the lattice implication in that report.
It leaves the task registry and all submission targets unchanged.

## Fixed field

Fix a field `F : Type u`. For integral rows χᵢ of length r, test the map
from r-tuples of units to n-tuples of units with coordinates
`∏ j, (t j) ^ (χ i j)` over every commutative F-algebra in `Type v`.
Write `Detects F` for the assertion that injectivity in all these tests implies
that the rows generate the whole integral lattice, for every r, n and χ.

[CharacterTestUniverses.lean](CharacterTestUniverses.lean) proves

```lean
CharacterTests.Detects.{u, v} F ↔ Small.{v} F
```

* Suppose F has a copy in the test universe. Let G be the quotient of the
  lattice by the span of the rows. In the group ring F[G], take the basis units
  for the classes of the standard basis vectors. Each row evaluates to 1.
  Injectivity identifies this tuple with the all-ones tuple, so every class
  vanishes. The group ring is small enough because G is a quotient of a finite
  product of integers and a group ring embeds as a set into the functions G → F.
  The proof transports the test across an algebra equivalence using `Shrink`.
* Conversely, any nontrivial F-algebra in the test universe would embed F into
  its underlying type. If F is too large, every test algebra is a subsingleton.
  A single **zero weight** in rank one passes every test and generates only
  the zero subgroup. This example has r = n = 1.

## Varying the field

For all nontrivially normed ultrametric fields in `Type u`, the exact criterion
is `UnivLE.{u, v}`. To see necessity, take an arbitrary type α in `Type u`,
the fraction field K of ℚ[Xᵢ | i ∈ α], and the rational function field K(t)
with its valuation at infinity. The variables embed α into K(t). Applying the
fixed-field criterion makes α small in the test universe. This works for every α.

| Lean declaration in `CharacterTests` | Scope |
| --- | --- |
| `field_criterion` | Any one field, with no topology |
| `criterion` | All nontrivially normed ultrametric fields |
| `same_level` | The diagonal choice of levels works |
| `fails` | Field level u + 1 and test level u fail for every u |

## Suggested repair

For the second conjunct, explicitly bind the field and the test algebras to
the same level, for example `(F : Type u)` and `(A : Type u)` with a declared
`universe u`. If the registry permits only closed levels, `Type` for both
binders also works. The field in the first conjunct and the final action space
can keep their own levels. A more general version could assume `UnivLE.{u, v}`.

A reviewer can check the two universe parameters in `CHStatement` against the
field and algebra binders in the second conjunct. This is a diagnosis of that
implication only. Neither a specialization nor its negation establishes a
uniform verdict for the frozen task.

## Reproduction

With the repository's locked Lean 4.36.0 and Mathlib, from `lean/` run

```sh
lake env lean -DwarningAsError=true ../research/notes/CharacterTestUniverses.lean
```

To inspect the axiom lists, append `#print axioms CharacterTests.field_criterion`
and `#print axioms CharacterTests.criterion` to a temporary copy. The local check
reported only `propext`, `Classical.choice` and `Quot.sound`.
