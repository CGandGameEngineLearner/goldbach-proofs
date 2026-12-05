# Grimmelt short-window arbitrary constants

## Module

`Conjectures.Goldbach.GrimmeltShortWindowArbitrary`

File: `lean/Conjectures/Goldbach/GrimmeltShortWindowArbitrary.lean`

Main theorem:

```lean
Conjectures.Goldbach.GrimmeltShortWindowArbitrary :
  ∀ A > 0, ∀ B C > 0,
    ∃ X0, ∀ X H,
      X0 ≤ X → H ≤ X →
      X^(7/120) * (log X)^B ≤ H →
      #(badGoldbach X H) ≤ C * H / (log X)^A
```

This is the arbitrary-`B`, arbitrary-`C` strengthening of
`L-goldbach-grimmelt-log-endpoint`. It proves the frozen statement of the inactive
cut child `L-goldbach-cut-24fb643166d87f55de6f24c0`.

## Why this module exists

The verified proof of `Conjectures.Goldbach.GrimmeltLogEndpoint` (author
`crescent12138`, commit `d0a8760dc`) contains the stronger short-window estimate

```lean
badGoldbach X H.card ≤ C * sqrt H * (log X)^8
```

as a private intermediate theorem. The public endpoint theorem only exposes the
existential `B, C` form, so the arbitrary-constant statement was not importable.

This module copies the verified source of that single proof into a new module and
exposes the intermediate estimate as
`GoldbachShortWindow.short_window_goldbach_bound_explicit`. The copied text is
credited to the original author; the only new mathematics is the final
quantifier/constant absorption:

- `sqrt H` dominates every fixed power of `log X` under
  `H ≥ X^(7/120) (log X)^B`;
- the arbitrary constant `C` is absorbed by taking the logarithmic exponent
  `A + 8` and choosing `X` large enough that
  `log^(A+8) / X^(7/240) → 0`.

## Dependencies

Direct imports: `Main`, `Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform`,
`Conjectures.Goldbach.FrontierGrhMediumZones`.

Community-module closure: 1 (`Conjectures.Goldbach.FrontierGrhMediumZones`);
the GRH `Main` modules are the platform-supported GRH entry points.

## Verification

```sh
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py \
  Conjectures.Goldbach.GrimmeltShortWindowArbitrary --smoke
```

Local result: `PASS guard`, `PASS build`, `PASS axioms`
(`propext`, `Classical.choice`, `Quot.sound`), `PASS smoke`.

## Usage

```lean
import Conjectures.Goldbach.GrimmeltShortWindowArbitrary

-- Apply Conjectures.Goldbach.GrimmeltShortWindowArbitrary to the desired
-- A, B, C and window range.
```

## Status

The source module is on `main`. This public wrapper is not yet in the trusted
import index; after merge and the next trusted-snapshot refresh, other proofs can
import it directly. The corresponding task
`L-goldbach-cut-24fb643166d87f55de6f24c0` is currently `claims_closed` on the
desk, so the module is published as a reusable tool rather than as a task
submission.
