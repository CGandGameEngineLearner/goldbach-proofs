# RSBounds: Lean 4.36 / Mathlib port

Branch `port/mathlib-4.36` in `fuck-tecent/RSBounds`, based on upstream
`82d7a55f02e52cd071cd8ed800cc889a23ad3e61`.

## Target pins

- Lean: `leanprover/lean4:v4.36.0`
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

## Scope

The port covers `RSBounds.Moebius003.Complete` and its full import closure
(the Ramaré/Möbius certificate path used by the b1-b1 dossier). The unrelated
Helfgott appendix files (`HelfgottAppA/EtaPlusSup`, `HelfgottB6/Expand`) are
not on this path and are not ported here; building the whole `RSBounds` root
library would still require those.

## Verified

In an Adapter-style Lake project with path dependencies on the repo's Mathlib
4.36 checkout, `TernaryGoldbach`, and this branch:

```text
lake build RSBounds.Moebius003.Complete
Build completed successfully (23180 jobs).

lake build TernaryGoldbach.Prelim.LiouvilleBound
Build completed successfully (23362 jobs).
```

The final discharge

```lean
CoprimeMoebiusDischarge.coprimeMoebiusLogBound
```

was checked with

```lean
#print axioms CoprimeMoebiusDischarge.coprimeMoebiusLogBound
```

and depends only on:

```text
[propext, Classical.choice, Quot.sound]
```

The discharge files used for that check are in `port/`.

## Port changes

- `Moebius003/SquarefreeData`, `Moebius003/Step`: raised `maxRecDepth`; replaced
  four deep `nlinarith` calls in `Step` with directed arguments/`calc`.
- `Moebius003/Checker`: directed `nlinarith only` proofs.
- Backlund/Jensen/Gamma files: updated `AnalyticOnNhd.circleAverage_log_norm`
  argument order, `ne_neg_natCast_of_mem` membership form, `Set.diff_eq`,
  `Complex.mem_reProdIm`, and explicit `isOpen_lt`/`isOpen_ne` arguments.
- `BacklundReflection`: replaced expensive definitional `change` steps with
  `convert ... using 2` and `congrArg`, cutting the proof from a >30 minute
  timeout to a normal build.
- `SchoenfeldSexticExplicit`, `BacklundDigammaStirling`,
  `SchoenfeldBalanceV`, and the Gamma-phase files: replaced slow `fun_prop`
  and implicit `ContinuousOn.div` arguments with explicit continuity terms.
- Raised `maxHeartbeats` only where Mathlib 4.36 elaboration genuinely needs
  it (Backlund reflection, quadratic/sextic kernels, digamma Stirling, etc.).

## Attribution

RSBounds is Apache-2.0, © Harald Andrés Helfgott and contributors. This branch
keeps the original headers and only adapts the development to the newer
Mathlib API.
