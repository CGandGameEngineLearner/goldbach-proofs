# Verification

The [assembly](../../../lean/Conjectures/LanglandsBridges/Assembly) uses the existing `Conjectures` library. It adds no task registration and changes no community proof. The [source baseline](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/9ac329b2fae408012ba25c31554dc68c4b7368bb) supplies 103 initial community modules, 621 additional transitive geometry dependencies and 15 Liuxiv dependencies for the Legacy branch. All three groups are checked against [imports.json](imports.json) with LF line endings. Source hashes here are not a platform trust grant.

## Replay

Use Python 3.10 or newer, Lean 4.36.0 and the Mathlib revision pinned by this repository (fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Run from the repository root in a checkout with its Lean dependencies available.

```sh
cd lean
lake exe cache get
lake env python ../research/reference-proofs/langlands-bridges/verify.py --jobs 2
```

The cache step can be omitted when the locked dependencies are already installed. The script copies 475 assembly modules and 739 upstream modules into an empty directory and compiles them in dependency order. It rejects failed compilations and unexpected axioms in the reported lists. The [replay driver](Replay.lean) checks the declarations over Mathlib, rejects new axioms and checks the seven entry points below. Two downstream files test the imports. `Join` and `Rational` use a separate closure because two upstream proofs define incompatible global `siN` declarations. The main batch has 1,210 modules; the rational batch has 13, including 9 shared dependencies. The union covers all 1,214 sources. The rational batch additionally checks `V1Assembly.testsToQuotient`, `flagToSeries`, `satakeToLevel` and `rationalTestsToQuotient`. With Python 3.11+ and Leck 0.5.8 on PATH, add `--leck` to force a fresh project replay as in the [Linux workflow](../../../.github/workflows/langlands-assembly.yml). None of these steps writes to the platform's verified index.

| Entry point | Scope |
|---|---|
| `DanusWeil.Places.fiberParameter` | Parameter descent and two conditional realization criteria |
| `DanusWeil.Places.fiberTransfer` | Source representation route on the specified locus |
| `DanusWeil.Places.fiberV1` | Variant using the source parameter route |
| `DanusWeil.Places.assemble_transfer` | Arithmetic transfer with a conditional realization criterion |
| `DanusWeil.Places.Matches.fromTrace` | Realization with a supplied trace function and geometric identities |
| `LiuStage.extendStage` | Extension using sheaf and stalk comparisons |
| `LiuRepair.scalar_on_irreducibles` | Scalar self-intertwiners over an algebraically closed field |

## Historical results before the module migration

On 2026-12-31, the combined archive passed kernel replay for all 459 modules on Windows using Lean 4.36.0 and the pinned Mathlib. This was an incremental source check, **not** a clean rebuild: 452 compiled modules were reused after comparing their sources modulo line endings and trailing whitespace. `Core.Schur`, `Core.Stage`, `ConstantTerm.Geometry`, `Core.FromExcursions`, `Core.Assembly`, `Core.FromTrace` and `FiberTransfer` were rebuilt in an isolated directory. All seven entry points above reported only `propext`, `Classical.choice` and `Quot.sound`. The command above is for a clean source rebuild.

The 455-module fiber snapshot and the earlier assembly overlap. The combined set also retains `Core.Assembly`, `Core.Stage`, `Core.Schur` and `ConstantTerm.Geometry`. The assembly now accepts `BoundaryCriterion`: either the original boundary separation or Levi detection, as defined in [Core/Levi.lean](../../../lean/Conjectures/LanglandsBridges/Assembly/Core/Levi.lean).

On 2026-12-30, the source build used the pinned Mathlib cache and recompiled all 78 modules with Lean 4.36.0 on Windows. The driver replayed this batch successfully. Each entry point reported only `propext`, `Classical.choice` and `Quot.sound`. Explicit hypotheses in the theorem types remain obligations for the application to the paper. See [the scope notes](README.md).
