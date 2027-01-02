# Verification

The [assembly](../../../lean/Conjectures/LanglandsBridges/Assembly) adds no task registrations and leaves the upstream proofs unchanged. [imports.json](imports.json) pins the LF-normalized hashes of 855 dependencies at [the proof repository revision](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/ca34ef8cb7837c3bcdd847beb1168204c6bb3359). Online import requires separate trusted registration.

## Replay

Use Python 3.10 or newer, Lean 4.36.0 and the Mathlib revision pinned by this repository (fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Run from the repository root in a checkout with its Lean dependencies available.

```sh
cd lean
lake exe cache get
lake env python ../research/reference-proofs/langlands-bridges/verify.py --jobs 2
```

The cache step can be omitted when the locked dependencies are already installed. The previous groups compile 549 assembly files and 855 upstream modules in dependency order. It tests three import groups separately and replays their closures over Mathlib. The original main group contains 473 entries. The two rational entries use a separate environment because two upstream proofs define incompatible global `siN` declarations. The [74 additional entries](v4.txt) use a third environment. Their closure includes two namespace adaptations with attribution in the source headers. The driver checks `LiuSuLink.inertSpherical` and `LiuCuspLink.thetaWordLink` in that group. All 1,404 previous sources must be covered. The rational batch additionally checks `V1Assembly.testsToQuotient`, `flagToSeries`, `satakeToLevel` and `rationalTestsToQuotient`. With Python 3.11+ and Leck 0.5.8 on PATH, add `--leck` to force a fresh project replay as in the [Linux workflow](../../../.github/workflows/langlands-assembly.yml). None of these steps writes to the platform's verified index.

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

## Additional Liu v4 groups

The default command checks both the previous and additional groups. The workflow runs them in parallel with `--part previous` and `--part liu`. Each job retains source digest checks, Lean compilation, kernel replay, independent consumer imports and fresh Leck verification.

[liu-v4.txt](liu-v4.txt) lists 345 assembly modules and 47 compatibility modules. The latter use the community proofs at [the source revision](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/8fa8704ccaa999656a23ab15358d4ac9da0cd956). Each header identifies the original blob. Changes separate the C3 and Liuxiv namespaces, import shared Tsen results and redirect downstream imports. [liu-links.txt](liu-links.txt) contains 14 additional modules tested separately. [liu-v4-imports.json](liu-v4-imports.json) pins the 452 dependencies of these groups, including shared sources. The two groups have 764 and 304 modules in their respective transitive closures. Online imports require trusted registration after merge.
