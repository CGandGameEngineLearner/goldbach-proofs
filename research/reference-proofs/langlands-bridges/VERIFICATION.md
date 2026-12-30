# Verification

This reference proof is isolated from the default Lake targets. It adds no task registration and changes no community proof. The source baseline is [28143e3f7a46](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/28143e3f7a4602b2307df873a8dc21cf12d4262f). The 14 upstream modules are read from `lean/Conjectures/LanglandsBridges` and checked against [imports.json](imports.json) with LF line endings.

## Replay

Use Python 3.10 or newer, Lean 4.36.0 and the Mathlib revision pinned by this repository (fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Run from the repository root in a checkout with its Lean dependencies available.

```sh
cd lean
lake exe cache get
lake env python ../research/reference-proofs/langlands-bridges/verify.py --jobs 2
```

The cache step can be omitted when the locked dependencies are already installed. The script copies 64 local proof modules and 14 community modules into a temporary directory, sorts their imports and compiles them using the repository environment. It rejects failed compilations and unexpected axioms in the reported lists. The [replay driver](Replay.lean) then loads the new declarations and calls Lean's kernel replay with Mathlib as the initial environment. It rejects new axiom declarations and checks for the four entry points below. This is a local kernel check, not an independent proof assistant or a research desk acceptance receipt.

| Entry point | Scope |
|---|---|
| `DanusWeil.Places.assemble_transfer` | Arithmetic transfer with a conditional realization criterion |
| `DanusWeil.Places.Matches.fromTrace` | Realization with a supplied trace function and geometric identities |
| `LiuStage.extendStage` | Extension using sheaf and stalk comparisons |
| `LiuRepair.scalar_on_irreducibles` | Scalar self-intertwiners over an algebraically closed field |

## Local result

On 2026-12-30, the source build used the pinned Mathlib cache and recompiled all 78 modules with Lean 4.36.0 on Windows. The driver replayed this batch successfully. Each entry point reported only `propext`, `Classical.choice` and `Quot.sound`. Explicit hypotheses in the theorem types remain obligations for the application to the paper. See [the scope notes](README.md).
