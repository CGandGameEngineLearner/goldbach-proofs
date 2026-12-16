# Erdős #114 compatibility replay
 
Exact research desk task: L-erdos-p114 (Erdős). Exact goal: Conjectures.Erdos.P114.
The proposition text extracted from official `gap.statement` was encoded directly as UTF-8 with no trailing newline; SHA-256: `6832ad913afb614cf26c6ce05ace64c4bae130fb1ca9386fe85254db9cb2af20`.
That digest is not the hash of the source file defining the proposition:
`FrozenShape.lean` has raw SHA-256 `52f0b04a41f6451de91e7e5c214818e0caffacc37d0fb140edfd06a490f0fa8a`.
 
This reference directory preserves the exact 4,539 checked EHP source files reachable from the full local proof,
plus the bridge, scoped production adapters, frozen entry, and independent check.
The production source `H2Degree7.lean` has SHA-256 `cc530d842e05cb945c72fb71cdef9a3ac1bd99ef0a3284abdf735fb881409724`.
The endpoint takes the length inequality only, without adding hypotheses or asserting equality classification.
 
This directory has no build objects. Use a fresh short working path when necessary, preserving bytes. With Python 3.10+,
run `python replay.py --verify-only`. To rebuild, first supply Lean 4.36.0 and the git-pinned baseline packages
with their compatible objects available. Match every package commit in `packages.lock.json`, drawn from the platform
baseline and actual production compiler search path. No candidate object path is reused.
To prepare the baseline on a machine without the pinned cache, create a separate Lake project with the `lean-toolchain` file from this directory and this `lakefile.toml`:

```toml
name = "p114ReplayBaseline"

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
```

In that separate directory, run `lake update` and `lake exe cache get` (or build those dependencies from source). Pass its `.lake/packages` directory to `--packages`. The script validates all eight package pins; it does not download dependencies or change the platform repository. The complete candidate replay is substantial; each invocation can checkpoint and resume.

Place replay output outside the payload:

```
python replay.py --lean /path/to/lean --packages /path/to/.lake/packages --output ../p114-cold --seconds 900
python replay.py --lean /path/to/lean --packages /path/to/.lake/packages --output ../p114-cold --seconds 900 --resume
```

One strict Lean process at a time. `--modules 1` limits to an initial compiler smoke test.
`passed.jsonl` and per-module logs tie each checkpoint to immutable source hashes; verify before reusing them.
A fresh output directory is required for an independent cold replay, though pinned baseline objects may be reused.
The final audit independently elaborates the literal frozen proposition, checks definitional equality and direct use, and
requires the exact standard axiom set `propext, Classical.choice, Quot.sound` for the candidate and public theorem name.
This procedure is not a Goldbach Workbench submission and does not claim Leck or platform acceptance.
