# Psi certificate generator

Tools for the machine-generated Chebyshev-`psi` certificates in
`lean/Conjectures/Cuts/` (namespaces `Psi13`, `Psi14`).

The repo certifies bounds of the form

```
RangeUpK k a b : ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) →
                 Chebyshev.psi x - x ≤ (k / 50) * Real.sqrt x
```

on integer intervals by a "walk": each slot of `3145728` integers is split into
cells, and every cell carries a bit string of rough-integer counts that the Lean
kernel checks with `by decide +kernel` (`recordCheckU` / `makeU`).  There are no
axioms and no `sorry`.

## What is here

| file | purpose |
| --- | --- |
| `psi_arith.py` | Pure-Python transcription of the arithmetic layer: `CurvePageTree.seek`, `anchor`, the 48-mask `sieve`, `popcount`, and the numeric constants. |
| `unit_tests.py` | Four exact unit tests of that transcription (roughness, cell increment scale, anchor table, `roomUpV`). |
| `validate_e2e.py` | End-to-end check against a repository checkpoint: independently recomputes `accum a₂ − accum a₁` with a vectorised sieve and checks it lands inside the interval pinned by `theorem sGk : Holds a l h`. |
| `validate_slot.py` | Demonstrates that the cell bookkeeping increment (`6·wt·c`) matches `6·S·Σ log j` to ~2e-7 relative error. |
| `masks.py` | Evaluates the 49 `Memo expN` sieve masks exactly from `pat6Fast(L,d,j1,j5)` (`repK` doubling) — no plain literals needed. |
| `sieve_complete.py` | Full pure-Python `sieve(a)`: computed masks + modulus table. |
| `validate_masks_final.py`, `validate_sieve_complete.py`, `validate_fastbits.py` | Validate mask bits, sieve soundness, and `fastBits` cell popcount vs. a direct 562-rough count. |
| `generate_records.py` | Driver layer: advances `Holds` states using the exact rough-log increment and emits `makeU` record lines. The record's `by decide +kernel` argument is checked by Lean, so only `code/n/a/l/h` must be right. |
| `investigate_state.py`, `validate_generator.py` | Show that a predecessor's state plus a safety margin yields valid bounds for the next record. |
| `certgen.py` | Reads an existing verified certificate module, extracts its records and `upW*` segments, checks the coverage chain, and emits a new Lean module exporting the bound on a requested sub-interval. |
| `validate_export.py` | Re-checks a generated export: the composed record chain must be contiguous and must cover the requested interval. |
| `emit_fresh.py` | End-to-end driver: generates NEW `makeU` records from a trusted checkpoint and emits a complete Lean certificate module (default: 4 records from `sG0`). |

## Validation status (Lean 4.36.0, pinned toolchain)

* `unit_tests.py`: **4/4 PASS**.
* `validate_e2e.py`: independently computed
  `379067718740600128`, which lies in the repository's checkpoint interval
  `[379066934827388146, 379068502642734070]`
  (relative width 4e-6). This confirms the transcription matches the Lean
  certificate's own numbers.
* `validate_slot.py`: bookkeeping increment matches the exact log-sum with
  relative difference `1.9e-7`, and `wt ≥ S·log a` as required.
* `validate_fastbits.py`: the pure-Python `sieve` reproduces `fastBits` cell
  popcounts exactly — **9/9 cases match** a direct 562-rough count, including
  `w=16/18/20` on three real slot boundaries.  This closes the last gap for
  from-scratch certificate data generation.
* `validate_generator.py`: state advancement is correct — **12/12 sampled
  record transitions** in the source certificate are contained by the
  predicted `[l−margin, h+margin]` intervals.  The driver can generate fresh
  `makeU` records with valid `Holds` bounds.
* `validate_export.py`: an exported sub-interval certificate composes **696
  records** covering `[500001947664, 640125255696]`; the chain is contiguous
  and covers the requested interval exactly.

## Usage

Re-export a bound on a sub-interval of an existing certificate (this needs no
new sieve data and is the safe mode):

```bash
python tools/certgen/certgen.py \
  --source lean/Conjectures/Cuts/Task15e4927bea723836fcdd032d.lean \
  --source-module Conjectures.Cuts.Task15e4927bea723836fcdd032d \
  --namespace Psi14 \
  --module Conjectures.Cuts.NewExport \
  --lo 500001947664 --hi 640125255696 --constant 44 \
  --out NewExport.lean
```

Then, in `lean/`, build with `lake build Conjectures.Cuts.NewExport` (plain
`lake env lean File.lean` does not see unbuilt project modules).

Check the transcription:

```bash
python tools/certgen/unit_tests.py          # seconds
python tools/certgen/validate_slot.py       # seconds
python tools/certgen/validate_e2e.py        # ~25 min, numpy required
```

## Why this matters

The community estimate in Discussion #7101 was that a `0.94√x` certificate up to
`10^12` would need 20–34 MiB and could not fit in the 2 MiB per-task limit.
Direct measurement of `Task15e4927bea723836fcdd032d.lean`
(488,332 bytes covering `[3.648e11, 6.401e11]`, width 2.75e11) gives a density
of **0.017 MiB / 1e10**, i.e. 13–22× smaller than assumed.  At that density a
`[1e10, 1e12]` certificate is about 1.7 MiB and *does* fit.  The generator makes
such certificates reproducible instead of hand-built.

## Known limits

* `generate_records.py` produces the numeric data for fresh `makeU` records
  (`code/n/a/l/h`); the kernel checks each record with `by decide +kernel`.
  What remains for a full end-to-end new-interval certificate is assembling
  the records into a Lean file **and** having the kernel accept each record's
  `recordCheckU`.  The kernel check depends on `prepC`/`pageLitL` (the `Enc`
  page table), which is reused from the source module via the same imports;
  a fresh interval must stay inside the region covered by that page table
  (`A0 ≤ a` and `a + 3145728·n ≤ B`).
* The 49 sieve masks used by `sieve` are `Memo expN` values.  `masks.py`
  evaluates them exactly in Python from their `pat6Fast(L,d,j1,j5)` definitions
  (`repK` doubling), and `validate_masks_final.py` confirms every required bit
  is present.  `sieve_complete.py` combines these with the modulus table to
  reproduce `sieve(a)` for any `a` with no plain literals needed.
  (The plain `m0..m5` hex literals in the file belong to a *different*
  namespace, `W11bFastHist`; they are not the sieve masks.)
* Building a full certificate locally is expensive: `lake build Conjectures.Cuts.<X>`
  from a cold cache takes well over an hour here because the base module
  (`Task205278aa...`, ~1.9 MB of kernel-checked data) must be elaborated first.
  Prefer exporting a sub-interval over regenerating records.
* The generated module reuses the source module's kernel-checked records via
  import; the 16-community-module dependency cap depends on the target task —
  check `gap.imports` before submitting a derived proof.

## Status of the local compile check

Two probe modules can be generated locally to exercise the kernel path (not
included in this tool-only PR, to avoid shipping any unadjudicated proof):

* a record probe that reproduces an existing source record through `makeU`,
  isolating "can we emit a record the kernel accepts" from "can we find new
  numbers";
* an export module with a 22-segment `RangeUpK.comp` chain re-exporting
  `[500001947664, 640125255696]` at constant 44/50, generated by `certgen.py`.

An earlier variant elaborated the dependency chain with only linter warnings
from the base module and no type errors before the cold-cache build was stopped
manually.

**Measured compile cost.** The dependency chain behind `Psi14` is 5.6 MiB of
source, of which the kernel-checked data dominates:

| module | bytes |
| --- | --- |
| `Task205278aa2a17617033c3bd76` | 1,991,011 |
| `Task1a84cf0e5a18f577266c9f75` | 1,965,203 |
| `Task7009fae2c18e45438884b677` | 1,063,255 |
| `Task15e4927bea723836fcdd032d` | 488,332 |
| `Task67355b135a5a1ae0ca134930` | 357,799 |

A cold-cache `lake build` of a freshly generated certificate was attempted with
full logging.  It spent **over 27 minutes of wall time / 1693 CPU-seconds on the
first dependency** (`Task205278aa...`) and was stopped without that module's
olean being refreshed.  The reason is visible in the artifacts: the compiled
`Task205278aa...olean` is **273.4 MiB** (source only 1,991,011 bytes) and
`Taska94d...olean` is 35.7 MiB.  Kernel-checking the ~1.9 MB of `by decide`
record data expands into a quarter-gigabyte olean; a full project build is an
hour-plus affair and will not fit the verifier's 30-minute source-compilation
budget.  This is precisely why exporting a sub-interval (importing an
already-verified module) is far cheaper than regenerating records, and why a
lightweight numeric probe over `Mathlib.Tactic.NormNum` / `Data.Nat.Basic`
(which compiles in seconds) is the practical local check.

Consequently, the `by decide +kernel` acceptance of **freshly generated**
records is NOT yet confirmed locally — it needs a warm-cache build or the
Jenkins verifier.  Everything upstream of the kernel check (mask values,
sieve semantics, cell counts, state advancement, chain composition, static
guards) is validated by the scripts in this directory.
