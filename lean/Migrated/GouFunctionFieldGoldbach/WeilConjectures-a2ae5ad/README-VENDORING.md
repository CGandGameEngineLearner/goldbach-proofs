# Public WeilConjectures source snapshot for dependency review

Proposed review location: `lean/Migrated/GouFunctionFieldGoldbach/WeilConjectures-a2ae5ad/` (outside the main Conjectures glob). This is a **source-only, dependency-only** snapshot, not a claim that a particular unaccepted task has been solved and not a change to the platform's trust/import policy. No private task proof, compiled artifact, credentials, or internal storage reference belongs in this snapshot.

## Provenance

- Upstream public repository: https://github.com/formal-arithmetic-geometry/weil-conjectures
- Exact Git revision: `a2ae5ad0333b1556ca991af66f8ca85ac4ed983f`.
- Direct link: https://github.com/formal-arithmetic-geometry/weil-conjectures/tree/a2ae5ad0333b1556ca991af66f8ca85ac4ed983f
- License: Apache-2.0. The original LICENSE and original source headers, authors, README, formalization metadata and relevant subsidiary notices are retained verbatim. In particular, `WeilConjectures/FromJoel/README.md` records Joël Riou's original material and attribution.
- Source module paths and proof text are unmodified. The manifest records each original Git blob SHA-1 and byte SHA-256. The source selection is a conservative full-file dependency closure for the geometry interfaces under review; all 17,421 WeilConjectures source files plus the actual public `Comparator/Weil/Definitions.lean` are present. This latter public source provides the real module `Weil.Definitions` under srcDir Comparator. No Comparator Challenge/Solution or LeanEval challenge, upstream default target, original lakefile, umbrella unless explicitly selected by the closure, or oleans are included.
- Toolchain: Lean 4.36.0 (compiler 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9); Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. All nine dependency revisions in the upstream and platform manifests were compared and match. Source bytes are verified against the pinned upstream Git tree. This is not a new full Lean build or blanket axiom audit.

## Review on the host platform

The task-local source adaptation style used in goldbach-proofs #5097 and #9873 preserves attribution and confines imported source to the relevant directory. The former is a selected RSBounds single-file adaptation; the latter is a verified multi-file Dwork task-local merge. Our large public dependency snapshot is staged separately for maintainers' review. Those precedents do not constitute permission to publish unverified task proofs, circumvent direct-submission limits, or globally trust the new sources. Keep the main Lake configuration, judge guards, trust allowlists and frozen task statement unchanged. Do not submit an unverified task entry.

The preserved original module names require an appropriate source root when compiling; merely placing the files below Migrated is not an import authorization. An approved task-local relocation into Conjectures would require deliberate module-import path adaptation and then kernel re-verification, notably because module-private names depend on the module path. Do not reuse unmodified oleans under renamed modules.

## Isolated audit recipe (not a claim of a completed replay)

Copy the snapshot to a separate clean review directory. Copy `lakefile.audit.toml.example` to the separate directory's `lakefile.toml`; the example defines only Definitions and WeilConjectures and sets `warn.sorry = true`, does not use the upstream five default targets, and sets only Definitions as the default target. Do not copy this file over the main platform's Lake configuration.

Use the retained exact lean-toolchain and lake-manifest.json as a lock reference; do not run lake update. Obtain the pinned Mathlib cache and confirm the nine dependency pins. Lake may require a local manifest-name normalization to the review package name without changing any dependencies; do not assume the example itself has been run. Build explicit source modules such as `lake build +WeilConjectures.ZetaFunction.TraceFormula`, `lake build +WeilConjectures.ZetaFunction.Weights` and `lake build +WeilConjectures.WeilSheaf.LowerShriekIndependence`. Full proof-body kernel and axiom validation in the new environment is separate.

A source-lexical scan of the exact copied files for standalone sorry, admit, axiom tokens (outside comments and string literals) and explicit warning suppression is recorded in admission-scan.tsv and the JSON report. Lexical token candidates are not soundness verdicts. No broad claim that all source declarations have been reverified; the intended individual trace/weights/compactification roots require fresh trust-0 kernel replay on the approved environment. The independently retained prior proof results admitted only the standard axioms [propext, Classical.choice, Quot.sound] for their checked targets; that does not audit every declaration in this snapshot.

## Files

- Original source trees and public upstream attribution metadata (byte-preserved).
- source-manifest.tsv: original module, upstream relative path, bytes, git blob SHA-1, SHA-256 per .lean source.
- provenance-manifest.tsv: public upstream attribution/lock document hashes.
- LOCK-COMPARISON.json: exact nine public dependency pins.
- admission-scan.tsv and SNAPSHOT-REPORT.json: source-level measurement; not a build receipt.
- lakefile.audit.toml.example: non-active independent review configuration.
