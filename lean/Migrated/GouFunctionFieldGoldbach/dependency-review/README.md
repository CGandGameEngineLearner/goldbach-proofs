# Task-scoped public dependency review

Independent source-only review for L-goldbach-gou-function-field-goldbach. No proof submission, generated build/cache files, or changes to platform Lake/judge/trust configuration are included.

Two independent, pinned source roots:

- WeilConjectures-1a6c677: 17,471 Lean sources, 175,611,282 bytes; source root is the snapshot directory with an additional Comparator source root for the public Weil.Definitions module.
- NYLL-62bbd45: 1,711 Lean sources, 15,014,945 bytes; source root is the snapshot directory. The module tree is case-sensitive Nyll/ (not NYLL/). Original source/module bytes are unchanged.

The union of the 220 publicly requested direct roots and their transitive full-file closure was measured, using both fixed Git trees, with no unresolved non-platform import. The 2,260 platform module names (from Lean and the nine pinned packages) are recorded separately, not copied. The independent import scan matched 19,182 source modules, bytes, Git blob hashes and SHA-256 hashes; all copied source modules are reachable from the public roots. No cross-package import edge was detected. The sorry/admit/axiom lexical scan produced zero candidates, not a Lean kernel certificate.

Review requirements:

1. Verify the source-manifest.tsv and provenance-manifest.tsv for each library; preserve the original LICENSE/NOTICE and subsidiary notices.
2. The archived upstream Lake configuration is metadata only. For isolated review, copy each snapshot into its own fresh review workspace. Use lakefile.audit.toml.example as a starting point, normalize manifest package-name metadata if needed, keep the exact nine package pins, and avoid lake update. Enable sorry warnings. Do not use the upstream Challenge/Solution or LeanEval targets.
3. Explicitly build the requested module roots (for example, lake build +WeilConjectures.ZetaFunction.TraceFormula; lake build +Nyll.EtaleCohomology.Classical.Adic). A source-only audit is not a completed compilation or isolated kernel verification; check proof bodies, relevant axioms and actual dependencies within the approved environment.
4. The task-local source roots and import allowlists require an official review decision. Merely placing files below Migrated does not authorize imports. If namespaces or module paths change, perform fresh source adaptation and build/recheck every affected declaration; renamed .olean files are not interchangeable. No global whitelist or trust-policy change is requested.

The historical #12599 intake deadline and 2GiB unpacked archive limit are not evidence of a current intake window or approval. Please obtain current maintainer instructions.
