# Attribution and source provenance

The original mathematical proof and Lean formalization are due to **Teng Zhang (张腾)**:
- [A proof of the Erdős–Herzog–Piranian lemniscate conjecture, arXiv:2611.12830](https://arxiv.org/abs/2611.12830)
- [Original Lean repository at the pinned revision](https://github.com/zhangteng2000/ehp-lemniscate-verification-20261108/tree/f40d41fa0a73b47d19f36574ed06c0fab387b5f1)
- Revision: `f40d41fa0a73b47d19f36574ed06c0fab387b5f1`

Local contributions are the compatibility port to Lean 4.36.0 and pinned Mathlib, the bridges and frozen task wrapper, and the replay tooling. The port retains the upstream argument and certificates; it does not claim a new mathematical proof or ownership of the upstream work. [`compatibility-provenance.json`](compatibility-provenance.json) records the original and ported byte digests of all changed upstream files; the remaining upstream Lean files are byte-identical to the pinned revision.

Teng Zhang authorized use, adaptation, and redistribution of the pinned source for this task with attribution. This task-scoped permission is not a blanket license and this review directory does not grant additional downstream rights in upstream work.
