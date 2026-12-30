# Local research progress snapshot

This directory records the local studies under `/home/azureuser/projects/goldbach/` that are ready to be cited by the crowdsourced Goldbach project. It preserves the scope of each result. Conditional theorems, finite checks, and numerical experiments remain research evidence until their missing analytic inputs and the repository's verification requirements are satisfied.

The snapshot covers four lines of work.

- `conditional-goldbach-lean` formalizes a central-prime consequence of the analytic hypothesis `WeakS` and records an independent audit of the stated interfaces.
- `grh-lean` provides the GRH reduction entry used by the conditional route.
- `twin-prime-spectrum` studies fixed gaps and a Dirichlet-GRH reduction for the gap-180 criterion. The required signed zero-window estimate remains open.
- `weak-S` records the major-arc and minor-arc decomposition for a fixed weight. The per-target signed minor-arc estimate remains open.

The exact source revisions, hashes, and replay commands are in `manifest.json`. This snapshot is documentation and provenance. It does not add a published gap or a verified import.

## Review note (2026-12-12)

Checked against the public revision `c55db645` (current `main` tip). That tree pins Lean `4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` in `formalization/lean-toolchain` and `formalization/lake-manifest.json`, not the 4.36 environment recorded for the conditional entry (that reflects the private verification tree). The listed `formalization/ConditionalGoldbach/Proofs/WeakS.lean` is absent at that revision: the `Proofs` subtree enumerates 248 `.lean` files with no `WeakS.lean` and the single-file endpoint returns 404, so its registered sha256 is not reproducible, while `final-comparison.json` does match. A reviewer-side reconstruction of the stated `WeakS` layer compiles under the public pin with `#print axioms` = `[propext, Classical.choice, Quot.sound]`, but `WeakS c h` is equivalent to `HypothesisS (√c·h)` because the zero-free width is homogeneous of degree two in `h`; this entry therefore adds no provable instance. See `public_pin` and `absent_at_revision` in `manifest.json`.
