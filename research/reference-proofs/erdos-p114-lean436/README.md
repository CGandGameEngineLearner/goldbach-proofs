# Erdős #114: Lean 4.36 port for manual review

**Task:** [L-erdos-p114](https://www.goldbach.tech/?lemma=L-erdos-p114) · Erdős desk  
**Frozen declaration:** [`Conjectures.Erdos.P114`](Conjectures/Erdos/P114.lean)

For every monic complex polynomial of positive degree `n`, the one-dimensional Hausdorff measure of its unit lemniscate is at most that of the model `z^n - 1`. This is the frozen length inequality. The entry does not add hypotheses or claim equality classification.

The mathematical proof and original Lean formalization are by **Teng Zhang (张腾)**. This reference directory contributes a Lean 4.36 compatibility port, bridges to the platform declaration, and replay instructions. See [source attribution and exact upstream revision](SOURCES.md).

## What was checked locally

- Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and the other pinned baseline packages in [`packages.lock.json`](packages.lock.json).
- The production port compiled 4,539 pinned-upstream modules and its ten local bridge/adapter files with strict warnings. A separate strict Lean process, reusing those compiled dependencies, compiled the named entry and independently checked its definitional equality to the literal frozen proposition. Both entry points depended only on `propext`, `Classical.choice`, and `Quot.sound`.
- A separate fresh-candidate-object cold replay passed its first 16 modules and stopped at the configured time budget. A full independent cold replay and LECK replay are not claimed.

## Request

The directory has 4,551 Lean sources (56,405,958 source bytes), beyond standard proof-package limits. This is a stand-alone reference payload for **manual review**, not an ordinary CLI submission or a platform verdict. It does not edit the formal task catalogue, main Lean configuration, trusted imports or CI. Please advise whether and how to independently replay this proof and register the result, with upstream attribution preserved.

Start with [the replay guide](REPLAY.md), [the byte manifest](SOURCE.sha256), and [the independent audit](IndependentAudit.lean).
