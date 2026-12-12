# Upstream Lean ports for Goldbach

This directory records frozen proposition types, pinned upstream Lean source, and the public tasks that accept each port. These proposition definitions are checkable without importing an upstream project. A proof becomes a reusable project theorem once the corresponding submission passes the repository and platform checks.

Run the target project's Lean toolchain on the proposition files in this directory. For a submission, use the task's assigned module under `lean/Conjectures/Goldbach`, preserve the theorem's statement, run `#print axioms`, and follow the upstream source licence and attribution requirements.

| Source | Port | Upstream Lean | Scope |
|---|---|---|---|
| [Paper](https://arxiv.org/abs/2612.04863) · [pinned Lean source](https://github.com/WestriverOfJLU/goldbach-1745928/blob/70e18424dccaf9bf10046fb1056d89d5220acc25/Goldbach1745928/PackedConvolution.lean) | [L-goldbach-port-packed-convolution](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-port-packed-convolution) | 4.33.0-rc1 | The article's main assembly uses analytic inputs. The selected port is a reusable certificate tool. |
| [Paper](https://arxiv.org/abs/2611.38910) · [pinned Lean source](https://github.com/Visio-Vanitas/buchstab-switching/blob/a477ae933c0384b8a8318d1736e60fd07f865898/1+1/OnePlusOne/Linnik/Reduction.lean) | [L-goldbach-port-linnik-positive-dyadic-padding](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-port-linnik-positive-dyadic-padding) | 4.36.0 | The finite base and the high-range second moment are explicit inputs to the all-range reduction. |
| [Paper](https://arxiv.org/abs/2612.02559) · [pinned Lean source](https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/blob/7403b9ed8d6842ffe3c2a7c703322b8fec0f0d6b/FiniteRange.lean) | [L-goldbach-port-sieve-interval-table-soundness](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-port-sieve-interval-table-soundness) | 4.36.0 | The checked row data and the full analytic finite-range estimate have different proof dependencies. |
| [Paper](https://arxiv.org/abs/2612.04463) · [pinned Lean source](https://github.com/Nero-17/goldbach-below-two/blob/42aa1e5976dce65dc63631490c0f67958089c104/lean/GoldbachBelowTwo/AllEvenExcl/FiniteCells/QuadFiber.lean) | [L-goldbach-port-quadratic-fiber-layer-cake](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-port-quadratic-fiber-layer-cake) | 4.36.0 | The upstream headline wrappers retain analytic hypotheses. This port uses the independently proved layer-cake identity. |
| [Paper](https://zenodo.org/records/24603388) · [pinned Lean source](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/blob/e4aa0464dba2d3c313ac80a23d45e551191ef868/section-4/zenodo-v1-numeric-lean/lean/Section4/ArithmeticSieve.lean) | [L-goldbach-port-ordinary-sieve-positive-support](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-port-ordinary-sieve-positive-support) | 4.30.0 (Section 4 supplement); 4.35.0 (Sections 2–3) | The pinned upstream revision includes a later Section 4 Lean supplement. The port is a local arithmetic result. |
| [Paper](https://hexagonmath.org/2612.01196v1) · [pinned Lean source](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/blob/631ef17a1a11c6d78557cf7d6fc6f5f2a9eeae6e/Conjectures/Goldbach/KcTargetThm15TwoLiouvilleAllN.lean) | [L-goldbach-port-corradi-reflected-three-way](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-port-corradi-reflected-three-way) | 4.36.0 | The integer reflected Liouville and Möbius headline tasks already exist in this repository's task catalogue. |
| [Paper](https://hexagonmath.org/2612.01205v1) · [pinned Lean source](https://github.com/CappuChira/fq-char2-full-chowla-collapse/blob/03a02ca52a0803bdcc7486e4851c4c78e078e468/lean/Char2Chowla/Part12DoubleFrobeniusAndCRTPlancherel.lean) | [L-goldbach-port-char-two-frobenius-cubic-trace](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-port-char-two-frobenius-cubic-trace) | 4.36.0 | The finite-field comparison tools live over characteristic two and keep that hypothesis. |

## Existing reusable results

- [Integer reflected Liouville](https://www.goldbach.tech/?lemma=L-goldbach-binary-chowla-liouville) and [Möbius](https://www.goldbach.tech/?lemma=L-goldbach-binary-chowla-moebius) correlations are already in the catalogue.
- The characteristic-two route already includes [finite-field fibre correlation](https://www.goldbach.tech/?lemma=L-goldbach-f2t-exp2-fibrel1-char2-chowla), [full-space correlation](https://www.goldbach.tech/?lemma=L-goldbach-f2t-exp2-corr-char2-chowla) and [finite-field Liouville correlation](https://www.goldbach.tech/?lemma=L-goldbach-f2t-exp2-liouville-chowla-fq).
- Use the task details and the [verified import index](https://jenkins-hook.goldbach.tech/verified-imports.json) to select accepted modules for new proofs.

## Additional port tasks

| Port | Pinned Lean source |
|---|---|
| [Finite bridge for eighteen positive powers of two](https://www.goldbach.tech/?lemma=L-goldbach-port-linnik-eighteen-empirical-bridge) | [Source](https://github.com/Visio-Vanitas/buchstab-switching/blob/a477ae933c0384b8a8318d1736e60fd07f865898/1+1/OnePlusOne/Linnik/Reduction.lean) |
| [Exceptional pair doubling for reflected correlations](https://www.goldbach.tech/?lemma=L-goldbach-port-corradi-exceptional-doubling) | [Source](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/blob/631ef17a1a11c6d78557cf7d6fc6f5f2a9eeae6e/Conjectures/Goldbach/KcTargetThm15TwoLiouvilleAllN.lean) |
| [Monomial detection for the polynomial residue pairing](https://www.goldbach.tech/?lemma=L-goldbach-port-polynomial-residue-pairing) | [Source](https://github.com/CappuChira/fq-char2-full-chowla-collapse/blob/03a02ca52a0803bdcc7486e4851c4c78e078e468/lean/Char2Chowla/Part12DoubleFrobeniusAndCRTPlancherel.lean) |
| [Mangoldt loss from deleting small-prime chains](https://www.goldbach.tech/?lemma=L-goldbach-port-restore-small-prime-chains) | [Source](https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/blob/7403b9ed8d6842ffe3c2a7c703322b8fec0f0d6b/lean-section4-middle-high/src/ChenSections/LowerOrdinaryProofPruning.lean) |
| [Signed sieve deduction after charging triple terms](https://www.goldbach.tech/?lemma=L-goldbach-port-signed-weight-triple-deduction) | [Source](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/blob/e4aa0464dba2d3c313ac80a23d45e551191ef868/section-4/zenodo-v1-numeric-lean/lean/Section4/WeightedComparison.lean) |
| [Three-level Buchstab expansion on a labelled sieve set, with strict cutoffs and repeated values on distinct labels](https://www.goldbach.tech/?lemma=L-goldbach-port-labelled-three-mark-buchstab) | [Source](https://github.com/WestriverOfJLU/goldbach-1745928/blob/70e18424dccaf9bf10046fb1056d89d5220acc25/Goldbach1745928/Buchstab.lean#L123) |
| [Exact Euler-product identity for Chen's sieve volume and singular factor, retaining the strict cutoff and the above-cutoff bad-prime factors](https://www.goldbach.tech/?lemma=L-goldbach-port-chen-sieve-euler-product-identity) | [Source](https://github.com/Nero-17/goldbach-below-two/blob/42aa1e5976dce65dc63631490c0f67958089c104/lean/GoldbachBelowTwo/Distribution/TransferEuler/Inputs/ProductIdentity.lean#L70) |
| [Exact retained margins for the quadratic Chen sieve](https://www.goldbach.tech/?lemma=L-goldbach-port-chen-quadratic-retained-margins) | [Source](https://github.com/WestriverOfJLU/goldbach-1745928/blob/70e18424dccaf9bf10046fb1056d89d5220acc25/Goldbach1745928/RefinedBound.lean) |
| [Chen count from signed sieve weights](https://www.goldbach.tech/?lemma=L-goldbach-port-chen-signed-weight-count) | [Source](https://github.com/Nero-17/goldbach-below-two/blob/42aa1e5976dce65dc63631490c0f67958089c104/lean/GoldbachBelowTwo/Main/SignedThreshold.lean) |
| [Conditional all-range assembly for eighteen-power Linnik](https://www.goldbach.tech/?lemma=L-goldbach-port-linnik-eighteen-all-range-assembly) | [Source](https://github.com/Visio-Vanitas/buchstab-switching/blob/a477ae933c0384b8a8318d1736e60fd07f865898/1+1/OnePlusOne/Linnik/Reduction.lean) |

## Additional port tasks from the inventory

| Port | Pinned Lean source |
|---|---|
| [L-goldbach-port-finite-sieve-price-tables](https://www.goldbach.tech/?lemma=L-goldbach-port-finite-sieve-price-tables) | [Source](https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/blob/7403b9ed8d6842ffe3c2a7c703322b8fec0f0d6b/FiniteRange.lean) |
| [L-goldbach-port-char-two-monic-frobenius-bijection](https://www.goldbach.tech/?lemma=L-goldbach-port-char-two-monic-frobenius-bijection) | [Source](https://github.com/CappuChira/fq-char2-full-chowla-collapse/blob/14025b636c5397ba9719350473e1b0e2361b17de/lean/Char2Chowla/Part16EndToEndFullSpaceChowla.lean) |
| [L-goldbach-port-polynomial-frequency-fiber-cardinality](https://www.goldbach.tech/?lemma=L-goldbach-port-polynomial-frequency-fiber-cardinality) | [Source](https://github.com/CappuChira/fq-char2-full-chowla-collapse/blob/14025b636c5397ba9719350473e1b0e2361b17de/lean/Char2Chowla/Part12DoubleFrobeniusAndCRTPlancherel.lean) |
| [L-goldbach-port-switched-triple-factorization](https://www.goldbach.tech/?lemma=L-goldbach-port-switched-triple-factorization) | [Source](https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/blob/7403b9ed8d6842ffe3c2a7c703322b8fec0f0d6b/lean-section4-middle-high/src/ChenSections/LowerCounting.lean#L197) |
| [L-goldbach-port-concrete-chen-prime-deduction](https://www.goldbach.tech/?lemma=L-goldbach-port-concrete-chen-prime-deduction) | [Source](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/blob/e4aa0464dba2d3c313ac80a23d45e551191ef868/section-4/zenodo-v1-numeric-lean/lean/Section4/ArithmeticSieve.lean#L280) |
| [L-goldbach-port-modulus-three-bin-factorization](https://www.goldbach.tech/?lemma=L-goldbach-port-modulus-three-bin-factorization) | [Source](https://github.com/WestriverOfJLU/goldbach-1745928/blob/70e18424dccaf9bf10046fb1056d89d5220acc25/Goldbach1745928/ModulusFactorization.lean#L124) |
| [L-goldbach-port-odd-double-harmonic-denominator](https://www.goldbach.tech/?lemma=L-goldbach-port-odd-double-harmonic-denominator) | [Source](https://github.com/Nero-17/goldbach-below-two/blob/42aa1e5976dce65dc63631490c0f67958089c104/lean/GoldbachBelowTwo/Analytic/AllEvenOddHarmonic.lean#L201) |

## Pinned source inventory

Use `upstreams.json` to populate a directory of Git checkouts named by its `checkout` fields. The index reads the recorded commits directly, so checkout branch changes do not affect the result. It scans the paper-specific trees listed in the manifest and omits unrelated branches, external dependencies, and finite-range checkpoints that duplicate the active sources.

```sh
python research/paper-ports/inventory.py /path/to/upstreams /path/to/output
```

The output contains one tab-separated file per source, with the source path, line, declaration kind, and name. [Inventory counts](inventory-summary.json) cover named public theorem and lemma candidates found by the source scanner. Lean-generated declarations and unnamed examples are outside this inventory. Candidate counts include repeated names in distinct components and declarations that may already exist in Mathlib or the platform. Proof verification and mathematical deduplication happen when a candidate is turned into an import task.
