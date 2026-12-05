# Formalization Handoff

## Principle

The project is classical-mathematics-first. Lean is a downstream verification layer, not a substitute for missing analytic arguments. Community contributors should reverse-engineer formal proofs from accepted, self-contained mathematical statements.

## Toolchain

- Lean toolchain: leanprover/lean4:v4.16.0
- Lake project: lakefile.toml
- Current Lean layer intentionally avoids Mathlib.
- Before integrating with any external Lean formalization repository, compare its exact Lean and Mathlib versions. Do not assume compatibility from a similar module name.

## Registry distinction

- ResearchRegistry: all claims and obligations in data/claim_registry.json.
- FormalizationRegistry: the curated Lean-facing subset listed in data/claim_registry.json and assembled in lean/GoldbachParity/Statements.lean.
- OpenObligationRegistry: unresolved tasks in data/open_ledger.json.

The Lean formalization registry is not expected to have the same size as the full research registry.

## Suitable for early formalization

1. Exact finite rational identities and the sliver polygon corner (`497/950`, `69/190`, `1621/1900`, `1773/1900`).
2. The truncated Möbius Heath–Brown identity and outer $\mu^2(ab)$ conditioning in `docs/rounds/R8_Heath_Brown_TypeII_Coefficient_Recovery.md`.
3. Proposition 8.1 universal CRT inverse legality on conditioned squarefree coprime support and Ramanujan-sum local identities.
4. Finite divisor and convolution identities.
5. Exact status locks and registry consistency.

## Not ready to formalize as proved

- Theorem 2A-SHARP: classical proof remains under Dirichlet GRH and `AUDIT-PENDING`.
- Theorem 2B: full nonzero-frequency triple-Poisson/Weil Kloosterman assembly (`R8-2B-CRT-NONZERO`) and the Round 7 restricted bridge remain `OPEN`; Theorem 2B remains `AUDIT-PENDING`.
- Binary Goldbach: `OPEN`.

An interface may be added for an open theorem only if it is explicitly conditional on named proof obligations. Do not encode an open analytic estimate as an axiom.

## Required handoff package

For each accepted theorem, provide:
- complete definitions and quantifiers;
- exact support and mask conditions;
- all local identities and constants;
- proof broken into reusable lemmas;
- exact external references;
- finite checks separated from asymptotic proof;
- known failure modes and open extensions.
