# Contributing to Goldbach Parity Workbench

Thank you for helping improve the Goldbach Spectral Program archive. The repository is both a mathematical research record and a lightweight Lean interface. Mathematical correctness and provenance take priority over closing a task quickly.

## Contribution rules

1. One mathematical claim or one tightly coupled proof obligation per pull request.
2. State the exact theorem, all quantifiers, support restrictions, arithmetic masks, and external assumptions.
3. Include a complete proof or a precise counterexample. A theorem interface, numerical experiment, or passing CI is not a proof.
4. Keep unconditional, RH/GRH-conditional, finite-check, exploratory, audit-pending, no-go, and open claims distinct.
5. Do not change an OPEN or AUDIT-PENDING claim to a proved status without a proof review and an explicit registry update.
6. Preserve the original source and provenance when correcting an earlier derivation. Prefer a dated corrigendum over silently rewriting history.
7. For analytic estimates, list every dyadic, divisor, logarithmic, endpoint, and exceptional-prime loss.
8. For Type-I/II or dispersion arguments, retain all gcd, squarefree, roughness, and unit masks. Prove every modular inverse exists.
9. For a countermodel or NO-GO result, state the exact method class and hypotheses it refutes. Do not present a method-specific obstruction as a universal impossibility theorem.
10. Lean formalization follows the accepted classical proof. Do not add an axiom, sorry, or admit to make a target compile.

## Pull-request expectations

- Explain the exact claim IDs affected.
- Link the source chapter and any external theorem by precise theorem/lemma number.
- Add or update a finite checker only for genuinely finite identities or certificates.
- Update ResearchRegistry, dependency DAG, Open Ledger, and the generated workbench bundle when the mathematical state changes.
- Include the output of the CI workflow and state what CI does not verify.

## Review labels

Use the repository's evidence vocabulary:
EXACT-ALGEBRA, UNCONDITIONAL, CONDITIONAL-ON-RH/GRH, EXPLORATORY-CANDIDATE, AUDIT-PENDING, FINITE-CHECK, NO-GO, OPEN.

If unsure, keep the weaker status and ask for review rather than overclaiming.
