# Coverage of a certified ladder of Goldbach segments

A segmented Goldbach verifier does not check every even integer at once: it certifies a base
interval `[4, B]` and then a finite list of contiguous blocks. The registered task
`L-goldbach-segmented-ladder-coverage` states that this description is complete — a certified
base interval together with a chain of certified blocks covers every even integer up to the
last endpoint, and each covered even integer is simultaneously a sum of two primes and the
centre of a strictly positive log-weighted convolution. This note supplies a complete proof,
`GoldbachResearch.segmented_ladder_coverage`, using only `Mathlib`.

The endpoints are stored as the list `B :: ends`. Neighbouring entries `lo, hi` of this list
carry the certificate `lo ≤ hi ∧ ∀ n, lo < n → n ≤ hi → Even n → G n`, where `G n` says that
`n` is a sum of two primes. The proof walks the list: if `n` lies at or below the current left
endpoint it is covered by the base certificate, and otherwise the current link covers it.
When the goal moves past the current endpoint, the certificate of that link becomes the new
base certificate for the induction, and `List.getLastD` descends to the last right endpoint.

The positivity half is where the log weights enter. If `n = p + q` with `p, q` prime, then
`w p * w (n - p) = log p * log q > 0` because both primes exceed one, while every other summand
`w i * w (n - i)` is a product of two nonnegative factors; a single positive summand therefore
makes the whole convolution positive. No parity hypothesis on `p` or `q` is needed, and the
argument does not depend on how the block certificates were produced, so it composes with any
segmented verifier that emits such a ladder.

[Route definition](../problems/goldbach/routes/effective-threshold-bridge/route.json) · [Lean proof](./SegmentedLadderCoverage.lean)
