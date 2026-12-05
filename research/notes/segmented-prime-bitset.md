# A verified segmented prime-pair bitset

The `arc-budget` route needs a segmented sieve step that turns a primality bitmap into a
bitmap of even targets with a prime pair. The registered task
`L-goldbach-segmented-prime-bitset` asks for exactly this soundness and completeness
property: if `bits` certifies primality on the segment `[lo, lo + j]` and `ps` is a list of
primes, then bit `j` of the folded shift-or word `ps.foldl (fun acc p => acc ||| (bits <<< p)) 0`
is set exactly when `lo + j` is `p + q` with `p ∈ ps` prime and `lo ≤ q`. This note supplies a
complete proof, `GoldbachResearch.segmented_prime_bitset`, using only `Mathlib`.

The proof folds bitwise ors of shifted copies of the bitmap. For a single shift, Mathlib's
`Nat.testBit_shiftLeft` gives
$$(bits \lll p).\mathrm{testBit}\ j = (j \ge p) \wedge bits.\mathrm{testBit}\ (j-p),$$
so bit `j` is set exactly when `j ≥ p` and `lo + (j - p)` is prime. Inducting over `ps`
(the private lemma `foldl_or_testBit`) shows that after the fold, bit `j` is set exactly when
some `p ∈ ps` has `j ≥ p` and `lo + (j - p)` prime. Writing `q = lo + (j - p)` finishes both
directions: `p + q = lo + j` and `lo ≤ q` hold precisely when `p ≤ j`.

The argument is purely combinatorial — it uses only `Nat.testBit_or`,
`Nat.testBit_shiftLeft` and `Nat.zero_testBit` — so it applies to any bitmap that is correct
on the segment, without assuming how that bitmap was produced. Its only hypotheses are the
two given ones, and it therefore composes with any certified prime table the route supplies.

[Route definition](../problems/goldbach/routes/arc-budget/route.json) · [Lean proof](./SegmentedPrimeBitset.lean)
