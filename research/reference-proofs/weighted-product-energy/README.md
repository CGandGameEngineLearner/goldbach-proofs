# Weighted collisions of integer products

Let $A,B$ be finite sets of positive integers, with real weights $f$ and $g$. Write $K$ for an upper bound on the number of divisors of any product in $AB$. Then

$$
\sum_{n\in AB}\left(\sum_{ab=n} f(a)g(b)\right)^2
\le K\left(\sum_{a\in A}f(a)^2\right)\left(\sum_{b\in B}g(b)^2\right).
$$

All factor pairs in the inner sum belong to $A\times B$ and are ordered. For each $n>0$, the first factor is a divisor and determines the second. Cauchy–Schwarz on that fiber costs at most $\tau(n)$. The fibers partition the rectangle, so adding their squared weights gives the inequality. The Lean proof also allows an arbitrary subset of pairs and weights that depend on both coordinates. The positive-product hypothesis matters because a zero product can have arbitrarily many factorizations.

### A ratio-counting application

Suppose a count is grouped by the label $a/b$. For separable weights, its squared mass over the attained ratios is *exactly* the squared mass over the attained products in the display. Indeed, expanding the first square gives $a/b=a'/b'$ exactly when $ab'=a'b$. Exchanging $b$ and $b'$ preserves the four-factor weight and turns this into the product collision. For unit weights on $A=B=\{1,2,4\}$ the multiplicities of the five products are $1,2,3,2,1$ and their squares sum to $19$. The five attained ratios give the same sum. The formal declarations below prove the product estimate. The variable exchange gives the ratio interpretation on paper.

| Lean declaration | Statement |
| --- | --- |
| `CrossedDivisor.fiber_card` | Cardinality bound for one nonzero product in a finite set of ordered pairs |
| `CrossedDivisor.square_mass` | Sum of squares for arbitrary real weights on those pairs |
| `CrossedDivisor.product_energy` | Factorized right-hand side for separable weights on a rectangle |

### Replay

Use the repository's locked Lean project with its Mathlib cache installed. From the repository root in a POSIX shell, run

```sh
cd lean
src="$(cd ../research/reference-proofs/weighted-product-energy && pwd)"
out="$(mktemp -d)"
export LEAN_PATH="$out"
for dep in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
    if [ -d "$dep" ]; then LEAN_PATH="$LEAN_PATH:$dep"; fi
done
lean --trust=0 --root="$src" -o "$out/CrossedDivisor.olean" "$src/CrossedDivisor.lean" &&
    lean --trust=0 --root="$src" "$src/Check.lean"
```

[Check.lean](Check.lean) imports the compiled module in a fresh process, applies the rectangular bound, and prints the axioms of all three declarations. Tested with Lean `4.36.0` (compiler `611c117b`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All three report only `propext`, `Classical.choice`, and `Quot.sound`. The estimate controls coincidences of the recorded product or ratio. Controlling coincidences after that label is discarded requires a further estimate.
