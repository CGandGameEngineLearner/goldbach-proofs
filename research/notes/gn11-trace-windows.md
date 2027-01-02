# Two signed traces for the same Goldbach target

Research note on [GN11](https://www.goldbach.tech/api/task?lemma=L-goldbach-gn11-opposite-elliptic-traces), statement hash `32a0ac0a9ff5bef922f8c565fd40604d34ed1bdb800addad94dabe299a49cea5`. The universal quantifier over even $n\ge16384$ remains open.

| Evidence | Scope |
|---|---|
| [Lean](Gn11TraceWindows.lean), `positive_proportion` | From the marginal angle law, a positive fraction of targets in every sufficiently large fixed relative window admit many witnesses for **both** signs near the midpoint. |
| [Analytic argument](gn11-almost-all.md) | Twisted symmetric powers give every fixed logarithmic saving in the number of exceptions, even in logarithmically narrowing prime windows. This proof is on paper. |
| [Finite computation](gn11-finite.cpp) | Every even target from 16,384 to 4,194,304 inclusive has both signs. This check is independent of the asymptotic proofs. |

## The Lean statement

For prime $q$ let $a_q$ be $q$ minus the number of affine points of $y^2=x^3+x+1$ over the field of $q$ elements. Write $D(n)$ for the task's gcd. In `OppositeTraces` the main result has the following quantifiers.

* Assume `AngleLaw` as specified below. Fix **any** $r\in\mathbf N$.
* There are $\delta,c>0$ such that for **every sufficiently large** natural $Y$ at least $cY$ distinct even $n\ge16384$ in $(rY/(r+1),Y]$ have the following property.
* For **each** $s\in\{1,-1\}$ there is a set of at least $\delta n/\log^2 n$ different primes $q$ for which $n-q$ is prime and

$$
n<2q,\qquad r(2q-n)\le n,\qquad q\mid D(n),\qquad
\lfloor\sqrt q\rfloor<s a_q .
$$

The constants and threshold may depend on $r$. The statement `dyadic_GN11` gives the task's witness form for $(Y/2,Y]$.

### Where the arithmetic enters

1. `divisor_iff` gives, unconditionally for any prime $q$, the equivalence between $q\mid D(n)$ and $n=p+q$ with $3\le p<q$ prime. A prime in the first product must be bigger than $n/2$. If it divides a factor $n-p$ in the second product, that positive multiple is smaller than $2q$.
2. `count_eq` compares the filtered square of natural representatives with the affine point set over `ZMod q`. Since a prime cannot be a square, for integral traces the strict integer-root test agrees with the corresponding closed angular test. The intervals are $[0,\pi/3]$ and $[2\pi/3,\pi]$. Both have mass $1/3-\sqrt3/(4\pi)>1/6$.
3. `tails` and the ordinary prime number theorem give the needed count of primes of each type in each fixed proportional band. There is no progression or independence hypothesis here.

### Why the two signs meet

For a sufficiently large fixed $k>r$, take $k$ rows, $0\le i<k$. Write $b_i=6(k^2+k)+2i$. In row $i$ take pairs $(a^-,a^+)$ with the two signs in $(b_ix,(b_i+1)x]$ and $((b_i+1)x,(b_i+2)x]$ respectively. Group the pairs by $d=a^+-a^-\in[1,2x]$. Multiply each bucket count by $\log^2 x$, writing $w_i(d)$ for its weight.

Each row has weight at least $x^2/36$ for large $x$. Cauchy–Schwarz gives

$$
\sum_{i,j,d}w_i(d)w_j(d)\ \ge\ k^2x^3/2592 .
$$

The uniform estimate `ShiftedPrimeBand.upper` bounds $w_i(d)$ by a constant times $x S(d)$, with $S(d)=\prod_{\ell\mid d,\ \ell>2}(1+1/(\ell-2))$ over primes. The fourth moment of $S$ has bounded average. Indeed each fourth power factor is at most $1+45/\ell$. Expand over squarefree divisors and average the divisibility indicators to get a bound by $\prod_\ell(1+45/\ell^2)$. This controls the diagonal by $O(kx^3)$ with an absolute constant. Hence `cross_mass` gives $i<j$ with cross weight at least $x^3/5184$.

Take one pair $a$ in the earlier row and one $b$ in the later row with equal differences. The key step is

$$
 n=a^-+b^+=a^++b^- .
$$

The **larger** prime is from the later row in both decompositions. The triple $(n,b^+,b^-)$ recovers the original matched pair and $d$ uniquely. The inequalities in `splice` give $(2q-n)^2\le nx$ for each larger prime, and put $n$ between $12(k^2+k)x$ and $(12(k^2+k)+4k)x$.

The sum of the products of the two normalized representation counts is therefore at least $x^3/5184$. The central Selberg bound controls each count by $O_k(x S(n))$. Discarding $n$ where either count falls below a small fixed multiple of $x$ costs at most $x^3/10368$ by the first moment bound. Applying Cauchy–Schwarz again, using the fourth moment for the sum of squared products, leaves $\gg_k x$ distinct targets. Choosing $x=\lfloor Y/(12(k^2+k)+4k)\rfloor$ gives the claimed windows.

## Inputs and reproduction

The [angle field in L062](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c0df45f1b1a0bc9425bb59ee0438a7729f1f6b9f/lean/Conjectures/Bsd/PortErStripZeroFree/L062.lean#L258) and [first example in L118](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c0df45f1b1a0bc9425bb59ee0438a7729f1f6b9f/lean/Conjectures/Bsd/PortErStripZeroFree/L118.lean#L349) supply the interface used here. See the [upstream statement](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Statement/EllipticCurves.lean) and the [GLN migration](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/16568). The local verification compared the angle proposition directly and tested its literal specialization. It did not rebuild the full GLN chain. With that chain available the intended specialization is

```lean
import Gn11TraceWindows
import Conjectures.Bsd.PortErStripZeroFree.L118

example : OppositeTraces.AngleLaw :=
  GaussianFoundations.Fourth.first_example.angles

#check OppositeTraces.positive_proportion GaussianFoundations.Fourth.first_example.angles
```

The shifted-difference argument adapts [CentralSieveUpper](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c0df45f1b1a0bc9425bb59ee0438a7729f1f6b9f/lean/Conjectures/Goldbach/CentralSieveUpper.lean), which credits [OpenAI's finite Selberg sieve](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/EgyptianFractions), Apache 2.0. The shift changes the local congruences, the interval and the required uniformity. `actual_sieve` also uses the original central estimate directly.

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the repository's `lean` directory with Mathlib prepared, use an isolated output directory.

```sh
d=$(mktemp -d)
mkdir -p "$d/Conjectures/Goldbach"
lake env lean -o "$d/Conjectures/Goldbach/CentralSieveUpper.olean" \
  Conjectures/Goldbach/CentralSieveUpper.lean
cp ../research/notes/Gn11TraceWindows.lean "$d/"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"
  lean --root="$1" -DwarningAsError=true -o "$1/Gn11TraceWindows.olean" "$1/Gn11TraceWindows.lean"' sh "$d"
cat > "$d/Audit.lean" <<'EOF'
import Gn11TraceWindows
#print axioms OppositeTraces.divisor_iff
#print axioms OppositeTraces.positive_proportion
#print axioms OppositeTraces.dyadic_GN11
#print axioms OppositeTraces.Quartic.count_bound
EOF
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" "$1/Audit.lean"' sh "$d"
```

The explicit analytic hypothesis remains visible in the theorem types. The audit returned only `propext`, `Classical.choice` and `Quot.sound`.

## Finite check

From this note's directory run

```sh
g++ -std=c++17 -O3 -pthread gn11-finite.cpp -o gn11-finite
./gn11-finite 4194304 6
```

The program counts every $y$ giving each quadratic residue and visits the cubic values by forward differences. For $t=s a_q$ it tests $t>0$ and $t^2>q$ in signed 64-bit arithmetic. It enumerates odd primes $3\le p<q$ and increments the histogram at $p+q$ once per qualifying $q$. The divisor equivalence avoids forming the large products.

| Sign | Even targets | Missing | Minimum witnesses | First minimizer |
|---|---:|---:|---:|---:|
| $+1$ | 2,088,961 | 0 | 15 | 17,288 |
| $-1$ | 2,088,961 | 0 | 14 | 16,418 |

The program prints all witnesses at the first minimizers. This bound has no connection to the unspecified asymptotic threshold.

## 中文摘要

两个符号必须在同一个偶数上出现。形式化部分把两组差相等的素数交叉相加，使较大素数分别带正迹和负迹。给定上游的角分布定理，任意固定相对宽度的充分大区间都有正比例的偶数满足要求，而且每个符号都有很多表示。另附的纸面推导使用对称幂在算术级数上的估计，对任意固定的 $A>0$ 把例外数压到 $O_A(X/\log^A X)$。有限核验覆盖到 4,194,304。更大范围仍可能有个别例外，原题尚未解决。
