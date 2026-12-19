# What the remaining nonsquarefree-modulus estimate would imply

The second premise of the accepted reduction for the nonsquarefree part of the level-$3/5$ problem is strong enough to yield a worst-residue estimate over **all** moduli up to $X^{3/5}/4$. In particular, it would give every exponent of distribution strictly below $3/5$. This is a conditional consequence of the premise. The small-square-divisor estimate itself remains the analytic input. [Frozen reduction, second premise](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ed11bb4a8a5568d1e87ce6e5aef6c48812c001d1/lean/Conjectures/Cuts/Cut1cc83cafa36016d286154ff7.lean#L17)

For an integer $X\ge 1$, let
$$
\psi_X(a;q)=\sum_{\substack{1\le n\le X\\n\equiv a\pmod q}}\Lambda(n),\qquad
E_X(q)=\max_{(a,q)=1}\left|\psi_X(a;q)-\frac{X}{\varphi(q)}\right|
\quad(q\ge1).
$$
Here the maximum ranges over residue classes. For each $A>0$, set $Q=\lfloor X^{3/5}\rfloor$, $L=\lceil(\log X)^{A+2}\rceil$, and let $S_X$ be the nonsquarefree $q\in[1,Q]$ with $d^2\mid q\Longrightarrow d\le L$. For sufficiently large $X$, we have $L\ge2$. Task `79a7f66417016c67f2ca8c79` asserts $\sum_{q\in S_X}E_X(q)\ll_A X/(\log X)^A$. Its original existential majorant formulation gives this immediately by restricting the pointwise bound to the finite set of reduced classes.

### Odd squarefree moduli

If $r$ is odd and squarefree and $1\le r\le Q/4$, then $4r\in S_X$. The exponent of 2 in $4r$ is exactly 2, and each odd prime occurs at most once. Thus the only positive square divisors are 1 and 4. For any reduced class $a\bmod r$, the odd elements in that class form exactly two reduced classes modulo $4r$. The Chinese remainder theorem describes their representatives $b_1,b_3$ by
$$
b_i\equiv a\pmod r,\qquad b_i\equiv i\pmod4,\qquad i\in\{1,3\}.
$$
The two classes are disjoint. Their members are coprime to $4r$ because they are odd and coprime to $r$. This also works at $r=1$, for which the original class contains every integer. Counting only integers in the same closed interval $[1,X]$ gives the exact identity
$$
\psi_X(a;r)=\psi_X(b_1;4r)+\psi_X(b_3;4r)+R_X(a;r),\qquad
0\le R_X(a;r)\le\lfloor\log_2 X\rfloor\log2\le\log X .
$$
Indeed an even $n$ with $\Lambda(n)>0$ must equal $2^k$ for an integer $k\ge1$. The upper bound counts all such powers up to $X$, including $X$ if it is a power of 2. The main terms add exactly since $\varphi(4r)=2\varphi(r)$. Hence $E_X(r)\le2E_X(4r)+\log X$. The map $r\mapsto4r$ is injective, so
$$
\sum_{\substack{r\le Q/4\\r\ \mathrm{odd,\ squarefree}}} E_X(r)
\le 2\sum_{q\in S_X}E_X(q)+(Q/4)\log X .
$$

### Even squarefree and nonsquarefree moduli

An even squarefree modulus is $2r$ with $r$ odd and squarefree. A reduced class $a\bmod2r$ consists of the odd members of its reduction modulo $r$. Also $\varphi(2r)=\varphi(r)$. Subtracting the even mass therefore gives $E_X(2r)\le E_X(r)+\log X$. For $2r\le Q/4$ we have $r\le Q/8$, so the preceding odd-modulus bound applies. Together, both squarefree contributions cost at most $4\sum_{q\in S_X}E_X(q)+O(Q\log X)$. This last error is $O_A(X/(\log X)^A)$ since $Q\le X^{3/5}$.

Among the nonsquarefree moduli up to $Q/4$, those with small square divisors belong to $S_X$. For the rest, the accepted first premise of the reduction bounds every class error by $6X\log X/q$ for $1\le q\le X$. Its sum over moduli having a square divisor $d^2$ with $d>L$ is at most $12X(\log X)^2/L$. Inserting the chosen $L$ completes the sum over the remaining nonsquarefree moduli. [Accepted large-square-divisor bound](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ed11bb4a8a5568d1e87ce6e5aef6c48812c001d1/lean/Conjectures/Cuts/Taska9bd12d612935d50939c1bca.lean#L258)

Combining the three contributions proves
$$
\sum_{q\le X^{3/5}/4}E_X(q)\ll_A X/(\log X)^A .
$$
For integer $q$, the cutoff is equivalent to $4q\le\lfloor X^{3/5}\rfloor$. For each fixed $\sigma<3/5$ we eventually have $X^\sigma\le X^{3/5}/4$. This argument leaves the squarefree moduli in $(X^{3/5}/4,X^{3/5}]$ uncovered at the full endpoint.

The library's unconditional Bombieri–Vinogradov estimate reaches $X^{1/2}/(\log X)^b$. Maynard's large-modulus results impose factorability conditions on the weights or factor-size conditions on the moduli, depending on the formulation. Those restrictions matter when comparing the above sum of worst-class absolute errors with a published distribution exponent. [Library BV statement](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ed11bb4a8a5568d1e87ce6e5aef6c48812c001d1/lean/Conjectures/TwinPrimes/UnconditionalShort.lean#L4052) · [Maynard, well-factorable estimates](https://arxiv.org/abs/2006.07088) · [Maynard, uniform residue classes](https://arxiv.org/abs/2006.08250)

### Formal coverage

The progression and finite-sum proofs give
$$
\sum_{1\le q\le Q/4}E_X(q)\le 5\,\mathrm{smallBudget}+12X(\log X)^2/L+Q\log X .
$$
This holds for $1\le Q\le X$, $L\ge2$ and the stated finite budgets. [Progression estimates](ModulusLift.lean) · [Finite summation](ModulusSum.lean)

The theorem `sum_worst_quarter_distribution` takes the frozen small-square-divisor premise and invokes the proved large-square-divisor bound. If $C$ is the constant in the premise for $A>0$, the theorem gives $5C+13$ for all sufficiently large $X$. The ceiling pays for the large-square tail, and $(\log X)^{A+1}\le X^{2/5}$ eventually absorbs $Q\log X$. The theorem `sum_worst_subcritical_distribution` uses $X^{3/5-\sigma}\ge4$ to obtain the same bound through $\lfloor X^\sigma\rfloor$ for every fixed real $\sigma<3/5$. The starting threshold can depend on $A$ and $\sigma$. [Distribution theorems](ModulusDistribution.lean)

To check all three files from the repository's `lean/` directory with the pinned toolchain and mathlib cache, run the following command.

```sh
lake env sh -ec '
  build=$(mktemp -d)
  mkdir -p "$build/Conjectures/Cuts"
  export LEAN_PATH="$build:$LEAN_PATH"
  large=Conjectures/Cuts/Taska9bd12d612935d50939c1bca
  lean -o "$build/$large.olean" "$large.lean"
  cd ../research/notes
  lean -o "$build/ModulusLift.olean" ModulusLift.lean
  lean -o "$build/ModulusSum.olean" ModulusSum.lean
  lean ModulusDistribution.lean
'
```
