# Which targets Mitsui's theorems cover in $\mathbb Z[\sqrt2]$

Every sufficiently large-norm totally positive **odd** target is a sum of three totally positive prime elements by Mitsui's Theorem 10.1. Among the **even** targets in the embedding box $A(X)$, the number lacking such a representation is $o(X^2)$ by Theorem 11.1 and the translation below. The remaining question in `L-goldbach-zsqrt2-totally-positive-ternary` is whether its even exceptions have bounded norm. [Mitsui II, Theorem 10.1, pp. 360–361](https://www.jstage.jst.go.jp/article/jmath1948/12/4/12_4_325/_pdf/-char/en#page=36) [Theorem 11.1, pp. 371–372](https://www.jstage.jst.go.jp/article/jmath1948/12/4/12_4_325/_pdf/-char/en#page=47)

## The odd targets

Mitsui calls an algebraic integer prime when its principal ideal is prime. In Part II, equations (4.1)–(4.4) count ordered tuples of prime **elements** with bounded embeddings. Multiplying every summand and the target by the same totally positive unit gives a bijection of the corresponding tuples. This justifies his normalization of the target embeddings to a common scale comparable to $N(z)^{1/[K:\mathbb Q]}$. The resulting statement applies across the full positive unit orbit of each target. [Mitsui I, p. 291](https://www.jstage.jst.go.jp/article/jmath1948/12/3/12_3_290/_pdf/-char/en#page=2) [Mitsui II, pp. 325–326](https://www.jstage.jst.go.jp/article/jmath1948/12/4/12_4_325/_pdf/-char/en#page=1)

Here $\mathcal O_K=\mathbb Z[\sqrt2]$. The quotient by $(\sqrt2)$ is $\mathbb F_2$. Every norm-two prime ideal contains $2=(\sqrt2)^2$, hence contains $(\sqrt2)$ and equals it. For $s=3$ the local condition in Theorem 10.1 is therefore $\sqrt2\nmid z$. In that case Mitsui gives a uniform positive lower bound for the singular series. Its main term dominates the error as $N(z)\to\infty$. The vanishing singular series on even targets leaves their pointwise ternary question open. [Mitsui II, pp. 360–361](https://www.jstage.jst.go.jp/article/jmath1948/12/4/12_4_325/_pdf/-char/en#page=36)

## The even targets

Write $\sigma_\pm(a+b\sqrt2)=a\pm b\sqrt2$ and let $A(X)$ consist of the algebraic integers with both embeddings in $(0,X]$. This is Mitsui's counting region in the totally real quadratic case. Let $E_2(X)$ count its even targets lacking a sum of two totally positive primes, and $E_3(X)$ its even targets lacking a sum of three. Theorem 11.1 gives even two-prime representations with odd prime summands outside an exceptional set of size $o(X^2)$, so $E_2(X)=o(X^2)$. A norm window can contain infinitely many individual exceptions. For example, $6(3+2\sqrt2)^k$ for $k\in\mathbb Z$ all have norm 36 and inherit the obstruction at 6 by multiplication by a totally positive unit. [Mitsui II, definition of $A(X)$, p. 364](https://www.jstage.jst.go.jp/article/jmath1948/12/4/12_4_325/_pdf/-char/en#page=40) [Theorem 11.1 and its even-target denominator, pp. 371–372](https://www.jstage.jst.go.jp/article/jmath1948/12/4/12_4_325/_pdf/-char/en#page=47)

For integral $X\ge0$ the finite counts satisfy

$$ E_3(X)\le E_2(X)+8(X+1). $$

Remove the totally positive prime $u=2+\sqrt2$ whenever both embeddings of $z$ exceed 4. The even element $z-u$ remains in $A(X)$, since $0<\sigma_\pm(u)<4$. A binary representation of $z-u$ extends to a ternary one of $z$. Distinct interior exceptions therefore give distinct binary exceptions.

It remains to count each strip $0<\sigma_\pm(z)\le4$ inside $A(X)$. A point $z=a+b\sqrt2$ in either strip is determined by $(a,b\bmod4)$. Two distinct $b$ in the same residue class differ by at least 4, moving the chosen embedding by at least $4\sqrt2$. The interval defining the strip has length 4. Since $0\le a\le X$, each strip contains at most $4(X+1)$ points. For $k=\lfloor X/8\rfloor$, the even elements $2(k+i)+j\sqrt2$, with $0\le i,j<k$, give at least $k^2$ even targets in $A(X)$. Thus the proportion of even ternary exceptions tends to zero.

The same density-one conclusion holds among all positive-box targets. If odd targets of norm at least $M$ have ternary representations, every remaining odd exception in $A(X)$ has norm below $M$. For each $a$ and positive norm $m<M$, the equation $2b^2=a^2-m$ has at most two solutions. Thus there are at most $2M(X+1)$ additional candidates.

## Formal scope

`Zsqrt2MitsuiDensity.lean` gives the finite translation and strip bound, the reduction from balanced odd targets to all odd targets, and the two density transfers. The two external inputs are a uniform asymptotic for the odd ordered-triple count and a binary exceptional-set estimate. For the former, Lean counts triples of actual elements and scales their number by $(\log N(z))^3/N(z)^2$. A main term uniformly bounded below by a positive constant and an error uniformly tending to zero suffice. The analytic estimates themselves come from the papers above.

After building the three registered prerequisite modules listed in `Note.md`, run the following commands from the repository's `lean` directory. They place the companion source's compiled interface in Lake's build directory for the second check.

```sh
proofs=../research/reference-proofs/zsqrt2-goldbach
lake env lean --root="$proofs" \
  -o .lake/build/lib/lean/Zsqrt2FiniteTernaryAndChen.olean \
  "$proofs/Zsqrt2FiniteTernaryAndChen.lean"
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
  "$proofs/Zsqrt2MitsuiDensity.lean"
```
