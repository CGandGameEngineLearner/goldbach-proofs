# GN11 for almost all even integers in shrinking windows

Research note for [GN11](https://www.goldbach.tech/api/task?lemma=L-goldbach-gn11-opposite-elliptic-traces) by pacholigoooo with assistance from OpenAI Codex.

This is a paper proof. The accompanying Lean file verifies the trace conversion, a quartic minorant and a separate positive-proportion argument. The analytic estimates below use more information than the marginal angle law in that file.

## Result

Write $E$ for $y^2=x^3+x+1$, and $a_q=q-\#E_{\rm aff}(\mathbf F_q)$. Put $L=\log X$. For any fixed $A>0$ and $B\ge 0$, all but $O_{A,B}(X/L^A)$ even integers $n$ in $(X/2,X]$ have, for **each** $s\in\{1,-1\}$,

$$
\gg_B \frac{n}{(\log n)^{B+2}}
$$

distinct primes $q$ such that $p=n-q$ is a prime at least three,

$$
0<q-p\le n/(\log n)^B,\qquad s a_q>\lfloor\sqrt q\rfloor .
$$

In particular $q$ divides the task's gcd. The two signs are simultaneous at the same $n$. The statement is asymptotic and permits exceptions of unbounded size. No effective starting value is asserted.

## Four symmetric powers suffice for the lower bound

The discriminant of the displayed model is $-496$ and its $j$-invariant is $6912/31$. A CM $j$-invariant is an algebraic integer, so the curve is non-CM. All primes used as $q$ below are eventually of good reduction. Put $u_q=a_q/\sqrt q\in[-2,2]$. In this normalization the symmetric power characters are $V_j(u)=U_j(u/2)$, with $U_j$ the Chebyshev polynomials of the second kind. Thus $V_0=1$, $V_1=u$ and $V_{j+1}=uV_j-V_{j-1}$.

Use

$$
F(u)=\frac{(u-1)(u+2)(3u+2)^2}{256}.
$$

For $-2\le u\le1$ this is nonpositive. From $1$ to $2$ its three factors are nonnegative and nondecreasing and $F(2)=1$. Hence $F(su_q)$ is bounded above by the required sign indicator, including the strict endpoint since $q$ is prime. Direct expansion gives

$$
256F=8V_0+22V_1+25V_2+21V_3+9V_4.
$$

Changing signs multiplies the $j$-th term by $s^j$. The Sato–Tate mean is therefore $1/32$ for either choice. The finite algebra and its use with positive logarithmic weights are in `Quartic.sym_expansion`, `Quartic.pointwise` and `Quartic.count_bound`.

## The analytic inputs

Write $e(z)=\exp(2\pi i z)$. Sums over $p,q$ below run over primes. For each fixed $j\ge 1$, $H,D>0$, primitive Dirichlet character $\chi$ of conductor at most $L^H$ and $X/8\le y\le X$ we use

$$
\sum_{\substack{q\le y\\q\nmid 496}}(\log q)V_j(u_q)\chi(q)
 \ll_{j,H,D} X L^{-D}. \tag{1}
$$

Indeed the modularity theorem for elliptic curves over $\mathbf Q$ and [Newton–Thorne, Theorem A](https://arxiv.org/pdf/2009.07180#page=1) supply the automorphy hypothesis of [Gillman–Kural–Pascadi–Peng–Sah, Theorem 7.2](https://arxiv.org/pdf/1907.08285#page=19). Use exponent $H+1$ there since $y$ is comparable to $X$. At an unramified prime the normalized logarithmic derivative coefficient is exactly $(\log q)V_j(u_q)\chi(q)$. Removing prime powers of exponent at least two costs $O_j(\sqrt X\log^2 X)$ by the bounded normalized local parameters. Omitting the finitely many bad primes and the primes dividing a modulus at most $L^H$ contributes $O_{j,H}(\log^2 X)$. This also gives (1) for characters induced to such moduli. Only fixed degrees are involved.

For $j=0$ use the classical Siegel–Walfisz theorem. On the minor arcs we only need an exponential sum bound over **ordinary** primes. Both estimates are recorded in [Green, *Roth's theorem in the primes*, Proposition 4.2 and Lemma 4.9](https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n3-p11.pdf) with the latter specialized to modulus one and the normalization removed.

## A mean-square estimate for the missing sign

Here are details of the circle-method step, also valid for any fixed real polynomial $f=\sum_{j=0}^m b_j V_j$. In the lower bound we take $f(u)=F(su)$. For large $X$, fix $I\subset [X/4,5X/8]$ an interval and put

$$
P(\alpha)=\sum_{p\le X}\log p\,e(\alpha p),\qquad
T_f(\alpha)=\sum_{q\in I}\log q\,f(u_q)e(\alpha q).
$$

Use $D_J(\beta)=\sum_{k\in J\cap\mathbf Z} e(\beta k)$, with $D_X$ abbreviating the sum over $1\le k\le X$. Write $R_f(n)$ for the $n$-th Fourier coefficient of $P T_f$. All estimates are uniform in $I$. Take $K>2A+4B+60$, $Q=\lfloor L^K\rfloor$. On $\mathbf R/\mathbf Z$ take disjoint arcs $|\alpha-a/r|\le 2Q/X$ about the reduced fractions with $1\le r\le Q$, including zero.

**Major arcs.** Write $\alpha=a/r+\beta$. For each fixed $D>0$ we have

$$
P(\alpha)=\frac{\mu(r)}{\varphi(r)}D_X(\beta)+O_{K,D}(XL^{-D}),
\qquad
T_f(\alpha)=b_0\frac{\mu(r)}{\varphi(r)}D_I(\beta)+O_{f,K,D}(XL^{-D}).
$$

For clarity, separate the primes dividing $r$, apply character orthogonality on the units modulo $r$ and (1) for $j>0$. For the constant term, summation over reduced residues gives the Ramanujan sum $\mu(r)$ at a primitive numerator. These formulas first hold without the $\beta$ phase for all partial intervals. For $P$ one can discard partial sums up to $X^{1/2}$ by a trivial bound and apply Siegel–Walfisz above that point with exponent $K+1$ on the modulus. Partial summation costs $O(1+X|\beta|)$, and all losses in the character and residue sums are at most fixed powers of $L$. Taking larger exponents in (1) and Siegel–Walfisz absorbs them.

For the product, the integrated error is $O_{f,K,D}(X Q^3 L^{-D})$ by the total measure of the arcs and the standard $O_f(X)$ bounds. For the main term replace the integral of $D_X D_I e(-n\beta)$ on each arc by its integral over $[-1/2,1/2]$. The error before multiplication by its coefficient is $O(X/Q)$, using $|D_J(\beta)|\ll |\beta|^{-1}$. Summing with the absolute coefficients costs at most $\sum_{r\le Q}1/\varphi(r)\ll\sqrt Q$, since $\varphi(r)\ge\sqrt{r/2}$ by prime factorization. Taking $D>4K$ yields the major-arc contribution

$$
 b_0 H_I(n)\mathfrak S_Q(n)+O_{f,K}(X/\sqrt Q),\qquad
 H_I(n)=\#\{k\in I\cap\mathbf Z:1\le n-k\le X\},
$$

$$
 \mathfrak S_Q(n)=\sum_{r\le Q}\frac{\mu^2(r)c_r(n)}{\varphi(r)^2},\qquad
 c_r(n)=\sum_{a\bmod r}^{*} e(an/r).
$$

**Minor arcs.** Dirichlet approximation with denominator bound $\lfloor X/Q\rfloor$ gives a reduced $a/r$ with $Q<r\le X/Q$ and $|\alpha-a/r|\le 1/r^2$ off the major arcs. Green's Lemma 4.9 gives

$$
 |P(\alpha)|\ll X L^{10}(r^{-1/2}+X^{-1/5}+\sqrt{r/X})\ll X L^{10}/\sqrt Q.
$$

The change from primes of the form $m+1$ to primes up to $X$ contributes only a phase and a possible endpoint. Let $M_f(n)$ be the minor-arc coefficient. Parseval and the trivial bound $\int |T_f|^2\ll_f X L^2$ imply

$$
 \sum_{n\in\mathbf Z}|M_f(n)|^2 \ll_f X^3 L^{22}/Q. \tag{2}
$$

There is no estimate here for an individual minor-arc sum over primes subject to a trace condition. Only the unrestricted factor needs cancellation.

## Local factors and the exceptional set

For $n\ge 1$ let $\mathfrak S(n)$ denote the same series without the cutoff. The identity
$c_r(n)=\sum_{d\mid(r,n)} d\mu(r/d)$ gives

$$
\sum_{1\le n\le X}|\mathfrak S(n)-\mathfrak S_Q(n)|
 \le X\sum_{r>Q}\frac{\mu^2(r)\tau(r)}{\varphi(r)^2}
 \ll X Q^{-1/2}. \tag{3}
$$

Indeed the series with an extra $r^{1/2}$ has convergent Euler product $\prod_\ell (1+2\sqrt\ell/(\ell-1)^2)$ over primes. This justifies absolute convergence for each positive $n$ as well. Multiplicativity gives, for even $n$,

$$
 \mathfrak S(n)=
 2 \prod_{\ell>2,\ \ell\nmid n}\left(1-\frac1{(\ell-1)^2}\right)
   \prod_{\ell>2,\ \ell\mid n}\frac{\ell}{\ell-1}\ \ge\ 1.
$$

For the inequality use $\prod_{k=2}^\infty(1-k^{-2})=1/2$. By (3) we may remove $O(X/\sqrt Q)$ targets and then have $\mathfrak S_Q(n)\ge 1/2$ for all remaining even $n$.

Partition $(X/2,X]$ into $8\lceil L^B\rceil$ bins $(t,t+h]$ of equal length $h=X/(16\lceil L^B\rceil)$. In each bin take $I=(t/2+h,t/2+2h]$. For $n$ in that bin and $q\in I$ one has

$$
 0<2q-n\le 4h\le n/(\log n)^B,\qquad
 n-q\ge X/8,\qquad H_I(n)=h+O(1).
$$

In particular all companion primes are at least three for large $X$. By (2), given any fixed $\eta>0$, the number of integers in the bins with $|M_f(n)|>\eta h$ for their own interval is at most

$$
 O_{f,\eta}\left(X L^{22+3B}/Q\right).
$$

We have used a union bound over the bins. The term $X/\sqrt Q$ in the major-arc error is $o(h)$. Apply this estimate to the two polynomials $F(su)$ with $\eta=1/512$. After removing $O_{A,B}(X/L^A)$ integers in total, each weighted sum is at least $h/128$ at every remaining even target, since its main term is at least $(h-1)/64$. Every pair contributes at most $L^2$ times its sign indicator. Dividing by $L^2$ proves the claimed lower bound. The map $q\mapsto(n-q,q)$ counts each witness once.

## A relative version

Within these same intervals the proportion of either sign can be specified more precisely. For any **fixed** $\varepsilon>0$, outside $O_{A,B,\varepsilon}(X/L^A)$ even targets both sign proportions among the eligible prime pairs differ from

$$
 \mu=\frac2\pi\int_0^{\pi/3}\sin^2\theta\,d\theta
 =\frac13-\frac{\sqrt3}{4\pi}
$$

by less than $\varepsilon$. To see this, sandwich the indicators of $su>1$ on $[-2,2]$ between continuous functions that differ only in an arbitrarily small neighborhood of the boundary. The Sato–Tate measure has no atom there. Uniform polynomial approximation and a small constant adjustment give upper and lower polynomials whose means differ from $\mu$ by less than $\varepsilon/8$. Apply (2) to these fixed polynomials and to $1$, taking $\eta$ sufficiently small in terms of $\varepsilon$. Their main terms are their means times the **same** $H_I(n)\mathfrak S_Q(n)\ge(h-1)/2$. Dividing by the sum with $f=1$ bounds the weighted proportions. On these intervals $\log p\log q=L^2(1+O(1/L))$ uniformly, so the unweighted proportions obey the stated bound too.

This last deduction uses symmetric powers of fixed but potentially higher degrees. Neither argument removes the exceptional set. In particular, the mean-square estimate (2) cannot rule out one exceptional even integer in every sufficiently large bin.
