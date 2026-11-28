# A uniform negative contribution at the critical Goldbach frequency window

For every sufficiently large even integer $n$, the nonzero shifts of size at most $\lfloor n/Q\rfloor$ contribute at most $-n/6$ to the high-prime minor-arc integral in the project. The threshold is ineffective because the proof uses the Siegel–Walfisz theorem.

The small-window estimate of xzx34 gives $o(n)$ when the window has width $\lfloor n/(\log n)^k\rfloor$ for any fixed $k>2$. ChiyodaMomo01 obtained the sine-integral series for the first remaining band from a classical mean-square estimate and proved a positive limit for the corresponding major-arc loss along factorials. Their band omits an initial window of width $\lfloor n/(1+\lfloor\log_2(n+2)\rfloor)^4\rfloor$, whose contribution is $o(n)$. Below we derive the same series from equidistribution of single primes and bound its sign uniformly over all even targets. [Small-window proposal #825](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/825) · [Accepted small-window proof #3698](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/3698) · [Related PR #1069](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/1069) · [ChiyodaMomo01's series and factorial limit, fixed revision](https://github.com/ChiyodaMomo01/goldbach-proofs/blob/c455a17897ba53381f9a21fb386d167ebd551a7d/research/reference-proofs/prime-band/README.md)

## The window and its sign

Write $e(t)=\exp(2\pi i t)$, $Q=\lfloor\log_2(n+2)\rfloor^2$ and $H=\lfloor n/Q\rfloor$. The major arcs $A_n$ are the union on the unit circle of arcs of radius $Q/(qn)$ around all reduced fractions $a/q$ with $1\le q\le Q$. The minor arcs are their complement $M_n$. For $0\le p\le n$, let $h_n(p)=\log p$ if $p$ is prime and $p^3>n$, and zero otherwise. With $d=p+r-n$, define the signed sum over ordered pairs by

$$
T_n(H)=\sum_{\substack{0\le p,r\le n\\0<|d|\le H}}
 h_n(p)h_n(r)K_n(d),\qquad K_n(d)=\int_{M_n}e(dt)\,dt .
$$

For $n>2Q^2$ the arcs are disjoint because the distance between distinct reduced centers of denominators $q,s$ is at least $1/(qs)$, greater than the sum of their radii. The two halves at $0$ and $1$ form one arc. For a nonzero integer $d$, the character integral over the full circle vanishes, so

$$
-K_n(d)=\sum_{q\le Q} c_q(d)G_q(d),\qquad
c_q(d)=\sum_{a\bmod q}^{*}e(ad/q),\qquad
G_q(t)=\int_{-u_q}^{u_q}e(tv)\,dv,\quad u_q=\frac Q{qn}.
$$

The star indicates reduced residue classes. Both $c_q(d)$ and $G_q(d)$ are real and even in $d$. Thus $T_n(H)$ is real and its negative is the corresponding major-arc sum. For $d=0$ the minor-arc coefficient is $|M_n|$.

## Evaluating the band by equidistribution of individual primes

Fix $q\le Q$ and a reduced class $a\bmod q$. On $[0,n]$ take the complex measure $\nu=\sum_{p\le n}h_n(p)e(ap/q)\delta_p$ and the constant-density measure $m=(\mu(q)/\varphi(q))\,dx$, where $\mu$ and $\varphi$ are the Möbius and Euler totient functions. For any fixed $B>0$,

$$
\sup_{0\le x\le n}|(\nu-m)([0,x])|\ll_B n(\log n)^{-B}
$$

uniformly in $q,a$. To see this, put $y=n^{1/3}$. For $x\le y$ the discrepancy is at most $y$. For $y<x\le n$, all primes in $(y,x]$ are coprime to $q$ once $n$ is sufficiently large. On $y\le t\le n$ we have $q\le(\log t)^3$. Siegel–Walfisz gives $\pi(t;q,b)=\operatorname{li}(t)/\varphi(q)+O(t\exp(-c\sqrt{\log t}))$ for every reduced class $b$. Partial summation with weight $\log t$ gives the main term $(x-y)/\varphi(q)$ in each class. The error remains $O_D(n(\log n)^{-D})$ for every fixed $D$, since $\log t\ge(\log n)/3$. Summing with phases $e(ab/q)$ costs at most $\varphi(q)\le Q$ in the error. The main phases sum to $\mu(q)$ by Möbius inversion. Absorbing the omitted initial length $y$ gives the claim. [D. Koukoulopoulos, *The Distribution of Prime Numbers*, Theorem 12.1](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

First include $d=0$ in the auxiliary **major-arc** sum. For each $q,a$ its summand, before the constant phase $e(-an/q)$, is the integral of

$$
\mathbf{1}_{|x+z-n|\le H} G_q(x+z-n)
$$

against $\nu\otimes\nu$. We may replace this by $m\otimes m$ with error $O_B(n^2u_q(\log n)^{-B})$. Indeed, fixing $x$ restricts $z$ to the closed interval $[0,n]\cap[n-x-H,n-x+H]$. On a nonempty such interval $[l,b]$, set $g(z)=G_q(x+z-n)$ and $F(t)=(\nu-m)([0,t])$. Partial summation gives

$$
\int_{[l,b]} g\,d(\nu-m)
 =g(b)F(b)-g(l)F(l^-)-\int_l^b F(t)g'(t)\,dt ,
$$

where $F(0^-)=0$. This includes atoms at either endpoint. We have $|G_q|\le2u_q$, $|G_q'|\le2\pi u_q^2$, $b-l\le2H$ and $Hu_q\le1/q$. The resulting bound is $O_B(u_qn(\log n)^{-B})$, uniformly in $x$. The same bound holds with $x,z$ interchanged. Apply these bounds to $(\nu-m)\otimes\nu+m\otimes(\nu-m)$, using $\|\nu\|_{\rm TV}\le\sum_{p\le n}\log p=O(n)$ over primes by Chebyshev's estimate and $\|m\|_{\rm TV}\le n$.

Adding all centers gives an error $O_B(nQ^2(\log n)^{-B})$ since $\sum_{q\le Q}\varphi(q)u_q\le Q^2/n$. Choose $B>4$ to obtain $o(n)$. Removing the auxiliary $d=0$ costs $O(Q^2(\log n)^2)$ because the diagonal contains at most $n+1$ ordered pairs, each of weight at most $(\log n)^2$, and its major-arc coefficient is $\sum_{q\le Q}2u_q\varphi(q)$. In particular the actual zero-shift minor-arc contribution has remained outside $T_n(H)$.

The continuous square $[0,n]^2$ has cross-section density $n-|t|$ at $t=x+z-n$. With $\operatorname{Si}(w)=\int_0^w(\sin v)/v\,dv$, its integral is

$$
I_q=\int_{-H}^H(n-|t|)G_q(t)\,dt
=\frac{2n}{\pi}\operatorname{Si}(2\pi Hu_q)+O(u_qH^2).
$$

Here $G_q(t)=\sin(2\pi u_qt)/(\pi t)$ for $t\ne0$. Both signs of $t$ supply the factor two. After division by $n$ the cross-section error is $O(1/(qQ))$. Replacing $Hu_q$ by $1/q$ costs $O(Q/(qn))$ since $|\operatorname{Si}'|\le1$. The densities and center phases contribute $\mu(q)^2 c_q(-n)/\varphi(q)^2$, where $c_q(-n)=c_q(n)$. Because $|c_q(n)|\le\varphi(q)$ and $|\operatorname{Si}(2\pi/q)|\le2\pi/q$, both errors can be summed and the series can be extended to infinity uniformly in $n$ by

$$
\sum_{q\ge1}\frac{\mu(q)^2}{q\varphi(q)}
 =\prod_{p\ {\rm prime}}\left(1+\frac1{p(p-1)}\right)<\infty .
$$

We have therefore proved

$$
-\frac{T_n(H)}{n}=\frac{2}{\pi}S(n)+o(1),\qquad
S(n)=\sum_{q\ge1}\frac{\mu(q)^2c_q(n)}{\varphi(q)^2}
                  \operatorname{Si}(2\pi/q).
$$

## A uniform lower bound for the loss

Suppose $n$ is even. The terms $q=1,2$ sum to $\operatorname{Si}(2\pi)+\operatorname{Si}(\pi)\ge2$. In fact the integral over $[0,\pi/2]$ is at least $1$ by $\sin t\ge2t/\pi$. The integral over $[\pi/2,\pi]$ is at least $1/\pi$ and the integral over $[\pi,2\pi]$ is at least $-2/\pi$.

Pair the other squarefree denominators as $s,2s$ with $s\ge3$ odd and squarefree. Multiplicativity and $c_2(n)=1$ give the same coefficient $c_s(n)/\varphi(s)^2$ for both terms. Their sine integrals are positive and sum to at most $3\pi/s$. If the coefficient is negative, some odd prime $p\mid s$ does not divide $n$. Indeed, the local factor $c_p(n)$ is $p-1$ for $p\mid n$ and $-1$ otherwise. At least one factor in $|c_s(n)|/\varphi(s)$ is therefore at most $1/2$, and the others are at most one. The total negative part of these pairs is consequently bounded in magnitude by

$$
\frac{3\pi}{2}\left(\prod_{p\ {\rm odd\ prime}}
 \left(1+\frac1{p(p-1)}\right)-1\right)
\le \frac{3\pi}{2}\left(\frac e2-1\right).
$$

For the inequality, use $1+x\le e^x$ and dominate the prime sum by $\sum_{j\ge1}(1/(2j)-1/(2j+1))=1-\log 2$. Thus, along all even integers,

$$
\liminf_{n\to\infty,\ 2\mid n}\frac{-T_n(H)}{n}
\ge \frac4\pi+3-\frac{3e}{2}
> \frac{53}{275} > \frac16,
$$

where $\pi<22/7$ and $e<68/25$ suffice. This proves $T_n(\lfloor n/Q\rfloor)\le -n/6$ for every sufficiently large even $n$.

For the project target `L-goldbach-bulk-signed-floor`, write the full high-prime minor-arc integral as $D_n+T_n(H)+F_n(H)$, where $D_n=|M_n|\sum_{p+r=n}h_n(p)h_n(r)$ and $F_n(H)$ contains $|p+r-n|>H$. At the critical width the required remaining estimate is $D_n+\Re F_n(H)\ge (2/\pi)nS(n)-o(n)$ along the even integers. The signed far shifts and their comparison with the actual zero-shift mass remain open.
