# An interval-uniform power saving for the denominator comparison

Write $A(n)=\prod_{i=1}^k(n+i)$ and $C_n=\binom{2n}{n}$. Let $s(n)$ and $w(n)$ be the least denominator multipliers from the companion note. The identities $w\mid s$ and $v_p(w)=v_p(s)$ for primes $p>2k$ reduce discrepancy to finitely many primes.

For each fixed $k\ge1$, every interval of $H\ge1$ consecutive nonnegative integers contains
\[
 O_k(H^{1-\delta_k})\quad\text{indices with }s(n)\ne w(n),
 \qquad
 \delta_k=\min\!\left\{\frac1{12},\frac{\log(6/5)-(\log 2)/6}{\log(2k)}\right\}>0.
\]
The implied constant is independent of the initial point. This implies upper Banach density zero of the disagreement, including the symmetric difference of the two witness sets. The two-limit argument in L23 states zero natural density. Its residue-class bounds also give a qualitative upper-Banach-density version by taking the low-digit cutoffs before the interval-length limit. The estimate here counts all unequal clearing multipliers, including at indices where both divisibility conditions fail. [L23 proof](https://erdosproblems.ai/wiki/theory/number_theory/L23_central_binomial_product_density/_proof)

**Proof.** If $s(n)\ne w(n)$, there is a prime $p\le2k$ with $s(n)$ divisible by $p$. Thus
\[
 v_p(C_n)<2v_p(A(n)).
\]
For such a fixed $p$, let $r=\lfloor\log_p H\rfloor$. Split the exceptional indices according as $v_p(C_n)<r/6$ or $v_p(A(n))>r/12$. These cases cover the preceding strict inequality.

In a full residue block modulo $p^r$, each of the $r$ low digits has a fraction $\theta=\lfloor p/2\rfloor/p\ge1/3$ of its values at least $\lceil p/2\rceil$. Every such digit forces a carry in $n+n$. If $D$ counts these digits, then $v_p(C_n)\ge D$, and the fraction of residues with $D<r/6$ is bounded by
\[
 2^{r/6}\,\mathbb E[2^{-D}]=2^{r/6}(1-\theta/2)^r
 \le \rho^r,\qquad \rho=2^{1/6}(5/6)<1.
\]
Each residue occurs at most $\lfloor H/p^r\rfloor+1$ times in an interval of length $H$. The number in the first case is at most $2H\rho^r\le2\rho^{-1}H^{1+\log_p\rho}$.

Pick $i$ attaining $\max_{1\le j\le k}v_p(n+j)$. For $j\ne i$, divisibility by $p^{v_p(n+j)}$ of both $n+j$ and $n+i$ gives $v_p(n+j)\le v_p(|j-i|)$. Hence
\[
 v_p(A(n))\le v_p(n+i)+v_p((i-1)!(k-i)!)
              \le v_p(n+i)+c,\qquad c=v_p((k-1)!).
\]
In the second case some $n+i$ is divisible by $p^t$ with $t=\max(0,\lfloor r/12-c\rfloor+1)$. This leaves at most $k(Hp^{-t}+1)\le k(p^{c+1/12}H^{11/12}+1)$ elements, uniformly in the interval. Summing these two estimates for $p\le2k$ proves the claim.

## Literature scope

Pomerance's 2015 Lemma 2 bounds the count up to $x$ with $v_p(C_n)\le D/(5\log D)$ by $3p x^{1-1/(5\log p)}$, where $D=\lfloor1+\log_p x\rfloor$. In the second part of the proof of Theorem 2 the displayed exceptional count for a large divisor of $n+k$ is $2k x^{1-1/(5+5\log\log x)}$. Theorem 4 is an asymptotic-density comparison for two translates of a single-shift test. The following paragraph on p. 643 also records the single-factor squared analogue, relating the translated divisibility test for $(n+k)^2$ to the unshifted test for $n$. Pomerance's subsequent Theorem 1 treats the first power of the forward product for growing $k$ on a density-one set. [Pomerance, 2015, pp. 640–643](https://math.dartmouth.edu/~carlp/amm2015.pdf) · [Pomerance, Remarks, Theorem 1](https://math.colgate.edu/~integers/aa47/aa47.pdf)

Sothanaphan’s Lemmas 6 and 8–12 in the writeup for problem 728 give forced carries, residue counts, exponential lower-tail bounds and upper bounds for prime-power spikes on $[M,2M]$. The appendix derives stronger exponential carry estimates from the transition matrix of the true carry process. These results provide prior sources for the low-digit and spike methods in the proof above. The uniform error estimate here applies them to the unequal clearing multipliers in problems 396 and 727 for fixed window length. [Sothanaphan, Section 4.2 and Appendix](https://arxiv.org/html/2601.07421v5)

Ford and Konyagin prove positive natural density for the single factor $n^\ell\mid C_n$ for each fixed positive $\ell$. [Ford and Konyagin, Theorem 1](https://arxiv.org/abs/1909.03903)
