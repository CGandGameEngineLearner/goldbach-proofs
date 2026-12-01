# A necessary prime-pair count for the shared-offset window estimate

The task `L-goldbach-window-shared-prime-offset` asks for a saving in the number of even targets that have no representation $n=p+q$ with all three of $p,q,q+6$ prime. Its brief identifies the supply of pairs $q,q+6$ as an obstacle. The Lean note gives an explicit lower bound on that supply, conditional on the task's frozen statement. [Task definition](../problems/goldbach/routes/exceptions/tasks/L-goldbach-window-shared-prime-offset.json) · [Lean proof](./GapSixCounting.lean)

Let $G_6(X)$ count the primes $q\le X$ for which $q+6$ is prime. The cutoff is on the left endpoint. For every sufficiently large integer $X$, the window estimate implies
$$
\pi(X) G_6(X)\ge X/4,\qquad
G_6(X)\ge \frac{\log X}{4(\log 4+1)}.
$$
In particular it would imply infinitely many pairs of primes at distance six.

To see the first bound, take $H=X$, $A=1$ and $\varepsilon=113/120$ in the registered estimate. The lower bound on $H$ becomes $X\le H$. For some fixed $C>0$, at most $CX/(1+\log X)$ even targets in $[0,X]$ are missed. This is at most $X/4$ for large $X$. There are $\lfloor X/2\rfloor+1$ even targets in the interval. Every represented target is the sum of an ordered pair drawn from the $\pi(X)$ primes and the $G_6(X)$ allowed left endpoints. Taking the cardinality of this image gives the first inequality even when several pairs represent the same target.

For the second bound, apply Mathlib's `Chebyshev.eventually_primeCounting_le` with parameter one to obtain $\pi(X)\le (\log 4+1)X/\log X$ for all sufficiently large $X$. Combining the inequalities gives the result. The argument uses only the full-width case. Establishing the original estimate still requires controlling those same witnesses in every admissible short window.
