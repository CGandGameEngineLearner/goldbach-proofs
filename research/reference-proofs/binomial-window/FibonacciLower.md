# A Fibonacci lower bound for unequal clearing multipliers

Let $s_k(n)$ and $w_k(n)$ be the strong and weak multipliers as in the comparison theorem, and put $N_k(X)=\#\{0\le n<X:s_k(n)\ne w_k(n)\}$. Write $s_{\mathrm{bin}}(m)$ for the binary digit sum and $F_0=0,F_1=1$.

For every integer $R\ge1$,
$$
N_1(2^R)=F_{R+1}.
$$
Moreover, for $k\ge1$, $R\ge1$ and $k-1<2^\ell$,
$$
N_k(2^{R+\ell})\ge F_{R+1}.
$$
Consequently $N_k(X)\gg_k X^{\log_2((1+\sqrt5)/2)}$ for every sufficiently large $X$. This lower bound concerns prefixes starting at zero. It shows that a location-uniform upper bound for disagreements must allow a positive power of the interval length.

Let $A=\prod_{i=1}^k(n+i)$ and $m=n+k$. The shift identity and the oddness of the odd numerator factors give
$$
v_2(s_k(n))=(v_2(A)+k-s_{\mathrm{bin}}(m))_+,\qquad v_2(w_k(n))=(v_2(A)-s_{\mathrm{bin}}(m))_+.
$$
Here $v_2\binom{2m}{m}=s_{\mathrm{bin}}(m)$ is the binary case of Kummer’s theorem. Thus the 2-adic valuations differ precisely when $s_{\mathrm{bin}}(m)<v_2(A)+k$. For $k=1$, all odd prime valuations agree by the companion theorem. The test becomes $s_{\mathrm{bin}}(m)\le v_2(m)$ with $m=n+1$.

Temporarily count $m=0$ as satisfying this binary test. It can replace $m=2^R$ for $R\ge1$, so one may count $0\le m<2^R$. Among the strings with $j$ ones, the last $j$ digits must be zero. Their number is $\binom{R-j}{j}$. Summing in $j$ gives the classical shallow-diagonal Fibonacci identity. Equivalently, the upper half of $[0,2^{R+2})$ contains no qualifying odd number. Its even numbers are $2^{R+1}+2j$, $0\le j<2^R$. For positive $j$ the valuation and digit sum of this expression are both one more than those of $j$. At $j=0$ both endpoints pass. The counts satisfy the Fibonacci recursion with initial values $1,1$.

For the general lower bound, start from a qualifying $m=n+1$ in $[1,2^R]$ and set $n'=2^\ell m-1$. Its block includes $2^\ell m$, while $s_{\mathrm{bin}}(n'+k)=s_{\mathrm{bin}}(m)+s_{\mathrm{bin}}(k-1)\le v_2(m)+k-1$. This forces a disagreement at 2. The map is injective and takes its values in $[0,2^{R+\ell})$. The claimed real-power lower bound follows by rounding down to a dyadic prefix and using the growth of the Fibonacci numbers.

For $k=1$, every translated interval of exactly $2^R$ consecutive positions contains at most $F_{R+1}$ disagreements. For $R\ge1$ the initial interval attains the maximum. To see the upper bound, write $m=q 2^R+j$ with $0\le j<2^R$. At nonzero $j$ one has $v_2(m)=v_2(j)$ and $s_{\mathrm{bin}}(m)=s_{\mathrm{bin}}(q)+s_{\mathrm{bin}}(j)$, so every qualifying $m$ has a qualifying low residue. The residue zero is counted by convention. Each low residue occurs exactly once throughout a translated interval of length $2^R$. For arbitrary $H\ge1$ this gives a bound $\phi H^{\log_2\phi}$ independent of the initial point, where $\phi=(1+\sqrt 5)/2$. Together with the exact dyadic prefix value this identifies the optimal exponent for $k=1$.
