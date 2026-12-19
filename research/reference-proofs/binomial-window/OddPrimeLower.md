# A lower bound for every odd prime below twice the window length

Let $N_k(a,H)=\#\{a\le n<a+H:s_k(n)\ne w_k(n)\}$, where $s_k,w_k$ are the least factorial-square and descending-window clearing multipliers. For each odd prime $p<2k$ there is $L=L(k,p)$ such that, with $b=(p+1)/2$,

$$
 N_k(0,p^{L+R})\ge b^R\quad(R\ge0),\qquad
 N_k(0,H)\ge b^{-L-1}H^{\log_p b}\quad(H\ge p^L).
$$

For $k\ge3$, Bertrand's postulate applied to $k-1$ gives an odd prime $k\le p<2k$. Because $\log_p b\ge 1-(\log 2)/(\log k)$, this yields

$$
 N_k(0,H)\gg_k H^{1-\log 2/\log k}.
$$

The earlier interval upper bound has exponent $1-c/\log(2k)$ for $k\ge2$, with $c=\log(6/5)-(\log 2)/6>0$. Thus the best possible exponent saving in a location-uniform estimate has order $1/\log k$ as $k$ grows. The bounds permit different leading constants in the exponent saving.

**Starting position.** In the column extremizer theorem take the column indexed by zero. Its factors are $1,3,\ldots,2k-1$, including $p$, and $C_0=1$. The theorem therefore gives an actual $n_0$ where the two clearing multipliers have different $p$-adic valuations.

**Appending high digits.** Choose $p^L>2(n_0+k)$. Write $n=n_0+p^L h$, where every digit of $h$ in base $p$ belongs to $\{0,\ldots,(p-1)/2\}$. The valuations of each $n_0+i+1$ and $2(n_0+i)+1$ for $0\le i<k$ stay unchanged. Indeed a positive number $u<p^L$ has $v_p(u)<L$, and adding a multiple of $p^L$ preserves its valuation. This applies to every factor of the ordinary and odd window products.

Put $m_0=n_0+k$. Since both $m_0$ and $2m_0$ lie below $p^L$, their low digits concatenate with the digits of $h$ and $2h$ when forming $n+k$ and $2(n+k)$. Doubling $h$ has no carries. The digit-sum version of Kummer's theorem now gives $v_p(C_{n+k})=v_p(C_{m_0})$. The valuation formula for each clearing multiplier shows that the same strict difference persists at $n$. There are $b^R$ choices for the padded $R$ high digits and all resulting $n$ are distinct and less than $p^{L+R}$. Rounding $H$ down to a power of $p$ proves the real-power bound.

Pomerance’s 2015 Lemma 1 explicitly defines $\theta_p=\log_p((p+1)/2)$ and counts allowed digits for $p\nmid C_h$. Sanna’s Lemmas 2.1–2.2 record the same digit condition and exponent. Pomerance’s 2026 Lemma 1 also uses a binomial tail of order $O(x^{1-c/\log p})$ for the number of high digits. The use here is to attach those carry-free digits to a position attaining a nonzero discrepancy between two valuations, preserving both multipliers' local valuations and producing a lower bound for their disagreement set. [Pomerance 2015, Lemma 1](https://math.dartmouth.edu/~carlp/amm2015.pdf#page=3) · [Sanna, Lemmas 2.1–2.2](https://iris.polito.it/retrieve/e384c430-6d95-d4b2-e053-9f05fe0a1d67/Sanna_20170821.pdf#page=2) · [Pomerance 2026, Lemma 1](https://math.colgate.edu/~integers/aa47/aa47.pdf#page=2)
