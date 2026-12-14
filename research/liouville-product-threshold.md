# A two-integer test for reflected Liouville products

Route: `liouville-dilation`. Proposed task: `L-goldbach-liouville-product-threshold`.

The repository's [binary Chowla task](problems/goldbach/routes/liouville-dilation/tasks/L-goldbach-binary-chowla-liouville.json) uses the same reflected sum on even targets. The live desk's `L-goldbach-liouville-correlation-limsup-unbounded` asks about all targets. We use all integers $N\ge3$ below. The proposed task is the finite lemma only.

## Finite lemma

Write $m=N-1$, $a_n=\lambda(n)\lambda(N-n)$ for $1\le n\le m$ and $c=|\sum_n a_n|$. Each sign is $\pm1$. Set

$$P(q)=\max\left\{\prod_{n=1}^m(q+a_n),\prod_{n=1}^m(q-a_n)\right\}.$$

For each integer $q\ge2$,

$$m\le(2q-1)c\quad\Longrightarrow\quad P(q)>q^m
\quad\Longrightarrow\quad m<(2q+1)c.$$

**Proof.** Let $b$ be the smaller sign count. Pairing opposite signs leaves $c$ unpaired, so $m=2b+c$. Orient the product towards the majority. With $u=1-q^{-2}$ and $v=1+q^{-1}$,

$$P(q)=(q^2-1)^b(q+1)^c,\qquad P(q)/q^m=u^b v^c.$$

Bernoulli's inequality gives
$$u^{q-1}v\ge (1-(q-1)/q^2)(1+1/q)=1+q^{-3}>1,$$
$$u^{-q}=(1+1/(q^2-1))^q\ge 1+q/(q^2-1)>v.$$

If $m\le(2q-1)c$, then $c>0$ and $b\le(q-1)c$, hence $u^bv^c\ge(u^{q-1}v)^c>1$.
If $m\ge(2q+1)c$, then $b\ge qc$, hence $u^bv^c\le(u^qv)^c\le1$. This also covers a tie. The two implications follow.

## Locating the first crossing

For $c=0$ there is no crossing. Otherwise set $h=\max(2,\lfloor b/c\rfloor+1)$. No allowed $q<h$ crosses, and every $q\ge h+1$ crosses. Testing only $h$ decides whether the least crossing is $h$ or $h+1$. Both outcomes occur for abstract sign lists. With $q=2$, $(b,c)=(4,3)$ gives $3^4\cdot3^3>2^{11}$, whereas $(b,c)=(3,2)$ gives $3^3\cdot3^2<2^8$. Both have $h=2$.

## Relation to the live lower-bound question

The ratios $c/\sqrt N$ are unbounded if and only if $m/q^2$ is unbounded over pairs $(N,q)$ with $P(q)>q^m$.

* At a crossing, $2q+1\le5q/2$ and $m/N\ge 2/3$, so $c^2/N>(8/75)m/q^2$.
* For $c>0$ take $q=\lceil(m/c+1)/2\rceil$ increased to 2 if needed. Then $m\le(2q-1)c$ and $q\le 2m/c$ since $m/c\ge1$. Thus a crossing exists with $m/q^2\ge c^2/(4m)>c^2/(4N)$.

The zero term in the desk sum vanishes because the arithmetic function has value zero at zero. Neither implication requires a distributional assumption. The argument works for arbitrary signs, so it leaves open the arithmetic step of producing crossings with unbounded $m/q^2$ for Liouville signs. It also gives no logarithmic upper bound for the even-target Chowla task.
