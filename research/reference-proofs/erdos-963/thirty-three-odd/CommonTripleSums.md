# Common three-element sums
For an integer set $X$ of size at least five define
$$
 K(X)=\bigcap_{\substack{D\subset X,\ |D|=4\\D\ {\rm affinely\ dissociated}}}
        \left\{\sum_{x\in T}x:T\subset D,\ |T|=3\right\}.
$$
Then $|K(X)|\le3$ for $|X|=5$, $|K(X)|\le2$ for $|X|=6$,
and $K(X)=\varnothing$ for $|X|\ge7$.

To prove this, use the first nonconstant binary split $X=U\sqcup V$,
with residues $u,u+q\bmod2q$ and $|U|\ge|V|$. For every triple
$T\subset U$ and $v\in V$, the quadruple $T\cup\{v\}$ is affinely
dissociated because any three distinct reals are affinely dissociated.
Any $w\in K(X)$ must have one of two residues modulo $2q$.

- If $w\equiv3u$, then $w=\sum T$ for every triple $T\subset U$.
  This is impossible if $|U|\ge4$, and specifies one value if $|U|=3$.
- If $w\equiv3u+q$, then for every $v\in V$ the value $w-v$
  must be a pair sum of every triple in $U$. Distinct pairs of fixed
  sum form a matching. On five or more vertices a matching has an
  independent triple. On four vertices it meets every triple only if
  it is a perfect matching, which determines its sum as $(\sum U)/2$.
  This residue is therefore impossible if $|U|\ge5$ or if
  $|U|=4,\ |V|\ge2$. For $|U|=4,\ |V|=1$ it gives at most one value.

The remaining splits are $3+3$ and $3+2$. In a $3+3$ split apply
the first bullet to each of the two classes, giving at most one value in
each residue. In a $3+2$ split the first bullet gives at most one value.
In the other residue $w$ lies in two distinct translates of the same
three-element set of pair sums of $U$. Their intersection has at most
two elements, because a finite nonempty real set cannot equal a nontrivial
translate. This proves the bounds.

Fix an affinely dissociated four-set $D\subset C_i$ and
$y\in C_{i+2}$. The binary split and reduction modulo eight make
$D\cup\{y\}$ ordinarily dissociated. Each $z\in C_{i+1}$ has a ternary
representation on these five elements. Its coefficient sum is 3 or
$-5$, by reduction modulo eight. In the first case, with $r=3^i$,
we get $z\equiv3r+8\varepsilon_y\equiv3r\bmod16$. Thus
$\varepsilon_y=0$, and $z$ is a triple sum of $D$. In the second
case $z=-\sum D-y$. In particular, if $k_i\ge5$ and $k_{i+2}>0$,
then $k_{i+1}\le5$. If $k_{i+2}\ge2$, two choices of $y$ force
each $z$ into the triple sums for every such $D$. This proves
$$
\begin{array}{c|ccc}
  k_i &5&6&\ge7\\ \hline
  \text{upper bound on }k_{i+1}\text{ when }k_{i+2}\ge2 &3&2&0 .
\end{array}                                                   \tag{4}
$$
