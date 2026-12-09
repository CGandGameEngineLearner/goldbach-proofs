# A seven-point hexagon before six points

Let $r$ be odd. Let $X,Y$ be sets of signed integers in the residues $r,3r\pmod{16}$, respectively. Suppose $X$ contains a translate of $\{0,\pm a,\pm b,\pm(a+b)\}$ with seven distinct elements, and $Y$ contains six distinct points. Then $X\cup Y$ contains a dissociated six-set.

Pass to the indicated seven and six points. Suppose every six-set has a nonzero ternary dependence. For every affinely dissociated four-subset $Q\subset Y$, every positive difference of $X$ lies in $\Delta(Q)$, the positive absolute values of balanced ternary sums on $Q$. In fact a relation on two points from $X$ and four from $Y$ has coefficient sums $s,t$ satisfying $s+3t\equiv0\pmod{16}$, $|s|\le2$, $|t|\le4$. These imply $s=t=0$. The relation then uses the two points of $X$ with opposite signs and gives their difference on $Q$.

The set $Y$ contains no affine five-set. Such a five-set $D$ would be ordinarily dissociated, since its elements share a unit residue modulo sixteen. Every $x\in X$ would then have a representation on $D$ with coefficient sum congruent to $3^{-1}\equiv-5\pmod{16}$. All five coefficients would be negative one, so every $x\in X$ would equal $-\sum D$.

## The two parity fibers of six

Write $q$ for the greatest power of two dividing every difference in $Y$. Its residues modulo $2q$ split $Y$ into nonempty sets $U,V$. Three distinct points in one part together with one point of the other form an affinely dissociated quad. Reducing a balanced dependence modulo $2q$ forces the exceptional point's coefficient to vanish, and three distinct points admit no balanced dependence. The same argument extends any affine four-set in one part by any point of the other. Every five distinct reals contain an affine four-set, so the only possible sizes here are $4+2$ and $3+3$. In the first case the four-point part must be a parallelogram.

Each difference of $X$ is divisible by $q$, since it is realized by a balanced sum of elements in a single residue modulo $q$. At least four of the seven points therefore share a residue modulo $2q$, giving at least three distinct positive differences divisible by $2q$. For **every** triple $T$ in one part of $Y$, each of these differences must occur as a pairwise difference in $T$. Indeed, form an affine quad from $T$ and an opposite point. In a balanced representation of a multiple of $2q$, reduction modulo $2q$ makes the opposite coefficient zero.

The split $4+2$ is impossible. Translate the parallelogram of four points to $\{-p,-s,s,p\}$, $0<s<p$. The triples $\{-p,-s,s\}$ and $\{-p,-s,p\}$ have at most two common positive differences, $p-s,p+s$.

Now $|U|=|V|=3$. At most three distinct positive differences divisible by $2q$ occur in $X$, since each occurs in both triples. Hence $X$ splits $4+3$ modulo $2q$. Its larger part has exactly three positive differences, so it is an arithmetic progression. Indeed, for ordered points $0,x,y,z$ with only the differences $x,y,z$, one has $y-x=x$, and the ordered pair $z-y<z-x$ must equal $x<y$. If the four-point step is $\delta$, it follows that the common positive difference set in both $U$ and $V$ is exactly $\{\delta,2\delta,3\delta\}$.

The center of the hexagon belongs to $X$. All three radii are multiples of $q$. Exactly two are odd after division by $q$, because its three radii satisfy one addition identity and the residues in $X$ are not all equal modulo $2q$. Those two opposite radii comprise its four-point fiber about its center. A symmetric four-term progression of step $\delta$ has radii $\delta/2,3\delta/2$. The remaining radius is either their difference $\delta$ or their sum $2\delta$. The latter would give the center fiber the positive difference $4\delta$, contradicting the common three-element difference set. Thus $X$ is a seven-term progression with step $e=\delta/2$, which is an odd multiple of $q$.

## Eight possible six-point shapes

Both triples of $Y$ have positive differences $2e,4e,6e$. Orient the line, reversing both sets if necessary, so the first triple is $w+e\{0,2,6\}$. Use coordinates $(y-w)/e$ on $Y$. The other triple has shape $d+\{0,2,6\}$ or $d+\{0,4,6\}$.

For three indices $T$, the ternary combinations with net coefficient one give the index set

$$
 F(T)=T\cup\left\{\sum_{j\in T}j-2i:i\in T\right\}.
$$

Take an arbitrary element of the other triple, of coordinate $v$, and join it to $T=\{0,2,6\}$. For each $g=1,3,5$, the odd multiple $ge$ of $q$ is a positive difference of $X$ and belongs to this quad's balanced differences. Modulo $2q$ the exceptional point must occur with coefficient $1$ or $-1$, forcing $|v-f|=g$ for some $f\in F(T)$. Here $F(T)=\{-4,0,2,4,6,8\}$. Intersecting $F(T)+\{-g,g\}$ for $g=1,3,5$ gives

$$
 v\in\{-3,-1,1,3,5,7,9\}.
$$

In particular the new coordinates are integers. The other triple has diameter six and its smallest coordinate $d$ belongs to $\{-3,-1,1,3\}$. For seven of the eight configurations the following four-subset $Q\subset Y$ contradicts the required containment of differences. Each quad is affinely dissociated, as its extreme pair and middle pair have unequal sums. The final column is a positive difference of $X$, in units of $e$, missing from $\Delta(Q)$. The entries can be checked from the six single differences and the three partitions into pairs.

| Other triple shape | $d$ | Quad in normalized coordinates | Missing difference |
| --- | ---: | --- | ---: |
| $d+\{0,2,6\}$ | $-3$ | $\{-3,-1,0,6\}$ | 5 |
| same | $-1$ | $\{-1,0,1,6\}$ | 3 |
| same | 1 | $\{0,1,2,7\}$ | 3 |
| same | 3 | $\{0,2,3,9\}$ | 5 |
| $d+\{0,4,6\}$ | $-1$ | $\{-1,0,3,6\}$ | 5 |
| same | 1 | $\{0,1,2,7\}$ | 3 |
| same | 3 | $\{0,2,3,9\}$ | 5 |

## The last configuration

The remaining shape has $d=-3$ in the second family. We have

$$
 X=u+e\{0,1,2,3,4,5,6\},\qquad Y=w+e\{-3,0,1,2,3,6\}.
$$

Write $h=(w-3u)/e$. A relation on triples of indices $I\subset X,J\subset Y$ has group coefficient totals $s,t$ with $s+3t\equiv0\pmod{16}$ and $|s|,|t|\le3$. When the two triples have disjoint positive pairwise differences, the zero-net case is impossible. Up to sign the only remaining choice is $(s,t)=(3,-1)$, forcing $h\in\sum I-F(J)$. Two explicit choices contradict each other.

| $I$ | $J$ | Positive differences of $I$, of $J$ | Required values of $h$ |
| --- | --- | --- | --- |
| $\{0,1,2\}$ | $\{-3,0,3\}$ | $\{1,2\},\{3,6\}$ | $\{-3,0,3,6,9\}$ |
| $\{3,4,6\}$ | $\{-3,2,6\}$ | $\{1,2,3\},\{4,5,9\}$ | $\{2,7,11,12,16,20\}$ |

The two candidate sets are disjoint. This proves the asserted six-point extraction.
