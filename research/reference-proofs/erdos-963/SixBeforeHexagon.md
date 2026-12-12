# Six points before a seven-point hexagon

Let $X,Y$ be sets of signed integers occupying the classes $r,3r\pmod{16}$, respectively, with $r$ odd. If $X$ has at least six distinct points and $Y$ contains a translate of $\{0,\pm a,\pm b,\pm(a+b)\}$ for $0<a<b$, their union contains a dissociated six-set.

Suppose every six-set has a ternary dependence. Let $X$ have exactly six points by taking a subset. From two points of $X$ and each of the two affine quads of $Y$, the adjacent-classes argument confines all positive differences in $X$ to the intersection of the two sets

$$
 S\cup\{b-a,2a,3a+b\},\qquad S\cup\{a+2b,2a+2b,3a+2b\},\qquad
 S=\{a,b,a+b,2a+b\}.
$$

The only possible element of their intersection outside $S$ is $3a+b$. Subtracting the smallest point of $X$ from its five successors gives five positive differences, so $3a+b$ must occur in the second set. Equality with one of its three extra terms gives $b=2a$, $b=a$, or $b=0$. Only $b=2a$ is admissible. The allowed differences become $a,2a,3a,4a,5a$. Each successive gap in the ordered six points is at least $a$, and the largest possible total gap is $5a$. Every gap therefore equals $a$. [Two-quad difference computation](AdjacentHexagon.md)

The two sets can now be written

$$
 X=u+a\{0,1,2,3,4,5\},\qquad Y=v+a\{0,1,2,3,4,5,6\}.
$$

For index triples $I,J$ in these progressions, any ternary dependence has coefficient totals $s,t$ satisfying $s+3t\equiv0\pmod{16}$. Since $|s|,|t|\le3$, either both totals vanish or they are $(3,-1)$ up to an overall sign. When both vanish, each triple can contribute only a difference between two of its terms. Distinct positive index-difference sets therefore exclude that possibility when their intersection is empty.

For the remaining case put $h=(v-3u)/a$. A net coefficient of three uses all three points from $X$ with positive coefficients. A net coefficient of one on a triple of indices $J$ produces the index values

$$
 F(J)=J\ \cup\ \left\{\sum_{j\in J}j-2k:k\in J\right\}.
$$

Thus $h\in\sum_{i\in I}i-F(J)$ for every pair of triples with disjoint positive index-difference sets. Take $J=\{0,3,6\}$, for which $F(J)=\{-3,0,3,6,9\}$, and take $I=\{0,1,2\}$ and $I=\{3,4,5\}$ in turn. Their respective sums are 3 and 12, so the two possible sets for $h$ intersect in $\{3,6\}$.

Finally choose $J=\{0,1,6\}$. The positive index differences are $1,5,6$, and

$$
 F(J)=\{-5,0,1,5,6,7\}.
$$

If $h=3$, use $I=\{0,2,4\}$. If $h=6$, use $I=\{1,3,5\}$. Both choices have positive differences $2,4$, and both would require $3\in F(J)$. This contradiction concludes the proof. The four choices of triples apply for arbitrary signs and include nonintegral values of $h$.
