# Common sums in first-bit fibers of size five and six

Let $H=U\sqcup V$ be the first nonconstant binary split of an integer set of affine dimension at most five. Write $U\equiv s$ and $V\equiv s+q\pmod{2q}$. Suppose $B$ is contained in $T_E-(E+E)$ for every affinely dissociated five-subset $E$ of $H$, where $T_E=\sum E$ and pairs in $E+E$ may repeat. Write $B_0,B_1$ for the residues $3s,3s+q\pmod{2q}$. Each half of $H$ has affine dimension at most four.

For each affinely dissociated four-set $D\subset U$ put $D'=T_D-(D+D)$, and retain the definition $K(U)=\bigcap_D\Sigma_3(D)$. Let $L_0$ consist of numbers in every $D'$. Let $L_1$ consist of numbers $x$ for which the totals $T_D$ of all quads with $x\notin D'$ form a singleton. For each such $x$, write $t(x)$ for its unique missing total. For $|U|\ge5$, two affine quads have different totals, so all values in $L_0\cup L_1$ occur in at least one $D'$.

As in the transition argument, $B_0\subseteq K(U)$. For every $b\in B_1$ and $y\in V$, apply the assumed containment to $E=D\cup\{y\}$. Either $b-y\in D'$ or $b+y=T_D$. Consequently $B_1-V\subset L_0\cup L_1$. If $x=b-y\in L_1$, the value $y=(t(x)-x)/2$ and hence also $b$ are uniquely determined by $x$. With $v=|V|$, the elementary sumset lower bound and a count of ordered pairs therefore give

$$
 |B_1|\le|L_0|+|L_1|-v+1\quad(B_1\ne\varnothing),\qquad
 v|B_1|\le v|L_0|+|L_1|.
$$

For $|U|=5$ the complete list of profiles $(|K|,|L_0|,|L_1|)$ is contained in
$$
 (1,5,j)\ (0\le j\le2),\qquad (2,7,j)\ (0\le j\le1),\qquad (3,7,2).
$$
The last profile forces $U$ to be an arithmetic progression. In its coordinates $0,1,2,3,4$, one has $L_0=\{1,\ldots,7\}$ and $L_1=\{-1,9\}$. The corresponding exceptional values of $y$ are 5 and $-1$. Returning to the original progression, both belong to the same residue modulo $2q$ as $U$, so neither can occur in $V$. The combined bound for sizes $5+4$ is therefore seven. For $5+3$ it is eight. For $|U|=6$, every profile satisfies $|L_0|+|L_1|\le6$. Applying the displayed inequalities jointly with its own $|K|$ gives the following upper bounds for $|B_0|+|B_1|$.

| $|V|$ | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $|U|=6$ | 6 | 4 | 4 | 3 | 2 | 1 |

## Exact check over all real shapes

Use the positive successive gaps of the ordered points as variables, translating the first point to zero. A four-subset with indices $i<j<k<l$ is dependent precisely when the sums of the gap blocks $[i,j)$ and $[k,l)$ agree. For five labels at least one of the five quads is dependent. For six labels record an edge for each omitted pair whose complementary quad is dependent. Every five-subset must contain a dependent quad, which says every vertex belongs to an edge. Choose an inclusion-minimal edge cover. Each edge has a degree-one endpoint, so the cover has from three to five edges. The 171 possible covers and the five single-quad templates are generated explicitly.

Rational elimination gives linear coordinates for the solutions of the indicated block equations. Homogeneous Fourier elimination tests whether all gap forms can be strictly positive at once. For six labels this leaves six distinct three-dimensional spaces and five one-dimensional spaces. For five labels it leaves five three-dimensional spaces. To account for specializations, take all hyperplanes expressing equality of two candidate values in the unions of the $D'$, equality of two totals, equality of two candidate triple sums, or degeneracy of a quad. Membership and the three profile sizes are constant away from these hyperplanes. On each feasible hyperplane, project all forms to its plane and evaluate equality there. The pairwise intersections of distinct planes are lines, where all values are evaluated on an exact cross product. The origin has no positive realization. In three dimensions this exhausts all possible extra equalities. The exceptional five-point profile check also compares the four gap coordinates on every stratum. The checker uses only integer and rational arithmetic in Python's standard library. [Exact checker](six_label_templates.py)
