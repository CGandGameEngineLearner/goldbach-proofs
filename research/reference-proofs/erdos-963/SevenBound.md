# Every 136 distinct real numbers contain a dissociated seven-set

We prove that a set of positive odd integers with no dissociated seven-subset has size at most **37**. Combined with the separately established positive-set bound $U_5\le30$, this gives $U_6\le67$ and the stated real threshold. With only the earlier bound $U_5\le31$, the same argument gives 138.

Write $d$ for ordinary dissociation dimension, characterized by the absence of nonzero ternary relations, and $d_{\rm aff}$ for affine dissociation dimension, where the coefficients of the forbidden relations must sum to zero. Plasma proved that eight real points contain an affinely dissociated five-set, and fourteen contain an affinely dissociated six-set. The propagated bound in the second paper is 26 points at affine dimension six. The earlier Plasma treatment of a single positive unit class also uses a polynomial grid and records the real threshold 210. [Eight-point result](https://erdosproblems.ai/wiki/research/erdos_963/affine_eight) · [Fourteen-point result](https://erdosproblems.ai/wiki/research/erdos_963/affine_fourteen) · [Earlier congruence and grid bound](https://erdosproblems.ai/wiki/research/erdos_963/congruence_extension)

## Congruences and common sums

For any integer set $H$ of at least two distinct elements, let $h(H)=\min_{x\ne y}v_2(x-y)$. It occupies a single residue modulo $2^{h(H)}$ and both lifts modulo $2^{h(H)+1}$. In any balanced ternary relation the support meets each lift in an even number of elements. Thus any affinely dissociated subset of either lift extends by every individual element of the other lift. If $d_{\rm aff}(H)\le j$, the two lifts have affine dimension at most $j-1$. At affine dimensions $3,4,5,6$ the size bounds used below are $4,7,13,26$ respectively.

If $|D|=4$, write $\Sigma_3(D)$ for its four triple sums. Let $K(H)$ be the intersection of $\Sigma_3(D)$ over the affinely dissociated four-subsets of $H$. We use the common-triple-sum lemma from the eighteen-odd argument:
$$
 |H|=5:\ |K(H)|\le3,\qquad |H|=6:\ |K(H)|\le2,\qquad
 |H|\ge7:\ K(H)=\varnothing .
$$
The affine four-subsets exist for these cardinalities. [Common-triple-sum lemma](OddEighteen.md)

Suppose now that $S$ consists of distinct positive odd integers with $d(S)\le6$. Choose a sign independently on each label to place it in residue 1 or 3 modulo 8. Absolute values recover the original labels, and ordinary dissociation of each subset is preserved. Each of the two signed classes has affine dimension at most six, since a ternary relation on at most seven labels in one unit class has coefficient sum divisible by 8 and hence zero. Each class therefore has at most 26 labels.

Index the four signed residues modulo 16 by $r=1,3,9,11$, cyclically multiplying by 3; write $C_r$ for each set. Its opposite class $C_{9r}$ has residue $r+8$. When both are nonempty, the parity split gives $d_{\rm aff}(C_r)\le5$, so $|C_r|\le13$. For a set $E$ write $T_E=\sum E$, and allow repetitions in $E+E$.

**Transition.** If $|C_{9r}|\ge6$, then for every affinely dissociated five-set $E\subset C_r$,
$$
 C_{3r}\subseteq T_E-(E+E).
$$
For each $x\in C_{9r}$, the six points $E\cup\{x\}$ are affinely dissociated by parity and ordinarily dissociated by their common residue modulo 8. Every $b\in C_{3r}$ is therefore a ternary combination of these six labels. If $x$ occurs, its contribution of 8 modulo 16 forces the coefficient sum to be $-5$, the unique integer in $[-6,6]$ satisfying $rs+8\equiv3r$. All five nonzero coefficients are negative. Thus $b=-x-T_E+e$ for some $e\in E$. These choices cover at most five different $x$. Some representation omits $x$; its coefficient sum is then 3. Either three labels appear positively, or four appear positively and the fifth negatively, giving $b\in T_E-(E+E)$.

## A local counting table

Let $H$ have affine dimension at most five, and suppose a set $B$ is contained in $T_E-(E+E)$ for every affinely dissociated five-subset $E$ of $H$. For $|H|\ge8$ there is such an $E$, and all $b\in B$ are congruent to three times the common residue of $H$ modulo $q=2^{h(H)}$. For $9\le |H|\le13$ we have
$$
\begin{array}{c|rrrrr}
 |H|&9&10&11&12&13\\ \hline
 |B|\ \text{at most}&11&10&8&4&2 .
\end{array}
\tag{1}
$$
Split $H=U\sqcup V$ at its first nonconstant bit, choosing $u=|U|\ge v=|V|$. Both parts have at most seven labels and $u\ge5$. Write $U\equiv s,\ V\equiv s+q\bmod 2q$. Split $B=B_0\sqcup B_1$ according as $b\equiv3s$ or $3s+q\bmod2q$. Fix an affinely dissociated four-set $F\subset U$ and take $E=F\cup\{y\}$ for any $y\in V$. For $b\in B_0$ the two terms in $E+E$ must include $y$ exactly once. Hence $b\in\Sigma_3(F)$, giving $B_0\subseteq K(U)$. If $v\ge5$, reversing the two parts gives $B_1\subseteq K(V)$.

For the other bound on $B_1$, put $T=T_F$. For all $b\in B_1,\ y\in V$, either $b=y+T-f-f'$ for an unordered pair with repetition in $F$, or $b=T-y$. There are ten lines of the first slope and one of the second. Their product vanishes on $V\times B_1$ and has homogeneous top part $(z-y)^{10}(z+y)$. The coefficient of $y^jz^{11-j}$ is $(-1)^j[\binom{10}{j}-\binom{10}{j-1}]$, nonzero for all $0\le j\le11$. Thus $v+|B_1|\le12$. Otherwise the grid contains a subgrid of sizes $j+1,12-j$; bivariate Lagrange interpolation on it expresses this coefficient as a linear combination of zero values. An empty $B_1$ satisfies the inequality directly. For $9\le u+v\le13$, using $u,v\le7$ and the common-triple-sum bounds proves (1). In particular $7+4$ gives at most $0+8$, $6+5$ at most $2+3$, and $6+7$ at most $2+0$.

## Four occupied residues

Let $x_i=|C_{3^i}|$, with indices modulo four. All four lie between 1 and 13. If $x_{i+2}\ge6$, (1) applies with input $x_i$ and output $x_{i+1}$.

When all four $x_i\ge8$, the transition also forces $h(C_{3^{i+1}})\ge h(C_{3^i})$, since some affinely dissociated five-subset exists in every cell. On the cycle all four heights agree. Their four first-bit splits therefore give eight nonempty cells at one common modulus, each of size at most seven. For each half-cell $U$ of size at least five, multiplication of its residue by 3 identifies the corresponding half of the successor, whose labels lie in $K(U)$ by the preceding argument. This matching on eight residues is bijective, since multiplication by 3 is invertible. A half-cell of size seven is impossible as its successor would be empty. A half-cell of size 5 or 6 and its successor total at most eight. These pairs are disjoint and every unpaired half-cell has size at most four. Thus $\sum x_i\le32$ in this case.

For a remaining tuple, rotate it to $(k,a,b,c)$ with $k$ minimal, so $1\le k\le7$. Filtering the finite integer interval $1\le a,b,c\le13$ by (1), subject to the opposite-cell condition, gives the following maximum totals. No geometric configurations are enumerated.

| $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Maximum allowed total | 35 | 36 | 36 | 37 | 37 | 36 | 37 |

The short accompanying checker reproduces this table, including every directed condition. [Integer check](seven_occupancy.py)

## An empty residue

If an entire mod-8 class is missing the total is at most 26. Otherwise let $A$ be a whole mod-8 class occupying just one residue $r\bmod16$.

First suppose the other mod-8 class splits, into $C_{3r}$ and $C_{-5r}$, both of size at most 13. If $|A|\le13$, a total of at least 38 would force each of the three sizes to be at least 12. The transition (1) starting from $C_{-5r}$, whose opposite is $C_{3r}$, would give $|A|\le4$. For $|A|\ge14$, take an affinely dissociated six-set in $A$. It is also ordinarily dissociated, and any representation of $b\in C_{-5r}$ on it has coefficient sum $-5$, so $|C_{-5r}|\le6$. This gives total at most 37 when $|A|\le18$.

If $|A|\ge19$, its first nonconstant split has a larger side $U$ of size at least ten and another side $V$ of size at least six, since each has affine dimension at most five and size at most 13. For any affinely dissociated five-set $E\subset U$ and every $y\in V$, a negative five-sum on $E\cup\{y\}$ representing $b\in C_{-5r}$ is either $-T_E$ or $-T_E-y+e$ for one of the five $e\in E$. The second alternative covers at most five $y$. Thus $b=-T_E$ for every such $E$. There are two with unequal totals. Indeed the first nonconstant split of $U$ has both sides of size at most seven; a side of size at least five contains an affinely dissociated four-set, and adjoining two different points of its opposite side gives the two required five-sets. This contradicts nonemptiness of $C_{-5r}$.

Finally suppose each mod-8 class occupies just one mod-16 residue. They cannot both have at least 14 labels, since one residue is $-5$ times the other and a six-set in the latter bounds the former by six. Let $A$ be the larger. If $|A|\le24$, the total is at most $24+13=37$. For $|A|=25$ or $26$, a second class of residue $-5r$ again has at most six points. For residue $3r$, split $A=U\sqcup V$ at its first nonconstant bit, writing $A\equiv s\bmod q$, $U\equiv s,\ V\equiv s+q\bmod2q$. Each side has size at most 13; their sizes are $12,13$ or $13,13$. Every affinely dissociated six-set in $A$ represents $b\in C_{3r}$ with coefficient sum exactly 3, by reduction modulo 16. In particular $b\equiv3s\bmod q$. If $b\equiv3s\bmod2q$, choose any affinely dissociated five-set $E\subset U$ and any $y\in V$. Its representation on $E\cup\{y\}$ must omit $y$ by parity, giving $b\in T_E-(E+E)$. The other bit obeys the same restriction from $V$. Applying (1) to these two halves bounds the second class by $4+2$ or $2+2$. This finishes all empty-residue cases.

## Transfer to real sets

Model a finite positive real set by positive integers preserving its ternary relations, and divide out the common power of two. The odd part has size at most 37. An even dissociated subset stays dissociated upon adjoining any odd label, so the even part has dimension at most five and hence size at most 30. A real set with dissociation dimension at most six has at most $1+2(37+30)=135$ labels, by taking nonzero absolute values. [Erdős problem statement](https://www.erdosproblems.com/963)
