# At most 33 positive odd numbers without a dissociated seven-set

**Theorem.** A finite set of positive odd integers having no seven-element subset with all subset sums distinct has at most 33 elements. Consequently $U_6\le U_5+33$, where $U_j$ is the corresponding maximum size of a positive real set of dissociation dimension at most $j$. In particular $U_5\le30$ gives a dissociated seven-set in every 128 distinct real numbers.

Here is the full reduction, including all residue occupancies. The finite scripts use only integer and rational arithmetic. The affine ingredients are Plasma's eight-point and fourteen-point extraction theorems, including its classification of extremal affine seven-sets. Plasma's earlier positive congruence bound gave threshold 210. [Eight-point result](https://erdosproblems.ai/wiki/research/erdos_963/affine_eight) · [Fourteen-point theorem and classification](https://erdosproblems.ai/wiki/research/erdos_963/affine_fourteen) · [Published earlier threshold](https://erdosproblems.ai/wiki/research/erdos_963/congruence_extension)

## Four signed residues and a directed transition

Write $d_{\rm aff}$ for the largest size of a subset admitting no nonzero balanced ternary relation; the balance condition is that the coefficients sum to zero. Choose signs on our labels so every label is $1$ or $3\bmod8$. Absolute values recover the original labels and signing preserves ordinary dissociation. In a single such residue, a relation on at most seven labels is necessarily balanced, since its coefficient sum is divisible by 8. Each signed mod-8 class has affine dimension at most six and size at most 26.

For an integer set $H$ with at least two labels put $h(H)=\min_{x\ne y}v_2(x-y)$. Its two occupied residues modulo $2^{h(H)+1}$ are called its halves. A balanced relation meets each half in an even number of labels. An affinely dissociated subset of either half therefore extends by every individual point of the other half. The affine size bounds at dimensions $3,4,5,6$ are respectively $4,7,13,26$, by this split and the cited affine theorems. Write $C_r$ for our mod-16 cells with $r=1,3,9,11$ in cyclic order under multiplication by 3. The cell $C_{9r}$ is opposite $C_r$, with residue $r+8$. If both occur, each has affine dimension at most five and size at most 13.

For $T_E=\sum E$, let $J(H)$ be the intersection of $T_E-(E+E)$ over all affinely dissociated five-subsets $E\subset H$, allowing repetitions in $E+E$. If $X=C_{9r}$ has at least six points, then $C_{3r}\subseteq J(C_r)$. Indeed, $E\cup\{x\}$ is ordinarily dissociated for each $x\in X$, so every $b\in C_{3r}$ has a ternary representation on it. When $x$ occurs the coefficient sum is $-5$, by reduction modulo 16 and the interval $[-6,6]$. This forces $x=-b-T_E+e$ for one of the five $e\in E$. Some $x$ therefore gives a representation omitting $x$. Its coefficient sum is three, which gives $b\in T_E-(E+E)$.

For affine four-sets $F\subset U$ write $K(U)=\bigcap_F(T_F-F)$. The common-three-sum lemma gives $|K(5)|\le3$, $|K(6)|=0$, and $|K(7)|=0$. For the six-point improvement only a $3+3$ split survives the earlier proof. If $U,V$ are the three-sets, the possible common sum of the residue matching $U$ is $T_U$. Using each four-set $V\cup\{x\}$, $x\in U$, gives $T_U-U\subseteq\Sigma_2(V)$. These three distinct pair sums equal $\Sigma_2(U)$, and a three-set is determined by its pair sums. Thus $U=V$, a contradiction. The other residue is symmetric. [Common-three-sum proof](CommonTripleSums.md)

## Local upper bounds

Suppose $d_{\rm aff}(H)\le5$, split $H=U\sqcup V$ into its first nonconstant bit, and let $B\subseteq J(H)$. With $u=|U|\ge v=|V|$, each of $u,v$ is at most seven. For $|H|\ge8$ some affinely dissociated five-subset exists, so all $b\in B$ are congruent to three times the common residue of $H$ modulo $q=2^{h(H)}$. If $U\equiv s\bmod2q$, denote the target halves of residues $3s,3s+q$ by $B_0,B_1$. For any affine four-set $F\subset U$ and $y\in V$, use $E=F\cup\{y\}$ in $J(H)$. Matching bits force $B_0\subseteq T_F-F$. In the other bit each $b\in B_1$ satisfies
$$
 b-y\in T_F-(F+F)\quad\text{or}\quad b+y=T_F
$$
for every $y\in V$. When $v\ge5$, one can also exchange the halves and use $B_1\subseteq K(V)$.

The resulting universal upper bounds are
$$
\begin{array}{c|rrrrrr}
 |H|&8&9&10&11&12&13\\ \hline
 |B|\le&12&7&6&2&1&0 .
\end{array}
\tag{1}
$$
For $u=5,6$, the short [common-sum spectra proof](SmallPredecessorSpectra.md) and its [exact checker](six_label_templates.py) bound $5+4$ by 7 and $5+3$ by 8. The bounds for $6+v$, $1\le v\le6$, are $6,4,4,3,2,1$. The finite reduction uses successive positive gaps and all equality strata of dimension at most three. For $u=7$ the affine seven-point classification gives a translate of $\{0,\pm a,\pm b,\pm(a+b)\}$, $0<a<b$. Its matching target half is empty; the other half contains at most two targets for $v=1,2$ and is empty for $v\ge3$. The proof and the finite height-12 list of rational slopes are in the [hexagon calculation](Hexagon.md). [Exact hexagon checker](hexagon_signed_review.py)

These bounds give every entry of (1) except the $4+4$ split at size eight. If a side $F$ is affinely dissociated, the corresponding bit has at most four values. The other bit has at most eight by the eleven-line grid arising from the ten unordered pairs in $F$ and the equation $b+y=T_F$. Its top part $(z-y)^{10}(z+y)$ has every coefficient nonzero, so a $4\times9$ zero grid is impossible by bivariate Lagrange interpolation. If neither side is affinely dissociated, both are parallelograms. There is then an affinely dissociated five-set with a $3+2$ split in each orientation. In the bit opposite the three-point side, the subtracted pair in $T_E-(E+E)$ must come from different halves, giving six choices. Thus both target bits have size at most six. The two-parallelogram proof is included in the [eight-before-eleven argument](EightBeforeEleven.md).

Two weaker directed bounds apply even when $2\le |X|<6$: inputs 12 and 13 give outputs at most 3 and 0. Fix $F\subset U$ as above. If for a fixed $b$ every $y\in V$ failed the containment for $E=F\cup\{y\}$, the $-5$ alternative for every $x\in X$ would give
$$
 ((X+b+T_F)\setminus\{0\})+V\subseteq F .
$$
The sumset lower bound on the integers forces $|X|+v\le6$. For the input sizes 12 and 13 each half has at least five elements. Thus a successful $y$ always exists for every $F,b$, placing $b$ in the common residue and its matching values in $K(U)$. The same holds for the other half. The splits $7+5,6+6$ give output at most three and $7+6$ gives zero.

## All four cells occupied

If all cells have size at least eight then the $J$-containments force their heights $h(C_r)$ to be nondecreasing around the cycle, hence equal. Their eight nonempty halves are now cells at one common modulus. Multiplication by 3 bijects them in the directed cyclic matching. If an input half has size at least five, the matching output is contained in its $K$. A half of size six or seven is impossible because its output is nonempty. Each size-five half can be paired with its output of size at most three. These pairs are disjoint; unpaired halves have size at most four. The total is at most 32.

If the minimum size is $1,\ldots,7$, rotate it to the first coordinate. The [four-integer checker](four_cells_final.py) applies (1) when the opposite cell has six points and the preceding weaker rules when it has two. The maxima at the seven possible minima are $33,32,32,33,34,32,32$. The unique tuple with sum at least 34 is $(5,8,11,10)$.

In this tuple the eleven-cell must split into seven and a four-point parallelogram. Indeed its opposite has size five, and at each of its two possible splits $6+5,7+4$ the preceding sumset argument applies to every four-set with at least four points opposite. At $6+5$, the $K$ bounds give at most three targets. At $7+4$, the matching seven-bit is empty; if the four were affinely dissociated its bit would have at most four targets. The ten-cell rules this out.

Now use the eight-cell as predecessor of the eleven. A $7+1$, $6+2$, or $5+3$ split of the eight has successor size strictly below eleven by the stated spectra. At $4+4$, if a side $F$ is affinely dissociated its bit has at most four points and the other at most eight. Both bits therefore occur in the eleven-cell, and each has size at most seven since its affine dimension is at most five. The sizes must be four and seven. The smaller is exactly $T_F-F$, which is affinely dissociated, contradicting its required parallelogram structure. If both sides are parallelograms, each successor bit has size at most six, contradicting the required size seven. This excludes the final tuple. [Full geometric argument](EightBeforeEleven.md)

## Empty cells

A single mod-8 class has at most 26 points. With three occupied cells let $A=C_r$ be the unsplit mod-8 class and put $P=C_{3r}, M=C_{-5r}$. Both $P,M$ have size at most 13.

If $|A|\le13$ and $|P|\le5$, the total is at most 31. For $|P|\ge6$, (1) applies from $M$ to $A$. When $|M|\le7$ the sum is at most 33. When $|M|=8$ the cap 12 on $|A|$ gives 33. The entries at $|M|=9,\dots,13$ give smaller totals.

If $n=|A|\ge14$, an affine six-set in $A$ represents every $b\in M$ as a negative five-sum, so $|M|\le6$. Split $A=U\sqcup V$ at its first nonconstant bit, $u\ge v$; both sides have at most 13 labels. If $u\le7$, the total is at most $14+13+6=33$. Otherwise choose an affine five-set $E\subset U$. Every $b\in M\setminus\{-T_E\}$ satisfies $b+V\subseteq-T_E+E$, by the negative-five representation on $E\cup\{y\}$ for every $y\in V$. If $v\le5$, the sumset bound gives $|M|\le7-v$, also true when that difference set is empty. Thus $n+|M|\le u+7\le20$. If $v\ge6$, every $b\in M$ would equal $-T_E$ for every such $E$. For $u\ge9$ there are two with distinct totals: the first nonconstant split of $U$ has a part of size at least five containing an affine four-set, and its other part has size at least two, since both parts have size at most seven. Adjoin two different labels to obtain the distinct totals. This contradicts nonemptiness of $M$. For $u=8$, one has $n\le16$ and $|M|\le1$. All three-cell cases thus give at most 33.

With two occupied cells, one per mod-8 class, the smaller has size at most 13: one residue is $-5$ times the other and a six-set from 14 points in the latter bounds the former by six. Let $A$ be the larger, in residue $r$. For $|A|\le20$ this gives at most 33, and a second cell of residue $-5r$ gives at most $26+6$ when $|A|>20$. Otherwise its residue is $3r$. Every target $b$ then has coefficient sum exactly three on each affinely dissociated six-set in $A$. Split $A=U\sqcup V$ at its first nonconstant bit. For an affine five-set $E\subset U$ and $y\in V$, the parity of the representation on $E\cup\{y\}$ forces the matching $b$ to omit $y$, so its bit lies in $J(U)$, and conversely for $V$. Both sides have at most 13 points and, for $|A|\ge21$, at least eight. For 21 the splits $13+8,12+9,11+10$ bound the target by $0+12,1+7,2+6$, respectively. For 22 the splits $13+9,12+10,11+11$ give $0+7,1+6,2+2$. For 23 through 26 every such split from (1) gives a total below 33. This proves the theorem for every occupancy.

Finally take a relation-preserving positive integer model of the nonzero absolute values of a finite real set and divide out the common power of two. The odd part has at most 33 points. Each even dissociated subset extends by any one odd point, so the even part has at most $U_5$. There are at most two original labels per positive absolute value and at most one zero, giving the claimed threshold. [Erdős problem statement](https://www.erdosproblems.com/963)
