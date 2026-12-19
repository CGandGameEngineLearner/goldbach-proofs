# Eight points before eleven in the four occupied residue classes

This argument excludes the two directed occupancy patterns $(3,8,11,12)$ and $(5,8,11,10)$. Call the eight-point class $H$, its successor $B$, and the successor of $B$ the target. The opposite class of $H$ has at least ten points. The opposite class of $B$ has at least three. The target has at least ten. The first nonconstant binary split of any occupied cell has both parts of affine dimension at most four and hence size at most seven, since the opposite cell is present.

## The forced split of the eleven points

Split $B=U\sqcup V$ at its first nonconstant bit. Let $F\subset U$ be an affine four-set, and let $X$ be the class opposite $B$. For each $y\in V$, the five-set $E=F\cup\{y\}$ is affinely dissociated. The representation argument on $E\cup\{x\}$ for every $x\in X$ gives two possibilities at any target point $b$. Either $b\in T_E-(E+E)$, or $b=-x-T_E+e$ for some $e\in E$. If the first possibility fails for every $y$, then

$$
 ((X+b+T_F)\setminus\{0\})+V\ \subseteq\ F.
$$

The one-dimensional sumset bound rules this out whenever $|X|\ge2$ and $|X|+|V|\ge7$. Thus at least one $y$ gives the first possibility, implying that all target points agree modulo the splitting modulus with three times the residue of $B$. In the bit matching $U$, the only possibility is $b\in T_F-F$. This holds for every such $F$. If $B$ splits $6+5$, both directions apply and the target has size at most $|K(6)|+|K(5)|\le3$. If it splits $7+4$, the bit matching the seven contains no target because $K(7)$ is empty. If the four are affinely dissociated, their bit contains at most four targets. The required target size therefore forces a $7+4$ split in which the four form a parallelogram.

## Two parallelograms

Suppose $U,V$ are disjoint four-point parallelograms in the two lifts of one residue modulo a power of two. There is an affinely dissociated five-set with three points in $U$ and two in $V$, and another with the counts reversed.

Write $U=u+\{0,a,b,a+b\}$, with $0<a<b$, and denote its midpoint by $c_U$. Fix $y<z$ in $V$. A balanced dependence on $T\cup\{y,z\}$ for a triple $T\subset U$ uses both $y,z$ by parity. It requires either a pair of $T$ at distance $z-y$, or a pair of $T$ with sum $y+z$. If $z-y\notin\{a,b\}$, there is at most one pair of $U$ at that distance. Any such pair is a diagonal, whose complementary pair has sum $2c_U$. If also $y+z\ne2c_U$, there is at most one pair with sum $y+z$, and the two forbidden pairs cannot be disjoint. Removing one common vertex (or any vertex of the sole forbidden pair) leaves an admissible triple.

If no triple and pair work, every pair in $V$ therefore has length $a$ or $b$, or has midpoint $c_U$. Each side length of $V$ occurs in two pairs with different midpoints. Both distinct side lengths of $V$ must consequently equal $a,b$ in some order. Its extreme pair has length $a+b$, so must have midpoint $c_U$. Two line parallelograms with the same midpoint and the same two side lengths are identical, contradicting disjointness. Interchanging $U,V$ proves the second orientation.

## Applying the split to the eight predecessors

Every affinely dissociated five-set $E\subset H$ imposes $B\subseteq T_E-(E+E)$, since the opposite of $H$ has at least six points. The previously established local bounds exclude $7+1,6+2,5+3$ as the split of $H$ when $|B|=11$. For $7+1$, the seven-point hexagon difference-and-sum classification bounds the other bit by two. For $6+2$, $K(6)=\varnothing$ and the line-grid bound gives at most ten. For $5+3$, the two bits have respective bounds three and nine; if both occur they are the first split of $B$ and each has at most seven. This gives at most ten in all cases.

Write the remaining split as $H=U\sqcup V$, of sizes four and four. If one side $F$ is affinely dissociated, the matching bit of $B$ lies in $T_F-F$ and its other bit has size at most eight by the line-grid bound. Both bits therefore occur, so they give the first split of $B$. Its four-point part must equal $T_F-F$, which is affinely dissociated. This contradicts the parallelogram forced above.

Otherwise $U,V$ are both parallelograms. Choose an affine five-set $E$ of type $3U+2V$. In the bit opposite the three-point side, the two terms subtracted in $T_E-(E+E)$ must have opposite bits. There are at most six such sums. The affine five-set of type $2U+3V$ gives the bound six on the other bit. With eleven labels both bits occur. Their sizes are therefore the first split of $B$, contradicting its required part of size seven.

## The cutoff with empty cells

For a set $H$ of eight points of affine dimension at most five, let $J(H)$ be the intersection of the sets $T_E-(E+E)$ over its affinely dissociated five-subsets. Then $|J(H)|\le12$, without a dimension assumption on this output. The splits $7+1,6+2,5+3$ give at most $2,10,3+9$ respectively by the hexagon and line-grid bounds. In a $4+4$ split a side containing an affine four-set gives $4+8$; if both sides are parallelograms the two orientations proved above give $6+6$.

This settles the endpoint in the [empty-cell argument](OddThirtyThree.md). With three cells, write $A=C_r$ for the unsplit mod-eight class and $P=C_{3r}, M=C_{-5r}$ for the two cells of the other class. For $|A|\le13$, the only unaddressed total of 34 there had $(|A|,|P|,|M|)=(13,13,8)$. Here $|P|\ge6$ puts $A\subseteq J(M)$, giving $|A|\le12$. For $|A|\ge14$ the existing estimates already total at most 33.

For two cells in different mod-eight classes, let $A$ be the larger and $B$ the smaller, so $|B|\le13$. Only $|A|=21$ needs an additional estimate. In the negative-five orientation $|B|\le6$. In the positive-three orientation split $A$ at its first varying bit. Its sizes can be $13+8,12+9,11+10$. Each matching portion of $B$ lies in the respective $J$. Their total sizes are bounded by $0+12,3+9,3+8$. For the size-nine bound in the middle case, $B$ has affine dimension at most five: otherwise an affinely dissociated six-set in $B$ would give at most six negative five-sums for all of $A$. The size-nine bound also follows from the [explicit spectra](SmallPredecessorSpectra.md). For $|A|\ge22$ the existing numerical rows are all at most 33; the largest listed is $22+0+11$. Two cells of the same mod-eight class, or only one occupied cell, have at most 26 points.

The four-cell occupancy check, the two exclusions above, and these empty-cell cases give at most 33 positive odd integers of dissociation dimension at most six. Combined with at most 30 points in a positive set of dimension at most five, this gives at most 63 positive reals of dimension at most six, and at most $2\cdot63+1=127$ arbitrary real numbers of that dimension.
