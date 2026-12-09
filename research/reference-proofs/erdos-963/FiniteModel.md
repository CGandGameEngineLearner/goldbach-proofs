# Dimension-preserving finite models for Erdős #963

For a finite subset of an abelian group, write \(d(A)\) for the largest size of a subset whose subset sums are pairwise distinct. Such a subset is *dissociated*. The following reductions give finite tests at each prescribed dimension. The sharp part of Erdős #963 requires all these tests to hold. [Problem statement](https://www.erdosproblems.com/963)

## An integer model with a height depending only on dimension

**Theorem 1.** Suppose \(A\subset\mathbb R\) is finite and \(d=d(A)\ge1\). There is an increasing bijection \(a\mapsto a'\) from \(A\) onto a set of integers contained in \([-H_d,H_d]\), where

\[
 H_d=\left\lfloor d^{d/2+1}(d+1)^{d-1}\right\rfloor.
\]

For every \(U\subseteq A\) of size at most \(d+1\) and every \(S,T\subseteq U\), the signs of \(\sum S-\sum T\) and \(\sum S'-\sum T'\) coincide. Every subset of \(A\), of any size, is dissociated exactly when its image is dissociated. For \(d=0\), one has \(A\subseteq\{0\}\) and the identity suffices.

**Ternary coordinates.** Fix a maximum dissociated subset \(B=\{b_1,\dots,b_d\}\). Each \(a\in A\setminus B\) belongs to \(\{-1,0,1\}\)-span\((B)\). Indeed, two distinct subsets of \(B\cup\{a\}\) with equal sums yield a signed relation after cancelling their intersection. The coefficient of \(a\) is \(\pm1\), since a nonzero relation supported on \(B\) is impossible. Solving gives the desired expression, also covering \(a=0\). Fix one code \(c(a)\in\{-1,0,1\}^d\) for each \(a\), using the standard unit vectors on \(B\). Thus \(a=c(a)\cdot b\) and different elements have different codes. The argument applies in any abelian group.

**Bounded signs.** More generally, for every \(b\in\mathbb R^d\) and integer \(m\ge1\) there is a vector \(z\in\mathbb Z^d\) such that

\[
 \operatorname{sgn}(r\cdot z)=\operatorname{sgn}(r\cdot b)
 \quad (r\in W=[-m,m]^d\cap\mathbb Z^d),\qquad
 |z_i|\le d^{d/2}m^{d-1}.
\]

For each \(r\in W\) with \(r\cdot b=0\) impose \(r\cdot y=0\). Orient each remaining row by \(\operatorname{sgn}(r\cdot b)\) and impose \(r_{\mathrm{or}}\cdot y\ge1\). A positive multiple of \(b\) satisfies all constraints, since there are only finitely many nonzero gaps. Take a feasible \(y\) maximizing the rank of the active rows (all equalities and tight inequalities). If that rank is less than \(d\), there is a nonzero \(v\) annihilating the active rows. Pick \(i\) with \(v_i\ne0\). The unit coordinate row belongs to the system, and cannot be an equality or tight inequality since \(v_i\ne0\). Choose the sign of \(v\) so that its oriented coordinate decreases. Moving along this ray, among inequalities with strictly decreasing left-hand side take the smallest time to equality. This time exists and is strictly positive. All previously active rows stay active and the chosen new row has nonzero pairing with \(v\), so the active rank increases. This contradicts the choice of \(y\).

Select \(d\) independent active rows at this point. They give a nonsingular integral matrix \(M\) and right-hand side \(u\in\{0,1\}^d\). The vector \(z=|\det M|y\) is integral by Cramer's rule and has the required signs. Replacing column \(i\) by \(u\) produces a matrix with that column of Euclidean norm at most \(\sqrt d\) and all remaining columns of norm at most \(m\sqrt d\). The claimed height follows from Hadamard's determinant inequality. The Leibniz bound \(d!m^{d-1}\) can independently replace \(d^{d/2}m^{d-1}\) or be combined with it by taking their minimum.

**Transfer of dissociation.** Use the sign lemma with \(m=d+1\) and put \(a'=c(a)\cdot z\). Comparing two distinct points uses a row of sup norm at most 2, so their order is preserved. For \(S,T\subseteq U\) cancel their common elements. The resulting row has every coordinate bounded by \(|S\mathbin{\triangle}T|\le|U|\le d+1\). Thus all indicated short-sum comparisons are preserved. The dissociated \(B\) stays dissociated, and each \((d+1)\)-element subset stays dependent. Every larger subset contains such a dependent subset. Finally \(|a'|\le d\max_i|z_i|\), as asserted.

## A smaller interval for the dimension test

For \(d\ge3\), retaining numerical order and the value of \(d(A)\) requires only the interval

\[
 [-J_d,J_d],\qquad J_d=D_d(d+1)^{d-1},
\]

where \(D_d\) is the largest absolute determinant of a \(d\times d\) matrix with entries in \([-1,1]\). Thus \(D_d\le d^{d/2}\). Multilinearity in the individual entries attains this maximum on sign matrices. In particular \(D_4=16\), with equality in Hadamard's inequality attained by a Hadamard matrix of order four.

Keep all original equalities from the large box \(W\). For inequalities impose the oriented constraints only for nonvanishing rows of sup norm at most 2. The vertex argument still applies since it uses just the unit rows to guarantee a new tight constraint. The model keeps original equalities witnessing dependence of each \((d+1)\)-subset. It retains distinct points in order and keeps the marked \(B\) dissociated, since differences of two codes have sup norm at most 2 and subset-sum differences in \(B\) have sup norm at most 1. Signs of individual points survive as well.

Let \(r\) be the number of large-box equality rows in the selected nonsingular active matrix, and \(t=d-r\) the number of oriented inequality rows. If \(t=0\), the vertex is zero. Otherwise, for a code \(c\in\{-1,0,1\}^d\), the integer model value \(c\cdot z\) is, up to a common sign, the sum of the determinants obtained by replacing each of the \(t\) inequality rows of \(M\), one at a time, by \(c\). This follows by expanding \(c^{\mathsf T}\operatorname{adj}(M)u\) along the nonzero entries of \(u\). Each determinant has absolute value at most \(D_d m^r 2^{t-1}\), by dividing the rows by their sup-norm bounds. Since \(m=d+1\ge4\) and \(t\le2^{t-1}\) for \(t\ge1\), one has \(t2^{t-1}\le m^{t-1}\). The stated \(J_d\) follows. For \(d=1\) one may use \(J_1=1\), and for \(d=2\) the same determinant calculation yields \(J_2=8\).

At \(n=64\), a counterexample exists exactly when there are 32 distinct positive integers in \([1,62208]\) without a dissociated six-element subset. Any 64 distinct reals represent at least 32 nonzero sign classes. Positive representatives preserve dissociation, since its signed-relation criterion is unchanged by individual sign flips. Conversely, 32 distinct positives produce 65 distinct reals upon adding zero and all negatives, with the same dimension. The model just proved preserves positivity. For \(d=5\) subtracting the first row from the remaining four in a sign matrix makes its determinant divisible by 16, while Hadamard gives absolute value at most \(5^{5/2}<64\). The all-ones matrix minus twice the identity attains \(3(-2)^4=48\), so \(D_5=48\). Hence \(J_5=48\cdot6^4=62208\), and the lower-dimensional bounds are smaller. The current Plasma research note proves the floor bound for \(n\le63\) and lists the dimension-five gap. The companion eighteen-odd-integers argument settles this finite test without exhaustive search. [The sixty-four-point layer](OddEighteen.md) [Current bounds and valuation-layer proof](https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch)

The same calculation for \(n=32\) gives 16 positive integers in \([1,2000]\) because \(J_4=16\cdot5^3\). This illustrates an already settled size. Ferudun's earlier manuscript proved the sharp bound through 31. The newer Plasma analysis gives at most 14 positive points of dimension at most four. [Ferudun's small cases](https://eulersolve.org/papers/ep-963/) · [Plasma's later bound](https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch)

## A five-dimensional bound using the actual six-point relations

At \(n=64\) the upper endpoint in the positive integer test improves further to

\[
 \boxed{\left\lfloor14400\sqrt5\right\rfloor=32199.}
\]

Choose for each six-point subset a single true dependence on at most six of its points. For a positive configuration the signed codes appearing in this relation are distinct vectors in \(\{-1,0,1\}^5\). Indeed equal signed codes would give either identical points or two positives with sum zero. The resulting integer equation has coefficient row given by their sum. Retain only these homogeneous equations, deleting any identically zero row and dividing each remaining row by its coordinate gcd. For nonzero inequalities retain the box of radius two, as in the dimension-only model. These data suffice for preserving positivity, distinctness, and dimension. Each large equation row now has Euclidean norm at most \(\sqrt{120}\), as shown below. Each inequality row has norm at most \(2\sqrt5\), and a code has norm at most \(\sqrt5\). Hence, with \(t\ge1\) tight inequality rows, row expansion and Hadamard bound an individual model point by

\[
 t\sqrt5\,(\sqrt{120})^{5-t}(2\sqrt5)^{t-1}
 =14400\sqrt5\;t\,6^{-(t-1)/2}\le14400\sqrt5.
\]

The final inequality uses \(t\le2^{t-1}\le6^{(t-1)/2}\). Lower-dimensional models have smaller bounds. This calculation is specific to positive points.

**The row-norm bound.** Take the sum \(r\) of at most six distinct ternary vectors in five dimensions. If there are at most four terms then \(\|r\|_2^2\le80\). With exactly five terms, reflect coordinate signs so that all sums are nonnegative. The single largest possible coordinate total of a ternary vector is five and every other vector has total at most four. Consequently \(\|r\|_1\le21\), each coordinate is at most five, and \(\|r\|_2^2\le 5\|r\|_1\le105\).

For six terms, reflect coordinates again. Write each point as \(\mathbf1-x\) with \(x\in\{0,1,2\}^5\). If one point has a predecessor \(x-e_j\) missing from the family, move to that predecessor. Every coordinate of the sum stays nonnegative and none decreases. The total deficit decreases, so the process ends in a six-point order ideal. Let \(k\) be its number of active deficit coordinates. The ideal contains zero and all \(k\) of their unit vectors.

- If \(k=5\), the terminal sum is \((5,5,5,5,5)\). An original sum equal to this terminal, up to signs, becomes a vector of ones after dividing by the gcd. Any other sum dominated by it has squared norm at most \(4\cdot25+16=116\).
- If \(k=4\), the sixth point is either a doubled unit vector or the sum of two distinct units. The sorted coordinate sums are respectively \((3,5,5,5,6)\) and \((4,4,5,5,6)\), of squared norms 120 and 118.
- If \(k=3\), both extra points have coordinate sum two. A point of coordinate sum at least three would require at least two further degree-two predecessors, since each coordinate is at most two. The added deficits of the two distinct quadratic points sum to four and are at most three in one coordinate. Their most concentrated possibility is \((3,1,0)\), so the three varying coordinate sums have squared total at most \(2^2+4^2+5^2=45\). The two fixed sums of six give at most 117 overall.
- If \(k=2\), the six variable-coordinate points form a subset of a ternary square. Their sum equals the negative sum of the three omitted points. For three distinct points in that square, a coordinate of magnitude three forces the other coordinate sum to zero. If neither reaches three, both magnitudes are at most two. Their squared norm is at most nine, and the three fixed coordinates give at most 117 overall. The ternary line contains only three points, excluding \(k<2\).

Thus every nonzero row after dividing by its gcd has squared norm at most 120. The vector with sorted coordinates \((3,5,5,5,6)\) attains the geometric bound for six arbitrary distinct ternary vectors.

## What every hypothetical 32-point positive counterexample must look like

Here we use Plasma's positive-set theorem for intrinsic rank defect at most three. Let \(P\) be any finite positive real set, \(d=d(P)\), and let \(R\subseteq\mathbb Q^P\) be generated by a chosen family of true nonzero ternary relations, such that each \((d+1)\)-subset contains the support of a chosen relation. Only relations supported on at most \(d+1\) points are needed. Put \(r=\dim(\mathbb Q^P/R)\). Then

\[
 r\ge d-3\quad\Longrightarrow\quad |P|\le 2^d-1.
\]

To see this, take the images of the coordinate vectors in \(V=\mathbb Q^P/R\). The original real evaluation factors through \(V\), so these points are distinct and have a positive evaluation. Their original maximum dissociated subset remains dissociated in \(V\). Every \((d+1)\)-subset still has one of the chosen relations. Hence their dimension in \(V\) is exactly \(d\). In a sufficiently small open neighborhood of the original real functional, choose a functional avoiding the finitely many hyperplanes perpendicular to nonzero ternary sums of the coordinate images. A finite union of proper linear hyperplanes has empty interior, so this choice preserves positivity and distinctness. The chosen generators remain zero, and every ternary vector vanishing under this functional lies in \(R\). Thus the full ternary relation space of the resulting positive real set equals \(R\). The integer lattice generated by the labelled vectors in \(V\) is free of rank \(r\). The chosen positive functional preserves all its ternary relations on those labels, as required by Plasma's theorem. It applies to **every** choice of the covering family, in particular to the family of all vanishing relations on at most \(d+1\) labels. [Plasma, parity-fiber bound, equation (3)](https://erdosproblems.ai/wiki/research/erdos_963/parity_fibers)

If 32 positive reals had dimension at most five, Plasma's dimension-four result would force their dimension to be five. In the implication above we must have \(r<2\). The original nonzero evaluation gives \(r\ge1\), so every covering matrix has rank 31 over \(\mathbb Q\). Its real kernel is a rational line. After dividing by a positive real scalar, the given configuration itself therefore is a primitive positive integer set. The dimension-only bounded model respects its short relations, hence also lies on this line. A positive scalar taking a primitive integral vector to an integral vector is an integer (use Bézout on the coordinates), so the given primitive representative itself has maximum at most 32199, using the actual six-point relations. This gives a restriction on each individual candidate, including positive sets with both parities.

## A finite-field equivalence valid for every sufficiently large prime

**Theorem 2.** Write \(m=d+1\). For every prime

\[
 p>(m\sqrt d)^d
\]

and every \(d\ge1\), the maximum size of a finite real set of dissociation dimension at most \(d\) equals the maximum size of such a subset of the additive group of \(\mathbb F_p\). In fact any labelled configuration of actual dimension at most \(d\) in either field transfers to the other with its full family of dissociated subsets. For short sums this retains equality and inequality of values in the sense of distinctness. The finite field has no accompanying order.

**Proof.** First work in actual dimension \(d\). Every square minor of order \(s\le d\) of an integer matrix with rows in \(W\) has absolute value at most \((m\sqrt{s})^s\le(m\sqrt d)^d\). Nonzero minors thus survive reduction modulo \(p\). The rational, real and finite-field ranks agree for each matrix of these rows, including matrices obtained by appending any row of \(W\).

Represent the original set by ternary codes as above, with \(b\) now over either field, and put \(Z=\{r\in W:r\cdot b=0\}\). For each \(r\in W\setminus Z\), appending \(r\) raises the rank of \(Z\) in the source field. It therefore raises the rank in the target field as well. Consequently the functional \(r\) defines a proper hyperplane on the common kernel \(V\) of \(Z\) in the target. A characteristic-zero vector in \(V\) avoiding the union exists since a finite union of proper hyperplanes cannot cover a vector space over an infinite field. In the finite-field direction if \(k=\dim V\ge1\), each hyperplane contains \(p^{k-1}\) out of \(p^k\) points, and the number of different forbidden hyperplanes is less than \(p\), by the count below. With no forbidden rows the zero vector suffices. A forbidden row implies \(k\ge1\). Hence there is a target vector with exactly the prescribed vanishing rows. Distinctness and short relations transfer as before. Actual dimensions smaller than \(d\) satisfy the same inequalities, and dimension zero is immediate. Both maxima exist since a maximum dissociated set of size \(j\le d\) spans at most \(3^j\) points in ternary coordinates.

To count forbidden hyperplanes, take one representative from each pair of opposite primitive rows in the box. Multiples by a nonzero scalar of magnitude at most \(m<p\) define the same hyperplane. For \(d\ge5\) one has \(2m+1\le m\sqrt d\), so even the number of all rows is at most \((m\sqrt d)^d\). For \(d=4\) halving the number of nonzero rows gives \((11^4-1)/2=7320<10^4\). For \(d=3\), remove multiples of 2 and 3 from the nonzero rows and identify opposites. This gives \((9^3-1-(5^3-1)-(3^3-1))/2=289<(4\sqrt3)^3\). The two removed families are disjoint outside zero. For \(d=2\) the same count gives \((7^2-1-2(3^2-1))/2=16<18\). There is a single direction for \(d=1\). This proves the stated threshold in every dimension.

In the next dyadic case \(d=5\) every minor of order \(s\le5\) is bounded by \(D_s6^s\le D_5 6^5=373248\). The inequality \(D_s\le D_5\) follows by appending identity blocks with zero off-diagonal entries. Even the half-count of nonzero rows is only \((13^5-1)/2=185646\). Consequently the two-way equivalence already holds for any prime \(p>373248\), for example \(p=373273\).

For the specific \(64\)-point question, the field can be reduced further to **\(\mathbb F_{157747}\)**. More generally, every prime \(p>120^{5/2}\) suffices for the equivalence of the two \(64\)-point assertions. In the direction from a real counterexample, take its 32 positive representatives in \([1,32199]\) and reduce their positives, negatives and zero modulo \(p\). They give 65 distinct field elements as \(p>64398\), and every genuine integral dependence remains valid. In the opposite direction, take 32 nonzero antipodal classes of a 64-element field counterexample and choose one representative in each. They have dimension at most five. Choose ternary codes on a maximum dissociated subset and pad with zero coordinates to length five if necessary. For each six labels select one dependence. Its integer coefficient row is a sum of at most six distinct ternary vectors, since the labels lie in distinct antipodal classes. Divide each nonzero row by the gcd of its coordinates, a unit modulo \(p\). The resulting equation rows have norm at most \(\sqrt{120}\). Forbid the zeros of the finitely many rows \(c_i\) and \(c_i\pm c_j\) from distinct labels, each of norm at most \(2\sqrt5\). Every minor of order \(s\le5\) of a matrix of equation rows together with any one forbidden row has absolute value at most \((\sqrt{120})^s\le120^{5/2}\). Ranks therefore agree between the two fields. Over the reals, choose a common zero of the equation rows that avoids all forbidden hyperplanes, using the rank argument above. The 32 absolute values of the resulting nonzero and non-antipodal evaluations are distinct positives. Every six have a collision by their chosen dependence, also after sign flips. This argument preserves the existence of a counterexample at this cardinality. The larger modulus above handles the entire family of configurations and short equalities.

For one direction, the bounded integer model can also be reduced directly modulo any prime \(p>(d+1)H_d\), since every pertinent integer signed sum has absolute value less than \(p\). The rank argument supplies the converse for every prime in the displayed range.

## Fixed-size consequence and prior work

For a fixed \(k\ge2\), set \(d=k-1\). The assertion that every \(2^k\)-element real set has a dissociated \(k\)-subset is equivalent to that assertion for subsets of \([-H_d,H_d]\cap\mathbb Z\), and separately to that assertion for subsets of \(\mathbb F_p\) for any prime satisfying Theorem 2. Only a counterexample needs to be transferred, and its actual dimension is at most \(d\). Each bound is nondecreasing in dimension. A proposed counterexample can equivalently be represented by a ternary coordinate family and its finite vanishing pattern. These are effective finite reductions, with rapidly growing search spaces.

Plasma's closely related cofactor bound is quantitative under a rank-one short-presentation hypothesis. It bounds the *given primitive* set by \(d(d+1)^{d-1}(d-1)^{(d-1)/2}\), which gives 103680 in dimension five. The present model allows any rank and can change the primitive set. If the given primitive set does have a rank-one short presentation, the common kernel forces the constructed integer model to be a positive rational multiple of the original integer vector, and primitivity forces that multiple to be a positive integer. In this special case the specialized bound 32199 applies to the given set itself. [Plasma's rank-one finite-height theorem](https://erdosproblems.ai/wiki/research/erdos_963/short_relation_height)

The problem-specific literature also records qualitative integer modelling. Zhang's Corollary 7.4 independently implies a quantitative height of the form \(\exp(O(d\log d))\) for the equality version. Apply it to the \(d+1\) distinct letters \(\{0,b_1,\ldots,b_d\}\) with Freiman order \(q=d(d+1)\). Each bounded row equality pads with zeros to an equality of two \(q\)-term sums. Translate the alphabet model by the image of zero, then take ternary combinations. This gives model height at most \(d\sum_{j=0}^{d-1}q^j\) for \(d\ge2\). Zhang also describes Shin's bound for short ordered addition tables. The direct determinant argument above exploits a coordinate box and gives its stated smaller leading exponent in \(d\) by an elementary sign-pattern compression argument. The uniform growth rate and the integer reduction are therefore already consequences of prior work. [Problem-specific qualitative reduction](https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch) · [Zhang, Corollary 7.4 and prior work](https://arxiv.org/html/2609.08915v2#S7)

Bilu, Lev and Ruzsa's direct rectification theorem also implies the finite-field to integer direction for \(p\ge(2q)^{d+1}\), by applying their Freiman isomorphism to the same anchored alphabet. This gives another direct source for a bound of the same qualitative growth rate. [Bilu–Lev–Ruzsa, Theorem 3.1](https://link.springer.com/content/pdf/10.1007/PL00009351.pdf#page=5)

## Verification scope

`ShortRelationTransfer.lean` proves the bound on each ternary coordinate of a difference of subset sums, transfer of bounded short relations, transfer of the entire family of dissociated subsets under the dimension hypothesis, the bridge to mathlib's `AddDissociated`, and the effective integer-to-`ZMod` implication. The six axiom audits at the end of the file print their dependencies when the file is checked. The polyhedral existence proof, Hadamard estimates, the generic rank argument, and the finite-field realization are mathematical proofs above. `python3 -B research/reference-proofs/erdos-963/check_models.py` checks exact rational vertex certificates and separately audits the small five-dimensional calculation.
