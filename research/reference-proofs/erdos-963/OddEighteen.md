# Eighteen positive odd integers contain a dissociated six-set

A set is **dissociated** if it has no nonzero relation with coefficients in
\(\{-1,0,1\}\). It is **affinely dissociated** if it has no such relation
whose coefficients sum to zero. These conditions describe distinct subset
sums and distinct subset sums of each prescribed cardinality, respectively.

We use three results from the Plasma research notes. Eight distinct real
numbers contain an affinely dissociated five-set. Fourteen contain an
affinely dissociated six-set. A seven-point real set with no affinely
dissociated five-set has the form
\[
 t+\{0,\pm a,\pm b,\pm(a+b)\},\qquad 0<a<b.
\]
[Eight-point theorem](https://erdosproblems.ai/wiki/research/erdos_963/affine_eight) · [Fourteen-point theorem and seven-point classification](https://erdosproblems.ai/wiki/research/erdos_963/affine_fourteen)

## Four signed residue classes

Suppose that eighteen distinct positive odd integers contain no dissociated
six-set. Change the sign of each element so that it is 1 or 3 modulo 8.
Different representatives remain distinct because their absolute values
were distinct. Individual changes of sign preserve ordinary dissociation,
by changing the corresponding coefficients of every relation. The
following arguments concern the resulting **signed integers**.

Let \(C_i\) denote the representatives of residue \(3^i\bmod16\) and let
\(k_i=|C_i|\), with indices taken modulo four. The residues in order are
1, 3, 9, 11. The opposite classes \(C_i,C_{i+2}\) share a unit residue
modulo eight. On at most six elements of their union, a ternary relation
has coefficient sum divisible by eight and of magnitude at most six, so
is balanced. The fourteen-point theorem gives
\[
                         k_i+k_{i+2}\le13.                    \tag{1}
\]

We will use a binary split. Suppose \(X,Y\) occupy the residues \(a,a+q\)
modulo \(2q\). In a balanced relation on elements of \(X\) and one
\(y\in Y\), subtract \(a\) times the coefficient sum and reduce modulo
\(2q\). This gives \(q\varepsilon_y=0\bmod2q\), hence
\(\varepsilon_y=0\). Thus every affinely dissociated subset of \(X\)
remains affinely dissociated after adjoining \(y\). Every integer set
with at least two elements admits such a split into two nonempty classes.
Take \(q\) to be the largest power of two dividing all its differences.
In particular, if \(k_{i+2}>0\), then \(C_i\) contains no affinely
dissociated five-set, and \(k_i\le7\) by the eight-point theorem.

There is another way to force the same bound. If \(D\subset C_i\) is an
affinely dissociated five-set, then \(D\) is ordinarily dissociated. Every
\(z\in C_{i-1}\) has a ternary representation on \(D\), since a dependence
on \(D\cup\{z\}\) must use \(z\) with coefficient \(1\) or \(-1\).
The representation coefficient sum is \(3^{-1}\equiv-5\bmod16\), so all
five coefficients are \(-1\) and \(z=-\sum D\). Therefore
\[
   k_{i-1}\ge2\quad\Longrightarrow\quad
   C_i\text{ has no affinely dissociated five-set and }k_i\le7. \tag{2}
\]
We also have
\[
                       k_i\ge9\quad\Longrightarrow\quad k_{i-1}=0. \tag{3}
\]
Indeed, any nine distinct integers contain two affinely dissociated
five-sets of different total. Use their first nonconstant binary split,
with \(X\) the larger part. Every five distinct reals contain an affinely
dissociated four-set. In increasing order, the quadruples formed by the
first three points with either of the last two cannot both satisfy the
sole possible pair equality, smallest plus largest equals the sum of the
middle two. Choose such a quadruple \(D\subset X\). If \(|Y|\ge2\),
adjoin in turn two different points of \(Y\). If \(Y\) is a singleton,
\(X\) contains eight points. Take one affine five-set in \(X\) and
\(D\cup Y\). Their totals differ modulo \(2q\). Applying the preceding
representation argument to both totals proves (3).

## Common three-element sums

For an integer set \(X\) of size at least five define
\[
 K(X)=\bigcap_{\substack{D\subset X,\ |D|=4\\D\ {\rm affinely\ dissociated}}}
        \left\{\sum_{x\in T}x:T\subset D,\ |T|=3\right\}.
\]
Then \(|K(X)|\le3\) for \(|X|=5\), \(|K(X)|\le2\) for \(|X|=6\),
and \(K(X)=\varnothing\) for \(|X|\ge7\).

To prove this, use the first nonconstant binary split \(X=U\sqcup V\),
with residues \(u,u+q\bmod2q\) and \(|U|\ge|V|\). For every triple
\(T\subset U\) and \(v\in V\), the quadruple \(T\cup\{v\}\) is affinely
dissociated because any three distinct reals are affinely dissociated.
Any \(w\in K(X)\) must have one of two residues modulo \(2q\).

- If \(w\equiv3u\), then \(w=\sum T\) for every triple \(T\subset U\).
  This is impossible if \(|U|\ge4\), and specifies one value if \(|U|=3\).
- If \(w\equiv3u+q\), then for every \(v\in V\) the value \(w-v\)
  must be a pair sum of every triple in \(U\). Distinct pairs of fixed
  sum form a matching. On five or more vertices a matching has an
  independent triple. On four vertices it meets every triple only if
  it is a perfect matching, which determines its sum as \((\sum U)/2\).
  This residue is therefore impossible if \(|U|\ge5\) or if
  \(|U|=4,\ |V|\ge2\). For \(|U|=4,\ |V|=1\) it gives at most one value.

The remaining splits are \(3+3\) and \(3+2\). In a \(3+3\) split apply
the first bullet to each of the two classes, giving at most one value in
each residue. In a \(3+2\) split the first bullet gives at most one value.
In the other residue \(w\) lies in two distinct translates of the same
three-element set of pair sums of \(U\). Their intersection has at most
two elements, because a finite nonempty real set cannot equal a nontrivial
translate. This proves the bounds.

Fix an affinely dissociated four-set \(D\subset C_i\) and
\(y\in C_{i+2}\). The binary split and reduction modulo eight make
\(D\cup\{y\}\) ordinarily dissociated. Each \(z\in C_{i+1}\) has a ternary
representation on these five elements. Its coefficient sum is 3 or
\(-5\), by reduction modulo eight. In the first case, with \(r=3^i\),
we get \(z\equiv3r+8\varepsilon_y\equiv3r\bmod16\). Thus
\(\varepsilon_y=0\), and \(z\) is a triple sum of \(D\). In the second
case \(z=-\sum D-y\). In particular, if \(k_i\ge5\) and \(k_{i+2}>0\),
then \(k_{i+1}\le5\). If \(k_{i+2}\ge2\), two choices of \(y\) force
each \(z\) into the triple sums for every such \(D\). This proves
\[
\begin{array}{c|ccc}
  k_i &5&6&\ge7\\ \hline
  \text{upper bound on }k_{i+1}\text{ when }k_{i+2}\ge2 &3&2&0 .
\end{array}                                                   \tag{4}
\]

## Occupancy patterns for eighteen points

If all four classes have size at least two, (4) excludes a class of size
seven or more. Each class of size five or six and its successor have
combined size at most eight. These pairs are disjoint, since their
successors have size at most three. Each remaining class has size at
most four. The total is at most sixteen.

If all four classes occur, every class has size at most seven because
its opposite occurs. Two singleton classes give at most sixteen points.
In the remaining singleton case rotate the indices so that the sizes are
\(1,b,c,d\) with \(b,c,d\ge2\). By (1), \(b+d\le13\), so \(c\ge4\).
Applying (4) at the class of size \(b\) gives \(b\le4\). Thus \(c+d\ge13\),
so both \(c,d\ge6\). Applying the bound \(k_{i+1}\le5\) at the class
of size \(c\), whose opposite is the singleton, now contradicts \(d\ge6\).

If precisely three classes occur, rotate to sizes \(0,b,c,d\).
The opposite classes of sizes \(b,d\) each have at most seven points.
If \(b=1\), then \(c\ge10\), contradicting (3). For \(b\ge2\), (2)
gives \(c\le7\). Thus \(d\ge2\), while \(c\ge4\) because \(b,d\le7\).
Formula (4) implies \(b\le4\). The only possible pattern is \(0,4,7,7\).
Both seven-point classes have a predecessor of size at least two and
hence both have no affinely dissociated five-set by (2).

One occupied class or two opposite occupied classes violate (1).
For two adjacent occupied classes, call them \(A,B\), in that order, of
residues \(r,3r\bmod16\). Both sizes are between five and thirteen by
(1). By (2), \(|B|\le7\), so \(|A|\) is eleven, twelve or thirteen.
Use the first nonconstant binary split \(A=X\sqcup Y\), now with \(q\ge16\).
Write \(a,a+q\bmod2q\) for its residues and take \(|X|\ge|Y|\).
Neither part has an affinely dissociated five-set, since adjoining a point
of the other part would give an affinely dissociated six-set of a single
residue modulo sixteen and hence an ordinarily dissociated six-set.
Thus both sizes are at most seven.

Take an affinely dissociated four-set \(D\) in either part, when one
exists, and a point \(y\) in the other. Again \(D\cup\{y\}\) is ordinarily
dissociated. Every \(z\in B\) has a ternary representation on it, now
with coefficient sum **exactly three**, since 3 modulo sixteen is the
only possibility between \(-5\) and 5. Thus every \(z\in B\) is
\(3a\bmod q\). For \(z\equiv3a\bmod2q\), every choice \(D\subset X\),
\(y\in Y\) forces \(\varepsilon_y=0\), so \(z\in K(X)\) if \(|X|\ge5\).
The other residue \(3a+q\bmod2q\) gives the same conclusion for \(K(Y)\)
if \(|Y|\ge5\).

For \(|A|=13\), the split \(7+6\) implies \(|B|\le0+2=2\).
For \(|A|=12\), the splits \(7+5\) and \(6+6\) give \(|B|\le3\) and
\(|B|\le4\), respectively. For \(|A|=11\), a \(6+5\) split gives
\(|B|\le5\) whereas \(|B|=7\). Only \(7+4\) remains. Its seven-point
part has no affinely dissociated five-set by the binary split. The
seven-point class \(B\) has none by (2).

Every eighteen-point failure consequently supplies seven signed integers
of residue \(r\bmod16\) and seven of residue \(3r\bmod16\), with \(r\)
odd. The latter seven form a translated hexagon and its center by the
seven-point classification.

## Excluding the two adjacent seven-point sets

Call the two sets \(X,Y\), respectively. Take two points \(x,x'\) of
\(X\) and an affinely dissociated four-set \(Q\subset Y\). A relation
on the six points has coefficient sums \(s,t\) in the two groups.
Reduction modulo sixteen gives \(s+3t=0\bmod16\). Since
\(|s|+3|t|\le14\), this gives \(s+3t=0\), and \(|s|\le2\) forces
\(s=t=0\). A relation using only \(Q\) contradicts affine dissociation.
Consequently \(|x-x'|\) must belong to \(\Delta(Q)\), the set of
positive absolute differences between sums of two disjoint equal-size
subsets of \(Q\). This must hold for every such \(Q\).

These balanced differences do not change upon translation, so write
\(Y=\{0,\pm a,\pm b,\pm(a+b)\}\), with \(0<a<b\), when computing them.
The quadruples
\[
 Q_1=\{-a,0,a,a+b\},\qquad Q_2=\{-a-b,0,a,a+b\}
\]
are affinely dissociated. In their increasing orders, smallest plus
largest is respectively \(b,0\), while the middle pair sums to \(a\).
Writing \(S=\{a,b,a+b,2a+b\}\), the six pairwise gaps and the three
disjoint-pair-sum differences give
\[
 \Delta(Q_1)=S\cup\{b-a,2a,3a+b\},\qquad
 \Delta(Q_2)=S\cup\{a+2b,2a+2b,3a+2b\}.
\]
The three terms supplementing \(S\) in the second set exceed both
\(b-a\) and \(2a\). The intersection thus has at most five elements.
Seven distinct elements of \(X\) have at least six positive differences,
obtained by subtracting the smallest one from the other six. This is a
contradiction.

## The 64-point layer

For a finite positive real set of ordinary dimension at most five, use a
primitive integral realization preserving ternary relations and positivity.
There is an odd member. Adjoining it to any dissociated subset of the
even part preserves dissociation by reduction modulo two. The even part
therefore has dimension at most four and hence contains at most fourteen
elements. The odd part has at most seventeen by the argument above.
The positive set has at most \(17+14=31\) elements. For an arbitrary
real set, taking absolute values of its nonzero elements preserves
dimension and gives at most two original elements per positive point.
There is at most one zero, yielding at most \(2\cdot31+1=63\) original
elements in dimension at most five. Every set of \(n\ge64\) distinct
reals consequently contains a dissociated six-set. For \(64\le n\le127\),
this proves the conjectured lower bound \(\lfloor\log_2 n\rfloor=6\).
[Integer realization, sign reduction, and the positive dimension-four bound](https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch)
