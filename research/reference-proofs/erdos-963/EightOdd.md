# Eight positive odd integers contain a dissociated five-set

Let $x_0<\cdots<x_7$ be positive odd integers. Five of the eight have all
32 subset sums distinct. The threshold is sharp. In the seven odd integers
$1,3,5,7,9,11,13$, each of the 21 five-element subsets has a collision.
Both assertions can be checked by the finite integer methods below.

## From subset sums to 56 clauses

Subtract two equal subset sums and cancel their common labels. An ordinary
dependence on at most five odd numbers has even support. Distinct positive
numbers rule out support two. On four ordered elements $a<b<c<d$, the only
possible remaining equalities are $a+d=b+c$ and $a+b+c=d$. For the first
type, the other two partitions into pairs are strictly ordered. For the
second, the singleton must be the largest term.

Thus a counterexample would satisfy 56 simultaneous conditions. For each
five-set of indices, at least one of ten homogeneous linear equations
must hold, two per four-subset. We give an exhaustive certificate for the
incompatibility of these conditions with positivity, ordering and oddness.
The bit lengths and magnitudes of the eight inputs are unrestricted.
[Executable certificate](check_eight_odd.py)

## Checking a branch

Write $g_0=x_0$, $g_i=x_i-x_{i-1}$ for $1\le i<8$. Every $g_i$ must
be strictly positive. Under the equations selected so far, consider first
the closed cone of nonnegative gap vectors. Start with its eight coordinate
rays. To impose the next equation $L(g)=0$, retain the rays $v$ with
$L(v)=0$. For every pair $v,w$ with $L(v)>0>L(w)$ also retain
$L(v)w-L(w)v$, dividing by the gcd of its coordinates.

These rays generate the intersection. In a nonnegative linear combination
with $L(g)=0$, the positive and negative values of $L$ have equal total
mass. Splitting that mass among opposite-sign pairs expresses the vector
using the listed rays. Removing rays whose support strictly contains
another support preserves the cone here: it is the intersection of a
linear subspace with the nonnegative orthant. From a positive vector on
a larger support, subtract a suitable multiple of the smaller one until
a new coordinate vanishes, keeping both terms in that cone. On a minimal
support all nonzero vectors are proportional by the same subtraction
argument. Consequently a strictly positive vector is possible only when
the remaining supports cover all eight coordinates.

Oddness provides a second test. Substitute $x_i=2y_i+1$ into each
selected equation $\sum c_i x_i=0$. The resulting integer equations have
right-hand sides $-\frac12\sum c_i$. A row with coefficient gcd $h>0$
requires $h$ to divide its right-hand side. A zero row requires a zero
right-hand side. After division by $h$, eliminate any nonzero pivot by
integer row combinations and repeat. Rejection at any step contradicts
integer feasibility. Surviving this one-sided test permits further branching.

At each live node omit any clause with an equation already true throughout
its cone. Choose one remaining clause and recurse on **all ten** alternatives.
The checker raises an error if a live node has no remaining clause. The
choice of clause only affects the length of the certificate. The 2,876
branching nodes close in 25,722 positivity or ordering contradictions
and 163 integer divisibility contradictions. These counts also satisfy the
leaf count $9\cdot2876+1$. Run from this directory with
`python3 check_eight_odd.py`. No external packages are needed.

## Consequences for real sets

Write $F_j$ for the maximum size of a positive odd integer set with no
dissociated $(j+1)$-subset, and $U_j$ for the corresponding positive-set
maximum. The computation gives $F_4=7$. The known value $U_3=6$, the
seventeen-odd result $F_5\le16$, and the seven-element result
$F_6\le33$ now give

$$ U_4\le13,\qquad U_5\le29,\qquad U_6\le62. $$

Indeed, model by positive integers, remove the common power of two, and
adjoin one odd point to any dissociated even subset. This proves
$U_j\le U_{j-1}+F_j$. The two signs and zero then give, respectively,
a dissociated five-set among every 28 reals, a six-set among every 60,
and a seven-set among every 126. The integer-to-real and parity transfers
are kernel-checked separately. [Plasma's positive dimension-three bound](https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch)
· [Seventeen odd points](OddSeventeen.md)
· [Thirty-three odd bound](thirty-three-odd/OddThirtyThree.md)
· [Lean parity transfer](Erdos963ParityLift.lean)

## The real threshold for an ordinary five-set is exactly 28

Let $P=\{1,2,3,4,5,6,7,8,9,10,12,13,15\}$. All 1,287 five-subsets of $P$ have a collision, as the checker above verifies directly. Lean independently verifies all 1,287 five-subsets in 64 groups. [Kernel-checked thirteen-point example](Erdos963OrdinaryThirteen.lean) It follows that $U_4=13$. The 27-element real set $P\cup(-P)\cup\{0\}$ also has no dissociated five-set. A subset containing zero or an antipodal pair is dependent. For every other subset, replacing its negative entries by their absolute values translates its multiset of subset sums: complement the membership choices on the negative entries. A collision on the resulting positive subset therefore gives a collision on the original one. This proves the lower example, while the preceding parity argument proves the upper threshold of 28.

The Lean theorem `Erdos963RealCutoffs.bounds` connects three explicit finite inputs to all three real cutoffs in this note. The first input is exactly the eight-odd no-collision assertion in the integer checker. The global seventeen-odd and dimension-six odd bounds are the other two inputs. [Conditional Lean theorem](Erdos963RealCutoffs.lean) · [Connection to ordinary subset sums](Erdos963EightOddTransfer.lean)
