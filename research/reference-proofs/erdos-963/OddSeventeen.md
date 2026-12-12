# The dimension-five bound for positive odd integers

Using the notation of the eighteen-point argument, we show that every
seventeen distinct positive odd integers contain a dissociated six-set.
The argument uses the two local results for six and seven adjacent
representatives, in addition to the two-seven-point exclusion. [Four signed classes, common triple sums, and the two-seven-point exclusion](OddEighteen.md)

Suppose seventeen such integers have no dissociated six-set. Choose the
signed representatives in the four classes $C_i$ of residue
$3^i\bmod16$. Write $k_i=|C_i|$, with indices modulo four. The
representation lemmas (1)–(4) and the binary splitting argument of the
eighteen-point proof apply unchanged, since they use the absence of a
dissociated six-set and make no assumption on the number of representatives.

One elementary improvement handles a singleton opposite class. For
$k_i\ge5,\ k_{i+2}\ge1$, we have
$$
                            k_{i+1}\le4.                         \tag{5}
$$
Indeed, fix $y\in C_{i+2}$. For each affinely dissociated four-set
$D\subset C_i$, its four triple sums together with $-\sum D-y$
contain $C_{i+1}$. If the latter has five elements, all five candidates
are distinct and constitute exactly $C_{i+1}$. Their total is
$2\sum D-y$, so every such $D$ has the same total. Choose any five
increasing points of $C_i$. Of the quadruples formed from the first
three and either of the last two, at least one is affinely dissociated.
Likewise the last three and either of the first two give another affinely
dissociated quadruple. The two selected quadruples omit different points
of the five and thus have different totals. This proves (5).

## All occupancy cases

When all four classes have size at least two, (4) gives a total at most
sixteen by pairing each class of size at least five with its successor.
When all four occur, each has size at most seven. Two singleton classes
therefore give at most sixteen points. If precisely one is a singleton,
rotate the sizes to $1,b,c,d$. Here $b,d\ge2$ and $b+d\le13$.
If $c\le3$, a total of seventeen requires $c=3$ and $b+d=13$,
hence $b\ge6$. Formula (4) would give $c\le2$. If $c\ge4$,
(4) forces $b\le4$. For $c=4$ the sum is at most
$1+4+4+7=16$. For $c\ge5$, (5) gives $d\le4$, again leaving at
most $1+4+7+4=16$ points.

For exactly three occupied classes rotate the sizes to $0,b,c,d$.
We have $b,d\le7$ and $b+d\le13$. If $b=1$ then $c\ge9$,
contradicting (3). Thus $b\ge2$ and (2) gives $c\le7$.
Consequently $d\ge2$, and (1) gives $c\ge4$. Formula (4) forces
$b\le4$, so the only possibilities are
$$
                  (0,3,7,7),\quad(0,4,6,7),\quad(0,4,7,6).
$$
In each case the last two classes have residues $r,3r\bmod16$.
By (2) neither contains an affinely dissociated five-set, so each
seven-point class is a translated hexagon and its center.

For two occupied classes the thirteen-point bound (1) rules out opposite
classes, as it rules out a single occupied class. Call the two adjacent
classes $A,B$ in successor order. Both have size at least four and
at most thirteen. By (2), $|B|\le7$, so $10\le |A|\le13$.
Use the first nonconstant binary split $A=X\sqcup Y$ as in the
eighteen-point proof. Both parts have size at most seven and no affinely
dissociated five-set. When both sizes are at least five we have
$|B|\le |K(X)|+|K(Y)|$.

- For $|A|=13,\ |B|=4$, the split $7+6$ would give $|B|\le2$.
- For $|A|=12,\ |B|=5$, the splits $7+5$ and $6+6$ would give
  $|B|\le3$ and $|B|\le4$, respectively.
- For $|A|=11,\ |B|=6$, the split $6+5$ gives $|B|\le5$.
  The remaining split $7+4$ supplies a seven-point hexagon in $A$
  preceding six points in $B$.
- For $|A|=10,\ |B|=7$, the split $5+5$ gives $|B|\le6$.
  The splits $7+3$ and $6+4$ supply, respectively, seven or six
  points in $A$ preceding the seven-point hexagon $B$.

In every case a seven-point class has no affinely dissociated five-set.
When seven points precede six, the six-point class also has no affinely
dissociated five-set by (2). The two-seven-point lemma excludes adjacent
classes with seven points each. The six-before-seven lemma excludes six
points preceding a seven-point hexagon. The seven-before-six lemma
excludes a seven-point hexagon preceding six points without an affine
five-set. These three results eliminate all the listed cases. [Two-seven-point lemma](OddEighteen.md) · [Six-before-seven lemma](SixBeforeHexagon.md) · [Seven-before-six lemma](HexagonBeforeSix.md)

Thus the maximum size of a positive odd set of dissociation dimension at
most five is at most sixteen, the proposed strong odd bound in dimension
five. Combined with the fourteen-point upper bound on its even part,
a primitive positive integer set of dimension at most five has at most
thirty elements, and an arbitrary real set of that dimension has at most
sixty-one elements. In particular every set of at least sixty-two distinct
reals contains a dissociated six-set. [Integral realization, even-part reduction, and the positive dimension-four bound](https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch)
