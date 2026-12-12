# Sharp ordinary dissociation bounds in small dimensions

Every set of seven distinct positive integers contains four elements whose sixteen subset sums are pairwise distinct. The integers from 1 through 6 have no such four-element subset. This is the integer instance of Plasma’s sharp seven-positive-reals theorem. Plasma’s proof uses parity and matchings. The certificate here proves the same bound by eliminating systems of ordered linear equations. [Plasma’s proof sketch](https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch)

For ordered positive integers \(a<b<c<d\), a collision between distinct subset sums reduces to one of six equalities:
\[
a+d=b+c,\quad d=a+b+c,\quad c=a+b,\quad
d=a+b,\quad d=a+c,\quad d=b+c.
\]
To check the bound, suppose each of the 35 quadruples of seven increasing positive labels has a collision. Each node of the certificate selects a quadruple and branches on the six equations above. The tree has 134 branching nodes. Its deepest split uses six earlier equalities. Each terminal branch contradicts positivity and strict order by integer linear arithmetic.

For five increasing positive odd entries, reduction modulo two shows that a signed relation on their entries has even support. Two entries cannot cancel. Thus every collision is either a one-against-three or a two-against-two equality on some four entries. The public theorem `odd_five_clear` turns the absence of these ten equalities into dissociation. The seven odd numbers 1, 3, 5, 7, 9, 11, 13 have no dissociated five-subset. Plasma’s argument in the cited sketch gives the upper threshold nine and uses the same parity restriction.

Lean checks the signature classification in `Erdos963OrdinarySigns.lean`, which imports `Erdos963SixtyFour`. Compile `Erdos963OrdinarySeven.lean` next to replay the ordered certificate and both concrete lower examples. The latter reduce all candidate subsets and their collisions in the kernel. The six public declarations audited at the ends of the two modules use `propext`, `Classical.choice`, and `Quot.sound`.
