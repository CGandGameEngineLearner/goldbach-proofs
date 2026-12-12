# Positive and odd sets of intrinsic rank defect at most four

Let $P$ be a nonempty finite set of positive reals, and let $d$ be the maximum size of a dissociated subset. In $\mathbb Q^P$, let $T$ be the rational span of all ternary vectors $c\in\{-1,0,1\}^P$ satisfying $\sum_{x\in P}c_xx=0$. Put $\rho=\dim_{\mathbb Q}(\mathbb Q^P/T)$. If $d-\rho\le4$, then

$$
 |P|\le 2^d-1.
$$

At $d-\rho=4$ one has the sharper bound $|P|\le2^d-2$. If all elements of $P$ are odd integers, then $|P|\le2^{d-1}$ throughout $d-\rho\le4$.

**Proof.** Write $F(k)$ for the maximum size of a positive odd integer set of dissociation dimension at most $k$, and $G(k)$ for the corresponding maximum over positive real sets, with $G(0)=0$. The seventeen-point theorem gives $F(5)\le16$. The previously established small cases give $F(k)\le2^{k-1}$ for $1\le k\le4$, $G(k)\le2^k-1$ for $0\le k\le3$, and $G(4)\le14$. [Seventeen-point theorem](OddSeventeen.md) · [Positive dimension-four bound](https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch)

In the universal rational lift, the coordinate images generate a free abelian lattice of rank $\rho$. Set $t=d-\rho\ge0$. Plasma's parity-fiber inequalities (1) and (2) give

$$
 |P|\le(2^\rho-1)F(t+1)+G(t),\qquad
 |P|\le2^{\rho-1}F(t+1)\quad\text{for positive odd integer sets}.
$$

For $t\le4$, substituting the bounds above gives $(2^\rho-1)2^t+2^t-1=2^d-1$ in the first inequality and $2^{\rho-1}2^t=2^{d-1}$ in the second. When $t=4$, the bound $G(4)\le14$ improves the first inequality by one. In particular any six-dimensional counterexample to either corresponding cardinality bound must have intrinsic rank one. [Plasma's parity-fiber inequalities and intrinsic-rank hypotheses](https://erdosproblems.ai/wiki/research/erdos_963/parity_fibers)
