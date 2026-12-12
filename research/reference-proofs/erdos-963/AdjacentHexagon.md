# Two adjacent mod-16 classes cannot have sizes seven and seven

Let $X,Y\subset\mathbb Z$ be disjoint signed sets in the two odd residue classes $r,3r\pmod {16}$, respectively. Signs can be chosen independently on the underlying odd numbers because this preserves dissociation. Suppose $X$ has at least seven distinct points and $Y$ contains a translate of

$$
 H=\{0,\pm a,\pm b,\pm(a+b)\},\qquad 0<a<b.
$$

Then $X\cup Y$ contains a dissociated six-element subset. Any seven distinct points of the form $t+\{0,\pm u,\pm v,\pm(u+v)\}$ have the displayed form. Among the three distinct positive magnitudes $|u|,|v|,|u+v|$, the largest is the sum of the other two. Reorder the smaller two as $a<b$.

For four points $Q$, let $\Delta(Q)$ consist of the positive absolute differences between sums of two equally sized subsets. Common terms may be cancelled, so a nonzero value comes from either one term on each side or from a partition into two pairs. Translation leaves $\Delta(Q)$ unchanged. Four distinct ordered numbers $p<q<s<t$ are affinely dissociated exactly when $p+t\ne q+s$, since the two other pair partitions have strictly ordered sums.

Choose any two distinct points $x,x'$ in $X$, and any affinely dissociated four points from $Y$. In a signed dependence on these six points, let $i,j$ be the net coefficient sums on the two classes. Then $|i|\le2$, $|j|\le4$, and $i+3j\equiv0\pmod {16}$. Since $|i+3j|\le14$, this is integer equality. Since $|i|<3$, it forces $i=j=0$. A nontrivial dependence therefore must use both $x,x'$ with opposite coefficients. If it omitted both points it would contradict affine dissociation of the four. It follows that $|x-x'|\in\Delta(Q)$.

Use, before translation,

$$
 Q_1=\{-a,0,a,a+b\},\qquad Q_2=\{-a-b,0,a,a+b\}.
$$

Their extreme pair sums are $b$ and zero, respectively, whereas their middle pair sums are both $a$. Thus both quads are affinely dissociated for every $0<a<b$, including the arithmetic-progression case $b=2a$. Directly writing the six single-term differences and three pair partitions, with $S=\{a,b,a+b,2a+b\}$, gives

$$
 \Delta(Q_1)=S\cup\{b-a,2a,3a+b\},\qquad
 \Delta(Q_2)=S\cup\{a+2b,2a+2b,3a+2b\}.
$$

The latter three extra values are larger than both $b-a$ and $2a$. Hence $\Delta(Q_1)\cap\Delta(Q_2)\subseteq S\cup\{3a+b\}$, a set of at most five positive values. Subtract the minimum of seven points in $X$ from the other six. The resulting six positive differences cannot all belong to this intersection. For one of those pairs and one of the two quads the six points must be dissociated.

This argument also covers class labels which acquire a minus when multiplied by three: flip the signs of every point of that class to put the labels in the required classes. The shape of a translated centrally symmetric hexagon is unchanged up to replacing its center by its negative. The order of the adjacent classes matters. In the ordered pair $(r,3r)$ the quad is chosen from the latter.

`hexagon_pairs.py` independently checks all 35 quads, their 18 nonzero balanced ternary coefficient vectors and the 21 potentially exceptional reduced slopes. Different formal gap vectors can agree up to sign, or a nonzero vector can vanish, only if the reduced positive slope parameters are both at most eight. Each coefficient has magnitude at most four; testing against the zero vector also covers lost affine independence. The resulting common gap set over all the affine quads is exactly $\{a,b,a+b\}$ except when $b=2a$, where it consists of the five positive multiples of $a$ through $5a$. The proof above needs only two quads and no finite computation.
