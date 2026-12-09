> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

RIGOROUS_PARTIAL_RESULT

# Route 255 — the fixed stationary reference is a regular zero of the five-coordinate chart

2026-11-28. Sole author `项目内部记录`. I reviewed the inherited Route 251 result. Independent review of the new Route 255 result is pending.

At the original Gamma/unit tuple $(N,\alpha,p,q)=(3,1,3/2,4)$, let $y_*$ be the exact positive stationary reference in the reviewed Route 233 coefficient ball of radius $1/100$. Use $t=(100-r^2)/(100+r^2)$ and $v=(1+t)/2$ throughout. Write $W_*=G(y_*)$, where $G(y)=y+v^4y^5$. Then $c_*=\Pi W_*$ is a nonzero zero of the exact Route 251 five-coordinate residual $R_{10,5}$. It lies strictly inside the original all-ground coefficient ball. The five by five derivative at $c_*$ is invertible and $c_*$ is locally isolated. The proof uses the full radial high response and both stereographic endpoints.

## Coefficient space, continuous space and Hilbert space

Let $Z_n(t)=U_n(t)/(n+1)$ and let $A$ be the real coefficient algebra with norm $\|\sum_n a_nZ_n\|_A=\sum_n|a_n|$. Write $C=C_{\mathrm{rad}}(S^3)$ with the uniform norm and $H=L^2_{\mathrm{rad}}(S^3,d\omega)$ with the unnormalized surface measure. Since $|Z_n|\le1$, the $A$ series converge uniformly. The coefficient-to-function map is injective by orthogonality against the complete radial basis and its range contains all polynomials in $t$. Its range is therefore dense in $C\simeq C([-1,1])$. The normalized sphere operator is $T_0 Z_n=Z_n/(n+1)$ with kernel $(2\pi^2)^{-1}|\omega-\eta|^{-2}$. It has consistent actions on these spaces. In particular the $A$ action agrees on finite polynomials with the kernel action, and both are bounded in their respective norms, so uniform convergence of the $A$ partial sums identifies the actions on all of $A$.

The original polynomial residual on either $A$ or $C$ is
$$
\mathscr H(y)=G(y)-5T_0(vy^3).
$$
Here $5=R/2$ at $R=10$ in the reviewed full-space stereographic formula for $I_1(X)=1/(2\pi^2|X|^2)$. The quantity $vy$ is $\sqrt u$ for the positive reference, and the physical potential is $V=vG(y)=vy+(vy)^5$. These relations keep the original physical coefficients and the whole tail.

## The derivative transfers from the coefficient algebra to continuous functions

At $y_*$ put $d=1+5v^4 y_*^4$ and $a=15v y_*^2$. Both belong to $A$ by its product rule and $d\ge1$ pointwise. The derivative on either space is $L=M_d-T_0M_a$. It is the derivative of the same polynomial map, so its restriction to $A$ agrees with the continuous derivative.

For the coefficient operator $L_A$, Route 233's preconditioner is $\mathcal P=B M_\kappa$, with $\kappa$ the fixed reciprocal approximation and $B$ the fixed finite-low plus identity-high operator. Its audited radius gate is $Y+Z(1/100)/100<1/100$ with $Y\ge0$ and $Z(1/100)$ bounding the complete-ball derivative defect. Thus $\|I-\mathcal P L_A\|\le Z(1/100)<1$ at $y_*$. The reviewed finite inverse gate gives invertibility of the finite block of $B$. The reciprocal gate $\|1-\kappa(1+5v^4\bar y^4)\|_A<1$ gives $\kappa(t)>0$ on $[-1,1]$, so $M_\kappa$ and $\mathcal P$ are injective on $A$. For any $f\in A$ set $z=(\mathcal P L_A)^{-1}\mathcal P f$, where the inverse exists by the Neumann series. Then $\mathcal P(L_Az-f)=0$, hence $L_Az=f$. Also $\ker L_A=0$ by the same Neumann inverse. This checks surjectivity using only injectivity of multiplication by $\kappa$.

On $C$, $T_0$ is compact. To see this, let $K$ be its spherical kernel and truncate to the continuous kernels $K_J=\min(K,J)$, extended by $J$ on the diagonal. A continuous kernel on the compact sphere maps the bounded continuous unit ball into a bounded equicontinuous family, hence gives a compact operator by Arzelà–Ascoli. The difference from $K$ tends to zero in uniform row $L^1$ by rotation invariance and integrability. The near-diagonal singularity is of order $\theta^{-2}$ with volume of order $\theta^2\,d\theta$. Thus the truncated operators converge in $C$ operator norm. All operators preserve the closed radial subspace. Since $M_d$ is invertible on $C$ by pointwise division by $d\ge1$, the factorization
$$
L_C=M_d(I-M_{1/d}T_0 M_a)
$$
shows that $L_C$ is Fredholm of index zero by the identity-minus-compact theorem. Its range is closed. It contains all of $A\subset C$, since $L_A$ is onto and the actions agree. Density therefore gives $\operatorname{ran} L_C=C$, and index zero then gives $\ker L_C=0$. The bounded inverse theorem gives a bounded inverse on $C$.

## A strict band check for the fixed reference

The Route 233 ball is positive on the whole closed interval, since the certified center lower bound exceeds $0.085013386>1/100$. In this same ball, the uniform peak estimate from Route 239 bounds $w=vy$ pointwise by $v(\bar y+1/100)$. Its archived enclosure of $1-v(\bar y+1/100)$ from below is $N/S$ with the two integers in the companion record. They satisfy
$$
N>5537\cdot10^{53},\qquad S<62772\cdot10^{53},
\qquad 125\cdot5537=692125>690492=11\cdot62772.
$$
Thus $0\le w\le1-N/S<114/125<1$ on $[-1,1]$. Only $w<1$ will be needed for the tail-side band estimate.

Write $\bar y=\sum_{j=0}^{127}a_j Z_j$ for the frozen exact binary64 dyadics. Let $p=\sum_{j=0}^{18}10^{-4}b_j Z_j$, where the rounded integers below obey $|10^4a_j-b_j|<1/2$ for each index in the prefix. Set $b_j=0$ above degree 18. From the normalized recurrence
$$
tZ_j=\frac{j}{2(j+1)}Z_{j-1}+\frac{j+2}{2(j+1)}Z_{j+1},
$$
with the first term absent at $j=0$, the coefficients of $10^4(1-v)p$ are $D_0=b_0/2-b_1/8$ and
$$
D_k=\frac{b_k}{2}-\frac{k+1}{4k}b_{k-1}-\frac{k+1}{4(k+2)}b_{k+1},\qquad 1\le k\le19.
$$
The integer caps $C_k$ satisfy $|D_k|\le C_k$. Each cap can be checked by multiplying by $4k(k+2)$ for $k\ge1$, or by 8 for $k=0$.

~~~text
j     0     1     2     3     4     5     6     7   8    9   10  11   12   13  14  15  16  17  18  19
b  2710  3641  2814  1215  -136  -735  -652  -256  94  230  175  47  -50  -76  -47  -4  22  25  12   0
C   900     4   187   304   295   187    56    38  68   50   14  13   21   14    3   6   7   4   1   4
~~~

The sum of the caps is 2176. The tail of the frozen array is bounded by the following strict per-entry rational caps. Both the prefix rounding and the caps refer to the stored dyadics. For an exact readback, compare each coefficient to the rational endpoints by multiplying its binary mantissa by the endpoint denominator and shifting by its binary exponent.

| Indices | Count | Upper bound for each absolute coefficient |
| --- | ---: | ---: |
| 19–23 | 5 | $1/1000$ |
| 24–31 | 8 | $34/100000$ |
| 32–47 | 16 | $4/100000$ |
| 48–63 | 16 | $1/1000000$ |
| 64–127 | 64 | $1/100000000$ |

The sum of the five block bounds is $0.00837664<9/1000$. Since $1-v=(Z_0-Z_1)/2$ has $A$ norm one, the prefix rounding and tail add directly:
$$
\|(1-v)\bar y\|_A
<\frac{2176}{10000}+\frac{19}{20000}+\frac{9}{1000}
<\frac{57}{250}.
$$
For every $y$ in the same Route 233 ball, $\|(1-v)y\|_\infty\le\|(1-v)y\|_A<57/250+1/100=119/500$. Consequently for $W=G(y)$ the entire positive profile obeys
$$
\|vW\|_\infty<2,\qquad
\|(1-v)W\|_\infty=\|(1-v)y(1+w^4)\|_\infty<119/250<12/25.
$$
The second inequality uses $1+w^4\le2$. For finite $r>0$, $r^2vW=100(1-v)W$, so these inequalities give strict membership in $|vW|<\min(3,48/r^2)$, with the center included by $|vW|<3$. The two absolute inequalities with right sides $3$ and $12/25$ define a uniform open neighborhood of $W_*$ in $C$. They hold also at the pole, by the calculation on the closed interval. Adding the bounds gives $\|W_*\|_\infty<619/250<62/25$, hence
$\|\Pi W_*\|_2^2<7688\pi^2/625$ by the surface measure $2\pi^2$.

## Exact five-coordinate membership and regularity

Denote the Route 251 tangent-extended scalar law by $\mathcal N(\omega,s)=5v^{-2}F_{b(r)}(vs)$ at finite radius and zero at the pole, with $b(r)=\min(3,48/r^2)$ for $r>0$ and $b(0)=3$. Here $F(z)=\phi(z)^3$ for the real inverse $\phi$ of $z\mapsto z+z^5$. On the continuous neighborhood just established the extension agrees with the original source at every finite radius. For $y$ near $y_*$ in $C$, $G(y)$ belongs to this neighborhood by continuity. The pointwise inverse identity gives $\mathcal N(\omega,G(y)(\omega))=5v y^3$, also at the pole where both sides are zero. Therefore the polynomial residual satisfies
$$
\mathscr H(y)=(I-T_0\mathcal N)G(y)
$$
throughout this continuous neighborhood. In particular $W_*=T_0\mathcal N(W_*)$ as a complete field. It is in $C$ and hence $H$. By Route 251 high uniqueness its high projection is $h(c_*)$, so all five residual rows vanish. Since $W_*>0$ and $e_0$ is strictly positive, $c_*\ne0$.

The scalar derivative of $\mathcal N$ is jointly continuous by Route 251, including at the pole and clip junctions. Uniform continuity on bounded compact strips gives the Fréchet derivative of the superposition on $C$. At $W_*$ it is $M_m$ with
$$
m=\frac{15v y_*^2}{1+5v^4 y_*^4}\quad\text{on the whole sphere}.
$$
This follows from the physical inverse derivative within the strict band and extends to zero at $v=0$. As $DG(y_*)=M_d$, differentiation in $C$ gives $L_C=(I-T_0 M_m)M_d$. Thus $I-T_0M_m$ is invertible on $C$.

For the Hilbert-space response it suffices to prove $\ker_H(I-T_0M_m)=0$. If $f=T_0(mf)$ in $H$, boundedness of $m$ and the reviewed $L^2\to L^4$ smoothing put $f$ in $L^4$. Then $mf\in L^4$ and $T_0:L^4\to C(S^3)$ gives $f$ a radial continuous representative. The actions there agree since they use the same kernel and agree on the common domain. Both continuous sides are equal everywhere by full support of surface measure. The $C$ inverse gives $f=0$. This argument uses the bounded Hilbert-space linear operator and the continuous derivative.

For $E=\operatorname{span}(e_0,\ldots,e_4)$ and $\xi\in\ker DR_{10,5}(c_*)$, set $f=\xi+Dh(c_*)\xi\in H$. The derivative of the exact high equation gives $Qf=QT_0M_mf$. The zero low derivative gives $\Pi f=\Pi T_0M_m f$. Hence $f$ is in the full Hilbert kernel, so $f=0$ and $\xi=\Pi f=0$. The derivative on $E$ is therefore invertible. The finite-dimensional inverse function theorem applied to the Route 251 $C^1$ map gives qualitative local isolation of this residual zero. The continuous inverse also gives local isolation of $y_*$ for the original polynomial residual in $C$.

## Scope and evidence

The fixed reference is a positive radial stationary solution with the original normalization, complete potential and source tails, and $W_*(t=-1)=y_*(-1)>0$. The Route 234 review proves its own $P=0$ and $E(u_*)=\|u_*\|_2^2/7$, so the full-real own-$P$ minimum $g$ obeys $g\le E(u_*)$. Equality remains open. The five-dimensional result locally singles out this one stationary zero. A global uniqueness proof still needs an original-ground comparison, or a global exclusion/count with the original-ground predicates. A disproof still needs two distinct admissible centered stationary profiles that both attain the original global minimum. The local isolation radius is qualitative.

The archived proofs, reviews and exact input hashes are listed in the companion JSON. New verification consisted of exact rational arithmetic on the frozen coefficient prefix and grouped tails and the operator argument above. Scientific execution, Lean, publication and canonical acceptance remain outside the Route 255 proof.
