> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Route 256 — five widths of the original minimizing set

**RIGOROUS_PARTIAL_RESULT.** Author 项目内部记录, 2026-11-28. Independent review pending.

At Gamma/unit \((N,\alpha,p,q)=(3,1,3/2,4)\), a nonempty compact set of exact five-coordinate stationary fields contains all centered original grounds. The minimum of \(A=\int_{\mathbb R^3}u^2\) on this set is \(7g\), where \(g\) is the original full-real own-\(P\) minimum energy. Its five coordinate widths are the five jumps of one-sided minimum slopes at zero tilt. Together they decide uniqueness modulo translations at this tuple. Which of these widths vanish remains open.

## The exact five-coordinate fields

Use the fixed \(R=10\) chart, \(v=(1+r^2/100)^{-1}\), \(t=2v-1\), and the probability measure \(d\mu=d\Omega/(2\pi^2)=v^3dx/(250\pi^2)\) on \(S^3\), where \(dx\) is physical volume. The radial \(U_l\) are orthonormal for \(d\mu\). Route 251 uses the \(d\Omega\)-orthonormal basis \(e_l=U_l/\sqrt{2\pi^2}\). Its vector coefficients are \(c_l=\sqrt{2\pi^2}\,x_l\) in terms of the \(U_l\) coefficients used here.

For \(x=(x_0,\ldots,x_4)\), put \(p_x=\sum_{l=0}^4x_lU_l\), and let \(W_x=p_x+h_x\) be the Route 251 reconstruction, with every degree \(l\ge5\) in the exact high field \(h_x\). Write \(R_5(x)\) for the \(U_l\) coefficients of \(\Pi T_0 N(W_x)-p_x\), where \(\Pi\) projects onto the first five modes. Then \(R_5\) is \(C^1\) on \(\mathbb R^5\), \(x\mapsto W_x\) is continuous into \(C(S^3)\), and \(R_5(x)=0\) is equivalent to the full equation \(W_x=T_0N(W_x)\). Here \(N(\omega,s)=5v^{-2}F_{b(r)}(vs)\) at finite radii, \(b(r)=\min(3,48/r^2)\) with \(b(0)=3\), and \(F_b\) is the tangent extension of \(F(z)=\phi(z)^3\) for \(\phi=(w\mapsto w+w^5)^{-1}\). The pole law is zero. [Route 251 proof](065-clipped-slope-five-modes.md), independent review（原记录索引：clipped-slope-five-modes.md）.

The high contraction gives \(h_0=0\), since \(N(\omega,0)=0\). The scalar multiplier \(\partial_sN(\omega,0)\) vanishes everywhere, by \(F'(0)=0\) at finite radii and the zero pole law. The Route 251 derivative formula therefore gives \(DR_5(0)=-I\) also in the \(U_l\) coordinates. In particular \(R_5(x)=-x+o(|x|)\), so for some \(\delta>0\) the only zero in \(|x|<\delta\) is \(0\).

## Closed conditions and continuous original energy

For every reconstructed field define \(y_x(t)\) by \(y_x+v^4y_x^5=W_x\). The inverse exists on the real line with derivative at most one in its right-hand side. For continuity as \(t\) varies, replacing the coefficient \(v^4\) in the equation evaluated at a fixed \(y\) changes its left side continuously, and the inverse is \(1\)-Lipschitz. At \(v=0\) the inverse is the identity. Thus \(y_x\) is continuous in \(t\), \(\|y_x\|_\infty\le\|W_x\|_\infty\), and \(\|y_x-y_z\|_\infty\le\|W_x-W_z\|_\infty\) for any two coordinate vectors. Define
\[
 A(x)=250\pi^2\int_{S^3}v\,y_x^4\,d\mu,\qquad
 B(x)=250\pi^2\int_{S^3}v^5y_x^8\,d\mu.
\]
Both are continuous. The formulas integrate the full original \(u^2\) and \(u^4\) for \(u=v^2y_x^2\), by the displayed Jacobian.

Impose the following closed conditions on a residual zero:
\[
 W_x\ge0,\qquad vW_x\le3,\qquad (1-v)W_x\le12/25
 \quad\text{on all of }S^3 .
\]
They are preserved by uniform convergence. For a finite radius, the first two give \(0\le V=vW_x\le3\), and \(r^2V=100(1-v)W_x\) gives \(r^2V\le48\). The product formulation includes the endpoint limits. It also gives \(0\le W_x\le87/25\) by addition. For \(x\ne0\) the field is nonzero because its low projection is \(p_x\). In particular it is nonzero away from the single pole by continuity.

On such a zero \(y_x\ge0\), \(w=vy_x\), \(V=w+w^5\), and \(N(W_x)=5v\,y_x^3\). The physical band removes the tangent extension at every finite radius. The inverse of the whole-space conjugation of Route 251 gives \(V=I_1*w^3\), with the original normalized kernel. Consequently \(u=w^2\) solves \(u+u^3=V\sqrt u\) and is centered radial, nonnegative and nonzero. The boundedness of \(y_x,W_x\) gives \(V=O(r^{-2})\), \(u=O(r^{-4})\), and \(w^3=O(r^{-6})\). The positive kernel gives strict positivity at finite radii for this nonzero source. In the original interaction,
\[
 D(u)=\int_{\mathbb R^3}Vw^3\,dx
      =250\pi^2\int_{S^3}vW_x y_x^3\,d\mu
      =A(x)+B(x).
\]
This integral is finite and continuous on the closed physical zero set, including at zero. The formula and the uniform convergence above control the full tails through the pole.

For physical zeros, the original formulas \(P=3A/2+3B/4-4D/3\) and \(E=A/2+B/4-D/3\) now read
\[
 P=A/6-7B/12,\qquad E=A/6-B/12 .
\]
Impose \(B(x)=2A(x)/7\) as the closed own-\(P\) condition. On this condition \(E=A(x)/7\). This makes own-\(P\) membership an exact equation on \(x\), using the original full-space definitions.

Use the common cap \(A_{\rm cap}=250\pi^2 n/d\), where
\[
 n=277719101830822407068413473217364339758390514616179200088,\qquad
 d=2^{192}.
\]
It comes from the corrected Route 234 own-\(P\) competitor and applies to every original ground. Define \(\widehat K\subset\mathbb R^5\) by \(R_5(x)=0\), the three closed sphere conditions, \(B(x)=2A(x)/7\), and \(A(x)\le A_{\rm cap}\). Put \(K=\widehat K\setminus\{0\}\). All defining conditions use the fixed chart and known constants. In particular radial nonincrease is unnecessary as an input condition. The variational comparison below applies to every candidate.

Because \(x_l=\int W_xU_l\,d\mu\), Cauchy–Schwarz gives \(|x_l|\le87/25\). Hence \(\widehat K\) is closed in the explicit compact box \([-87/25,87/25]^5\). Origin isolation gives \(K=\widehat K\cap\{|x|\ge\delta\}\), so \(K\) is compact. A sharper containing ellipsoid follows from the Route 252 normalization. On every candidate \(W_x=T_0N(W_x)\) with \(N(W_x)\in L^2\), so the action identity applies and \(50\pi^2\sum_{l\ge0}(l+1)x_l^2=D(u)=9A(x)/7\), where the coefficients above degree four are those of \(h_x\). Thus
\[
 \sum_{l=0}^4(l+1)x_l^2\le\frac{45n}{7d}.
\]
The first box already gives compactness. Route 234 review（原记录索引：certified-root-ownP-consumer.md）, Route 252 review（原记录索引：ground-spectral-action.md）.

## Exactly the original minimum

Let \(g\) be the infimum of the original \(E\) over all nonzero real \(L^2\cap L^4\) competitors on their own original \(P=0\). The ground existence theorem of Greco–Huang–Liu–Moroz applies because \(3/2>4/3\) and \(4>9/4\). The all-minimizer symmetry review gives a centered radial nonincreasing representative for every nonnegative original ground in this full comparison class. All these representatives satisfy the Route 251 embedding and physical bounds, the original own-\(P\) condition and the Route 234 cap. Therefore their five-coordinate images belong to \(K\), which in particular is nonempty. GHLM, (1.8) and Theorem 1.2（原记录索引：ghlm-jlms-70115.pdf）, full-class symmetry review（原记录索引：independent-review.md）.

For every \(x\in K\), \(u_x=v^2 y_x^2\) is a stationary, nonzero, legal original own-\(P\) competitor, so \(A(x)/7\ge g\). A centered original ground supplies equality. Thus
\[
 a_0:=\min_{x\in K}A(x)=7g,\qquad
 M:=\operatorname*{arg\,min}_{x\in K} A(x)
\]
is nonempty and compact, and the states associated with \(M\) are exactly the centered nonnegative original grounds. Equality of the coordinate vectors forces equality of the reconstructed fields and hence of the physical profiles. Conversely, equality of two nonnegative profiles determines \(V=\sqrt u+(\sqrt u)^5\) and then their coordinates. If two nonzero \(L^2\) fields radial about the origin are translates by a vector \(a\ne0\), one field is radial about both \(0\) and \(a\). Composing the two point reflections gives a nonzero period \(2a\). The \(L^2\) mass on each of the disjoint parallel slabs of one period's width would then be identical, which is impossible for a nonzero \(L^2\) field. Consequently distinct minimizing vectors produce nontranslated grounds.

## Five one-sided slopes and the finite-tilt test

For \(j=0,\ldots,4\), define
\[
 f_j(s)=\min_{x\in K}\big[A(x)+s x_j\big],\qquad
 m_j=\min_{x\in M}x_j,\qquad M_j=\max_{x\in M}x_j .
\]
All these extrema are attained. The function \(f_j\) is concave and Lipschitz since it is the infimum of affine functions with bounded slopes.

For \(h>0\), choose a minimizing \(x_h\in K\) for \(f_j(h)\). Comparison with a minimizing vector in \(M\) whose \(j\)-coordinate is \(m_j\) gives
\[
 0\le A(x_h)-a_0\le h(m_j-x_{h,j}),\qquad
 x_{h,j}\le \frac{f_j(h)-a_0}{h}\le m_j .
\]
The first upper bound tends to zero by the containing box. Any accumulation point of \(x_h\) as \(h\downarrow0\) is in \(M\) by compactness and continuity. This gives \(\liminf_{h\downarrow0}x_{h,j}\ge m_j\), so \(f_j'(0+)=m_j\). Apply the same argument to the opposite coordinate \(-x_j\) to get \(f_j'(0-)=M_j\), with the negative denominator in the left derivative. The exact width is
\[
 \omega_j=M_j-m_j=f_j'(0-)-f_j'(0+)\ge0.
\]
All five widths vanish exactly when \(M\) is a singleton. A positive width gives two minimizing vectors attaining its distinct endpoints, hence two nontranslated grounds at this admissible tuple and a counterexample to universal U-GLOBAL. Vanishing widths prove uniqueness at this tuple.

For each \(h>0\), testing the two endpoint minimizers yields
\[
 \frac{f_j(h)-a_0}{h}\le m_j\le M_j\le\frac{a_0-f_j(-h)}{h},\qquad
 0\le\omega_j\le\frac{2a_0-f_j(h)-f_j(-h)}{h}.
\]
The last quotient tends to \(\omega_j\) as \(h\downarrow0\). An exact zero quotient at a positive step certifies that coordinate has zero width. To see the limit of a finite positive gap, take the ordinary compact optimization example \(K_0=[1,2]\), \(A_0(x)=1+(x-1)^2\), and tilt by \(s x\). Its unique minimum is at \(x=1\). For \(0<h\le2\), the tilted values are \(f(h)=1+h\) and \(f(-h)=1-h-h^2/4\), as the minimizer for the negative tilt is \(1+h/2\). The quotient is \(h/4>0\) although the minimum width is zero. The example concerns the finite-tilt inference for compact sets.

## Conditional isolated-reference comparison

Suppose Route 255's independently checked conclusion places the fixed stationary reference at an isolated nonzero five-coordinate zero \(x_*\) in the closed band above. Route 234 already supplies its own-\(P\) membership and \(A(x_*)\le A_{\rm cap}\). Thus \(x_*\in K\), irrespective of its radial monotonicity. The exact isolation hypothesis makes \(K\setminus\{x_*\}\) compact. Set \(a_*=A(x_*)\) and \(a_{\rm out}=\min_{K\setminus\{x_*\}} A\), with \(a_{\rm out}=+\infty\) if the complement is empty. Then the following exhaust the comparison.

- If \(a_{\rm out}>a_*\), the reference is the unique original ground up to translation at this tuple.
- If \(a_{\rm out}=a_*\), the complement attains the same minimum, giving two actual nontranslated original grounds and falsifying universal U-GLOBAL.
- If \(a_{\rm out}<a_*\), the reference is excluded from the ground set. The global minimum is then attained in the complement, whose minimizing multiplicity remains to be determined.

The scoped independent review of Route 255 verifies the isolation and band premise for the fixed reference. The compactness and five-width theorem use the reviewed existence, symmetry, chart and cap alone. [Route 255 proof](070-reference-five-chart-isolation.md), independent review（原记录索引：reference-five-chart-isolation.md）.

One exterior slab already has a strict action margin before the cap. For any nonnegative physical stationary field from the same chart, \(T_0 U_0=U_0\) gives \(x_0=5\int v y^3\,d\mu\). Hölder for \(v\,d\mu\), whose total mass is \(1/2\), gives
\[
 x_0^4\le \frac{625}{2}\left(\frac{A(x)}{250\pi^2}\right)^3 .
\]
The exact rational difference
\[
 \left(\frac{41}{100}\right)^4-\frac{625}{2}\left(\frac{89}{2000}\right)^3
 =\frac{11516135}{16000000000}>0
\]
shows that every such candidate with \(x_0\ge41/100\) has \(A(x)>250\pi^2(89/2000)\). The corrected reference cap obeys \(a_*\le A_{\rm cap}<250\pi^2(2/45)\), since \(45n<2d\). Hence every admissible stationary own-\(P\) candidate on this slab has \(A(x)-a_*>\pi^2/72\). The slab is already excluded by \(A\le A_{\rm cap}\) in \(K\). This proves a strict margin on the entire slab and leaves the exterior comparison for \(x_0<41/100\). Route 254 review（原记录索引：original-source-action-dual.md）.

## Decision and open comparison

The predeclared decision test yields a common attainable variational criterion for both outcomes. Route 254's low source and action cuts can admit nonroots. Here feasibility includes the exact complete stationary equation and original own-\(P\) condition before optimizing. The statement leaves the actual global extrema and their minimizing coordinate ranges unevaluated. In particular \(a_{\rm out}\) compared with \(a_*\) is a single terminal comparison conditional on the isolated reference premise. A complete low-cell exclusion or a rigorously bounded cost comparison would still require analysis on the exact feasible set. Fixed-tuple uniqueness and universal U-GLOBAL remain OPEN. Route 254 review（原记录索引：original-source-action-dual.md）.
