> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Finite-q same-source contact-zero residual in a two-sided contact-linear norm

2026-09-27 UTC. Author `项目内部记录`, with the mechanism explicitly co-designed by `项目内部记录`. This is an author-side functional-analytic helper at the fixed original Gamma-Riesz `(N,alpha,p)=(3,1,3/2)` anchor, for every supplied nonnegative centered full-real own-`P` ground minimum at finite `q>=12`. It changes no original coefficient or ground-state class, assumes no cap-profile proximity, and needs a fresh nonauthor mathematical review. No producer, parameter scan, canonical/Blueprint edit, Goal, automation, Lean or scaffold.

## Pre-derivation reuse and ownership check

Recorded 2026-09-27 UTC before the durable derivation below. Fingerprint: for one actual finite-q own-contact profile `h(1)=1`, use `m=2q-3`, `F_q(v)=z(v)^3` with `v=z+z^m`, `a=t_m^3=F_q(1)`, and the complete continuous cap-reference source `S_h=1` on the core and `S_h=h^3` outside. Subtract the **same scalar a on both source sides**, `D=F_q(h)-aS_h`. Target: a nonnegative source with `D(1)=0`, uniformly small compact amplitude and full `O(epsilon s^-6)` tail; its exact same-source contact-normalized map residual should tend to zero in both contact-linear/core weight `w_C=1-t` and exterior weight `w_E=(t-1)/t^3`. The intended consumer is an actual-containing finite-q normalized-map enclosure or stability argument, not a cap-701 row transfer or uniqueness by itself. Cheapest falsifier: if `D` retains a contact step or its Riesz gradient is not `o(1)`, the target weighted norm diverges or fails to become small.

Reuse classification: `ADAPT_DELTA`. The reviewed coarse finite-q band already states the exact same-source quotient with raw residual `E_t(h)=K(F_q(h)-S_h)`, but proves no small two-sided weighted map residual. Its raw residual is continuous at contact; no contrary old conclusion is claimed. The separate soft-core screen warns that renormalizing only the core can leave a contact jump and a `d log(1/d)` field cusp outside the linear contact weight. The present delta is positivity and **zero contact source trace** from using a common a across both sides, plus a quantified full-tail/log-gradient bound. The reviewed root block note supplies the needed all-ground uniform `C1` profile bounds but does not prove this small map-residual result. Focused Sep26/27 searches for `F_q(h)-aS_h`, `deltaY`, `Hcap`, normalized-source residual and contact-cusp variants found no exact same-class weighted estimate; this is a bounded inspected-path finding, not a novelty or literature claim. Root assigned this worker sole authorship of this helper; a different worker owns energy/initial-box constraints.

Exact prior interfaces read and rehashed: `原记录 soft-core-block-criterion-and-uniform-regularity-root-v1.md` SHA256 `9BB5DCDD87797E21FF2B6D1EAD4BCB7DC961A911CB8DDE883AA01C91EFE97F88`, fresh nonauthor review `route-owned-cap/reviews/soft-core-block-criterion-and-regularity-nonauthor-solmax-v1.md` SHA256 `4E7D55374B3B35307492322DF25A886A1A52CAA155CB428B37AC2F53F512C116`; reviewed original all-ground band author/review SHA256 `185B416DC2DF056EC3803FD32EA6421893D3056CDC9F59428A714E17693E1DE3` / `48C2382C0C063FC0BCE2452969969D59615794EE5AFC90A4E0C68AC7A2C6CBF8`; soft-core scalar/contact author v1, correction v2 and nonauthor review SHA256 `D738620305F02F6377CDC89E8F2EF325FE4949034239ACC23E710ECA9538CFB3`, `48F85E5558866D5D2CF18E15C48A524645E4BE656EE1484CC0F70602027F5DA8`, `DF6B5A62302E40D8926D634253E226998BA45024FBBD4F4CFC5DDE0F7A5C48E6`. The prior physical-forcing note/review concern an operator inverse and a potentially jumped coefficient; they are not imported as an evaluated constant here.


## Statement and reviewed all-ground inputs

Write the actual own-radius \(R\), \(x=R/\pi\), \(h(t)=V(Rt)\), \(m=2q-3\), and \(F_q(v)=z(v)^3\) where \(v=z+z^m\). Put
\[
\varepsilon=\varepsilon_m:=\max\{3\log(m)/m,\ M^{3/m}-1\}>0,\qquad
\eta_m:=\varepsilon_m(1+|\log\varepsilon_m|).
\]
Here \(M\ge1\) is the fixed all-ground peak bound from the reviewed band. Thus \(\eta_m\to0\) for fixed \(M\), without choosing an effective numerical \(q\). The same reviewed band and regularity note give constants \(R_{\rm lo},R_{\rm hi},M,T,H<\infty\), independent of \(q\ge12\) and the supplied state, such that
\[
R_{\rm lo}\le R\le R_{\rm hi},\quad 0\le h\le M,\quad
{\rm Lip}(h)\le H:=R_{\rm hi}G,\quad h(t)\le Tt^{-2}\ (t\ge2),
\quad h(1)=1.
\]
Actual radial decrease gives \(h\ge1\) on \(0\le t\le1\) and \(h\le1\) on \(t\ge1\). The root regularity note proves \(h\in C^1\) using the full original source, not an \(H^1(u)\) hypothesis. We need only its displayed Lipschitz bound.

Define \(S_h(s)=1\) for \(0\le s\le1\), \(S_h(s)=h(s)^3\) for \(s\ge1\), and \(D(s)=F_q(h(s))-aS_h(s)\), \(a=t_m^3=F_q(1)\), \(t_m+t_m^m=1\). Values at \(s=1\) agree. Define the exact full radial Gamma operator
\[
(Kf)(t)=\int_0^\infty k_t(s)f(s)\,ds,\quad
k_t(s)={s\over t}\log {t+s\over|t-s|},\quad k_0(s)=2.
\]
For a radial three-dimensional source \(\widetilde f(y)=f(|y|)\),
\(Kf(t)=\pi(I_1*\widetilde f)(te_1)\) with the **original**
\(I_1(y)=1/(2\pi^2|y|^2)\). Hence the physical equation is
\[
h=xK F_q(h),\qquad 1=x(KF_q(h))(1).
\]
Set \(P_S=KS_h\), \(P_D=KD\), and \(\mathcal H_{\rm cap}[h]=P_S/P_S(1)\). The assertion proved below is the uniform **same-state residual**
\[
\left\|h-\mathcal H_{\rm cap}[h]\right\|_{\rm CE}
\le C_*\,\eta_m,\tag{1}
\]
where \(C_*<\infty\) depends only on the reviewed all-ground constants and the fixed original kernel, and
\[
\|r\|_{\rm CE}:=\max\left\{
\sup_{0\le t<1}{|r(t)|\over1-t},
\sup_{t>1}{t^3|r(t)|\over t-1}\right\}.
\]
Both functions have contact value one, so the displayed norm is meaningful. This is author-side proof awaiting a fresh independent reviewer; \(C_*\) is finite but not evaluated into a numerical threshold. It does not assert \(\mathcal H_{\rm cap}[h]\) is an actual cap solution.

## Positive contact-zero source and full spatial tail

The reviewed scalar estimate gives
\(\sup_{0\le v\le M}|F_q(v)-\min(v^3,1)|\le\varepsilon\), so
\(0\le1-a\le\varepsilon\). On the core, monotonicity of \(F_q\) and \(h\ge1\) give
\[
0\le D=F_q(h)-a\le 2\varepsilon.\tag{2}
\]
Outside, \(0\le h\le1\), whence \(z(h)\le t_m\) and
\[
{z(h)\over h}={1\over1+z(h)^{m-1}}
\ge{1\over1+t_m^{m-1}}=t_m
\]
for \(h>0\), with the zero case continuous. Therefore
\[
0\le D=F_q(h)-a h^3\le(1-a)h^3\le\varepsilon h^3
\le\varepsilon T^3s^{-6}\quad(s\ge2).\tag{3}
\]
In particular **both** traces are \(D(1)=F_q(1)-a=0\). This identity is where a core-only subtraction would fail.

The reviewed \(F_q'\le3v^2\), the \(H\)-Lipschitz profile, and the continuity of \(S_h\) at one give a q-independent global radial/spatial Lipschitz constant
\({\rm Lip}(D)\le L_D:=6M^2H\). With
\[
B_D:=\max(2,M^3),\qquad
N_D:=4\pi\left({2\over3}+{7M^3\over3}+{T^3\over24}\right),
\]
the full three-dimensional source obeys
\[
\|\widetilde D\|_\infty\le B_D\varepsilon,\qquad
\|\widetilde D\|_1\le N_D\varepsilon.\tag{4}
\]
The last integral retains the entire exterior: \(1<s<2\) contributes
\(4\pi(7/3)M^3\varepsilon\), while \(s>2\) contributes
\(4\pi T^3\varepsilon\int_2^\infty s^{-4}ds=4\pi T^3\varepsilon/24\).

For the reference source itself, set
\[
B_S:=\max(1,M^3),\quad L_S:=3M^2H,\quad
N_S:=4\pi\left({1\over3}+{7M^3\over3}+{T^3\over24}\right).
\]
Then \(S_h\) extends to a continuous globally Lipschitz radial source on
\(\mathbb R^3\), with bounds \(B_S,L_S,N_S\) and full \(T^3s^{-6}\) tail.
Consequently \(P_S\) is uniformly \(C^1\), as paid explicitly next; no
discontinuous step-source regularity is being silently transferred to
\(\mathcal H_{\rm cap}[h]\).



## Riesz field, moving logarithm, and contact normalization

For either radial source \(f=D\) or \(S_h\), the bounded and \(L^1\)
estimates give, by splitting \(|z|<1\) and \(|z|\ge1\),
\[
\|Kf\|_\infty\le2\|\widetilde f\|_\infty+
{\|\widetilde f\|_1\over2\pi}.\tag{5}
\]
In particular \(U_D:=2B_D+N_D/(2\pi)\) and
\(U_S:=2B_S+N_S/(2\pi)\) yield
\(\|P_D\|_\infty\le U_D\varepsilon\),
\(\|P_S\|_\infty\le U_S\). Positivity and the exact core integral
\(\int_0^1 k_1(s)ds=1\) give \(P_S(1)\ge1\).

The derivative is the absolutely convergent odd-kernel formula
\[
\nabla Kf(x)=\pi\!\int_{|z|<1}\!\nabla I_1(z)
 [\widetilde f(x-z)-\widetilde f(x)]\,dz
+\pi\!\int_{|z|\ge1}\!\nabla I_1(z)\widetilde f(x-z)\,dz,\tag{6}
\]
where \(|\nabla I_1(z)|=1/(\pi^2|z|^3)\). Approximation and dominated
translation give continuity of this gradient. For \(S_h\), use its
Lipschitz bound throughout the unit ball and its full \(L^1\) bound
outside:
\[
\|\nabla P_S\|_\infty\le4L_S+N_S/\pi=:G_S.\tag{7}
\]
It follows that \(\mathcal H_{\rm cap}[h]=P_S/P_S(1)\) is uniformly
\(C^1\), \(\|\mathcal H_{\rm cap}[h]\|_\infty\le U_S\), and
\(\|\mathcal H_{\rm cap}[h]'\|_\infty\le G_S\).

For \(D\), choose the moving near radius
\(\lambda=\min(\varepsilon,1/4)\). The ball \(|z|<\lambda\)
costs \(4L_D\lambda\). The annulus
\(\lambda<|z|<1\) costs at most
\(8B_D\varepsilon\log(1/\lambda)\), because its two source values are
each bounded by \(B_D\varepsilon\). The region \(|z|\ge1\) costs
\((N_D/\pi)\varepsilon\). For \(\varepsilon\le1/4\), the first term is
\(4L_D\varepsilon\) and the logarithm is \(|\log\varepsilon|\);
for \(\varepsilon>1/4\), its first term is at most
\(4L_D\varepsilon\) and the logarithm is \(\log4\). Thus, with for
example
\[
G_D:=4L_D+8B_D\max(1,\log4)+N_D/\pi,
\qquad
\|\nabla P_D\|_\infty\le G_D\,\eta_m.\tag{8}
\]
This full-space cancellation is the moving-contact logarithm payment.
It works even if \(D'\) has a one-sided transition at \(s=1\), because
\(D\) itself is Lipschitz and has the zero common contact trace.

The exact same-source denominator is retained:
\[
h=x(aP_S+P_D),\quad 1=x(aP_S(1)+P_D(1)),\quad
r:=h-\mathcal H_{\rm cap}[h]
=x\{P_D-\mathcal H_{\rm cap}[h]P_D(1)\}.\tag{9}
\]
In particular \(r(1)=0\) identically and \(0<x\le
X:=R_{\rm hi}/\pi\). Equations (5), (7), (8), (9) give the global
derivative bound
\[
\|r'\|_\infty\le X(G_D+G_SU_D)\eta_m=:C_{\rm loc}\eta_m.\tag{10}
\]
Thus \( |r(t)|\le C_{\rm loc}\eta_m|t-1|\), which pays the
core weight for \(0\le t<1\) and the exterior weight for \(1<t\le2\)
(where \(t^3\le8\)).

## Far-field weight and verdict

For \(t\ge4\), split a full spatial source with
\(\|\widetilde f\|_1\le N_f\zeta\) and
\(f(s)\le\zeta T^3s^{-6}\) for \(s\ge2\) into
\(|y|<t/2\), \(t/2\le|y|\le2t\), and \(|y|>2t\).
Since \(K=\pi I_1*\), these regions cost respectively
\[
{2N_f\zeta\over\pi t^2},\qquad
384\,\zeta T^3t^{-5},\qquad
{\zeta T^3\over20}t^{-5}.\tag{11}
\]
The middle estimate uses
\(f(y)\le64\zeta T^3t^{-6}\) and
\(\int_{|x-y|<3t}(2\pi|x-y|^2)^{-1}dy=6t\);
the last uses \(|x-y|\ge|y|/2\) and integrates the entire
\(|y|>2t\) tail. On \(2\le t\le4\), (5) costs at most
\(16U_f\zeta t^{-2}\). Consequently finite constants
\[
C_D^{\rm tail}:=16U_D+2N_D/\pi+385T^3,\quad
C_S^{\rm tail}:=16U_S+2N_S/\pi+385T^3
\]
give \(P_D(t)\le C_D^{\rm tail}\varepsilon t^{-2}\) and
\(P_S(t)\le C_S^{\rm tail}t^{-2}\) for all \(t\ge2\).
Since \(P_S(1)\ge1\), the same tail holds for
\(\mathcal H_{\rm cap}[h]\). For \(t\ge2\),
\((t-1)/t^3\ge(2t^2)^{-1}\); hence (9) gives
\[
{|r(t)|\over(t-1)/t^3}
\le2X(C_D^{\rm tail}+U_D C_S^{\rm tail})\varepsilon.\tag{12}
\]
Together (10)--(12) prove (1), for example with
\[
C_*=\max\{8C_{\rm loc},
2X(C_D^{\rm tail}+U_D C_S^{\rm tail})\}<\infty.
\]
This is a finite analytic expression in reviewed universal constants,
not an evaluated usable contraction or threshold. Its possibly huge
size is immaterial to the qualitative \(\eta_m\to0\) assertion and
material to any claim of an explicit \(Q\).

The nearest old failure is the contact jump from subtracting only a
renormalized core source: its Riesz field can have a
\(d\log(1/d)\) contact defect and no contact-linear residual bound.
Here the scalar \(a\) is subtracted on both sides and (2)--(3) keep
the same contact trace; the remaining logarithm is multiplied by
\(\varepsilon_m\). This result does **not** put all finite-q grounds
near the cap 701 box, prove a nonlinear inverse/contraction, establish
finite-q uniqueness, or give an evaluated \(Q\). The exact original
coefficients, entire Gamma tail, own-P radius, and full-real
\(L^2\cap L^q\) ground class remain in force.

Prediction -> evidence -> update -> distinct next test: the predicted
same-source positive contact-zero error had to yield an \(o(1)\)
two-sided weighted map residual. Equations (2)--(12) prove that
author-side prediction at every supplied actual state, with
\(O(\varepsilon_m(1+|\log\varepsilon_m|))\). The update is that the
raw step-source cusp obstruction does not block this **same-state
residual**, while the needed actual-containing nonlinear stability
and its quantitative constants remain unpaid. After fresh nonauthor
review, combine this residual with separately reviewed finite-q
radius/energy/initial-box bounds and test a complete normalized-map
enclosure or stability inequality on that actual-containing set,
including its own full exterior and contact denominator. A cap-only
1589/1600 row cannot be inserted without proving containment.


