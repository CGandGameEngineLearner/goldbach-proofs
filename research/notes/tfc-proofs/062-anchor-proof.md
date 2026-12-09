> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Newton hard-cap uniqueness, radial integral kernel, and original-state limit

Author `项目内部记录`, 2026-09-10. Complete source-dependent INFORMAL author proof,
pending independent mathematical review. Operative declaration: statement.md,
SHA256 DD5698CA6DA945B5BA5872BA084E242F49361DDA35918F951D7133AC36BECC1A.
Actual source/design admission: audits/newton-hard-cap-anchor/admission.json,
SHA256 846414B6508E4CBAC59CD4F2BA27AA8F79F7F202F46FD3EAC10EB28B218EC12C.
The declaration-first and fidelity reviews preceded this proof. Admission is
not a theorem verdict. The selected sources and their actual prior acceptance
are identified in proof-inputs.json; no predicted review is used.

Put m=N-2, a=2-p, K=p/a, gamma=2/(K-1), omega=|S^(N-1)|. Throughout

    N>=3, 1+2/N<p<2, K>(N+2)/m, 0<gamma<m/2,
    I2(x)=|x|^(-m)/(m omega).

All original coefficients are fixed. Sections 1--4 prove the two anchor
assertions directly, without a shooting uniqueness black box. Section 5
checks the alpha=2 interfaces of the already independently reviewed HC
argument and composes the original-state consumer. It does not enlarge the
headline statement of the fractional HC theorem by relabeling alpha.

## 1. Every admissible cap field has one active cap and a fast exterior

Let V belong to the precise field class in statement item 1 and let
rho=min(V^K,1). The source is continuous, bounded, nonnegative and in L1.
Since V is nonzero, rho is nonzero, and positivity of the integral kernel
gives V>0 everywhere. Hence rho>0 everywhere as well.

For radial bounded integrable sources the Newton shell identity gives

\[
 M(r)=\int_0^r s^{N-1}\rho(s)\,ds,\qquad
 V(r)=\frac1m\left[r^{-m}M(r)+\int_r^\infty s\rho(s)\,ds\right],
 \qquad V'(r)=-r^{1-N}M(r).                         \tag{1.1}
\]
The kernel multiplier is exactly the original Gamma multiplier: the Gamma
recurrence gives 1/(m omega). For clarity the underlying angular identity is
integral over S^(N-1) of |r e1-s theta|^(-m) = omega max(r,s)^(-m).
On either side of r=s it follows from the mean value property applied to
the harmonic Newton kernel, or equivalently the bounded/interior and
decaying/exterior radial harmonic functions. The value at equality is the
continuous limit: its angular singular cap has integral O(delta), since
the surface element has order theta^(N-2) and the singularity order is
theta^(-(N-2)). Tonelli then gives (1.1). The same identity holds for signed
bounded L1 radial sources by absolute integration.

Differentiating the one-dimensional integrals proves V is C2 away from 0,
V''+(N-1)V'/r=-rho. Continuity of rho gives M(r)/r^N->rho(0)/N,
so V'(0)=0 and V''(0)=-rho(0)/N; the corresponding radial field is C2
also at the origin. The formula for V' is strictly negative for r>0.
Let M_infinity be the positive finite limit of M and c=M_infinity/m.
The exterior term in (1.1) is at most r^(-m) times the source mass outside
r. Consequently

\[
 r^m V(r)\longrightarrow c>0,\qquad
 -r^{N-1}V'(r)\longrightarrow mc,qquad V(r)\to0. \tag{1.2}
\]

Suppose V(0)<=1. Then rho=V^K everywhere, including any equality point,
and the radial power equation has the Pohozaev expression

\[
 P(r)=r^N\left(\frac{V'^2}{2}+\frac{V^{K+1}}{K+1}\right)
       +\frac m2 r^{N-1}VV',\qquad
 P'(r)=r^{N-1}\left(\frac N{K+1}-\frac m2\right)V^{K+1}<0. \tag{1.3}
\]
The derivative follows by direct differentiation and the radial equation.
At zero P->0 by boundedness and V'=O(r). At infinity P->0 by (1.2): the
two quadratic terms are O(r^(-m)), and the power term is
O(r^(N-m(K+1)))=o(1). But P strictly decreases from zero, so it cannot
have limit zero at infinity. This contradiction proves V(0)>1.

Strict decrease and decay now give exactly one R>0 with V(R)=1. On the
closed core, direct integration of (1.1) yields

\[
 V(r)=1+\frac{R^2-r^2}{2N}\quad(0\le r\le R),\qquad
 V'(R)=-R/N,quad V''(R)=-1/N.                      \tag{1.4}
\]
On r>R it is a positive solution of -Delta V=V^K with the fast tail (1.2).
The second derivative matches because the source is continuous at V=1.
Neither a cap nor a fast tail was imposed as an extra premise.

## 2. At most one fast power exterior for a prescribed tail coefficient

We need a tail comparison, not uniqueness of an initial value problem alone.
Every positive power exterior W in use below is either an actual exterior
from Section 1 or its exact power scaling lambda^gamma W(lambda r). Its
fast coefficient c_W is positive, its derivative has the corresponding
flux limit, and mK>N+2. Integrating its radial equation from infinity and
then integrating W' gives the convergent Volterra identity

\[
 W(r)=c_W r^{-m}
 -\frac1m\int_r^\infty
       [r^{-m}s^{N-1}-s] W(s)^K\,ds.               \tag{2.1}
\]
Indeed -r^(N-1)W'(r)=m c_W-integral_r^infinity s^(N-1)W(s)^K ds;
integrating to W(infinity)=0 and reversing absolutely convergent integrals
gives (2.1). All instances satisfy W=O(r^(-m)).

If W1,W2 have the same c_W on their common exterior, set
B_T=sup_(r>=T) r^m|W1-W2|, which is finite. By the mean value inequality,
|W1^K-W2^K|<=C B_T s^(-mK). Subtraction of (2.1) gives

\[
 r^m|W_1(r)-W_2(r)|
 \le \frac{C B_T}{(mK-N)(mK-2)}r^{N-mK},\quad r\ge T. \tag{2.2}
\]
For T large the supremum factor is strictly below one. Thus B_T=0.
Ordinary local uniqueness for the smooth positive radial power equation
at r>0 extends equality down the common exterior interval, including its
finite endpoint by continuity of W,W'. This final use of initial-value
uniqueness occurs only after the tail argument fixes both data.

## 3. The actual cap junction fixes the remaining scale

Take any two cap fields V1,V2 with radii R1,R2 and fast coefficients c1,c2.
The exact power scaling has coefficient c1 lambda^(gamma-m). Since
gamma!=m there is a unique lambda>0 making it c2. Section 2 gives
lambda^gamma V1(lambda r)=V2(r) on their common exterior, r>=max(r1,r2),
where r1=R1/lambda and r2=R2. This scaling is only a comparison of power
exteriors. It is not a symmetry of the original capped equation.

For a positive decreasing power exterior W define t=log r and

\[
 \tau=-rW'/W>0,\quad \zeta=r^2 W^{K-1},\quad J=\zeta-N\tau.
\]
Direct calculation, using gamma(K-1)=2 for the scaling, gives

\[
 \dot\tau=\tau(\tau-m)+\zeta,qquad
 \dot\zeta=\zeta[2-(K-1)\tau],qquad
 \dot J\big|_{J=0}=-NK\tau^2<0.                  \tag{3.1}
\]
Every actual cap junction (1.4) has tau=R^2/N,zeta=R^2, hence J=0.
The scaled first junction has the same tau,zeta at r1, also J=0.

If r1<r2, use the actual scaled first exterior on [r1,infinity). At r2
it agrees, with its derivative, with V2, so J vanishes both at r1 and at
r2 along this single positive exterior. If r2<r1 use V2's longer exterior
instead. This argument never continues the power equation through a cap
or through zero, and never assumes an exterior exists down to the origin.

A C1 function satisfying (3.1) at every zero cannot have two zeros on this
interval: immediately after each zero it is negative, immediately before
any later zero it is positive; the first subsequent return from negative
values to zero has nonnegative derivative, contrary to (3.1). The same
argument uses the right derivative at the initial endpoint. Hence r1=r2.
Equality of the fields at this junction now reads lambda^gamma=1, since
both unscaled junction values are 1. Thus lambda=1 and R1=R2. The exterior
equality and the explicit core (1.4) imply V1=V2 everywhere. This proves
item 1 at fixed coefficients for the full declared class, without claiming
existence from the shooting construction.

## 4. Radial integral-kernel exclusion with matching paid explicitly

Let V be a cap field and A_V=K V^(K-1) 1_(V<1). Let h be radial continuous,
in X_m, and satisfy h=I2*(A_V h). Since A_V=0 on r<R and V=O(r^(-m)),

\[
 |A_V(r)h(r)|\le C\langle r\rangle^{-mK}\quad(r>R). \tag{4.1}
\]
The signed source is bounded and integrable, with a possible bounded jump
at R. Its value at R has no effect. The signed version of (1.1) therefore
applies. It makes h C1 on all space, constant on the core with h'(R)=0,
piecewise C2, and -Delta h=A_V h away from R. It also gives

\[
 r^m h(r)\to c_h:=\frac1m\int_0^\infty s^{N-1}A_V(s)h(s)\,ds,
 \qquad-r^{N-1}h'(r)\to mc_h.                    \tag{4.2}
\]
There is no surface delta source: continuity of the radial derivative
follows directly from the continuous accumulated integral in (1.1).

On the exterior define Z=gamma V+rV'. Differentiation of the exact power
scaling, on that smooth exterior only, gives -Delta Z=K V^(K-1)Z. Also
Z belongs to X_m on the exterior, has coefficient
c_Z=(gamma-m)c!=0, and the derivative flux has limit m c_Z. The latter
follows either by differentiating Z with the radial equation and (1.2),
or by integrating its integrable linear source as in (4.2). At the actual
junction (1.4),

\[
 Z'(R)=(\gamma+1)V'(R)+RV''(R)=-R(\gamma+2)/N\ne0. \tag{4.3}
\]
Let b=c_h/c_Z. The exterior function h-bZ has zero fast coefficient and
solves the same linear radial equation with coefficient K V^(K-1).
The signed linear analogue of (2.1), justified by (4.1) and the same
decay for Z, has no homogeneous tail term. The contraction (2.2), now
using the bound K V^(K-1)<=C r^(-m(K-1)), forces h-bZ=0 on a large tail.
Linear ordinary differential equation uniqueness extends this equality
throughout r>R. Continuity of the radial derivative at the junction gives
0=h'(R)=b Z'(R). Equation (4.3) forces b=0. Hence h=0 outside; continuity
and its constant core give h=0 everywhere. This proves item 2 exactly in
the declared weighted continuous radial integral class. No physical L2/H1
kernel premise, nonlinear Frechet derivative, nonradial classification or
surjectivity is used or inferred.

## 5. Every original Newton large-q sequence converges to this same field

This section consumes the accepted HC compactness proof only through its
explicit parameter-independent estimates. The fractional HC declaration
excludes alpha=2. Its actual full nonauthor review is
audits/large-q-hard-cap/proof-review.json, SHA256
B74E8BC73D28116D3E4E5E0A70B63EF0C238F4683B230D1716ECECEA39D5CD32;
the reviewed proof is attempts/large-q-hard-cap/compactness-proof.md,
SHA256 7484DA444557B0B61F8FA79AEE07C757878EBA5F22D915F2B3B5470893B213C3.
The HC conditional component's author may not independently recertify that
component; its actual nonauthor review is the consumed acceptance.

### 5.1 Individual alpha=2 interface and original full-real minimum

Let any sequence of original finite-q_j states with q_j->infinity be given.
The separately accepted all-state symmetry result permits centering each by
translation only. Sections G1/G1a of the accepted Newton general proof,
attempts/newton-general/generalization-proof.md, SHA256
521A224C067DE0AA476AD78DC78BD8163CD8749687DF5AF3F4790DF9643BA056,
with actual review audits/newton-general/verification.json, SHA256
DC935C2BA7B75DC310F9BB7512CA82F90440472D547FEA0A7E27BD632F197617,
provide for each original state, separately,

\[
 u_j>0\text{ continuous, bounded, radial nonincreasing},\quad
 \rho_j=u_j^p\in L^1,\quad
 V_j=I_2*\rho_j=u_j^a+u_j^{q_j-p},\quad V_j\in X_m. \tag{5.1}
\]
These are individual finite constants, not a preexisting uniform tail.
The inputs are the original GHLM boundedness/positive p<2 profile and the
normalized Newton identities. Newton uniqueness at finite q is not used
to restrict the sequence to a chosen branch. Only the individual properties
in (5.1), the all-state centering, and the original all-real minimum enter.

Write A=integral u^2, B=integral u^q, D=integral rho V and H=N(p-1)-2>0.
For large q set

\[
 e_A=\frac{q(N+2)-2Np}{N(q-2)},\quad
 e_B=\frac{2H}{N(q-2)},\quad Q_q(z)=D(z)/(A(z)^{e_A}B_q(z)^{e_B}).
\]
The critical root HLS exponent 2Np/(N+2) lies in (2,q). Thus all original
real competitors have finite D. Every original state maximizes Q_q:
match any real competitor's A,B to that state's A,B by positive amplitude
and space factors, then restore its own P_q by a space factor s satisfying

\[
 s^2=\frac{2pN(A(z)/2+B_q(z)/q)}{(N+2)D(z)}.
\]
At this factor its energy equals
2/(N+2) times s^N times (A(z)/2+B_q(z)/q), which strictly decreases with
D when A,B are fixed. A larger quotient would contradict the state's
full-real minimum. This is HC Section 2's exact argument with the exponent
alpha set to 2; all factors are finite and positive. These transformations
act on comparison functions, not on the state sequence.

HLS gives a q-independent upper bound for the maximum C_q, and the legal
ball-indicator trial gives a positive q-independent lower bound. The
original equation and own P_q give D=A+B and

\[
 B/A=H/(N+2-2Np/q),\qquad
 D=(C_q (A/D)^{e_A}(B/D)^{e_B})^{-N/2}.
\]
Both fractions in the last equality stay bounded away from zero and the
exponents are bounded. Hence 0<c<=A_j,B_j,D_j<=C. This fixes the absolute
scale without continuity of a best constant or fixed mass.

### 5.2 Uniform bounds and compactness at alpha=2

Choose Q0>max(2p,Np/2). Interpolation bounds rho_j in L^(Q0/p) and L^(2/p).
The former exponent is >N/2 and bounds the near Newton kernel by Holder;
the latter bounds the far kernel because 2m/(2-p)>N, a consequence of
Np>N+2>4. Thus ||V_j||_infinity<=C before any uniform L1 density is used.
With M_j=u_j(0),

\[
 M_j^{q_j-p}\le C,\qquad M_j^{q_j-2}\ge B_j/A_j\ge c>0,
\]
so M_j->1. The densities and roots are now uniformly bounded. Radial
nonincrease and the L2 bound give u_j(r)^2<=C r^(-N), and hence

\[
 W_j:=\rho_j/V_j\le u_j^{2p-2}\le Cr^{-N(p-1)}=o(r^{-2})
\]
uniformly in j. For each fixed 0<sigma<m, the same direct three-region
integral as HC (4.2) gives

\[
 I_2*(1_{|y|>R}|y|^{-2}\langle y\rangle^{-\sigma})
       \le C_\sigma\langle x\rangle^{-\sigma},\quad R\ge1. \tag{5.2}
\]
The three radial bounds are r^(-m) integral_1^(r/2) s^(N-3-sigma)ds,
r^(-2-sigma) integral_(|h|<3r)|h|^(-m)dh, and integral_(2r)^infinity
s^(-1-sigma)ds. They converge with the asserted size exactly because
0<sigma<m. Bounded x uses local integrability and the cutoff away from 0.
Choose R so that W_j<=eta r^(-2) outside, and split the equation into
its bounded core and its exterior W_j V_j. The core is uniformly bounded
in X_sigma by the newly uniform density bound. Every individual X_sigma
norm is already finite by (5.1), so the inequality

\[
 \|V_j\|_{X_\sigma}\le C_R+\eta C_\sigma\|V_j\|_{X_\sigma}
\]
can legitimately be absorbed with eta C_sigma<1/2. This yields a uniform
X_sigma bound, without assuming the desired conclusion in an infinite norm.

Since mK>N+2, take sigma<m with beta=sigma K>N. Then

\[
 \rho_j\le C\langle x\rangle^{-\beta},\qquad
 u_j^2\le C\langle x\rangle^{-2\sigma/a},\quad 2\sigma/a>\beta>N.
                                                               \tag{5.3}
\]
The same three-region split with this integrable density envelope yields
V_j<=C<x>^(-m). These pay uniform density L1 and root L2 tails. Potential
equicontinuity needs no gradient: bounded density controls a kernel ball
of radius delta by C delta^2, kernel continuity controls a fixed annulus,
and the uniform mass controls the distant integral. Thus Ascoli and the
common tail give, along a subsequence, global uniform V_j->V.

The increasing inverse of s^a+s^(q-p) converges compact-uniformly on
v>=0 to min(v^(1/a),1). For v<1 the large power vanishes at a root bounded
strictly below one; for v>=1 an eventual root below 1-epsilon contradicts
the equation, whereas the bound s<=v^(1/(q-p)) prevents a limit above one.
The exact v=0 root and monotonicity in v extend this pointwise convergence
to compact-uniform convergence by finite partitions. No monotonicity in q
is needed. It follows that u_j->u=min(V^(1/a),1) and rho_j->rho=u^p
uniformly. The envelopes (5.3) give strong root L2 and density L1 convergence.
The uniform and L1 density convergences pass the convolution to the limit:
split its difference into |x-y|<delta and its complement, bounded by
C delta^2||rho_j-rho||_infinity and C delta^(-m)||rho_j-rho||_1.
Therefore V=I2*min(V^K,1).

The limit has u(0)=1, is nonzero, bounded, continuous, radial, and its
density is in L1 by (5.3). Positivity of the kernel gives V,u>0 everywhere.
It belongs exactly to the class in item 1, without an additional cap
assumption. Section 1 derives its unique active cap. Thus any given
sequence produces a field in the class; existence has not been inferred
from a purely formal shooting parameter.

### 5.3 Retained reaction, all-real recovery and whole-sequence convergence

The exact undivided reaction is

\[
 u_j^{q_j}=\rho_j(V_j-u_j^a)\longrightarrow(V-1)_+.
\]
It is bounded by C rho_j and the first envelope in (5.3), so dominated
convergence gives B_j->integral(V-1)_+. Uniform potentials and strong L1
density give D_j->integral rho V. Along with strong root L2 and the exact
ratio above this proves, with A_infinity=integral u^2>0,

\[
 \int(V-1)_+=\frac H{N+2}A_\infty>0,\qquad
 D(u)=\frac{Np}{N+2}A_\infty,qquad P_\infty(u)=0. \tag{5.4}
\]
Only B_j/q_j vanishes; the undivided reaction does not. The original energies
converge to E_infinity(u)=A_infinity/(N+2)>0.

Take any real nonzero capped z in L2 with its own P_infinity(z)=0. The
critical HLS root exponent is >2, so |z|<=1 and L2 imply finite D(z)>0;
no density L1 or H1 is required of this competitor. For every large q_j,
B_qj(z)<=A(z), and the exact original constraint is restored by z(x/s_j)
where

\[
 s_j^2=1+\frac{2B_{q_j}(z)}{q_j A(z)}\to1.
\]
This is a legal real original competitor with its own P_qj=0. Its energy
tends to A(z)/(N+2)=E_infinity(z). Comparing with the original minimum
and taking the already fixed subsequence proves E_infinity(u)<=E_infinity(z).
It holds for every such z and establishes the entire declared capped
own-P minimum, not only a radial, selected, fixed-mass or smooth subclass.

Every subsequence of the original sequence has a further subsequence with
all preceding convergences, by the same uniform estimates. Section 3 gives
only one possible potential V and hence only one possible u and density.
Sequential compactness in the sum of the global uniform, root L2 and
density L1 metrics therefore yields convergence of the whole sequence:
otherwise a subsequence at a fixed positive distance from that limit would
have a convergent further subsequence to the same limit, a contradiction.
The reaction and interaction limits also hold for the whole sequence.
This proves all of item 3 with translations only and unchanged coefficients.

## 6. Credit and the remaining original problem

Sections 1--4 establish the new cap anchor only at the Newton kernel.
Section 5 explicitly pays the alpha=2 individual interface and every
parameter inequality in the reused compactness/reaction/recovery argument.
Actual independent full review is still required for these new conclusions.
The accepted HC component is cited at its actual reviewed version, while
the old Newton and all-state symmetry inputs keep their original scopes.

No claim is made here about uniqueness at finite large q for alpha<2,
uniformity in q of a Newton neighborhood, a nonlinear Frechet cap map,
alpha endpoint shapes, novelty, formal verification or knowledge reception.
The parent remains OPEN. The concrete next original-problem test is the
joint-parameter compactness and secant-kernel transfer, which must use this
anchor only after its actual independent acceptance. Internal completion
returns C to B under the continuous authorization; no Lean was started.
