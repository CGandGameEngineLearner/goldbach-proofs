> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# UL2–UL3: the complete finite-q p=2 anchor-kernel component

Date: 2026-09-11. Author: `项目内部记录`, with the
parent `项目内部记录` as coauthor of the proposed mechanisms and their calculations.
Status: **COMPLETE AUTHOR COMPONENT, awaiting the combined independent proof
review.** This document is part of the one UL manuscript, not a separately
accepted result. The author previously screened these mechanisms and prepared
the UL source packet; neither role is independent proof review of this text.

The actual entry is `entry-consumption.json`, SHA256
`B6E0DCE8CA33A1857B0A3C0F9F6DA54F73836CFC7BB7970578DDB2F848125F2D`.
Its declaration has SHA256
`ED0933BF26BE72153044591B5691620500EDD1F2784FEDC321F6CA87F48E4781`.
The component proves the anchor assertion below within that admitted scope.
It does not by itself prove the left-p2 all-state compactness, pair-secant
convergence or the final one-width assertion. Those are the other component
and the combined synthesis. The parent remains OPEN in Stage B. No low-alpha
side screen is a premise here, and no Stage C, Lean or scaffold is involved.

## 1. Exact assertion and dependency interface

Fix an integer N>=2, 1<alpha<min(2,N), and a finite q0>=4. All constants in
this component may depend on these fixed parameters and their actual centered
base; no spectral gap uniform as q0 approaches 4 or infinity is asserted.
Write

    ell=q0/2, m=1/(ell-1)=2/(q0-2), d=N-alpha,
    A_alpha=Gamma(d/2)/(pi^(N/2) 2^alpha Gamma(alpha/2)),
    I_alpha(x)=A_alpha |x|^(-d),
    D(f,g)=int int I_alpha(x-y) f(x)g(y) dx dy, D(f)=D(f,f).

Let u0 be the unique centered nonnegative original p=2,q=q0 ground state,
let rho=u0^2, and put V=I_alpha*rho. There is a radius R>0 such that

    rho=(V-1)_+^m, {rho>0}={V>1}=B_R, V(R)=1.             (1.1)

Define the measurable coefficient, with its value on the sphere irrelevant,

    a=m(V-1)^(m-1) 1_(B_R)
      =rho^(2-ell)/(ell-1) 1_(B_R).                       (1.2)

**Anchor assertion.** Every real v in X=C0_rad(R^N), the continuous radial
functions tending to zero at infinity with the supremum norm, satisfying

    v=I_alpha*(a v),                                     (1.3)

is identically zero. The integrals in (1.3) are absolutely finite by the
estimates below. In particular no fixed-mass, H1, unweighted L2-potential,
strong unweighted integrability of a, or sign hypothesis on v is needed.
For q0=4 this is the indicator coefficient a=1_(B_R), including N=2.

The accepted mathematical interface is the exact U-P2-MASS consumer and its
actual independent review, not its older author-status prose. It supplies
existence and uniqueness modulo translation of the original p=2,q0>=4
full-real-own-P ground state, the centered representative, and the derived
common-mass energy minimum. In particular its mass is a consequence of the
original problem, not an imposed new normalization. Its exact inputs are:

* `../p2-fixed-mass/consumer-proof.md`, SHA256
  `E6ECAB2D50F4AB1E80A255B268C81323F6036B7CFFB7882520A765C2FCB559A5`;
* its `source-interface.md`, SHA256
  `ADDF1866A71D9A6150BF0F2A63B16B35A81867ABC90D8E97BB082EDE61518970`;
* `../../audits/p2-fixed-mass/verification.json`, SHA256
  `2179147080CEACAB1E43F521C238CDE6CA18F25290E631C652B05CAAE2217793`,
  with actual PASS and the source-dependent scoped independent-review class.

Paths in that list are relative to this component's directory; the
adjacent input manifest also supplies exact workspace-relative paths.

More precisely, the p2 consumer uses the pinned published GHLM Theorems 1.2
and 1.3(b), the reviewed all-minimizer rearrangement/symmetry consumer, and
DYY's height-energy theorems. Thus rho is bounded, continuous, compactly
supported, positive and smooth inside B_R, and radial nonincreasing. It
minimizes

    F[rho_t]=(1/q0) int rho_t^ell-(1/4)D(rho_t)            (1.4)

over all nonnegative densities of its derived mass M=int rho whose square
roots belong to L2 intersect Lq0. The already reviewed DYY energy interface
also supplies convexity of the negative Riesz interaction along legal
linear-height curves of continuous radial densities. Only this convexity,
not its strictness or a claimed Jacobi theorem, is used in Section 6.

The primary pins are GHLM JLMS 111(3), e70115 (2025), published PDF SHA256
`2F8CC0805CBDA860AEF46199CF43D11DCF5077CBE168E4439CFCF061AD5545B2`,
and DYY arXiv:1908.09782v1, PDF SHA256
`A77269983D67BC49214B1CEE758A3C700C98615DEEEE7B89B8921DEA59CE7326`.
DYY Lemma 2.1, (2.8)–(2.11), Lemma 4.1 and Proposition 4.5, including its
two-ball Lemma 4.6 proof, are the retained energy/reconstruction interface.
For W=-gamma I_alpha, gamma>0, its kernel hypotheses hold: W'>0,
W'(r)=gamma A_alpha d r^(alpha-N-1) with alpha-N>-N, and both W and W'
are bounded at infinity. The present proof never invokes its stationary
Definition 3.1, including the condition on nabla(rho^ell) in H1_loc.

The q=4 calculation below uses the explicit Poisson/normal convention in
CGHMV arXiv:2003.01093v2, (2.2)–(2.3), PDF SHA256
`C9E22D60AD9AC3439DBCF8E473338ED41174816BA3A5CA8969DD50A7B8D0F97A`.
We give the actual extension, energy, differentiability and jump calculations
for this linear consumer. No nonlinear uniqueness theorem, Ao endpoint
scaling, or ready spectral theorem is imported. In particular CGHMV's
discussion of earlier sublinear nonlinear uniqueness is not mistaken for
Jacobi nondegeneracy. The old q4 proof had global scope N>=3; it is a design
prototype, not accepted N=2 credit. Sections 7–10 explicitly prove the
component at N=2 as well. The old height and N2 T0 notes are likewise designs,
not accepted premises.

## 2. The actual slope, coefficient and radial potential bounds

First, bounded compact rho and alpha>1 imply V in C1(R^N), with bounded
continuous gradient, by convolution with the locally integrable first
derivatives of I_alpha and a near/far split. To spell out continuity, cut
the derivative kernel inside a small ball, whose L1 norm is
O(epsilon^(alpha-1)); the convolution contribution is uniformly small. The remaining
kernel is continuous under translation on the relevant bounded sets and
has a harmless smooth tail. The same argument gives continuity of V.
The compact source gives V(x)=O(|x|^(-d)) at infinity.

The standard reflection calculation can be checked directly here. For
0<=r1<r2, set x_i=r_i e, c=(r1+r2)/2>0, H={y:y.e<c}, and let T reflect
in its boundary. Then

    V(x1)-V(x2)=int_H [I_alpha(x1-y)-I_alpha(x2-y)]
                         [rho(y)-rho(Ty)] dy>0.          (2.1)

Both brackets are nonnegative by radial nonincrease, and an open cap near
-R e has rho(y)>0 and rho(Ty)=0. The first bracket is strictly positive
there. All potentials are finite, so the reflected change of variables is
legal. This holds also if either observation radius is outside B_R. The
equation on the positive set is V=1+rho^(ell-1); continuity at R and (2.1)
prove (1.1), including the exterior inequality V<1. Division by u0 is used
only on its positive set.

Strict order alone would not give a nonzero derivative. At the actual
boundary, differentiation of the volume convolution gives

    V'(R)=-d A_alpha int_(B_R)
             (R-y.e)|R e-y|^(-d-2)rho(y) dy<0.           (2.2)

This is absolutely integrable: |R-y.e|<=|R e-y| and alpha-2>-1 after radial
integration near the singularity. The interior numerator is strictly
positive and rho>0. Consequently, for 0<R-r sufficiently small,

    V(r)-1 asymp R-r, rho(r) asymp (R-r)^m,
    a(r) asymp (R-r)^(m-1).                              (2.3)

Here and below asymp means two positive finite constants for this fixed
base. In particular a is integrable; it may be unbounded when m<1.

We also have V'(r)<0 at every r>0. Indeed write rho by layer cake as
an integral of indicators of centered balls. For every t>0 and r>0,
integration by parts for a ball gives

    d/dr I_alpha*1_(B_t)（原记录索引：r e）
      =-A_alpha t^(N-1) int_(S^(N-1))
                       (omega.e)|r e-t omega|^(-d) d omega<0.    (2.4)

The surface singularity when r=t is integrable since its local power is
theta^(alpha-2). Pair the positive hemisphere with its reflected negative
hemisphere: the positive term sees the strictly smaller distance. This
proves the sign. The integration by parts follows by first removing a
small singular ball and passing to its zero boundary contribution; its
size is O(epsilon^(alpha-1)). Differentiating the layer representation is
just Fubini applied to grad I_alpha: its absolute integral against rho is
finite at each observation point. The positive range of nonempty levels
then gives V'(r)<0, and therefore rho'(r)=a(r)V'(r)<0 on (0,R).

Let omega_N=|B_1| and |S^(N-1)|=N omega_N. For radial sources use the
unnormalized angular kernel

    K(r,t)=A_alpha int_(S^(N-1))|r e-t omega|^(-d) d omega,
    (I_alpha*f)(r)=int_0^infinity K(r,t)f(t)t^(N-1)dt.   (2.5)

On an annulus with r,t bounded away from zero and near R this kernel is
jointly continuous and uniformly bounded. In angular coordinates the
singular part is bounded by C theta^(alpha-2), uniformly in r,t, which is
integrable; dominated convergence proves continuity. If the source t is
near R and r is outside a slightly larger annulus, the two radii are
separated and the kernel is uniformly bounded again. On the remaining
source region a is bounded and compactly supported. These facts and (2.3)
prove

    L_a:=||I_alpha*a||_infinity<infinity.                (2.6)

The same decomposition proves continuity and decay of I_alpha*(a b) for
every bounded continuous radial b: discard an arbitrarily thin source
boundary layer, whose uniform potential is small by (2.5) and its L1
mass, and treat the remainder as bounded compact source. Thus all fields
and pairings used below are actual finite functions. The inner sphere
integral in (2.5) has its full surface measure; the outer integration of
a radial function over R^N includes |S^(N-1)| separately.

For any measurable f supported in B_R with int f^2/a finite, put f=a b.
The inequality 2|b(x)b(y)|<=|b(x)|^2+|b(y)|^2 and Tonelli give

    D(|f|)<=L_a int_(B_R) f^2/a.                        (2.7)

This includes nonradial f. Truncation proves it without initial finiteness
assumptions. Mixed forms are continuous in this weighted norm as well:
apply the same inequality to t|b| and t^(-1)|c| and optimize t to get
|D(f,g)|<=L_a ||f||_a ||g||_a, where ||f||_a^2=int f^2/a.
No assertion that a belongs to the HLS source exponent is used.

## 3. Dilation and zero mass for an arbitrary Jacobi direction

For now let q0>4, so 0<m<1, and suppose v satisfies (1.3). Put eta=a v
and Z(x)=x.grad V(x). These are radial. Eta is compact and in L1,
Z is bounded on B_R, and

    ||eta||_a^2=int a v^2<infinity,
    D(eta)=int eta v=||eta||_a^2.                         (3.1)

All absolute interactions in this section are finite by (2.6)–(2.7).
The density rho belongs to W^(1,1)(R^N): it is smooth in the ball, its
derivative near R is bounded by C(R-r)^(m-1), and it has zero continuous
trace at R. Integrating by parts on B_(R-epsilon), the omitted boundary
term is O(epsilon^m), so no surface measure occurs in its weak derivative.
At the center rho is smooth. Hence

    x.grad rho=a Z in L1(R^N).                          (3.2)

Differentiating the exact dilation identity for Riesz potentials yields

    Z=alpha V+I_alpha*(a Z).                            (3.3)

Here is a precise way to justify this when a is unbounded. For
rho_lambda(x)=rho(lambda x), dilation is differentiable in L1 at lambda=1 with derivative
x.grad rho. This follows first for compact smooth functions by the
fundamental theorem of calculus, then for compact W1,1 functions by their
W1,1 approximation, keeping all dilation parameters in a compact interval.
The elementary change of variables says

    I_alpha*rho_lambda(x)=lambda^(-alpha)V(lambda x).

Convolution with I_alpha is continuous from compact-support L1 into local
distributions: its pairing with a compact smooth test uses a bounded
convolution of that test on the fixed source support. Differentiation thus
gives (3.3) in distributions. Its right side is bounded continuous by the
radial estimate (2.5), since Z is bounded continuous on the source ball;
the left side is continuous. Equality consequently holds pointwise. This
avoids any invalid general L1-to-L-infinity Riesz claim.

Pair (3.3) with eta. Symmetry, justified by (2.6) and the boundedness of
v,Z on the source, gives

    int eta Z=alpha int eta V+int (a Z)v
              =alpha int eta V+int eta Z.

Since alpha>0, int eta V=0. Likewise V=I_alpha*rho and (1.3) give
int rho v=int V eta=0; the absolute mixed integral is bounded by
||v||_infinity int a V. Finally a(V-1)=m rho on B_R, so

    0=int eta V=m int rho v+int eta,
    int eta=0.                                         (3.4)

Thus zero mass has been derived for every field in the stated kernel
class. It was not stipulated by treating (1.3) as a constrained Hessian.

## 4. Height coordinate, exact tangent, and endpoint estimates

Let M=int rho. For 0<s<M define h(s)>0 uniquely by

    int min(rho(x),h(s)) dx=s.

Strict decrease and continuity give h(0+)=0, h(M-)=rho(0). For 0<r<R,
write s(r)=int min(rho(x),rho(r))dx. Then

    h(s(r))=rho(r), h'(s(r))=1/(omega_N r^N),
    s'(r)=omega_N r^N rho'(r)<0,
    h''(s(r))=-N/[omega_N^2 r^(2N+1)rho'(r)]>0.          (4.1)

All these functions are smooth on the open intervals. In particular h'
and h'' have strictly positive minima on each compact height interval.
This uses the derivative sign in (2.4), not just strict order.

Define

    K_eta(r)=int_(B_r) eta,
    H(s(r))=K_eta(r)/(omega_N r^N).                       (4.2)

Eta and H are smooth for 0<r<R. To verify the needed regularity of v
without assuming it at the sphere, localize (1.3) on a ball compactly
inside B_R. The coefficient a is smooth there and v is bounded. The
localized bounded source has a C1 potential because alpha>1. The remote
source has all derivatives on the smaller ball since a v is L1 and its
support is separated. Starting with this C1 conclusion, transfer all but
one derivative of the localized potential to its compact source and use
the locally integrable first derivative of I_alpha. Nested cutoffs give
one further derivative at each step. This proves interior smoothness,
including at the center. No derivative of a across R is taken.

Differentiating the radial integral in (4.2), with H_r denoting the
derivative of H(s(r)), gives the exact tangent relation

    eta(r)=H(s(r))+(r/N)H_r(r).                          (4.3)

The use of an interior mean is consistent with height differentiation:
at fixed s the derivative of int min(rho_t,h_t(s)) is
int_(outside B_r)eta+|B_r|H; (3.4) converts it to (4.2).

Near R, zero mass and |eta|<=C a give

    |K_eta(r)|=|int_(B_R\B_r)eta|<=C(R-r)^m,
    |H(s(r))|<=C(R-r)^m<=C rho(r).                      (4.4)

Near the center both a and eta are bounded, a is bounded below positively,
and H is bounded by its mean formula. It follows, in particular, that
int_0^M h^(ell-3)H^2 ds is finite: near s=0 use H=O(h), and near s=M
the height stays positively bounded. Finiteness is not needed as a hidden
quadratic remainder; the proof below uses compact interior curves.

Choose 0<epsilon<R/8 and smooth radial cutoffs chi_epsilon, zero for
r<=epsilon and r>=R-epsilon, equal to one for
2epsilon<=r<=R-2epsilon, between zero and one, and with
|chi_epsilon'|<=C/epsilon. Set

    H_epsilon(s(r))=chi_epsilon(r)H(s(r)),
    eta_epsilon=chi_epsilon eta+(r/N)chi_epsilon' H.      (4.5)

Then H_epsilon is smooth and compactly supported in (0,M). Its induced
eta_epsilon has zero mass, because its radial primitive is
omega_N r^N chi_epsilon(r)H(s(r)), zero at both endpoints. Moreover

    ||eta_epsilon-eta||_a^2=O(epsilon^m)+O(epsilon^N)
                         ->0.                          (4.6)

For completeness, the discarded eta at the boundary contributes at most
C int_(R-2epsilon<|x|<R)a=O(epsilon^m). The derivative cutoff term is
supported where epsilon<=R-r<=2epsilon, with H=O(epsilon^m),
|chi'|=O(epsilon^(-1)) and 1/a=O(epsilon^(1-m)); its squared weighted
integral has exponent 2m-2+1-m+1=m. The radial volume factor is bounded
above and below there. Near zero, r chi' is bounded, H and eta are
bounded, 1/a is bounded, and the volume is O(epsilon^N). This proves
(4.6) without a stronger unweighted norm of eta. By (2.7),

    D(eta_epsilon)->D(eta),
    ||eta_epsilon||_a^2-D(eta_epsilon)->0.                (4.7)

## 5. The legal two-sided height curves and their actual derivatives

Fix epsilon, abbreviate H_epsilon by H_c, and set h_t=h+t H_c. On its
compact support, h',h'' have positive minima and H_c',H_c'' are bounded.
For some t_c>0, therefore, h_t'>0 and h_t''>0 for |t|<t_c. Outside that
support h_t=h. Thus it remains an increasing convex height function,
agreeing with the original at both endpoints. No t_c uniform in epsilon
is required. Define the reconstructed density by

    rho_t(x)=int_0^M 1_(|x|<(omega_N h_t'(s))^(-1/N))
                                    h_t'(s) ds.         (5.1)

Tonelli gives int rho_t=M exactly. The radii decrease from R to zero;
the latter endpoint follows from h'(s(r))=1/(omega_N r^N). Hence rho_t
is radial, nonincreasing, continuous, supported in the same B_R, and
bounded by int_0^M h_t'=rho(0). Its square root is a legal original
fixed-mass L2 intersect Lq0 competitor. These assertions also follow
from the reviewed DYY reconstruction interface, but the mass and bounds
are direct here.

All changes occur in a fixed radial annulus compactly inside B_R, for
|t| sufficiently small. Indeed outside the compact support of H_c' the
layer radii are unchanged. Above all modified radii there is no change;
below all of them the change integrates to t int H_c'=0. On the
intermediate annulus let s_t(r) solve

    h_t'(s_t(r))=1/(omega_N r^N).

The derivative in s is positively bounded there; implicit differentiation
is legitimate to every needed order, and (5.1) gives

    rho_t(r)=h_t(s_t(r)),
    dot rho_0=H_c-h'H_c'/h''=H_c+(r/N)(H_c)_r
              =eta_epsilon.                            (5.2)

The last equality uses (4.1). This family is twice differentiable as a
bounded density supported in that fixed annulus, and its acceleration
zeta_epsilon=ddot rho_0 is bounded with int zeta_epsilon=0. The exact
mass identity implies the last assertion by differentiation on the fixed
annulus. Thus no expansion across the singular boundary is being assumed.

## 6. The positive entropy Hessian excludes the q0>4 kernel

The density derivative of (1.4), on B_R, is

    F'[rho]=(ell/q0)rho^(ell-1)-(1/2)V=-1/2.             (6.1)

In the curves of Section 5 the density stays bounded away from zero on
the changing annulus, and the Riesz kernel is locally integrable. Ordinary
second differentiation of its local and bilinear terms is justified by
bounded compact majorants. Using int zeta_epsilon=0, (6.1) cancels the
entire acceleration term. Since 1/a=(ell-1)rho^(ell-2), the result is

    d^2/dt^2 F[rho_t]|_(t=0)
      =(1/2)[int eta_epsilon^2/a-D(eta_epsilon)].        (6.2)

For the height expression, layer cake gives the exact mass-M identity

    int rho_t^ell=ell int_0^M h_t^(ell-1)ds.             (6.3)

For example substitute the height into the superlevel formula and use
|{rho_t>h_t(s)}|=1/h_t'(s). Thus the second derivative of the entropy in
(1.4), whose coefficient is 1/q0=1/(2ell), is

    ((ell-1)(ell-2)/2) int_0^M h^(ell-3)H_epsilon^2 ds.  (6.4)

This factor retains the actual physical energy normalization.

The negative Riesz term -(1/4)D is convex in t on the same legal height
curve by the admitted DYY Proposition 4.5 energy interface. To verify
its probability convention exactly, normalize rho_t/M and use height
bar h_t(s)=h_t(Ms)/M on (0,1). Its derivative is h_t'(Ms), so its layer
radii are unchanged and reconstruction gives precisely rho_t/M. The
interaction in (1.4) is M^2 times that of the probability density with
kernel W=-I_alpha/2. This positive factor preserves convexity. Apply
the theorem between the two legal endpoints t=+-t0 with 0<t0<t_c; the
intermediate height is exactly h_t. If they coincide the interaction
is constant. The finite-dimensional differentiation above proves the
interaction has a genuine second derivative at zero, so convexity makes
that derivative nonnegative. Consequently

    (1/2)[||eta_epsilon||_a^2-D(eta_epsilon)]
       >=((ell-1)(ell-2)/2) int_0^M
                                  h^(ell-3)H_epsilon^2 ds.       (6.5)

If eta were nonzero, its radial primitive and hence H would be nonzero
on some compact interior height interval. Choose a closed smaller
interval on which the positive integral of h^(ell-3)H^2 is c0>0.
For all sufficiently small epsilon the cutoff is one there. Since
ell>2, the right side of (6.5) is bounded below by the fixed positive
number (ell-1)(ell-2)c0/2. Its left side tends to zero by (4.7), a
contradiction. Thus eta=0, and (1.3) gives v=0.

This proves the assertion for every finite q0>4. It uses an explicit
quadratic lower bound along approximating legal directions. The incorrect
inference from strict convexity alone to a positive Hessian is absent.
At ell=2 the coefficient in (6.4) vanishes; the following argument is
needed at q0=4.

## 7. The q0=4 central subtraction and explicit extension

Now q0=4, m=1, rho=(V-1)_+, a=1_(B_R). Suppose h in X satisfies
h=I_alpha*(a h). To distinguish this field from the height function of
the previous sections, that height function is no longer used. Put

    Z=V-1, c=h(0)/Z(0), w=h-c Z,
    Z=I_alpha*(a Z)-1, Z(0)>0,
    w(0)=0, w=c+I_alpha*g, g=a w.                      (7.1)

The exterior limit of w is c; it is not assumed constant outside B_R.
The source g is bounded compact and belongs to L1 intersect L2, although
it may jump at the sphere. Alpha>1 and the derivative-kernel argument
of Section 2 give w in C1 with bounded continuous gradient. Its gradient
decays at infinity and is uniformly continuous. Thus w is globally
Lipschitz, as a consequence of (7.1), not an extra kernel hypothesis.

Set s=alpha/2 and

    d_s=2^(2s-1)Gamma(s)/Gamma(1-s)>0,
    P_(s,y)(z)=Gamma(N/2+s)/(pi^(N/2)Gamma(s))
                y^(2s)(|z|^2+y^2)^(-N/2-s),
    Q_y(z)=A_alpha(|z|^2+y^2)^(-d/2).

The radial beta integral gives int P_(s,y)=1. Define U=P_(s,y)*w. The
exact Poisson–Riesz identity and its consequence are

    P_(s,y)*I_alpha=Q_y,
    U=c+Q_y*g.                                         (7.2)

Here is also a normalization check independent of any energy-solution
assumption. With Fourier convention hat f(xi)=int exp(-i x.xi)f(x)dx,
the Gaussian integral representation

    (|z|^2+y^2)^(-nu)
      =Gamma(nu)^(-1) int_0^infinity t^(nu-1)
                                    exp(-t|z|^2-t y^2)dt

and the Fourier transform of a Gaussian give, with the constants above,

    hat P_(s,y)(xi)=phi_s(y|xi|),
    hat Q_y(xi)=|xi|^(-alpha)phi_s(y|xi|),
    phi_s(t)=2^(1-s)t^s K_s(t)/Gamma(s).                 (7.3)

These are tempered-distribution identities; the formula for Q follows
by nu=(N-alpha)/2, and that for P by nu=(N+alpha)/2. For example the
remaining Gaussian parameter integral is the usual integral definition
of K_s, so the displayed constants can be checked directly at xi=0
for P and at y=0 for Q. Positive-kernel Tonelli first for |g|, and then
signed splitting, makes (7.2) a pointwise identity for y>0. Its absolute
convolutions are finite since I_alpha*|g| is bounded and P has mass one.

Direct differentiation, or (7.3), shows U solves

    U_rr+(N-1)U_r/r+U_yy+(1-alpha)U_y/y=0               (7.4)

for r>0,y>0. Differentiating Q gives the particularly useful exact normal
identity

    y^(1-alpha) U_y=-(1/d_s) P_(1-s,y)*g.              (7.5)

Indeed d A_alpha equals
2^(1-alpha)Gamma((N+2-alpha)/2)/(pi^(N/2)Gamma(alpha/2)),
which is 1/d_s times the normalization of P_(1-s,y). This verifies the
minus sign and every coefficient; the dual Poisson kernel also has mass
one, since 0<1-s<1.

## 8. Trace bounds, differentiated Hamiltonian, and the sphere jump

For 0<y<=1, (7.5) and convolution with the bounded gradient of w give

    |U_y(x,y)|<=C y^(alpha-1),
    |grad_x U(x,y)|<=||grad w||_infinity.                (8.1)

Their separate weighted squared bounds are C y^(alpha-1) and
C y^(1-alpha), respectively, both integrable at zero. For y>=1,
first derivatives of P have L1 norm O(y^(-1)); convolution with bounded
w gives the integrable weighted bound C y^(-1-alpha). These majorants
are uniform in x, including at the center and through r=R. Therefore

    E_H(r)=(d_s/2) int_0^infinity
                            y^(1-alpha)(U_r^2-U_y^2)dy              (8.2)

is finite and continuous on the entire closed radial half-line: for
each y>0 U is smooth, and the preceding bounds allow dominated
convergence. No uniform convergence of the normal trace through the
discontinuous sphere is asserted.

We next justify differentiation of (8.2) away from R. The field w is
smooth locally there. This follows by the nested cutoff derivative
argument of Section 4, now with coefficient a constant on each side;
the exterior remote source is smooth directly. Fix a compact radial
interval J in (0,infinity) avoiding R. Localize w for the horizontal
derivatives of P*w and g for the dual convolution in (7.5). On the
local part transfer derivatives to their smooth compact cutoffs; on
the remote part distances are bounded below. These give, for 0<y<=1,

    |U_r|+|U_rr|<=C_J,
    |U_y|+|U_ry|<=C_J y^(alpha-1).                      (8.3)

For clarity, the remote derivative of P_(1-s,y)*g is O(y^(2-alpha));
its local derivative is bounded. Multiplying by y^(alpha-1) in (7.5)
proves the second line. The remote horizontal derivatives of P_(s,y)
are O(y^alpha), with bounded local derivatives. Thus the differentiated
energy integrands at zero are bounded by C_J(y^(1-alpha)+y^(alpha-1)).
At infinity first and second Poisson derivative L1 norms are
O(y^(-1)) and O(y^(-2)), giving C y^(-2-alpha). This pays ordinary
differentiation under the improper integral in (8.2).

The normal identity gives y^(1-alpha)U_y->-g/d_s locally away from R,
while U_r->w' there by the approximate identity and uniform continuity
of grad w. At infinity y^(1-alpha)U_r U_y->0 by the first derivative
bounds. Substitute (7.4) into the derivative of (8.2), integrate by
parts on epsilon<y<L, and pass to the endpoints using these bounds:

    E_H'(r)=-d_s(N-1)/r int_0^infinity y^(1-alpha)U_r^2dy
                       -g(r)w'(r).                    (8.4)

In particular, the bottom boundary product contributes -g w', with
the sign in (7.5). Define on each open side of R

    Phi(r)=E_H(r)+a(r)w(r)^2/2.

Because a is constant there and g=a w, (8.4) gives

    Phi'(r)=-d_s(N-1)/r int_0^infinity
                                      y^(1-alpha)U_r^2dy<=0.       (8.5)

At the sphere E_H and w are continuous, and a drops by exactly one:

    Phi(R+)-Phi(R-)=-w(R)^2/2<=0.                       (8.6)

This is the radial one-dimensional jump, with no added surface-area
factor. It makes Phi globally nonincreasing when its one-sided values
are included. The coefficient (N-1)/r in (8.5) is obtained directly
from the radial PDE. A retained intermediate CGHMV display omits it
before its next display restores it; that intermediate line is not
used here. Neither a continuous-coefficient crossing formula nor a
vanishing value of w on the sphere was assumed.

## 9. Actual finite homogeneous extension energy and the infinity limit

An unweighted L2 assumption on I_alpha*g would fail in part of N=2,
1<alpha<2, and is unnecessary. The finite Fourier quantity is instead

    int_(R^N) |xi|^(-alpha)|hat g(xi)|^2 dxi<infinity.   (9.1)

For |xi|<1 use |hat g|<=||g||_1, and the radial integral is
int_0^1 t^(N-1-alpha)dt=1/(N-alpha). For |xi|>=1 use g in L2 and
|xi|^(-alpha)<=1. Thus (9.1) holds exactly under N>alpha; in dimension
two the denominator is 2-alpha, not 2-2alpha.

The multiplier in (7.3), directly from its Gaussian integral or Bessel
equation and small-argument asymptotics, satisfies

    phi_s''+(1-alpha)phi_s'/t-phi_s=0,
    phi_s(0)=1, lim_(t->0)t^(1-alpha)phi_s'(t)=-1/d_s,
    phi_s,phi_s' decay exponentially at infinity.

For instance (t^s K_s(t))'=-t^s K_(1-s)(t) and
K_nu(t)~2^(nu-1)Gamma(nu)t^(-nu) for nu=s,1-s>0 give the exact
normal constant. Multiplying the ODE by phi_s and integrating by
parts now yields

    int_0^infinity t^(1-alpha)(phi_s'^2+phi_s^2)dt=1/d_s.           (9.2)

For a potential with Fourier transform cut to an annulus
epsilon<|xi|<L, Plancherel, (7.3), and t=y|xi| therefore give its
weighted extension-gradient energy. Letting the cutoffs exhaust all
frequencies results in the exact identity for the actual U of (7.2):

    int_(R^N) int_0^infinity y^(1-alpha)|grad U|^2 dy dx
       =1/[d_s(2pi)^N] int_(R^N)
                             |xi|^(-alpha)|hat g|^2 dxi<infinity. (9.3)

Here is the limiting justification. Each frequency-truncated potential
is L2, so its calculation is legitimate. By (9.1) the corresponding
gradients are Cauchy in the weighted L2 space, since their difference
has the same formula with the difference of cutoff multipliers.
The truncated potentials converge to I_alpha*g in distributions:
near xi=0 local integrability uses N>alpha and bounded hat g; at
infinity a Schwartz test and g in L2 suffice. Their extensions and
gradients likewise converge distributionally on every compact subset
with y>0 to Q_y*g and its derivatives, by (7.3). Thus the weighted
L2 limit is the actual gradient. The isometric energy limit proves
(9.3). The constant c has zero gradient and is added after this
argument. No Fourier L2 norm is assigned to that constant or to the
uncut potential.

Radial integration in (9.3) includes the precise factor

    |S^(N-1)| int_0^infinity r^(N-1)
          int_0^infinity y^(1-alpha)(U_r^2+U_y^2)dy dr.

Since r^(N-1)>=1 for r>=1, it controls int_1^infinity |E_H(r)|dr.
The local a w^2 term is bounded compact, so Phi belongs to
L1((1,infinity),dr). A monotone finite real function in this space
must have limit zero; a nonzero or infinite limit would contradict
absolute integrability. Consequently

    lim_(r->infinity)Phi(r)=0.                          (9.4)

The vanishing of a outside B_R alone would not prove this limit.

## 10. The center, strict dissipation and the N=2 conclusion

For each y>0 smooth radial symmetry gives U_r(0,y)=0. Dominated
continuity of E_H, already established in Section 8, and w(0)=0 give

    Phi(0)=-(d_s/2) int_0^infinity
                                  y^(1-alpha)U_y(0,y)^2dy<=0.     (10.1)

Combining (8.5)–(8.6), (9.4), and (10.1),

    0>=Phi(0)>=Phi(r)>=0,

including both one-sided sphere values. Thus Phi vanishes identically.
Since N-1>0, (8.5) makes U_r(r,y)=0 for every r>0 different from R
and every y>0: its squared integral vanishes and the derivative is
continuous for positive y. Smoothness in the open upper half-space
extends this through R and to the center. Hence U is constant in x
for each y; its Poisson trace makes w constant in x, and w(0)=0
makes w=0. Finally (7.1) gives h=cZ, while h tends to zero and Z
tends to -1. Therefore c=0 and h=0. This proves (1.3) at q0=4.

Every dimension use is explicit. N>alpha pays the Riesz normalization,
tail and low-frequency homogeneous energy. Alpha>1 pays direct C1
potentials, the bounded angular sphere kernel and the local derivative
bootstrap. Alpha<2 pays the horizontal small-y exponent 1-alpha>-1,
and alpha>0 pays the vertical exponent alpha-1>-1. N>=2 supplies
N-1>0; in N=2 this is exactly one. No N-2 division or N>=3-only
Sobolev embedding occurs. The component makes no claim at alpha<=1,
alpha=2, N=1, or for unbounded distributional kernels outside X.

## 11. Exact output to the finite-q consumer and author audit boundary

For each fixed allowed N,alpha,q0>=4, the actual centered p2 base has
rho bounded compact, V in C1, V'(r)<0 for every r>0, and the boundary
asymptotics (2.3). Its coefficient a has finite radial potential L_a.
The operator T0 v=I_alpha*(a v) maps X into X and has no eigenvector
with eigenvalue one. Equations (2.5)–(2.7) give the exact integrability
interface. The finite-q consumer may therefore use a nonzero normalized
radial C0 limit satisfying v=T0 v as a contradiction, including at
q0=4 in N=2. It must separately prove that its actual pair limits
enter this class. This component supplies no assumption or automatic
conclusion of uniform original-state height, C1 convergence, secant
operator convergence, or a common left width.

The input snapshot `anchor-kernels-inputs-before.json` was taken at
2026-09-11T19:09:49.1799279Z before writing this complete component,
after the disclosed prior source/T0 work and selected present reading.
It binds 19 immutable mathematical/admission objects. It does not bind
future live current/index bytes or describe this author as blind.
Present reading included the actual entry's semantic fields, exact
declaration, independent source report and selected verdict metadata,
the finite-q T0, the p2 consumer and source interface, and the q4 N2
T0. The latter and the source interface were delivered in a combined
tool result whose middle was truncated; the visible remainder and the
subsequent targeted read are the present read, with their earlier
complete reading explicitly retained as prior exposure. The pinned DYY
extraction was freshly checked at (2.11), Proposition 2.3 and the
Proposition 4.5 statement/consumer; CGHMV at its exact Poisson/normal
formulas and Hamiltonian derivative/energy/endpoints. Complete admitted
source proofs are reused at their unchanged reviewed interface; a new
whole-PDF audit is not claimed. PDFs were byte-bound, not newly rendered.

The final author checks and actual selected-input/output readback are
adjacent separate artifacts. They are author verification of this
component, not the mandatory fresh independent review of the complete
combined UL proof. No sourcechecker, external-proof tool, official
publisher, canonical record or Lean tool was run for this component.
