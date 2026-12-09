> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Joint left-p2 / large-q uniqueness: complete Stage B author proof
项目内部证明稿。
Status: COMPLETE SOURCE-DEPENDENT INFORMAL AUTHOR ARGUMENT, submitted for a
fresh nonauthor full proof audit. This status is not mathematical acceptance.
The author also prepared this candidate's discovery packet and participated in
its T0 design. The independent source admission is a separate, actual review.
No novelty, publication, parent completion, Stage C, Lean, or formalization is
claimed. The parent remains OPEN.

The immutable declaration is `statement-proposed.md`, SHA256
`D61857A07EA5430EE07F0562EA17045AA1661AE75389B403FB2431DD4AB52066`.
The actual entry is `entry-consumption.json`, SHA256
`A21236A97AF4EB82102132E4C4AFB94C855A6E04B8286D07415112763AD5CF0C`.
The selected source/input identities and actual before/after timing are in
`selectedproof-inputs-v1.json`. Live current/index and the separate UQ
publication are not mathematical inputs.

## 1. Exact assertion and admitted dependencies

Fix an integer N>=2 and a real alpha with 1<alpha<min(2,N). There are numbers

    0<delta0<1-alpha/N,    4<Q0<infinity

depending only on N,alpha, such that for every finite pair

    2-delta0<p<2,    q>Q0,

the original nonnegative ground states exist and any two agree almost
everywhere after one translation. The two distances 2-p and 1/q are
independent. Amplitudes and spatial dilations are not part of the final
equivalence relation.

For clarity the original definitions used throughout are

    I_alpha(x)=A_alpha |x|^(alpha-N),
    A_alpha=Gamma((N-alpha)/2)/(pi^(N/2) 2^alpha Gamma(alpha/2)),
    X(p,q)=L2(R^N;R) intersect Lq(R^N;R),
    A(z)=int |z|^2,    B(z)=int |z|^q,
    D_p(z)=int int I_alpha(x-y)|z(x)|^p|z(y)|^p dx dy,
    C(z)=A(z)/2+B(z)/q,
    E(z)=C(z)-D_p(z)/(2p),
    P(z)=N C(z)-(N+alpha)D_p(z)/(2p).

An original nonnegative ground state is a nonzero u>=0 in X(p,q), satisfying

    u+u^(q-1)=(I_alpha*u^p)u^(p-1) almost everywhere,
    P(u)=0,
    E(u)=inf { E(z): z in X(p,q), z!=0, P(z)=0 }.

The competitors in this infimum are all real functions on their own P=0.
There is no assumed mass, support, regularity, radiality, branch, closeness,
H1 membership, or bound uniform over states.

Write

    beta=(N+alpha)/N,    d=N-alpha,
    sigma=2/beta=2N/(N+alpha),    sigma'=2N/d,
    <x>=(1+|x|^2)^(1/2).

Thus 1<beta<2, 1<sigma<2, sigma and sigma' are conjugate, and d>0.
The following exact dependencies were admitted in the independent report
`../../audits/fractional-left-p2-large-q/source-semantic-admission-v1/`
`source-semantic-admission.md` (paths there are relative to the run).

* GHLM, published JLMS e70115, original definitions (1.4)--(1.9), Theorem
  1.2 and Lemmas 2.1--2.3: existence of an original ground state at each
  finite p>beta, q>2p/beta. The exact original and quotient/source consumer
  is retained; existence of one chosen optimizer is not used to represent
  other states.
* The actual full-P symmetry argument and independent review, using the
  strict product case of Burchard--Hajaiej, math/0506336v2, Theorem 2:
  every nonnegative full-P minimizer is a translate of a radial
  nonincreasing one. Its hypotheses are finite nonzero interaction,
  finite positive-level measures and a strictly decreasing Riesz kernel.
* Fixed HLS, as in Frank--Lieb 1010.5821v3, (1.1)/Theorem 2.1 with
  lambda=d: for densities f,g in L^sigma,

      |int (I_alpha*f)g| <= C_H ||f||_sigma ||g||_sigma.             (1.1)

  In particular I_alpha maps L^sigma into L^sigma'. For nonnegative f
  this mapping also follows directly by duality against compact bounded
  g and monotone truncation; the convolution is finite almost everywhere.
* `attempts/fractional-threshold-design/large-q-original-profile-`
  `applicability.md`, Sections 1--4, is the retained every-state,
  finite-parameter interface for p<2,q>2p. It supplies individual bounded
  continuous positive radial representatives and individual tails.
  Below the quotient and positivity steps are reproduced, and every
  uniform bound used in the joint limit is proved anew. In particular
  no individual constant, gradient theorem or fixed-p cap limit is
  promoted to a uniform assertion.

The complete current source admission and its selected actual receipt are
bound, with the original primary pins and the retained proof/review
interfaces. The earlier T0 ball and surface calculations, including the
independent bounded screen, are design inputs; all their new mathematical
conclusions needed here are proved below. Optional adjacent models,
formal search results, the old cap-kernel problem and UQ are not premises.

We prove the following sequential assertion, which in Section 14 gives
the stated common rectangle: if p_j<2 tends to 2 and q_j tends to infinity,
then no sequence of distinct centered original ground-state pairs at
these same parameters can exist. All constants below may depend on the
fixed N,alpha, or a specified fixed compact interval, but not on j or on
the choice of a ground state after discarding finitely many j.

## 2. Every original state: full-class quotient and positivity

Take p>beta, q>4, p<2. Then 2<p sigma<q. Interpolation and (1.1) show
0<D_p(z)<infinity for every nonzero real z in X(p,q); strict positivity
uses the positive kernel off the product-null diagonal. A(z),B(z),C(z)
are finite and positive. All competitors below are consequently legal.

For the spatial dilation z_t(x)=z(x/t), homogeneity gives

    C(z_t)=t^N C(z),    D_p(z_t)=t^(N+alpha)D_p(z).

The unique positive restoring scale and the restored energy are

    t^alpha=2pN C(z)/((N+alpha)D_p(z)),
    E(z_t)=J(C(z),D_p(z)),
    J(C,D)=alpha/(N+alpha) [2pN/(N+alpha)]^(N/alpha)
             C^((N+alpha)/alpha) D^(-N/alpha).                    (2.1)

For fixed C>0 this is strictly decreasing in D. No stationary equation
is required of z_t. In particular this is a comparison on the original
full real own-P class, without a fixed mass or a fixed distribution.

Define positive exponents

    a=(beta q-2p)/(q-2),    b=2(p-beta)/(q-2).

They satisfy

    a+b=beta,    2a+qb=2p,
    Q(z)=D_p(z)/(A(z)^a B(z)^b).                                 (2.2)

The quotient is invariant under a positive amplitude and a spatial
dilation. Given an original u and any nonzero real z, let

    v(x)=c |z|(x/t),
    c^(q-2)=B(u)A(z)/(A(u)B(z)),
    t^N=A(u)/(c^2 A(z)).                                        (2.3)

Both scalars are positive. Direct substitution gives A(v)=A(u) and
B(v)=B(u). If Q(z)>Q(u), then D_p(v)>D_p(u) at the same C. Formula
(2.1) would produce an own-P competitor with energy below E(u).
Therefore every original u is a global Q maximizer, not just one
constructed by the existence theorem.

For completeness this also pays positivity before division by u.
If u=0 on a bounded measurable E0 of positive finite measure, put
v_h=u+h 1_E0 for h>0. The disjoint supports give exactly

    A(v_h)=A(u)+h^2 |E0|,
    B(v_h)=B(u)+h^q |E0|,
    D_p(v_h)=D_p(u)+2h^p int_E0 (I_alpha*u^p)
                       +h^(2p) D_p(1_E0).                      (2.4)

The cross integral is finite by (1.1), positive by the positive kernel,
and independent of h. The quotient denominator divided by its old
value is 1+O(h^2), by ordinary Taylor expansion at positive A(u),B(u).
Since p<2<q, the positive h^p gain contradicts maximality for small h.
Any positive-measure zero set contains such a bounded E0. Thus u>0
almost everywhere, and the original equation may now be divided by
u^(p-1).

The admitted strict rearrangement consumer centers this very state.
One can see its original-class premise directly from (2.1): replacing
u by an equimeasurable rearrangement cannot increase D_p strictly,
because restoring that competitor would decrease energy. Riesz
rearrangement therefore gives equality at u*. The strict theorem applies
to rho=u^p: rho in L^sigma has finite positive-level measures, and its
interaction is finite and nonzero. It gives one translation, preserved
by the unit equation and the original minimum. We henceforth center u.

Put epsilon=2-p, f(u)=u^epsilon+u^(q-p), and let

    g(v)=(f^(-1)(v))^p,    v>=0,    V=I_alpha*u^p.

The strictly increasing f maps [0,infinity) bijectively to itself.
The divided equation gives u=f^(-1)(V) and rho=u^p=g(V) almost
everywhere. The retained individual profile interface supplies their
positive continuous representatives. Alternatively those representatives
follow from the uniform height argument and elementary convolution
regularity in Section 6 along the sequences used below. No source
uniform estimate is required. Centered u,rho are radial nonincreasing;
so is V, either by layer cake or by monotone truncation and the radial
reflection argument given in Section 4.

Multiplication of the original equation by u is legal: all local
integrals and D_p(u) are finite. Hence

    D_p(u)=A(u)+B(u).

Together with P(u)=0 this implies

    B(u)/A(u)=q(p-beta)/(beta q-2p)=qb/(2a),
    D_p(u)/A(u)=p/a.                                            (2.5)

These are identities of each actual original state.

## 3. Two moving norms and a normalized limit

Let p_j tend to 2 from below, q_j tend to infinity, and select arbitrary
centered original states u_j. Discard finitely many indices so that

    beta<p_*<=p_j<2,    q_j>4,

for a fixed p_*>beta. Let a_j,b_j be (2.2). There are unique positive
c_j,ell_j and a normalized w_j such that

    u_j(x)=c_j w_j(x/ell_j),    int w_j^2=int w_j^q_j=1.

Indeed they are determined by

    c_j^(q_j-2)=B(u_j)/A(u_j)=q_j b_j/(2a_j),
    ell_j^N=A(u_j)/c_j^2.                                      (3.1)

Write rhohat_j=w_j^p_j and S_j=D_p_j(w_j). Quotient invariance and
Section 2 give S_j=Q(u_j), the global maximum with the displayed norms.
Let B_* be the centered ball of volume one and put

    S_*=int (I_alpha*1_B_*)1_B_*>0.

The trial w=1_B_* has both norms exactly one for every q_j,p_j. HLS
and interpolation between the two normalized norms give

    S_*<=S_j<=C_H,    ||rhohat_j||_sigma<=1.                     (3.2)

Here interpolation is applicable because 2<p_j sigma<q_j; its constants
are exactly one even though the powers move.

Radial monotonicity gives, for almost every radius r>0 and t=|B_r|,

    w_j(r)<=min(t^(-1/2),t^(-1/q_j)).                            (3.3)

The radial variable t has Lebesgue measure dt under radial integration.
Helly selection on successive compact annuli and a diagonal subsequence
give w_j(r)->w(r) at all continuity radii of a radial nonincreasing
limit, hence almost everywhere in R^N. The limit is finite away from
the origin, and (3.3) with q_j->infinity gives 0<=w<=1.

Here is a single integrable domination for the moving density powers.
Choose a fixed Q>2sigma and discard indices with q_j<Q. From (3.3),

    rhohat_j(r)^sigma <= t^(-2sigma/Q),       0<t<=1,
    rhohat_j(r)^sigma <= t^(-p_*sigma/2),     t>=1.               (3.4)

The first exponent is less than one, and the second exceeds one because
p_*>beta. The same majorant applies to the a.e. limit. Consequently

    rhohat_j -> rho=w^2 strongly in L^sigma,
    S_j -> D(rho):=int (I_alpha*rho)rho.                         (3.5)

Continuity of the pairing follows from (1.1), by expanding the difference
into two bilinear terms. Fatou applied to w_j^2 gives

    M:=int rho<=1.

The lower bound S_*<=D(rho) makes M positive. Thus rho is a nonzero
radial nonincreasing capped density, 0<=rho<=1, in L1 intersect Linfinity.
No convergence of a moving q_j-power integral has been assumed.

## 4. Radial capped-density rigidity by cumulative mass

We prove the precise elementary comparison used for (3.5). Suppose
0<=rho<=1 is radial nonincreasing and has finite mass M>0. Let b=1_B_R
where |B_R|=M. Define

    H(r)=int_B_r (b-rho),    phi=I_alpha*(b+rho).

For r<=R the cap gives H(r)>=0; for r>=R this follows from the equal
total masses. Moreover H is continuous and locally absolutely continuous,
H(0)=0, H(r)->0 at infinity, and 0<=H<=M.

The potential of any bounded integrable radial nonincreasing density is
bounded, continuous, radial nonincreasing and tends to zero. Boundedness
uses the integrable local kernel and the L1 far part. Continuity follows
by deleting a small local kernel ball uniformly, followed by translation
continuity of the remaining convolution. For decay, at |x|=r use the
three sets |y|<r/2, |x-y|<r/2, and their complement. On the first and
third sets the kernel is at most Cr^(-d). On the second, radial order
gives rho(y)<=C r^(-N)||rho||1, and its kernel integral is C r^alpha.
This gives O(r^(-d)).

The strict decrease needed here is supplied by the ball summand. To
verify it without a differentiability assumption, take x_i=r_i e,
0<=r_1<r_2, c=(r_1+r_2)/2>0, and reflect y across y.e=c to Sy.
For H_c={y:y.e<c}, pairing the two halves of the finite convolution
gives, for a radial nonincreasing integrable density f,

    (I_alpha*f)(x_1)-(I_alpha*f)(x_2)
     =int_H_c [I_alpha(x_1-y)-I_alpha(x_2-y)] [f(y)-f(Sy)]dy.     (4.1)

The first bracket is strictly positive off the reflecting plane, and
|Sy|>|y| there, so the second is nonnegative. Both sides are legal by
boundedness and L1 of f. For f=b the second bracket is nonzero on a
set of positive measure: its integral over H_c equals
2 int_{0<y.e<c} b(y)dy>0. Thus I_alpha*b is strictly decreasing at every
pair of distinct radii. The rho summand is nonincreasing by the same
identity. It follows that phi is strictly decreasing and continuous.

The interaction difference is

    D(b)-D(rho)=int phi(x)(b-rho)(x)dx
              =int_0^infinity phi(r)dH(r)
              =-int_0^infinity H(r)dphi(r)>=0.                  (4.2)

This Stieltjes calculation is fully integrable: the first integral is
absolutely bounded by int phi(b+rho)<infinity. On a compact radial
interval integration by parts applies to continuous phi of bounded
variation and the absolutely continuous H. At zero the boundary term
vanishes since H(0)=0 and phi is bounded; at infinity it vanishes since
H is bounded and phi tends to zero. The positive measure -dphi has finite
total mass and H is bounded, so passing to the endpoints is legitimate.

If H is nonzero, its continuity makes it positive on a compact interval
of positive length. Strict decrease of phi gives positive -dphi mass
on that interval, so the last integral is strictly positive. Equality
therefore forces H=0 for all radii, and hence rho=b almost everywhere.
Scaling the volume-one ball gives

    D(rho)<=S_* M^beta,                                        (4.3)

with equality only for the centered ball density of mass M.

Apply this to the limit of Section 3. The inequalities

    S_*<=D(rho)<=S_* M^beta<=S_*

force M=1, rho=1_B_* and S_j->S_*. Scheffe's argument (a.e. convergence
of nonnegative functions and convergence of their integrals) now gives
w_j^2->1_B_* in L1. Since |s-t|^2<=|s^2-t^2| for s,t>=0,

    w_j ->1_B_* in L2,    w_j^p_j ->1_B_* in L^sigma.            (4.4)

Every selected subsequence has this same limiting profile. In particular
these conclusions hold after extraction for every original-state sequence,
not only for states constructed by the source existence proof.

## 5. Both physical scales and the common physical ball

Combining (2.5) with u_j=c_j w_j(. /ell_j) gives the exact identity

    c_j^(2p_j-2) ell_j^alpha S_j=p_j/a_j,
    ell_j^alpha=p_j/[a_j S_j c_j^(2p_j-2)].                     (5.1)

As j tends to infinity,

    a_j->beta,    b_j->0,    q_j b_j->2(2-beta),
    c_j^(q_j-2)->(2-beta)/beta>0.

Taking logarithms in (3.1) shows c_j->1. In particular b_j->0 does not
permit discarding q_j b_j, and the positive limit of c_j^(q_j-2) is
not asserted to be the limit of c_j itself. From (5.1),

    ell_j ->ell_*>0,    ell_*^alpha=2/(beta S_*).                (5.2)

Let B_0=ell_* B_* have radius R_0, and set rho_0=1_B_0. Equations
(4.4)--(5.2) imply

    u_j ->1_B_0 in L2,
    rho_j:=u_j^p_j ->rho_0 in L^sigma.                          (5.3)

For example, subtract c_j^p_j 1_(ell_j B_*) from rho_j: its L^sigma
norm is c_j^p_j ell_j^(N/sigma)||w_j^p_j-1_B_*||_sigma, tending to
zero. The remaining two indicators converge in L^sigma because their
radii converge and their symmetric-difference volumes tend to zero.
The L2 assertion is identical. This explicitly returns to the original
unit equation rather than changing its coefficients.

By homogeneity and (5.2), the physical limiting interaction satisfies

    D(rho_0)=S_* ell_*^(N+alpha)=(2/beta)|B_0|.                  (5.4)

No limit of int u_j^q_j is used in this conclusion. Write

    W=I_alpha*rho_0.

Its precise boundary value, radius and derivative are calculated in
Section 8. The calculation will give W(R_0)=1 and W'(R_0)<0.

## 6. Uniform height and ordinary C1 convergence before tail estimates

The L^sigma convergence in (5.3) and (1.1) give uniform bounds for
||rho_j||_sigma and ||V_j||_sigma', where V_j=I_alpha*rho_j. Let

    k_j=p_j/(q_j-p_j)->0,    K_j=p_j/(2-p_j)->infinity.

The positive-root identity V_j=u_j^(2-p_j)+u_j^(q_j-p_j) yields

    rho_j<=V_j^k_j,    rho_j<=V_j^K_j.                          (6.1)

Only the first inequality is used for height. It implies, with the
moving exponent T_j=sigma'/k_j,

    ||rho_j||_T_j<=||V_j||_sigma'^k_j<=C,

uniformly for large j, and T_j->infinity. Choose any fixed t>max(sigma,
N/alpha). Interpolation between sigma and T_j, once T_j>t, gives a
uniform ||rho_j||_t. Near the kernel origin, I_alpha 1_B_1 lies in
L^t' because d t'<N. At infinity I_alpha 1_(R^N\B_1) lies in
L^sigma' because d sigma'=2N>N. Holder on these two pieces therefore
gives

    ||V_j||_infinity<=C.                                      (6.2)

This bound is obtained before any uniform L1 mass, common support,
potential derivative, or weighted tail is used. The first inequality
of (6.1) then gives

    ||rho_j||_infinity<=max(1,C^k_j)<=C_0.                      (6.3)

In particular limsup ||u_j||_infinity<=1, although that observation
alone would not give compactness or uniqueness.

Here are details ensuring ordinary C1, with uniform convergence. For
any density f in L^sigma intersect Linfinity, choose smooth compact
approximants f_n converging in L^sigma with uniformly bounded Linfinity
norm. Such approximants come from truncation followed by mollification.
For z near zero,

    int_|z|<eta I_alpha(z) dz = C eta^alpha,
    int_|z|<eta |grad I_alpha(z)| dz = C eta^(alpha-1).          (6.4)

Both go to zero because alpha>1. Outside that small ball both the
kernel and its gradient lie in L^sigma'; their tails are integrable
in that norm because d sigma'=2N and (d+1)sigma'>N. Thus potentials
and candidate gradients of f_n are uniformly Cauchy by first deleting
the eta-ball, applying Holder to f_n-f_m, then sending eta to zero.
For smooth compact f_n, differentiation of the convolution agrees
with convolution against grad I_alpha: integration by parts on a
punctured kernel domain has inner error O(eta^alpha), tending to zero.
Here the constant value f_n(x) cancels against the integral of the
normal on the small sphere; its smooth remainder is O(eta), which
gives the stated error after multiplying the kernel and surface area.
Passing the line-segment fundamental theorem through the uniform
limits proves ordinary C1 for I_alpha*f and the identity

    grad(I_alpha*f)=(grad I_alpha)*f.                          (6.5)

The convolution on the right is absolutely convergent and continuous,
by the same two-piece argument. This is not a differentiation of a
singular kernel without a domination estimate.

Apply (6.4)--(6.5) to f=rho_j-rho_0, using its uniform Linfinity bound
and strong L^sigma convergence. For each eta>0 the far piece tends to
zero uniformly in x; the near pieces are bounded by C eta^alpha and
C eta^(alpha-1) independently of j. Hence

    ||V_j-W||_infinity+||grad V_j-grad W||_infinity ->0.         (6.6)

The restriction alpha>1 is used here and later for the surface
singularity. No global C1 regularity of a limiting density is asserted.

## 7. Uniform full-space tails and the space used for actual pairs

Radial nonincrease and the L^sigma' potential bound imply

    V_j(r)<=C r^(-N/sigma')=C r^(-d/2).                         (7.1)

This follows by integrating V_j(r)^sigma' over B_r. Thus there is a
fixed R_1 such that V_j(r)<=1/2 for r>=R_1. Fix any large M>0. For
large j, K_j>=2M/d. The second inequality in (6.1), together with
(7.1), gives on this exterior region

    rho_j(r)<=V_j(r)^K_j
       <=(1/2)^(K_j-2M/d) C^(2M/d) r^(-M)
       <=C_M r^(-M).                                         (7.2)

Inside the fixed ball (6.3) applies. In particular for every fixed M,
after discarding finitely many j,

    rho_j(x)<=C_M <x>^(-M).                                  (7.3)

These are the actual positive full-support finite-parameter densities;
no exterior zero condition has been imposed. For M>N, (7.3) gives
uniform L1 tails. Strong L^sigma convergence on bounded balls and
these tails imply rho_j->rho_0 strongly in L1 as well.

We record a weighted convolution estimate used several times. If
gamma>N, then

    I_alpha*(<.>^(-gamma))(x)<=C_gamma <x>^(-d).                (7.4)

For r=|x|>=2, split into |y|<r/2; |x-y|<r/2; and the complement of
these two sets. The first and third pieces are at most C r^(-d)
times the finite mass of <y>^(-gamma). In the second, |y|>=r/2, so
its contribution is at most C r^(-gamma) int_|z|<r/2 |z|^(-d)dz
=C r^(alpha-gamma)<=C r^(-d). For bounded x the local kernel is
integrable and the exterior weight supplies convergence. This proves
(7.4) with a constant independent of the source bounded by that weight.
Also I_alpha*1_B_R belongs to the same weighted class for every fixed R.

Taking M>N in (7.3)--(7.4) shows

    V_j(x)<=C <x>^(-d).                                      (7.5)

Define the radial Banach space

    X_d={h in C_rad(R^N): ||h||_X:=sup_x <x>^d |h(x)|<infinity}.

It is complete: multiplication by the positive continuous weight
identifies it isometrically with the closed radial subspace of C_b.
The actual V_j lie in X_d by (7.5). This membership is established
before taking or normalizing a difference of two actual potentials.
The weighted functions need not tend to zero at infinity; their far
coefficients are retained in this space.

## 8. Exact ball geometry, boundary level, and surface multiplier

For R>0 define

    W_R=I_alpha*1_B_R,
    S_R(x)=int_(partial B_R) I_alpha(x-y) dS_y.

The surface integral is finite and continuous, including when x is on
the sphere. We give a uniform version that will also be used in Section
11. If t belongs to a compact positive interval [a,b], then for small
eta and all x,

    area(partial B_t intersect B_eta(x))<=C eta^(N-1).           (8.1)

Indeed, when the intersection is nonempty, choose a point y0 in it;
the intersection is contained in a spherical cap of Euclidean radius
2eta about y0. For eta<a/4 its angular radius is at most C eta/t;
the polar area formula, using sin(theta)<=theta, gives (8.1).
The empty case is trivial. Splitting the cap into the annuli
2^(-n-1)eta<=|x-y|<2^(-n)eta and summing their bounds gives

    int_(partial B_t intersect B_eta(x)) |x-y|^(-d) dS_y
       <=C eta^(N-1-d)=C eta^(alpha-1),                         (8.2)

uniformly in t,x. The geometric series converges precisely since
alpha>1. Replacing the kernel near zero by a bounded continuous
truncation, and parametrizing y=t omega, gives joint continuity in
(x,t) on compact sets for the truncated surface potentials. Estimate
(8.2) makes the truncation error uniformly small. Thus S_t(x) is
jointly continuous locally in (x,t), with local uniform bounds.

Polar integration, including exactly the surface measure at radius t,
gives

    W_(R+h)(x)-W_R(x)=int_R^(R+h) S_t(x)dt.

Local uniform continuity just proved allows differentiation at fixed x:
partial_R W_R(x)=S_R(x), locally uniformly in x. Section 6 supplies
ordinary C1 in x for W_R. Homogeneity gives W_R(R e)=c_B R^alpha,
so differentiating this simultaneous radial and shape change gives

    W_R'(R)+S_R(R)=alpha c_B R^(alpha-1).                       (8.3)

Explicitly, split W_(R+h)((R+h)e)-W_R(R e) into the shape difference
at the fixed point (R+h)e and the spatial difference of W_R. The
first divided by h tends to S_R(R e) by the joint continuity just
proved; the second tends to W_R'(R) by ordinary C1. This pays the
chain rule without a regularity assertion about the density jump.

We next establish W_(R_0)(R_0)=1 without an assumption on a moving
Lq norm. Let D_R=D(1_B_R). Then D_R is a constant times R^(N+alpha).
For positive h the bilinear identity is

    D_(R+h)-D_R=int_(B_(R+h)\B_R) [W_(R+h)+W_R].

For negative h the same identity holds with the signed shell. The
potentials W_(R+h) converge locally uniformly to W_R, either from
the polar formula above or from the volume-kernel estimate (6.4).
Their radial continuity then gives

    D_R'=2 |partial B_R| W_R(R)=2N |B_R| W_R(R)/R.

Comparing with the homogeneity derivative yields

    W_R(R)=(N+alpha)D_R/(2N |B_R|)=beta D_R/(2|B_R|).            (8.4)

Together with (5.4), this proves W(R_0)=1. The reflection proof (4.1)
shows W_R strictly decreases at every pair of distinct radii. Thus
W(r)>1 for r<R_0, W(r)<1 for r>R_0, and R_0 is the only crossing.

For the exact constants, at x=R e write z=x-y. The ball condition
|R e-z|<R is equivalent to e.omega>0 and 0<|z|<2R(e.omega).
Polar integration gives

    c_B=A_alpha (2^alpha/alpha)
           pi^((N-1)/2) Gamma((alpha+1)/2)/Gamma((N+alpha)/2)
       =Gamma((N-alpha)/2) Gamma((alpha+1)/2)
          /[alpha sqrt(pi) Gamma(alpha/2) Gamma((N+alpha)/2)].    (8.5)

Here the angular integral is
|S^(N-2)| int_0^(pi/2) cos(theta)^alpha sin(theta)^(N-2)dtheta;
substituting sin(theta)^2 gives one half of the beta integral. Its
arguments (N-1)/2 and (alpha+1)/2 are positive, including N=2.

On the sphere, |R e-R omega|=2R sin(theta/2). Hence

    S_R(R)=c_S R^(alpha-1),
    c_S=A_alpha 2^(alpha-1) pi^((N-1)/2)
                         Gamma((alpha-1)/2)/Gamma((N+alpha-2)/2).
                                                                    (8.6)

To verify the factors, its angular integral before multiplying by
A_alpha R^(alpha-1) is

    |S^(N-2)| 2^(-d)
       int_0^pi sin(theta/2)^(-d) sin(theta)^(N-2)dtheta
     =|S^(N-2)| 2^(alpha-2)
       B((alpha-1)/2,(N-1)/2).

This gives exactly (8.6), since |S^(N-2)|=2pi^((N-1)/2)/
Gamma((N-1)/2). In particular the integrability condition at theta=0
is alpha>1, the same as (8.2).

Gamma(z+1)=z Gamma(z) now gives

    c_S/(alpha c_B)=(N+alpha-2)/(2(alpha-1)),
    W_R'(R)=-alpha c_B R^(alpha-1)(N-alpha)/(2(alpha-1)).         (8.7)

By (8.4)--(8.5) the actual physical radius, slope and multiplier are

    R_0=c_B^(-1/alpha),
    W'(R_0)=-alpha(N-alpha)/(2(alpha-1)R_0)<0,
    kappa=S_(R_0)(R_0)/|W'(R_0)|
          =(N+alpha-2)/(N-alpha)>1.                            (8.8)

The last strict inequality is equivalent to alpha>1. Neither an
unspecified normalization of the Riesz kernel nor an extra radial
Jacobian has been absorbed into kappa.

## 9. Scalar transition and its exterior derivative, at independent rates

For the parameters p_j,q_j write epsilon_j=2-p_j and

    f_j(u)=u^epsilon_j+u^(q_j-p_j),
    g_j(v)=(f_j^(-1)(v))^p_j.

For v>0 put u=f_j^(-1)(v). Differentiating the scalar inverse gives

    g_j'(v)=p_j u^p_j/
              [epsilon_j u^epsilon_j+(q_j-p_j)u^(q_j-p_j)]
            =p_j u^(2p_j-2)/
              [epsilon_j+(q_j-p_j)u^(q_j-2)].                  (9.1)

For v<=1, u^epsilon_j<=v, whence u<=v^(1/epsilon_j). Since K_j>1,

    0<=g_j(v)<=v^K_j,
    0<=g_j'(v)<=K_j v^(K_j-1),    K_j=p_j/epsilon_j.            (9.2)

The derivative extends continuously by zero at v=0. The factor K_j
is retained. In particular g_j and g_j' tend uniformly to zero on
each fixed [0,1-eta], eta>0.

On any fixed interval 1+eta<=v<=M, M>1+eta, the other inequality in
f_j gives

    u<=M^(1/(q_j-p_j)),
    u^epsilon_j<=max(1,M^(epsilon_j/(q_j-p_j)))=1+o(1).

The last error tends to zero with no relation between the two parameter
rates. Therefore u^(q_j-p_j)=v-u^epsilon_j>=eta/2 for large j, and

    (eta/2)^(1/(q_j-p_j))<=u<=M^(1/(q_j-p_j)).

Both endpoints tend to one. It follows that, uniformly on this interval,

    g_j(v)->1,
    0<=g_j'(v)<=C/[(q_j-p_j)eta]->0.                            (9.3)

Also on every fixed bounded positive v-interval the values g_j(v)
are bounded uniformly, because g_j(v)<=max(1,M^k_j).

Consequently for fixed 0<L<1<U<infinity, the positive scalar measures
g_j'(v)dv on [L,U] have total mass g_j(U)-g_j(L)->1 and converge weakly
to the unit atom at 1. More explicitly, outside (1-eta,1+eta) their
mass tends to zero by (9.2)--(9.3), and their total mass has the stated
limit. This proves the assertion by uniform continuity of a test
function. It makes no claim about the value g_j(1); that value need
not have a parameter-independent limit.

We will need more than small mass on compact intervals. Suppose

    0<v<=min(1/2,C<x>^(-d)).

Fix any L_0>0. For large j, K_j/2-1>=L_0/d. By (9.2),

    g_j'(v)<=K_j v^(K_j-1)
       <=K_j 2^(-K_j/2) v^(L_0/d)
       <=eta_j <x>^(-L_0),
    eta_j=K_j 2^(-K_j/2) C^(L_0/d)->0.                        (9.4)

This estimates the actual far derivative and keeps the inverse factor
1/(2-p_j). It will control the full weighted-space remainder.

## 10. Actual pairs, a decreasing annulus, and radial derivative measures

Suppose, toward the sequential contradiction, that at every j there
are two original nonnegative ground states not related by a translation.
Center them using Section 2 and denote them u_j^0,u_j^1. Apply Sections
3--7 to the first sequence and then to the second on a subsequence.
Both have the same limits c=1, ell=ell_*, rho_0 and W. Thus, simultaneously,

    V_j^i=I_alpha*(u_j^i)^p_j ->W in C_b^1,    i=0,1,
    V_j^i(x)<=C<x>^(-d),
    V_j^i(x)<=1/2 for |x|>=R_1.                               (10.1)

Increase R_1 if necessary. These bounds hold for all convex segments

    v_j^theta=(1-theta)V_j^0+theta V_j^1,    0<=theta<=1.

All potentials are positive. Their difference is nonzero; otherwise
the strictly increasing inverse f_j^(-1) would give the same centered
state. Section 7 already gives finite membership in X_d, so define

    h_j=(V_j^1-V_j^0)/||V_j^1-V_j^0||_X,
    A_j(r)=int_0^1 g_j'(v_j^theta(r))dtheta.                   (10.2)

Then h_j is radial continuous, ||h_j||_X=1, and scalar integration of
the derivative gives the exact equation

    h_j=I_alpha*(A_j h_j).                                    (10.3)

For each finite j its source is exactly
[(u_j^1)^p_j-(u_j^0)^p_j]/||V_j^1-V_j^0||_X. Its absolute value is
bounded by the sum of the two densities divided by this positive
constant. It is integrable, bounded, and has an absolutely convergent
Riesz potential. Thus (10.3) is a pointwise identity of the actual
states, not a formal Jacobi equation on an assumed function space.

By (8.8), choose a small tau>0 with

    a_0=R_0-tau>0,    b_0=R_0+tau,
    W'(r)<=-2c_0<0 on J=[a_0,b_0],
    W(a_0)>1,    0<W(b_0)<1.

The C1 convergence in (10.1) ensures, uniformly in theta for large j,

    (v_j^theta)'<=-c_0 on J.                                  (10.4)

The segment endpoints are uniformly separated from 1 and remain in
a fixed positive bounded interval. Denote the decreasing inverse of
v_j^theta on its J-image by r_j^theta(z). For every continuous scalar
psi on J, change of variables in this actual C1 diffeomorphism gives

    int_J psi(r)g_j'(v_j^theta(r))dr
      =int_(v_j^theta(b_0))^(v_j^theta(a_0))
          psi(r_j^theta(z))
          /|(v_j^theta)'(r_j^theta(z))| g_j'(z)dz.              (10.5)

There is only the inverse-slope Jacobian in this formula. The measure
here is the radial measure dr, not volume measure.

The integrals in (10.5) have uniformly bounded mass: by (10.4) and the
bounded scalar values in Section 9, their mass is at most

    c_0^(-1)[g_j(v_j^theta(a_0))-g_j(v_j^theta(b_0))]<=C.

In fact the bracket tends to one uniformly in theta, by (9.2)--(9.3)
and the endpoint separation. All the z-ranges contain a fixed
neighborhood of 1 and lie in a fixed compact subset of (0,infinity).
Their scalar mass away from that neighborhood tends to zero uniformly
by (9.2)--(9.3).

Near z=1 the factors in (10.5) approach
psi(R_0)/|W'(R_0)| uniformly in the following precise order. The mean
value inequality (10.4), the uniform convergence v_j^theta->W and
W(R_0)=1 imply

    |r_j^theta(z)-R_0|<=C(|z-1|+||v_j^theta-W||_infinity).

Then uniform continuity of psi and W', together with the uniform
derivative convergence, gives the stated limit by first restricting
|z-1|<eta, then sending j to infinity and eta to zero. The reciprocal
slopes stay bounded by 1/c_0. Splitting (10.5) into this neighborhood
and its complement proves, uniformly in theta,

    int_J psi(r)g_j'(v_j^theta(r))dr
        ->psi(R_0)/|W'(R_0)|.

Nonnegativity permits Tonelli over theta. Therefore the positive finite
measures

    mu_j=A_j(r)dr on J

obey

    sup_j mu_j(J)<infinity,
    mu_j weakly -> |W'(R_0)|^(-1) delta_(R_0).                  (10.6)

This result is proved for every segment of the actual pair, including
its inverse slope. A formal Heaviside derivative alone would not pay
this step.

## 11. Surface potentials are compact in the global weighted space

Use S_t from Section 8 for t in J, with its surface measure including
the factor t^(N-1). Formula (8.2) proves local uniform continuity of
t->S_t. We strengthen it to continuity as a map J->X_d.

For r=|x|>2b_0, the mean value estimate for |e-z|^(-d) on |z|<=1/2
gives uniformly in the direction e=x/r and in t in J,

    r^d S_t(r e)=A_alpha |partial B_t|+O(1/r).                 (11.1)

Indeed | |e-y/r|^(-d)-1 |<=C|y|/r on the sphere; its area and radius
are uniformly bounded. Multiplication by <r>^d/r^d=1+O(r^(-2))
preserves the same uniform expansion. This proves S_t in X_d, with a
uniform X_d bound, and explicitly retains its generally nonzero far
coefficient A_alpha |partial B_t|.

If t_n->t, on |x|<=R local uniform continuity gives S_(t_n)->S_t
uniformly and hence in the weighted norm restricted to that ball.
On |x|>R, (11.1) bounds the weighted difference by

    A_alpha | |partial B_(t_n)|-|partial B_t| | + C/R.

Send n to infinity, then R to infinity. This proves ||S_(t_n)-S_t||_X
->0. Thus the image {S_t:t in J} is a compact subset of X_d.

The following elementary finite-net consequence is needed for signed
pair measures. If nu_j are finite signed measures on J with uniformly
bounded total variation, then

    T_j=int_J S_t dnu_j(t)

form a relatively compact family in X_d. These integrals exist in the
Banach space: the continuous, bounded map t->S_t is uniformly
approximable by finite-valued Borel simple maps, and the integrals of
those maps are Cauchy by the total variation bound. For any epsilon>0,
choose a finite epsilon-net S_(t_1),...,S_(t_m) of the surface image
and partition J measurably into sets E_l on which
||S_t-S_(t_l)||_X<=epsilon. Then

    ||T_j-sum_l nu_j(E_l) S_(t_l)||_X
        <=epsilon |nu_j|(J).

Each real coefficient nu_j(E_l) lies in a fixed bounded interval.
The resulting finite-dimensional box of sums is compact. This proves
total boundedness of the T_j, and completeness of X_d proves their
relative compactness. Positivity of nu_j is neither assumed nor used.

For the actual radial source in (10.3), polar integration gives exactly

    I_alpha*(1_(|y| in J) A_j h_j)(x)
       =int_J S_t(x) A_j(t)h_j(t)dt.                           (11.2)

There is no additional t^(N-1) in (11.2): it is already in dS_y in
S_t. Absolute convergence follows from the uniform bound on S_t,
mu_j(J), and |h_j(t)|<=<t>^(-d). Evaluation at a fixed x is a
continuous linear functional on X_d, so the Banach integral agrees
with the pointwise polar formula. The signed measures

    dnu_j(t)=h_j(t)dmu_j(t)

have uniformly bounded total variation. The annular pieces in (11.2)
are therefore relatively compact in the full X_d norm, without first
assuming any convergence of h_j on the annulus.

## 12. The small compact and far operator pieces

Choose a fixed R_2>max(R_1,b_0+1). On the compact radial set
[0,R_2]\J, strict radial order and (8.4) imply that W is separated
from 1: it is at least W(a_0)>1 for r<=a_0 and at most W(b_0)<1
for r>=b_0. Uniform convergence of the segments and the scalar
estimates (9.2)--(9.3) give

    sup_([0,R_2]\J) A_j ->0.                                 (12.1)

The endpoints of J have Lebesgue measure zero and may be assigned to
either piece. The upper potential ranges here are bounded by (6.2);
below 1 the bound (9.2) includes v=0. Thus no omitted origin or small
potential interval remains in (12.1).

Since |h_j|<=1, the absolute value of the compact-complement source is
bounded by the quantity in (12.1) times 1_B_R_2. From (7.4) and the
compact-source version following it,

    ||I_alpha*(1_(|y|<=R_2, |y| notin J) A_j h_j)||_X ->0.      (12.2)

On |y|>R_2 every segment satisfies
v_j^theta(y)<=min(1/2,C<y>^(-d)) by (10.1). Choose a fixed L_0>N.
Estimate (9.4) holds uniformly in theta and hence gives

    A_j(y)<=eta_j<y>^(-L_0),    eta_j->0.

Using |h_j(y)|<=<y>^(-d), the far source is bounded by
eta_j<y>^(-(L_0+d)). Because L_0+d>N, (7.4) proves

    ||I_alpha*(1_(|y|>R_2) A_j h_j)||_X<=C eta_j->0.             (12.3)

This estimate is global in x, including arbitrarily distant observation
points. It retains the density-derivative factor K_j in eta_j; it is
not an appeal to fixed-parameter decay. It also shows why compact
local convergence alone would be inadequate for this norm.

Combining (10.3), (11.2), (12.2), and (12.3) yields

    h_j=int_J S_t h_j(t)dmu_j(t)+o_(X_d)(1).                   (12.4)

The right annular family is relatively compact by Section 11. Passing
to a subsequence gives

    h_j->h strongly in X_d,    ||h||_X=1.                     (12.5)

In particular the norm-one normalization survives; neither local
compactness nor a presumed vanishing weighted far coefficient was
substituted for (12.5).

## 13. Limit of actual pair images and exclusion by the exact multiplier

We now pass (12.4) to the limit. The difference produced by replacing
h_j(t) with h(t) inside its integral is bounded in X_d by

    sup_(t in J)|h_j(t)-h(t)| sup_(t in J)||S_t||_X mu_j(J),

which tends to zero by (12.5) and (10.6). The fixed Banach-valued map
t->S_t h(t) is continuous on J. Equation (10.6) therefore implies

    int_J S_t h(t)dmu_j(t)
      -> S_(R_0) h(R_0)/|W'(R_0)| strongly in X_d.              (13.1)

To see this directly rather than presuming a vector-valued weak
convergence theorem, subtract S_(R_0)h(R_0) in the integral. On a
small neighborhood of R_0 its X_d norm is uniformly small by
continuity and the mass is bounded. Outside that neighborhood the
mass tends to zero by (10.6), and the integrand is bounded. The
remaining constant multiple converges by the total-mass limit.
This proves (13.1).

Taking limits in (12.4) gives the exact radial rank-one equation

    h(x)=h(R_0) S_(R_0)(x)/|W'(R_0)|.                         (13.2)

Evaluating at the sphere and using (8.8) gives

    h(R_0)=kappa h(R_0),    kappa=(N+alpha-2)/(N-alpha)>1.

Thus h(R_0)=0, and (13.2) gives h=0 on all of R^N. This contradicts
||h||_X=1. The hypothetical sequence of distinct actual centered
pairs cannot exist.

The argument has used compactness of the images of the actual pair
measures, whose signs were retained. It has not asserted operator-norm
convergence on arbitrary bounded continuous test functions, physical
L2 membership of a potential, a spectral theorem, a formal Dirichlet
boundary condition, or an implicit-function uniqueness statement for
only a chosen branch. These distinctions identify the proved consumer:
every original state and every original pair entering the corner.

## 14. One common independent-rate rectangle and original conclusion

If the stated uniqueness rectangle failed for the fixed N,alpha, then
for each j one could choose

    delta_j=min((1-alpha/N)/2,1/j),
    Q_j=max(5,j),

and a finite pair 2-delta_j<p_j<2, q_j>Q_j possessing two original
nonnegative ground states not related by a translation. Centering
would give exactly the sequence contradicted in Sections 10--13.
Therefore at least one rectangle exists. Shrinking its left width
if necessary gives the required strict delta0<1-alpha/N; increasing
its lower q threshold gives Q0>4. Shrinking/increasing preserves
uniqueness. This argument imposes no relation between the rates and
does not rely on joining nonexplicit older neighborhoods.

Throughout that rectangle p>beta and q>4>2p/beta. The admitted GHLM
existence theorem applies at each finite tuple and supplies an original
ground state in the exact full-real own-P sense. The uniqueness just
proved concerns every such state. If two uncentered states are
u(x)=w_0(x-a) and v(x)=w_1(x-b), the centered result gives w_0=w_1
almost everywhere, and hence u(x)=v(x+b-a) almost everywhere. This
is one translation. The intermediate normalizations did not add any
amplitude or dilation equivalence to this conclusion.

This completes the source-dependent informal author proof of precisely
the frozen partial declaration. It is now ready for an independent
complete mathematical audit. It supplies no conclusion at alpha<=1,
at p=2, at q=infinity as an original finite-parameter equation, in the
general fixed-p cap problem, or about the whole parent conjecture.
