> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# UQ4: the original-state q-four corner from both sides

CANDIDATE_COMPLETE_PROOF — author component awaiting independent review.
项目内部证明稿。
component of the admitted uniform-q macro, not a new macro or an acceptance
record. The author has retained source/design context, authored the macro's
discovery packet and the distinct joint-critical component, and read the
root's two corner prototypes. This is not an independent review of any of
those materials. The new proof below does not consume its simultaneously
reviewed joint-critical component.

Write RUN for `原记录 R-20260910-tfc-newton-boundary`
and UQ for `RUN/attempts/fractional-p2-right-uniform-q`. The operative declaration
is `UQ/statement-proposed.md`, SHA256
`573561782FEE48CEFF16F0002F008C72CDF63D75F47F39F9BEC3D23D1ED35C14`.
Actual source admission and the root's `entry-consumption.json` authorize this
Stage B test, not its conclusions. In particular, the excluded assertion that
pressure alone covers a fixed two-sided q-four neighborhood is not used.

## 1. Exact component assertion and paid interfaces

Fix an integer N >= 3 and 0 < alpha < 2. There is an h > 0, depending only
on this fixed pair, such that every parameter pair

    p = 2 + delta,  delta > 0,
    q = 4 + e,     delta + |e| < h,     e < 2 delta                 (1.1)

has original nonnegative ground states, and any two such states agree almost
everywhere after one translation. Equivalently, this gives eventual uniqueness
along every sequence delta_j -> 0+, e_j -> 0, e_j < 2 delta_j, with no lower
bound on e_j/delta_j and no relation between their negative-side rates. The
width can be chosen to make all parameters strictly originally admissible.
The same argument also permits e = 2 delta, though that boundary is not needed.

An original state has exactly the definition in the operative declaration:
the Gamma-normalized Riesz kernel, unit coefficients, nonzero nonnegative
L2 intersect Lq root, its own P = 0, and minimal E against **all real** nonzero
L2 intersect Lq competitors on their own P = 0. No H1, common mass, selected
branch, support, height, symmetry, slope or closeness hypothesis is added.
All integrals in this proof are whole-space Lebesgue integrals, except for
the explicitly specified unit-ball operator. Put

    I_alpha(x) = Gamma((N-alpha)/2)
                 /[pi^(N/2) 2^alpha Gamma(alpha/2)] |x|^(alpha-N),
    s = 2N/(N+alpha),  s' = 2N/(N-alpha),  S = (N+alpha)/N.

The following existing interfaces are consumed at their exact reviewed scopes.
Their exact files and actual reviews are bound in `input-map.json`.

* GHLM Theorems 1.2/1.3 supply original existence and individual bounded,
  compactly supported radial profiles for the present admissible p > 2
  parameters. The separate reviewed U-SYMMETRY argument pays symmetry of
  **every** original state; existence of one radial state is not substituted
  for this assertion. Centering henceforth means its symmetry center.
* J-STRICT, on the same full-real own-P ground-state class, supplies the
  positive inner trace lambda and its exact law
  `lambda^(q-2) = q(p-2)/[2(q-p)]`. It is used at varying q, within its actual
  statement, not as an inference from its q = 4 specialization.
* The accepted exact-q4 proof `RUN/attempts/fractional-p2-right-q4/proof-v1.md`,
  SHA256 `B601A9DC9EB07CE7FD5BEEC657D3F5CF0A57ADEAC11B2658201EBEC851EB2DAF`,
  with its actual full nonauthor PASS, provides the p = 2, q = 4 base and
  the following fixed operator inverse. It does not provide the new joint
  convergence or a q-varying width.

In detail, the unique centered original base u0 has rho0 = u0^2 and

    W = I_alpha*rho0,   rho0 = (W-1)_+,
    {W > 1} = B_R0,     W(R0) = 1,      W'(R0) < 0.              (1.2)

Here W is bounded, globally C1, strictly radially decreasing and decaying;
rho0 is compact Lipschitz. The exact-q4 proof obtains uniqueness from the
reviewed U-P2-MASS consumer, and pays the base regularity, strictly negative
slope, finite-Lt dilation derivative and bounded-radial-decaying indicator
Jacobi kernel. In particular its kernel is proved with the negative
Hamiltonian jump, not the k > 1 scaling formula at k = 1. No physical L2 or
C1 assumption on a Jacobi field is inserted.

Let X = C_rad(closed B1), with its supremum norm; give X x R the maximum
product norm. Set

    K f(x) = integral_B1 I_alpha(x-y) f(y) dy,
    v0(x) = W(R0 x),        z0 = (v0,R0).

The accepted fixed-base bounded isomorphism on X x R is

    L0(h,t) = (h - R0^alpha K h - (alpha t/R0)v0, h(1)).       (1.3)

Thus the actual radius term is retained. Sections 1-3 and 6 of the old
complete proof, and its full independent review, establish (1.2)-(1.3) for
all the fixed N,alpha here, including alpha <= 1. This proof reuses that
paid inverse only. It neither widens an Ao/FLS source nor asserts that the
positive-part limiting map is C1 on an entire neighborhood.

The existing GHLM numerical jump/class-attribution tension is retained as
unresolved historical context of J-STRICT. It is neither resolved here nor
used as numerical evidence, and no exact-class counterexample is asserted.

## 2. Two moving norms and the full original variational class

For parameters in a sufficiently small neighborhood of (2,4), set

    A(z) = integral |z|^2,       B_q(z) = integral |z|^q,
    D_p(z) = integral (I_alpha*|z|^p)|z|^p,
    a = [q S - 2p]/(q-2),       c = [2p - 2S]/(q-2).          (2.1)

The letters a,c in this section are quotient exponents. They are not the
later scalar branch exponent. They satisfy

    a > 0,  c > 0,  a+c = S,  2a+qc = 2p,  2 < ps < q.       (2.2)

All inequalities have uniform strict margins after shrinking the parameter
neighborhood. In particular q > 2Np/(N+alpha), q > 2 and p > 1+alpha/N.
Interpolation between the two *current* norms and HLS give

    0 < D_p(z) <= C_H A(z)^a B_q(z)^c

for nonzero z in the original real class. Define its finite positive sharp
constant by

    Q_{p,q} = sup D_p(z)/[A(z)^a B_q(z)^c].                   (2.3)

The quotient is invariant under both positive amplitude and space scaling.
Replacing a real z by |z| preserves all three quantities.

For C_q = A/2+B_q/q and z_t(x)=z(x/t), direct homogeneity gives the unique
own-P restoring scale and restored energy

    t^alpha = 2p N C_q/[(N+alpha)D_p],
    E(z_t) = K_p C_q^((N+alpha)/alpha) D_p^(-N/alpha),
    K_p = alpha/(N+alpha) [2pN/(N+alpha)]^(N/alpha).           (2.4)

This is derived from P, without using GHLM's erroneous alternative tau
display. For any two nonzero finite pairs (A,B_q), the amplitude and space
scales can match both: first solve for the amplitude from the ratio B_q/A,
then solve for the spatial volume. If a competitor had larger quotient
than an original state, matching these two norms would keep C_q fixed and
increase D_p. Equation (2.4) would then lower the original ground energy.
Consequently **every** original state maximizes (2.3) against its entire
real L2 intersect Lq class. This argument does not assume that competitors
solve the equation or share a support or regularity property.

Normalize each state by its two positive scales to

    A(w) = B_q(w) = 1.                                      (2.5)

Then D_p(w)=Q_{p,q}. The exact physical return scales are determined by
parameters and Q alone:

    u(x) = C_{p,q} w(x/H_{p,q}),
    C_{p,q}^(q-2) = q c/(2a),
    H_{p,q}^alpha = p/[a Q_{p,q} C_{p,q}^(2p-2)].             (2.6)

To see that these are the scales of **every** actual state, first multiply
its equation by u, which is legal by (2.2) and HLS, giving D=A+B_q. Combine
this with P=0 to obtain B_q/A=qc/(2a). Writing u=Cw(./H) with (2.5) gives
C^(q-2)=B_q/A. The equality D=A+B_q and 2a+qc=2p then give the second
formula in (2.6). No independent physical amplitude or radius remains.

For clarity, the normalized-maximizer converse needed at the limiting
parameters also holds on precisely this full class. The quotient functional
is differentiable at a nonzero nonnegative maximizer in L2 intersect Lq:
the embedding into L^{ps}, the differentiability of w -> |w|^p into L^s
for p > 1, and the bounded HLS bilinear form justify its first variation.
The power-map derivative follows directly from the scalar power remainder
and Holder in L^{ps}; at p=2 its remainder is |h|^2. Compact bounded test
directions suffice to identify the resulting almost-everywhere equation,
and exhaustion then retains the same identity. At (2.5) it is

    2p (I_alpha*w^p)w^(p-1)
          = Q_{p,q}(2a w + qc w^(q-1)).                     (2.7)

All terms vanish on its zero set. Substituting (2.6) gives the original
unit-coefficient equation. The resulting state has
D=(p/a)A=A+B_q and C_q=S A/(2a), hence P=0. For every nonzero original
competitor, with chi=A/(2C_q),

    D_p/C_q^S <= Q_{p,q} (2chi)^a [q(1-chi)]^c,
    0 < chi < 1.                                           (2.8)

The right side is maximized at chi=a/S. Reconstruction (2.6) attains both
that ratio and the sharp quotient. Since (2.4) decreases strictly in
D_p/C_q^S, the reconstruction is a minimum over **all** real own-P
competitors. Thus this converse is a global original consumer, not a
classification of arbitrary auxiliary stationary points. In particular it
identifies any normalized p=2,q=4 quotient maximizer with u0 after (2.6).

## 3. Joint compactness before any uniform support or height is assumed

Take arbitrary parameters as in (1.1) tending to (2,4), and choose an
arbitrary original state at each pair. Center it by the accepted all-state
symmetry and normalize to w_j by (2.5). Let Q0=Q_{2,4}; here

    a0 = 2alpha/N > 0,      c0 = (N-alpha)/N > 0.             (3.1)

Choose fixed numbers nu_minus,nu_plus,q_min such that, eventually,

    2 < nu_minus <= p_j s <= nu_plus < q_min < q_j,
    q_min < 4.                                             (3.2)

This is possible because 2s lies strictly between 2 and 4. Radial
nonincrease and the two normalizations give, with one constant,

    w_j(r) <= C r^(-N/q_min)   (0 < r <= 1),
    w_j(r) <= C r^(-N/2)      (r >= 1).                     (3.3)

The first estimate uses the moving q_j norm followed by q_j > q_min;
it does **not** use the unavailable assertion q_j >= 4. In radial measure,
w_j^{p_j s} is dominated at zero by C r^{-N nu_plus/q_min}, and at infinity
by C r^{-N nu_minus/2}. Both are integrable in their respective regions.

Helly selection on a nested sequence of annuli gives a radial nonincreasing
finite w and w_j -> w almost everywhere after a subsequence. The majorants
above, including the same majorants for the pointwise limit, prove

    w_j^{p_j} -> w^2 strongly in L^s,
    Q_{p_j,q_j} = D_{p_j}(w_j) -> D_2(w).                   (3.4)

The second assertion uses the bounded HLS bilinear form. Fatou separately
gives A(w)<=1 and B_4(w)<=1, since w_j^{q_j}->w^4 almost everywhere.
It does not yet give strong L4 convergence.

Let w_* be the two-norm normalization of the fixed original u0. By Section 2
it is a p=2,q=4 quotient maximizer. It is bounded compact, so is a legal
competitor at every current p_j,q_j. Dominated convergence on its fixed
support gives B_{q_j}(w_*)->1 and w_*^{p_j}->w_*^2 in L^s. In (2.3) this
yields liminf Q_{p_j,q_j} >= Q0 > 0. Therefore w is nonzero and

    Q0 <= D_2(w) <= Q0 A(w)^a0 B_4(w)^c0 <= Q0.              (3.5)

Both positive exponents force A(w)=B_4(w)=1 and equality in the limiting
quotient. This recovers both norms without a loss of mass or concentration.
The converse in Section 2 and the unique centered base imply w=w_*.

For example, strong L2 follows directly from
`integral min(w_j^2,w_*^2) -> integral w_*^2 = 1`, by domination by w_*^2;
hence the squared densities converge in L1 and the roots in L2. This does
not assert strong L4 from a varying norm. We postpone that assertion.

Equations (3.4)-(3.5) also give Q_{p_j,q_j}->Q0. Thus the exact scales
(2.6) converge to their finite positive base values C_*,H_*. Continuity of
dilation in every fixed finite Lebesgue space gives

    rho_j := u_j^{p_j} -> rho0 in L^s,
    u_j -> u0 in L2,
    V_j := I_alpha*rho_j -> W in L^{s'}.                    (3.6)

For the first assertion, apply dilation continuity to the fixed limiting
w_*^2 and use the strong L^s convergence in (3.4) for its changing part;
the prefactors C_{p_j,q_j}^{p_j} also converge. This avoids any assumption
about convergence of a physical moving-boundary derivative. Each displayed
conclusion so far holds along the selected subsequence of an arbitrary
original-state sequence, which is the quantifier needed below.

## 4. Exact joint trace algebra and the high inverse

The following estimates are uniform over all small parameters in (1.1).
Write

    n=q-2=2+e,   b=q-p=2+e-delta,   zeta=2p-q=2delta-e>=0,
    kappa=q/(2b),
    lambda^n=kappa delta,
    theta=lambda^(-delta)(1+kappa delta).                   (4.1)

Here lambda is the actual inner trace of every original state. All of n,b,p,q
stay in fixed positive compact intervals, kappa->1, and lambda<1. Consequently

    delta |log lambda| <= C delta |log delta|,
    lambda^delta >= 1/2,
    |theta-1| <= C delta |log delta|.                       (4.2)

The original equation on the positive ball is

    V = f(u) := u^(-delta)+u^b,      u >= lambda.             (4.3)

Since f'(u)=u^{-delta-1}(b u^n-delta) and
`b lambda^n=q delta/2`, the branch in (4.3) is strictly increasing and its
denominator obeys `delta/(b u^n)<=2/q<1` with a fixed strict upper bound.
Let g(V)=u^p be its inverse density on V>=theta. Direct differentiation gives

    g'(V)=(p/b)u^zeta [1-delta/(b u^n)]^(-1).               (4.4)

For V in a fixed bounded interval on that branch, u^b<=V bounds u from
above uniformly; zeta>=0 and the denominator bound give 0<=g'<=C.
No bound proportional to 1/delta is used. Define the edge value and slope by

    g_e=lambda^p=kappa delta lambda^(delta-e),
    a_e=(p q/(b n))lambda^zeta,
    h=g_e/a_e=delta n lambda^(-delta)/(2p).                  (4.5)

These formulas imply g_e<=C delta, a_e<=C, h>0 and h/delta->1/2. Indeed,
if e<=delta then lambda^(delta-e)<=1; if delta<e<=2delta this factor is at
most lambda^(-delta), which is bounded by (4.2). There is no positive
uniform lower bound on a_e or g_e/delta. For example, along
`e=-1/sqrt(|log delta|)` their factor lambda^zeta tends to zero.
Thus the upper-strip assertion a_e->2 is expressly not used below q=4.

Each centered state has an actual positive ball B_R, value range u>=lambda
there, and V(R)=theta. Its compact radial density makes V continuous and
radially nonincreasing. The usual reflection identity for a radial
nonincreasing density and the strictly decreasing positive Riesz kernel
proves this last property; as in the accepted base proof, an interior cap
reflected outside B_R even makes it strict. Only nonincrease is needed in
the uniform estimates below.

## 5. Uniform actual support, height and common-neighborhood entry

The uniform L^s density bound in (3.6) and HLS give a uniform L^{s'} bound
for V_j. Radial nonincrease implies

    V_j(r) <= C r^(-N/s').                                 (5.1)

Since V_j(R_j)=theta_j>=1/2 eventually, (5.1) proves R_j<=R_* for one
fixed R_*. This support bound precedes, and does not use, a uniform height
bound. On its positive ball, (4.3) gives

    rho_j <= V_j^{k_j},       k_j=p_j/(q_j-p_j)->1,
    V_j >= theta_j >= 1/2.                                 (5.2)

Here k_j>=1 because q_j<=2p_j. Choose once and for all

    1 < k_* < (N+alpha)/(N-alpha) = s'-1,

and discard finitely many indices so k_j<=k_*. Then

    rho_j <= C V_j^{k_*} 1_{B_R_*}.                        (5.3)

This remains true when V_j<1 because of its positive lower bound in (5.2).
We detail the finite HLS bootstrap to make its uniformity explicit. Start
with `x_0=1/s'=(N-alpha)/(2N)`. If V_j is uniformly in L^{1/x_l}, then
rho_j is uniformly in L^{1/(k_* x_l)} by (5.3). While
`alpha/N < k_* x_l < 1`, HLS gives the improved potential reciprocal

    x_{l+1}=k_* x_l-alpha/N.                               (5.4)

The positive fixed point is x_f=alpha/[N(k_*-1)] and x_0<x_f. Thus
`x_l=x_f+k_*^l(x_0-x_f)` strictly decreases until the source exponent
exceeds N/alpha. All used source exponents exceed one, because
`k_* x_l<=k_* x_0<1` (indeed k_*<s'-1<s'). The number and constants of
these steps depend only on the fixed N,alpha and the chosen k_*.

If equality `k_* x_l=alpha/N` occurs, use the already proved common finite
support to put the density in any slightly smaller exponent than N/alpha
(still greater than one). HLS then supplies any prescribed sufficiently
large finite potential exponent; one further application of (5.3) gives
a density exponent strictly greater than N/alpha. No endpoint HLS mapping
is claimed. At that last strict exponent, Holder on the locally singular
kernel, with the bounded fixed support for its remaining part, gives

    sup_j ||V_j||_infinity < infinity,
    sup_j ||rho_j||_infinity < infinity.                   (5.5)

All intermediate estimates concern finite norms, also individually finite
from the original profile input, before improving their constants uniformly.

Select an almost-everywhere subsequence from (3.6). The common support and
(5.5) now imply rho_j->rho0 in **every** fixed finite L^t, by domination.
Choose t>N/alpha. The operator from L^t densities supported in B_R_* to
bounded continuous potentials has a finite uniform norm: Holder controls
the singular ball because (N-alpha)t'<N; away from it the kernel is bounded
and finite-volume Holder controls the L1 norm. The same estimate uniformly
for all x in RN proves

    ||V_j-W||_infinity -> 0.                               (5.6)

This argument supplies convergence on the whole space, not only on the
support. It also justifies continuity there by approximating the kernel's
integrable singularity.

The exact edge relation V_j(R_j)=theta_j->1 and the strict base crossing
W(R0)=1 force R_j->R0. Indeed if R_j<=R0-eta, nonincrease gives
theta_j>=V_j(R0-eta)->W(R0-eta)>1; if R_j>=R0+eta it gives the opposite
contradiction with W(R0+eta)<1. The first comparison is used for eta<R0.
This also excludes vanishing radii. Uniform continuity of W on bounded
sets now gives

    (V_j(R_j .),R_j) -> (v0,R0) in X x R.                  (5.7)

Only at this stage need one assert strong L4 roots: the common bounded
compact rho_j, p_j->2 and almost-everywhere convergence give u_j->u0 in
every fixed finite positive-power integral by domination, in particular
strong L4. The corresponding normalized w_j also converge in L4 because
the scales in (2.6) are bounded away from zero and converge. No assertion
of this kind was inferred directly from B_{q_j}(w_j)=1.

Every state choice along every sequence was arbitrary. Therefore (5.7)
implies uniform entry of **all** original states into any prescribed
neighborhood of z0, for sufficiently small delta+|e| in (1.1): otherwise
choose parameters tending to (2,4) and an offending state at each one;
the preceding subsequence argument contradicts that it stays outside the
neighborhood. This is joint parameter compactness of the whole original
ground-state class, not openness of a previously chosen branch.

## 6. Positive-parameter C1 extension and uniform value estimate

Use the exact quantities in (4.5). For each delta>0 define on the whole
real scalar line

    F_{delta,e}(V) = 0,                              V<=theta-h;
                  = g_e (2t^2-t^3),                 theta-h<=V<=theta,
                      t=(V-theta+h)/h;
                  = g(V),                           V>=theta.         (6.1)

At t=0 the joining value and derivative vanish; at t=1 they are g_e and
g_e/h=a_e. Hence (6.1) is C1 for each positive delta. Since
`0<=4t-3t^2<=4/3` on [0,1], its derivative is nonnegative and uniformly
bounded on every fixed bounded scalar interval, by (4.4)-(4.5). Smooth
dependence on delta at zero is not asserted or needed.

Let F0(V)=(V-1)_+. On the high branch write p=b+zeta. For lambda<=u<=1,

    |u^p-u^b| <= zeta u^b |log u| <= C zeta,
    |u^(-delta)-1| <= C delta |log delta|.                  (6.2)

For 1<=u<=U the same estimates follow on the fixed bounded interval, with
the first bound O(zeta) and the second O(delta). As the positive part is
1-Lipschitz and V=u^b+u^(-delta), these inequalities give
`|g(V)-F0(V)|<=C(zeta+delta|log delta|)` on the high branch. On the join,
g_e=O(delta) and |V-1|<=|theta-1|+h=O(delta|log delta|); on the zero piece,
any positive F0(V) is at most `(theta-h-1)_+`, with the same bound.
Consequently, on each fixed bounded interval,

    ||F_{delta,e}-F0||_C
        <= C[delta|log delta|+|e|].                        (6.3)

The location of theta-h relative to 1 need not be decided. Neither a
nonvanishing edge slope nor scalar C1 convergence is used.

## 7. Integrated derivatives: thin tube plus the bulk error

First, for a measurable E in B1,

    sup_{x in B1} integral_E I_alpha(x-y)dy
                  <= C |E|^(alpha/N).                    (7.1)

For positive |E| split at radius |E|^(1/N): the inner integral is at most
C|E|^(alpha/N), and on the outer part the decreasing kernel is at most
C|E|^{(alpha-N)/N}, multiplied by |E|. The zero-measure case is immediate.
The strict, continuous base slope in (1.2), and strict positivity of v0-1
in the interior, imply for small t>0

    |{x in B1: 0<=v0(x)-1<=t}| <= C t.                   (7.2)

Indeed the set lies in a boundary annulus where the radial derivative is
bounded above by a negative constant. The boundary sphere is a null set.

Put sigma=delta+|e|, tau=sqrt(sigma), and let v in X satisfy
eta=||v-v0||_infinity <= eta0 for a sufficiently small fixed eta0. Use the
same bounded scalar interval throughout. Define

    E={x in B1: v0(x)-1<=eta+tau}.

For small eta+tau, (7.2) gives |E|<=C(eta+tau). On its complement,
v>1+tau. Since `delta|log delta|=o(sqrt(sigma))` uniformly for delta<=sigma
(use that x|log x| is increasing for small positive x), this implies
v>=theta and places F on its high branch. By (4.2) and (6.2), its inverse
root satisfies

    u^b=v-u^(-delta)>=tau/2,
    u^n=u^b u^delta>=tau/4,
    |log u|<=C(1+|log tau|).                              (7.3)

The second estimate uses u>=lambda and lambda^delta>=1/2, not a rate
relation between e and delta. In (4.4), `p/b-1=zeta/b`, zeta<=2sigma,
and `delta/(b u^n)<=C delta/tau`. Thus on B1\E

    |F_{delta,e}'(v)-1|
       <= C[zeta(1+|log tau|)+delta/tau]
       <= C sqrt(sigma).                                 (7.4)

For example the factor u^zeta is estimated by its exponential formula
using (7.3); sigma|log sigma|<=C sqrt(sigma). The denominator in (4.4)
has its fixed positive lower bound, so these estimates do not introduce
a vanishing divisor. On E only the uniform bound for F' is used.
Combining (7.1), (7.2) and (7.4) proves, for every h0 in X,

    ||K[(F_{delta,e}'(v)-1)h0]||_infinity
      <= C[(eta+sqrt(sigma))^(alpha/N)+sqrt(sigma)]
                                                      ||h0||_infinity. (7.5)

The bulk term is retained: the derivative error is not supported solely
on the threshold tube. This is an operator estimate after Riesz integration,
not scalar C1 convergence. It holds uniformly for every continuous v in
the stated ball, without monotonicity or spatial differentiability of v.

## 8. One fixed inverse and every original pair

For positive delta define on X x (0,infinity)

    G_{delta,e}(v,R)=(v-R^alpha K[F_{delta,e}(v)], v(1)-theta). (8.1)

It is C1 in the **state** variables (v,R): on a bounded scalar interval
the continuous derivative of each fixed F is uniformly continuous, so its
Nemytskii remainder is o(||h0||_infinity), and K is bounded. No parameter
derivative at (delta,e)=(0,0) or C1 neighborhood of G0 is required.

Every centered original state is a zero of (8.1) with v=V(R.). Inside its
actual ball its values satisfy v>=theta and F(v)=u(R.)^p by the high
branch. Thus changing variables in V=I_alpha*rho gives the first equation
with the exact R^alpha factor and the original Gamma coefficient. The
second is its actual trace identity. The boundary sphere does not affect
the integral; no artificial density on the exterior is inserted by (6.1).

For a state increment (h0,t), differentiation gives

    DG(v,R)(h0,t)=
       (h0-R^alpha K[F'(v)h0]
              -alpha R^(alpha-1)t K[F(v)], h0(1)).         (8.2)

Use `K F0(v0)=v0/R0^alpha`, (6.3), the Lipschitz property of F0, and
(7.5). On the convex ball `||(v,R)-z0||<=eta0`, with R bounded away from
zero, these estimates imply

    ||DG_{delta,e}(v,R)-L0||
       <= C[eta0+(eta0+sqrt(sigma))^(alpha/N)
                       +sqrt(sigma)+delta|log delta|+|e|]. (8.3)

Here R-variation contributes O(eta0); the last column of (8.2) converges
to `-(alpha/R0)v0`, including its actual coefficient. Constants are fixed
by N,alpha and a fixed bounded neighborhood, not by a chosen state pair.

Choose eta0>0 small enough, then sigma0>0 small enough, so the right side
of (8.3) is at most `1/(2||L0^{-1}||)` whenever sigma<sigma0. On that
convex ball the map `T_{delta,e}(z)=z-L0^{-1}G_{delta,e}(z)` is Lipschitz
with constant at most 1/2, by integrating its continuous state derivative
along line segments. Therefore it has at most one fixed point there,
or equivalently (8.1) has at most one zero. No assertion that T maps the
ball into itself, and no auxiliary existence theorem, is necessary.

Section 5 supplies h1>0 so **every** original state at every parameter
pair in (1.1) with delta+|e|<h1 enters this same ball. Original existence
comes independently from the exact GHLM interface after shrinking to the
strictly admissible neighborhood of Section 2. Choose h to satisfy these
finitely many fixed restrictions. At any such parameter pair, all centered
original states give the same (v,R) by the preceding at-most-one comparison.
On the positive ball the original root is exactly
`u(x)=g(v(x/R))^(1/p)`, and it is zero outside. Hence the centered roots
are equal almost everywhere. Undoing their justified center translations
proves (1.1), with no amplitude or dilation equivalence.

In particular, given any same-parameter pairs along a sequence in the
component scope, both members eventually lie in this same ball and are
identical after centering. Their selection, masses, radii and relative
rates were arbitrary. This is the UQ4 consumer needed in the final uniform-q
countersequence argument; it asserts no result at the excluded critical-q
endpoint, at q=infinity, or for arbitrary stationary solutions.

## 9. Author conclusion and verification boundary

The author's mathematical conclusion is the complete q-four two-sided
component (1.1), with the accepted fixed q-four base/inverse and the named
original existence/symmetry/jump interfaces as dependencies. The new moving-q
quotient limit, full-class converse, all-state physical entry, joint scalar
extension and integrated derivative comparison are proved above rather than
imported with fixed-q constants. No remaining mathematical gap is identified
by this author; this is not an independent acceptance verdict.

`author-self-check.md` records the explicit adversarial author checks.
`input-map.json` compares the selected actual pre/post input identities and
states their roles; it does not recertify every transitive old source or replay
old validators. The pressure exclusion, unresolved numerical attribution
tension, exact source scopes and lack of different-model/formal verification
are retained. No new source query, source checker, numerical/CAS experiment,
canonical write, publication, KB reception, Stage C, Lean or scaffold is part
of this component. The parent original problem remains OPEN, and complete
independent review of the admitted macro remains necessary.
