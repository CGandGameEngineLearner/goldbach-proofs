> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Joint-corner log-variance landscape and its first global tests

2026-10-02. Sole author `项目内部记录`; coordinator `项目内部记录`.
Claim `tfc-innovation-constructive-coexistence`. Initial 30-minute bound;
first clock 20:28:11 UTC. DESIGN with explicit analytic candidate calculations,
not independent mathematical acceptance or a new original uniqueness theorem.

**Outcome: CHANGED_JOINT_VARIATIONAL_OBJECT_WITH_ANALYTIC_TESTS;
NO_CONSTRUCTED_COEXISTENCE.** The fixed-profile original quotient leaves a
log-amplitude variance penalty in a simultaneous three-parameter corner.
It is bounded above, rather than an unbounded or pure log-Sobolev shortcut.
The indicator ball and the conformal bubble are both excluded as maximizers
at every finite positive penalty. This falsifies those two endpoint shapes
as a proposed competing pair. A new exact HLS/Jensen estimate controls the
variance of ALL normalized original global grounds in this corner. A
moving-state upper-limit/return argument and classification of the new
global landscape remain unpaid; no two stationary roots are called grounds.

## 1. Scope, closest evidence and changed input

The original Gamma/unit full-real own-P minimum class, L2-intersect-Lq,
free masses and translation-only final equivalence are unchanged. Fix N=3
for the original consumer. For epsilon in (0,1), tau in a fixed positive
compact interval, choose exactly

    alpha=epsilon^2, m=2-epsilon, p=2/m,
    n=2+tau*epsilon, q=p*n.                           (1)

These tuples are admissible: p>1+alpha/N and q>2p>q_min, after decreasing
epsilon if necessary. Their intended unresolved consumer is the explicit
joint family (1) intersected with R_minus minus the actual reviewed union.
I do NOT certify that this intersection is nonempty, or that a numeric
epsilon lies outside every existential neighborhood. The lower-p HLS
theorem fixes N, alpha and q before its width epsilon(N,alpha,q); it pays
neither inclusion nor exclusion of this moving family. Fixed-p small-alpha
high-q results exclude p-endpoint/q0-to-2p uniformity. The q=2p near-p1
result separately fixes p before alpha and explicitly excludes a joint
p/alpha limit. Thus neither an old membership nor a new uniqueness region
is inferred from drawing the corner. The construction is an exact legal
original-class test whose residual application retains that qualification.

Read completely: the old original finite-count author and actual review;
the first-correction/score author and actual review; the topology-transition
author and inputs; the old ground-coexistence eligibility return (initial
truncated tail repaired); and the exact mixed-log selector reuse note.
The current portfolio review was already completely read in this same
conversation, with unchanged bytes checked. The topology author remains a
screen here: no dedicated new topology-review acceptance is inferred from
the later actual-pair audit's contextual mention. That actual audit was
read completely, and expressly treats topology as context, not a premise.

Those results give upper counts or conditional selection among UNKNOWN
actual model profiles. The first-correction score C_f-z Ent(f), deflation,
and the finite analytic envelope are not repeated. The new object instead
comes from coalescing BOTH norm exponents with alpha: m->2 and n->2 at
order epsilon, while alpha=epsilon^2. The old fixed-m finite-t model cannot
be inserted uniformly because here t=tau/epsilon diverges and m varies.
The exact near-p1 proof/review was inspected only at its source, domain,
sharp-inequality and endpoint-quantifier interfaces; no full 1160-line
proof reread or source-PDF reread is claimed. Complete read extents/hashes
and the extra root-directed lower-p lookup are in read-pins.json.

## 2. Exact quotient, gauges and remainder class

Use the retained unitary Fourier/Gamma convention, with

    D_alpha(f)=int |xi|^(-alpha)|fhat(xi)|^2 dxi,
    J(f)=int -log|xi| |fhat(xi)|^2 dxi.

At (1) the exact original density sharp quotient is

    Q_epsilon,tau(f)=D_(epsilon^2)(f)/[A(f)^e_A B(f)^e_B],
    A=int f^(2-epsilon), B=int f^(2+tau*epsilon),
    e_A=tau/(1+tau)+2epsilon/[N(1+tau)]
                         +tau*epsilon^2/[N(1+tau)],
    e_B=1/(1+tau)-2epsilon/[N(1+tau)]
                         +epsilon^2/[N(1+tau)].        (2)

These are the full exponents, not their limiting replacements. In
particular m e_A+n e_B=2, e_A+e_B=1+alpha/N and

    e_A-tau e_B=2epsilon/N.                           (3)

Every nonzero nonnegative density with the two norms finite can first be
amplitude-normalized to ||f||2=1. Its absolute entropy is finite by the
two surrounding power moments. Then the unique L2-preserving dilation

    f_L(x)=L^(N/2) f(Lx), L=exp[-2 Ent(f)/N]

sets Ent(f_L)=0. Exact covariance gives J(f_L)=J(f)-log L,
Ent(f_L)=Ent(f)+(N/2)log L. Q is unchanged, since D scales by L^-alpha
and its two-norm denominator also scales by L^-alpha. These are
competitor coordinates, not additional equivalences for original states.

Hereafter ||f||2=1, Ent(f)=int f^2 log f=0 and
V(f)=int f^2(log f)^2=Var_(f^2 dx)(log f). Zero values use the continuous
zero-power/log convention. A sufficient fixed-profile remainder class is:

    int f^(2-delta)+f^(2+delta)<infinity,
    int_(|xi|<1) |xi|^(-delta)(1+log^2|xi|)|fhat|^2<infinity,
    int_(|xi|>=1) (1+log^2|xi|)|fhat|^2<infinity        (4)

for one delta>0, decreased below N. For uniform O(epsilon) error on a
fixed family, also bound its corresponding weighted third log-amplitude
moment and the displayed Fourier integrals. For epsilon and tau*epsilon
less than delta/2, exponential Taylor remainders give

    log A=epsilon^2 V/2+O_f(epsilon^3),
    log B=tau^2 epsilon^2 V/2+O_(f,K)(epsilon^3),
    log D_(epsilon^2)=epsilon^2 J+O_f(epsilon^4).

For example the amplitude remainder is bounded by
C_K epsilon^3 int f^2 |log f|^3 exp[(delta/2)|log f|]; the Fourier
remainder by C epsilon^4 times the integrals in (4), plus J^2 after
taking the logarithm. The exact coefficients (2) now give

    log Q_epsilon,tau(f)/epsilon^2
        =J(f)-(tau/2)V(f)+O_(f,K)(epsilon).            (5)

This is a proved fixed-profile calculation candidate, not a uniform
Taylor formula over all moving ground states. Both norm fees were paid.
If Ent is not zero, the dilation-invariant expression is
J+(2/N)Ent-(tau/2)Var(log f), with the same normalization convention.

To restore BOTH norms to one, not just the entropy gauge, put

    rho(x)=a f(bx),
    a=(A/B)^(1/[(1+tau)epsilon]), b^N=a^m A.          (6)

Then int rho^m=int rho^n=1 and D_alpha(rho)=Q(f), exactly. In (4),
log a=epsilon*(1-tau)V/2+O_(f,K)(epsilon^2),
log b=epsilon*(1-tau)V/N+O_(f,K)(epsilon^2).

If rho is an ACTUAL global sharp maximizer, its original unit-coefficient
restoration retains C=Qsharp, theta=m e_A/2, omega=n e_B/2:

    a_s=(omega/theta)^(1/(n-m)),
    ell_s^alpha=C theta a_s^(2-m),
    w(x)=a_s rho(ell_s x), u=w^(1/p).                 (7)

These uniquely fix the original scale at each tuple. They can be highly
singular in epsilon and are not silently quotiented out. A legal trial
in (5) is not thereby a stationary solution, and a stationary solution
is not thereby globally minimizing.

## 3. The new landscape, domain and boundedness test

The candidate is F_tau=J-(tau/2)V on the entropy-zero L2 gauge.
At tau=0 its sharp value is the already reviewed log-Sobolev constant

    K_N=-psi(N/2)-log|S^N|/N.

The exact retained bound is J+(2/N)Ent<=K_N. Thus positive tau adds a
nonzero penalty; it is NOT the old pure deficit with its bubble
classification assumed unchanged. In fact Section 5 below detects the
changed stationarity directly. No new external theorem was imported.

For a precise closed-domain diagnostic, set w_0(x)=2/(1+|x|^2),
b_0=w_0^(N/2), and U=f/b_0 under stereographic coordinates. The actual
sphere form is Q_S(U)=double_int |U(omega)-U(eta)|^2/|omega-eta|^N.
Use its maximal domain D_S and full spectrum from the read source
interface, including all multiplicities. On the radial class

    A_rad={f>=0 centered radial nonincreasing: ||f||2=1,
           Ent(f)=0, V(f)<infinity, U in D_S},

define J_ext by the exact closed-form identity

    J_ext(f)=-Q_S(U)/(2sigma)-psi(N/2)
                                  -int f^2 log w_0,
    K_N-J_ext(f)=LS(U)/(2sigma)>=0.                   (8)

This agrees with the physical J on the paid Ls/H/spatial-log entrance,
including the bubble and ball. Equality (8) defines the extended
diagnostic domain; it does not assert an unproved Fourier-domain theorem
for every L2 function. Full-class extension/rearrangement and recovery
from that closure are separate from radial diagnostic attainment.

A volume-one ball indicator B belongs to the displayed domain and has
Ent=V=0 and a finite J_B. The near increment cost is finite because its
translation difference is O(|z|); its Fourier log-square condition is
also finite. Its value is a finite lower bound. Put Delta=K_N-J_B>0,
using the retained equality classification. Consequently every maximizing
sequence on A_rad with value at least J_B-o(1) obeys

    V<=2(Delta+o(1))/tau, LS(U)<=2sigma(Delta+o(1)).   (9)

No concentration/spreading divergence can raise the value to infinity.
These estimates also give a direct radial attainment candidate. Indeed
radial decrease implies f(r)^2<=1/(omega_N r^N). For bounded V, the
f^2 mass where |log f|>M is at most V/M^2. Outside
R_M=(exp(2M)/omega_N)^(1/N), the same bound holds. Inside
r_M=(exp(-4M)/omega_N)^(1/N), the mass is at most
V/M^2+exp(-2M), by splitting f>exp M and its complement. These are
uniform radial L2 tightness estimates at both ends, with no fixed mass
inserted. Helly/annular monotone convergence then gives strong L2 along
a subsequence. Truncated entropy passes to the limit, and its omitted
tail is at most V/M, so the zero-entropy constraint is closed. V is
lower semicontinuous.

At large radius, radial decrease also gives
int f^2 log^2(1+|x|^2)<=C_N(1+V). The first spatial log moment is
therefore uniformly integrable and converges. Sphere entropy equals
Ent(f)-int f^2 log b_0 and converges. From (9), Q_S(U) is bounded;
its closedness and lower semicontinuity give an admissible limit and
upper semicontinuity of J_ext-(tau/2)V. Thus the radial diagnostic
supremum is attained under this explicitly declared extended domain.
This is an analytic proof candidate awaiting review, not a theorem that
the maximizing radial diagnostic is an original full-class ground.

## 4. A uniform test for ALL actual original grounds

This is the proposed single cheap global compactness discriminator. It
does not use a nearby stationary chart. Let f be the centered,
L2/entropy-gauged density of ANY actual original global ground at (1),
and phi(s)=log int f^2 exp(s log f). Then phi(0)=phi'(0)=0 and
phi>=0. The exact sharp HLS exponent is r_alpha=2N/(N+epsilon^2).
Since r_alpha lies between m and 2,

    phi(r_alpha-2)<=((2-r_alpha)/epsilon) phi(-epsilon).

The sharp HLS inequality and (3) imply the EXACT upper bound

    log Q(f)<=log C_HLS(N,epsilon^2)
                   -e_B[tau phi(-epsilon)+phi(tau epsilon)]. (10)

Here (2/r_alpha)*(2-r_alpha)/epsilon=2epsilon/N;
discarding this small but exact term would lose the cancellation.
The legal ball trial and original ground-to-sharp-quotient transport give
Q(f)>=D_(epsilon^2)(B). Define

    Delta_epsilon=log C_HLS(N,epsilon^2)
                              -log D_(epsilon^2)(B)>=0.

The read Gamma constant and (5) for B give
Delta_epsilon/epsilon^2 -> Delta. Therefore

    e_B[tau phi(-epsilon)+phi(tau epsilon)]<=Delta_epsilon. (11)

For tau in a positive compact interval, both phi values are O(epsilon^2),
uniformly over ALL these grounds. For every real z,

    G_tau(z)=tau exp(-z)+exp(tau z)-(1+tau),
    G_tau''(z)>= (1+tau) tau^(2/(1+tau)),
    G_tau(z)>=c_tau z^2,
    c_tau=(1+tau)tau^(2/(1+tau))/2.

The displayed minimum follows by solving
exp((1+tau)z)=tau^(-2); G_tau(0)=G_tau'(0)=0.
Integration against f^2 dx, using exp(phi)-1<=exp(C_K epsilon^2)phi,
now gives the full, untruncated bound

    V(f)<=exp(C_K epsilon^2)*Delta_epsilon
                                /(epsilon^2 e_B c_tau). (12)

It is uniform in the actual-ground choice and in compact positive tau.
The gauge entropy is finite before applying Jensen; it follows from the
two power moments. The radial estimates in Section 3 therefore give
strong-L2 subsequential capture of ALL such normalized original choices
as epsilon->0. This is a non-tautological global input candidate specific
to the joint corner, not the fixed-p old capture or an accepted theorem.
It does NOT alone give convergence of V, a uniform third log moment,
Fourier jets, a moving-state expansion or membership in D_S.

## 5. Decisive finite-tau shape tests

### Ball: a legal radial full-class competitor wins

Let B be the indicator of a centered ball of volume one, and H the
indicator of its concentric next annulus of volume one. Their supports
are disjoint up to a null sphere. For 0<a<1, B+aH is nonnegative radial
nonincreasing. It is a legal bounded compact competitor, NOT an Euler
ground. Its two boundary jumps cause no invalid sphere-self evaluation.
Both indicators have finite log form. Their complete cross term is

    C=J(B,H)=(1/sigma)int_B int_H |x-y|^(-N) dx dy>0.

This is finite even at the common edge: the crossing increment is O(|z|)
in the near region. The formula retains near and far interactions.
Set g_a=(B+aH)/sqrt(1+a^2) and restore Ent=0 by the exact dilation above.
Then

    E_a=Ent(g_a)=a^2 log a/(1+a^2)-log(1+a^2)/2,
    V(g_a)=a^2(log a)^2/(1+a^2)^2,
    F_tau(f_a)=(J_B+2a C+a^2 J_H)/(1+a^2)+(2/N)E_a
                          -(tau/2)a^2(log a)^2/(1+a^2)^2.

Hence F_tau(f_a)=J_B+2a C+O_(tau)(a^2 log^2 a)>J_B for all sufficiently
small a, at ANY fixed finite tau>0. The ball is not even a radial
diagnostic maximizer, much less a full-class original ground. It may
be an infinite-penalty limit; no finite-tau ball phase is constructed.

### Bubble: the extra quadratic log term has a legal tangent direction

Let b be the entropy-zero L2-normalized conformal bubble from the actual
old sharp source. It has J=K_N, finite V_b>0 and satisfies (4). Its
existing Euler multiplier is affine in L=log b. Choose a nonnegative
smooth radial compact cutoff chi supported over an annulus with a
nonconstant range of L. Project L^2 onto span{1,L} in the measure
b^2 chi dx, and put P=L^2-c_0-c_1 L. Its residual is nonzero.
For h=b chi P,

    int b h=int b L h=0,
    int b L^2 h=int b^2 chi P^2>0.

The bounded compact ratio h/b makes b+s h nonnegative for both small
signs of s. Its exact amplitude/entropy gauges differ only by O(s^2),
because the two first derivatives vanish. Existing constrained
stationarity of J gives J'[h]=0, whereas

    F_tau'(b)[h]=-tau int b^2 chi P^2<0.

Taking the opposite direction increases the value. Thus b is not a
finite-positive-tau maximizer. This compact-shell argument is NOT a
C1 perturbation theorem in the old bubble-weighted chart. No new tail
or all-state inverse follows. Scores of b and B can cross without
either being the new global state. No second well or two ground families
has been supplied by this prescription.

## 6. Exact new Euler/Hessian and tail boundary

At a positive sufficiently regular constrained critical profile f, compact
legal tests give, with L=log f,

    Lcal f=[lambda+eta(L+1/2)+(tau/2)(L^2+L)]f,
    Lcal=-log|D|.

The Hessian of -J+(tau/2)int f^2 log^2 f+lambda(int f^2-1)+eta Ent is

    H_tau=-2 Lcal+2lambda+eta(2L+3)+tau(L^2+3L+1),  (13)

restricted to int f h=int f(L+1/2)h=0, with translations treated separately.
The actual form domain must include int |log f|^2 h^2<infinity as well
as the full transported log form and spatial log terms. One explicit
candidate is U_h in D_S and
int h^2(|log w_0|+|log f|^2)<infinity, using the polarized identity (8).
Closedness/associated-operator passage must be checked before claiming
a spectrum. The log-squared tail multiplier is absent from the old bubble
Euler law; its inherited chart/inverse cannot be reused without a new
tail/domain argument. No C1 family, nondegeneracy or tail asymptotic is
asserted from (13). This is a different operator entrance to classification,
not an automatic sequence of small-tau local refinements.

## 7. Original return and decision that can change

Prediction: a joint-corner limit might create two separated global phases.
Evidence: full fixed-profile calculation (5), finite model bound/attainment
test, original all-choice variance bound (12), and both explicit endpoint
shape exclusions. Judgment update: the proposed endpoint coexistence fails;
the genuinely changed landscape remains, with non-endpoint maximizing
shapes and a possible global classification entrance. No finite-tau
coexistence, forced discontinuous switch or original uniqueness is proved.

The precise remaining GLOBAL return test is a moving-state upper-limit:
for all entropy-gauged original global choices converging strongly in L2,
establish a legitimate full-domain limit and

    limsup log Q_epsilon,tau(f_epsilon)/epsilon^2
                                  <=F_tau(f_limit).  (14)

Fixed regular trials give the opposite recovery comparison. Equation (12)
is the cheap compactness discriminator already addressed, not (14).
Bounded V alone allows rare logarithmic tails and does not justify replacing
the two exponential moments by their Taylor coefficients. Low-frequency
and high-frequency log-form costs, all moment defects and the correct
sphere/domain limit must be retained in (14). Full-class rearrangement/
approximation is also required before promoting A_rad attainment to a
full-class variational result. A tie of the limiting functional still
does not imply two original winners at any positive epsilon: exact
finite-parameter global selection, separated branches and continuity
would need proof. Conversely a model singleton alone does not give an
original local inverse or uniform nonlinear uniqueness. Restoration (7)
must keep both singular physical scales.

Root can now assign a nonauthor to the ACTUAL formulas (2)-(12), the two
shape perturbations and the domain qualifications. If those pass, (14)
is a concrete whole-ground input to assess, rather than replaying the old
score or assuming a second family exists. No numerical producer, parameter
sweep, new theorem import, descendants, Goal/global controls or Lean occurs.
Original_obligation_delta=[]; accepted_theorem_delta=[]; parent OPEN.
