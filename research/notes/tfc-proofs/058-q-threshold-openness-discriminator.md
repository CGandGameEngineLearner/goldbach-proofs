> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Right-hand openness at q=2p: a bounded mechanism discriminator
项目内部证明稿。
Status: ONE BOUNDED AUTHOR DESIGN TEST, with its separately checked
original-profile consumer bound explicitly below. No new admitted macro,
independently reviewed extension, canonical acceptance or Lean is claimed.
The latest explicit user instruction is to finish this current package and
PAUSE. This note completes the dispatched test; no successor is launched.

## 1. Question, input identities and exact applicability boundary

Fix an integer N>=1 and

    0<alpha<min(2,N), 1+alpha/N<p<2,
    q0=2p, qcrit=2Np/(N+alpha), m=N-alpha,
    a=2-p, K=p/a, d=(K-1)m>2alpha.

All parameters except q are fixed. Use the unchanged Gamma-normalized
Riesz kernel, equation coefficients, real L2-intersect-Lq competitor
space and original full-P ground-state predicate. In particular each
ground state has its OWN P=0 and minimizes over the entire real feasible
class. Translation is the only proposed final equivalence.

The test asks whether the reviewed q=q0 SAME-class uniqueness and radial
weighted nondegeneracy have a uniform right neighborhood for ALL original
ground states. A local graph through one state alone would not answer it.

The following entry interface is the ONLY original-profile consumer needed:
for q in some right neighborhood of q0, every original ground state can
be translated to a bounded positive continuous radial nonincreasing u,
with its pointwise continuous potential satisfying

    V=I_alpha(u^p)=f_q(u),
    f_q(t)=t^a+t^(q-p), F_q(V)=[f_q^(-1)(V)]^p.       (E)

No uniform bounds are part of (E). No individual gradient tail, individual
fast tail, kernel estimate or spectral index is part of (E). Those are
not silently imposed on the original definition. The old original-state
consumer below has literal q<=2p scope; its wider algebra is inspected,
but that frozen theorem is NOT relabeled as a q>2p source theorem.

During completion of this bounded note, the separately assigned reader
delivered `large-q-original-profile-applicability.md`, whose COMPLETE
actual proof has now been read here. Its source-dependent informal
disposition is PASS for every original state at finite q>2p, and it
discharges (E), including the required order and exact equation. It also
proves stronger individual tails and a gradient estimate, which this
route does not need as initial premises. The source check explicitly
does not certify this new openness argument, nondegeneracy or uniqueness.
Thus (E) is now supplied by that actual bounded consumer rather than
left as an unverified original-state assumption. The dependence on its
stated sources and review scope remains explicit.

The relevant selected files were actually read, at the following measured
identities. Paths are relative to this run. Whole-source literature searches
and new transitive reviews were not performed for this bounded test.

| Input | Bytes | SHA256 | Actual use/read boundary |
| --- | ---: | --- | --- |
| `attempts/zero-mass-all-index/uniqueness-proof.md` | 22935 | `cb799a0fc3ed0bcd75fdd67838cc793a0c872918101c27dd6adbff3437a6a051` | Complete fresh read; literal intermediate class, its at-most-one conclusion and actual weighted maps |
| `attempts/zero-mass-all-index/peak-and-compactness-proof.md` | 29839 | `f469218f984d121446f4ff60fd1298d6ae2e7a98ad7598eae621f579162dfc07` | Actual Sections 2--3 and 5--8 read; center-moment lemma and exact norm/tail/operator estimates |
| `attempts/zero-mass-all-index/order-and-kernel-proof.md` | 16972 | `d6fd5569f4cedf37de65b92c5dd20aa4510ec82976497c38288720044f316c60` | Complete fresh read; exact q0 class kernel exclusion and actual omega direction |
| `audits/zero-mass-all-index/independent-review.md` | 28971 | `db06b5158f0c8f99475984545df55c6605f5804564cf17f8ce5d95973fe7383f` | Complete actual report read, with truncated batch output followed by the omitted remainder; SAME-class and endpoint assertions assessed there |
| `audits/zero-mass-all-index/verification.json` | 104698 | `ea0e2a570f804ff9b29e43a6fa50590558264e4cd1cd23afe2f098458729b33b` | Selected actual scope/verdict fields: independent scoped proof true, no blocking findings, parent OPEN; not a claim of reading every binding as mathematics |
| `attempts/fractional-threshold/ground-state-variations-and-consumer.md` | 13571 | `0223d330efc3fa1e54e7c0b62622404088bbe90ccd8467f92d8a9efe64e71f9d` | Complete fresh read; full real restoration, own-P algebra, and precise old source-scope limitation |
| `attempts/fractional-threshold-design/optimized-fourth-response-discriminator.md` | 21133 | `3104612c17f977c48624c98a9ec0bc45d764d482e8ff979654e5113b2395445c` | Complete prior read at unchanged bytes; restored Hessian coefficient only, independently paid below with compact density tests |
| `attempts/fractional-threshold-design/large-q-original-profile-applicability.md` | 23543 | `c70f6e6a0aa8ec8852a312f5b3885892aaab8e2645fbe87ba81130c0db5900f9` | Complete fresh read during completion; actual source-dependent bounded disposition supplies (E), without certifying this openness argument |

The actual old report gives PASS_INDEPENDENT_INFORMAL_SCOPED_SOURCE_DEPENDENT
to the frozen old composite. In particular it reviews the following internal
result, stronger in class than the public original-GS statement: at q0 the
class S0 of ALL positive bounded continuous radial integral solutions with
individual two-sided <x>^(-m) tails and exactly one radial weighted eigenvalue
above one has at most one member, and every member has no weighted radial
unit kernel. No minimizer hypothesis is imposed on S0. This is the endpoint
theorem used below. A limit is never called a ground state merely because
its approximants are ground states.

## 2. Uniform upper peaks from the right, without a Lipschitz fiction

Assume (E). Suppose no common peak bound holds in any right neighborhood
of q0. Then there are q_j>q0, q_j->q0, and centered original ground states
with M_j=V_j(0)=||V_j||_infinity->infinity. Put

    ell_j=(M_j/F_(q_j)(M_j))^(1/alpha),
    v_j(x)=V_j(ell_j x)/M_j,
    H_j(t)=F_(q_j)(M_j t)/F_(q_j)(M_j), 0<=t<=1.

The exact normalized Riesz identity gives

    0<v_j<=1, v_j(0)=1,
    v_j=I_alpha H_j(v_j),
    int I_alpha(y)H_j(v_j(y))dy=1.                   (2.1)

There is no need for ell_j to tend to zero. Let b_j=q_j-p and
beta_j=p/b_j<1. With x=u^(q_j-2), inverse differentiation gives

    t F_q'(t)/F_q(t)=p(1+x)/(a+(q-p)x) in [beta_q,K].

Integrating this inequality between M_j t and M_j yields

    0<=H_j(t)<=t^(beta_j), 0<=t<=1.                  (2.2)

The inequality is valid with beta_j<1. It is NOT replaced by H_j(t)<=t,
nor does it provide a uniform Lipschitz bound near zero. On a fixed compact
q interval about q0, beta_j has a positive lower bound beta_min.

For large s the exact inverse identity is

    F_q(s)/s^(beta_q)
       =(1+[f_q^(-1)(s)]^(-(q-2)))^(-beta_q)->1.

This convergence is uniform in that compact q interval: the increasing
inverse tends uniformly to infinity, q-2 is bounded below positively and
beta_q is bounded. Therefore on every [epsilon,1],
H_j(t)->t, since beta_j->1. On [0,epsilon], (2.2) bounds H_j by
epsilon^(beta_min), while t<=epsilon. Hence

    sup_(0<=t<=1)|H_j(t)-t|->0.                      (2.3)

The sources in (2.1) are bounded by one, and their exact center weighted
moments equal one. The actual center-moment lemma in the old peak proof
therefore supplies local uniform bounds and equicontinuity for v_j.
For completeness, split each potential into a bounded compact density
part and an exterior part on a larger ball. On any fixed observation
ball, all derivatives of the exterior kernel are bounded by a constant
times I_alpha(y), so the center moment controls that part. The near part
has the usual local kernel translation modulus: O(t^alpha) if alpha<1,
O(t(1+|log t|)) if alpha=1, and O(t) if alpha>1. Thus every fixed strict
Holder exponent below min(alpha,1) works. No normalized total source mass
or global derivative bound was presumed.

Arzela--Ascoli gives local uniform convergence to 0<=v<=1 with v(0)=1.
Equation (2.3) implies local uniform H_j(v_j)->v directly; a derivative
bound for H_j is unnecessary. Positive-kernel Fatou at every fixed point
gives the integral inequality

    v>=I_alpha v.                                    (2.4)

Continuity and v(0)=1 give positive mass on a fixed ball. Restricting the
right side of (2.4) to that ball yields v(x)>=c<x>^(-m)>0.
Here is a complete all-N exclusion requiring no nonlinear Liouville
source. If v(x)>=c r^(-gamma) for r=|x|>=R, restrict (2.4), for |x|=r,
to 2r<|y|<4r. Then |x-y|<=5r and

    v(x)>=c' r^(-m) r^N r^(-gamma)
          =c' r^(alpha-gamma).

The constant is positive for each fixed gamma, also in N=1, where the
annulus consists of two intervals. Starting with gamma=m and iterating
a finite number of times makes m-k alpha negative. The resulting lower
bound grows at infinity, contradicting v<=1. The case of an intermediate
zero exponent simply requires one more iteration. This excludes (2.4).

Consequently there are delta0>0 and M<infinity such that ALL centered
original states with q0<q<q0+delta0 satisfy V(0)<=M. This is a sequential
contradiction proving one uniform strip bound, not an individual bound
whose constants may escape as q decreases to q0.

## 3. Own feasibility supplies the missing uniform norms and tails

Shrink delta0 if necessary and use its closed compact q range for all
scalar constants. The q0 states themselves already have the old bound;
the following computations also apply to any sequence approaching q0
from the right. Write A2=int u^2, Aq=int u^q, D=int V u^p.
The original equation and original OWN feasibility give

    D=A2+Aq,
    Aq=kappa(q) A2,
    kappa(q)=[N(p-1)-alpha]/[N+alpha-2Np/q]>0.         (3.1)

These identities use finite original-domain integrals. They do not derive
a new Pohozaev law by differentiating a profile whose gradient is unknown.
The denominator has a fixed positive margin near q0, so kappa stays
between fixed positive constants. The uniform inverse on [0,M] bounds
u and rho=u^p uniformly, and the center-moment lemma gives a common local
modulus for V before total source mass is estimated.

By radial nonincrease the exact center formula gives

    V(0)=c_(N,alpha)|S^(N-1)| int_0^infinity
                  r^(alpha-1)u(r)^p dr
          >=c_(N,alpha)|S^(N-1)|u(r)^p r^alpha/alpha.

Since q-2 is bounded positively, outside one common radius R this makes
u^(q-2)<=kappa_min/2. Inside R use the uniform sup bound. Splitting Aq
there and using (3.1) gives

    A2<=C, Aq<=C.

Conversely kappa=Aq/A2<=||u||_infinity^(q-2) gives a common positive lower
peak. The common local modulus and the increasing inverse produce a
fixed inner ball with a uniformly positive source mass. The actual
Riesz integral therefore gives V(x)>=c<x>^(-m) uniformly.

The upper tail proof in old Sections 6--7 has no q<=2p step once these
facts are available. Its finite recurrence is particularly transparent
with fixed p. Radial nonincrease and the L2 bound give u<=C<x>^(-N/2).
Put

    theta=N(p-1)-alpha>0,
    t_j=N/2+j theta/(2a),
    J=first j with p t_j>N.

For j<J, p t_j<=N and

    a t_(j+1)<min(m,p t_j-alpha).

Choose fixed exponents e_j strictly between these sides. The elementary
four-region Riesz bound sends a source O(<x>^(-s)), s>alpha, into
O(<x>^(-e)) for 0<e<min(m,s-alpha). The strict inequality absorbs the
logarithm when s=N. Apply it successively to rho=u^p, then use
V>=u^a. In finitely many steps rho has a common exponent s0>N.
The same kernel split for such an integrable power gives the exact
upper tail V<=C<x>^(-m). Finally the small-V inverse estimates yield

    c<x>^(-m)<=V<=C<x>^(-m),
    u<=C<x>^(-m/a), rho<=C<x>^(-Km),
    W=F_q'(V)<=C<x>^(-d), d=(K-1)m>2alpha.            (3.2)

All constants are common over the original states in a sufficiently
small right strip. The strict inequalities m/a>N, Km>N+alpha and
(K+1)m>2N follow from p>1+alpha/N. The local inverse formulas are
jointly continuous on bounded q/value sets, including F_q'(0)=0;
their small-value bounds F_q(v)<=v^K and F_q'(v)<=K v^(K-1) do not
use convexity or q<=2p.

For any q_j->q0 and original profiles, local compactness and (3.2)
give a subsequence converging to a nonzero positive radial V_*.
Choose N<tau<Km. Local source convergence plus the strict common tail
gives F_(q_j)(V_j)->F_(q0)(V_*) in C_tau and L1. The bounded Riesz
map C_tau->X_m identifies the exact limit equation, with no escaped
source or harmonic remainder. In particular

    V_*=I_alpha F_(q0)(V_*),
    ||V_j-V_*||_(X_sigma)->0 for every 0<sigma<m,      (3.3)

where X_sigma is the real radial continuous weighted sup space.
Both endpoint integrals converge, including the varying q_j integral,
by the common u tail. No minimizing assertion about V_* is required.

## 4. The limit enters the literal SAME class before its kernel is used

For each original profile after (3.2), let H_mu=L2_rad(W dx) and let
T_mu z=I_alpha(Wz). It is unitarily equivalent, via sqrt(W), to the
old actual sandwich T=sqrt(W) I_alpha sqrt(W) on radial L2(dx).
The envelope in (3.2) gives boundedness and compactness without any
monotonicity assumption on W. The relevant elementary estimates are

    ||sqrt(B)I_alpha sqrt(B)||<=sup_x I_alpha B(x),
    sup_x I_alphaB 1_(|x|>R)（原记录索引：x）<=C R^(alpha-d).

Positivity of the normalized Riesz form bounds the cross blocks by
the geometric mean of the two diagonal-block bounds. On a fixed ball
the kernel has finite Schur norm; deleting |x-y|<epsilon costs only
O(epsilon^alpha), after which its bounded compact-product kernel is
Hilbert--Schmidt. This proves the actual compact positive selfadjoint
realization. Local uniform W_j convergence and the common envelope
prove operator norm convergence T_j->T_*. This is the literal argument
of old Section 8; no globally Hilbert--Schmidt singular kernel is claimed.

Here is a fresh upper-index argument valid on the right. Write
phi=V in H_mu, c=2alpha/[(N+alpha)D] and

    Aop=Id-T_mu+c phi tensor phi.

For compact smooth radial z, rho_e=rho+e Wz is positive for both signs
of small e; rho stays unchanged outside the compact support. Its actual
original u_e=rho_e^(1/p) belongs to L2 intersect Lq. The exact restored
functional is J(C,D), with

    C=int [rho^(2/p)/2+rho^(q/p)/q],
    J(C,D)=alpha/(N+alpha) C
                      [2pNC/((N+alpha)D)]^(N/alpha).

Set ell=<phi,z>_mu. Local positivity pays both scalar derivatives and
the finite Riesz cross/self interactions. At the original feasible state,

    C'=ell/p, D'=2ell,
    C''=||z||_mu^2/p, D''=2<z,T_mu z>_mu,
    J_C=1, J_D=-1/(2p),
    D^2J[(x,2px),(x,2px)]=p c x^2.

Thus full-P minimality gives <z,Aop z>_mu>=0. Compact smooth radial z
are dense in H_mu, and phi belongs to H_mu by (3.2), so Aop>=0 on
the whole space. A two-dimensional negative subspace for Id-T_mu would
intersect phi^perp, contradicting this inequality. Therefore each T_j
has AT MOST one eigenvalue above one. No unproved gradient or dilation
domain is needed, and no negative direction for q_j>q0 is assumed.

Norm convergence retains the upper count at the nonzero limit. At q0
the actual vector omega_*=rho_*/sqrt(W_*) belongs to radial L2, and
positive compact cutoffs identify T_*omega_*=sqrt(W_*)V_*. Direct algebra
gives

    <omega_*,(Id-T_*)omega_*>
       =[(2-2p)int u_*^2+(q0-2p)int u_*^(q0)]/p
       =-(2p-2)int u_*^2/p<0.                       (4.1)

All integrals are paid by (3.2). Hence the limit has EXACTLY one
eigenvalue above one. It now belongs to S0, BEFORE its reviewed kernel
theorem is invoked. The reviewed SAME-class result says that all such
limits coincide, whenever any exists, and that their unit kernel is
zero. The old original-GS-only conclusion would not suffice here.

## 5. A genuine two-sided real weighted chart

The old chart theorem was stated only for the relative domain q<=2p.
Its literal conclusion is not quoted outside that domain. Instead check
the actual map on q in an OPEN interval (q0-epsilon,q0+epsilon), with
epsilon chosen so q>qcrit and q>2. For real v define F_q(v)=0 if v<=0.
The scalar map is C1 in v, with F_q'(0)=0, and (q,v)->(F_q(v),F_q'(v))
is jointly continuous on bounded sets. On positive compact intervals
this is the ordinary inverse formula; through zero the uniform bounds

    |F_q(v)|<= (v_+)^K,
    |F_q'(v)|<=K(v_+)^(K-1), 0<=v<=1

pay the assertion on BOTH sides of q0. No q derivative is required.

Choose sigma<m sufficiently close to m so that

    K sigma>N+alpha, (K-1)sigma>2alpha,
    d+sigma>N, d+2sigma>N,

and choose N<tau<K sigma. On a bounded real X_sigma ball the source map
(q,V)->F_q(V) is continuous into C_tau and state-C1, with derivative
h->F_q'(V)h jointly continuous in operator norm. On a compact spatial
ball use uniform scalar continuity; in the exterior the multiplier norm
is bounded by C<x>^(tau-K sigma), tending uniformly to zero. The real
line-segment integral proves the Frechet remainder. These estimates do
not need F_q'' to be positive or even bounded at v=0.

The fixed Riesz map C_tau->X_sigma is bounded and compact by its common
O(<x>^(-m)) output tail, the strict slack sigma<m and local kernel
equicontinuity. Therefore

    G(q,V)=V-I_alpha F_q(V)

is parameter-continuous/state-C1 on a genuinely open two-sided q set,
with state derivative a compact perturbation of identity.

Take any V0 in S0. If h in X_sigma belongs to the kernel of D_VG(q0,V0),
then W0 h is bounded and L1 since d+sigma>N, and sqrt(W0)h belongs to
radial L2 since d+2sigma>N. Compact cutoffs identify its actual unit
kernel equation for T0. The reviewed S0 nondegeneracy therefore gives
h=0. The real compact Fredholm alternative supplies the bounded inverse.
Composing G with this fixed inverse and using derivative continuity gives
one common contraction ball about V0 for ALL q sufficiently close to q0,
on both sides. It contains at most one real weighted solution at each q.

This is a new verification of the map's permitted parameter domain,
not an assertion that a one-sided implicit theorem was already two-sided.
No ground-state property of the local graph, or monotonicity openness in
X_sigma, is needed to identify original states that enter the ball.

## 6. All original states enter, with no hidden existence premise

If S0 is nonempty, let V0 be its unique member. Any sequence of original
states with q_j decreasing to q0 has, by Sections 3--4, a subsequence
converging in the fixed chart norm to V0. Consequently every original
state in a sufficiently small right strip is in the SAME contraction
ball: otherwise choose a sequence of states outside that ball and use
the just-proved compactness to contradict their exclusion. Local inverse
uniqueness then identifies all centered original profiles at the same q.
Applying the same fixed inverse f_q and undoing the two symmetry
translations yields the required translation-only equality.

If S0 is empty, a sequence of original states at q_j->q0 would itself
produce a member of S0, a contradiction. Therefore some right strip
contains no original states, and the at-most-one assertion there is
vacuous. No original ground-state existence theorem or artificial anchor
existence was assumed. Equivalently, a hypothetical sequence of pairs
violating uniqueness always produces its own common S0 limit and the
inverse ball that contradicts that pair sequence.

The same reasoning gives radial WEIGHTED nondegeneracy for all original
states sufficiently close to q0: a contrary sequence with unit eigenvalue
would converge in operator norm to the nondegenerate S0 operator. The
compact spectrum of that operator has positive distance from one, so
such a sequence is impossible. The strict top eigenvalue and the rest
of the spectrum also retain the endpoint index-one gaps. This is a
statement about the actual weighted radial operator, not about a physical
unweighted potential kernel or nonradial translation modes.

Thus, with the explicit original entry (E) supplied by the separately
read bounded consumer, the proposed right-hand strip conclusion DOES
follow by the displayed estimates at author-proof level:
there exists a possibly small and nonexplicit delta(N,alpha,p)>0 such
that all original ground states at each 2p<q<2p+delta have translation
uniqueness and radial weighted nondegeneracy. This is the discriminator's
mathematical output; this additive note is not its admission or independent
acceptance. The earlier source PASS applies only to (E), not to this
entire new extension argument.

## 7. Consistency check: convexity on the actual bounded profile range

There is also a direct local check against the previous all-amplitude
failure. With b=q-p and x=u^(q-2),

    F_q''(V)=p u^(3p-4)
          [a(2p-2)-b(q-2p)x]/(a+bx)^3.               (7.1)

Let U be the uniform u peak bound from Section 2 on some preliminary
right strip q<=qmax. On the ACTUAL range 0<u<=U,
b u^(q-2)<=bmax max(1,U^(qmax-2))=:C_U. Choosing

    0<delta<a(2p-2)/(2 C_U)

in addition to that preliminary strip makes the square-bracket numerator
at least a(2p-2)/2>0. Thus F_q'' is positive at all strictly positive
values visited by these profiles, even though for every fixed q>2p it
eventually becomes negative at arbitrarily large amplitudes. The uniform
peak proof is what makes this observation meaningful. No positive lower
bound for F_q'' at V=0 is asserted; it can vanish or diverge there.

This supports local consistency but is not substituted for the completed
all-state entry into the inverse ball. The old frozen kernel theorem had
a displayed q<=2p range, and it is not invoked directly at q>2p merely
because (7.1) happens to have a favorable sign along the actual profile.

## 8. Prediction, evidence, judgment and the explicit pause

Prediction: the sharp failure of global inverse convexity at q>2p might
be an all-amplitude obstruction rather than an immediate obstruction to
uniqueness of actual ground states just to the right of q=2p.

Evidence: high-peak sequences normalize to a bounded nonzero v>=I_alpha v,
excluded by an elementary all-N annular iteration. This passage uses
elasticity and uniform continuity, not a false normalized Lipschitz bound.
Own-P identities and the old strict-loss tail estimates then give compactness
of EVERY original sequence. The full restored Hessian pays the upper index;
the exact q0 omega direction pays the lower count BEFORE the SAME-class
endpoint theorem is used. The real weighted map has a genuinely two-sided
parameter domain, and compactness puts all states into one local inverse
ball. The bounded-amplitude convexity check agrees with this mechanism.

Judgment: the proposed local-strip mechanism is viable, with the actual
source-dependent author argument above and no identified internal compactness,
index, endpoint-class or chart-domain gap. It does not treat arbitrary
large q, supply an explicit strip width, or import a GS-only anchor into
a larger class. The separate source/domain PASS has now paid (E), but
has not reviewed this new strip argument. No new public theorem or
independent extension PASS is registered by this note. The remaining
mathematical acceptance work would be an independent review of this
bounded extension if later selected, not another formal inverse
calculation or free multi-annulus moment test.

The current user instruction overrides the earlier prospective continuation:
finish this package, then PAUSE and report. No distinct successor is selected
or executed, no macro admission or enlarged ledger is created, and no Lean
is run or prepared. Only this additive note is written; all frozen inputs,
canonical records and the existing root index remain unchanged.
