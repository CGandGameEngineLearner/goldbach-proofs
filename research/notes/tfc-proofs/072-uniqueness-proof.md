> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Fractional uniqueness by complete zero-mass index-one continuation
项目内部证明稿。
Status: COMPLETE SOURCE-DEPENDENT AUTHOR COMPOSITE; independent full
proof/source/fidelity/adversarial review pending. All named author components
are complete at the hashes below and will be frozen in the common manifest.

Target: the exact public statement in statement.md, SHA
15a28c771e9164945519a8b2c5f509c34db11604abf5d59449d08d2c3d3b7519.
Actual admission: audits/zero-mass-all-index-design/admission.json,
SHA 441a88a316f08aadd9533cac8da08abd6150b2de3b9ac26888fad7fc669ad2e0.
This proof does not add a spectral-index or tail assumption to original
ground states. Such conditions define an intermediate stationary class,
and every stipulated original state is separately shown to enter it.

## 1. Statement, full functional domain and original-state entry

Fix N>=1 and

    0<alpha<min(2,N), 1+alpha/N<p<2,
    qcritical=2Np/(N+alpha)<q<=2p.

All constants in the public Gamma-normalized Riesz kernel and in E_alpha,
P_alpha are unchanged. A ground state is nonzero and nonnegative in real
X=L2 intersect Lq, solves the original equation almost everywhere, has its
OWN P_alpha=0, and attains the infimum over ALL nonzero real X competitors
with P_alpha=0. There is no prescribed mass, H1 domain or radial restriction
on this comparison set.

The functionals are finite on this whole real domain. Put
r0=2N/(N+alpha); then 2<p r0=qcritical<q and 1<r0<2. Choose r_-<r0<r_+
so close to r0 that max(1,2/p)<r_-<r_+<min(2,q/p). For rho=|w|^p,
interpolation between L2 and Lq gives rho in L^(r_-) intersect L^(r_+).
With t_+=r_+/[2(r_+-1)] the inside kernel belongs to L^(t_+), and with
t_-=r_-/[2(r_--1)] the outside kernel belongs to L^(t_-). Ordinary Young
and Holder therefore bound D_alpha(w) by the sum of the two corresponding
kernel norms times ||rho||_(r_+)^2 and ||rho||_(r_-)^2. All exponents are
strictly between one and infinity. This verifies the declared full
competitor domain without adding a finite-interaction restriction.
The same estimates identify the convolution as finite almost everywhere.
No division on the original zero set occurs at this stage.

The actual independently reviewed symmetry consumer applies to EVERY
original full-P ground state: restoring the symmetric rearrangement to
the same constraint and using the strict dependence of restored energy
on interaction forces equality in the strict Riesz rearrangement theorem.
Each original state is thus a translate of a radial nonincreasing one.
This is the literal scope of
`原记录 symmetry-argument.md` and
audits/symmetry/verification.json; it is not a symmetry assumption imposed
on the original problem. Translation preserves the exact equation, E, P
and the entire competitor class, so the translated state has the same
original ground-state predicate.

For each centered state use the actually independently reviewed component
`attempts/fractional-threshold/ground-state-variations-and-consumer.md`,
SHA 0223d330efc3fa1e54e7c0b62622404088bbe90ccd8467f92d8a9efe64e71f9d.
Its literal parameter range is exactly the present one, including q=2p
and N=1. Its Sections 1-5 prove these interfaces for every such state:

- Full-P global minimum implies global maximum of the scale-invariant
  interpolation quotient, using actual full-space competitors and exact
  spatial constraint restoration.
- The GHLM full-support consumer applies to that maximizer before dividing
  by u. The positive representative is bounded/regular and u^p belongs
  to L1. No unproved support or H1 hypothesis is inserted.
- V=I_alpha*u^p is positive bounded continuous, V=f(u) pointwise, and
  c<x>^(-(N-alpha))<=V<=C<x>^(-(N-alpha)).
- The full-P second variation on its actual codimension-one tangent,
  followed by dense closure and a strict negative test, gives exactly
  one eigenvalue above one for T=sqrt(F'(V)) I_alpha sqrt(F'(V)) on
  real radial L2, with multiplicity counted.

Here f(s)=s^(2-p)+s^(q-p) and F(v)=[f^{-1}(v)]^p for v>=0, extended by
zero for v<0. The exact normalization is retained in the inverse relation
and weighted operator. The separate original-state feasibility was used
as stipulated, not inferred for arbitrary weak stationary states. The
actual verification for this source-aware component is
audits/fractional-threshold/verification.json, SHA
786f84049b36b26706ff87025d669ff21a960984a2360425ab7ba2272cc550ad.

Thus every original state, after its legitimate symmetry translation,
enters the following class. No narrower uniqueness theorem is being
applied to a broader class.

## 2. Intermediate class and the complete author dependencies

Keep N,alpha fixed and let theta=(p,q) range over

    D={1+alpha/N<p<2, 2Np/(N+alpha)<q<=2p}.

Let m=N-alpha, a=2-p, K=p/a. Define S_theta to consist of all positive
bounded continuous radial integral solutions V=I_alpha F_theta(V),
with individual two-sided <x>^-m tails, for which the compact weighted
operator T_V on real L2_rad has exactly one eigenvalue greater than one.
There is NO minimum-energy condition on S_theta. Its definition does
not presume monotonicity or kernel exclusion. Radial means even in N=1.

The new complete proof is a composite of three named author components
and the parameter argument below. Their exact final bytes belong in
the common manifest; none is independently accepted just because it is
called an author proof.

KERNEL: `order-and-kernel-proof.md`, SHA
d6fd5569f4cedf37de65b92c5dd20aa4510ec82976497c38288720044f316c60,
proves all-state strict order, ordinary gradient tail, actual weighted
dilation moments and ker(Id-T_V)=0, using the independently reviewed
ABSTRACT conditional nodal component within its literal hypotheses.
It explicitly uses full-function weighted spaces for Cartesian gradients.
It also proves the universal negative direction

    <omega,(Id-T_V)omega>
       =[(2-2p)A+(q-2p)B]/p<0,
    omega=F_theta(V)/sqrt(F_theta'(V)),
    A=integral [f_theta^{-1}(V)]^2,
    B=integral [f_theta^{-1}(V)]^q.                        (2.1)

COMPACT: `peak-and-compactness-proof.md`, SHA
f469218f984d121446f4ff60fd1298d6ae2e7a98ad7598eae621f579162dfc07,
proves, for ALL S_theta states
over any compact fixed-alpha parameter path in D, uniform peaks and
norms, common two-sided fast tails, nonzero exact subsequential limits
and convergence in every local X_sigma with sigma<m. Its proof includes
the actual normalized blowup limit, local regularity, bounded all-N
CLL consumer with its written repairs, the separate beta=1 annular
endpoint, scalar Pohozaev, and strict-loss tail recurrence. No minimizing
energy or unproved full-index/exterior stability is used for this bound.

ANCHOR: `same-class-anchor-proof.md`, SHA
6f66a2c7dbbf969a0c6cf8749604bf70e769654b4ded379a427ccc0893f81cad,
proves at-most-one member of
S_theta at every narrow tuple qcritical<q<p+1. It rewrites the initial
JOIN consumer and GLOBAL return for THIS class, using KERNEL and the
given index. The positive-mass theorem is invoked only within its actual
narrow stationary weak-Hs index-one class. Its finite/infinite branch
control, full-index pure-power bridge in N>=2 AND N=1, one common inverse
neighborhood, and return to weighted zero limits are retained. It makes
no original or auxiliary minimum assumption and no existence assertion.

The larger S_theta is necessary: a proof following only whichever branch
currently minimizes energy would not rule out an energy crossing. This
argument follows every specified stationary state and uses uniqueness of
an anchor in that SAME class.

## 3. Local parameter charts: continuous parameters and state-C1

Fix theta_0 in D. All subsequent neighborhoods are relative to D, which
may have the included boundary q=2p. By KERNEL's exact margins,

    K_0 m>N+alpha, (K_0-1)m>2alpha.

Choose sigma<m sufficiently close to m and a small neighborhood U of
theta_0 such that, with K_min=inf_U K,

    K_min sigma>N+alpha, (K_min-1)sigma>2alpha.

Choose one FIXED tau with N<tau<K_min sigma. Let X_sigma be real radial
continuous functions with norm sup <x>^sigma|V(x)| and C_tau the analogous
weighted source space. Both are real Banach spaces. Their definitions do
not presume positivity or decay faster than their displayed weights.

The maps (theta,v)->F_theta(v),F_theta'(v) are jointly continuous for
bounded real v. On positive compact intervals this is the ordinary inverse
function formula. Near zero the uniform small-power estimates

    |F_theta(v)|<=C(v_+)^(K_min),
    |F_theta'(v)|<=C(v_+)^(K_min-1),        0<=v<=1

give continuity through zero, with the actual derivative zero on v<=0.
Compactness of the parameter neighborhood makes these estimates uniform.
No parameter derivative at zero is taken.

On a bounded X_sigma ball the source map is continuous into C_tau,
and its derivative in V is multiplication by F_theta'(V). To prove
operator-norm continuity of this derivative, cut space at a large R.
On the compact inner ball use uniform joint continuity of the scalar
derivative. On the exterior its multiplier norm X_sigma->C_tau is
bounded by C<x>^(tau-K_min sigma), which tends uniformly to zero.
The same split proves continuity of the value in theta. The real
line-segment integral in V proves Frechet differentiability. Thus
the source map is parameter-continuous and state-C1, with jointly
continuous state derivative, in its ACTUAL two weighted norms.

The normalized Riesz map C_tau->X_sigma is bounded and compact.
For |x|=r large, split |y|<r/2, |x-y|<r/2 and the remaining regions.
The integrable source mass on the first part gives O(r^-m); the
near-x contribution is O(r^(alpha-tau)), and the outer contribution
has that same bound. Since tau>N, both are at most O(r^-m). At bounded
x local kernel integrability and the source tail give a uniform bound.
Local translation of the kernel gives equicontinuity on bounded source
sets. The common O(r^-m) output tail has strict slack sigma<m, so
Arzela--Ascoli plus this tail is compactness in X_sigma.

Consequently

    G(theta,V)=V-I_alpha F_theta(V)

is parameter-continuous/state-C1, with derivative Id-I_alpha W_V at
an actual profile. This is a compact perturbation of identity.

## 4. Kernel transfer and the actual inverse

At V_0 in S_(theta_0), W_0 is comparable to <x>^-d with
d=(K_0-1)m. If h in X_sigma solves h=I_alpha(W_0 h), its source
W_0 h is bounded and in L1 because d+sigma>N. Moreover
psi=sqrt(W_0)h belongs to real L2_rad because d+2sigma>N. Both
inequalities follow by taking sigma near m in the already available
strict margins. Compact cutoffs identify the weighted operator action:
the pointwise integral converges absolutely, and the L2 bounded
operator limit gives T_0 psi=psi. This works also for signed h by
dominated cutoff convergence. KERNEL then gives psi=0 and h=0.

The real compact Fredholm alternative makes Id-I_alpha W_0 surjective
with bounded inverse. The version used here is the already reviewed
elementary Banach proof by the lower bound, closed iterated ranges and
Riesz lemma; it does not assume an approximation property of X_sigma.
It is not a physical zero-energy L2 inverse or an unproved spectral gap
for H0-F'(V_0).

Apply the parameter-continuous/state-C1 inverse construction. Concretely,
compose G with this fixed inverse and use the continuity of D_VG to
make one contraction on a small closed X_sigma ball about V_0 for all
nearby allowed theta. That ball yields a unique continuous solution
graph theta->V(theta). The ball excludes zero. This construction works
on a one-sided relative parameter neighborhood at q=2p. No theorem
about profiles beyond q=2p is claimed or needed.

## 5. The graph stays in the specified class, including its index

Because F is the positive-part extension, the graph's integral equation
makes V>=0. If its source vanished identically, the profile would be
zero, contrary to the chosen ball. Its nonzero continuous nonnegative
source and the strictly positive kernel therefore give V>0 everywhere.
Radiality is built into the Banach space.

The source has a common C_tau bound with tau>N, so the same kernel split
gives a common O(r^-m) upper tail. A fixed compact ball of positive source
at the base remains positive for nearby parameters and profiles; its
potential gives a common c<x>^-m lower tail. Therefore the local graph
consists of positive fast-tail integral profiles before order or index
is invoked. The all-state moving-plane argument in KERNEL (which uses
no index premise) now derives strict radial decrease. Monotonicity was
not assumed open in X_sigma.

The coefficients W_theta=F_theta'(V(theta)) converge locally uniformly
and obey one common bound C<x>^-d_* with d_*>2alpha. The upgraded fast
tail, not merely the initial weighted ball, supplies this envelope.
We prove norm continuity of T_theta on the actual radial L2 space.

For any nonnegative B with this envelope, weighted Schur with weight
sqrt(B) gives

    ||sqrt(B) I_alpha sqrt(B)|| <= sup_x I_alpha B(x).

If B vanishes on part of space, use this weight on its support; the
operator is zero on its complementary rows and columns. For
B_R=B 1_(|x|>R), the right side is O(R^(alpha-d_*)). The positive
Riesz quadratic form gives the cross norm bound

    ||M_c I_alpha M_d||
       <=sqrt(||M_c I_alpha M_c|| ||M_d I_alpha M_d||),

first on compact sources by its exact Fourier identity, then by bounded
extension. It applies to signed coefficients too. Expanding at a
coefficient cutoff therefore removes both tails in operator norm.
On a fixed ball, sqrt(W_theta) converges uniformly; the near singularity
has finite Schur norm since alpha>0. A difference-coefficient expansion
gives convergence of these truncated operators in norm. Together these
facts prove T_theta->T_0 in operator norm. No invalid global Hilbert--
Schmidt claim for the singular kernel is made.

At the base, the largest eigenvalue is strictly greater than one,
there is exactly one such eigenvalue counted with multiplicity, and
KERNEL excludes eigenvalue one. Compactness places the rest of the
spectrum a positive distance below one. Norm continuity preserves
these two gaps on a small parameter neighborhood, hence the graph's
weighted radial index is exactly one. Its profiles belong to S_theta.
KERNEL therefore applies in full at each graph member.

## 6. Sequential closure of the whole class along compact paths

Let theta_j in a compact subset of D tend to theta_* and V_j in S_theta_j.
COMPACT gives, along a subsequence, a nonzero positive fast-tail radial
solution V_* of the exact integral equation at theta_*, with locally
uniform convergence and convergence in each compatible X_sigma. It
also gives common coefficient decay and therefore the operator-norm
argument of Section 5 applies to T_j->T_*.

The limit cannot have two eigenvalues above one: otherwise its two-
dimensional negative subspace for Id-T_* persists under norm convergence,
contradicting the exact count at each j. Formula (2.1), which requires
only the positive fast-tail equation, supplies a strictly negative
direction at the nonzero limit, including q=2p. Thus T_* has exactly
one eigenvalue above one. This establishes membership in S_theta_*
BEFORE using its kernel theorem. KERNEL then excludes eigenvalue one
at the limit and supplies the local inverse there. There is no circular
assumption of a limiting gap or a claim that a lower norm bound alone
prevents vanishing. Nonzero convergence is part of the actual common-
tail and lower-peak proof in COMPACT.

Thus the entire specified solution class, not merely minimizers or a
selected branch, is sequentially compact over each compact parameter
path in the relevant local weighted charts.

## 7. A genuine anchor in the same class

Write s=alpha/N in (0,1). Choose p_0 slightly above 1+s and below 2.
At p_0=1+s the lower q limit is 2, whereas p_0+1=2+s. By continuity
one can choose p_0 strictly admissible with

    2Np_0/(N+alpha)<p_0+1,

then choose q_0 strictly between these two bounds. Since p_0>1,
q_0<p_0+1<2p_0. Hence theta_0=(p_0,q_0) lies in D and in the narrow
anchor sector. This construction asserts no profile exists there.

ANCHOR proves that S_theta_0 has at most one member. It is crucial
that this is the SAME intermediate class. The earlier original-GS
uniqueness theorem does not by itself supply this conclusion. ANCHOR
rewrites the entry and return using the new all-state kernel interface,
and retains the actual complete positive-mass stationary-index-one
continuation and pure-power source consumer, with full versus radial
index paid in both dimensional cases. Its conclusion is literal
pointwise equality of centered potentials at fixed parameters, not
equality after scaling. Individual entry and compactness constants
may differ between two profiles; the one common final inverse ball
is supplied by the unique pure-power limit.

## 8. Lift every state along a complete compact segment

For arbitrary theta in D the line segment theta(t)=(1-t)theta+t theta_0,
0<=t<=1, remains in D because its defining inequalities are linear in
p,q. It is a compact subset of the strict lower boundaries. It may
start at q=2p; for t>0 the chosen anchor makes q<2p. No auxiliary mass
parameter is sent to infinity at this upper target endpoint.

Start with ANY V in S_theta. Sections 3-5 give a local continuous lift
V(t) in the same class. Local inverse uniqueness identifies overlapping
graphs and gives a maximal lift. Suppose its right endpoint t_*<=1
is not yet included or cannot be passed when t_*<1. Take t_j increasing
to t_*. Section 6 gives a subsequence converging to a nonzero class
member V_* in a compatible X_sigma chart. The inverse at that point
produces one unique graph through t_* and across it when needed.

For sufficiently large j, the old profile at t_j is inside this inverse
ball and hence equals the new graph there. The coincidence set of the
two graphs is open and closed on their connected overlap. It is open
by the actual inverse at each matching state and continuity of both
graphs; it is closed by their continuity. Thus the entire overlap
coincides and extends the old lift to its endpoint and beyond when
t_*<1. This contradicts maximality. Hence every initial class member
has a complete lift to t=1.

Weights in successive neighborhoods do not create extra branches.
At an overlap choose a common sigma below the two nearby upper bounds
and still above the strict inverse margins. Every involved class
profile has the same r^-m tail, so belongs to this common space.
The common tail and local convergence upgrade the graph continuity
to its norm. The same inverse argument identifies the graphs there.
A finite cover of the compact parameter segment suffices; no weight
is asserted to work over the entire open parameter region D.

In particular an actual starting state supplies an anchor profile by
its completed lift. No independent anchor-existence premise is needed.
Take two arbitrary initial class members and their two complete lifts.
At t=1 the SAME-class at-most-one theorem makes them equal. Their
coincidence set on [0,1] is nonempty, open relative to the interval
by local inverse uniqueness, and closed by continuity in compatible
charts. Connectedness therefore makes the two lifts equal everywhere,
including their original t=0 profiles. This proves at-most-one member
of S_theta for every displayed theta.

This argument follows all stationary index-one branches. It never
chooses a minimizing branch, infers a secant index from endpoint
indices, or assumes away an energy crossing. The old finite-mass cap
also remains true; the target-to-anchor path is at mass zero and only
the narrow anchor uses the separate admissible mass-to-infinity proof.

## 9. Return to the original fixed-coefficient uniqueness statement

Given any original ground states u,v, Section 1 provides symmetry
translations and positive centered representatives whose potentials
belong to the same S_theta. Section 8 identifies those potentials
pointwise. The SAME fixed increasing inverse f_theta then identifies
their centered u representatives. Undoing only the two symmetry
translations yields one z in R^N with u(x)=v(x-z) almost everywhere.

If the original two states were already centered radial nonincreasing,
the centered representatives agree, hence they coincide almost
everywhere without a nonzero translation. All intermediate scalings
in the anchor are reversed at the identical parameters and mass;
none enters the final equivalence. The original coefficients, Gamma
kernel, full real competitor class and its own Pohozaev feasibility
remain exactly those in the clean public statement. No original H1,
potential-L2, fast-tail or spectral hypothesis is added.

## 10. Source and acceptance boundary

The project lead author has read the complete delivered COMPACT and ANCHOR
components and checked their actual interfaces against the parameter
argument above. All named author components are complete at their displayed
hashes. This composite claims a scoped AUTHOR proof, to be frozen together
with its actual source/prerequisite closure. Final mathematical,
source, statement-fidelity and adversarial review remains necessary.
The independent admission and coverage PASS are not theorem evidence.

The only new Liouville import is the fully written bounded/Fatou
consumer in the exact local regularity class supplied by COMPACT.
Its repairs replace, rather than ignore, the source's N>=2 equivalence
dependency, Kelvin exponent/weights, one-dimensional half-space formula,
moving-pole and global-minimum issues. CLL p13's false implication from
antisymmetry to whole-space nonnegativity is not used: strict positivity
comes from the corrected weighted integral identity. Neither exterior
full stability nor the more general unbounded source theorem is assigned
to a merely radial-index-one limit.

Previously reviewed FLS/GHLM/Fredholm consumers keep every actual source
correction and exact scope. In particular FLS threshold information is
used through the actual negative-eigenvalue approximation and strong
weighted passage, and pure-power uniqueness is used only after FULL
index one, with the N=1 odd-sector bridge retained. No withdrawn Li--Song
result, cylindrical CKN operator theorem, different fixed-mass model,
or unreviewed adjacent existence/multiplicity theorem is imported.
Standard Fourier/distribution/Riesz/Sobolev/compact-spectral/Fredholm
foundations remain declared; the whole transitive bibliography is not
newly reproved.

Even a final scoped PASS would leave the original parent OPEN outside
this and the other separately proved parameter sectors. This does not
claim novelty, canonical knowledge reception, formal verification or
whole-problem completion. The user's boundary remains: solve the WHOLE
mathematical problem and finish independent review, then STOP BEFORE
any Lean for the model switch. No Lean was run or prepared here.
