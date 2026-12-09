> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Original ground-state uniqueness through an auxiliary massive branch

Author: TFC project records, 2026-09-10.
Status: COMPLETE AUTHOR CANDIDATE; independent composite review pending.
Exact target: statement.md. This file does not grant mathematical acceptance,
parent completion, novelty or Lean credit. Every dependency identified below
must be frozen with its actual proof and independent review before acceptance.

## 1. Scope, normalization and component interfaces

Fix N>=1, 0<alpha<min(2,N), (N+alpha)/N<p<2 and
qcrit=2Np/(N+alpha)<q<p+1. Put s=alpha/2, H0=|D|^alpha, with unitary
Fourier multiplier |xi|^alpha and the original Gamma-normalized inverse
I_alpha. All energy spaces below refer to the AUXILIARY POTENTIAL V, not
to an extra regularity hypothesis on the original u.

For t>=0 define f(t)=t^(2-p)+t^(q-p), F(v)=f^(-1)(v)^p and
H(v)=integral_0^v F(t)dt. Extend F by0 for v<0 and extend H by its
primitive, also0 there. This is a C1 real F and a C2 primitive because
F'(0)=0. Let X=H^s_rad(R^N) over the reals, with its ordinary inhomogeneous
norm, and X'=H^(-s)_rad. These spaces are not imposed at auxiliary mass0.

The two new sibling components have distinct responsibilities:

- zero-mass-entry.md: from EVERY original centered full-P ground state,
  construct a continuous weighted branch at lambda>=0. At positive small
  lambda it is nonzero, positive, in H^alpha, and has radial negative
  Morse index1. The original endpoint may not be in L2. All zero-energy
  inverses, nonlinear maps and counts are in the exact spaces stated there.
- massive-kernel-and-identities.md: for actual nonzero nonnegative centered
  radial Hs solutions of H0V+lambda V=F(V), lambda>0, prove boundedness,
  strict radial decrease, massive tails, regularity and legitimate scalar
  Pohozaev/moment identities. With radial negative index1, prove trivial
  radial L2 kernel of H0+lambda-F'(V), with its actual selfadjoint domain.

At original mass0 the earlier independently reviewed fractional-threshold
composite supplies the exact weighted radial kernel and original full-P
index1 result. The all-minimizer strict-Riesz-equality consumer supplies
symmetry modulo one translation for EVERY original ground state. Their
exact source corrections and audits are retained in the final binding
closure. Neither is silently upgraded to a larger stationary-solution class.

The argument below proves the remaining finite/infinite continuation,
source-anchor and return consumers, conditional until these sibling
components have completed their required independent review.

## 2. Scalar identities and a uniform subcritical remainder

Set a=2-p, b=q-p, h=q-2=b-a, beta=p/b, eta=h/b, and nu=beta-eta=2/b-1.
The sector gives 0<a<b<1 and

    1<nu<beta<p/a,
    beta+1<2star:=2N/(N-alpha).

The latter is exactly q>qcrit. If V=f(u), then

 F(V)/V^beta=(1+u^(-h))^(-beta),
 F'(V)/(beta V^(beta-1))
   =[(1+(a/b)u^(-h))(1+u^(-h))^(beta-1)]^(-1).

Consequently 0<F(V)<V^beta and 0<F'(V)<beta V^(beta-1) for V>0.
The first ratio is strictly increasing, and integration implies

    H(V)<=V F(V)/(beta+1).                              (2.1)

The inverse differentiation formula gives
VF'(V)/F(V)=p(1+x)/(a+bx)>beta>1, where x=u^h. These inequalities also
hold in their non-strict zero/negative extensions where needed.

Write g(V)=F(V)-V_+^beta. For large positive V, put t=u^(-h); then
t=V^(-eta)(1+t)^eta=V^(-eta)+O(V^(-2eta)), and the two displayed
ratios give |g(V)|<=C V^nu and |g'(V)|<=C V^(nu-1). Near0 the bounds
follow from |g|<=V^beta and |g'|<=beta V^(beta-1), since beta>nu>1.
A compact intermediate interval costs a finite parameter constant. Thus
these are GLOBAL absolute bounds. For mu>0 define

    F_mu(z)=mu^(-beta)F(mu z),
    H_mu(z)=mu^(-beta-1)H(mu z).

For all real z,

 0<=F_mu(z)<=z_+^beta,
 |F_mu(z)-z_+^beta|<=C mu^(-eta)z_+^nu,
 |F_mu'(z)-beta z_+^(beta-1)|<=C mu^(-eta)z_+^(nu-1).    (2.2)

There is no uniform RELATIVE power approximation over all z>0. Only the
absolute bounds(2.2), whose lower power is strictly superlinear, are used.

## 3. Actual positive-mass local maps and index preservation

For lambda>0 consider G(lambda,V)=H0V+lambda V-F(V) from R_+ x X to X'.
The embedding X into L^(beta+1) is continuous because2<beta+1<2star.
The growth |F'(t)|<=C|t|^(beta-1) gives a continuous Nemytskii map
F:L^(beta+1)->L^((beta+1)/beta), whose Frechet derivative is F'(V)z.
To check differentiability, write the integral of the scalar derivative
along V+tz, apply Holder, and use continuity of
V->F'(V) in L^((beta+1)/(beta-1)); the latter follows by approximation
with bounded simple functions and uniform integrability under the same
polynomial growth. Thus G is genuinely C1 into X', including perturbations
negative far from a positive profile. No positive cone interior is presumed.

At an actual profile V, the massive component supplies bounded
W=F'(V) with W tending to0. Multiplication by W is compact X->X': for a
bounded weakly convergent Hs sequence, local Rellich compactness gives
strong L2 on each ball, and the exterior bilinear form is bounded by
||W||_(Linf exterior)||z||2||test||2. Cut off the exterior and then enlarge
the ball. Hence L=H0+lambda-W is a Fredholm compact perturbation of the
isomorphism H0+lambda:X->X'. A form-kernel element is in L2 and satisfies
H0z=(W-lambda)z in L2, so it belongs to H^alpha and is an actual L2 kernel
element. The massive kernel theorem therefore makes L a bounded isomorphism
whenever the radial index is1. The Fredholm alternative used here is the
same complete identity-minus-compact Banach theorem already consumed by
the weighted join, not a new range assumption.

The implicit function theorem gives a locally unique C1 X graph. Every
nonzero solution on that graph is nonnegative from the F+ resolvent equation;
the massive component gives strict positivity and radial decrease. Radial
index1 persists locally. One detailed way to see this is to conjugate forms
by the fixed isomorphism (H0+lambda0)^(1/2) at the center of the graph.
The resulting bounded selfadjoint operators on L2 vary in operator norm,
by C1 continuity X->X'. At the initial point there is one strictly negative
direction, no zero spectrum, and a positive lower bound on its orthogonal
complement, since it is identity minus compact and invertible. A norm
perturbation smaller than both gaps preserves exactly one negative direction
and invertibility by the two complementary min-max bounds. This is a
positive-mass form argument, not continuity across zero essential spectrum.

The weighted entry component gives X continuity on any compact positive
lambda interval on its initial branch, by the actual uniform massive tail
and the equation. It consequently agrees locally with this implicit graph.
No Hs implicit theorem is evaluated at the potentially non-L2 mass0 endpoint.

## 4. Energy bounds along each actual branch

For an actual profile put T=|| |D|^(alpha/2)V||2^2 and M=||V||2^2.
The massive component proves, with the necessary scalar domains,

 T+lambda M=integral V F(V),
 (N-alpha)T/2+Nlambda M/2=N integral H(V).

Therefore J_lambda(V)=T/2+lambda M/2-integral H(V)=alpha T/(2N).
Combining the two identities with(2.1) gives

 lambda M<=C_beta T,
 C_beta=[2N-(N-alpha)(beta+1)]/[N(beta-1)]>0.             (4.1)

On the ACTUAL C1 X graph, the action is C1 and its V derivative vanishes,
so dJ_lambda(V_lambda)/dlambda=M/2. It follows that

    T'=N M/alpha <= [N C_beta/(alpha lambda)]T.          (4.2)

Thus T and M are bounded on every compact positive lambda interval along
each branch. The constants may depend on its starting state. No auxiliary
minimizing property has been used or asserted.

## 5. Uniform boundedness and strong compactness of relevant families

We give the actual sequence argument, needed at both ends of continuation.
Let lambda_j lie in a compact positive interval and V_j be positive radial
nonincreasing solutions with a uniform Hs bound. The same proof applies
to mass1 with F_mu_j in place of F. Start from a uniform L^2star bound.
Choose one fixed tau with

    (beta-1)/2star<tau<alpha/N.

The local Riesz bound and integrable massive far tail give a uniform
L^(1/(1-tau)) norm for G_lambda_j. If x=1/k is the current reciprocal
integrability exponent, Young applied to F(V)<=V^beta gives the next
reciprocal beta x-tau when positive. Starting from x0=1/2star, these
reciprocals decrease strictly and after finitely many steps reach
x<alpha/(N beta). The source is then in some L^r with r>N/alpha, and
Holder with the strict admissible kernel exponent gives L-infinity.
If a proposed reciprocal becomes nonpositive, the preceding x was already
below tau/beta<alpha/(N beta), so the boundedness step applies instead.
All source exponents during iteration exceed1; no endpoint strong Young
claim is inserted. All constants depend only on the family bound and the
fixed compact positive mass interval. This works also in N=1.

Uniform equicontinuity follows from
||V(.-h)-V||inf<=||G_lambda(.-h)-G_lambda||1||F(V)||inf.
The kernel family on a compact positive mass interval is compact in L1:
positivity and the heat representation give
||G_lambda-G_lambda'||1=|lambda^(-1)-lambda'^(-1)|. Uniform translation
continuity follows by a finite cover in L1. The scaled family uses one
fixed kernel G1 and the same nonlinear bound.

Radial nonincrease and the L2 bound give V_j(r)<=Cr^(-N/2). Outside one
common ball, F(V_j)<=lambda_j V_j/2. The actual comparison identity gives

    V_j<=G_(lambda_j/2)*[F(V_j)1_(B_R)]
        <=C(1+r)^(-N-alpha).                            (5.1)

For the normalized family use F_mu_j<=V_j^beta and lambda_j=1. The far
kernel constants are uniform, either from the fixed-order source bound
and G_lambda(x)=lambda^(N/alpha-1)G1(lambda^(1/alpha)x), or directly from
the exact positive heat representation. This establishes a common L1 tail;
it is stronger than an unproved claim of compact radial Sobolev embedding.

Arzela-Ascoli on successive balls and(5.1) give, along a subsequence,
local uniform convergence and strong L^r convergence for EVERY finite
r>=1. If lambda_j tends to a positive lambda_*, then F(V_j) tends to
F(V_*) in L2 by local convergence and the common V_j^beta majorant.
The massive multiplier is continuous in norm L2->H^alpha on a compact
positive interval, so V_j tends strongly to V_* in H^alpha and in X.
For mu_j->infinity, (2.2) instead gives F_mu_j(V_j)->V_*^beta in L2,
and the fixed mass1 resolvent gives the same strong convergence. The limit
solves respectively the finite-mass or pure-power equation.

The limit is nonzero for an explicit reason. On each family Nehari and
Sobolev give, with S_j=T_j+lambda_j M_j,

    0<S_j<=integral V_j^(beta+1)<=C S_j^((beta+1)/2).

Thus S_j is bounded below by a positive constant. If the limit were zero,
the proved strong L^(beta+1) convergence and the first inequality would
force S_j->0, a contradiction. A lower norm bound by itself would not
exclude a vanishing weak limit. The actual resolvent gives strict positivity
of the nonzero nonnegative limit; radial nonincrease passes pointwise.

If every approximant has radial negative index1, so does the limit.
Indeed the actual potentials F'(V_j), or F_mu_j'(V_j), converge uniformly,
using local convergence, the common uniform tail, and(2.2). Two negative
radial trial directions for the limit would persist uniformly on their
finite-dimensional unit sphere for late approximants, a contradiction.
The limit has at most1 negative direction. Testing its linearization by
the nonzero profile gives integral[F(V)-VF'(V)]V<0, or the strictly
negative pure-power value, so it has at least1. This proves the exact index.

## 6. Continuation across every finite positive mass

Start with ANY original centered ground state and its small positive-mass
entry branch. Continue its locally unique positive radial-index1 X graph
as far to the right as possible. Local solutions stay in this class by
Section3 and the massive component. Suppose its maximal endpoint lambda_*
is finite. The per-branch bounds(4.2) on a compact interval ending there
and Section5 supply an actual subsequential nonzero strong X limit V_*.
It is an actual positive radial solution of index1 at lambda_*.

The massive kernel theorem and Section3 therefore give a unique local
graph on both sides of lambda_*. At one of the approaching parameters
the old branch is in its uniqueness neighborhood and agrees with it.
Equality of the two continuous graphs is both open (by local uniqueness
at each common point) and closed on the connected interval of overlap.
Thus they agree throughout that overlap, extending the old branch beyond
lambda_* and contradicting maximality. It follows that every original
state's branch reaches every lambda>0. No assumption that it keeps
minimizing an auxiliary energy is made; this is the essential difference
from the rejected minimizer-only continuation.

## 7. Scaled energy bounds without differentiating spatial dilations

Put mu=lambda^(1/(beta-1)) and
Y_mu(y)=mu^(-1)V_lambda(lambda^(-1/alpha)y). Its exact equation is
H0Y_mu+Y_mu=F_mu(Y_mu). Define the positive constant

    c_beta=N C_beta/alpha=2/(beta-1)+1-N/alpha.

Ordinary Fourier/Lebesgue changes of variables, requiring no spatial
derivative of the profile, give the exact scalar identities

    T_mu=lambda^(-c_beta)T(lambda),
    M_mu=lambda^(1-c_beta)M(lambda)<=C_beta T_mu.        (7.1)

The ALREADY justified unscaled branch inequality(4.2) therefore gives
d[lambda^(-c_beta)T(lambda)]/dlambda<=0. Thus T_mu and M_mu are uniformly
bounded for lambda>=lambda0. Equivalently the scaled action
E_mu=alpha T_mu/(2N) is nonincreasing. This obtains exactly the needed
bound without differentiating Y_mu in X or assuming x.grad V belongs to X.
The earlier design's extra parameterized-IFT proof of scaled differentiability
is consequently unnecessary for this final argument and is not a premise.

The actual scaled linearization is unitarily conjugate, up to multiplication
by lambda>0, to that of V_lambda; this follows directly from H0 homogeneity
and F_mu'(Y_mu)=lambda^(-1)F'(V_lambda(lambda^(-1/alpha)y)). Its radial
index is therefore1. No derivative of the spatial dilation is used in this
operator identity either. Section5
now makes every sequence mu_j->infinity precompact in X, with a nonzero
positive radial pure-power limit Q solving H0Q+Q=Q^beta and having radial
negative index1. A source anchor still needs the FULL index; it is paid next.

## 8. Exact FLS anchor, including the nonradial index bridge

The source is Frank-Lenzmann-Silvestre, arXiv:1302.2652v2, with the full
pinned PDF/text and the changed-context source review in this composite.
Definition3.1 means nonnegative nonzero real Hs solutions with exactly ONE
negative eigenvalue of the FULL L2 linearization. It is explicitly broader
than the class of global Weinstein minimizers. Substitute source s=alpha/2
and source power parameter beta-1. Its condition is
0<beta-1<2alpha/(N-alpha), exactly paid above. Proposition3.1(ii) supplies
the positive centered strictly decreasing representative, smoothness,
derivative domains and massive tails for an actual nonnegative solution.
Theorems3/4 then give a translation kernel and uniqueness modulo translation
for the full-index1 class. We verify that Q belongs to it.

For N>=2, decompose full L2 into spherical harmonic sectors. Section7.2
and AppendixC.4/C.5 of FLS provide the following precise consumer. The
actual radial derivative Q'<0 is in the first angular form/operator domain
and solves L_1 Q'=0, by differentiating the actual pure-power equation.
The positivity-improving semigroup in that sector makes this sign-definite
eigenfunction the lowest one. Thus its bottom is0. Every higher angular
form is at least the first angular form, by the strict fractional
Friedrichs comparison C.5, so none has negative spectrum. These angular
facts do not require the radial kernel conclusion they help to establish.
All negative modes of Q are radial, where Section5 gives exactly1.

The printed Appendix D paragraph following(D.4) reverses the two signs:
its preceding Q'<=0 and positivity improvement force Q'<0, as used in
Section7.2 itself. The opposite printed sign is not imported. The angular
space throughout is L2(R_+,r^(N-1)dr), as in(7.6); an omitted weight in
the subsequent prose is not a change of domain.

For N=1, C.5 does not apply; give the actual odd-sector argument. Radial
means even. On L2((0,infinity)) the resolvent of H0+1 on odd functions has
kernel G1(x-y)-G1(x+y)>0 for x,y>0. Set W=beta Q^(beta-1)>0 and
w=sqrt(W). The odd weighted sandwich B_odd is positive selfadjoint and
compact, by restricting the full-space sandwich. The original strict
inequality beta>1 alone need not give the zero-energy weight margin, but
at positive mass compactness follows by cutoff of W, whose exterior sup
tends to0: cross operator norms are at most products of sup coefficient
norms times ||G1||_(L2->L2)=1; on a compact product the diagonal removal
cost is O(delta^alpha), then the kernel is Hilbert-Schmidt.

The actual derivative -Q'>0 on(0,infinity), in L2 and in the operator
domain by the source regularity, solves the odd linearized zero equation.
Thus psi=w(-Q') is a positive nonzero L2 eigenvector of B_odd at eigenvalue1.
The top eigenvalue of this positive compact operator exists and is at least1.
Replacing a maximizing real eigenvector by its absolute value cannot lower
the quadratic form; the strictly positive kernel makes a nonnegative top
eigenvector strictly positive almost everywhere. Its overlap with psi is
positive, so selfadjoint orthogonality forces the top eigenvalue to equal1.
The exact positive-mass Birman-Schwinger form isomorphism then says there
are no negative odd directions. Full L2 is the orthogonal sum of even and
odd sectors, so again the full negative index is exactly the radial index1.
This is an explicit N=1 consumer, not a claim that C.5 covers N=1.

The actual Q is therefore a ground state in FLS Definition3.1. Theorem4
gives one unique centered profile, and Theorem3 gives a trivial radial L2
kernel. Boundedness/decay and the compact form argument of Section3
transport that kernel to a bounded radial isomorphism
L_Q=H0+1-beta Q^(beta-1):X->X'. The source's whole transitive bibliography
is not reproved here. Its full Sections7–8 and relevant C/D consumers have
been read, with source corrections and foundational boundaries retained in
the independent admission. No withdrawn mixed-nonlinearity claim is imported.

## 9. One common endpoint neighborhood and backward equality

Each scaled branch actually converges to Q in X: if not, a sequence staying
away from Q would have a convergent subsequence by Section7, and its limit
would be the same centered Q by Section8, a contradiction.

There is one fixed small X ball around Q on which the maps
A_mu(Y)=H0Y+Y-F_mu(Y) converge in C1 to
A_infinity(Y)=H0Y+Y-Y_+^beta. Indeed(2.2) and Holder give

 ||[F_mu'(Y)-beta Y_+^(beta-1)]z||_(X')
    <=C mu^(-eta)||Y||_(L^(nu+1))^(nu-1)||z||_X,

after pairing with an arbitrary X test and using the embedding into
L^(nu+1), 2<nu+1<2star. The residual estimate is analogous. Hence the
preconditioned map P_mu(Y)=Y-L_Q^(-1)A_mu(Y) has derivative norm at most
1/2 on one sufficiently small ball for every sufficiently large mu, and
its center displacement tends to0. It maps that fixed ball into itself
and is a contraction. There is exactly one solution there for each such
mu. No differentiable extension at mu=infinity is assumed.

Take ANY two original centered ground states. Their two scaled branches
enter this same uniqueness ball, perhaps at different times; choose a
larger common time. They coincide there and hence at a corresponding
positive mass. Equality of the original positive-mass branches is open
by local uniqueness and closed by X continuity on the connected positive
mass interval. They agree for all positive mass. Each has its own weighted
continuous mass0 limit from zero-mass-entry.md, so the original potentials
coincide pointwise. Applying the SAME strictly increasing f inverse gives
the original u=v almost everywhere. No rescaling survives in this conclusion.

Finally the already independently reviewed symmetry consumer applies to
EVERY original ground state in this sector, using its actual full-P
global minimum and strict Riesz equality. Translate the two arbitrary
ground states to their centers, apply centered equality, and undo the
translations. This proves exactly the public modulo-translation conclusion,
once the required component proofs and reviews have closed.

## 10. Honest acceptance boundary

This is a complete proposed chain rather than an accepted result. Before
independent theorem credit, the new massive component, zero-mass component,
all stated regularity/domain/source consumers and this global chain must
be checked as a frozen composite against the clean public blind reading.
The earlier source-dependent weighted kernel and symmetry results supply
only their actual scoped conclusions. No computation, local branch alone,
convergence alone or control-plane PASS establishes this target.

Even a successful review of this public statement covers only its displayed
fractional narrow sector. The entire original TFC parameter problem remains
OPEN wherever other reviewed results do not apply. No Lean is run or
authorized here; after whole-target mathematics and independent review the
user requires stopping before Lean for a model switch.
