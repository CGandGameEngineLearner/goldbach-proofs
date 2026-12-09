> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Every critical radial maximizer is identified by localized positive-order lifts
项目内部证明稿。
`statement-proposed.md`. This is a source-dependent informal proof submission,
not independent acceptance. The separate interior manuscript is frozen and
under independent full review; its actual isolation conclusion is a necessary
new dependency. A joined review must assess that dependency and the argument
below before this supplement has mathematical acceptance. Parent OPEN;
Stage B; no Lean, formal translation or scaffold.

## 0. Statement and actual dependencies

Fix N>=1 and 1<m<2. Put p=2/m in (1,2), q=2p, and

    alpha_* = min(2,N,N(p-1)) > 0.

All kernels, the full measurable two-integral class M_m, the finite-part
functional J, its full supremum J_m, and the centered decreasing maximizer
set G_m have exactly the meanings in the declaration. In particular the
supremum is over all nonnegative measurable competitors, not just radial
ones. X=L^m intersect L^2 has distance

    d_X(f,g)=||f-g||_m+||f-g||_2.

We prove that G_m consists of one member, and that all original ground-state
sequences normalized exactly as in the declaration converge to that member
in its four specified density/root norms. No nonradial critical classification
or new finite-alpha uniqueness is claimed.

The selected input manifest pins the following actual interfaces.

1. **Q2P:** `attempts/critical-alpha-zero-q2p/proof-v1.md`, especially
   Sections 1-4, 6-7, with its existing independent full review. This supplies
   finite attained J_m on the full class; exact normalization/scaling and
   finite-part identities; HLS/Riesz rearrangement foundations; and every
   original state's normalized alpha-zero subsequential convergence to G_m.
   Its old global-ground-state compactness statement is not directly a
   theorem about the local lifts used here. Section 1 below derives the
   weaker-value compactness entrance from its actual analytic argument.
2. **Interior:** the new frozen
   `attempts/critical-alpha-zero-interior-radial-rigidity/proof-v1.md`,
   SHA256 `3AD689811BA93C1FE470AC7A8786AA88DF765582305617EA14DCB0E9BC82C4FB`.
   Sections 5-6 prove that all actual members of G_m are isolated and G_m
   is finite, at every fixed 1<m<2. This is a derived mathematical premise,
   not a new assumption in our public declaration. Its entire upstream
   form/spectral/moment argument is assigned independent full review. It
   does not use this lifting supplement, so the dependency is acyclic.
3. **Local entrance:** the complete conditional proof
   `attempts/resumed-critical-interior-20260912/author/local-entrance-consumer.md`,
   SHA256 `06BFB4964FE84F8FCAB46D620C1F4895D3B3356F8C9F151195C55187FDEE174E`,
   and the actual separate independent review with verification SHA256
   `A172E582A0282BC1EAA85822E9F9A9BFD6B8AE52E76C73623669F8EE58D80A2F`.
   It starts with a decreasing density that is a local maximum among ALL
   nonnegative radial normalized competitors in X. It derives the fixed-unit
   potential, solution-only regularity/tails, compact real radial operator,
   exactly one eigenvalue above one, and injective return to the density.
   The actual later PASS resolves that component's frozen earlier pending
   header; it proves neither local attainment nor the present joint theorem.
4. **UFzero:** `attempts/zero-mass-all-index/uniqueness-proof.md`,
   SHA256 `CB799A0FC3ED0BCD75FDD67838CC793A0C872918101C27DD6ADBFF3437A6A051`,
   its actual full independent review, and specifically its internal
   Sections 2-8: at fixed allowed theta there is at most one member of the
   class S_theta of positive bounded continuous radial integral solutions
   with the specified individual two-sided Newton/Riesz tails and compact
   weighted real radial index-one operator. This class does NOT assume
   global minimality. Section 9's original-ground-state corollary alone
   would be insufficient for the comparison below.

These are exact source-dependent imports, not independent reproofs of the
whole historical project. The two-radius proof below supplies the new local
attainment, every-maximizer quantifier and final comparison. Source/fidelity
admission `audits/critical-alpha-zero-localized-lifting/source-fidelity-admission.json`
has actual PASS_AUTHOR_WORK; neither that verdict nor recorded search coverage
is used as a mathematical premise.

The local-isolated-extremum persistence strategy has established antecedents
in Kohn--Sternberg and the fully read Braides exposition, as recorded in the
source supplement. We do not import a general Gamma-convergence theorem
whose coercivity/existence hypotheses would already contain our missing
work. In particular no stable-convergence assertion or novelty claim is made.

## 1. Compactness from only the endpoint maximum value

Write Dcal_alpha(g)=integral (I_alpha*g)g and c_alpha for the exact original
Gamma coefficient of |x|^(alpha-N). With sigma=|S^(N-1)|, set

    a_alpha=sigma c_alpha/alpha,
    H_alpha(g)=integral_(0<|z|<1)|z|^(alpha-N)||tau_z g-g||_2^2 dz,
    T_alpha(g)=integral_(|z|>1)|z|^(alpha-N)corr_g(z) dz,
    corr_g(z)=integral g(x)g(x-z) dx.

Q2P's exact identities, valid for the entire finite two-integral class, are

    a_alpha=1+kappa alpha+O(alpha^2), c_alpha/alpha -> 1/sigma,
    (Dcal_alpha(g)-||g||_2^2)/alpha
      =((a_alpha-1)/alpha)||g||_2^2
        -(c_alpha/(2alpha))H_alpha(g)+(c_alpha/alpha)T_alpha(g). (1.1)

If both integrals of g are at most one, Young and Holder give, for
0<=alpha<=alpha_bar<N(p-1) and L>=1,

    integral_(|z|>L)|z|^(alpha-N)corr_g(z) dz
                                      <= C L^(alpha_bar-N(p-1)). (1.2)

Indeed corr_g is bounded in L^r, r=m/(2-m)>1, by ||g||_m^2<=1,
and the explicit L^(r') norm of the tail kernel has exponent
alpha-N/r=alpha-N(p-1). This includes alpha=0. These estimates do not
require full support, boundedness or global optimality of g.

Consider any alpha_j->0+ and centered decreasing g_j in M_m such that

    liminf_j (Dcal_(alpha_j)(g_j)-1)/alpha_j >= J_m.       (1.3)

We claim that every such sequence has an X-convergent subsequence to a
member of G_m. The proof matters because the positive-order objects need
not be global maximizers.

Equations (1.1)-(1.3) give H_(alpha_j)(g_j)<=C eventually. For fixed
positive r, radial monotonicity and normalization give

    g_j(r)<=min((omega_N r^N)^(-1/m),(omega_N r^N)^(-1/2)). (1.4)

Helly selection gives an a.e. decreasing limit g on all compact annuli.
The first bound in (1.4) has uniformly integrable square tails at infinity,
and annular values are bounded. Hence g_j->g strongly in L2 outside every
fixed positive origin ball. Fatou gives int g^m<=1, ||g||_2<=1. A weak L2
subsequence has limit g, identified by annular tests dense in L2. The only
possible square-norm loss is concentration at zero.

For completeness, that concentration is excluded using actual nonzero
translations. Set e_j=g_j-g. For fixed z!=0, split e_j into its part in
B_delta and its exterior with delta<|z|/3. The exterior tends to zero
in L2; the core and its z-translate have disjoint supports. Thus
<e_j,tau_z e_j>->0. The mixed terms with g tend to zero by weak L2
convergence. Consequently

    corr_(g_j)(z)->corr_g(z),
    ||tau_z g_j-g_j||_2^2 -> 2-2corr_g(z), z!=0.           (1.5)

If ||g||_2^2=B<1, translation continuity implies corr_g(z)->B as z->0.
Fatou applied to the nonnegative moving-order integrands would give

    C>=integral_(0<|z|<1)|z|^-N[2-2corr_g(z)] dz=infinity,

since the bracket is positive near zero and the radial measure is dr/r.
Therefore B=1 and weak L2 convergence is strong. The same Fatou argument
gives H(g)<infinity. Strong L2 makes correlations converge uniformly in z.
On finite far annuli this passes T_(alpha_j) to the limiting T; the uniform
tail estimate (1.2) removes the remaining tail. The negative near-form sign
in (1.1) then gives

    limsup_j (Dcal_(alpha_j)(g_j)-1)/alpha_j <= Jbar(g),   (1.6)

where Jbar is the same finite-part expression without normalization.
It is finite by the just established bounds. In particular Jbar(g)>=J_m.

Let A=int g^m, so 0<A<=1. The exact normalization and scaling are

    c=(A/B)^(1/(2-m)), d^N=1/(c^2 B), Normal(g)(x)=c g(x/d),
    Jbar(c g(./d))=c^2 d^N[Jbar(g)+B log d].              (1.7)

Here B=1, so Normal(g) belongs to the FULL M_m and

    J(Normal(g))=Jbar(g)-2 log A/[N(2-m)].                (1.8)

If A<1 this exceeds J_m, contradicting the full endpoint supremum. This
endpoint comparison has no local-ball restriction: J_m is the FULL supremum.
Thus A=1, g belongs to G_m, and Jbar(g)=J_m. A.e. convergence and equality
of the nonnegative m-th integrals imply strong Lm convergence: Scheffe gives
int|g_j^m-g^m|->0 and |s-t|^m<=|s^m-t^m| for s,t>=0. The claim follows.

Every fixed f in G_m has finite H. The fixed-function version of (1.1)
therefore gives

    Dcal_alpha(f)=1+alpha J_m+o(alpha).                  (1.9)

It follows that the compactness just proved applies whenever
Dcal_(alpha_j)(g_j)>=Dcal_(alpha_j)(f)-o(alpha_j). This needs no
positive-order global optimality or compactness theorem for local maxima.

## 2. An isolating outer ball and a normalization-safe inner ball

Take ANY f in G_m. The actual interior theorem supplies an L2 neighborhood
containing no other member of G_m; an X ball small enough is contained in
it. Choose r>0 so the CLOSED X ball of radius r about f contains no other
member of G_m. For example take r strictly smaller than the supplied open
L2 radius. Finiteness of G_m is more than is required for this choice.

For nonzero nonnegative g in X, Normal(g) in (1.7) is X-continuous at f.
Both integrals and c,d tend to their normalized values 1. For s=m,2,

    ||c g(./d)-f||_s
      <=c d^(N/s)||g-f||_s+||c f(./d)-f||_s ->0.          (2.1)

Strong continuity of dilation for this FIXED L^s function f justifies the
second term. We use no derivative, rate, modulus, bounded origin value or
smooth dependence of f on parameters.

Choose 0<delta<r strictly inside a continuity neighborhood so that

    d_X(g,f)<=delta => g!=0 and d_X(Normal(g),f)<r        (2.2)

for every nonnegative g in that closed inner ball. This can be done by
first obtaining an open continuity radius and choosing a strictly smaller
delta; zero has positive distance from f. It is not necessary that delta
be any prescribed fraction of r.

There is epsilon_f>0 such that, whenever 0<alpha<epsilon_f,

    sup {Dcal_alpha(g): g in M_m centered decreasing,
                     delta<=d_X(g,f)<=r} < Dcal_alpha(f). (2.3)

We also shrink epsilon_f below alpha_*. To prove (2.3), if it failed at
arbitrarily small alpha choose alpha_j->0 with the displayed supremum at
least Dcal_(alpha_j)(f). The supremum is finite by HLS. Choose g_j in that
closed annulus satisfying

    Dcal_(alpha_j)(g_j)>=Dcal_(alpha_j)(f)-alpha_j/j.

Section 1 gives an X-convergent subsequence to a member of G_m in the SAME
closed annulus. This contradicts the isolating outer ball, because the
inner radius is positive. The empty annulus satisfies (2.3) trivially.
This proves a strict positive gap for EACH fixed sufficiently small alpha,
not a uniform gap size or a rate proportional to alpha.

## 3. Rearrangement permits all radial competitors

Define K_r to contain ALL nonnegative radial g in M_m with d_X(g,f)<=r.
It includes radial functions that are not decreasing. This larger class is
essential for the real radial second variations in the local entrance.

Symmetric decreasing rearrangement preserves both power integrals and
does not decrease Dcal_alpha, by the usual non-strict Riesz inequality
already used in Q2P. It also does not increase distance to our decreasing
centered f in either relevant norm. Here is the latter fact directly.
For 1<s<=2 and a,b>=0,

    a^s+b^s-|a-b|^s
        =s(s-1) integral_0^a integral_0^b |v-w|^(s-2) dv dw. (3.1)

For s=2 the integrand is one; for 1<s<2 its diagonal singularity is
locally integrable. The identity follows by two integrations of the mixed
derivative, with zero boundary values when a=0 or b=0. Spatial Tonelli
expresses the integrated right side as the nonnegative weight times
|{g>v} intersect {f>w}|. Centered rearranged superlevel balls maximize every
such intersection, since |E intersect F|<=min(|E|,|F|). The integrated
quantity is finite, bounded by int g^s+int f^s; this does not subtract
infinities. Thus

    ||g^#-f||_s<=||g-f||_s, s=m,2.                       (3.2)

Consequently rearranging a maximizing sequence over K_r leaves it feasible
and improves its objective. A decreasing maximizing sequence still
maximizes over the entire nonnegative radial feasible class. No claim of
an open set inside the nonnegative cone is being made; local neighborhoods
below are relative to that cone and its two normalizations.

## 4. Attainment and relative interiority at each fixed small alpha

Fix 0<alpha<epsilon_f. Let

    L_alpha=sup_(g in K_r) Dcal_alpha(g).

It is finite by HLS at s_alpha=2N/(N+alpha) in (m,2), and positive because
L_alpha>=Dcal_alpha(f)>0. Choose a decreasing maximizing sequence g_k by
Section 3. The strict gap (2.3) forces d_X(g_k,f)<delta eventually: its
objective tends to a value at least Dcal_alpha(f), strictly above every
objective in the closed annulus. This order of operations is important.

The common radial envelope (1.4) is integrable to the s-th power for every
m<s<2: use the square bound at the origin and the m bound at infinity.
Helly and dominated convergence give an a.e. decreasing g and strong L^s
convergence for every such fixed s. The bilinear HLS estimate at s_alpha
then yields

    Dcal_alpha(g)=lim_k Dcal_alpha(g_k)=L_alpha.           (4.1)

Fatou gives A=int g^m<=1 and B=int g^2<=1. It also gives
d_X(g,f)<=delta by applying Fatou to the two difference powers and adding
their norm lower bounds. Positivity of (4.1) implies A,B>0. Formula (2.2)
therefore makes Normal(g) a feasible point STRICTLY inside the outer ball.

The exact homogeneous quotient formula is

    Dcal_alpha(Normal(g))=Dcal_alpha(g)/(A^a B^b),
    a=2alpha/[N(2-m)]>0, b=1-m alpha/[N(2-m)]>0.          (4.2)

For clarity, it follows by substituting c,d of (1.7) into
Dcal_alpha(cg(./d))=c^2 d^(N+alpha)Dcal_alpha(g).
If either A or B were below one, (4.2) would exceed L_alpha at a feasible
point, contradicting its definition. Thus A=B=1 and g=Normal(g).
Both endpoint norms also converge by their equalities and a.e. convergence.
In particular g is a decreasing normalized actual maximizer of Dcal_alpha
over K_r, at distance <=delta<r from f.

For every h in M_m that is nonnegative radial and sufficiently close to g
in X, the triangle inequality gives d_X(h,f)<r. Therefore

    Dcal_alpha(h)<=Dcal_alpha(g)                          (4.3)

throughout a relative X neighborhood in the FULL nonnegative radial
normalized class. This is exactly the conditional local entrance's
hypothesis, with all its radial directions and without global minimality.
The proof did not assume normalization preserves the outer ball for every
point in that ball. It preserved it for the limit in the smaller ball (2.2).

Denote any such attained point by g_(alpha,f). All choices satisfy
Dcal_alpha(g_(alpha,f))>=Dcal_alpha(f). By Section 1, along every sequence
alpha->0 they have X-convergent subsequences to members of G_m in the
closed r ball, hence only to f. Thus every choice converges to f in X.
This last convergence is useful but no uniform-in-f or uniform-in-m rate
is necessary for the uniqueness comparison.

## 5. Actual local entrance and comparison in the same stationary class

At this point the previously conditional local entrance has an actual
input: g_(alpha,f) is centered decreasing in M_m and satisfies (4.3).
We consume that exact independently audited component; we do not rename
the old global-ground-state theorem as a local one. Its formulas at this
fixed alpha,p are, with D_0=Dcal_alpha(g_(alpha,f)),

    a=p alpha/[N(p-1)], b=1-alpha/[N(p-1)], a+pb=p,
    t_0^(2p-2)=pb/a,
    L^alpha=1/(D_0 b),
    u(x)=t_0 g_(alpha,f)(x/L)^(1/p).                     (5.1)

They derive, on the whole space,

    u+u^(2p-1)=(I_alpha*u^p)u^(p-1),
    V=I_alpha*u^p=u^(2-p)+u^p,
    A=int u^2, B=int u^(2p), D=int(I_alpha*u^p)u^p,
    B/A=pb/a, D=A+B, P_alpha(u)=0.                       (5.2)

This is stationarity and its own Pohozaev relation, not a global
ground-state label. The component proves full support by an external
annular positive density bump: its positive linear interaction gain beats
the normalization costs O(t^m)+O(t^2)=o(t). It then derives compact-test
Euler, applies only solution-level GHLM integrability/regularity, and
obtains u,V positive bounded continuous radial and individual two-sided
V tails comparable to (1+|x|)^(-(N-alpha)).

The exact weight and operator of that component are

    W=F_theta'(V)=p u^(2p-2)/[(2-p)+p u^(2p-2)],
    T=sqrt(W) I_alpha sqrt(W) on real radial L2.          (5.3)

T is compact selfadjoint; its weight decay exponent is strictly greater
than 2alpha. The local quotient property, transported to all real radial
root variations and then to their spatially Pohozaev-restored energy,
gives nonnegativity of Id-T on an actual codimension-one radial subspace.
Its vector sqrt((2-p)+p u^(2p-2))u gives strictly negative quadratic value
(2-2p)A. Thus T has exactly one eigenvalue greater than one, multiplicity
included. The component proves its density, compactness and restoration
steps, including full real directions; it does not assume a kernel theorem
or use an unproved free L2 inverse of the zero-mass operator.

It follows that V belongs to the actual retained S_theta at the SAME
theta=(p,2p), N and alpha, irrespective of f and its possible local value
D_0. The older theorem proves at most one member of that stationary
index-one class. This is the correct comparison interface, stronger than
uniqueness among global ground states alone.

The fixed function b_theta(u)=u^(2-p)+u^p is strictly increasing on
(0,infinity), so equal potentials imply equal unit roots. The local
component also proves exact inverse normalization, worth recording to
avoid a hidden scaling-equivalence error. For the root in (5.1),

    A_m(u^p)=t_0^2 L^N, B_2(u^p)=t_0^(2p)L^N,
    c(u^p)=t_0^(-p), d(u^p)=L^(-1),
    Normal(u^p)=g_(alpha,f).                             (5.4)

Hence equality of fixed-unit potentials forces equality of their
normalized densities even if the local D_0 values, and initially L,
were not known equal. No global maximizing value is assumed common to
the lifts, no centers are changed, and no free amplitude/dilation
equivalence is introduced for original states.

## 6. Exclusion of a second critical radial maximizer

Suppose f_1,f_2 are distinct members of G_m. Choose their isolating
closed outer X balls as in Section 2 sufficiently small that the balls
are disjoint; their positive distance permits this. Choose each smaller
normalization-safe inner ball separately. Sections 2-4 provide thresholds
epsilon_1,epsilon_2>0 and a local lift in each ball for EVERY

    0<alpha<min(epsilon_1,epsilon_2).

Fix one such alpha. Both associated potentials belong to the SAME
S_theta, by Section 5. UFzero identifies their potentials, and (5.4)
identifies their densities. That is impossible because the two densities
lie in disjoint outer balls. Therefore G_m has at most one member.
It is nonempty by Q2P, so

    |G_m|=1 for every N>=1 and every 1<m<2.               (6.1)

The thresholds need not be uniform over m or all f. Only two positive
thresholds at the fixed supposed counterexample are compared. Nor do we
infer that every critical maximizer is the limit of GLOBAL positive-order
maximizers by Gamma convergence alone: each has been lifted to a local
radial maximum, and the stronger stationary uniqueness has excluded the
possibility of two such limits.

## 7. Every original choice and the four whole limits

Fix N>=1, 1<p<2 and q=2p, with m=2/p. Denote the sole member in (6.1)
by f_(N,m). Take ANY sequence 0<alpha_j<min(N,N(p-1)) tending to zero,
ANY original nonnegative ground states u_j under the full-real own-P
predicate in the declaration, and ANY allowed decreasing centers y_j.
Use exactly

    A_j=int u_j^2, B_j=int u_j^(2p),
    c_j=(A_j/B_j)^(1/(2-m)), d_j^N=1/(c_j^2 B_j), d_j>0,
    rho_j(x)=c_j u_j(y_j+x/d_j)^p,
    w_j(x)=c_j^(1/p)u_j(y_j+x/d_j)=rho_j(x)^(1/p).         (7.1)

The retained Q2P all-original-state theorem supplies a subsequence
converging in Lm and L2 to a member of G_m from EVERY subsequence.
Equation (6.1) identifies every such limit with f_(N,m). If the whole
sequence failed to converge in X, a subsequence at a fixed positive
distance from f_(N,m) would have a further X-convergent subsequence to
f_(N,m), a contradiction. Thus rho_j->f_(N,m) in Lm and L2 on the
whole sequence, with no selection of favorable states or centers.

For s,t>=0, |s^(1/p)-t^(1/p)|<=|s-t|^(1/p). Therefore

    ||w_j-f_(N,m)^(1/p)||_2^2
                         <=integral|rho_j-f_(N,m)|^m ->0,
    ||w_j-f_(N,m)^(1/p)||_(2p)^(2p)
                         <=integral|rho_j-f_(N,m)|^2 ->0. (7.2)

These are the other two declared whole limits. The limit is chosen
before every original sequence and every state/center choice. Fixed
unit coefficients and the exact Gamma kernel remain throughout. The
initial alpha_j need not be below 2; eventual small alpha was sufficient
for the comparison proving (6.1), while Q2P's stated compactness already
has the full sequence range.

## 8. New information, known mechanism and remaining boundaries

Relative to the interior manuscript's selected-limit conclusion, the new
step identifies EVERY centered critical maximizer, including a hypothetical
one not selected by global positive-order optimizers. The two-radius
construction supplies actual local lifts without presupposing global
surjectivity or differentiability at alpha=0. The conditional local
entry's stronger S_theta consumer is what closes that distinction.

The general isolated-extremum persistence idea is established methodology.
Only the exact TFC analytic construction and its stated consumer are
submitted here; neither source search nor this manuscript establishes
novelty. The author identifies no remaining internal unproved step after
the explicit mathematical imports, but the new interior dependency and
the entire joined argument require actual independent full verification.
Source admission, a conditional component PASS and byte checks are not
substitutes for that verification or for operational publication.

This proves no new finite-positive-alpha uniqueness range, all nonradial
critical classification, kernel theorem outside radial functions, rate,
smooth parameter branch, other q, or p>=2 extension. The original full
research objective remains OPEN because other fractional parameter
regions and any outstanding original endpoint obligations are separate.
No Lean, formal scaffold or canonical knowledge reception is performed.
