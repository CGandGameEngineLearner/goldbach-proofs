> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Analytic reduction, local uniqueness through a simple degeneracy, and finite G_t

2026-09-13. project lead INTERNAL AUTHOR T0 join and new consumer, awaiting
nonauthor review. Every new parallel premise below must have its actual
review before this claim is usable. No canonical acceptance or original
positive-alpha uniqueness is asserted by writing this candidate.

## 1. Exact target and prerequisite separation

For fixed N>=2, 1<m<2 and EVERY finite t0>0, let G_t0 be the set of
actual centered radial nonincreasing full-class normalized global
maximizers of K_t=J-t Ent. The candidate conclusions are:

 (i) G_t0 is finite, including at the exceptional parameters previously
     left out by almost-everywhere nondegeneracy.
 (ii) For each f in G_t0, a neighborhood in the original Lm/L2 topology
      and a parameter interval about t0 contain at most one actual
      maximizer per parameter in that neighborhood.
 (iii) Near a simple degenerate f, the complete nearby positive radial
       normalized stationary set has an analytic curve parameter s,
       with t(s)-t0=-c s^(2k-1)+O(s^(2k)), c>0, k>=2,
       after orienting the unit kernel h so I=<f log f,h>>0.
       Consequently the inverse parameterization is continuous, with
       a possibly singular odd-root dependence on t. No nondegeneracy
       or ordinary differentiability of f as a function of t is claimed.

The actual previously reviewed inputs are compactness of G_t and its
nearby-parameter graph in Lm/L2; peak and sharp tail on positive compact
t intervals; compact full radial form; dim ker H<=1; its two zero moments;
and I(h)!=0 for every nonzero actual kernel vector. New bounded inputs
are the actual weighted inverse, bordered analytic derivative, nearby
relative graph capture, and the radial full-maximizer polarization lemma.
These have separate authors/review records. This note does not infer
their truth from an abstract theorem or from a successful file check.

## 2. The legal local analytic equation and the reduced objective

Fix f in G_t0, beta=2-m, r=f^(m-1), b=f log f,
a0=m(2/N+t0)/(2 beta), mu0=S(t0)-a0 and its actual H. Use

 Z={k: ||k/r||infinity<infinity},
 X={eta in D(H):eta/f in L-infinity, Heta in Z}.

The X norm with an L2 term in the bordered note and the norm with a
form term in the capture note are equivalent: the shifted form estimate
||eta||D^2<=C|<Heta,eta>|+C||eta||2^2 and Z->L2 prove the missing bound.
Thus the two results refer to the SAME topology. In this topology the
map with INDEPENDENT multipliers

 F(g,a,mu,t)=Lcal g-a g^(m-1)-mu g-t g log g,
 P=(F, int g^m-1, int g^2-1)

is real analytic on |g-f|<f/2. Its state/multiplier derivative Bcal has
kernel E x{0,0}, with E=ker H, and range first component perpendicular E,
while its parameter derivative is (-b,0,0). The inverse estimate supplies
the actual bounded complementary inverse in X/Z, not merely in L2.

If E={0}, the ordinary analytic implicit theorem gives a unique nearby
stationary graph over t. Actual capture makes this cover all nearby
actual maximizers. This case already supplies (ii) at that f.

Suppose E=span{h}, ||h||2=1, I=<b,h>>0. Let Qk=k-<h,k>h, which is a
bounded projection on Z because |h|<=C f and r in L2. Parameterize

 g=f+s h+z,  z in X intersect h-perp.

Apply the analytic implicit theorem to

 (QF(f+s h+z,a,mu,t), int g^m-1, int g^2-1)=0

in the unknowns (z,a,mu), with parameters (s,t). The displayed derivative
on that complement is an isomorphism by the ACTUAL bordered inverse.
It gives unique analytic z(s,t),a(s,t),mu(s,t), with z(0,t0)=0,
z_s(0,t0)=a_s(0,t0)=mu_s(0,t0)=0. Write

 F(g(s,t),a(s,t),mu(s,t),t)=rho(s,t) h.                  (2.1)

All nearby normalized positive stationary states are exactly rho=0.
This is a complete local chart, not a chosen subset of states. Define

 W(s,t)=K_t(g(s,t)).                                    (2.2)

This scalar function is analytic: J is a continuous quadratic form on
the actual form domain controlled by X; the entropy and constraints
have uniformly convergent relative power series. No differentiability
of S(t) is used. Constraint differentiation gives
<g,g_s>=<g^(m-1),g_s>=0, whereas <h,g_s>=1. The exact derivative of K_t
is 2F+2a g^(m-1)+(2mu-t)g. Therefore

 W_s(s,t)=2rho(s,t).                                   (2.3)

At the base, pairing the differentiated Euler expression against h
kills Bcal(z_t,a_t,mu_t), so

 rho_t(0,t0)=-I, rho_s(0,t0)=0,
 W_s(0,t0)=W_ss(0,t0)=0.                               (2.4)

These identities include the actual complement response. They are not
the raw cubic/quartic along the old affine trial.

## 3. Nonflat local maximum: an odd monotone parameter curve

The partial chart is positive and exactly normalized for all small s.
Since f is a FULL global maximizer, W(s,t0)<=W(0,t0). If the analytic
germ W(.,t0) is not constant, its first nonzero coefficient is

 W(s,t0)=W(0,t0)-A s^(2k)+O(s^(2k+1)), A>0, k>=2.       (3.1)

The even negative order follows from two-sided maximality; k>=2 follows
from (2.4). Analyticity, rather than merely C-infinity regularity, is
essential to obtain a finite order unless the function is constant.

By rho_t=-I, the scalar implicit theorem gives ALL nearby zeroes as
t=T(s), and (2.3), (3.1) yield

 T(s)-t0=-(k A/I)s^(2k-1)+O(s^(2k)),
 T'(s)=-(2k-1)(k A/I)s^(2k-2)+O(s^(2k-1)).               (3.2)

The derivative is strictly negative for all sufficiently small nonzero
s. Consequently T is strictly decreasing THROUGH zero, with an open
parameter image about t0. There is at most one nearby stationary state
for each t, including t0, although its inverse need not be C1 at t0.
Any actual nearby maximizer is captured by this chart, so (ii) follows
in the nonflat case. This result neither says every stationary point
on the curve is a full maximizer nor excludes a different distant one.

## 4. Flat local maximum: the whole interval consists of actual G_t0 points

If W(s,t0) is constant as an analytic germ, (2.3) gives rho(s,t0)=0 for
all small s. Thus t=T(s)=t0 and g(s,t0) is a two-sided normalized positive
radial stationary curve of constant K_t0=S(t0). It is therefore a FULL
global-maximizer curve, not merely a local extremum curve.

The radial polarization lemma is required here. These graph-curve
points have L1, boundedness, continuity and finite near energy by their
relative graph entrance and actual equation. Full maximality plus that
lemma forces every point to be radially nonincreasing. Hence all belong
to the already compact set G_t0. Their parameter is injective because
<g(s,t0)-f,h>=s. Their entropy derivative at the base is

 d/ds Ent(g(s,t0)) at s=0
   =int (2f log f+f)h=2I>0.                            (4.1)

The zero f moment was retained. A flat fixed-t curve has therefore
become a two-sided ACTUAL G_t0 interval with nonconstant entropy.

## 5. Compactness excludes flat intervals anywhere, without a global branch theorem

Equip G_t0 with the Lm/L2 metric. It is compact. Its entropy is continuous:
all peaks have one bound M, and the function x -> x^(2/m)log(x^(1/m))
has bounded derivative on [0,M^m], with value zero at zero. Thus
|Ent(g)-Ent(f)|<=C||g^m-f^m||1 ->0 under strong Lm convergence.

Let G' denote the set of non-isolated points of G_t0. It is closed in
G_t0, hence compact. At any f in G', the nondegenerate local graph is
impossible, since at the fixed t0 it would isolate f. The nonflat
degenerate alternative in Section 3 would also isolate f. Actual graph
capture is used in both deductions: an Lm/L2 sequence approaching f
cannot remain outside its X chart. Thus EVERY f in G' is in the flat
alternative, and has the two-sided actual curve from Section 4.

Moreover every point on a sufficiently short such curve is itself
non-isolated in G_t0, because distinct neighboring s values remain on
the same curve. Hence this whole interval lies in G'. If G' were
nonempty, entropy would attain a maximum at some f_* in G'. The
two-sided curve through f_* has the nonzero entropy derivative (4.1)
after orienting its kernel. A nearby point on that curve, still in G',
has larger entropy. This contradicts the maximum. Therefore G' is empty.

A compact metric set with no non-isolated point is finite: otherwise
an infinite sequence of distinct points has a convergent subsequence
whose limit is non-isolated. Thus G_t0 is finite, proving (i). In
particular the flat alternative cannot occur at any f in G_t0.
Every degenerate point is consequently covered by Section 3, proving
(ii)-(iii). No assumed connectedness of G_t0 or infinite-dimensional
global continuation theorem enters this argument.

## 6. Quantifiers, original-model boundary, and further work

The conclusion concerns EVERY fixed positive finite t and EVERY actual
centered radial full maximizer of the same logarithmic model. Neighborhood
sizes, k, A and inverse constants depend on that profile and parameter.
No uniform bound on cardinality over all t, no exclusion of a nonzero
kernel, and no differentiability of the actual value function follows.

Finitely many separated global maximizers may coexist at one parameter.
They may exchange which one is globally optimal as t changes. Local
one-to-one parameter curves and compactness alone do not exclude this
possibility, as the earlier analytic two-well screen already shows.
This proof must not be reported as all-t model uniqueness.

Nor does degenerately local MODEL uniqueness automatically give positive-
alpha pair isolation of the ORIGINAL problem: perturbing an odd flat
root can produce extra nearby roots, and that previous original-model
return used nondegeneracy. Paying a stable original-alpha consumer is
separate. The old precise accepted regions and the parent OPEN status
remain unchanged until such work is actually completed and reviewed.

Prediction -> evidence -> revision: simple kernel did not supply a
direct inverse or uniqueness. The new relative inverse and capture aim
to supply a legal analytic reduction; variational maximality then gives
the odd-root local structure, and the compact entropy extremum excludes
a constant analytic germ. The remaining distinct test is global
coexistence or a controlled original-alpha singular return, not another
raw kernel quartic or repetition of ordinary nondegenerate IFT.

This is an internal candidate with pending actual independent join
review and exact source/applicability coverage. No new macro selection,
canonical result, machine proof, numerical run or Lean is claimed.
