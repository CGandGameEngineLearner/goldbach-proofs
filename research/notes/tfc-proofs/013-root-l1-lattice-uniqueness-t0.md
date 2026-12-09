> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Actual two-state L1 localization and lattice uniqueness at small order

2026-09-12. internally authored T0 proof candidate. The separately tasked critic
helped test the secant and lattice mechanism and its constants before this
writeup; that collaboration is not its independent proof review. Fresh
nonauthor proof review, declaration fidelity and changed-target source
admission are pending. No canonical acceptance, novelty or Lean claim.

## Statement and exact original entrances

The proposed conclusion is precisely Target IV in
`../statement-proposed-v4-small-alpha-uniqueness.md`: for each fixed N>=2,
1<p<2 and finite q>2p, every sufficiently small positive alpha has a unique
nonnegative ORIGINAL ground state up to translation. The threshold depends
on N,p,q, is uniform over states, and can be restricted below
min(2,N,N(p-1)). No arbitrary amplitude/space equivalence or H1 premise is
introduced. The minimizing comparison class remains all real nonzero
original L2-intersect-Lq functions with their OWN Pohozaev constraint.

The source inputs used here are accepted v2 Target I and its original-class
entrances, not v3, the special p4/3 q4 loglayer, a limiting Jacobi form,
nondegeneracy, a continuation anchor or uniqueness of an inner profile.
For centered actual states, write their common normalized densities a,b.
The exact quotient and Euler equations are

    m=2/p in (1,2), n=q/p>2, int a^m=int b^m=int a^n=int b^n=1,
    D_alpha(a)=D_alpha(b)=C_alpha,
    Q_alpha(f)=D_alpha(f)/(int |f|^m)^e_A/(int |f|^n)^e_B<=C_alpha,
    I_alpha a=C_alpha g_alpha(a), I_alpha b=C_alpha g_alpha(b),
    e_A=[n(1+alpha/N)-2]/(n-m),
    e_B=[2-m(1+alpha/N)]/(n-m),
    theta_alpha=m e_A/2, 1-theta_alpha=n e_B/2,
    g_alpha(t)=theta_alpha t^(m-1)+(1-theta_alpha)t^(n-1).

Both exponents and both theta coefficients are positive for sufficiently
small alpha. They obey e_A+e_B=1+alpha/N and m e_A+n e_B=2. C_alpha is the
same best constant for every state at these fixed parameters, and tends
to one. Positive density competitors in both endpoint spaces are legal
quotient competitors and return to the full original own-P class by the
retained variational bridge, whether or not they are smooth or stationary.

Let R_*=|B_1|^(-1/N), beta=N(p-1)=N(2-m)/m in (0,N). Accepted Target I
gives uniformly over all state choices as alpha tends to zero:

    ||a||_infinity,||b||_infinity ->1;
    a,b ->1 uniformly on r<=R_*-delta,
    a,b ->0 uniformly on r>=R_*+delta,

for every fixed positive delta<R_*/4. The radial density norm gives the
state-uniform bound a(r),b(r)<=K r^(-N/m) at positive r.
The actual original positive-profile tail gives, at each individual tuple,

    a(r),b(r)=O(r^(-p(N-alpha)/(2-p))).

Thus a,b belong to L1. Indeed alpha<N(p-1) makes this exponent greater
than N. No uniform bound on their L1 norms is assumed or needed below.
This precise per-state tail entrance is a source obligation, not an
assumption on an arbitrary normalized competitor.

The same peak/bulk input implies a,b->1_(B_R*) strongly in both endpoint
spaces, uniformly in the sequential all-state sense. One way to check
this consequence is Fatou/weak compactness and the pointwise limit: the
limit indicator has BOTH norms one, as do a,b, and uniform convexity
therefore gives strong L^m and L^n convergence. Consequently the half
L1 differences of the j-th powers, j=m,n, tend to zero for actual pairs.

## 1. A uniform weighted L1 column lemma

Fix 0<beta<N and K. Suppose a nonnegative weight w satisfies
w(x)<=K(1+|x|)^(-beta). For 0<alpha<=beta/2 sufficiently small,

    sup_y (I_alpha w)(y)
          <=b_N(alpha)||w||_infinity+K_1 alpha,           (1)

where b_N(alpha)=int_{|z|<1} I_alpha(z) tends to one, and K_1 depends
only on N,beta,K. No derivative or monotonicity of w is required.

On |x-y|<1 this follows immediately from the supremum bound. On the
complement, the Riesz normalization c_N(alpha) is O(alpha) and
|x-y|^(alpha-N)<=|x-y|^(beta/2-N). The convolution

    sup_y int_{|x-y|>1}|x-y|^(beta/2-N)(1+|x|)^(-beta) dx

is finite. For bounded y use the tail exponent -beta/2-1; for |y|=R>2,
split |x|<R/2, |x-y|<R/2, the remaining region |x|<=2R and |x|>2R.
The first three pieces are bounded by K R^(-beta/2), using beta<N,
and the last by the same decaying power. This proves (1), uniformly in y.

For a bounded Lipschitz real cutoff chi, the same split and
|chi(x)-chi(y)|<=Lip(chi)|x-y| near the diagonal give

    sup_y int w(x)|chi(x)-chi(y)|I_alpha(x-y)dx
       <=K_2 alpha (Lip(chi)+||chi||_infinity).           (2)

The near integral is c_N(alpha)|S^(N-1)|/(1+alpha), rather than a
diagonal mass of order one. These are actual L1 operator/column bounds:
Tonelli gives ||w I_alpha||_(L1->L1)<=sup I_alpha w and
||w[chi,I_alpha]||_(L1->L1) bounded by (2). They are not unweighted L2
operator-norm convergence of I_alpha to the identity.

## 2. Exact pair weight and full L1 localization

Let v=a-b, and if v!=0 put M=||v||_1 in (0,infinity). Define the positive
continuous secant S_alpha(a,b)=(g_alpha(a)-g_alpha(b))/(a-b), using
g_alpha'(a) at equality, and W=1/(C_alpha S_alpha(a,b)). The actual
subtracted equations give, without truncation,

    v=W I_alpha v,       |v|<=W I_alpha |v|.             (3)

For A=max(a,b), concavity of t^(m-1) gives

    S_alpha(a,b)>=theta_alpha(m-1) A^(m-2),
    W<=K A^(2-m).

There is also a uniform upper bound for W: g_alpha' has a positive
minimum bounded away from zero, since m<2<n and theta_alpha stays inside
(0,1); a secant is an average of this derivative. Together with the
radial norm bound these imply

    W(x)<=K(1+|x|)^(-beta).                              (4)

Uniform actual peak/bulk convergence and continuity of the secant at
(1,1) give, for every fixed collar S_delta={||x|-R_*|<delta},

    sup_(S_delta^c) W <=kappa<1                         (5)

at all sufficiently small alpha, with a fixed kappa chosen between
[g_0'(1)]^(-1) and one. Here
g_0'(1)=1+(2-m)(n-2)/2>1. Outside the ball W tends uniformly to zero.
The choice of kappa is independent of delta; the order threshold may
depend on delta. These are secant facts proved from the state convergence,
not a substitution of one state's Jacobi weight for the pair weight.

Choose smooth radial 0<=chi_delta<=1, zero on S_(delta/2), one on
S_delta^c, with Lip bounded by K/delta. Set Q=1_(S_(delta/2)^c) and
f=chi_delta v, so f=Qf. Equation (3) yields the full identity

    f=Q W I_alpha Q f+Q W[chi_delta,I_alpha]v.

By (1),(4),(5), ||Q W I_alpha Q||_(L1->L1)<=kappa'<1 for sufficiently
small alpha, with some fixed kappa'<1. By (2), the last term is bounded
in L1 by K_delta alpha M. Hence

    ||1_(S_delta^c) v||_1<=K_delta alpha M.              (6)

This retains the whole complementary block and infinity. It is obtained
at every fixed delta before taking alpha small. No merger scale, radius
alignment or moment passage under weighted L2 convergence is used.

## 3. Both signs carry a definite fraction of the unweighted mass

Define A_m=(a^m-b^m)/(a-b), with its continuous diagonal value. It is
positive, bounded above by a state-uniform K_m, and

    A_m>=max(a,b)^(m-1).

Consequently on E_eta={A_m<=eta}, (4)'s scalar precursor gives
W<=K eta^gamma, gamma=(2-m)/(m-1)>0. The full envelope (4) also remains
valid after restriction to this measurable set. Integrating (3), Tonelli
and (1) give

    int_(E_eta)|v| <=sup_y I_alpha(1_(E_eta)W)(y) M
                   <=[K eta^gamma+K alpha] M.           (7)

First fix eta>0 small, then alpha small, so the bracket is at most 1/2.
Thus int A_m|v|>=eta M/2. Since int(a^m-b^m)=0 exactly, setting
v_+=max(v,0), v_-=max(-v,0) gives

    Delta_m:=int A_m v_+=int A_m v_-=½ int A_m|v|
             >=eta M/4,
    int v_+, int v_- >=c_0 M,                           (8)

where c_0>0 depends only on the fixed parameters and the chosen eta.
This step pays the passage from weighted normalization moments to actual
L1 sign masses; it is not presumed from the sign-changing property alone.
For each fixed delta, (6) and (8) now imply, for sufficiently small alpha,

    int_(S_delta) v_+, int_(S_delta) v_- >=c_0 M/2.      (9)

## 4. The exact max/min comparison has only an O(alpha) norm cost

The two densities a_vee=max(a,b), a_wedge=min(a,b) are nonzero legal
quotient competitors; their lack of smoothness is immaterial. For j=m,n
put Delta_j=½ int|a^j-b^j|. Then

    int a_vee^j=1+Delta_j, int a_wedge^j=1-Delta_j,
    D_alpha(a_vee)+D_alpha(a_wedge)
                     =2C_alpha+2D_alpha(v_+,v_-).       (10)

The factor two follows by writing a=c+v_+, b=c+v_-, c=min(a,b), and
expanding the full symmetric Riesz pairings. Both norm constraints and
all cross interactions are retained. Sharp quotient maximality implies

    2D_alpha(v_+,v_-)
       <=C_alpha [F_alpha(Delta)+F_alpha(-Delta)-2],
    F_alpha(z)=(1+z_m)^e_A(1+z_n)^e_B.                 (11)

For actual small-alpha pairs Delta_m,Delta_n tend uniformly to zero by
the endpoint convergence already stated, so both are at most 1/2.
At alpha=0, the positive exponents sum to one. The weighted geometric
mean F_0 is concave and hence F_0(Delta)+F_0(-Delta)<=2. On the fixed
square [-1/2,1/2]^2, its Hessian depends smoothly on alpha and
||D^2F_alpha-D^2F_0||<=K alpha. Taylor's integral formula with the
symmetric arguments cancels both linear terms and gives

    F_alpha(Delta)+F_alpha(-Delta)-2
                    <=K alpha(Delta_m^2+Delta_n^2).     (12)

There is no assertion that F_alpha itself is concave for positive alpha.
Uniform boundedness of the actual peaks gives
Delta_j<=K_j M, by |a^j-b^j|<=j max(a,b)^(j-1)|v|. Since C_alpha stays
bounded, (11)-(12) yield the full upper bound

    D_alpha(v_+,v_-)<=K_3 alpha M^2.                    (13)

The constant K_3 is independent of any collar width or selected state.

## 5. The actual radial interaction on a thin fixed collar contradicts (13)

Take 0<delta<R_*/4. For r,t in [R_*-delta,R_*+delta], average the original
Gamma kernel over the two spheres. For each first direction omega,
restrict the second direction to a cap of angular radius delta/R_*.
Its measure is at least c_N delta^(N-1); on it |r omega-t eta|<=K delta.
Since alpha<N and c_N(alpha)>=c alpha for small alpha, the normalized
double sphere average satisfies

    average_(omega,eta) I_alpha(r omega-t eta)
                         >=c_1 alpha delta^(alpha-1).  (14)

All fixed R_* and sphere factors are absorbed in c_1>0, uniformly for
delta in this range and sufficiently small alpha. The same cap estimate
works in N=2. Possible diagonal singularities only increase this lower
bound; finiteness of the whole pairing follows from endpoint HLS.

The functions v_+,v_- are radial, nonnegative and in the HLS source class.
Their full pairing is at least its S_delta by S_delta part. Actual radial
integration of (14) and (9) therefore gives

    D_alpha(v_+,v_-)>=c_2 alpha delta^(alpha-1) M^2,     (15)

where c_2>0 is independent of delta and alpha after the earlier fixed
parameter choices. No assertion that the signs have disjoint angular
supports is made: each radial sign shell contains all directions.

Choose delta once so small that c_2/delta>2K_3. Then choose alpha>0
sufficiently small to satisfy all preceding thresholds at this delta
and delta^alpha>1/2 (or a stricter constant if needed). Equations
(13),(15) are incompatible when M>0. Adjusting the strict choice, for
example c_2/delta>4K_3, makes the contradiction immediate. Thus M=0
and a=b a.e. This argument works even if M is exponentially small;
only its positivity is used before cancelling M^2.

## 6. Return to the original equation and retained limits

Existence is the retained original admissible-range theorem. Every
original nonnegative ground state has a radial decreasing representative
after translation by the separately reviewed full-class symmetry entrance.
The quotient gauge does not collapse different fixed-coefficient states:
their original Nehari and Pohozaev identities fix the ratio A/B, while
their common minimizing energy E=alpha/(N+alpha)(A/2+B/q) fixes A and B.
Thus c=(A/B)^(1/(q-2)) and ell=(c^2 A)^(1/N) are the SAME for every state
at the fixed tuple. Equality of centered normalized densities gives equality
of centered original nonnegative functions. Only the original translations
remain, precisely as asserted in Target IV.

All choices above are made in the order: fixed N,p,q; fixed eta; fixed
sufficiently thin delta; sufficiently small alpha. Every convergence
entrance is uniform in the all-state sequential sense, so their finite
collection of thresholds gives one alpha_0(N,p,q)>0. No explicit value or
uniformity near the endpoints of p,q is proved. No smallness hypothesis
on a selected state, added H1 condition, radial-only minimization, unique
Jacobi mode or shared merger profile is used.

## Provenance and current credit

New mechanism: a weighted L1 COLUMN estimate on the density secant pays
actual sign-mass localization; a lattice competitor then retains a positive
cross interaction enhanced by inverse collar thickness. This is different
from the failed L2 moment passage, adverse linear-midpoint quartic and
generic mixed-power normalization bound. Those historical failures remain.

Primary local inputs: accepted v2 `peak-bulk-and-collar-T0.md`, SHA256
98E49A065FBA65ABE619C51752E95F465122BB675307B8E6027CA9FC30A32333,
its actual mathematical review and whole-class source admission; the
reviewed general high-q positive original-profile/tail entrance and the
full-real quotient/symmetry bridge pinned there. Only Target I is used.
Their exact scopes and transitive qualifications must be preserved in the
new independent review and source-admission manifest.

The preceding argument is a complete author proof candidate, with disclosed
mechanism collaboration, pending the distinct nonauthor check. It would be
a small-order part of original uniqueness, not completion of the whole
original parameter problem or its independent endpoint/regularity questions.
No Lean, formal scaffold, knowledge-receiver write or public upload occurred.
