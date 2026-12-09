> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Actual small-alpha peak, bulk gap and fixed-collar kernel localization

2026-09-12. Bounded T0 author work by
`项目内部记录`, developing the root's peak/bulk
prediction and its smooth-commutator correction. This is not an admitted
macro, independent proof verdict, accepted uniqueness theorem, canonical
publication, new external-source claim or Lean/formalization. Parent OPEN.
The exact selected source bindings and read scopes are in
`selected-inputs.json`.

## 1. Scope and the actual retained entrances

Fix N>=2, 1<p<2 and finite q>2p, all independent of alpha. We consider
all sufficiently small positive alpha in the original admissible range
0<alpha<min(2,N,N(p-1)), and EVERY nonnegative original ground state.
The original state is nonzero in L2 intersect Lq, solves the unit
Gamma-normalized equation, has its own original P=0, and minimizes
energy over all nonzero REAL competitors on their own original P=0.
Center it using the retained all-state radial nonincrease conclusion.
No selected branch or fixed-mass replacement is made.

The complete retained `alpha-zero-shape/statement.md`, `shape-proof.md`
and its full independent `proof-review.md` were read. Their exact
strict-sector result gives the following whole-sequence statement for
arbitrary actual states, with A=int u^2 and B=int u^q:

    c=(A/B)^(1/(q-2)), ell^N=c^2 A,
    w(x)=c u(ell x), int w^2=int w^q=1,
    w -> 1_(B_*) in L2 and Lq as alpha->0.                 (1.1)

B_* is the centered volume-one ball. The same reviewed all-state
quotient comparison gives its interaction C_alpha equal to the best
quotient constant, independent of the state, and C_alpha->1. That
constant limit is the already attributed GHLM Proposition 2.1 input.
It is not a new source result here. The old critical q=2p exception
is not used or extended.

The per-finite-alpha bounded continuous everywhere-positive entrance
is also actually covered: Sections 1--3 of
`large-q-original-profile-applicability.md` have the exact range
0<alpha<min(2,N), 1+alpha/N<p<2, q>2p and EVERY full-real-own-P
original state. Its positivity, lower-integrability and upper-bootstrap
arguments yield bounded continuous positive u at each such tuple;
the independent forced-actual-Hamiltonian review consumes that exact
entrance without a q<=2p substitution. No uniform bound from that
fixed-tuple result is assumed here. Its role is to make the finite
peak and pointwise Euler equation legitimate BEFORE the new uniform
estimate below.

Set

    m=2/p in (1,2), n=q/p>2,
    rho=w^p, int rho^m=int rho^n=1,
    sigma=|S^(N-1)|, omega_N=sigma/N,
    R_*=omega_N^(-1/N), B_*=B_(R_*),
    a_alpha=Gamma((N-alpha)/2)
                    /[pi^(N/2)2^alpha Gamma(alpha/2)],
    I_alpha(x)=a_alpha |x|^(alpha-N).

The power inequality and Holder applied to (1.1) give

    rho -> 1_(B_*) in Lm and Ln,
    Dcal_alpha(rho):=int (I_alpha*rho)rho=C_alpha->1.       (1.2)

All convergence statements in this note are uniform over actual-state
choices in the sequential sense: a failure of uniformity would choose
alpha_j->0 and a violating state at each alpha_j, contradicting the
corresponding all-choice sequential argument. No uniformity in varying
N,p,q is asserted. Historical pause wording in old review records is
preserved provenance and is superseded by the current continuous grant.

## 2. Exact normalized Euler equation from the full quotient

The retained original quotient exponents are

    e_A=[q(N+alpha)-2Np]/[N(q-2)],
    e_B=2[N(p-1)-alpha]/[N(q-2)].

For densities, the quotient is
Dcal_alpha(f)/(int f^m)^e_A(int f^n)^e_B. Its supremum is attained
by each actual normalized rho, and m e_A+n e_B=2. Since rho is
continuous and positive on every compact set, compact smooth signed
variations are legal for both sufficiently small signs. Differentiating
the quotient at its two unit integrals gives

    2 I_alpha*rho
       =C_alpha[m e_A rho^(m-1)+n e_B rho^(n-1)].

All terms are finite: near convolution uses bounded rho at this fixed
alpha, while its far part is bounded by Lm and the far kernel in L^(m').
Continuity of the convolution and rho extends the weak identity to
every point, including the origin. Thus exactly

    I_alpha*rho=C_alpha g_alpha(rho),
    g_alpha(t)=theta_alpha t^(m-1)+(1-theta_alpha)t^(n-1),
    theta_alpha=e_A/p
       =[q(N+alpha)-2Np]/[Np(q-2)],
    1-theta_alpha=n e_B/2.                               (2.1)

Both coefficients are positive for small admissible alpha and sum to
one. In particular this theta is not the AM-GM interpolation theta
appearing elsewhere in the old shape proof. Its limit is

    theta_0=m(n-2)/[2(n-m)],
    1-theta_0=n(2-m)/[2(n-m)],
    g_0'(1)=1+(2-m)(n-2)/2>1,
    kappa_0=1/g_0'(1)<1.                                (2.2)

## 3. The actual normalized peak tends to one

Let M_alpha=rho(0)=||rho||_infinity, finite by Section 1 and radial
nonincrease. The two normalizations imply M_alpha>=1: if it were
less than one, int rho^n<=M_alpha^(n-m)int rho^m<1.

Choose a fixed small alpha_bar<N/m. For 0<alpha<=alpha_bar, Holder
with ||rho||_m=1 gives

    int_(|y|>1)|y|^(alpha-N)rho(y)dy
       <=[sigma/(m'(N-alpha)-N)]^(1/m')<=C.                (3.1)

The denominator has a fixed positive lower bound after reducing
alpha_bar if necessary. At the peak, the near part is at most
(sigma/alpha) M_alpha. Hence (2.1) gives

    C_alpha g_alpha(M_alpha)
       <=b_alpha M_alpha+C a_alpha,
    b_alpha=a_alpha sigma/alpha ->1,
    a_alpha=O(alpha).                                    (3.2)

The exact Gamma recurrence is
b_alpha=Gamma((N-alpha)/2)/[Gamma(N/2)2^alpha Gamma(1+alpha/2)],
so the asserted limits follow without an unnormalized-kernel convention.

For sufficiently small alpha, C_alpha and 1-theta_alpha have positive
uniform lower bounds and b_alpha is bounded. Since M_alpha>=1,
the n-power term alone in (3.2) yields

    c M_alpha^(n-2)<=b_alpha+C a_alpha/M_alpha<=C',

and n>2 gives a state-independent finite upper bound M_alpha<=M_bar.

Now any sequence of actual peaks has a subsequence converging to
M in [1,M_bar]. Passing in (3.2) gives g_0(M)<=M. On the other hand,
for t>=1,

    d/dt [g_0(t)/t]
      =t^(m-3)[-theta_0(2-m)
                    +(1-theta_0)(n-2)t^(n-m)]>0.          (3.3)

At t=1 the bracket is (2-m)(n-2)/2>0, and it increases thereafter.
Since g_0(1)=1, g_0(t)>t for all t>1. Thus M=1. Every subsequence
has this only possible cluster value, proving

    M_alpha ->1                                         (3.4)

uniformly over actual states. The proof used actual finite-alpha
boundedness to evaluate the peak but derived its UNIFORM bound and
limit independently. It did not replace a possibly infinite supremum
by a formal Euler evaluation.

## 4. The normalized Jacobi weight and its uniform bulk limits

Define the coefficient for the ACTUAL normalized potential equation by

    W_alpha(x)=[C_alpha g_alpha'(rho(x))]^(-1)>0.          (4.1)

Because C_alpha and theta_alpha stay bounded below and rho<=M_bar,

    W_alpha<=C rho^(2-m)<=C M_bar^(2-m).                  (4.2)

This also handles small rho without assuming a positive lower bound
at infinity. The radial Lm normalization gives
rho(r)<=(omega_N r^N)^(-1/m), so

    W_alpha(x)<=C(1+|x|)^(-gamma),
    gamma=N(2-m)/m=N(p-1)>0.                             (4.3)

All constants are state-independent for sufficiently small alpha.
In particular, fixing any t>max(1,N/gamma) gives a uniform L^t bound
on W_alpha. This t is fixed before sending alpha to zero.

For any fixed 0<delta<R_*/4, radial monotonicity and (1.2) give
rho(R_*-delta)->1 and rho(R_*+delta)->0. For the first assertion,
a value bounded below one forces a nonvanishing error on an inner
annulus extending toward R_*, while a value bounded above one forces
an error on an inner ball. For the second, a positive value forces
an error on an exterior annulus. Their volumes are fixed and positive.
The same contradiction works uniformly over choices of actual states.
Together with the peak bound (3.4), monotonicity consequently gives

    rho ->1 uniformly on |x|<=R_*-delta,
    rho ->0 uniformly on |x|>=R_*+delta.                  (4.4)

The first convergence includes the origin; shape convergence alone
would not have paid that endpoint. Equations (2.2), (4.1)-(4.2) imply

    W_alpha ->kappa_0 uniformly on |x|<=R_*-delta,
    W_alpha ->0 uniformly on |x|>=R_*+delta.              (4.5)

There is no claim that sup W_alpha tends to kappa_0: the omitted
transition collar may carry a larger value. Nor is W_alpha assumed
monotone globally.

## 5. This is the true original Jacobi operator in a fixed gauge

It is necessary to distinguish the fixed rescaling of a given state's
Jacobi equation from differentiating a normalization chosen anew along
an unknown family. Let V_o=I_alpha(u^p), F_o(V_o)=u^p and
W_o=F_o'(V_o) be the original potential and its derivative. With the
c,ell of (1.1),

    rho(x)=c^p F_o(V_o(ell x)),
    Z(x)=I_alpha*rho(x)=c^p ell^(-alpha)V_o(ell x).

Thus the derivative of rho as a function of Z is exactly

    W_alpha(x)=ell^alpha W_o(ell x).                     (5.1)

This also follows by comparing (2.1) with the original inverse equation:

    Z=ell^(-alpha)[c^(2p-2)rho^(m-1)
                                      +c^(2p-q)rho^(n-1)].

To check the constants independently, the original Nehari and own-P
identities give theta_alpha=A/(A+B), and the normalized interaction is
C_alpha=c^(2p)ell^(-(N+alpha))(A+B). Since ell^N=c^2 A,

    C_alpha theta_alpha=ell^(-alpha)c^(2p-2),
    C_alpha(1-theta_alpha)=ell^(-alpha)c^(2p-q),

as required. No parameter-dependent multiplier has been dropped.

Let T_alpha=sqrt(W_alpha) I_alpha sqrt(W_alpha) on ordinary L2.
The exact weighted actual-kernel entrance identifies original radial
Jacobi fields with unit eigenvectors of T_o=sqrt(W_o)I_alpha sqrt(W_o).
For the unitary dilation

    (U_ell f)(x)=ell^(N/2)f(ell x),

Riesz homogeneity and (5.1) give

    T_alpha U_ell=U_ell T_o.                             (5.2)

Thus a normalized TRUE original unit kernel is transported to a
normalized true unit kernel of T_alpha, preserving its L2 norm and
radial character. The constants c,ell are fixed at that base state.
We do not differentiate them along a hypothetical family and thereby
insert or remove tangent/dilation directions. No assertion that a
unit kernel exists is made.

## 6. A uniform gap for the compression outside a fixed collar

For a nonnegative weight v bounded by the envelope (4.3), choose the
fixed t from Section 4 and restrict alpha<N/(2t). Near/far splitting
and Holder give, uniformly in x,

    I_alpha*v(x)
      <=b_alpha ||v||_infinity
          +a_alpha ||v||_t
             [sigma/(t'(N-alpha)-N)]^(1/t').              (6.1)

The last factor is uniformly bounded, so its contribution is O(alpha)
when ||v||_t is uniformly bounded. This estimate applies also to
discontinuous restrictions of W_alpha; no regularity of v is required.

The positive weighted Schur test for
sqrt(v(x)) I_alpha(x-y) sqrt(v(y)), with Schur weight sqrt(v), gives

    ||sqrt(v) I_alpha sqrt(v)||_(2->2)
                               <=sup_x I_alpha*v(x).    (6.2)

Where v vanishes one applies the test on its support; the kernel is
zero off that support. Symmetry supplies the second Schur bound.
For v=W_alpha, (6.1)-(6.2) also give a uniform finite bound on the
whole T_alpha. This is a direct bound, not an operator-norm assertion
that I_alpha approaches the identity.

Let

    S_delta={x: ||x|-R_*|<delta},
    P_delta=1_(S_delta), Q_delta=I-P_delta.

Then Q_delta T_alpha Q_delta is precisely the sandwich with
v=W_alpha 1_(S_delta^c). By (4.5), its essential supremum tends to
kappa_0<1, uniformly over actual states; its L^t norm is uniformly
bounded by (4.3). Hence for any fixed kappa in (kappa_0,1), after
reducing alpha_delta>0 if necessary,

    ||Q_delta T_alpha Q_delta||<=kappa<1                 (6.3)

for all 0<alpha<alpha_delta and all actual states. The width delta
and kappa are fixed before alpha and the state are selected. There
is no numerical alpha_delta or uniform estimate as delta decreases.

Already (6.3) proves positive collar mass for a normalized true kernel.
The exact block equation gives

    Q_delta psi=(I-Q_delta T_alpha Q_delta)^(-1)
                                      Q_delta T_alpha P_delta psi. (6.4)

The inverse norm is at most 1/(1-kappa), and the whole T_alpha is
uniformly bounded. Thus ||Q_delta psi||<=C_delta||P_delta psi||,
so a fixed positive fraction of unit mass lies in the collar. The
next section strengthens this using a smooth commutator rather than
discarding the cross-collar block.

## 7. Smooth commutator: full concentration in each fixed collar

Choose a smooth radial 0<=chi_delta<=1, identically zero on
S_(delta/2), identically one outside S_delta, and globally Lipschitz
with L_delta<=C/delta. It is constant near x=0 and therefore smooth
there as a function on R^N, including in N=2.

The absolute kernel of [chi_delta,T_alpha] is

    sqrt(W_alpha(x)) I_alpha(x-y) sqrt(W_alpha(y))
                                  |chi_delta(x)-chi_delta(y)|.

With Schur weight sqrt(W_alpha), the row integral divided by that
weight is

    int I_alpha(x-y)W_alpha(y)
                          |chi_delta(x)-chi_delta(y)|dy. (7.1)

On |x-y|<1, use the uniform W bound and the Lipschitz difference:

    near term<=a_alpha sigma ||W_alpha||_infinity
                            L_delta/(alpha+1)=O_delta(alpha).

On |x-y|>=1, the difference is at most one, so the same L^t far
estimate as (6.1) gives O(alpha). The absolute kernel is symmetric,
so both Schur bounds agree. Consequently

    ||[chi_delta,T_alpha]||_(2->2)<=C_delta alpha          (7.2)

uniformly over actual states. This is an estimate of the actual
singular integral on changing vectors. It makes no use of an invalid
operator-norm limit I_alpha->Id.

Let T_alpha psi=psi and ||psi||_2=1. Then exactly

    (I-T_alpha)(chi_delta psi)=[chi_delta,T_alpha]psi.

The vector chi_delta psi is supported outside S_(delta/2). Applying
(6.3) with delta/2 and taking the real part of its L2 pairing yields

    (1-kappa)||chi_delta psi||_2^2
       <=<chi_delta psi,(I-T_alpha)chi_delta psi>
       <=C_delta alpha ||chi_delta psi||_2.

If the norm is zero the conclusion is immediate; otherwise divide
by it. Since chi_delta=1 outside S_delta,

    ||1_(S_delta^c)psi||_2<=C'_delta alpha,
    ||1_(S_delta)psi||_2^2>=1-(C'_delta)^2 alpha^2.         (7.3)

These hold for every normalized true original weighted radial kernel
after the fixed rescaling (5.2), at all sufficiently small alpha,
uniformly over the base states. They give FULL concentration in every
fixed collar, improving the positive-fraction conclusion. They do not
give a collar width delta(alpha), since the constants and thresholds
are allowed to depend on the fixed delta.

## 8. Exact shell consumer and the remaining limitation

The collar reduction still contains its full feedback. Combining the
two block equations gives

    P_delta psi=K_(alpha,delta) P_delta psi,
    K_(alpha,delta)=P_delta T_alpha P_delta
       +P_delta T_alpha Q_delta
          (I-Q_delta T_alpha Q_delta)^(-1)
                                      Q_delta T_alpha P_delta. (8.1)

Neither the feedback term nor the sharp-boundary cross operator has
been set to zero. The smooth commutator proves the bound on ACTUAL
unit vectors in (7.3); it does not assert a small operator norm for
every hard cross-collar block, whose two supports can touch. Thus
(8.1), rather than the uncorrected collar compression alone, is the
exact reduced kernel problem.

Norm-one vectors can concentrate on a shrinking neighborhood of the
sphere without a nonzero strong L2 limit. Indeed (7.3), first with
fixed delta and then delta->0, implies such a sequence is weakly zero
in L2: test against any fixed L2 function and use that its norm on
S_delta tends to zero as delta decreases. This is compatible with
unit norm and supplies no contradiction. The actual linear moments
may constrain cancellations inside the layer, but they have not been
used to exclude layer concentration here. No regular limiting shell
Jacobi equation, profile of the layer, angular/radial kernel exclusion,
or original uniqueness is inferred.

The bounded mechanism therefore succeeds at its stated scope: actual
normalized peaks tend to one; the Jacobi weight has the strict bulk
limit kappa_0<1 with a uniform decaying envelope; all fixed off-collar
compressions have a uniform gap; and the exact smooth commutator
forces (7.3). There is no identified internal gap in these deductions
at the retained source interfaces, subject to subsequent independent
review. The first unproved successor is an actual transition-layer
operator/equality analysis retaining (8.1), not a missing bulk estimate.
The separate planar model under construction by root is not a premise
or an actual-state theorem of this note.
