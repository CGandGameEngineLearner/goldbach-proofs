> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Small-t mixed-log maximizers: bounded pair-isolation interface design

2026-09-13. Authors of this new design: TFC project records.
This is a bounded mathematical consumer screen, with the source worker's
coauthor exposure disclosed. It is not independent proof review, a new
public declaration, source admission, or an accepted theorem. The frozen
finite-t entrance coverage packet is unchanged and does not automatically
cover or admit this distinct uniqueness consumer. No external query,
checker, canonical write, Lean work or experiment is performed here.

## 1. Exact target to test and retained interfaces

Fix N>=2 and 1<m<2, put delta=2-m. Let M_m be the FULL nonnegative
measurable class A(f)=int f^m=B(f)=int f^2=1, with the same Gamma-normalized
finite-part J as the original problem. Set E(f)=int f^2 log f, 0 log 0=0,
and K_t=J-tE. At t=0 use J alone; at t>0 an infinite near form or positive
entropy is assigned value minus infinity. The negative entropy is bounded
on M_m by C_m int f^m. Write S_t for the full supremum and G_t for its
centered radial nonincreasing maximizers, when they exist.

The bounded proposed consumer is at-most-one G_t for all sufficiently
small t>=0, using the old t=0 radial kernel exclusion and G_0 singleton.
We do not impose a positive minimum, a bounded peak, H1, a legal dilation
generator, or L1 as a new public hypothesis on these maximizers. Nonemptiness
for t>0 must be supplied by an independently accepted existence/entrance
argument. The current actual-coupled-entrance-T0 is under review and is not
credited here as accepted existence. The argument below is conditional only
in this explicit sense when phrased as a statement about nonempty G_t.

Exact accepted interfaces, matched to the immutable index-50 snapshot:

* IR, proof-v1 Sections 1-2 and 6: actual endpoint form/domain and kernel
  exclusion, full annular core, and the normalized-pair compactness method.
  Section 5 equation (5.3) supplies the all-L2 near-form frequency lower
  bound. Section 5's actual-maximizer compactness is NOT quoted as a theorem
  for the new K_t states.
* LIFT, proof-v1 Section 6: G_0 is a singleton at every fixed N,m. Section 1
  supplies the norm-restoration and far-tail pattern. Its positive-alpha
  near-value hypothesis is NOT asserted to be the same as J-near-maximality;
  the needed order-zero adaptation is displayed in Section 3 below.
* NP1, proof-v1 Sections 3-4 and 7-8: the generic signed rough sphere/Mellin
  identities and finite-form comparison. Crucially, Section 4 lines408-412
  explicitly permits any fixed Ls, 1<s<2, instead of L1. These all-fixed-m
  internal foundations, separately reviewed by IR, are used; NP1's public
  near-m=2 uniqueness range is not enlarged.

No new FLS theorem for a t>0 potential is used. The potential need not be
monotone in radius for the pair compactness below.

## 2. New full-class normalization, support and Euler legality

For nonzero g with finite quantities, let A=int g^m, B=int g^2,
c=(A/B)^(1/delta), d^N=1/(c^2 B), and N(g)(x)=c g(x/d). The retained
scaling identity and direct entropy scaling give

    J(N(g))=J(g)/B+log d,
    E(N(g))=E(g)/B+log c.

Thus every f in G_t satisfies, over the whole finite class,

    Phi_t(g)=K_t(g)/B + c_t log B - b_t log A <= S_t,
    b_t=(2/N+t)/delta,       c_t=(m/N+t)/delta.             (2.1)

The coefficients in the Euler equation are therefore exactly

    a_t=m(2/N+t)/(2 delta),       mu_t=S_t-a_t,
    J(f,phi)=a_t int f^(m-1)phi + mu_t int f phi
                                      +t int f log f phi. (2.2)

Indeed c_t-t/2=a_t. This identity retains the original finite-part constant;
there is no arbitrary additive gauge in mu_t.

A centered decreasing f in G_t cannot have finite essential support. A
nonzero smooth nonnegative annular bump phi separated from that support
has strictly positive finite J(f,phi). For g=f+epsilon phi, the interaction
has positive linear gain, while changes of A and B are O(epsilon^m) and
O(epsilon^2). The new entropy contribution on the disjoint bump is

    epsilon^2 E(phi)+epsilon^2 log epsilon B(phi)=o(epsilon).

In (2.1) every cost is o(epsilon), contradicting maximality. This is a new
adaptation of the old support proof. Radial monotonicity then gives a
positive essential lower bound on each compact ball; radial normalization
gives a finite upper bound on each compact annulus. Hence compact smooth
signed ANNULAR variations are legal and differentiate (2.1). Their local
bounded value range justifies the entropy derivative in (2.2). Annular
variations suffice for the complete form core used later. No C1 regularity
or pointwise Euler formula is needed.

## 3. Actual near-zero maximizers approach the old unique anchor

For a radial f with finite H, in Lm intersect L2, the radial Lm envelope
f(r)<=C r^(-N/m) gives int f^2 log(1+|x|^2)<infinity. NP1 Section 4's Ls
extension with s=m then places f's sphere image in the maximal sphere form
and gives finite absolute entropy. This applies in particular to the old
unique f_0 in G_0; write E_0=E(f_0)<infinity. It also applies to each actual
finite-value radial K_t maximizer, without an origin peak assumption.

For any normalized f with finite entropy, Jensen with the probability
measure f^2 dx gives

    (m-2) E(f)=int log(f^(m-2)) f^2 dx
                             <=log int f^m=0.

Thus E(f)>=0. Zeros have zero probability and cause no difficulty. For
t>0 and f_t in G_t, comparison with f_0 and J(f_t)<=S_0 gives

    S_0-t E_0 <= S_t=J(f_t)-t E(f_t) <= J(f_t) <= S_0,
    0<=E(f_t)<=E_0.                                      (3.1)

In particular S_t->S_0 and J(f_t)->S_0 for EVERY choice as t->0+.

Here is the actual near-J-max compactness adaptation. For radial f_j in
M_m with J(f_j)->S_0, the uniform far bound and finite-part identity bound
H(f_j). The near-form Fourier multiplier is >=c log(2+|xi|)-C, by the
retained IR (5.3). Together with the radial Lm square-tail bound this gives
strong L2 subsequential compactness and a centered decreasing a.e. limit f,
with B(f)=1 and A(f)<=1. Correlations converge uniformly by strong L2.
Finite far annuli and the retained Lm correlation/kernel tail bound pass
the far term; Fatou for H gives J(f)>=S_0. If A(f)<1, the exact normalization
would yield

    J(N(f))=J(f)-2 log A(f)/(N delta)>S_0,

contradicting the FULL supremum. Thus A(f)=1; Scheffe gives strong Lm and
f belongs to G_0. Since G_0 is the old singleton, all choices f_t approach
f_0 in Lm and L2. This argument uses no t>0 Euler tail bootstrap.

## 4. The signed pair enters before uniform estimates

For two distinct f_1,f_2 in G_t set d=f_1-f_2, Z=||d||_2>0 and h=d/Z.
For this FIXED pair, h is in Lm intersect L2 with finite H and finite square
spatial log-at-infinity moment, because |h|^2<=C_Z(f_1^2+f_2^2). The signed
NP1 Section 4 Ls entrance and Section 7 maximal closed-domain identity give

    v=Uh,       U h(s)=sqrt(sigma) exp(Ns/2) h(exp s),
    E_M(v)<infinity,      int |s| |v(s)|^2 ds<infinity,
    -2J(h)=E_M(v)+int(c_M-2s)|v(s)|^2 ds.                 (4.1)

Polarization against smooth annular tests is legal. This holds BEFORE
uniform estimates and before using Z->0. No uniform estimate is inferred
from merely dividing fixed-pair finite quantities by Z.

The needed global entropy derivative on a one-sided segment is also legal.
For g_u=(1-u)f_2+u f_1 and d=f_1-f_2, its derivative is
int (2g_u log g_u+g_u)d. The absolute integrand is bounded, uniformly in
0<=u<=1, by an integrable multiple of

    sum_i f_i^m + sum_i f_i^2(1+log_+ f_i).               (4.2)

For g_u<=1 use |g_u log g_u|<=C_m g_u^(m-1), followed by Holder for
mixed m powers. For g_u>1, use g_u<=f_1+f_2<=2 max(f_1,f_2) and
|d|<=f_1+f_2; the resulting maximum square/log terms are bounded by the
displayed sum. This proves the derivative by domination, including the
one-sided endpoints. A rough global Euler self-test is unnecessary.

Let A_12=(f_1^(m-1)-f_2^(m-1))/(f_1-f_2) and
B_12=(f_1 log f_1-f_2 log f_2)/(f_1-f_2), with derivative values at equality.
Both segments applied to (2.1), with their opposite endpoint signs, give

    J(h)>=a_t int A_12 h^2 + mu_t + t int B_12 h^2.       (4.3)

The low-power integral is finite by Holder. For M=max(f_1,f_2) and
z=min(f_1,f_2)/M in (0,1], direct algebra gives

    B_12=log M-z log z/(1-z),
    log M<=B_12<=log M+1,                               (4.4)

where the quotient's value at z=1 is 1. Also
A_12>=(m-1)M^(-delta). Absolute finiteness of the logarithmic potential
integral follows from |B_12|d^2<=M^2(1+|log M|): for M<=1 this is bounded
by C_m M^m, and for M>1 by the square/positive-entropy sum in (4.2).

## 5. Uniform confinement and the actual old-kernel contradiction

For t_j->0+ and two different G_(t_j) members, Section 3 puts both profiles
at the SAME f_0 in Lm and L2. Put v_j=Uh_j and

    V_j(s)=c_M-2s+2mu_(t_j)+2a_(t_j) A_(12,j)(exp s)
                                      +2t_j B_(12,j)(exp s).

Equations (4.1)-(4.3) yield

    E_M(v_j)+int V_j |v_j|^2<=0,             ||v_j||_2=1.  (5.1)

For t in any fixed bounded interval, a_t is uniformly positive. For M<=1,
the elementary exponential-versus-linear estimate gives

    2a_t(m-1)M^(-delta)+2t log M
                                      >=c M^(-delta)-C. (5.2)

For M>=1 both secants have nonnegative lower bounds. Using
M(exp s)<=C exp(-Ns/m), these facts give a single lower weight for V_j,
bounded below and tending to infinity at both ends: it is at least
-2s-C at the negative end, and c exp(N delta s/m)-2s-C at the positive end.
This estimate needs no monotonicity of V_j or bound on a peak. A fixed
shift in (5.1) uniformly controls E_M(v_j) and the confining weighted norm.
IR Section 2's elementary compactness argument gives strong L2 convergence
to a norm-one v after a subsequence, and weak kinetic-form convergence.

On each compact physical annulus, choose inner/outer radii of a.e. profile
convergence. Radial order and positivity of f_0 give common finite upper
and positive lower bounds there. Hence A_(12,j)->(m-1)f_0^(m-2) a.e.,
B_(12,j) is locally uniformly bounded, and

    V_j(s)->V_0(s)=c_M-2s+2mu_0+2a_0(m-1)f_0(exp s)^(m-2).

Fatou with the ACTUAL nonnegative weights V_j+C, not merely the coarser
confinement, puts h=U^(-1)v in the full old H_0 form domain. Subtract the
two compact annular Euler equations (2.2) and divide by Z_j. Weak kinetic
convergence, locally bounded coefficient convergence and strong L2 pass
the equation to B_0(h,phi)=0 on the annular core. The retained full-core
result extends it to all form tests. The norm-one h would be an actual
radial H_0 kernel vector, contrary to the reviewed IR kernel exclusion.
No second-mode/nodal assertion for any t>0 was inserted into this argument.

## 6. First remaining interfaces and appropriate next test

This screen identifies no first algebraic/domain obstruction to the
small-t pair route at its stated conditional nonempty-G_t scope. The new
normalization, entropy-segment domination, full-support adaptation and
uniform confinement are author deductions needing their own complete
independent assessment if promoted. They are not paid merely by the old
IR theorem's existence. Nonempty G_t at every small t must be joined to an
actual accepted model-attainment/entrance result, not asserted from the
present screen alone.

The immediate bounded next test is independent verification of this
specific adaptation and its existence join, if the parent promotes it.
The argument would concern centered radial FULL-CLASS model maximizers,
not all nonradial stationary states. It does not by itself give uniqueness
of original ground states at positive alpha: a quantitative original-pair
return through the changing-alpha operators is still unpaid. Likewise it
supplies no explicit small-t width, no all-t uniqueness, no overlap of
unknown Q-PLUS/v5 widths, and no joint moving-p result. Confinement for
bounded t is not a substitute for an unknown kernel exclusion at t>0.

The parent remains OPEN, T0-T2, before Lean. This note does not amend the
frozen source ledger or constitute a helper publication.
