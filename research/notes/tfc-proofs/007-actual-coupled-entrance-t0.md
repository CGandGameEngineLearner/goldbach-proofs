> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Actual-state entrance to the coupled order/exponent limit

2026-09-13. Author: TFC project records. Bounded T0 author candidate, awaiting independent
mathematical and changed-context source/fidelity review. Not accepted, not a
uniqueness theorem, not a Lean proof. Original TFC parent remains OPEN.

## 1. Proposed precise consumer

Fix N>=2 and 1<p<2, put m=2/p in (1,2). Let alpha_j>0 tend to zero,
let t_j>=0 tend to a finite t>=0, and set q_j=p(2+alpha_j t_j).
For every choice of original nonnegative ground states at these parameters,
use an actual decreasing center and normalize their densities by amplitude
and space so that f_j>=0 is radial nonincreasing and

    A(f_j)=int f_j^m=1,     B(f_j)=int f_j^2=1.          (1.1)

These normalizations are comparison coordinates, not an equivalence in the
fixed-coefficient uniqueness question. Original states still minimize E on
their own P=0 over all real competitors; no H1 assumption is introduced.
The retained original-class quotient/symmetry interface is used at each
individual finite tuple, without assuming its constants uniform in j.

Proposed conclusion: every such sequence has a subsequence converging
strongly in Lm and L2 to a centered radial nonincreasing GLOBAL maximizer
of

    K_t(f)=J(f)-t Ent(f),
    J(f)=int -log|xi| |hat f(xi)|^2 dxi,
    Ent(f)=int f^2 log f,                              (1.2)

over the full nonnegative measurable class A=B=1. At t=0 define K_0=J
without requiring Ent finite. Infinite positive log-frequency energy, or
infinite positive entropy when t>0, has value minus infinity. Fourier
transforms are unitary with phase exp(-i x.xi), so the exact Gamma-normalized
Riesz interaction is int |xi|^(-alpha)|hat f|^2.

No singleton assertion for t>0, no actual kernel regularity, no whole-sequence
convergence without singleton, and no uniqueness at positive alpha follows
from this proposed entrance alone.

## 2. Exact quotient and a first-order bound for actual varying states

Write n_j=q_j/p=2+alpha_j t_j, epsilon_j=alpha_j/N and

    e_A=[n(1+epsilon)-2]/(n-m),
    e_B=[2-m(1+epsilon)]/(n-m).

The retained full-real own-P restoration makes every f_j a global maximizer
of D_alpha(f)/A(f)^e_A/Z_n(f)^e_B, where Z_n=int f^n. This quotient is
invariant under the two positive normalizations. The density L2 norm is
finite because 2 lies between m and n (and equals n when t_j=0).
For small alpha both exponents are positive, e_B->1, and

    e_A/alpha -> (t+2/N)/(2-m).                        (2.1)

Let C_j be the sharp quotient value and Z_j=Z_nj(f_j). Interpolation with
A=B=1 gives Z_j>=1; this includes Z_j=1 if n_j=2. The sharp HLS bound and
interpolation between m and 2 give

    D_alpha(f_j)<=H_alpha=1+O(alpha).                  (2.2)

A single nonnegative, nonzero smooth compact trial, normalized to A=B=1,
has D_alpha=1+O(alpha) and Z_n=1+O(alpha), uniformly for bounded t_j.
Thus its quotient is >=1-C alpha, and actual global optimality gives

    1-C alpha_j <= C_j <= D_alpha_j(f_j) <=1+C alpha_j,
    1 <= Z_j^e_B=D_alpha_j(f_j)/C_j <=1+C alpha_j.      (2.3)

In particular log Z_j=O(alpha_j), with no uniform peak assumption and no
application of the fixed-q theorem to a changing q. All constants in this
section depend only on N,m,a bound for t_j and the fixed trial.

## 3. Discrete log-frequency coercivity pays actual L2 compactness

For |xi|<1 set a_alpha=(|xi|^(-alpha)-1)/alpha; for |xi|>1 set
b_alpha=(1-|xi|^(-alpha))/alpha. By Plancherel and (1.1),

    [D_alpha(f_j)-1]/alpha
      =int_(|xi|<1) a_alpha |hat f_j|^2
       -int_(|xi|>1) b_alpha |hat f_j|^2.              (3.1)

Choose alpha_*<N(2-m)/m. Hausdorff--Young bounds hat f_j in L^{m'}
uniformly because ||f_j||_m=1. The low-frequency weight is bounded by
|log|xi|| |xi|^(-alpha_*), whose L^{m/(2-m)} norm on the unit ball is
finite. Thus the first integral in (3.1) is uniformly bounded. Equation
(2.3) now bounds the second nonnegative integral uniformly.

For each fixed R>1, b_alpha is increasing in |xi| and
b_alpha(R)->log R. Therefore

    limsup_j int_(|xi|>R)|hat f_j|^2 <= C/log R.        (3.2)

Finitely many omitted indices have their own L2 Fourier tails. This proves
uniform frequency tightness for the whole sequence. Radial monotonicity
and A=1 give f_j(r)<=(omega_N r^N)^(-1/m), hence

    int_(|x|>R)f_j^2 <= C R^(-N(2-m)/m).              (3.3)

Frequency tightness gives uniform L2 translation continuity (split at a
fixed Fourier radius); (3.3) gives physical tightness. The L2 compactness
criterion yields a subsequence f_j->f strongly in L2 and a.e. We have
B(f)=1 and 0<A(f)<=1; f remains centered radial nonincreasing.

No compactness of the limiting log form was assumed for f_j. The actual
positive-order discrete symbol itself supplies the estimate.

## 4. Upper limit of the actual quotient; entropy is kept with its sign

Let P_j be the first integral in (3.1). On an annulus rho<|xi|<1, strong
Fourier L2 convergence and uniform convergence of a_alpha imply convergence
of the integral. The Hausdorff--Young estimate above makes its omitted
|xi|<rho part uniformly small as rho->0. Consequently

    P_j -> int_(|xi|<1) -log|xi| |hat f|^2.

On each annulus 1<|xi|<R the high-frequency part converges to its log
integral. Positivity and increasing R give its lower semicontinuity.
The bound from Section 3 makes the limiting high-frequency log integral
finite. Since D_alpha=1+O(alpha),

    limsup_j log D_alpha_j(f_j)/alpha_j <= J(f).       (4.1)

The negative entropy is uniformly integrable under this radial normalization.
For any r in (m,2), |s^2 log s|<=C_r s^r on 0<s<1. On |x|>R the radial
envelope gives int f_j^r<=C R^(-N(r-m)/m). On each bounded ball the
negative-entropy integrand is bounded and converges a.e. Thus Ent_-(f_j)
converges to Ent_-(f), and the latter is finite. Fatou applies to Ent_+.

If d_j=n_j-2>0, Jensen for the probability measure f_j^2 dx gives

    log Z_j/d_j >= Ent(f_j).                          (4.2)

Positive entropy is finite here by the finite n_j moment; negative entropy
was controlled above. For t>0, (2.3),(4.2) bound Ent_+(f_j), and

    liminf_j log Z_j/alpha_j >= t Ent(f).              (4.3)

If t=0, the left side is nonnegative because Z_j>=1, which is the needed
replacement for (4.3), including indices d_j=0. Combining e_B->1 with
(2.3),(4.1),(4.3) yields

    limsup_j log C_j/alpha_j <= K_t(f).                (4.4)

This is a varying-state one-sided expansion, not a claim of uniform
Taylor expansion on a whole function space.

## 5. Full-class recovery, rather than smooth-trial maximality alone

For fixed nonnegative smooth compact h with A=B=1, direct dominated
convergence in Fourier space and in the bounded spatial support gives

    log Q_alpha_j,n_j(h)/alpha_j -> K_t(h).            (5.1)

Let S_t be the supremum over these normalized smooth compact trials.
Optimality and (5.1) imply S_t<=liminf log C_j/alpha_j. It remains to
justify comparison with a rough candidate, without narrowing the class.

The following density construction applies to every g>=0 in Lm intersect
L2 with finite J and, when t>0, finite positive entropy:

1. Truncate values at M>1. The residual g-min(g,M) tends to zero in Lm,L2
   and in the near log form: its increment is bounded by |g(x)-g(y)|,
   so dominated convergence applies to the finite near form.
2. Multiply the bounded truncation by a smooth cutoff equal to one on B_R,
   supported in B_2R, with derivative O(1/R). In the near form |x-y|<1,
   the cutoff-error square is bounded by C |x-y|^2/R^2 times g(y)^2;
   its kernel integral is O(||g||_2^2/R^2). The other increment tends to
   zero by dominated convergence.
3. Mollify with a nonnegative compact smooth approximate identity. On the
   compact bounded input the Lm,L2 and log-form convergences follow from
   translation continuity in the finite form. The Fourier multiplier of
   the near form is comparable to log(2+|xi|) at high frequency, which also
   proves this translation continuity directly by dominated convergence.

Here the finite-part J is the retained exact Riesz derivative: a constant
times B, minus the near increment form, plus the far interaction with
kernel |z|^(-N)1_{|z|>1}. That far bilinear form is continuous in Lm by
Young's inequality with kernel exponent m/[2(m-1)]>1. Thus all three
steps preserve J in the limit. This representation also follows directly
by splitting the exact Gamma kernel at radius one before differentiating.

For entropy, value truncation converges by domination separately above
and below one. After bounded truncation, |s^2 log s|<=C_M s^m on [0,M],
so spatial cutoff converges by domination. Mollifications remain bounded
on one fixed finite support, where continuity of s^2 log s and L2
convergence give entropy convergence. A diagonal choice pays all norms
and functionals. Finally adjust amplitude and space continuously to put
each smooth approximant on A=B=1; the scaling formulas below preserve
the limit. This proves that S_t is the full measurable supremum on A=B=1,
with the infinite-energy conventions in Section 1.

## 6. The lost Lm norm would strictly improve the full objective

We presently know B(f)=1 and a=A(f) in (0,1]. If a<1, define

    c=a^(1/(2-m)),  d^N=c^2,  h(x)=c f(d x).

Then A(h)=B(h)=1. Direct Fourier and spatial changes of variables give

    J(h)=J(f)-log d,
    Ent(h)=Ent(f)+log c,
    K_t(h)=K_t(f)-[(2/N+t)/(2-m)]log a > K_t(f).       (6.1)

At t=0 the entropy identity is unnecessary. Section 5 allows the rough
h as a limit of legal smooth trials, so K_t(h)<=S_t. But Sections 4--5
give S_t<=K_t(f), a contradiction. Therefore a=1. A.e. convergence and
equality of the Lm norms give strong Lm convergence (or use uniform
convexity after weak convergence). Now

    S_t <=liminf log C_j/alpha_j
        <=limsup log C_j/alpha_j <=K_t(f)<=S_t.         (6.2)

Every limit is a full-class global maximizer, and the normalized actual
sharp values have the claimed first-order limit. This also establishes
existence of a centered radial maximizer for each finite t>=0 through
original-state sequences. At t=0 the existing singleton theorem identifies
the known critical endpoint; no t>0 singleton is inferred.

## 7. Prediction, outcome and next distinct test

Prediction: the original two-norm quotient can supply compactness before
one assumes the limiting Euler equation or differentiates a dilation.
Author outcome: Sections 2--6 give an explicit candidate proof, using a
discrete frequency cost and strict improvement under norm restoration.
No uniform inverse norm, peak estimate, kernel barrier or nodal monotonicity
is used. Independent review must check the original quotient interface,
Fourier/entropy one-sided bounds, full-class recovery and scaling sign.

If accepted, the next genuine debt is singleton/global comparison for
the actual full K_t maximizers when t>0, and then a valid return from the
limit to positive-alpha uniqueness. The old conditional dilation/kernel
and nodal gaps stay open; this entrance does not pay them. The p>2
intermediate-q branch remains independent. No new canonical entry or
formal credit is generated by this T0 file.
