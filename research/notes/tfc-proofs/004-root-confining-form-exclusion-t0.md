> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Closed-form exclusion after actual translation compactness

2026-09-12. internally authored bounded CONDITIONAL T0 proof. The translation
consumer and its original-source admission are still being checked.
This note claims an implication under the explicit interfaces below,
not a currently accepted radial nondegeneracy theorem. No uniqueness,
whole-parent completion, novelty or Lean claim.

## 1. Precise input interfaces, not inferred premises

For a putative sequence of original full-real-own-P states at fixed
N>=2,p=4/3,q=4, alpha->0, retain the exact quarter-centered unitary.
Assume the actual negative/local/positive compactness results have
been extended to the positive degree-one translation eigenvector and
have supplied the local uniform coefficient limits z_-,z_+ through
the exact derivative argument in the separate translation consumer.
In particular every actual normalized eigenvector of T_0 or T_1
at lambda>=1 is globally strongly precompact in the SAME two-side
coordinate, with limits of norm one. All these limits use the same
actual state sequence. No mode exists just because it is quantified.

The required actual-operator interfaces are:

* T_1 is positive and I-T_1>=0; it has a strictly positive translation
  eigenvector at one. T_0 is compact with a strictly positive kernel,
  and <phi,(T_0-T_1)phi>>0 for that actual translation vector.
* Both operators have the exact central B_alpha K_alpha B_alpha
  representation with bounded O(alpha) radial L2(dr) remainder and
  the full cutoff estimate
  ||[chi,T_l]||<=K alpha Lip(chi)+K alpha||chi||sqrt(H),
  when chi or 1-chi is supported in physical h<=H in a fixed annulus.
* On fixed compact s sets,
  B_side,alpha^2=1+alpha[s-4z_side(s)^2]+o(alpha) uniformly.
* The actual finite-shell coefficient gain implies, after the fixed-s
  limit, 4z_side(s)^2-s>=c s-K for every s>=1.

The last limit is legitimate for each finite s since eventually
s<=epsilon/alpha. For s<0 the elementary bound z^2>=0 controls -s.
Constants in the cutoff estimate are independent of the eventual
fixed logarithmic cutoff radius; its alpha threshold may depend on it.

## 2. Actual positive jump form

The exact Mellin kernels and row mass are

    k_S,alpha(t)=c_(1,alpha)[2sinh(|t|/2)]^(alpha-1),
    k_C,alpha(t)=c_(1,alpha)[2cosh(t/2)]^(alpha-1),
    m_plus(alpha)=1+alpha k_plus+O(alpha^2),
    k_plus=EulerGamma+2log(2)+pi/2.

For t!=0, k_S,alpha(t)/alpha -> k_S(t)=1/[4sinh(|t|/2)].
For all t, k_C,alpha(t)/alpha -> k_C(t)=1/[4cosh(t/2)].
Both limiting kernels are strictly positive. k_C is integrable;
k_S is comparable to 1/|t| near zero and decays exponentially at
infinity, so integral min(t^2,1)k_S(t)dt<infinity.

For a real two-component vector f define

    J(f)=1/2 sum_i int int k_S(s-t)|f_i(s)-f_i(t)|^2 ds dt
                +int int k_C(s-t)|f_-(s)-f_+(t)|^2 ds dt,
    V_i(s)=4z_i(s)^2-s-k_plus,
    h(f)=J(f)+sum_i int V_i(s)|f_i(s)|^2 ds.             (2.1)

J is the limit of the exact nonnegative finite-alpha deficit

    E_alpha(g)=m_plus(alpha)||g||^2-<g,K_alpha g>.

Its same-side part grows as log(2+|xi|) in Fourier space, up to
bounded constants: this follows directly by splitting
integral_0^1(1-cos(xi t))dt/t at 1/|xi|. The cross form is bounded
on L2. The local uniform z limits make V continuous, bounded on each
compact set, and V_i(s)>=c1|s|-K1 with c1>0.

Thus the natural domain is the intersection of the logarithmic
Fourier-energy domain with L2 of weight V+K1+1. The sum form is
closed and lower bounded. It embeds compactly into L2: the potential
controls spatial tails and logarithmic energy controls Fourier tails,
and the Kolmogorov-Riesz criterion applies to the bounded low-frequency
pieces. This does not import confinement from a different equation.

The smooth compact vectors are a form core. To see this, first use
growing smooth spatial cutoffs eta_R. In J(eta_R f-f) the term with
(eta_R(s)-1)(f(s)-f(t)) vanishes by dominated convergence. The remaining
term is bounded by

    K||f||^2 integral k_S(t)min(t^2/R^2,4)dt ->0.

The cross term is L2 bounded, and the weighted potential tail vanishes
by dominated convergence. Each compactly supported truncated vector
can then be mollified: Fourier domination gives convergence in the
logarithmic energy norm, and V is bounded on its slightly enlarged
compact support. This proves the core claim, including the actual
whole-line boundary and domain.

For a compact smooth test, the exact Mellin multiplier calculation
identifies (2.1) with the earlier expression

    -K-s Id+4diag(z_-^2,z_+^2),

whose diagonal K multiplier is -Re digamma(1/2+i xi), and whose
cross multiplier is pi/[2cosh(pi xi)]. The positive finite T_1
quadratic form and its actual compact-test limit give h>=0 on
this core, and hence h>=0 on the entire closed domain.

## 3. Changing eigenvector limits belong to the form domain

Let T_l psi_alpha=lambda_alpha psi_alpha, lambda_alpha>=1, and let
F_alpha=U_alpha psi_alpha converge globally strongly to F, ||F||=1.
Fix a smooth scalar chi equal to one on [-1,1], zero outside [-2,2],
and let chi_M(s)=chi(s/M), the same on both components. For each
fixed M its physical support is h<=d_alpha exp(2M). The actual
eigenvector identity, lambda_alpha>=1 and the FULL commutator give

    <chi_M psi_alpha,(I-T_l)chi_M psi_alpha>/alpha
                   <=K/M+K sqrt(d_alpha exp(2M)).         (3.1)

The spherical quadratic remainder on that support is O(alpha d_alpha
exp(2M)). Both vanish after the stated division and alpha->0 at fixed M.
Put f_alpha=chi_M F_alpha, g_alpha=B_alpha f_alpha. There is the exact
central algebraic identity

    [||f_alpha||^2-<g_alpha,K_alpha g_alpha>]/alpha
      =E_alpha(g_alpha)/alpha
             +int [1-m_plus(alpha)B_alpha^2]/alpha |f_alpha|^2.

Local uniform z and strong convergence give g_alpha->chi_M F in L2
and convergence of the second term to int V |chi_M F|^2. Passing to
an almost-everywhere subsequence and applying Fatou to the two exact
positive double-integral representations of E_alpha/alpha gives

    h(chi_M F)<=K/M.                                    (3.2)

Fatou also pays the finite logarithmic energy of chi_M F; V is locally
bounded. Its compact support and the core approximation above place it
in the actual closed domain. No distributional L2 solution is being
silently declared a form solution, and no uniform high-frequency Taylor
expansion on changing vectors is used.

Since h is coercive after a fixed multiple of the L2 norm is added,
(3.2) bounds the form norms of chi_M F uniformly as M->infinity.
They converge to F in L2. Closedness/weak lower semicontinuity then give

    F belongs to D(h), h(F)<=liminf_M h(chi_M F)<=0.

Together with h>=0 this proves h(F)=0. Cauchy-Schwarz for a nonnegative
closed form gives h(F,v)=0 for every v in its domain. Thus EVERY such
actual eigenvector limit is a genuine zero vector of the same form.
This does not require a prior estimate for (lambda_alpha-1)/alpha.

## 4. Simplicity from exact modulus equality

For every real f in D(h), its componentwise absolute value is in D(h)
and h(|f|)<=h(f); the potential is unchanged and both positive jump
terms contract. If h(f)=0, nonnegativity gives equality. Strict positivity
of k_S on all off-diagonal pairs prevents positive and negative sets
of positive measure within either nonzero component. Strict positivity
of k_C prevents opposite signs in two nonzero components. Consequently
every nonzero REAL zero vector has one global sign almost everywhere.

The real zero space has dimension at most one. Otherwise choose two
orthogonal real nonzero zero vectors, orient both to be nonnegative,
and use their orthogonality to see their supports are disjoint in the
two-component measure space. Their difference is another zero vector
and has both signs on sets of positive measure, contradicting the
preceding equality characterization. This uses the actual two-component
kernel, not scalar bounded-domain Perron theory or mere matrix signs.

## 5. Conditional exclusion of a sequence of original radial kernels

Suppose original radial kernels exist along alpha_j->0. The retained
exact original weighted transport gives actual radial unit vectors
psi_j at eigenvalue one for T_0. The compact positive T_0 has a largest
eigenvalue lambda_0,j>1: test its quadratic form at the actual T_1
translation vector and retain the strictly positive angular defect.
Choose its real unit principal eigenvector psi_0,j. Selfadjointness
gives <psi_j,psi_0,j>=0 exactly at every j.

Use simultaneous global strong compactness for these two vectors and
the translation vector on this SAME state sequence. The translation
derivative argument fixes one subsequential pair z_-,z_+. Both radial
limits have norm one and remain orthogonal. Section 3 puts both in the
zero space of the resulting nonnegative form, while Section 4 makes
that space at most one dimensional. This is a contradiction.

If every input interface in Section 1 and the actual translation
consumer is paid, this proves existence of alpha_0(N)>0 such that all
original ground states at p=4/3,q=4 and 0<alpha<alpha_0 have no radial
homogeneous Jacobi kernel. It is a conditional small-alpha exclusion,
not an accepted result at this note's writing time. It does not prove
uniqueness of states, uniform parameter-neighborhood overlap, or the
whole open question. The standalone O(alpha) angular-defect estimate
in the preceding design is no longer needed for this proof chain;
only its actual compact-annulus remainder and strict variational test
are retained. Independent proof and source/fidelity review remain due.
