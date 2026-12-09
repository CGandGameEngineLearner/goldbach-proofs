> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Positive-alpha pairs approaching the critical coupled corner

2026-09-13. Author: `项目内部记录`.
Bounded T0 design/candidate proof, requiring separate independent review
and changed-context source/fidelity admission. This is not a new accepted
theorem, macro selection, result-index entry or publication. Parent OPEN;
original full-real own-P problem; no Lean.

## 1. Exact question and the distinction from state compactness

Fix N>=2 and 1<p<2; put m=2/p, beta=2-m. Consider alpha_j->0 and
t_j=(q_j-2p)/(p alpha_j)>=0 tending to ZERO, with n_j=q_j/p=2+alpha_j t_j.
Suppose there are two distinct centered original ground states at every
tuple. All claims concern these ACTUAL states, not arbitrary trial bumps
or arbitrary solutions of a limiting equation.

The just-reviewed actual-coupled entrance gives subsequential strong Lm
and L2 convergence of their densities in the fixed gauge A_m=B_2=1 to
global K_0=J maximizers. The accepted LIFT singleton makes every limit
the same f_0. It does not itself imply compactness of their NORMALIZED
DIFFERENCE. Accepted IR Section 6 concerns differences of actual critical
maximizers, and its rough signed-pair domain entrance cannot simply be
applied to positive-alpha pairs.

Below, the precise fixed-gauge difference has potentially unpaid multiplier
terms. A second, exact normalization gives common multipliers and a new
discrete-frequency/concave-weight estimate. The resulting conditional
candidate pays the difference compactness and limiting closed-form domain
without assuming a uniform inverse or differentiating a profile dilation.

## 2. All multipliers in the fixed Lm/L2 gauge

At a single tuple write delta=alpha t=n-2 and

    e_A=[n(1+alpha/N)-2]/(n-m),
    e_B=[2-m(1+alpha/N)]/(n-m),
    theta=m e_A/2,       b=n e_B/2=1-theta.

For each state let f_i be its density with int f_i^m=int f_i^2=1, and put

    Z_i=int f_i^n,       D_i=D_alpha(f_i),
    C=sup D_alpha(g)/(int g^m)^e_A/(int g^n)^e_B.

Every original state is a full quotient maximizer, so D_i=C Z_i^e_B.
Compact signed variations on positive annuli yield the exact equation

    I_alpha f_i=theta D_i f_i^(m-1)+(b D_i/Z_i)f_i^(n-1).       (2.1)

This is the actual density equation in this gauge. D_i and Z_i need not
be equal for the two states, despite their common sharp quotient C.
Let L_alpha=(I_alpha-Id)/alpha, with Fourier symbol
(|xi|^(-alpha)-1)/alpha, and define

    a_i=theta D_i/alpha,
    nu_i=b D_i/Z_i=b C Z_i^(e_B-1),
    mu_i=(nu_i-1)/alpha,
    P_delta(s)=[s^(1+delta)-s]/delta  (delta>0),
    P_0(s)=s log s.

Then (2.1) becomes exactly

    L_alpha f_i=a_i f_i^(m-1)+mu_i f_i+nu_i t P_delta(f_i).    (2.2)

At t=0 its last term is zero, with no entropy requirement. The expression
is used pointwise on positive annuli and by its original integral equation,
not as an unsupported global L2 operator-domain assertion for f_i.

For a sequence with t_j->0, the reviewed entrance and the K_0 singleton
give f_i->f_0 in Lm,L2 after joint extraction, and

    log C_j/alpha_j -> J_0:=J(f_0),
    log Z_(i,j)/alpha_j ->0,
    (D_(i,j)-1)/alpha_j ->J_0.                              (2.3)

Indeed log C/alpha=log D_i/alpha-e_B log Z_i/alpha,
log Z_i>=0, and the entrance bounds limsup log D_i/alpha by J_0;
the sharp-value lower and upper limits coincide with J_0. This forces
the middle term to zero, not merely to remain bounded. Consequently

    a_i -> a_0=m/[N(2-m)],
    mu_i -> mu_0=J_0-a_0,       nu_i->1.                    (2.4)

These are state-level limits; dividing their errors by a pair distance
would be invalid without another argument.

To exhibit the exact issue, set z=||f_1-f_2||_2>0, h=(f_1-f_2)/z and

    A_m(x)=[f_1^(m-1)-f_2^(m-1)]/(f_1-f_2),
    E_delta(x)=[P_delta(f_1)-P_delta(f_2)]/(f_1-f_2),

using derivatives at equal values. Subtraction of (2.2) gives

    L_alpha h=a_1 A_m h+mu_1 h+nu_1 t E_delta h
          +[(a_1-a_2)/z] f_2^(m-1)
          +[(mu_1-mu_2)/z] f_2^(1+delta).                 (2.5)

The last factor uses nu_1-nu_2=alpha(mu_1-mu_2) exactly. The common C
improves the apparent singularity: by scalar mean values,

    (a_1-a_2)/z=(theta C/alpha)e_B xi_A^(e_B-1)(Z_1-Z_2)/z,
    (mu_1-mu_2)/z=(b C/alpha)(e_B-1)xi_mu^(e_B-2)(Z_1-Z_2)/z.

Here xi_A,xi_mu lie between Z_1,Z_2 and tend to one; both coefficients
are bounded because theta=O(alpha) and e_B-1=O(alpha). However state
compactness alone does not show (Z_1-Z_2)/z->0. The exact identity

    (Z_1-Z_2)/z=int { [f_1^n-f_2^n]/[f_1-f_2]-(f_1+f_2) }h

uses equality of the B_2 moments, but its coefficient is not known to
tend to zero in L2 from only Lm/L2 convergence and the Ln moment.
Thus directly replacing (2.5) by a homogeneous critical kernel equation
is the FIRST UNPAID STEP of that fixed-gauge attempt. It is avoided below
by an exact change of comparison coordinates, not silently estimated away.

## 3. An exact common-multiplier comparison gauge

From each fixed-gauge f_i define

    k_i=Z_i^(-1/(n-m)),       ell_i^N=k_i^m,
    rho_i(x)=k_i f_i(ell_i x).                            (3.1)

Then int rho_i^m=int rho_i^n=1 and D_alpha(rho_i)=C, since
2-m(1+alpha/N)=(n-m)e_B. Thus both ACTUAL states satisfy

    I_alpha rho_i=C[theta rho_i^(m-1)+b rho_i^(n-1)].     (3.2)

All coefficients are now common to the pair. No approximate removal of
a multiplier is involved. By Z_i->1 and the strong continuity of dilation
on Lm,L2, rho_i->f_0 in these spaces. For varying f_i this follows from
the triangle inequality after subtracting the fixed f_0; it uses no rate
or differentiability of dilation. Also int rho_i^2<=1 by interpolation.

Distinct centered original states give distinct rho_i. To check this
without allowing original scaling equivalence, at the fixed tuple their
common minimum energy E and their exact Nehari/own-P identities give

    D=A+B,
    [N(p-1)-alpha]A=[N+alpha-2Np/q]B,
    E=alpha/(N+alpha)(A/2+B/q).

Both displayed coefficients are positive in the eventual range; hence
their original A=int u^2 and B=int u^q are common. The original-to-rho
normalization c=(A/B)^(1/(q-2)), ell^N=c^2 A, rho=[c u(ell .)]^p is
therefore common too. Equality of centered rho would give equality of
centered ORIGINAL states. This is the retained exact full-unit return,
not a new uniform bound on its possibly singular scales.

## 4. Exact pair identity and the concave weight

Now set z_j=||rho_(1,j)-rho_(2,j)||_2>0 and
h_j=(rho_(1,j)-rho_(2,j))/z_j, so ||h_j||_2=1. At each tuple define

    s=max(rho_1,rho_2),
    a(x)=[rho_1^(m-1)-rho_2^(m-1)]/[rho_1-rho_2],
    c_n(x)=[rho_1^(n-1)-rho_2^(n-1)]/[rho_1-rho_2].

Use derivatives at equal values. Individual positivity is retained; all
mixed m and n pair integrals are finite by Holder. Also h belongs to Lm,
Ln,L2 at each fixed tuple, with no uniform bound yet claimed. HLS therefore
makes its signed interaction finite. Subtracting (3.2) and pairing with h
is legal and yields

    J_alpha(h):=(D_alpha(h)-1)/alpha
       = A_alpha int a h^2+int V_alpha h^2,
    A_alpha=C theta/alpha ->a_0>0,
    V_alpha=(C b c_n-1)/alpha.                           (4.1)

Concavity and the elementary positive-power secant give

    a>=(m-1)s^(-beta),       c_n>=s^delta.               (4.2)

For the second inequality, write the smaller value as r s, 0<=r<=1;
the ratio (1-r^(1+delta))/(1-r) is at least one. It includes delta=0,
where c_n=1. Hence, with M_alpha=(C b-1)/alpha->mu_0,

    V_alpha>=M_alpha-C b t |log s| 1_(s<1).

Since sup_(0<s<1) s^beta |log s|=1/(e beta),

    V_alpha>=M_alpha-[C b t/(e beta(m-1))]a.              (4.3)

Because t_j->0, (4.1)--(4.3) imply eventually

    H_alpha(h)-P_alpha(h)+(a_0/2) int a h^2<=C_0,        (4.4)

where P_alpha is the positive low-frequency part and H_alpha the positive
high-frequency part of -J_alpha. Constants here are independent of the
pair distance, state, and j after discarding finitely many terms.

The same weight controls precisely the missing low integrability:

    ||h||_m^2
       <=(int s^(-beta)h^2)(int s^m)^(beta/m)
       <=[2^(beta/m)/(m-1)] int a h^2.                  (4.5)

The first line is Holder with exponents 2/m and 2/beta; int s^m<=2.
Thus this is an actual uniform-energy estimate on NORMALIZED differences,
not a pointwise bound |h|<=C rho or a divided state-convergence error.

## 5. Absorption of low frequencies and actual difference compactness

Choose alpha_*<N beta/m and eventually alpha_j<=alpha_*. For |xi|<1,

    w_alpha(xi)=(|xi|^(-alpha)-1)/alpha
                <=|log|xi|| |xi|^(-alpha_*).

Hausdorff--Young for h in Lm uses m'=m/(m-1)>2, and the weight exponent
for |hat h|^2 is r=m/(2-m). Consequently, for any epsilon>0, one can
choose a frequency radius eta in (0,1), independent of j and the pair,
so that

    int_(|xi|<eta) w_alpha |hat h|^2 <=epsilon ||h||_m^2.

The remaining low annulus contributes at most C_eta ||h||_2^2=C_eta.
Use (4.5) and choose epsilon to absorb this into (4.4). We obtain

    H_alpha_j(h_j)+c int a_j h_j^2<=C,                  (5.1)
    ||h_j||_m<=C.

No uniform unscaled inverse appears. The exact original-state radial
envelope rho_i(r)<=(omega_N r^N)^(-1/m) and (4.2) give

    a_j(r)>=c r^(N beta/m),
    int_(|x|>R)h_j^2<=C R^(-N beta/m).                  (5.2)

For fixed frequency R>1, the high discrete weight
(1-R^(-alpha_j))/alpha_j tends to log R and is radially increasing.
Thus (5.1) gives limsup_j int_(|xi|>R)|hat h_j|^2<=C/log R.
Controlling the finitely many omitted indices separately gives uniform
frequency tightness and hence uniform L2 translation continuity. Together
with (5.2), the L2 compactness criterion yields a subsequence

    h_j->h strongly in radial L2 and a.e.,     ||h||_2=1. (5.3)

This is the new pair estimate missing from the state-only entrance.
It excludes concentration at the origin as well as escape to infinity.

On each compact annulus, radial monotonicity and rho_i->f_0 give uniform
positive lower and finite upper bounds, by comparison with slightly
inner/outer radii of a.e. convergence. Thus locally a.e.

    a_j->(m-1)f_0^(m-2),
    (c_nj-1)/alpha_j ->0.                              (5.4)

For the second assertion write it as t_j(c_nj-1)/delta_j; the last secant
quotient is uniformly bounded on the common positive amplitude interval
and tends there to the derivative of s log s. Values delta_j=0 give zero
directly. No bound on the original peaks or tails is needed for (5.4).

Fatou on the ACTUAL a_j weights and on finite frequency annuli in (5.1)
gives

    int f_0^(m-2)h^2<infinity,
    int_(|xi|>1)log|xi| |hat h|^2<infinity,
    h in Lm.                                          (5.5)

The low logarithm is finite by Hausdorff--Young. Applying Fatou only to
the coarser tail weight would not supply the first claim of (5.5).

## 6. Passing the exact compact-test equation

For every real radial smooth test phi supported on a compact positive
annulus, subtraction of (3.2) gives

    J_alpha_j(h_j,phi)
       =A_alpha_j int a_j h_j phi+int V_alpha_j h_j phi. (6.1)

The right side converges using (5.3)--(5.4), local boundedness and
A_alpha_j->a_0, M_alpha_j->mu_0. For the left side, split frequencies.
On a fixed annulus, the discrete symbol converges uniformly and h_j
converges in Fourier L2. On |xi|>R, Cauchy--Schwarz and (5.1) bound the
tail by

    C [int_(|xi|>R) log|xi| |hat phi|^2]^(1/2)->0.

On |xi|<eta, use the common Lm bound for h_j and Holder with exponents
m',m: the norm of w_alpha hat phi 1_(|xi|<eta) in Lm tends uniformly to
zero. The choice alpha_*<N beta/m<N/m ensures this integrability.
Therefore the left side tends to the full logarithmic pairing J(h,phi).
We obtain

    J(h,phi)=a_0(m-1)int f_0^(m-2)h phi+mu_0 int h phi. (6.2)

This is still only an annular weak equation. The following separate
domain argument is essential before invoking critical nondegeneracy.

## 7. A physical approximation entrance into the ACTUAL critical form

Let w=f_0^(m-2). Accepted IR Sections 1--2 give w locally bounded on
every fixed BALL, including the origin: the actual f_0 has a positive
essential lower bound there, and its exponent m-2 is negative. No upper
bound for f_0 at zero is required. The accepted form is the semibounded
closed radial form B_0 with full annular core C and, on that core,

    B_0(v,v)=-2J(v)+2mu_0||v||_2^2+2a_0(m-1)int w v^2. (7.1)

We do not apply IR's special rough identity for differences of actual
critical maximizers to h_j or h. Instead (5.5) implies h has finite
ordinary near increment form

    H(h)=int_(|z|<1)|z|^(-N)||h(.+z)-h||_2^2 dz.

Indeed its Fourier multiplier is O(1+log(2+|xi|)); (5.5) bounds this
integral by Plancherel. The physical finite-part identity is valid for
signed Lm intersection L2 functions of finite H; absolute far interaction
is finite by Young with kernel exponent m/[2(m-1)]>1. Hence the J in
(7.1) equals the same Fourier logarithmic form.

There exist v_k in C tending to h in L2, in the seminorm H^(1/2), in Lm,
and in L2(w dx). Here is a direct proof at this actual consumer:

1. Multiply h by a smooth radial cutoff chi_R equal to one on B_R and
   supported in B_(2R), with |grad chi_R|<=C/R. The removed part tends
   to zero in both ordinary norms and the w norm by domination. Its
   increment splits into a dominated finite-H term and a commutator
   whose H contribution is at most C R^(-2)||h||_2^2. Thus it also tends
   to zero in H. This does not require h bounded or positive.
2. For the fixed compact input, convolve with a radial smooth compact
   approximate identity. Lm,L2 and H converge by translation continuity
   or the near-form Fourier multiplier. Since w is bounded on the
   resulting fixed ball, L2 convergence also gives convergence in L2(w).
   The outputs are smooth, radial, bounded and compactly supported.
3. For a fixed such smooth g, remove a radius-epsilon origin ball with
   a smooth radial cutoff. The removed function r_epsilon has
   ||r_epsilon||_2^2=O(epsilon^N) and
   ||grad r_epsilon||_2^2=O(epsilon^(N-2)). For |z|<epsilon use the
   translation gradient estimate; for epsilon<|z|<1 use
   ||tau_z r_epsilon-r_epsilon||_2^2<=4||r_epsilon||_2^2.
   Integrating gives H(r_epsilon)=O(epsilon^N[1+|log epsilon|])->0.
   Both ordinary norms and the locally bounded w norm vanish too.
   In N=2 the gradient estimate is O(1), and the final H cost still
   vanishes. No trace or boundary condition at the origin is imposed.

A diagonal choice gives the stated approximation. The finite-part
identity and the far Young bound imply, for differences v_k-v_l,

    (B_0+C_shift||.||_2^2)(v_k-v_l)
      <=C [||v_k-v_l||_2^2+H(v_k-v_l)
                       +||v_k-v_l||_m^2+int w|v_k-v_l|^2].

Choose a valid semibounded shift of the accepted form. The right side
tends to zero; the left is its positive form norm. Closedness and L2
convergence therefore put h in D(B_0). By the same approximation (7.1)
polarizes against every fixed core test. Equation (6.2) says
B_0(h,phi)=0 on the full core, and continuity extends this to every form
test. Hence h is an ACTUAL operator-domain vector with A_(f_0)h=0.

Accepted IR's radial nondegeneracy gives h=0, contradicting (5.3).
This use is at the exact radial self-adjoint-form scope, not a claim
that an annular distributional solution automatically belongs to its
operator domain. The proof never needs h_j to belong to that limiting
form domain before the limit.

## 8. What this bounded candidate would establish, and what it does not

Conditional on independent verification of the new Steps 4--7 and actual
changed-context admission, the contradiction excludes a sequence of
distinct original pairs with alpha_j->0 and t_j->0. If no product
neighborhood 0<alpha<alpha_0, 0<=t<t_0 were unique, choose a violating
tuple with alpha<1/j and t<1/j. That would produce exactly the excluded
sequence. Thus the proposed consequence is an eventual guaranteed
right strip q-2p<p t_0 alpha, with some alpha_0,t_0>0 depending on N,p.
This is a qualitative lower-width proposal, not a computed constant.
It does not bound the maximal uniqueness region or assert overlap of
previous unknown widths.

The candidate uses the just-reviewed actual-state coupled entrance only
at t=0, the accepted critical singleton and radial nondegeneracy at fixed
m, and exact individual original-state quotient/symmetry/return facts.
It proves a NEW proposed normalized-difference passage; it is not a
reinterpretation of old state compactness or IR Section 6 as already
covering positive-alpha pairs. The direct fixed-Lm/L2 multiplier-ratio
gap in Section 2 is real for that attempted proof but is avoided by (3.1).

No actual K_t maximizer for t>0 is classified; no t-positive potential
monotonicity, kernel barrier, limiting Euler regularity or lifting theorem
is assumed or obtained. The previously derived degeneration of the
natural weighted L2 inverse is not contradicted: (4.1) divides the
interaction defect by alpha, and (4.5) uses an actual concave pair weight.
No uniform Q-PLUS weighted-sup inverse is asserted. No p>2 branch is
reopened. The author's calculation is not its own independent PASS.

At this T0 freeze the mathematical candidate, especially low-frequency
absorption and the physical-to-closed-form entrance, requires separate
adversarial review. The changed-context source/fidelity gate is pending;
no macro or theorem promotion is authorized by this file alone. Exact
selected inputs and read limits are recorded in `selected-inputs.json`.
