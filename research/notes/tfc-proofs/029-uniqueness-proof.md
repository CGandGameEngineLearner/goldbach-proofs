> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Compact radial height comparison with exact Pohozaev restoration

Date: 2026-09-10. Author: `项目内部记录`. Status: AUTHOR_PROOF_PENDING_INDEPENDENT_REVIEW.
Target: the unchanged `statement.md` in this directory. This is an informal,
source-dependent scoped proof, not a parent solution, Lean result, novelty
claim or canonical knowledge reception. The separate N=2 geometric component
`lens-convexity-n2.md` is a required proof dependency, not assumed accepted.

## 1. Statement, source inputs and the original competitor class

Fix an integer N>=1, 0<alpha<min(2,N), p>2 and q>=2p. All these
parameters satisfy the original strict admissibility inequalities. Set
I_alpha(x)=A_alpha |x|^(alpha-N), with precisely the Gamma coefficient
in statement.md. For real w in X=L2 intersect Lq put

    C(w)=int |w|^2/2+int |w|^q/q,
    D(w)=int (I_alpha*|w|^p)|w|^p,
    E(w)=C(w)-D(w)/(2p),
    P(w)=N C(w)-(N+alpha)D(w)/(2p).

Every original ground state is a nonzero nonnegative solution attaining
the same infimum e0 over the FULL real class {w in X, w!=0, P(w)=0}.
We prove any two such states agree after translation. We do not replace
this class by prescribed-mass minimizers or introduce an existence premise.

The following are explicit reused mathematical dependencies:

* GHLM, published JLMS 111(3), e70115 (2025), DOI 10.1112/jlms.70115:
  definitions (1.7)-(1.8), p.5, and Theorem 1.3(c), p.7. The latter gives
  boundedness and compact ball support for every radial nonincreasing
  original ground state when p>2. The full pinned PDF is
  原记录 ghlm-jlms-70115.pdf,
  SHA256 2F8CC0805CBDA860AEF46199CF43D11DCF5077CBE168E4439CFCF061AD5545B2.
* The all-minimizer translation/rearrangement bridge U-SYMMETRY:
  audits/symmetry/verification.json, SHA256
  563FC68FADA47236297CBAB088F900901E4BE7DE75026B3A65AC7536D84DE69D,
  binding 原记录 symmetry-argument.md,
  SHA256 1D248BFC72CB4CF8B0161869A03DD14B6D4E97B1FA8E4127230005E98E17C66B.
  It applies to EVERY original nonnegative full-P minimizer, including N=1.
* Delgadino-Yan-Yao, arXiv:1908.09782v1, complete pinned PDF
  原记录 dyy-1908.09782v1.pdf,
  SHA256 A77269983D67BC49214B1CEE758A3C700C98615DEEEE7B89B8921DEA59CE7326.
  Only NON-STRICT interaction convexity for continuous compact radial
  height-curve endpoints is imported: Proposition 2.4 in N=1 and
  Proposition 4.5 with Lemma 4.6 in N>=2. Sections 5-6 below specify the
  normalization, correction and passage to actual discontinuous densities.

Thus translate each given ground state to a bounded, compactly supported,
radial nonincreasing representative. No exact jump value, Maxwell law,
strict radial slope, differentiable free boundary, H1 property or DYY
stationary-state definition is used. All subsequent comparison roots are
bounded and compactly supported and therefore belong to the ORIGINAL X.

## 2. Heights for bounded radial densities, including jumps

Let rho>=0 be radial nonincreasing, bounded, compactly supported, and of
mass M=int rho>0. Write B=ess sup rho>0 and V=|{rho>0}|<infinity. Define

    H(z)=int min(rho(x),z) dx, 0<=z<=B,
    h(s)=H^(-1)(s), 0<=s<=M.

H is continuous, concave and strictly increasing up to B: its a.e.
derivative is |{rho>z}|>0 for z<B. Therefore h is continuous, convex,
strictly increasing, h(0)=0, h(M)=B, and

    s/V <= h(s) <= (B/M)s.                         (2.1)

The first inequality follows from H(z)<=Vz; the second is the convex
chord inequality. A finite convex function continuous on this closed
interval is absolutely continuous here: the integral of its monotone
nonnegative a.e. derivative equals h(M)-h(0), by taking increasing compact
subintervals and endpoint continuity. Let k=h' a.e. Choose its monotone
representative at exceptional points. Then k>=1/V a.e., k is finite a.e.
in (0,M), and int_0^M k=B. It need not be strictly increasing; a constant
interval of k is essential for a jump and is not removed.

Let omega_N denote unit-ball volume, and set

    T_k(x)=k 1_{omega_N |x|^N<1/k}  (k>0).

Each T_k has mass one. For ANY continuous convex increasing h with the
above endpoint and positive lower derivative properties define

    rho_h(x)=int_0^M T_{k(s)}(x) ds.               (2.2)

Tonelli gives int rho_h=M. The bound rho_h<=int k=B and common ball
support of volume at most V show this is an actual bounded compact
radial density. The ball indicators in (2.2) retain all jumps and plateaux.

Here is an explicit inverse verification, which does not assume smoothness
of the original density. Use the radial volume variable z=omega_N |x|^N;
integration of a radial density is integration in dz. Put

    R(z)=int_0^M k(sigma)1_{z<1/k(sigma)} d sigma.

For a differentiability point s with finite k(s)>0, let z0=1/k(s).
Monotonicity of k implies R(z)>=h(s) for z<z0 and R(z)<=h(s) for z>z0.
Consequently, using Tonelli on the second term,

    int_0^infinity min(R(z),h(s)) dz
      = h(s)/k(s)+int_{z0}^infinity R(z) dz
      = h(s)/k(s)+int_0^s k(sigma)(1/k(sigma)-1/k(s)) d sigma
      = s.                                      (2.3)

If k is constant on an interval, its excess-length term is zero; (2.3)
therefore remains valid inside that interval. Equality at the single
radius z0 is irrelevant. By continuity (2.3) holds at every s, including
endpoints. This proves h is precisely the inverse clipped-mass function
of rho_h. A radial nonincreasing density is determined a.e. by H: its
superlevel volumes equal H'(z) a.e., and radial superlevel sets are balls.
Hence reconstructing the h of an original rho returns that rho a.e.

For two endpoints of equal mass M, define

    h_t=(1-t)h_0+t h_1,
    k_t=(1-t)k_0+t k_1,
    rho_t=rho_{h_t}, 0<=t<=1.                    (2.4)

There are pair-dependent positive constants c,C,B_*,R_* such that
cs<=h_t(s)<=Cs, k_t>=c, rho_t<=B_*, and supp rho_t subset B_{R_*}
for every t. Formula (2.3) proves these are the actual heights of rho_t.
In particular the curve endpoints are exactly the given densities.
Its roots w_t=rho_t^(1/p) are nonzero members of X with finite positive
C and D. No equation for w_t and no prior P=0 condition is asserted.

## 3. Closed-interval continuity and Riesz control

For k,l>0 direct integration over the nested balls gives

    ||T_k-T_l||_1=2(1-min(k,l)/max(k,l))<=2.      (3.1)

At almost every s, k_t(s) varies continuously with t. Minkowski followed
by dominated convergence in s over (0,M) therefore shows rho_t is
continuous in L1 on the CLOSED interval [0,1]. This includes discontinuous
endpoint profiles and constant intervals of k; no velocity field is used.

For any two densities rho,sigma in the uniformly bounded common-ball
family, their potentials are bounded on that ball by

    A_alpha B_* int_{B_{2R_*}} |z|^(alpha-N) dz < infinity.

The finiteness uses precisely alpha>0. Expanding the symmetric quadratic
form then yields

    |D(rho)-D(sigma)| <= C_* ||rho-sigma||_1.     (3.2)

Here D(rho) means int(I_alpha*rho)rho; no root power remains. Thus D(t)
is continuous on [0,1]. The same estimate will apply to the approximations
below. It is not a claimed spatial derivative estimate or an O(t) bound
on D(t)-D(0).

## 4. Singular local energy: identity, Lipschitz control and strict convexity

Put a=2/p in (0,1), b=q/p>=2, and

    Phi(r)=r^a/2+r^b/q, r>=0.

For any density in Section 2, nonnegative layer cake gives

    int Phi(rho) dx=int_0^B Phi'(z)|{rho>z}| dz
                   =int_0^M Phi'(h(s)) ds.       (4.1)

The second equality is the one-dimensional monotone substitution
s=H(z), H'(z)=|{rho>z}| a.e. It can first be applied on an interval
away from z=0 and then extended by monotone convergence, separately
to the two positive powers. The singular value Phi'(0+) is never assigned
a finite value. By (2.1) the integrand near s=0 is controlled by a constant
times s^(a-1)+s^(b-1), which is integrable. This also proves finiteness
directly without relying on a formal substitution of infinities.

Let H_*=h_1-h_0. Its absolute value is at most C s, and h_t is bounded
above and below by positive constants times s uniformly in t. Consequently

    |Phi''(h_t(s)) H_*(s)|
       <= C'(s^(a-1)+s^(b-1)),                  (4.2)

including the negative low-power coefficient in Phi''. The mean value
theorem and integration show that

    C(t)=int Phi(rho_t) is Lipschitz on [0,1].    (4.3)

This is a scalar local-energy estimate, not norm-Lipschitz continuity
of rho_t or its root. We do not invoke a critical-point path theorem.

For r>0,

    Phi'''(r)=a(a-1)(a-2)r^(a-3)/2
                +b(b-1)(b-2)r^(b-3)/q > 0.    (4.4)

The first coefficient is strictly positive for 0<a<1; the second is
nonnegative, including b=2. Hence Phi' is strictly convex on (0,infinity).
If the two centered densities differ a.e., their continuous heights
differ on a set of positive s measure, by Section 2. Integrating strict
convexity in (4.1) proves C(t) is strictly convex. No strictly convex
limit theorem or jump endpoint differentiation supplies this strictness.

## 5. Exact source interaction interface and dimensions

Use W=-I_alpha/p. DYY's interaction (1/2)int rho(W*rho) is then exactly

    I(rho)=-D(rho)/(2p).                         (5.1)

W is radial, smooth off zero, W'(r)>0, has W'(r) of order r^(k-1)
with k=alpha-N>-N near zero, has bounded derivative for r>1, and is
bounded for large r. Thus its (W1)-(W4) hypotheses hold. At fixed
N and alpha the singularity is locally integrable; no uniform endpoint
alpha estimate is needed.

DYY Proposition 2.4 proves convexity for continuous symmetric radial
probability endpoints in N=1, by the interval threshold-kernel calculation.
We import only its non-strict conclusion and its locally integrable
negative-potential truncation argument. This N=1 proof is separate from
the ball-cap formula. For N>=2 use Proposition 4.5 and Lemma 4.6,
with the source coefficient corrected as follows.

For threshold radius 1, let c_n be unit-ball volume and omega_n=n c_n
in the SOURCE notation only. In the active lens region
|R-r|<1<R+r set

    S=(R+r+1)(-R+r+1)(R-r+1)(R+r-1)>0,
    C_n=c_(n-1)omega_n/(2^(n-1)c_n^2)
        =n c_(n-1)/(2^(n-1)c_n).

Retain the FIRST unsimplified expression of source (4.38); its printed
second simplification loses a factor n^2. For the source normalized
two-ball threshold integral I(R,r), the quantities entering its
inverse-volume Hessian are

    U=(R^(n+1)r^(n+1) I_R)_R=C_n R r S^((n-1)/2),
    W_0=(R^(n+1)r^(n+1) I_r)_r=U,
    V_0=R^(n+1)r^(n+1) I_Rr
          =-C_n(R^2+r^2-1) S^((n-1)/2)/2.

The actual Hessian quadratic form has coefficients
u=(R^(n+1)/r^(n+1))U, w=(r^(n+1)/R^(n+1))W_0, v=V_0,
up to a common positive factor. Thus

    u w-v^2=C_n^2 S^n/4>0.                     (5.2)

For n>=3 the already independently reviewed derivation is
audits/higher-order-compact-support/source-correction-check.md,
SHA256 D91295F49627184F80003867925588AF3A4740BA4A2B9163F38E8F2E27BC947D,
with verification.json SHA256
14200E96604567B3D8E20A662C7F6D309C6EC4D84CD3AC23EE1928FB702B115C.
It is scoped there to n>=3. This proof requires the NEW separate
`lens-convexity-n2.md` for n=2, covering the cap differentiation and
matching rather than silently widening that old audit. In n=2 it must
give c_1=2,c_2=pi,C_2=2/pi,

    U=2 R r sqrt(S)/pi,
    V_0=-(R^2+r^2-1)sqrt(S)/pi,
    u w-v^2=S^2/pi^2>0.                         (5.3)

At other lens regimes the threshold function is zero or affine in the
inverse volumes; its first derivatives match. The geometric component
justifies convexity across transitions, including the integrable
exponent -1/2 from differentiated two-dimensional cap integrals. We use
only the resulting non-strict convexity, not the source's additional
strict tangency selection for arbitrary jump endpoints.

The positive threshold superposition and negative-kernel truncation in
DYY then give convexity of (5.1) for continuous bounded compact radial
probability endpoints. For common mass M, apply the probability result
to rho_i/M. Their heights obey

    h_(rho_i/M)(s/M)=h_i(s)/M,

and their height interpolation is exactly rho_t/M. Multiplication of
the interaction by M^2 gives the same convexity at mass M. This is only
an internal normalization; the fixed original equation is not rescaled
in the claimed conclusion.

## 6. Passing interaction convexity to real jump endpoints

Choose a common ball strictly larger than both supports and a smooth
radial probability bump positive and strictly decreasing inside it,
vanishing smoothly at its boundary. Convolve each rho_i with a smooth
radial nonincreasing probability mollifier of sufficiently small radius,
and put

    rho_i,eps=(1-eps)(rho_i*mollifier_eps)+eps M bump,
    0<eps<1.

These endpoints have exactly mass M, are smooth, compact, continuous,
strictly radial decreasing inside the common ball, and are uniformly
bounded. They converge in L1 to rho_i. Convolution preserves radial
nonincrease, which follows by layer cake and intersections of centered
balls; adding the strictly decreasing bump supplies strictness.

Their clipped-mass functions satisfy

    sup_z |H_i,eps(z)-H_i(z)|<=||rho_i,eps-rho_i||_1 ->0.

For each 0<s<M, strict increase and continuity of H_i give convergence
h_i,eps(s)->h_i(s) by bracketing the inverse value. For convex functions,
pointwise interior convergence implies derivative convergence at every
differentiability point of the limit and the approximants, outside a
common null set for a sequence eps_j->0: squeeze each derivative between
left and right difference quotients and then shrink their interval.
Thus k_i,eps_j(s)->k_i(s) a.e. Affine interpolation gives the same for
k_t,eps_j at each fixed t. The uniform bounds and common supports above
also follow directly from Section 2.

By (3.1), Tonelli and dominated convergence,

    ||rho_t,eps_j-rho_t||_1 ->0

for every fixed t, including endpoints. By (3.2) the corresponding
interactions converge. Apply the source convex inequality to each
eps_j at any fixed pair of times and interpolation fraction, then pass
to the limit. Affine heights mean the subcurve between those times
is exactly its own height interpolation. Therefore I(t) is convex
on [0,1]. Strictness is neither imported nor inferred from this limit.

Combining Sections 3-4 gives

    E(t)=C(t)+I(t) continuous and convex on [0,1],
    C(t) Lipschitz,
    E(t) strictly convex if rho_0!=rho_1 a.e.    (6.1)

Every comparison is an actual legal root in the original X. No exact
boundary trace cancellation, neglected shell interaction or zero
one-sided derivative has been used.

## 7. A full-P restoration lemma without a jump first variation

For any nonzero bounded compact w, C=C(w)>0 and D=D(w)>0. The spatial
dilation w_lambda(x)=w(x/lambda) has

    C(w_lambda)=lambda^N C,
    D(w_lambda)=lambda^(N+alpha) D.

There is a unique positive lambda restoring P=0, namely

    lambda^alpha=2p N C/((N+alpha)D).

The restored energy is the smooth function of positive scalars

    J(C,D)=alpha/(N+alpha) [2pN/(N+alpha)]^(N/alpha)
               C^((N+alpha)/alpha) D^(-N/alpha). (7.1)

At any ground state with values C0,D0, P=0 gives
D0=2pN C0/(N+alpha), lambda=1, and e0=alpha C0/(N+alpha)>0.
Direct differentiation of (7.1) gives

    J(C0,D0)=e0,
    J_C(C0,D0)=1,
    J_D(C0,D0)=-1/(2p).

Taylor's theorem in a positive neighborhood of (C0,D0) thus gives

    J(C,D)=C-D/(2p)+O((C-C0)^2+(D-D0)^2).       (7.2)

The constant is allowed to depend on this endpoint; no uniform estimate
over unknown ground states is required.

Consider ANY curve furnished by (6.1) starting at that ground state.
Suppose E(t1)<e0 for some t1>0. Convexity implies, for 0<t<=t1,

    y(t):=e0-E(t) >= t(e0-E(t1))/t1=:c t>0.

Continuity gives y(t)->0. By Lipschitz control,
|C(t)-C0|=O(t)=O(y(t)). The identity D=2p(C-E) then gives
|D(t)-D0|=O(y(t)). In (7.2) the restored legal competitor satisfies

    J(C(t),D(t))=e0-y(t)+O(y(t)^2)<e0

for sufficiently small t. It is nonzero, in X and has exactly P=0,
contradicting the original full-real-P minimum. Hence no such height
curve from a ground state can have E(t)<e0 at any time. This comparison
is DERIVED, not an assumed fixed-rho-mass ground-state characterization.

In particular we never require y(t)=O(t), a finite derivative of D or E,
norm-Lipschitz density paths, Maxwell equality, or an endpoint first
variation. The restoring dilation is a maximum along its own spatial
fiber; (7.2) and its controlled error, not a reversal of that extremum,
are what justify the comparison.

## 8. Original mass matching, equality and translation-only uniqueness

Let u,v be two centered original ground states, with common energy e0.
Their density masses M_u=int u^p and M_v=int v^p are finite positive
by bounded compact support. These masses are not initially presumed equal.
Set c=M_u/M_v and v_c(x)=v(x/c^(1/N)). Its density has mass M_u.
Along this spatial fiber,

    F(c)=E(v_c)=c C(v)-c^(1+alpha/N) D(v)/(2p).

For c>0 this function is strictly concave, and P(v)=0 gives F'(1)=0.
Its unique strict global maximum is therefore F(1)=e0. If c!=1,
the legal equal-density-mass height curve from u to v_c has endpoint
energy F(c)<e0, contradicting Section 7. It follows that M_u=M_v.

Now apply the height curve directly to rho_0=u^p,rho_1=v^p. If they
differ a.e., strict convexity in (6.1) and equal endpoint energies give
E(t)<e0 for 0<t<1, again contradicting Section 7. Thus u^p=v^p a.e.
and nonnegativity gives u=v a.e. Restore the original translations
from Section 1. There is no amplitude rescaling or nontrivial spatial
dilation in the final equivalence.

## 9. Scope, dependencies and falsification boundaries

This proves the unchanged scoped target only if the explicitly required
geometric component and all arguments above survive independent review.
The argument preserves N=1 separately, the new N=2 correction, every
0<alpha<min(2,N), and q=2p. It introduces no exact jump law as a premise.
Its constants are pair-dependent where allowed; no compactness in a
parameter or a spectral nondegeneracy assertion is hidden in the proof.

The old design's zero jump-derivative claim remains challenged. The
present replacement uses exact full-P restoration and a scalar tangent
estimate. It neither repairs nor claims credit from the rejected direct
boundary-velocity argument. A failure of the actual reconstruction,
interaction convexity, local Lipschitz estimate or full-P comparison
would block this proof and must be recorded rather than replacing the
original hypotheses. No such failure is being declared excluded by the
author's own label.

The fractional p<2 large-q region and fractional p>2 range q<2p remain
outside this statement. Parent OPEN, Stage B continuous exploration,
Lean NOT_STARTED and no canonical knowledge reception. This document
does not establish that the result is new in the literature.
