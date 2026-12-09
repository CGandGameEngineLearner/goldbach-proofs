> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Uniform peak control and the left-neighborhood height consumer

Date: 2026-09-10. Author of this complete consumer: TFC project records.
The peak mechanism was developed in the separately frozen author component
by `项目内部记录`; the complete argument is integrated below.
Status: COMPLETE_AUTHOR_PROOF_PENDING_INDEPENDENT_REVIEW.

## 1. Exact target and binding of the original-state inputs

We prove q-left-statement.md, SHA256
2D351092C9C520FB0D9894BD45ADED1CB2231907046D49E72E86F9E368C6360F.
Fix N>=1, 0<alpha<min(2,N), p>2. There is one delta>0, depending
only on these fixed parameters and below 2p-2Np/(N+alpha), such that
ALL original nonnegative ground states are unique modulo translation
for every q in (2p-delta,2p]. The full real nonzero L2-intersect-Lq
P=0 minimum, original equation and Gamma kernel are unchanged.
No existence, prescribed mass, support, peak, trace or H1 assumption is added.

Independent source/test admission is q-left-admission-review.md/json in
the matching audit directory; JSON SHA256
20F2286F47F0DDAB6EB8684CC0AB15F2C3951800ADB16D5CE5D69AC09B0ED8F0.
It admits this proof attempt, not the truth of the target.

Actual source dependencies:

* GHLM, DOI10.1112/jlms.70115, published definitions (1.7)-(1.8),
  Theorem1.3(c), and Lemma3.3, complete pinned PDF SHA256
  2F8CC0805CBDA860AEF46199CF43D11DCF5077CBE168E4439CFCF061AD5545B2,
  under 原记录 ghlm-jlms-70115.pdf.
* Existing all-original-minimizer symmetry argument and its verification:
  audits/symmetry/verification.json SHA256
  563FC68FADA47236297CBAB088F900901E4BE7DE75026B3A65AC7536D84DE69D;
  actual argument SHA256
  1D248BFC72CB4CF8B0161869A03DD14B6D4E97B1FA8E4127230005E98E17C66B,
  原记录 symmetry-argument.md.
* The general height reconstruction, interaction and scalar-restoration
  lemmas in uniqueness-proof.md, SHA256
  A57DEE2F0A984D13547AC1E2EDF743BD222771AC2E6DA756F1B06989EDCF2FAF,
  together with lens-convexity-n2.md, SHA256
  8A5ED09B926BA96BD898181DC23D1C6D0C8090278D3B26E33F8253693E95D651.
  Their actual complete independent proof review is proof-review.md/json,
  JSON SHA256
  B82721352500EBBCC7B7AABCA7B74F8D90356D86975D32F73B0271AEE7D075D6.
  Section6 below explicitly identifies which general lemmas transfer;
  the headline q>=2p theorem is NOT invoked at a q<2p parameter.

The separate peak-design component is below-2p-peak-design.md, SHA256
832BF31F5DA0AF8616BEC2D79E31163F52D9E35B5FD847B7C0EEACBA9D1FFF12.
Its historical author-only label remains unchanged. Its calculations are
part of the present submitted proof, not assumed independently accepted.
The local center-moment and annulus arguments are proved again in their
elementary needed form below; no old p<2 inverse/spectral theorem is widened.

## 2. Every original state has uniformly controlled boundary values

Put q0=2p, qcrit=2Np/(N+alpha), and

    delta_pre=(q0-qcrit)/2,
    I=[q0-delta_pre,q0],
    theta=N(p-1)-alpha>0.

The interval I is compactly inside q>qcrit>p>2. Translate each original
ground state using the existing symmetry bridge. GHLM's exact p>2
structure then supplies an individually bounded radial nonincreasing
profile with positivity ball B_R, zero exterior, continuous interior
extension to an inner trace lambda, and

    u>=lambda on B_R,
    lambda>=lambda_*(q):=[(p-2)/(q-p)]^(1/(q-2)). (2.1)

These are derived properties for every original state, not extra target
hypotheses. Set V=I_alpha*u^p and f_q(s)=s^(2-p)+s^(q-p), s>0.
Bounded compact source and alpha>0 imply V is finite and continuous
on the whole space by translation continuity of the locally integrable
Riesz kernel, with its harmless far part. On B_R the equation gives
V=f_q(u); by the interior limit V(Re)=f_q(lambda) for |e|=1.
The equation V=f_q(u) is not asserted on the exterior.

For A=int u^2>0, B=int u^q, D=int(I_alpha*u^p)u^p, multiplication
of the original equation by u gives D=A+B. All integrals are finite.
Substitution into the state's OWN Pohozaev identity gives, directly,

    [N(p-1)-alpha]A=[N+alpha-2Np/q]B,
    B/A=kappa(q)=theta/[N+alpha-2Np/q].          (2.2)

This derivation does not import the q>2p corollary surrounding GHLM's
displayed (3.26). Since u>=lambda on its support,

    lambda^(q-2)<=B/A=kappa(q).

Let

    c_-=min_I lambda_*(q)>0,
    c_+=max(1,max_I kappa(q)^(1/(q-2)))<infinity,
    C_ext=c_-^(2-p)+c_+^p.

Then c_-<=lambda<=c_+, and f_q(lambda)<=C_ext for all states and
q in I. The upper-power bound uses 0<q-p<=p and c_+>=1.
For r>=R and y in B_R, |re-y| is nondecreasing in r, since
the derivative of its square is 2(r-e.y)>=0. Integrating the decreasing
Riesz kernel yields

    0<V(re)<=V(Re)<=C_ext, r>=R.                (2.3)

This works also for the two exterior intervals in N=1. It pays the
actual exterior independently of any scalar inverse or shell law.

Furthermore,

    f_q'(s)=s^(1-p)[-(p-2)+(q-p)s^(q-2)]>=0

for s>=lambda, by (2.1). If U=u(0), then V<=f_q(U)=V(0) inside,
and (2.3) gives the same bound outside. No global monotone inverse
of f_q, which diverges at zero, is assumed.

## 3. Peak normalization and a global source comparison

Suppose there is no common peak bound in any left neighborhood of q0.
Then one can choose q_j in I with q_j->q0 and original centered
states satisfying U_j=u_j(0)->infinity. This also permits q_j=q0:
no separate endpoint existence or peak estimate has been assumed.
Let b_j=q_j-p, M_j=f_(q_j)(U_j), and

    ell_j=(M_j/U_j^p)^(1/alpha),
    v_j(x)=V_j(ell_j x)/M_j,
    eta_j(x)=[u_j(ell_j x)/U_j]^p.

Since b_j is bounded positively away from zero, M_j>=U_j^b_j->infinity.
Exact Riesz homogeneity, with the ORIGINAL A_alpha, gives

    v_j=I_alpha*eta_j,
    0<=v_j<=1, v_j(0)=1, 0<=eta_j<=1,
    int I_alpha(y)eta_j(y)dy=1.                 (3.1)

There is no requirement that ell_j tend to zero, or that normalized
support volumes or source masses be uniformly bounded.

Inside the normalized positivity ball set t=u_j(ell_j x)/U_j in(0,1].
Then the exact branch equation gives

    v_j-t^b_j=[u_j(ell_j x)^(2-p)-U_j^(2-p)t^b_j]/M_j,
    0<=v_j-t^b_j<=c_-^(2-p)/M_j.               (3.2)

Both signs use 2-p<0 and u_j<=U_j. Since b_j<=p, t^b_j>=t^p=eta_j.
With b_min=min_I(q-p)>0, the elementary bound
sup_(0<=t<=1)|t^b log t|<=1/(e b_min) for b>=b_min implies

    sup_(0<=t<=1)|t^b_j-t^p|
       <=|q_j-2p|/(e b_min)->0.

On the exterior, eta_j=0 and v_j<=C_ext/M_j by (2.3). Therefore

    ||eta_j-v_j||_infinity
      <= C_ext/M_j+|q_j-2p|/(e b_min)->0.       (3.3)

An a.e. formulation or representatives with exterior value zero on
the boundary both suffice. No exterior nonlinear equation is inserted.

## 4. Local compactness and a finite-annulus contradiction

For completeness, (3.1) supplies local equicontinuity without a global
mass bound. On a fixed observation ball B_L choose a smooth cutoff
chi=1 on B_(2L+2), supported on B_(4L+4). For x in B_L write

    v_j(x)=I_alpha*(chi eta_j)(x)
            +int I_alpha(x-y)(1-chi(y))eta_j(y)dy.

The near source is bounded by one on a fixed ball. Translation
continuity of the truncated locally integrable Riesz kernel gives
a common continuous modulus, independent of j. More explicitly the
near contribution has modulus bounded by a constant times |h|^alpha
for alpha<1, |h|(1+|log|h||) for alpha=1, and |h| for alpha>1.
For the far term, its kernel and its first x derivative on B_L are
bounded by C_L I_alpha(y), because |y|>=2L+2. The center moment
in (3.1) gives uniform bounds and a Lipschitz modulus for that term.
Together with 0<=v_j<=1, this proves the required local compactness
for every N and alpha in the statement, including N=1.

Diagonal Arzela-Ascoli gives a locally uniformly convergent subsequence
v_j->v with continuous 0<=v<=1 and v(0)=1. Equation (3.3) gives local
uniform, or a.e. after choosing representatives, convergence eta_j->v.
The kernel is nonnegative. Fatou at each fixed x applied to (3.1) gives

    v(x)>=I_alpha*v(x).                         (4.1)

Neither equality nor source-mass tightness is needed. The argument
does not invoke a differential Liouville theorem, fractional H1/L2
regularity or any spectral assertion about the limit.

Continuity and v(0)=1 give positive mass on a fixed ball. Restriction
of (4.1) to that ball implies v(x)>=c |x|^(-m) at large |x|, where
m=N-alpha>0. If, uniformly for sufficiently large |y|,
v(y)>=c |y|^(-gamma), restrict (4.1) for |x|=r to 2r<|y|<4r.
There |x-y|<=5r, and |y|^(-gamma)>=c_gamma r^(-gamma) with
c_gamma>0 for any real gamma. Thus

    v(x)>=c' r^(-m) r^N r^(-gamma)
          =c' r^(alpha-gamma).                 (4.2)

Starting with gamma=m, finitely many iterations give exponent
m-k alpha<0 and a lower bound growing at infinity, contrary to v<=1.
If an exponent is zero, take one more iteration. Every iteration has
its own positive fixed constant; no infinite product or uniform-in-k
estimate is used. Annuli in N=1 are two intervals of positive measure.
This contradiction excludes the alleged high-peak sequence.

Consequently there exist delta_hat in (0,delta_pre] and B_*>=1, depending
only on the fixed N,alpha,p, such that ALL original peaks satisfy
u(0)<=B_* whenever 2p-delta_hat<q<=2p. If the original class is empty
in an interval the bound is vacuous and still sufficient. This is a
uniform all-state conclusion, not a collection of profile-dependent bounds.

## 5. Choose the entropy strip after obtaining the common peak bound

For rho=u^p set a=2/p in(0,1), b=q/p>1 and
Phi_q(rho)=rho^a/2+rho^b/q. Direct differentiation yields

    Phi_q'''(rho)=rho^(2/p-3)/p^3 *
      [2(p-2)(p-1)-(q-p)(2p-q)rho^((q-2)/p)].  (5.1)

For q<2p its second contribution is negative; no global convexity on
all amplitudes is claimed. Choose

    delta=min{delta_hat/2,
              (p-2)(p-1)/(2p B_*^(2p-2))}>0.   (5.2)

This is less than the original admissibility margin. For every
q in (2p-delta,2p] and 0<rho<=B_*^p, since B_*>=1,

    (q-p)(2p-q)rho^((q-2)/p)
      <=p delta B_*^(2p-2)
      <=(p-2)(p-1)/2.

Hence Phi_q''' is strictly positive on the entire ACTUAL density
range (0,B_*^p]. The order of choice is essential: first obtain B_*
on a preliminary interval, then shrink that interval without changing B_*.
No explicit numerical value of delta_hat or B_* is asserted.

## 6. Exact reuse of the general height lemmas in the changed q range

At any fixed q in the strip, take two centered original states. Their
density masses M_u=int u^p and M_v=int v^p are finite and positive.
Internal spatial mass matching v_c(x)=v(x/c^(1/N)), c=M_u/M_v,
changes the support radius but NOT the amplitude. Thus u^p and v_c^p
both have amplitude at most B_*^p and common density mass M_u.

Here is the precise mathematical use of the reviewed main proof:

* Its Section2 reconstruction applies to ANY bounded compact radial
  density endpoints of common mass. It has no q hypothesis. Their
  affine heights h_t have h_t(M)<=B_*^p, and formula(2.2) reconstructs
  an actual density rho_t<=h_t(M)<=B_*^p. Constant slope intervals
  and real jumps are retained. The roots lie in the present L2-intersect-Lq.
* Its Section3 and Sections5-6 interaction argument use only those
  bounded common-ball densities, alpha>0 and W=-I_alpha/p. Neither
  q nor Phi enters the Riesz convexity proof. Therefore the same
  DYY N=1 source, corrected N>=3 proof, independently reviewed N=2
  component, same-mass smooth approximation and non-strict limit
  apply without modification. They give closed-interval continuity
  and convexity of I(t)=-D(rho_t)/(2p).
* Its local layer identity and Lipschitz calculation in Section4
  require positive powers a,b and h_t comparable to s, not b>=2.
  Here a in(0,1), b>1, so s^(a-1)+s^(b-1) remains integrable.
  Thus C(t)=int Phi_q(rho_t)=int_0^M Phi_q'(h_t(s))ds is Lipschitz.
  Replace ONLY that section's global sign assertion by (5.1)-(5.2).
  Since all h_t(s) are positive and at most B_*^p, Phi_q' is strictly
  convex on the full encountered interval. Distinct centered endpoint
  densities therefore give strict convexity of C(t).

It follows that the actual path has continuous convex energy E=C+I,
strict if the densities differ. This does not use a limiting claim that
strictness survives approximation; the actual local height term supplies it.
The general reconstruction, Riesz and local endpoint arguments were
already independently audited, and the changed sign and amplitude
consumer are explicit new obligations of THIS proof.

## 7. Full-P restoration, original masses and translation-only equality

Use the actual original functionals C(w)=int|w|^2/2+int|w|^q/q and D(w).
Every path root is a nonzero bounded compact member of the present real X.
The main proof's Section7 is an algebraic lemma for ANY such C,D>0:

    lambda^alpha=2pNC/((N+alpha)D),
    J(C,D)=alpha/(N+alpha) [2pN/(N+alpha)]^(N/alpha)
                 C^((N+alpha)/alpha)D^(-N/alpha).

It restores P=0, and at an original ground state has value e0 and
gradient (1,-1/(2p)). Its positive-neighborhood Taylor remainder is
quadratic. This lemma has no restriction q>=2p and no first variation
of a jump. If a height curve drops in energy, convexity gives
y(t)=e0-E(t)>=ct>0 near its initial state; C-Lipschitz gives
Delta C=O(t)=O(y), and D=2p(C-E) gives Delta D=O(y). Therefore
J(t)=e0-y+O(y^2)<e0, a contradiction to the full real P minimum.
This supplies the original comparison, without postulating a mass minimum.

Now the mass-matched endpoint has energy

    E(v_c)=c C(v)-c^(1+alpha/N)D(v)/(2p).

As a function of c>0 this is strictly concave and, by P(v)=0, has its
unique maximum at c=1. Both original states have energy e0. If their
masses were unequal, E(v_c)<e0, contradicting the preceding legal
height-path comparison. Thus M_u=M_v. If their centered densities still
differ, strict height-energy convexity gives a value below e0 in the
interior, the same contradiction. They are equal a.e.; taking nonnegative
p-th roots and restoring the initial translations proves the stated result.
No independent amplitude or spatial scaling appears in the conclusion.

## 8. Exact completion scope

The proof covers the additional q-left statement, subject to its own
independent full proof review. Combined with the separately reviewed main
statement it would give, for each fixed N,alpha,p as above, uniqueness
for ALL q>2p-delta, with delta from (5.2). The main q>=2p conclusion
does not require the bounded-amplitude restriction uniformly in q.

This does not reach qcrit. The separately checked lower-q entropy-sign
diagnostic shows why the pointwise positive-Phi-third criterion cannot
simply be extended to that endpoint. It does not refute uniqueness or
exclude compensation by the interaction Hessian. The remaining p<2
large-q region is also outside this proof. Parent OPEN and continuous
research remain in force. No Lean, scaffold, canonical knowledge,
new existence or novelty claim is made.
