> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Uniform left-p2 uniqueness for every finite admissible q

COMPLETE COMBINED AUTHOR MANUSCRIPT, 2026-09-11, awaiting independent
mathematical review. Root synthesis and both full components have been read
and their exact interfaces checked together. The complete manuscript consists
of this synthesis and the two immutable component texts pinned below; none
is omitted from the required combined independent audit. Parent OPEN, Stage B.
No independent acceptance, Stage C, Lean or scaffold is claimed.

## Exact proposed theorem

Fix an integer N>=2 and 1<alpha<min(2,N). There exists ONE number

    0<delta0(N,alpha)<1-alpha/N

such that, for EVERY finite pair of parameters

    2-delta0<p<2,       q>2Np/(N+alpha),

original nonnegative ground states exist and any two agree almost everywhere
after one translation. The width is chosen before p, q and the states.

Here the original kernel is

    I_alpha(x)=Gamma((N-alpha)/2)/
       [pi^(N/2) 2^alpha Gamma(alpha/2)] |x|^(alpha-N).

An original nonnegative ground state is a nonzero nonnegative member of
L2(R^N) intersect Lq(R^N), solves

    u+u^(q-1)=(I_alpha*u^p)u^(p-1)  almost everywhere,

satisfies P(u)=0, and attains the infimum of E on the FULL REAL nonzero
competitor class subject to each competitor's own P=0, where

    A(z)=int |z|^2, B(z)=int |z|^q,
    D(z)=int (I_alpha*|z|^p)|z|^p,
    E(z)=A(z)/2+B(z)/q-D(z)/(2p),
    P(z)=N A(z)/2+N B(z)/q-(N+alpha)D(z)/(2p).

There is no extra radiality, mass, support, H1, branch, closeness or tail
assumption. Auxiliary normalizations used in the component proofs must be
reversed at these fixed coefficients. The only equivalence in the conclusion
is one translation, not an amplitude or spatial dilation.

## Admitted entry and exact reusable interfaces

The frozen proposed declaration is `statement-proposed.md`, SHA256
ED0933BF26BE72153044591B5691620500EDD1F2784FEDC321F6CA87F48E4781.
The actual source/fidelity consumption is `entry-consumption.json`, SHA256
B6E0DCE8CA33A1857B0A3C0F9F6DA54F73836CFC7BB7970578DDB2F848125F2D.
It admits complete authoring, not the truth of this theorem.

The existing source-dependent informal results are reused only at these
unchanged interfaces, with the exact actual reviews selected at entry:

1. GHLM finite existence: N>=1,0<alpha<N,p>1+alpha/N,
   q>2Np/(N+alpha), in the original class above.
2. The reviewed original-minimizer symmetry and quotient consumers center
   every original state and preserve its fixed physical coefficients.
3. U-FRACTIONAL-ZERO-MASS: for N>=1,0<alpha<min(2,N),
   1+alpha/N<p<2 and qcritical<q<=2p, every pair of original nonnegative
   ground states agrees modulo one translation. This supplies uniqueness;
   existence in this proof is item 1.
4. U-FRACTIONAL-LEFT-P2-LARGE-Q: at the present fixed N and alpha there
   are ONE width delta_LQ>0 and ONE finite Q_LQ>4 such that original
   existence and translation uniqueness hold for every finite
   2-delta_LQ<p<2 and q>Q_LQ, with no coupling of the two rates.
5. U-P2-MASS supplies the unique original p=2 anchor at every finite
   q0>=4, its derived common mass and its global density-energy minimum.
   It supplies no Jacobi nondegeneracy or parameter continuation by itself.

The exact HLS, strict symmetry and DYY energy interfaces needed inside the
components are those admitted at entry. No external source is asserted to
have already proved the new kernels or the all-state finite-q continuation.
The low-alpha T0 designs and LA theorem are not mathematical premises here.

## Complete components and their exact match

KERNEL COMPONENT, `anchor-kernels-v1.md`, SHA256
9B62301489C0E5627D0FF483B77702CEF2E8C4516E089325E1CFE72F37572D76,
34177 bytes. Its Sections 1-6 prove the singular-weight assertion at every
finite q0>4, and Sections 7-10 prove the indicator case q0=4 including N=2.
The entire component, rather than only its conclusion, forms part of this
manuscript. Let W be the unique centered original p=2 potential and define

    m0=2/(q0-2),
    a=m0(W-1)^(m0-1) on {W>1}=B_R, zero elsewhere.

Every v in C0_rad(R^N) satisfying v=I_alpha*(a v) is zero. At q0=4,
a=1_(B_R). For q0>4 the proof derives mass zero from dilation, controls
the singular coefficient, constructs legal interior height curves with
weighted endpoint errors, cancels the actual acceleration and retains a
strictly positive entropy Hessian coefficient. For q0=4 its proof retains
the constant exterior limit after subtraction, checks the exact extension
and normal constants, pays finite homogeneous energy using N>alpha,
and proves the negative sphere jump and both radial endpoint values.
It never assumes the physical potential is L2.

FINITE-q COMPONENT, `finite-q-consumer-v1.md`, SHA256
340852A1EC78FD96FBA6E6EF6D764E9BD8C08381DD0D450440008867B5FD1644,
30578 bytes. Its complete Sections 1-10 form the second component. Every
sequence of distinct centered original pairs at p_j approaching 2 from
below and q_j>2p_j approaching any finite q0>=4 has a subsequence of

    v_j=(V_j^1-V_j^2)/||V_j^1-V_j^2||_infinity

converging in the GLOBAL C0_rad norm to v with norm one and v=I_alpha*(a v).
The denominator is nonzero by the strictly invertible original potential
relation. This component derives all-state quotient optimality and positivity,
both moving norms, nonvanishing and the quotient-to-original converse. Both
physical factors are returned to the unit equation. Retained-K tails precede
uniform height; the finite local Young bootstrap includes q_j approaching 4
from below. The near/far gradient split gives C1 convergence because alpha>1.
An actual negative boundary slope pays the scalar-secant inverse Jacobians,
and radial angular bounds pay global operator-norm convergence and compactness.

The finite-q component's displayed pending kernel interface is paid HERE
by the first complete component at the same physical p=2 base, same Gamma
Riesz kernel, same coefficient including q0=4, and same global C0_rad domain.
Conversely the kernel component assumes no actual-pair compactness; that
duty is paid by the second component. Thus the two arguments are not circular.
Their component author records correctly predate this combined consumption
and are preserved unchanged. No later low-alpha screen supplies a premise.

The shared exact input record is `combined-proof-inputs-v1.json`. In addition
to both selected component input maps and output records it fixes the literal
two accepted outer-regime proofs and manifests: zero-mass uniqueness proof
CB799A0FC3ED0BCD75FDD67838CC793A0C872918101C27DD6ADBFF3437A6A051
and composite manifest
49CD28F6250DCE8108E169683C44AC998C87868E79600FABB99FF73FCA1245C8;
left-p2 large-q proof
B837A820C38398D42863B3959274B0A4096F4E589AE8B6B96EB9796ABF1E3581
and milestone manifest
63BBF8CEFC24DC7B9E05134574177CD27D65EA6199269C3FDDD0E8F59A2F47A2.
Their actual accepted interfaces and independent reviews were consumed by
the unchanged entry; their historical closure is not silently re-certified.

## Synthesis: one width before every finite q

The complete components above give their stated interfaces. Write
beta=1+alpha/N<2. Choose a positive number

    delta_*<min(1-alpha/N, delta_LQ).

For any smaller proposed width, every declared finite tuple is in the
GHLM existence range because p>2-delta_*>beta. Thus failure of the theorem
at arbitrarily small widths would concern uniqueness, not existence.

Suppose no positive width has the stated all-finite-q uniqueness property.
For each positive integer j choose

    2-min(delta_*/2,1/j)<p_j<2,
    q_j>2Np_j/(N+alpha),

and two original nonnegative ground states which are not related by a
translation. Such a choice follows from precisely the negation of ONE width
before ALL p,q and states. No q-dependent neighborhood has been substituted.

If q_j<=2p_j, the exact zero-mass result contradicts this choice.
If q_j>Q_LQ, the exact LQ rectangle also contradicts it, since
p_j>2-delta_LQ. Consequently every chosen counterexample must satisfy

    2p_j<q_j<=Q_LQ.

After passing to a subsequence, q_j approaches a finite q0 in [4,Q_LQ].
The inequality q0>=4 follows from p_j approaching2; q_j itself need not
be at least4. Center the two states using the all-original symmetry
consumer. They remain distinct, since the original pair was not related
by a translation.

The finite-q component produces a nonzero radial decaying Jacobi field
v with norm one at the physical p=2,q0 anchor. The kernel component forces
v=0. This contradiction proves that a positive uniform width exists.
Decrease it if necessary to obtain the declared strict
delta0<1-alpha/N. GHLM supplies existence at every tuple in this width.
Equality of the centered representatives returns equality of the original
states after one translation. No physical rescaling is included in that
final equivalence.

This argument uses a compact interval only for a hypothetical counterexample
sequence AFTER the already accepted LQ rectangle has removed arbitrarily
large q. Its conclusion concerns ALL finite admissible q. It is not an
infimum of unknown fixed-q widths, and it assumes no relation between q
and the distance of p from2. No q=infinity original equation is invoked.

## Author consumption and limits

Root read both complete component manuscripts in untruncated sequential
segments and then their author-check prose. The first large binding-array
display was truncated; root recovered all semantic readback fields in a
focused display and freshly checked the selected file bytes programmatically.
The root also reread the entire historical synthesis draft before this
final integration. The adjacent author-consumption record states the actual
reading and input checks. Those byte checks are not mathematical proof review.

There is no remaining author-level component premise in the argument above.
The mandatory independent mathematical review must still cover this synthesis
and BOTH full components, their exact source consumers, original-class and
boundary domains. Only its actual verdict can confer scoped informal credit.

Even a successful review provides one scoped informal theorem at each fixed
N,alpha in this strip. It does not join unspecified widths to the remaining
fractional regimes, establish novelty, settle the entire original problem,
enter the canonical knowledge pair, or authorize Lean. The parent remains
OPEN in Stage B under continuous original T0-T2 authorization.
