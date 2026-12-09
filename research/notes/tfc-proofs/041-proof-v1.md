> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# RW: a regular left-p2 window and the alpha=1 all-finite-q result

2026-09-11. Complete author manuscript, awaiting ONE combined independent
mathematical review. Authors: 项目内部记录 (synthesis and coauthor of both
mechanisms), 项目内部记录 (anchor),
项目内部记录 (actual-family consumer).
The frozen declaration is statement-proposed.md,
59BB45A173C679DC8AC60DE2C40F9F10763A7F4A2E8205E9ED46DBC562FE86E3.
The actual entry DB02A7A1024BDDDE5F11213FFDA8FBA4E531DD9BC408FD4256EE46CB3431EFD9
admits proof authoring, not theorem acceptance. Parent OPEN, Stage B;
no Stage C, Lean, scaffold, novelty or knowledge-reception credit.

## 1. Original object and the exact two conclusions

Fix an integer N>=2 and 0<alpha<=1. The kernel, with unit equation
coefficients, is

    I_alpha(x)=Gamma((N-alpha)/2)/
        [pi^(N/2)2^alpha Gamma(alpha/2)] |x|^(alpha-N).

For real z in X_q=L2(R^N) intersect Lq(R^N), write

    A(z)=int |z|^2, B_q(z)=int |z|^q,
    D_p(z)=int (I_alpha*|z|^p)|z|^p,
    E_pq(z)=A(z)/2+B_q(z)/q-D_p(z)/(2p),
    P_pq(z)=N A(z)/2+N B_q(z)/q-(N+alpha)D_p(z)/(2p).

An original nonnegative ground state is a nonzero nonnegative u in X_q,
solving u+u^(q-1)=(I_alpha*u^p)u^(p-1) almost everywhere, satisfying its
P_pq=0 and globally minimizing E_pq among ALL nonzero real X_q competitors
on THEIR OWN P_pq=0. The proof does not replace that class by radial,
positive, smooth, fixed-mass or stationary competitors.

(A) For each fixed 0<alpha<1 and fixed finite
4<Q<2+2/(1-alpha), there is ONE delta0(N,alpha,Q) in (0,1-alpha/N)
such that every finite tuple

    2-delta0<p<2, 2Np/(N+alpha)<q<=Q

has original nonnegative ground states, and any two agree almost everywhere
after one translation.

(B) For alpha=1 there is ONE delta1(N) in (0,1-1/N) such that every finite
tuple

    2-delta1<p<2, q>2Np/(N+1)

has original nonnegative ground states, and any two agree almost everywhere
after one translation. This width is independent of the finite q.

Positive amplitudes and dilations used inside the proof are returned to
the original coefficients and are not additional equivalences in either
conclusion. There is no uniformity in N, alpha or Q and no asserted
numerical width. No H1, branch, radiality, support, regularity, mass,
potential L2, tail, pair-distance or coupled-rate assumption is added.

## 2. Complete new components and exact inherited interfaces

This manuscript consists of this synthesis and the following TWO complete
proof components, each read in full by the root before synthesis:

* anchor-kernels-v1.md, B42EECE6DA8FC465B3B0F72A34D6C1285517B9F4A81A03CCFD32B11155F5D263,
  45218 bytes.
* finite-q-consumer-v1.md, ADEF201F80F1DB361328E8D313786FAD94BA9DBAB4741AA5CB3695DCFC143B4B,
  38671 bytes.

The independently reviewed declaration/source entry has not paid these
new mathematical arguments. Neither component is separately accepted.
The single combined reviewer must audit the new arguments and their
joins, using the selected exact dependencies in combined-proof-inputs-v1.json
(0B7A52A6D59E6814A8B334824AA5160F05CCA6F5138B40E9B3502051EF6EFBA6,
53 freshly checked direct files). Nested orientation copies are historical
context, not future-live-state dependencies or proof premises.

The common inherited interfaces are published GHLM original existence
and individual profiles, accepted every-original-state rearrangement and
U-P2-MASS, the fixed diagonal HLS estimate, and the reviewed non-strict
two-ball height geometry including its N2 correction. Full original
quotient restoration and the actual required consumers are reproduced
in the components. DYY stationary H1 regularity, smooth-only Schauder
theorems, and earlier alpha>1 kernel/consumer conclusions are not imported
outside their hypotheses.

The synthesis uses two further already reviewed interfaces:

(LOW) The zero-mass-all-index result applies at every
N>=1, 0<alpha<min(2,N), beta=(N+alpha)/N<p<2,
2Np/(N+alpha)<q<=2p. Its original nonnegative ground states exist and
are unique modulo one translation. Exact proof
../zero-mass-all-index/uniqueness-proof.md,
CB799A0FC3ED0BCD75FDD67838CC793A0C872918101C27DD6ADBFF3437A6A051;
actual ../../audits/zero-mass-all-index/verification.json,
EA0E2A570F804FF9B29E43A6FA50590558264E4CD1CD23AFE2F098458729B33B.
Its ordinary proof review, not a guessed historical status, is bound.

(LA) For every fixed N>=2 and 0<alpha<=1 there are ONE
delta_LA in (0,1-alpha/N) and ONE finite Q_LA>4 such that all
2-delta_LA<p<2, q>Q_LA have the same original existence/translation
uniqueness, with the two rates independent. Exact declaration
../fractional-left-p2-low-alpha-lattice/statement-proposed.md,
B10B82A50EC931842C045E40EB4A2FE835D25B28AB0E6D3512869EBE14F31CBB;
complete proof DA1A1C62B2B97371CD91036923BD605165A06E2C4D2EB4406875AE9287691A98;
actual proof-review-v1/verification.json,
549EA049AE44D1A36088DC7DF69B21548462AC1533E63F5A2B60E9BBE7049492.
This is an already accepted informal result, not a new large-q proof here.

## 3. The new sequential exclusion at every regular finite limit

Fix N>=2, 0<alpha<=1 and a finite q0>=4 such that

    m0=2/(q0-2), alpha+m0>1.                              (3.1)

Suppose, seeking a contradiction, that there are finite p_j<2 tending
to 2, q_j>2p_j tending to q0 and two distinct centered original ground
states at every tuple. Centering is legitimate for EVERY original state
by the actual rearrangement consumer; no prior symmetry is imposed.

The complete finite-q consumer first derives positivity, sharp quotient
optimality and both exact amplitude/spatial return factors. Its limiting
optimizer is proved to be an original full-real-own-P minimum, not merely
a critical point. The two moving local norms are saturated, the density
converges in the fixed HLS norm, and every state has the SAME physical
p=2,q=q0 base u_*, with rho_*=u_*^2 and W=I_alpha*rho_*.

The new direct Riesz increment argument, finite Holder iteration and
actual-family uniform height/mass estimates then give GLOBAL C1
convergence of the potentials. The base finite negative slope at its
boundary is proved by a reflection-cap difference quotient. With
g0(v)=(v-1)_+^m0 and a_*=g0'(W), choose radial coefficient exponents

    1/alpha<nu<nu1<1/(1-m0),

using the interpretation nu>1 at alpha=1 and no finite upper ceiling
when m0=1. Existence of these exponents is exactly (3.1).
The scalar inverse derivative's density-variable integral proves uniform
L^nu1 control; nonnegative convergence plus its integral gives L1,
then L^nu. Actual segment inverse Jacobians transport it into the moving
boundary annulus. No absolute profile error is divided by the pair norm.

The correctly unnormalized angular kernel has a power singularity
|r-s|^(alpha-1), or a logarithm at alpha=1. Its L^nu' bound, the strong
radial coefficient convergence, and retained K=p/(2-p) tails give
operator-norm convergence on the GLOBAL space X=C0_rad(R^N),

    T_j -> T0, T0 v=I_alpha*(a_* v), T0 compact.

Normalizing the actual potential differences gives v_j=T_j v_j and
||v_j||_infinity=1. Compactness retains a limit

    v in X, ||v||_infinity=1, v=T0 v.                    (3.2)

Every assertion in this paragraph is proved in the complete consumer;
its base regularity does not depend on a no-kernel assertion.

The complete anchor component at precisely (3.1) proves that T0 has
no nonzero real vector in X. For q0>4 it DERIVES the zero mass of a_*v
using the exact dilation identity and absolutely convergent pairings.
A weighted approximation by legal two-sided height curves pays the
real acceleration term. Their local entropy has a quantitatively
positive Hessian on a fixed interior interval, while the negative
interaction has nonnegative second derivative by the accepted exact
lens consumer. The kernel Hessian tends to zero, a contradiction.

At q0=4 the entropy coefficient vanishes. The separately proved signed
Poisson extension, dual normal trace, low-alpha gradient power/log
bounds, sphere jump, homogeneous Fourier energy and center-to-infinity
Hamiltonian instead exclude the kernel. This argument includes N=2,
alpha=1 without a false physical potential-L2 assumption or global
Jacobi C1 statement. Hence (3.2) is impossible in both cases.

We have proved: distinct original centered pairs cannot persist along
ANY such sequence at a regular finite q0. This is a full sequential
exclusion, not pointwise initial-value uniqueness, branch uniqueness
or an assumption of an a priori spectral gap.

## 4. One width on each bounded regular q window

For each fixed N>=2, 0<alpha<=1 and finite Q>4 satisfying

    alpha+2/(Q-2)>1,                                    (4.1)

there is ONE positive delta_Q<1-alpha/N giving existence and uniqueness
for all 2-delta_Q<p<2 and 2Np/(N+alpha)<q<=Q.

Indeed put b=(1-alpha/N)/2>0. For every p in (2-b,2), p>beta, and
published GHLM original existence applies at every strictly admissible q.
Suppose no such common width exists. For each integer j choose a
counterexample tuple with

    2-min(b,1/j)<p_j<2, qcrit(p_j)<q_j<=Q,

and a pair of original states not equal up to translation. Existence
has already been paid, so failure is truly nonuniqueness. LOW rules out
q_j<=2p_j; hence q_j>2p_j. Compactness of the bounded real q interval,
and p_j->2, give a subsequence q_j->q0 in [4,Q]. Since m(q)=2/(q-2)
decreases on [4,infinity), (4.1) implies

    alpha+2/(q0-2)>=alpha+2/(Q-2)>1.

Center each original pair. They remain distinct, since equality of
the centered pair would be equality up to translation before centering.
Section 3 contradicts these pairs. Therefore some common delta_Q exists;
shrinking it below b if necessary leaves it strictly in (0,1-alpha/N).
The finite cases q<=2p (including equality) and q>2p exhaust the stated
region. This argument never takes an infimum of unknown q-dependent
widths and includes q_j approaching 4 from below.

For 0<alpha<1, condition (4.1) is exactly
Q<2+2/(1-alpha), proving declaration (A). At alpha=1 it holds for
EVERY fixed finite Q>4. The latter is a newly proved intermediate
statement at alpha=1, not substitution into part (A), which excludes
alpha=1.

## 5. The alpha=1 finite union has one all-finite-q width

Fix N>=2 and alpha=1. Take the ACTUAL finite Q_LA>4 and positive
delta_LA(N,1) from the accepted LA result. Section 4, applied at
alpha=1 to this fixed Q_LA, gives a positive delta_Q_LA with the
entire interval qcrit(p)<q<=Q_LA covered. Define

    delta1=min(delta_LA,delta_Q_LA,(1-1/N)/2)>0.

Each term is independent of p,q and of the state. For an arbitrary
finite tuple 2-delta1<p<2 and q>qcrit(p), either q<=Q_LA, when
Section 4 applies, or q>Q_LA, when LA applies. Equality q=Q_LA belongs
to the first part. These alternatives cover every finite q; no
diagonal relation between q and 2-p was imposed. Both conclusions use
the original unit-coefficient full-real-own-P model and one translation.
This proves (B).

For alpha<1 the finite regular ceiling may be smaller than Q_LA.
No overlap of unspecified thresholds is asserted and no all-q conclusion
there is obtained by this union. In particular the boundary
alpha+2/(Q-2)=1 and the missing intermediate q window remain outside
this theorem. The proof says nothing about alpha=0, N=1, p=2, p>2,
a q=infinity original equation, or the whole parent U-GLOBAL objective.

## 6. Author consumption and the next required evidence

Root full-read the frozen anchor in three contiguous chunks and the
consumer in three contiguous chunks, then both complete author-check
records and the exact RW/LA declarations. The required inherited accepted
interfaces were already semantically consumed in this continuous task;
their selected unchanged direct bytes were checked again in the 53-file
snapshot before this synthesis. This is not claimed as a new whole-source
or transitive review. The components disclose prototype authorship and
reuse; their new low-alpha obligations are actually written, not credited
by the earlier alpha>1 acceptance.

The end readback checks the same selected actual bytes and all three
complete manuscript hashes. Author confidence is not an independent PASS.
The combined independent reviewer must inspect the entire new dependency
chain, parameter quantifiers, original-class consumers, no-circularity,
singular exponents, q0=4 extension endpoints and the alpha=1 finite union.
No official project validator, publication or Lean can replace that
mathematical review. Required later registration and knowledge reception
remain distinct; the parent is OPEN and Stage B research continues.

