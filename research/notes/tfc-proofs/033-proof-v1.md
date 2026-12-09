> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# One left-p2 uniqueness strip for every finite q at low alpha
项目内部证明稿。
项目内部记录, 2026-09-11. This is the assembly of the
admitted IC complete informal proof project. It is an author submission,
not independent acceptance. At initial writing the physical and height
components were still being completed; their actual final bytes and the
full combined review must exist before any theorem credit is taken.

The statement is exactly statement-proposed.md, SHA256
80ADA2805301B757B55F497B68499719A1D19DA8529B6F7CCCA7699A8A3154BE.
The actual root entry receipt is entry-consumption.json, SHA256
68B8627C533B50970D8BCF93999504F7AAF192A1CDA8C20EF7B0119DD8CE8F0B.
The source admission reviewed discovery, applicability and a conditional
mechanism; it did not prove the original-state entrance. The coauthors'
earlier source/conditional-review roles are separate from their later
mathematical authorship here. A fresh nonauthor reviews all four manuscripts.

## 1. Original statement and legal parameter strip

For each fixed integer N>=2 and each fixed 0<alpha<1, we seek one
delta(N,alpha) in (0,1-alpha/N), preceding all finite p,q and state choices,
such that every finite tuple

    2-delta<p<2, q>2Np/(N+alpha)

has original nonnegative ground states and any two are equal almost
everywhere after one translation. The Gamma-normalized Riesz kernel is

    I_alpha(x)=Gamma((N-alpha)/2)
      /[pi^(N/2)2^alpha Gamma(alpha/2)] |x|^(alpha-N).

For real z in L2 intersect Lq set A=int|z|^2, B=int|z|^q,
D=int(I_alpha*|z|^p)|z|^p, C=A/2+B/q,
E=C-D/(2p), P=NC-(N+alpha)D/(2p). A ground state is nonzero u>=0
in that class, satisfies u+u^(q-1)=(I_alpha*u^p)u^(p-1) almost everywhere,
has its own P=0, and attains the E infimum over ALL nonzero real members
satisfying THEIR OWN P=0. This is the full original variational definition.
No Laplacian, H1, fixed mass, preselected branch, prior radiality, regularity,
support, tail, proximity or normalized-pair bound is imposed.

The upper bound on delta makes p>1+alpha/N, exactly the strict lower
admissibility bound. With sigma=2N/(N+alpha), 2<p sigma<q; interpolation
and HLS make D finite on the original class. The cited existence theorem
therefore applies at every displayed finite tuple, independently of the
subsequent uniqueness argument. All amplitude/space changes below are
intermediate comparison operations; the final equivalence is translation only.

## 2. Exact earlier interfaces and the new four-component boundary

All run-relative paths refer to R-20260910-tfc-newton-boundary. The pinned
source packet and actual entry bind the following exact earlier informal
interfaces and their actual independent reviews. Their source dependencies
remain explicit; no fresh transitive-source reproof or novelty is asserted.

* GHLM, JLMS2025, DOI10.1112/jlms.70115, Theorem1.2: finite existence for
  N>=1,0<alpha<N,p>1+alpha/N,q>2Np/(N+alpha). The original profile consumer
  at q>2p supplies individual positivity and radial profile facts only.
  Uniform family estimates are newly proved in physical-entry-v1.md.
* The full-own-P strict-rearrangement consumer, source argument
  1D248BFC72CB4CF8B0161869A03DD14B6D4E97B1FA8E4127230005E98E17C66B,
  actual verification563FC68FADA47236297CBAB088F900901E4BE7DE75026B3A65AC7536D84DE69D,
  puts EVERY original nonnegative minimizer at a centered radial decreasing
  representative by one translation. It does not itself prove radial uniqueness.
* Fixed diagonal HLS and its dual potential estimate, with the original
  Gamma constant, are used. No potential-L2 or sharp optimizer is assumed.
* U-P2-MASS, actual consumer
  E6ECAB2D50F4AB1E80A255B268C81323F6036B7CFFB7882520A765C2FCB559A5,
  actual verification2179147080CEACAB1E43F521C238CDE6CA18F25290E631C652B05CAAE2217793:
  at fixed p=2,q>=4,N>=1,0<alpha<N the centered original base is unique.
  Its full-P to common fixed-mass conversion is proved only at p=2.
* LOW, proofCB799A0FC3ED0BCD75FDD67838CC793A0C872918101C27DD6ADBFF3437A6A051,
  actual verificationEA0E2A570F804FF9B29E43A6FA50590558264E4CD1CD23AFE2F098458729B33B:
  original translation-only uniqueness for 1+alpha/N<p<2,
  0<alpha<min(2,N), and qcrit<q<=2p. Existence is separately GHLM.
* LA, proofDA1A1C62B2B97371CD91036923BD605165A06E2C4D2EB4406875AE9287691A98,
  actual verification549EA049AE44D1A36088DC7DF69B21548462AC1533E63F5A2B60E9BBE7049492:
  each N>=2,0<alpha<=1 has one positive delta_LA and one finite Q_LA>4,
  covering every 2-delta_LA<p<2 and every finite q>Q_LA at independent rates.
  No specified smaller threshold or overlap with a regular window is claimed.
* RW, actual verification
  6E041F5C97B2C88E7BD3C7E4B1D3F9371F9D29D6F6F5FA2C512219715F3CC4C4,
  actual accepted record3B2A36AE485BC518715EE0BDC2C3CDB95D50BB994EDE6BD4654D7610B16A65AC:
  for each strict finite 4<Q<2+2/(1-alpha), a positive width works for all
  qcrit<q<=Q at this fixed N>=2,0<alpha<1. The new proof does not widen
  this earlier theorem beyond its strict regularity ceiling.
* Corrected DYY ball-distance geometry at N>=3 and the separate accepted
  N=2 disk-lens component8A5ED09B926BA96BD898181DC23D1C6D0C8090278D3B26E33F8253693E95D651:
  global threshold convexity with positive-definite active Hessian. The common
  coefficient is N|B_1^(N-1)|/[2^(N-1)|B_1^N|], and the inverse-power Hessian
  includes its factor1/N^2. No full low-alpha C2 ball interaction is assumed.

The newly proved chain consists of:

1. physical-entry-v1.md: the changed-context original-family quotient and
   BOTH physical scales; both norm constraints, nonzero limit, every-state
   return to the unique original p2 base; uniform density and potential values,
   L1 masses, retained-K tails and outer scalar secants; interior order and
   the ONE-SIDED rough boundary modulus. No regular-window gradient argument
   is extended across its threshold.
2. pair-tightness-v1.md: original full-P lattice cross bound; strong compactness
   away from the limiting sphere; exclusion of opposite atoms and of a net
   atom using averaged potentials and dyadic divergence; norm-one strong L1
   pair limit, closed-ball support, both exact original moments, o(Z) mass
   matching error and positive interior height displacement.
3. height-interaction-consumer-v1.md: the full-support legal height curve and
   exact physical C,D factors; all upper/far/polynomial/middle costs; compact
   ball-layer slope coercivity, Hardy with its nonzero endpoint primitive,
   retained interaction and nonlinear full-P absorption. It consumes the
   actual pair, not an assumed weighted-energy Jacobi direction.
4. This manuscript: finite-q sequential coverage and one all-finite-q width,
   with every-state symmetry and existence at exactly the declared parameters.

The three mathematical components are part of ONE combined author proof.
Reading a pending component as an accepted theorem would be invalid. Actual
final byte bindings and a complete nonauthor audit are required for the chain.
Historical conditional screens are design provenance only; their arguments
needed by this proof are supplied afresh in these components.

## 3. New contradiction at every rough finite-q limit

Fix a finite q0>4 with alpha+2/(q0-2)<=1. Suppose there are arbitrary
distinct centered original pairs at p_j->2 from below and q_j>2p_j->q0.
Use rho_i=(u_i)^p, V_i=I_alpha*rho_i, K=p/(2-p),
Z=||rho_1-rho_2||_1>0. By the physical component, both densities converge
in L1 and uniformly to the same compact p2 base; potentials converge
uniformly with all stated tails. Thus Z->0, but no rate relation with K
is imposed. The rough/equality modulus is established there from the
Riesz equation, without a global boundary C1 assumption.

The pair component proves, after extraction,

    (rho_1-rho_2)/Z ->f strongly in L1,
    ||f||_1=1, f radial, support f subset closed B_R,
    int f=int Wf=0.

The lattice cross estimate excludes loss by cancelling opposite sphere
atoms. Averaged Riesz cancellation excludes a net atom, including the
logarithmic equality case where the dyadic lower bounds sum like1/k.
This step is necessary: local convergence alone could otherwise leave a
zero limiting direction and produce no strict comparison. With M_i=int rho_i
and c=M_1/M_2, the exact A-integral identity gives c-1=o(Z).

Let h0(v)=H_1^{-1}(v), h1(v)=H_2^{-1}(v/c), on (0,M_1), where
H_i(z)=int min(rho_i,z). Their common-mass midpoint is reconstructed with
all its finite-p tails, not truncated to the limiting support. In density
variables write r=(2-p)/p=1/K, s=q/p-1->s0>1 and

    L_r=int [((h0+h1)/2)^r-(h0^r+h1^r)/2],
    P_s=int [(h0^s+h1^s)/2-((h0+h1)/2)^s],
    I=D(rho_half)-D0(1+c^beta)/2>=0.

All integrals use the actual interval (0,M_1). The pair's nonzero interior
cumulative integral and the exact inverse-height limit yield

    liminf P_s/Z^2>0.                                  (3.1)

The matched endpoint has C=c C0,D=c^beta D0; it is not claimed to solve
the unit-coefficient equation. Exact own-P minimality for the legal
midpoint root, together with D0=2p C0/beta, gives

    P_s+p C0{[(1+c^beta)/2+I/D0]^(1/beta)-(1+c)/2}<=L_r. (3.2)

The complete height component proves, for fixed constants chosen before j,
some theta with1/s0<theta<1 and0<eta<1,

    L_r<=C r I+C[r^(1-theta)+r+K eta^K]Z^2.            (3.3)

The mechanism is quantitative. On the middle mass collar
delta=(c_far/2)eta^K<=v<=C_cut r^theta, both inverse-height slopes lie in
a fixed compact positive interval. Choose the far spatial radius only
after choosing eta so that its potential ceiling b<eta; retaining a
fixed power of the tail produces H_i(b^K)=o(delta). Interaction with one
fixed positive interior mass band then controls int|h1'-h0'|^2 on the
collar. Strictly active threshold patches give the uniform lower bound
even when the full two-ball interaction lacks classical second derivatives
on its diagonal. Hardy bounds h1-h0 by those slopes AND the actual far
primitive |h1(delta)-h0(delta)|<=C delta min(KZ,1). The upper and far
pieces are paid separately in (3.3). No uncontrolled region is removed.

The full nonlinear expression in (3.2) has a fixed positive coefficient
on I. Indeed C(rho_half)<=C0(1+c), so by the original variational bound
x=D(rho_half)/D0<= (1+c)^beta<=3^beta eventually. Since
[(1+c^beta)/2]^(1/beta)>=(1+c)/2, the derivative of x^(1/beta) on this
range and p C0/D0=beta/2 imply

    p C0{[(1+c^beta)/2+I/D0]^(1/beta)-(1+c)/2}
       >=gamma I, gamma=3^(1-beta)/2>0.                (3.4)

Therefore

    P_s+(gamma-Cr)I<=C[r^(1-theta)+r+K eta^K]Z^2.

For late j, gamma-Cr>=gamma/2. Drop the nonnegative interaction term,
divide by Z^2 and pass to the limit. The right side tends to zero and
contradicts (3.1). This excludes every such sequence of actual pairs.
In particular neither I=O(Z^2), KZ small, finite int f^2/a, bounded
I_alpha*f on a moving collar, nor a rate-dependent neighborhood is needed.

## 4. Every bounded finite q interval has a single width

Fix any finite Q>4. Claim: some positive delta_Q<1-alpha/N gives
original translation-only uniqueness for all2-delta_Q<p<2,
qcrit(p)<q<=Q. Suppose otherwise. For each j choose

    2-min(1/j,(1-alpha/N)/2)<p_j<2,
    qcrit(p_j)<q_j<=Q

and two original states not related by translation. GHLM gives existence,
and the all-state symmetry consumer gives two distinct centered radial
representatives. LOW excludes q_j<=2p_j at once, so take q_j>2p_j.
After a subsequence q_j->q0 in[4,Q]. There are exactly two cases.

If alpha+2/(q0-2)>1, then
q0<2+2/(1-alpha). Choose a fixed
max(4,q0)<Q'<2+2/(1-alpha). For late j, q_j<=Q', and the literal
accepted RW theorem at Q' gives uniqueness since p_j->2. This is a
contradiction. It includes q0=4; no singular q0=4 rough argument is used.

If alpha+2/(q0-2)<=1, then q0>=2+2/(1-alpha)>4. The complete new
contradiction of Section3 applies to this subsequence. Its constants may
depend on the fixed limit q0; the sequential contradiction needs no prior
uniformity of those constants over all q0. This is again a contradiction.

Thus the claim holds for each fixed finite Q. Notice that a sequence may
approach the regularity equality from either side: when its LIMIT is the
equality, Section3 applies; the finite-p exponents themselves need not stay
on one side. No q-dependent widths have been infimized, and no strict
regular estimate has been used at equality.

## 5. One width before all finite q and all state choices

Use LA at this fixed N,alpha to obtain its actual positive delta_LA
and finite Q_LA>4. Section4 is valid at this finite Q_LA, regardless
of where Q_LA lies relative to the regular threshold. Let delta_Q_LA
be its positive width. Choose, for example,

    delta=min(delta_Q_LA,delta_LA,(1-alpha/N)/2)>0.

It is strictly less than1-alpha/N and depends only on N,alpha and
the existential constants already supplied for these fixed parameters.
It is chosen BEFORE any p,q or ground-state pair.

For any finite tuple in the declared strip, if q<=Q_LA Section4 applies;
if q>Q_LA the literal LA theorem applies. Their union covers every
q>2Np/(N+alpha). At no point is an unknown overlap with a regular
window assumed. Each case proves equality of the centered original
representatives; undoing their two centers gives ONE translation between
the original pair. No arbitrary amplitude or dilation remains. GHLM
supplies the separately asserted existence at every tuple by Section1.
This is exactly the frozen IC conclusion, subject to completion and
independent review of the entire four-manuscript author proof.

## 6. Scope, failure history and remaining parent boundary

The new mechanism bypasses the old finite-weighted-energy upgrade: strong
L1 pair tightness alone does not imply that upgrade, and it remains unproved
here. Likewise g_j'(F_j(r^theta)) may diverge even where F_j(r^theta)<1;
no bounded scalar-derivative shortcut is used on the moving collar.
Retained interaction, a legal full-support comparison and nonlinear
constraint restoration resolve that particular obstruction instead.

This proves neither arbitrary-stationary uniqueness nor a global p strip
away from2, alpha=0 or1, N=1, p=2 orp>2, nor an original q=infinity
equation. Earlier results at those parameters keep their separate scopes.
The separate p=2 alpha-zero endpoint proof is NOT an IC dependency.
The original full-parameter U-GLOBAL problem and parent TFC project remain
OPEN until their actual uncovered parameters and other endpoint obligations
are settled. No percentage or literature novelty follows from this sector.

The four author manuscripts require one complete fresh nonauthor review;
author checks and source coverage are not substitutes. Publication,
official validation and independent content sealing are separate from
mathematical review and do not increase theorem credit. The current user
authorizes continuous original T0--T2 work; completion of this sector is
not a permission boundary. Stage B remains active, and no Stage C, Lean
verification, scaffold or canonical knowledge reception is performed here.
