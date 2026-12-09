> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Original one-dimensional Thomas--Fermi--Choquard uniqueness at all admissible q
项目内部证明稿。
Status: COMPLETE SOURCE-DEPENDENT AUTHOR COMPOSITE; final independent
proof/source/fidelity review pending. This is a scoped part of the
unchanged original parent, not its complete solution or a novelty claim.
Actual scoped admission is audits/one-dimensional-weighted-nodal/admission.json,
SHA256 06b3d2c2eb3a086b42dec1d7b87e851f63b02f3596581354ab4a40327a03563d.

## 1. Precise statement

For N=1, 0<alpha<1, 1+alpha<p<2 and every q>2p/(1+alpha), any two
original nonnegative ground states agree a.e. after a translation.
The equation, Gamma kernel, unit coefficients and the complete real
L2-intersect-Lq P-constrained minimizing predicate are exactly those
in statement.md, SHA256
0ec8a2f5850c880d7092409e8d7483476b43fe1ed71a89c798ff96605d99085e.
In particular the minimum is over ALL nonzero real competitors with
their own P=0. It is not restricted to even functions, stationary
points, a prescribed mass or an H1 domain. No additional original
profile, tail, index, existence or physical-potential L2 hypothesis
is assumed. Only translations occur in the final equivalence.

For the INTERNAL S_q defined in that same statement, at most one
centered member exists and its weighted unit kernel has no even
vector. This is a stronger comparison class of stationary profiles,
not a new definition of original ground state. Its full-space index
and individual tails are separately derived for every original state.
The full kernel need not vanish: odd translation is always present.

## 2. Completed author components and literal interfaces

PROFILE is profile-continuation-and-original-consumer.md, SHA256
84cccc9e36e0ed653b40d9c3d366726efa03ae599b6f287a4ce150562a6ff4d5.
It is a complete proof conditional on the following precise NODAL
interface: if N=1, 0<alpha<1 and W>0 is continuous bounded even with
W<=C<x>^-d, d>2alpha, and its FULL real L2 sandwich has exactly one
eigenvalue above one, then each even unit eigenvector has at most
one sign crossing on x>0. Its physical field need not be in L2.
No downstream uniqueness is inferred from that condition alone.

NODAL is weighted-nodal-proof.md, SHA256
7dd25525084a23e901022442e69e55a898ba5d6381f4d0856fbdad1b1df4824c.
It proves exactly that conditional sign interface, and the full
homogeneous weighted spectral, regularity and extension results
needed to justify it. It assumes no nonlinear equation, original
minimum, W monotonicity or original-state hypothesis. Its input
manifest is weighted-nodal-inputs.json, SHA256
812192767516b54651c6fde3f7db2aa8b0b7599be149c4851ca5c7a1a48ac5c7.

The root has read BOTH complete delivered components. The exact
NODAL theorem meets every assumption of PROFILE Section 5. In
PROFILE Sections 2--4, the internal profile gives continuous
positive bounded even W=F_q'(V), and the strict original p bound
gives d=(p/(2-p)-1)(1-alpha)>2alpha. Its full sandwich is precisely
the same bounded extension of the same integral kernel. NODAL's
spectral identification sends a unit T-vector psi to the actual
homogeneous field z=psi/sqrt(W). It preserves evenness and signs;
at a unit eigenvalue lambda=1. Because exactly one full eigenvalue
exceeds one, this is the SECOND generalized eigenvalue, including
all vectors in a possibly multiple eigenspace. Thus there is no
even-index substitution or unweighted-L2/below-essential import.

This supplies PROFILE's only pending theorem dependency. The two
components together therefore constitute the following complete
AUTHOR argument, still requiring the independent composite audit.

## 3. Why the sign interface and all-state consumer are valid here

NODAL proves compactness of J:dotH^(alpha/2)->L2(Wdx), with the
full sandwich and reciprocal generalized spectrum. Eigenfields
are bounded continuous through a strict-range fractional-integration
bootstrap, without assigning them unweighted L2. Their homogeneous
Poisson extensions have energy with the exact c_a coefficient.

The weighted nodal pieces are LEGAL homogeneous-energy functions:
the proof supplies interior truncations, the radial weighted Hardy
bound, infinity cutoffs, even reflection across y=0, a direct
special-weight mollifier estimate and the actual trace identity.
Separate component selftests prove positive weighted trace norm
for every nonzero piece and the correct squared-coefficient
energy identity. Generalized minmax equality and ordinary smooth
strip UCP give at most two extension components for EVERY vector
at the second eigenvalue. The planar two-arc argument then gives
the even one-crossing pattern. This is an authored weighted proof,
not direct reuse of Frank--Lenzmann's unweighted nodal theorem.

PROFILE independently derives strict profile decrease using a
bad-set secant bounded by sup F_q' on the actual small-value
interval. This replaces the old false large-q use of F_q''>0.
It supplies ordinary derivatives and weighted dilation curves.
The two true L2 moments against F_q(V)/sqrt(W) and sqrt(W)V
annihilate every unit vector. Their ratio VF_q'(V)/F_q(V) is
strictly increasing in radius, since q>2 and the profile strictly
decreases. The one-crossing pattern therefore contradicts both
moments. Every internal member has zero EVEN unit kernel.

Every original centered ground state enters this INTERNAL class.
The previously independently reviewed all-large-q profile consumer
supplies its actual symmetry, full support, boundedness and tails
without spectral credit. PROFILE then uses arbitrary real compact
density variations, exact original-P spatial restoration and full
dense closure to prove at most one FULL eigenvalue above one.
The actual odd translation eigenvector and strict positive kernel
give at least one. Neither a radial index nor the old omega sign
at q<=2p is silently extended. This proves exactly the required
original-state inclusion at every finite q>2p.

## 4. Global uniqueness is more than local nondegeneracy

Fix alpha,p and ANY finite Q>=2p. PROFILE proves uniform estimates
for ALL positive even fast-tail integral profiles on [2p,Q], not
just a minimizing family. In a putative peak blowup, the normalized
nonlinearity has exponent beta=p/(q-p)<=1. Its exact center Riesz
moment gives local compactness before a mass bound. The limit is
nonzero, bounded, and satisfies v>=I_alpha(v^beta)>=I_alpha v.
Finite annulus iteration contradicts this, yielding a common peak
bound. The actual stationary scalar Pohozaev identity then gives
uniform norms and nonvanishing; a finite strict-loss kernel
iteration gives common fast tails. These estimates imply strong
weighted profile and FULL operator-norm convergence.

The limiting class is preserved without assuming a spectral gap:
the full upper count survives in norm, and the limit's actual
translation/positive-kernel argument retains an eigenvalue above
one. The just-proved even kernel theorem is then available. Even
weighted Fredholm inverses give local solution graphs. Such graphs
remain positive fast-tail profiles directly from their positive-part
integral equation. Their even spectral gaps persist, while the
odd half-line positive-kernel theorem keeps the odd top eigenvalue
equal to one and simple. This proves FULL index preservation even
though a full spectral gap at one would be false.

At q=2p the new full-index class lies in the OLD exact radial-index
class: the positive simple full top vector is even and the even
count is one. The actual old complete-class uniqueness theorem,
with audits/zero-mass-all-index/verification.json SHA256
ea0e2a570f804ff9b29e43a6fa50590558264e4cd1cd23afe2f098458729b33b,
supplies at most one member of this SAME class at the anchor.
The old theorem is not imported at q>2p or restricted to minimizers.

Starting from any two S_q states at any finite q>2p, lift them along
the compact segment down to 2p. The proved ALL-class compactness
and local inverses prevent a finite endpoint of either lift. At
the anchor their states agree, so ONE common inverse neighborhood
identifies their two lifts. The open-and-closed coincidence argument
then identifies them back at the original parameter. No existence
at the anchor is assumed: either actual starting state supplies its
own complete lift. Energy crossings are not excluded by assumption;
the argument follows the whole specified stationary class.

Thus S_q has at most one member for every q>2p, and the old exact
class result supplies qcrit<q<=2p as well. The fixed original inverse
f_q identifies the two centered u representatives, and undoing only
their symmetry translations proves Section 1. The old original
theorem already supplies the lower-q public range. This completes
the scoped AUTHOR proof and both internal goals.

## 5. Source and evidence limits

The only new nontrivial source imports are Frank--Lenzmann's exact
HOMOGENEOUS extension/trace propositions and ordinary interior
Aronszajn UCP. NODAL explicitly repairs two source display typos
using a gamma-integral computation, preserving the normal derivative
sign and energy constant. Its nodal-cut, generalized minmax and
weighted spectrum proof is written out; HJM, Fall--Weth and the
Steklov lineage are guidance/exclusions, not imported conclusions.
The UCP consumer pays smooth-strip hypotheses; its full Carleman
proof is not newly rederived and degraded scan formulas are disclosed.
Standard analytic foundations and old exact reviewed source consumers
remain declared. No complete transitive bibliography reread is claimed.

The conditional PROFILE audit is separately frozen at
audits/one-dimensional-weighted-nodal/profile-component-review.json,
SHA256 596ec9d9ea64efd1cab787727fdd79f1186e27b41150ad84d313833880564cbc.
It is genuine conditional component evidence, not final acceptance of
the formerly unread NODAL proof or this composite. The final reviewer
must examine the actual new NODAL proof, its primary-source consumer,
the complete bound old inputs, and this hypothesis matching. Source
coverage and semantic admission are not mathematical acceptance.

No numerical experiment substitutes for these analytic arguments.
No Lean, scaffold, formal verification, canonical knowledge reception,
new existence, novelty, or whole-original-parent completion is claimed.
The parent's N>=2 large-q and p>2 lower-q sectors remain separate.
The continuous user authorization remains active through the full
mathematical objective and independent review, then stops BEFORE ANY
Lean for the requested model switch. A scoped completion is not that
whole-problem stopping boundary.
