> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# One right-of-two width for every admissible finite q

CANDIDATE_COMPLETE_PROOF — complete source-dependent informal macro manuscript,
awaiting independent review of the full synthesis.
项目内部证明稿。
joint-critical and q-four components and this macro's source packet. The
compact-middle component was written by `项目内部记录`.
All three components have actual separate nonauthor mathematical PASS reports;
those reports, their verdicts and post-review identities were read before
this manuscript was written. Their actual scopes are consumed below. This
manuscript is an author synthesis, not an independent reacceptance of its
author's components, and the component reviews do not themselves certify
the complete all-q assertion.

All paths are relative to ``. Put

    RUN = 原记录 R-20260910-tfc-newton-boundary,
    UQ  = RUN/attempts/fractional-p2-right-uniform-q,
    AUD = RUN/audits/fractional-p2-right-uniform-q.

The governing declaration is `UQ/statement-proposed.md`, unchanged SHA256
`573561782FEE48CEFF16F0002F008C72CDF63D75F47F39F9BEC3D23D1ED35C14`.
Its historical proposal wording is preserved. Actual source-semantic
admission and `UQ/entry-consumption.json` authorize the Stage B work and
retain the precise pressure exclusion stated in Section 4 below. They grant
no mathematical or publication credit by themselves.

## 1. The exact theorem

Fix an integer N>=1 and a real

    0<alpha<min(2,N).

There exists one number delta0=delta0(N,alpha)>0 such that for **every finite**
pair of real parameters satisfying

    2<p<2+delta0,             q>2Np/(N+alpha),                 (1.1)

original nonnegative ground states exist, and any two are equal almost
everywhere after one translation. The same delta0 works for all these q
and all states at the fixed N,alpha. No explicit value, and no uniformity
as N or alpha changes, is asserted.

Here the original kernel and functionals are precisely

    I_alpha(x)=Gamma((N-alpha)/2)
         /[pi^(N/2) 2^alpha Gamma(alpha/2)] |x|^(alpha-N),
    D_p(z)=integral_RN (I_alpha*|z|^p)|z|^p,
    C_q(z)=integral_RN |z|^2/2+integral_RN |z|^q/q,
    E_{p,q}(z)=C_q(z)-D_p(z)/(2p),
    P_{p,q}(z)=N C_q(z)-(N+alpha)D_p(z)/(2p).                 (1.2)

An original state is a nonnegative nonzero u in L2(RN) intersect Lq(RN),
satisfying almost everywhere

    u+u^(q-1)=(I_alpha*u^p)u^(p-1),                         (1.3)

belonging to its own P_{p,q}=0, and minimizing E_{p,q} against **all real**
nonzero z in the same L2 intersect Lq space with their own P_{p,q}(z)=0.
In particular, given two such states u,v at the same N,alpha,p,q, the
conclusion is the existence of y in RN with u(x)=v(x-y) almost everywhere.
There is no amplitude or spatial dilation in that equivalence.

No radiality, common mass, prescribed support, regularity, H1 membership,
height or tail bound, stability, selected branch, smallness of a state
difference or closeness to a reference state is a premise. Integrals in
(1.2) are whole-space Lebesgue integrals. Their interaction finiteness is
derived below. The endpoint q=2Np/(N+alpha) and q=infinity are excluded.

## 2. Exact reviewed modules and original-state interfaces

The proof is modular. The three complete component manuscripts are part of
this submission by their exact identities, not merely named design routes.
`proof-inputs-v1.json` binds them, their actual complete reviews, the actual
post-review evidence and the selected old mathematical inputs. It records
before/after byte checks separately from semantic reading and proof claims.

### 2.1. The original class, all-state symmetry and structure

The pinned GHLM version of record is
`原记录 ghlm-jlms-70115.pdf` (and its pinned
text). Definition (1.8) is the full original Pohozaev class in (1.2).
Theorem 1.2 has the exact range

    N>=1, 0<alpha<N, p>(N+alpha)/N, q>2Np/(N+alpha).          (2.1)

It supplies a nonnegative radial nonincreasing sharp-quotient maximizer and
an original ground state. Section 3 below explicitly checks the quotient
to original-ground-state return at every finite pair, so the incorrect
alternative scalar tau exponent in the source proof is not consumed.

The separately reviewed U-SYMMETRY argument and its actual verification
apply to **every** original nonnegative full-real-own-P minimizer. They
give a radial nonincreasing representative after translation. This is a
different assertion from existence of one radial optimizer. With that
centering, GHLM Theorem 1.3 gives individual boundedness, compact ball
support and the stated positive inner trace for p>2. None of its
individual bounds is silently made uniform in parameters here.

The reviewed J-STRICT shell law applies to every such original p>2 state,
and gives the exact inner trace lambda and boundary potential

    lambda^(q-2)=q(p-2)/[2(q-p)],
    (I_alpha*u^p)(R)=lambda^(2-p)+lambda^(q-p).              (2.2)

All denominator conditions hold because the range (1.1) has q>p>2.
This is an existing full-P variational result, not a theorem for arbitrary
stationary jumps. Its historical numerical jump/class-attribution tension
is retained unresolved, as it is in the component reviews. This proof
does not use numerical profiles as evidence or assert that the tension
has been resolved.

### 2.2. Joint-critical component UQ1/UQ2

File `UQ/joint-critical/complete-component.md`, SHA256
`75DC4C997DC8251CD392F047D8F29A33BFB84337B7D464EE20C20667F27C8746`.
Actual nonauthor review: `AUD/joint-critical-review-v1/independent-report.md`,
SHA256 `805CC6F1BB13020A5CE18EEC3E85799D09CB4C7B40BB8A311CAF66054CF186C2`;
its `verification.json` says PASS and its `input-readback-after.json`
records 32 selected identities unchanged.

For every fixed N>=1 and 0<alpha<min(2,N), if

    p_j>2, p_j->2,
    d_j=q_j-2Np_j/(N+alpha)>0, d_j->0,                    (2.3)

with no relation between the two rates, arbitrary same-parameter original
pairs are eventually equal modulo translations. Equivalently there is a
positive joint-corner width for p-2 and the positive moving critical gap.
The component also proves its full original-state profile/tail statements;
the present synthesis only needs its pair conclusion, at the exact class
(1.2)-(1.3).

The new joint constants are actually proved there: full-real-own-P sharp
quotient control, peak divergence and strong fixed-density HLS norm,
d_j log M_j->0, the actual-boundary support bound and d_j log S_j->0,
uniform sharp tails, common positive mu_j/d_j limit, exact support
alignment, and cancellation by the original square norm. The final all-N
spherical kernel is applied in its actual weighted space, with the N=1
circle convention. This is not the old fixed-p near-critical width
relabeled as uniform. No bound on d_j|log lambda_j| is assumed.

### 2.3. Joint compact-middle component UQ3

File `UQ/compact-middle/complete-component.md`, SHA256
`5A4396EFFF5DB786663ECD81F0CE7DA656F68A6F412F5ACC52F6B9BED563F545`.
Actual nonauthor review: `AUD/compact-middle-review-v1/independent-report.md`,
SHA256 `4D320F60CD23EEE91F82315178A02D1A3B1421EC783899012B5001F067AD7502`;
its `verification.json` says PASS and its `after-receipt.json` records
18 selected identities unchanged.

For every fixed N>=1, 0<alpha<min(2,N), and

    4N/(N+alpha)<q0<4,                                   (2.4)

if p_j>2 tends to 2 and q_j tends to q0, arbitrary same-parameter original
pairs are eventually equal modulo translations. The equivalent common
parameter neighborhood has widths depending on N,alpha,q0. Those widths
are not asserted uniform as q0 tends to either endpoint.

The component pays the two moving norms, limiting-maximizer full-original
converse, exact physical rescaling, common support and height, and entry
of every original state into one state-map neighborhood. For N=1 its
bounded even Jacobi kernel is proved by the compact-source center transform
and moment determination, not the vanished N-1 Hamiltonian damping term.
The prior nonlinear N=1 base uniqueness is consumed at its actual repaired
scope. The new Jacobi proof and the original bordered-radius inverse are
part of this reviewed module. No physical L2 or global C1 Jacobi assumption
is added, and no published N>=2 result is widened to N=1 by assertion.

### 2.4. Joint two-sided q-four component UQ4

File `UQ/q4-corner/complete-component.md`, SHA256
`4BD29C7789FB5A7AC3465AC354A4919144F7909EFD2205B98390F91A1E4709F1`.
Actual nonauthor review: `AUD/q4-corner-review-v1/independent-report.md`,
SHA256 `E634ED7CA42F83F41BA43DEA658EFD58CCBCE20CF32B4DD3C9F84B40ACD68C91`;
its `verification.json` says PASS. Its actual post and final receipts
record 30 selected identities unchanged.

For every fixed N>=3 and 0<alpha<2 there is h>0 such that original
same-parameter pairs are equal modulo translations whenever

    p=2+delta, delta>0, q=4+e,
    delta+|e|<h, e<2delta.                              (2.5)

The negative e rate is independent of delta. This exact restriction is
the one produced by q<2p below. The proof uses the already reviewed q=4
indicator Hamiltonian kernel and actual bordered inverse, while proving
the new two-moving-norm compactness and every-state entry. Its extension
has only bounded edge derivative on the lower side: the edge derivative
can tend to zero, and no upper-side limit 2 is imported. The integrated
operator derivative retains both its threshold-tube term and the
sqrt(delta+|e|) bulk error. No C1 neighborhood of the limiting
positive-part scalar map is assumed.

All three component reviews are actual separate nonauthor informal checks
using the same model family. No different-model or formal verification is
claimed. Frozen author headers saying review pending remain historical;
the actual immutable review artifacts above supply their present modular
acceptance. Their conclusions concern arbitrary original states and return
the same fixed coefficients with translation as the only equivalence.

## 3. Existence at every finite admissible pair, in the full original class

We verify this globally in q, independently of any local uniqueness map.
Since alpha<N, every p>2 satisfies p>(N+alpha)/N. Thus every finite pair
in (1.1) satisfies (2.1). Put s=2N/(N+alpha) and S=(N+alpha)/N. For any
such pair,

    2<ps<q,
    a=[qS-2p]/(q-2)>0,
    b=[2p-2S]/(q-2)>0,
    a+b=S,                    2a+qb=2p.                (3.1)

HLS and interpolation give for every real z in L2 intersect Lq

    D_p(z)<=C_H A(z)^a B(z)^b,
    A(z)=integral |z|^2, B(z)=integral |z|^q.            (3.2)

This pays the finiteness in (1.2) throughout the asserted class. A nonzero
z has strictly positive finite interaction. Denote the positive finite
sharp quotient constant by Q. The source theorem supplies an optimizer;
absolute value and the two positive scaling invariances normalize it to
a nonnegative w with A(w)=B(w)=1 and D_p(w)=Q. Nothing here requires
constants uniform as q tends to infinity or to its lower bound.

For completeness the exact original return is as follows. First variation
of the quotient gives almost everywhere

    2p(I_alpha*w^p)w^(p-1)=Q(2a w+qb w^(q-1)).          (3.3)

This differentiation is legitimate in L2 intersect Lq: interpolation embeds
it in L^{ps}; the power map into L^s is differentiable for p>1; the HLS
bilinear form is bounded. Compact bounded test directions identify the
locally integrable equation, and all terms are zero on {w=0}. Set

    c^(q-2)=qb/(2a),
    L^alpha=p/[aQ c^(2p-2)],
    u(x)=c w(x/L).                                      (3.4)

All constants are finite and positive at each admitted finite pair.
Since `I_alpha*u^p(x)=c^p L^alpha(I_alpha*w^p)(x/L)`, substitution in
(3.3) gives precisely (1.3). Moreover

    B(u)/A(u)=qb/(2a),
    D_p(u)=(p/a)A(u)=A(u)+B(u),
    C_q(u)=S A(u)/(2a),                                (3.5)

so P_{p,q}(u)=0. The first equation in (3.5) uses A(w)=B(w)=1; the
second follows either by scaling D_p(w)=Q and (3.4), or by integrating
the unit equation. All quantities are finite by (3.2).

To check full original minimality rather than stationarity alone, take
any real nonzero z in the original space. Spatial rescaling z_t(x)=z(x/t)
gives its unique restoring scale and energy

    t^alpha=2pN C_q(z)/[(N+alpha)D_p(z)],
    E(z_t)=K_p C_q(z)^((N+alpha)/alpha)D_p(z)^(-N/alpha),
    K_p=alpha/(N+alpha)[2pN/(N+alpha)]^(N/alpha).         (3.6)

With chi=A(z)/(2C_q(z)) in (0,1), the sharp quotient gives

    D_p(z)/C_q(z)^S <= Q (2chi)^a [q(1-chi)]^b.         (3.7)

The right side has its global maximum at chi=a/S, as follows by
differentiating a log chi+b log(1-chi), whose second derivative is
strictly negative. The u in (3.4) attains this scalar maximum and the
sharp quotient simultaneously. Formula (3.6) is strictly decreasing in
D_p/C_q^S. Therefore E(u)<=E(z_t) for every real z, and in particular
E(u)<=E(z) for every real nonzero z with its own P(z)=0 (then t=1).
This proves exactly original existence. It imposes no radial restriction
on competitors, and no extra norm, boundary or regularity condition.

The same scaling calculation explains why the component quotient
arguments refer to the correct all-state class: if an original state
were not a quotient maximizer, match A and B of a better competitor to
the state's by the two positive scales and apply (3.6) at fixed C_q to
lower its energy. Nehari and P force the ratios and scales (3.4)-(3.5)
for every normalized original state. Thus the modules' normalization and
physical return do not change the theorem's equivalence relation.

No incorrect printed alternative tau exponent is a premise of (3.4) or
(3.6). These formulas are derived directly and valid for every current
finite pair. This source-dependent existence step requires no new
uniform-in-q existence estimate, and is not construction at an excluded
endpoint.

## 4. Two old global sectors, with the exact pressure restriction

We consume two additional already independently reviewed original-state
uniqueness theorems, not their conditional preparatory versions.

**Height sector H.** The exact proof
`RUN/attempts/fractional-height-jump/uniqueness-proof.md`, with the required
N=2 lens component and actual `RUN/audits/fractional-height-jump/proof-review.json`
PASS, states original translation-only uniqueness for

    every N>=1, 0<alpha<min(2,N), p>2, q>=2p.             (4.1)

Both q=2p and all larger finite q are included. It is an actual theorem
for every such parameter, so its use here needs no lower bound on a
pointwise neighborhood width. It supplies uniqueness, not existence;
Section 3 supplies the latter. The author of this synthesis contributed
the old N=2 lens calculation; its use here is through its actual separate
nonauthor proof review, not self-certification.

**Pressure sector P12.** The exact proof
`RUN/attempts/fractional-pressure-transport/n12-uniqueness-proof.md` and
actual `RUN/audits/fractional-pressure-transport/n12-proof-review.json`
PASS state original translation-only uniqueness for

    N in {1,2}, 0<alpha<N, p>2,
    p(2-alpha/N)<=q<=2p.                                (4.2)

Both endpoints are included with no dilation exception. No theorem in
N>=3, below its lower threshold, or above 2p is inferred from this source.
Its common density mass is derived in its complete original consumer,
not added as a premise here. Again existence is separate.

The source-semantic admission expressly excludes **pressure alone on a
fixed two-sided q=4 neighborhood**. We preserve that exclusion. First
remove all possible bad parameters with q>=2p by (4.1). Only after
q<2p is known will (4.2) be used, in N=1,2, and with its lower bound
verified by an actual strict limit. This combined use of H and P12 does
not assert the excluded pressure-only neighborhood. No width from the
old q-left, fixed-q, near-Newton or fixed-p near-critical theorems is
needed anywhere in the synthesis.

## 5. The exhaustive bad-sequence reduction

Fix N,alpha as in Section 1, and put

    r(p)=2Np/(N+alpha),      r0=r(2)=4N/(N+alpha).       (5.1)

Since 0<alpha<N, we have 2<r0<4. Section 3 proves original existence at
every p>2 and finite q>r(p); hence failure of the theorem cannot be a
failure of existence. Suppose, for contradiction, that no positive
delta0 in Section 1 works for uniqueness. Then for every integer j>=1
one can choose finite parameters and a pair of original states such that

    2<p_j<2+1/j,
    q_j>r(p_j),
    u_j and v_j are not translates almost everywhere.  (5.2)

The pair is selected at the **same** N,alpha,p_j,q_j. No estimate or norm
of that pair enters the selection of the shrinking p interval. By the
all-state symmetry theorem the states may be centered; their centered
representatives are unequal, since equality after these translations
would contradict (5.2).

If q_j>=2p_j at even one such index, H would already contradict the
choice at that index. Thus every bad pair in (5.2) necessarily satisfies

    r(p_j)<q_j<2p_j.                                    (5.3)

In particular q_j is bounded. Passing to a subsequence, Bolzano-Weierstrass
gives q_j->q0. As p_j->2, the two bounds in (5.3) imply

    r0<=q0<=4.                                         (5.4)

The endpoints cannot be discarded by original strict admissibility:
strict inequalities for each j permit equality in the limit. They are
handled next by the genuinely joint reviewed components. Conversely,
(5.3) removes escape to q=infinity without any limiting equation there.
This is compactness of a hypothetical bad parameter sequence, not an
assumption that arbitrary original profiles share one parameter-uniform
function-space bound.

## 6. Every possible limit contradicts the chosen original pair

### 6.1. The moving critical endpoint: q0=r0

Here set d_j=q_j-r(p_j). From original admissibility d_j>0, and from
q_j->r0 and r(p_j)->r0 we have d_j->0. Also p_j-2->0+. Thus (2.3)
holds exactly, with no comparison required between the two rates.
The UQ1/UQ2 component applies to these arbitrary original same-parameter
pairs in every allowed N, including N=1. They are eventually translates,
contradicting (5.2). In particular a fixed-p near-critical width has not
been substituted for the moving critical-gap conclusion.

### 6.2. A strict interior limit: r0<q0<4

The fixed q0 satisfies precisely (2.4), while p_j->2+ and q_j->q0.
Apply the UQ3 component at this single q0 to the original pairs. Its
actual joint all-state entry and common state-map neighborhood force
eventual translation equality, again contradicting (5.2). The N=1
case is included by its reviewed even-kernel completion. No infimum
of q0-dependent widths, nor uniformity of those widths at an endpoint,
is asserted or needed: after subselection this is one fixed interior
limit and one applicable component.

### 6.3. The upper limit q0=4 in N>=3

Put delta_j=p_j-2 and e_j=q_j-4. Then delta_j>0, delta_j->0, e_j->0,
and the already proved q_j<2p_j is exactly e_j<2delta_j. Hence
delta_j+|e_j|->0, with the precise two-sided rate conditions of (2.5).
The UQ4 component gives eventual translation equality. This contradicts
(5.2), including when q approaches 4 from below at an independent rate.
The upper-strip edge-derivative asymptotic and a scalar C1 limit at q=4
are not premises of this invocation.

### 6.4. The upper limit q0=4 in N=1 or N=2

For these fixed dimensions alpha<N. Directly from p_j->2 and q_j->4,

    q_j-p_j(2-alpha/N) -> 4-2(2-alpha/N)
                            =2alpha/N>0.               (6.1)

Thus for all sufficiently large j, the pressure **lower** bound holds
strictly: q_j>p_j(2-alpha/N). The pressure **upper** bound is supplied
separately by (5.3), namely q_j<2p_j. All other hypotheses of (4.2)
are already satisfied, so P12 gives translation equality at each such
index, contradicting (5.2).

This is only the residual q<2p sequence near its upper limit. It neither
uses P12 in a higher dimension nor says that P12 alone covers a fixed
two-sided neighborhood of q=4. The positive margin (6.1) depends on
the fixed alpha/N; no uniformity as alpha tends to zero is claimed.

These alternatives exhaust the closed interval (5.4) and every integer
N>=1. Each conclusion is the physical original-state equivalence,
so different auxiliary normalizations in the components cause no
identification problem. The proof never compares states at different
parameter pairs.

## 7. One width, all finite q, and the precise conclusion

Every possible subsequential limit of (5.2) contradicts its defining
nontranslation property. Therefore (5.2) cannot be chosen for every j.
Equivalently, some positive p-width has **no** bad finite admissible
q and original pair. Shrinking it if desired gives delta0(N,alpha)>0
such that uniqueness holds at every pair in (1.1). Combined with the
separately proved original existence in Section 3, this proves the exact
theorem in Section 1 at the source-dependent informal author level.

This quantifier argument produces one width before any q or ground state
is selected. It takes no infimum of a family of unrelated positive
fixed-q widths. It also requires no quantitative finite-cover estimate
and no uniform tail theorem over the entire unbounded q axis. Large
finite q were removed by a theorem valid on the whole sector (4.1),
and the remaining hypothetical failures were ruled out at every possible
limit, including both endpoints. No existence or uniqueness at either
excluded endpoint is inferred.

Translations used for centering can now be undone. Each invoked module
or old theorem equates the same-parameter centered original roots at
their actual coefficients and physical scales. Thus the final equality
is exactly u(x)=v(x-y) almost everywhere for one y. Temporary norm,
peak and support normalizations create no additional equivalence and
no restriction on the original full-real-own-P comparison class.

## 8. Actual review consumption and author boundary

The three complete new modules and all three **actual full** independent
reports were read for this synthesis; the compact-middle manuscript was
read in full, while the other two manuscripts were authored here earlier.
Their actual verification files have PASS with no critical errors,
mathematical gaps or required revisions. The selected component receipts
cover 32 critical, 18 middle and 30 q-four input entries respectively;
those groups were freshly rehashed before this manuscript's authoring.
The final input map also checks all selected inputs after authoring.
These counts are literal file checks, not a claim to have rebuilt every
transitive mathematical source or to have re-run any validator.

The old height and pressure statements, their exact original consumers
and actual review scopes were checked for (4.1)-(4.2). Their proof files'
historical pending headers remain unchanged; their separate actual
reviews provide the acceptance being consumed. GHLM's exact theorem
parameters, definition and kernel match Section 3; the full-P scale
algebra is supplied here. The old source corrections and the unresolved
numerical attribution tension remain disclosed.

All new logical transitions in this manuscript are Sections 3-7 and
their exact component/source scope checks. The frozen component proofs,
reviews, statements and source packets have not been modified. No live
index, current.json, working pointer or prospective publication result
is bound as a mathematical premise. The immutable resumption and actual
admission are authority/context, not proof.

The author identifies no remaining mathematical gap in this complete
macro manuscript. It still requires a separate complete independent
review of the synthesis and its selected dependencies. It is not a
self-issued whole-macro PASS, a different-model check, a formal proof,
a novelty claim, a complete solution of the original full-parameter
parent, a canonical or knowledge reception, or a publication outcome.
No new source search, numerical/CAS experiment, source-coverage run,
official validator, Stage C, Lean or scaffold was performed. The wider
original parameter problem remains OPEN, and the user's ongoing research
grant still stops before Stage C rather than at this internal manuscript.
