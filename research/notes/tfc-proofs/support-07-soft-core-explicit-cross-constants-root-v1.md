> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Explicit full-field core/cross constants for the finite-q block criterion

2026-09-27 UTC. Author `项目内部记录`. **AUTHOR RESULT; FRESH NONAUTHOR REVIEW
REQUIRED.** Original Gamma-normalized `(N,alpha,p)=(3,1,3/2)`, supplied
centered nonnegative full-real `L2 intersect Lq` own-P minima, `q>=12`.
This gives coarse explicit upper bounds for the three constants in the
already reviewed block criterion. The strict exterior row remains a
SEPARATE premise. No new uniqueness range, existence, producer, Lean,
scaffold or canonical/Blueprint action is claimed.

## Reuse fingerprint and bounded consumer

The read prior proof is
`soft-core-block-criterion-and-uniform-regularity-root-v1.md`, SHA256
`9BB5DCDD87797E21FF2B6D1EAD4BCB7DC961A911CB8DDE883AA01C91EFE97F88`,
with actual independent review
`reviews/soft-core-block-criterion-and-regularity-nonauthor-solmax-v1.md`,
SHA256 `4E7D55374B3B35307492322DF25A886A1A52CAA155CB428B37AC2F53F512C116`.
It proves uniform regularity and finiteness of three kernel suprema, but
explicitly does not evaluate an effective bound on them. The new
frozen-chain design `finite-q-frozen-701-perturbation-first-input-check-solmax-v1.md`,
SHA256 `CFEDB5BBD5FBF8E892CD2C46CCF1FDA4842796C6E635A83A4E1221EACD6C7DB1`,
identifies that debt separately from the still-missing exterior row.
Focused searches for the constants and proposed common majorant in the
current owned cap/mass notes returned the prior criterion, its review,
and that design, not an already evaluated replacement. This is a
bounded inspected-path reuse check, not a novelty claim.

Changed input: dominate all three weighted source rows by ONE explicit
radial function that vanishes at the contact sphere and has a complete
sixth-power tail. A three-dimensional difference-of-kernels estimate
then pays the contact division directly, without differentiating an
arbitrary signed datum. The nearest invalid shortcut is to bound the
two kernels separately at contact; that loses their cancellation and
diverges after division by the contact weight. Cheapest falsifier:
failure of the weighted local absolute-kernel integral to be `O(|t-1|)`.
Classification `ADAPT_DELTA / EXPLICIT_CONSTANT_CONSUMER`. No numerical
matrix row or new sharp estimate is attempted. This record exposes the
new constant calculation for independent review; it does not relabel
the prior finiteness proof as a new result.

## Common source envelope and actual profile bounds

Reuse the reviewed fixed constants `M>=1,H,T,X=R_hi/pi` such that every
actual normalized profile has

    0<=h<=M, h(1)=1, Lip(h)<=H, h(t)<=T/t^2 for t>=2,
    0<x=R/pi<=X.

Let `w_C(t)=1-t` for `t<1`, `w_E(t)=(t-1)/t^3` for `t>1`,
`L_h(t,s)=k_t(s)-h(t)k_1(s)`, and define

    psi(s)=|s-1| for 0<=s<=2,
    psi(s)=s^(-6) for s>2.

The value at two is irrelevant. For the radial spatial source
`psi_tilde(y)=psi(|y|)`,

    ||psi_tilde||_infinity<=1,
    ||psi_tilde||_1=4pi(1/12+17/12+1/24)=37pi/6=:N,
    psi(|y|)<=||y|-1|<=|y-e|, |e|=1.                     (1)

The last inequality holds also for `|y|>2` because `psi<=1<|y|-1`.
The original normalized spatial kernel is
`Kf=pi I_1*f=(2pi)^(-1) int |x-y|^(-2)f(y)dy`.
The previously reviewed bounded/L1 split therefore gives

    Kpsi<=U:=2+N/(2pi)=61/12.                            (2)

The same reviewed complete three-region tail bound, with tail constant
one, gives for all `t>=2`

    Kpsi(t)<=C_tail/t^2,
    C_tail=16U+2N/pi+385=1436/3.                         (3)

For `2<=t<=4` this follows from (2); for `t>=4` it keeps the entire
inner mass, moving-diagonal region and exterior source tail. The
jump at `s=2` causes no problem for these bounded/L1 integral estimates.

## Explicit contact cancellation without derivative regularity of a datum

Put `e=(1,0,0)`, `x=t e`, and `d=|t-1|<=1/4`. Angular integration and
the triangle inequality bound the radial absolute-kernel difference by

    int_0^infinity |k_t(s)-k_1(s)| psi(s) ds
    <= (1/(2pi)) int_R3
       ||x-y|^(-2)-|e-y|^(-2)| psi(|y|)dy.               (4)

Write `z=e-y`. On `|z|<=2d`, (1) bounds the source by `|z|`.
The kernel centered at `e` costs at most `4d^2`. For the kernel centered
at `x`, set `p=z+(t-1)e`; then `|p|<=3d` and `|z|<=|p|+d`.
Its cost is at most

    (1/(2pi)) int_(|p|<=3d) (|p|^(-1)+d|p|^(-2))dp
    =15d^2.

Thus this whole local region costs at most `19d^2<=19d/4`.
For `|z|>2d`, the segment between the two centers stays at distance
at least `|z|/2` from `y`, and the gradient magnitude of
`(2pi)^(-1)|z|^(-2)` is `(pi |z|^3)^(-1)`. The mean-value bound is
`8d/(pi |z|^3)`. On `2d<|z|<1`, using `psi<=|z|` costs at most
`32d int_(2d)^1 dr<=32d`. On `|z|>=1`, its entire L1 mass costs at
most `(8N/pi)d=(148/3)d`. Consequently

    int |k_t-k_1| psi <=C_diff d,
    C_diff=19/4+32+148/3=1033/12.                       (5)

This proof uses no Lipschitz property of an arbitrary source datum and
does not differentiate through the radial moving logarithm. The
contact-zero envelope, full angular triangle inequality and complete
tail supply the required cancellation. The limit at `d=0` is zero.
Since `|1-h(t)|<=Hd`, (2) and (5) imply

    int |L_h(t,s)| psi(s)ds <=(C_diff+HU)d.              (6)

## All field ranges and explicit block constants

Define the explicit finite common bound

    B0=max(32U(1+M),
           2(C_diff+HU),
           2(C_tail+TU)).                              (7)

For core fields `0<=t<=3/4`, use (2), `h<=M`, and `w_C>=1/4`.
For `3/4<t<1`, use (6) and `w_C=d`.
For exterior fields `1<t<5/4`, use (6) and `t^3<2`, so
`d/w_E=t^3<2`. For `5/4<=t<=2`, use (2) and
`w_E=(t-1)/t^3>=1/32`. For `t>=2`, (2)-(3) and the actual
quadratic profile tail give

    int |L_h|psi <=(C_tail+TU)t^(-2),
    w_E>=(2t^2)^(-1).

Thus (7) bounds the kernel row with envelope `psi`, divided by the
appropriate core or exterior weight, at EVERY field point. No gap at
zero, either side of contact, or infinity is left.

The reviewed block's core source weight satisfies
`w_C(s)1_(s<1)<=psi(s)`. Its exterior source weight, with old
`b(s)=M` on `1<s<=2` and `b(s)=T/s^2` for `s>2`, satisfies

    3b(s)^2 w_E(s) <=B_ext psi(s),
    B_ext=3 max(M^2,T^2).                               (8)

Equations (7)-(8), and `x<=X`, now give explicit replacements for
the three separately defined suprema:

    C_CC <= A0:=X B0,
    C_EC <= A0,
    C_CE <= B_ext A0.                                  (9)

These are deliberately coarse analytic expressions; they are not
sharp numerical operator norms and no finite-q exterior row is claimed.

## Conditional feedback threshold

Suppose a SEPARATELY PROVED complete actual finite-q exterior row is
uniformly bounded by a fixed `r<1` in a q range. The already reviewed
block criterion and (9) then suffice whenever

    (12/log(2q-3)) K(r)<1,
    K(r)=A0+B_ext A0^2/(1-r).                           (10)

For example the explicit (unevaluated) sufficient threshold

    Q_core(r)=max(12, ceil((3+exp(24K(r)))/2))            (11)

pays the left side of (10) by at most `1/2` for every real `q>=Q_core`.
The exponential is a finite expression, not a machine computation.
Equality of both normalized profiles then fixes the SAME full contact
denominator and physical radius, as in the prior reviewed block proof;
only translation is the original equivalence. This implication still
requires its actual exterior premise. In particular, taking the cap-only
`r=1589/1600` here without a finite-q row proof is forbidden.

Prediction -> evidence -> judgment -> next consumer: an explicit
contact-zero radial majorant should bound the previously finite-only
core/cross constants -> (4)-(9) retain cancellation and the complete
tail with explicit constants -> author-side conditional feedback bound,
pending fresh independent review -> combine only with a separately
proved actual exterior row. This does not certify the initial source
boxes, the four updates, the endpoint rows, or all-parameter uniqueness.
Parent OPEN / Stage B / formalization NOT_STARTED.
