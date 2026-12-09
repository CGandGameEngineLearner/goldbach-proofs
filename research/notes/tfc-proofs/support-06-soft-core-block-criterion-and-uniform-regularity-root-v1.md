> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Finite-q soft core: a complete two-block criterion

2026-09-27 UTC. Author `项目内部记录`. AUTHOR PROOF, independent review pending.
This is an internal helper for the original Gamma-Riesz anchor
`(N,alpha,p)=(3,1,3/2)`, finite `q>=12`, and supplied nonnegative centered
full-real own-P ground minima. It gives uniform regularity and a conditional
pair criterion, not a proved finite-q contraction, a new uniqueness sector,
a numerical Q, canonical/Blueprint credit or Lean evidence.

## Preflight and exact input boundary

The pre-derivation fingerprint is
`soft-core-block-norm-reuse-preflight-root-v1.md`, SHA256
`7E69CC722537A3488228234018F9ACE0719A31F412B2D2CFCC48DAC68BA4D46B`.
The changed input is the paid small one-sided coefficient on the entire
level-one core. Scaling the core component avoids demanding that its
exterior forcing norm be less than one by itself. This does not repeat
the q4 Abel triangle implementation or its common-A Markov estimate.

Use the reviewed soft-core equations v1 plus v2, and their independent
review `reviews/finite-q-soft-core-perturbation-nonauthor-pair-v1.md`
(SHA256 `DF6B5A62302E40D8926D634253E226998BA45024FBBD4F4CFC5DDE0F7A5C48E6`).
Use the coarse all-ground band (A)--(K), with independent review
`reviews/finite-q-all-ground-band-nonauthor-solmax-v1.md` (SHA256
`48C2382C0C063FC0BCE2452969969D59615794EE5AFC90A4E0C68AC7A2C6CBF8`).
The latter supplies explicit finite constants, uniform over q>=12 and all
the supplied minima:

```
0 <= V <= M := V_hi,  0 <= rho := u^(3/2) <= B := rho_hi,
integral rho <= S := S_hi,
0 < R_lo <= R <= R_hi < infinity,
V(r) <= T_2/(1+r)^2,   V(R)=1.
```

There is no claim that this coarse band is narrow enough for the old
cap row. In particular the exterior constant used below must be proved
for the actual finite-q profiles, not imported as 1589/1600.

## Uniform regularity from the full original source

The scalar inverse is `v=z+z^m`, `F_q(v)=z^3`, `m=2q-3`. The reviewed
bound `0<=F_q'(v)<=3v^2` holds on every nonnegative segment. We first
derive a q-independent Lipschitz bound on V itself, using the full source.

For `|a|=d<=1/4`, write

`V(x+a)-V(x)=int [I_1(z+a)-I_1(z)] rho(x-z) dz`,
`I_1(z)=1/(2 pi^2 |z|^2)`.

On `|z|<2d`, the two singular balls cost at most `10 B d/pi`: the
unshifted kernel is integrated over radius 2d and the shifted one over
radius 3d. On `2d<=|z|<1`, the mean-value bound is
`|I_1(z+a)-I_1(z)|<=8d/(pi^2 |z|^3)`; its integral is at most
`(32B/pi)d log(1/(2d))`. On `|z|>=1`, every segment point has modulus
at least `3|z|/4`, so the full remaining source costs at most
`(64S/(27pi^2))d`. Consequently, with the deliberately safe constant

```
K = 42 B/pi + 3 S/pi^2,
|V(x+a)-V(x)| <= K d (1+log(1/d)).                    (1)
```

This is uniform in x, q and the supplied state. The elementary bound
`sqrt(d)(1+log(1/d))<=2` for `0<d<=1/4`, and the peak bound for
`1/4<d<=1`, give the uniform local Holder bound

```
|V(x+a)-V(x)| <= H_V sqrt(d),  0<d<=1,
H_V := 2K+4M.
```

Since `rho=F_q(V)`, the same range has Holder constant
`H_rho=3M^2 H_V`. The distributional derivative of the Riesz potential
is represented by the absolutely convergent cancellation formula

```
grad V(x) = int_|z|<1 grad I_1(z)[rho(x-z)-rho(x)] dz
            +int_|z|>=1 grad I_1(z)rho(x-z) dz.
```

The odd kernel has zero spherical principal value. Local Holder
continuity makes the first integral absolutely convergent, since
`|grad I_1(z)|=1/(pi^2 |z|^3)`. The second is paid by the full L1
source. Approximation or dominated translation of these integrals also
gives continuity of grad V. Explicitly,

```
||grad V||_infinity <= G := 8H_rho/pi + S/pi^2.        (2)
```

No H1 condition on u was added. Define the own-radius profile
`h(t)=V(Rt)`. Every actual profile therefore has

```
h(1)=1,  0<=h<=M,
|h(t)-1|<=L|t-1|,  L:=R_hi G,
h(t)<=T/t^2 for t>=2,  T:=T_2/R_lo^2.                (3)
```

The constants may be very large; their finiteness, not their sharpness,
is what is used in the following cross-block assertion.

## Complete cross-block bounds, including both sides of contact

Let `w_C(t)=1-t` on `0<=t<1`, `w_E(t)=(t-1)/t^3` on `t>1`.
Let `mathcal H` be the larger class of nonnegative profiles satisfying
(3), with the stated constants; allowing this larger class is only a
sufficient upper relaxation. Put

```
k_t(s)=(s/t)log((t+s)/|t-s|),  k_0(s)=2,
L_h(t,s)=k_t(s)-h(t)k_1(s),
b(s)=M (1<s<=2),  b(s)=T/s^2 (s>2),  X=R_hi/pi.
```

Define three uniform positive kernel constants:

```
C_CC = X sup_(h in H, 0<=t<1)
           integral_0^1 |L_h(t,s)|w_C(s)ds / w_C(t),
C_CE = X sup_(h in H, 0<=t<1)
           integral_1^infinity |L_h(t,s)|3b(s)^2w_E(s)ds / w_C(t),
C_EC = X sup_(h in H, t>1)
           integral_0^1 |L_h(t,s)|w_C(s)ds / w_E(t).  (4)
```

All three are finite. Here are the field and source endpoint checks,
which are necessary before any block algebra:

* At t near zero, the core integral of the positive kernel is bounded
  by `integral_0^1 k_t(s)ds<=2`. The exterior is separated from its
  diagonal and its density `3b^2 w_E` is integrable. The subtracted
  `k_1` density is integrable at contact in both cases.
* On compact field intervals away from t=1, moving diagonal logarithms
  have a uniformly bounded integral against the locally bounded source
  weights. The exterior density is `O(s^-6)` at infinity, uniformly.
* Let `d=|t-1|<1/4`. Write
  `L_h=(k_t-k_1)+(1-h(t))k_1`. The latter term is O(d) in each
  source integral by (3). In the near strip `|s-1|<2d`, either
  source weight is at most a constant times `|s-1|`; the logarithmic
  difference integrates to `O(d^2(1+|log d|))=O(d)`.
  Outside that strip but near contact, differentiating the nonsingular
  kernel segment bounds its change by
  `C d[1/|s-1|+1+|log|s-1||]`. Multiplication by the source weight
  cancels the reciprocal singularity and has an integrable logarithm.
  The source separated from contact has an integrable derivative,
  including its entire tail. Thus both source integrals are O(d)
  uniformly on either side. Since `w_C=d` inside and `w_E` is comparable
  with d outside, no residual `d log d / d` divergence remains.
* For t>=2 in C_EC, the source is only `0<s<1`. The elementary expansion
  of the logarithm gives `k_t(s)<=C s^2/t^2`. Equation (3) bounds the
  subtraction by `T k_1(s)/t^2`. Its source integral is O(t^-2), while
  `w_E(t)>=1/(2t^2)`. The infinite field is therefore covered.

These bounds depend only on the displayed constants and universal
one-dimensional kernel integrals. No sharp or evaluated numerical
values of (4) are asserted. In particular, defining a finite supremum
is not an evaluated effective bound.

## Exact pair criterion and scaled-core interpretation

For two actual same-q profiles with their distinct radii retained,
the reviewed exact equation is

```
H(t)=x_2 integral_0^infinity L_h1(t,s)c_q(s)H(s)ds,
H=h_2-h_1,  x_2=R_2/pi,  H(1)=0.
```

The actual pair norms `v_C=||H/w_C||` and `v_E=||H/w_E||` are finite
by (2), the true contact condition, and the complete quadratic tails.
The reviewed scalar bounds give `c_q<=epsilon_q:=12/log(2q-3)`
on the core and `c_q<=C_3:=h_1^2+h_1h_2+h_2^2<=3b^2` outside.
Suppose, as a separate UNPAID premise for the actual finite-q class,
that a complete exterior row has been certified:

```
sup_(actual pairs, t>1) x_2/w_E(t)
   integral_1^infinity |L_h1(t,s)|C_3(s)w_E(s)ds <= r < 1.  (5)
```

Then the exact pair equation and (4) imply

```
v_C <= epsilon_q C_CC v_C + C_CE v_E,
v_E <= epsilon_q C_EC v_C + r v_E.                    (6)
```

In particular H=0 whenever

```
epsilon_q [C_CC + C_CE C_EC/(1-r)] < 1.              (7)
```

Indeed the second inequality gives
`v_E<=epsilon_q C_EC v_C/(1-r)` and the first then forces v_C=0.
Equality of h makes the exact full contact denominator the same,
so x_1=x_2 and then the original physical profiles and u coincide.
No amplitude or spatial scaling equivalence is introduced.

For an equivalent norm, set the core weight to `gamma(1-t)`.
When both cross constants are positive, the two strict row conditions
are possible precisely when a gamma can be chosen between

```
C_CE/(1-epsilon_q C_CC) < gamma < (1-r)/(epsilon_q C_EC).
```

Under (7), this interval is nonempty. If a cross constant is zero,
(6) treats that case directly. Thus an exterior-to-core norm above
one is not a separate obstruction: it is paid through the product of
cross norms and the small reverse core coefficient. No unscaled
`C_CE<1` condition is necessary. The limiting core-to-exterior
coefficient tends to zero, giving a triangular limiting system.

## Judgment and remaining consumer

Prediction -> evidence -> judgment -> distinct next test: contact
subtraction may make a scaled core component legitimate -> (1)--(4)
give uniform original-state regularity and finite complete cross
constants; (6)--(7) isolate the exact sufficient product condition ->
the design survives the endpoint falsifier, but the exterior estimate
(5) is still unpaid -> use actual finite-q radius/energy/source
constraints to seek (5), while retaining the same-state numerator and
contact denominator. A cap-only certificate cannot supply (5).

The old non-effective sufficiently-large-q uniqueness theorem is
already reviewed and is not counted again. This helper merely avoids
an unnecessary additional core-row demand in a potential quantitative
certificate. Even if (5) later holds uniformly, numerical constants
in (4) must be bounded before claiming a computed threshold Q. This
does not resolve q4, where the specified level-one normalization is
not guaranteed by the present contact-only q>=12 argument.

Parent OPEN / Stage B / formalization NOT_STARTED. No computation,
producer, canonical acceptance, Blueprint or Lean/scaffold action.
