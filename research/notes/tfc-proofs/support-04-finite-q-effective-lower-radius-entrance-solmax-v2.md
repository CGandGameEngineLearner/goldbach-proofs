> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Finite-q lower-radius entrance without qualitative prelocalization

2026-09-27 21:10 UTC. Author `项目内部记录`. project lead supplied the proposed positive-kernel/Hölder low-radius discriminator; this is **joint design** and requires a fresh nonauthor mathematical review. This additive v2 leaves the frozen finite-q reaction-dual v1 at SHA-256 `5FB0671EF80F4555983F8EF2F73C8C6A44E2AE3C348109798E42BE254EFB66EC` unchanged. No producer, radius or multiplier scan, canonical/Blueprint action, Goal, automation, Lean or scaffold.

## Pre-derivation reuse check (recorded at 21:10 UTC)

Fingerprint: every supplied original centered nonnegative full-real own-`P` ground minimum at the fixed Gamma-normalized `(N,alpha,p)=(3,1,3/2)` anchor and finite real `q>=12`; its own level-one radius `x=R/pi`; actual complete exterior source `y=F_q(h)`, contact moment `C_e=int_1^infinity k_1y`, fourth-root moment `T=int_1^infinity s^2y^(4/3)`, and exact finite-q reaction identity from v1. The new cheapest test uses the **positive** series relation `j_0<=k_1/3`, then the complete-source Hölder moment `C_e^4<=J T^3`, to exclude the low-radius interval left unpaid by v1's negative-contact-multiplier dual. If this works with explicit vanishing core/reaction residuals, reuse the frozen old `c=-1/2` 9/16 dual and v1's `c=-11/20` 7/12 dual without a numerical producer. The target is an effective *sufficient inequality on q* for an all-ground lower radius, not an evaluated numerical `Q` or uniqueness theorem.

Nearest reviewed cap source is `原记录 actual-cap-contact-energy-all-minima-envelope-T0-v1.md`, SHA-256 `D167A870BFF48307869529D9BAD99898211B115DF9C3AA616768A098A8B18577`, nonauthor review `C942BDB4ACACB881DB4298BE607983210EC71E054A6CFDE9B309FDBD675E6648`. It already proves the **cap-only** `19/40<x` from `T<(4x-1)/3` and the full exterior Holder row; this v2 adapts precisely the finite-q core/contact/reaction errors, not that old cap proof. The cap complete kernel `J=7pi^4/15` is also independently checked in `reviews/tfc4h-sharp-cap-dual-and-c1-kernel-nonauthor-r13-v1.md`, SHA-256 `4D3A53B9A30B558463D6E387130C950E782001B64DED3E17BEF66147DDAC24AD`. The old 9/16 dual author/review are `DBC217235842448793B75F8769772534F183CC011E14CB21BD82D34AA4F91106` / `7DEA7398A563E622D6329B7E77EC8671E6DC7B90609C2AC4544CA04BA56F8879`; the old 7/12 dual author/review are `5909D0E126FE545B4602BB198367F6AA333360B358696B2F594F8ED93EFC0BCD` / `B55530104F66AB350E4633C302944CE325D74464DE3FC9126784C61C95E23ACF`.

The reviewed finite-q all-ground band and its project team review supply fixed `V_hi,T_2,R_lo,x_hi` and verified `q>=12` scalar/contact/tail applicability. The sibling project team upper-radius own-`P` trial is separately owned and contributes no premise here. Focused September 26 and 27 route searches found the prior cap low-radius correlation and later cap consumers, but no finite-q same-source residual adaptation with this explicit threshold; this is a bounded reuse decision, not a corpus absence claim. Ownership: this author alone derives the low-radius v2; project lead has a different architecture role and cannot independently accept this co-designed result. Classification `ADAPT_DELTA / CHANGED_TEST`. Stop if any inequality direction, full-tail finiteness, or uniform residual bound fails; do not repair by scanning a radius or changing old multipliers.

Prediction -> evidence available before derivation -> decision: old cap full-source Hölder can exclude small radii, while v1 provides the new finite-q reaction/contact error; their combination might remove v1's qualitative `x>=9/16` input -> check the one proposed rational low-radius contradiction and then propagate only the two frozen dual gaps. No theorem claim is made by this preflight.

## Exact finite-q rows and explicit monotone error budget

Retain v1's actual finite-q definitions `m=2q-3`, `b=q/(8q-18)`, `x=R/pi`, `h(t)=V(Rt)`, `h=z+z^m`, `y=z^3=F_q(h)`, `T=int_1^infinity s^2y^(4/3)ds`, `C_e=int_1^infinity k_1y`, `J_e=int_1^infinity j_0y`, and core errors `C_c,J_c,dA_c,E_c`. They obey the **same actual-state** exact identities

```text
C_e=1/x-1-C_c,
T-8xJ_e=4x-3+R_react,
R_react=-8[(b-1/8)(1/3+T)+b*dA_c-B_e-E_c]+8xJ_c.       (1)
```

No hard-cap source replaces the actual finite-q core or exterior. To make the sufficient condition checkable and monotone in real `q`, use the reviewed fixed anchor constants `V_hi,T_2,R_lo,x_hi` from the independently reviewed all-ground entrance (A)--(G) and put

```text
W=max(1,V_hi),       M_3=T_2^3/(3R_lo^6),
bar_delta=log(m)/m,  eta_b=9/(32q-72),
d_m=max{bar_delta,W^(1/m)-1},
e_m=max{3bar_delta,W^(3/m)-1},
a_m=max{4bar_delta,W^(4/m)-1},
R_bd(q)=8eta_b(1/3+M_3)+(16/39)a_m+8bar_delta M_3
        +(8/3)(e_m V_hi+d_m)+4x_hi e_m.                  (2)
```

The scalar review gives `1-t_m<=bar_delta`; v1's direct core/exterior bounds therefore give `|C_c|<=e_m`, `|J_c|<=e_m/2`, `|R_react|<=R_bd(q)`. Each quantity in (2) is explicit, finite and nonincreasing for `q>=12`: `m>=21`, `log m/m` decreases, `W^(k/m)-1` decreases for `W>=1`, and `eta_b` decreases. All vanish as `q->infinity`; `R_bd=O(log(q)/q)` uniformly over supplied original minima. Its potentially huge fixed prefactors do not invalidate the direction or convergence. Define three residual ceilings

```text
E_T(q)=R_bd(q)+(8x_hi/3)e_m,
E_9(q)=R_bd(q)+(2/3)e_m,
E_7(q)=R_bd(q)+(11/15)e_m.                              (3)
```

## New low-radius exclusion from positive kernel and complete Holder

For all `s>1`, the positive atanh expansions in the old reviewed source are

```text
k_1(s)=2 sum_(n>=0) s^(-2n)/(2n+1),
j_0(s)=2 sum_(n>=0) s^(-2n)/[(2n+1)(2n+3)].
```

The `n=0` terms of `k_1/3-j_0` cancel; every `n>=1` coefficient is `4n/[3(2n+1)(2n+3)]>0`. Thus `0<j_0(s)<k_1(s)/3` on the **whole** exterior and, since the actual `y>=0`, `J_e<=C_e/3`. Equation (1) gives

```text
T=4x-3+R_react+8xJ_e
 <=(4x-1)/3+R_bd(q)+(8x/3)|C_c|
 <=(4x-1)/3+E_T(q).                                    (4)
```

The sign of the core contact error was handled by absolute value; replacing `C_e` by `1/x-1` without it would be invalid. The same entire exterior source satisfies Hölder:

```text
C_e^4 <= J T^3,
J=int_1^infinity k_1(s)^4/s^6 ds=7pi^4/15<46.          (5)
```

Indeed `k_1y=(s^2y^(4/3))^(3/4) k_1/s^(3/2)`. The contact logarithm is fourth-power integrable and the tail is included. The exact `J` is the independently reviewed old kernel integral in dimensionless normalization. The inequality `J<46` follows from `pi<22/7`, since `7(22/7)^4/15=1639792/36015<46`.

Assume only `e_m<=1/100` and `E_T(q)<=1/100`. If an actual state had `x<=19/40`, then from (1)

```text
C_e>=21/19-1/100=109/100+1/190>109/100,
T<=(4(19/40)-1)/3+1/100=31/100.
```

This contradicts (5), because the exact positive rational gap is

```text
(109/100)^4-46(31/100)^3
  =4119561/100000000>0.                                   (6)
```

No old cap lower-radius premise or qualitative finite-q profile convergence entered (4)--(6). Thus these two explicit q inequalities exclude **all** `x<=19/40`, including the region where the frozen negative-multiplier dual gap tends to minus infinity.

## Propagation through the two frozen duals

For any frozen capped exterior conjugate multiplier `c<0`, v1's exact same-state calculation gives the finite-q necessary inequality

```text
G_c(x):=(4c/3)(1/x-1)-I_c(x)-(4x-3)
       <=R_react+(4c/3)C_c
       <=R_bd(q)+|4c/3|e_m.                              (7)
```

For `c=-1/2`, the reviewed old 9/16 certificate gives the strict exact gap

```text
G_(-1/2)(x)>=g_9:=7070329/347490000>0
               for 19/40<=x<=9/16.
```

It uses the complete exterior and old exact rational polynomial bound; this note does not rerun it. If `E_9(q)<g_9`, (7) excludes that entire segment. Together with (6), **every** supplied actual finite-q state then has `x>9/16` by explicit q inequalities alone.

For `c=-11/20`, v1 records the old nine-term 7/12 gap and one analytic Lipschitz extension:

```text
g_7=1/7-U_8
   =36413468338684151886313907598635854997015418528817
    /16337323515234661100895622342052196051646348406250000>0,
L_G=4+(8/5)(23/15)^3,
sigma=min{1/48,g_7/(2L_G)}>0,
G_(-11/20)(x)>=g_7/2
       for 9/16<=x<=7/12+sigma.
```

The extension uses only the old full positive series, `j_0<=1`, `q_x(s)_+<=(23/15)s^-2` for `x<=5/8`, and the derivative of the capped conjugate. If `E_7(q)<g_7/2`, (7) excludes this remaining segment. Therefore the following **fully explicit sufficient condition** at any real `q>=12` is an author-side candidate all-ground lower-radius statement:

```text
e_m<=1/100,   E_T(q)<=1/100,
E_9(q)<g_9,   E_7(q)<g_7/2
             ==>   R/pi>7/12+sigma.                     (8)
```

All four left sides are computable from (2)--(3) and the reviewed fixed entrance constants, are nonincreasing in q, and tend to zero. Consequently some finite sufficient threshold exists, and checking (8) once at a proposed `q_0` would certify it for all real `q>=q_0`. **No such `q_0` has been evaluated or certified here.** The proof of (8) needs no qualitative `Q_loc`, cap-profile rate, upper-radius energy premise, numerical producer, fitted cap profile, new dual multiplier, or radius scan. It does not assert any finite-q uniqueness threshold or strict pair row.

Prediction -> evidence -> judgment -> distinct next test: positive kernel comparison plus full-source Hölder might eliminate the tiny-radius region missed by the frozen negative-multiplier dual -> (4)--(6) give an explicit low-radius contradiction, and (7)--(8) propagate the already reviewed cap dual gaps with the actual finite-q residual -> `AUTHOR_CANDIDATE_EFFECTIVE_SUFFICIENT_LOWER_RADIUS / FRESH NONAUTHOR REVIEW REQUIRED` -> after independent review, test whether this lower radius and the separately owned upper-radius input produce a genuinely actual-containing finite-q source/contact/trace initialization; retain same-source residuals and do not insert the states into the old hard-cap box by declaration. This is an internal entrance result only; parent original uniqueness and all-parameter obligations remain open, Stage B, pre-Lean.
