> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Finite-q same-source residual: robust global-sign comparison from 4/3 outward

2026-09-27 UTC. Author `项目内部记录`. **joint design AUTHOR RESULT; FRESH NONAUTHOR REVIEW REQUIRED.** Scope: the fixed Gamma-normalized `(N,alpha,p)=(3,1,3/2)` original problem, a supplied centered nonnegative full-real `L2 intersect Lq` own-`P` ground minimum at finite real `q>=12`, and its own contact normalization `h(1)=1`, `x=R/pi`. This note proves a **conditional one-state** `h(t)>g(t)` for every `t>=4/3` under the explicit reference-radius and scalar-error predicates below. It does not establish that reference-radius predicate, the near interval `1<t<4/3`, a finite-q pair row, a numerical uniqueness threshold, or any Lean/proof-completion claim.

## Mechanism fingerprint and frozen inputs

The pre-derivation bounded design is `route-owned-cap/finite-q-near-fixed-point-global-g-lower-design-solmax-v1.md`, SHA256 `B7CBB24941016EB2DC3002D0531688F6C66BB9E7AA88E4CD68BBCE090631A350`. Its nearest failed route is the coarse finite-q trace transfer, where `h>=x(1-e_m)g` leaves a nonvanishing positive-support loss. The changed actual-equation input is the same-state contact-zero residual `h=H_cap[h]+r`, `||r||_CE<=C_res eta_m`, with full source `S_h=1` on `s<=1` and `S_h=h^3` on the **entire** exterior. Its author/review are `route-owned-mass/finite-q-contact-zero-same-source-residual-solmax-v1.md` SHA256 `1494FB654FD9EF109F0F1D1C7C559BEFC2EBBB8EB4345566AD05AD78EBFFDC57` and `route-owned-mass/reviews/finite-q-contact-zero-same-source-residual-nonauthor-solmax-v1.md` SHA256 `F1EDC6CC9C576057BD5AFC6D0CCD1C9C058CC419A73E91BAB7703E51BA06B7DC`. In particular `r(1)=0`, `|r(t)|<=delta*w_E(t)` for `t>=1`, where `delta=C_res eta_m` and `w_E(t)=(t-1)/t^3`.

The old contact-bathtub source-only argument is bound in `tfc4h-contact-bathtub-actual-field-lower-root-v1.md` / its nonauthor review, SHA256 `CC25F0361E172F05CAA4B603C3E55A4B791F9CCA9BF34A59DE1973599EAB3BFD` / `52B720E5ABAB2511FDD4120E041884C269A5D0057D86D78F580456AF4F9329E3`. The sharper `37/32` contact collar is in the mandatory-tail mass audit/review, SHA256 `D31DEB20D0522ABC3CA4581732A9B7D8C41C5011D8E7AFC8679CA8F0D1D746C2` / `C423ACB58C7DB2321E9160EB814720A0996F45456962A5D26F96A09EDD2CD7CF`. The `4/3..3/2` core-series bridge/review are SHA256 `BDD55A094C8ADF42AD4F02559E99B88D521E36F4D841C054357547C15A02AAE6` / `6CEA2205D76E14235EC9F1DFA607872019A7525DBCAEC2A805EA2C09DF353B59`; the complete moving-diagonal/tail continuum/review are SHA256 `9D013A9B5C30B58754106D417EA86E2FBA9FB5EE7E723E7AC02701E04B0852E6` / `659685D9D17E1FF3F19FCA1FFF24BF3AFFC6E326DC7E51CD0A23B65CE273C194`. Those cap theorems are used only through their explicit source/contact inequalities, with their hypotheses rechecked below. No producer or grid is rerun. project lead co-designed the multiplicative tail-floor comparison and requested this one analytic robust proof; independent review remains necessary.

## Conditional reference source and the 4/3..3/2 bridge

Let `P_S=K S_h`, `x_S=1/P_S(1)`, and `H=H_cap[h]=x_S P_S`. Then, exactly,

```text
H(t)=x_S [g(t)+int_1^infinity k_t(s) h(s)^3 ds],
1=x_S [1+int_1^infinity k_1(s) h(s)^3 ds].       (1)
```

The exterior `h^3` is decreasing and lies in `[0,1]`. **Assume as a separate input** `7/12<x_S<5/8`. The old exact contact-matched ball `a_S`, defined by `C0(a_S)=1/x_S`, then lies in `(37/32,6/5)` by the reviewed endpoint bounds. For `t>=4/3`, the old complete-source contact exchange applies to (1): `H(t)>=B_t(a_S)/C0(a_S)>(5/8)B_t(37/32)`. This step does not use or assert `h=H`; it uses only the source and moment in (1). With `g(t)=B_t(1)`, the reviewed positive core series gives

```text
t^2[H(t)-g(t)] > m_core,
m_core=14149613069/4870492913664>0,
                                     4/3<=t<=3/2. (2)
```

Since `t^2 w_E(t)=(t-1)/t<1`, (2) and the actual residual give `t^2[h(t)-g(t)]>m_core-delta` on this whole segment. The scalar condition `delta<m_core/2` leaves the strict quantitative margin `m_core/2`.

## Mandatory same-source tail and one uniform kernel constant

Set the distinct old constants

```text
a_low=23/20, a0=37/32, A=6/5,
c=12167/19200, d=1587/2000,
L(s)=(5/8) B_s(a_low),
ell(s)=c^3(s^-6+d*s^-8),                  s>=3/2.
```

The same source-only bathtub applied to (1) gives `H(s)>L(s)` for `s>=3/2`. Its positive ball series gives

```text
L(s)>=c*s^-2 + (1/12)*a_low^5*s^-4,
L(s)^3>=ell(s),
```

where `d=3[(1/12)a_low^5]/c`. If `0<=delta<c`, then `w_E(s)<=s^-2<=L(s)/c`, so

```text
h(s)>=H(s)-delta*w_E(s)
    >(1-delta/c)L(s)>=0,
h(s)^3>=(1-delta/c)^3 ell(s)                  (3)
```

for every `s>=3/2`. Equation (3) is a compulsory lower of the **actual source `h^3` inside (1)**. It does not insert a capped solution or assume distance to one.

For `t>=3/2`, write the old positive complete-tail kernel

```text
rbar_t=k_t(A)/k_1(A),
I_ell(t)=int_(3/2)^infinity [k_t(s)-rbar_t*k_1(s)] ell(s) ds >=0.
```

The reviewed contact exchange shows that the bracket is positive for all `s>=3/2`, including both sides of the moving diagonal, and `0<=I_ell(t)<=P_ell(t):=int_(3/2)^infinity k_t(s)ell(s)ds`. The latter has an explicit uniform `t^2` bound. Define the full spatial source `f(y)=ell(|y|) 1_{|y|>=3/2}` and rational constants

```text
B_ell = c^3[(2/3)^6+d*(2/3)^8],
N_ell = 4*pi*c^3[(1/3)*(2/3)^3+(d/5)*(2/3)^5],
T_ell^3 = c^3(1+4*d/9),
U_ell = 2 B_ell+N_ell/(2*pi),
C_ell = 16 U_ell+2 N_ell/pi+385 T_ell^3.       (4)
```

Indeed `||f||_infinity<=B_ell`, `||f||_1=N_ell`, and `f(s)<=T_ell^3 s^-6` for `s>=3/2`. The reviewed bounded-plus-`L1` Riesz split gives `P_ell<=U_ell`; hence `t^2 P_ell<=16 U_ell` on `3/2<=t<=4`. For `t>=4`, split the **whole** source into `|y|<t/2`, `t/2<=|y|<=2t`, and `|y|>2t`. The respective costs are `2N_ell/(pi t^2)`, `384T_ell^3 t^-5`, and `T_ell^3 t^-5/20`: the middle region uses the full ball `|t e-y|<3t`, and the outer integral runs to infinity. Thus its total is at most `2N_ell/(pi t^2)+385T_ell^3 t^-5`. This is exactly the three-region Riesz estimate already checked for the residual source, now applied to the explicit integrable `ell`; no moving-log singularity or exterior tail is omitted. Therefore

```text
0<=t^2 I_ell(t)<=t^2 P_ell(t)<=C_ell<infinity,
                                                t>=3/2. (5)
```

Every constant in (4) is a finite explicit rational expression after `pi` cancels from `N_ell/pi`; no numerical estimate or q threshold is needed.

## Far comparison and sufficient scalar predicate

Let `lambda=1-delta/c` and `theta=1-lambda^3`. For `0<=delta<c`, `0<=theta<=3delta/c`. Applying the old same-source contact exchange to (1) and then (3) yields

```text
H(t)-g(t) > (5/8)B_t(a0)-g(t)
                +(7/12)*lambda^3*I_ell(t)
          = Phi(t)-(7/12)*theta*I_ell(t),       t>=3/2, (6)
```

where `Phi` is exactly the frozen old continuum lower with the complete `ell` tail. The reviewed two-regime analytic result gives `t^2 Phi(t)>L0` for **every** `t>=3/2`, with `L0=2467/3276800>0`; its positive `D_mid` and `D_far` remain unchanged. Equations (5)--(6) and `t^2 w_E(t)<1` give the actual finite-q bound

```text
t^2[h(t)-g(t)]
  > L0-delta-(7/12)*theta*C_ell
  >=L0-delta*[1+7*C_ell/(4*c)],             t>=3/2. (7)
```

Consequently the **one explicit scalar condition**

```text
delta=C_res*eta_m
 < min{c/2, m_core/2,
       L0/[2*(1+7*C_ell/(4*c))]}                (8)
```

together with the separate `7/12<x_S<5/8` input, gives `t^2[h(t)-g(t)]>m_core/2` on `[4/3,3/2]` and `>L0/2` on `[3/2,infinity)`. Thus `h(t)>g(t)` for every `t>=4/3` under precisely these predicates. Since `eta_m->0` and `C_res,c,m_core,L0,C_ell` are finite constants, (8) eventually holds for a fixed numerical contact/reference enclosure; **no evaluated q_0** is asserted here. The reference-radius window remains a pending external premise, not a consequence of this proof.

Prediction -> evidence -> judgment -> distinct consumer: the contact-zero residual might retain the old full-tail sign without cap-profile proximity -> the actual source has the multiplicative floor (3), the full moving-kernel loss has explicit uniform constant (5), and (8) pays both this loss and the final residual -> `AUTHOR_CANDIDATE_CONDITIONAL_FINITE_Q_H_GT_G_FOR_T_GE_4OVER3 / NONAUTHOR_REVIEW_REQUIRED`. The separately assigned reference-radius and near-contact pieces can be combined only after their own verification. This author proof makes no 701-row, trace, contact-collar mini-campaign, profile convergence, pair uniqueness, parent completion, or Lean claim.
