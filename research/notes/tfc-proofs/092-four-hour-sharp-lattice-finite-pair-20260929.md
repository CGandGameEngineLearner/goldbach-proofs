> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Sharp two-moment lattice at q4: a finite actual-pair restriction, not a selector

2026-09-29 UTC. Sole author `项目内部记录` under the passed Batch 5 `ADAPT_DELTA` declaration `原记录 batch-5-sharp-lattice-adaptation.json`. This is one bounded analytic adaptation for the fixed-unit Gamma--Riesz `(N,alpha,p,q)=(3,1,3/2,4)` equation. The consumer is **every** hypothetical distinct centered nonnegative original ground pair in `L2 intersect L4`, with each endpoint at its actual physical amplitude/scale and globally minimal against the full real class on a *competitor's own* `P=0`. The Gamma kernel is `I_1(x)=1/(2 pi^2 |x|^2)`. Source masses are free and both positive full tails are kept. The result is a necessary restriction on such a pair, not a constructed pair or uniqueness theorem.

## Reused inputs and prediction

The legal density max/min, equal endpoint `A,B,D`, complete cross interaction and antisymmetric Euler trapezoid identity are the independently reviewed `原记录 individual-lattice-antisymmetric-actual-pair-T0-v1.md` (SHA-256 `463B9F1602ECF54866512670BBE6F8BB224431070DFA9033E8C18E799762B85F`) and `原记录 root-algebra-review-v1.md` (`08CC24A52412B1BA8AF0A63AFE518847A69DB18363832E1A32E4EAA2B80130B2`). The q4 `C`-only specialization is `原记录 q4-lattice-ownP-reuse-v107.md` (`2EA8BE20027A00998CEDEF05FA25F4ECBE5F754C50E905779E1C1FE245939E89`). The sharp original-ground quotient and legal amplitude/own-spatial-`P` **competitor** bridge are `原记录 physical-square-radial-transport-fixedA-scope-T0-v1.md` (`72D73173EBA179D3CDF5E8DD1C043231D145FFC444A750048FE4F7088D0B5968`) and its independent review `原记录 physical-square-radial-transport-fixedA-independent-review-T0-v1.md` (`D9AFD779F1ED47D2710AAABEBC59B48D592B36F1B83691E860A0778F2324DB21`). Batch 4 preflight `four-hour-sharp-lattice-reuse-20260929.md` (SHA-256 `D3BFC1C456AED31B91821FBF8836A0FEB2E84E06D1C4353495DE780FFE364B3B`) found this *combination* unexecuted. None of those old proofs is recredited below.

**Prediction:** retaining separate `A` and `B` max/min deviations may shrink both old necessary caps, perhaps even making their sum incompatible with the strictly positive full Riesz cross term. Cheapest falsifiers are the equal-normalized-deviation face, the near-coalescing ratio, and one exact finite scalar region. A stricter cap alone is not a selector unless the original two-Euler pair is forced into its excluded region or supplies another strict cross/sign estimate.

## Complete separate caps

Write `rho_i=u_i^(3/2)`, `A_i=int u_i^2`, `B_i=int u_i^4`, `D_i=D(rho_i,rho_i)`, and `C_i=A_i/2+B_i/4`. The reused original Euler, own-`P`, and equal-ground-energy rows give, with subscript 0 for either endpoint,

```text
B0/A0=2/7,    C0=4A0/7,    D0=9A0/7=(9/4)C0,
beta=(N+alpha)/N=4/3,    ell=7/6,    theta=1/6.
```

Let `u_+=max(u_1,u_2)` and `u_-=min(u_1,u_2)`; equivalently their sources are `rho_+=max(rho_1,rho_2)` and `rho_-=min(rho_1,rho_2)`. They are nonzero legal full-tail `L2 intersect L4` competitors, and their complete Riesz interactions are finite. Put

```text
Delta_A=(1/2)int |u_1^2-u_2^2|,   a=Delta_A/A0,
Delta_B=(1/2)int |u_1^4-u_2^4|,   b=Delta_B/B0,
t=Delta_C/C0=(7a+b)/8,            0<a,b,t<1.
```

The strict ranges follow from positive full support, distinctness, equal endpoint moments, and nonzero minimum. Pointwise sorting and locality give `A(u_±)=A0(1±a)`, `B(u_±)=B0(1±b)`, and `C(u_±)=C0(1±t)`. The reviewed sharp quotient, applied **separately** to these two competitors, gives the exact new caps

```text
D(rho_±,rho_±) <= D0 P_±(a,b),
P_±(a,b)=(1±a)^(7/6)(1±b)^(1/6).                 (1)
```

Only the competitors may be amplitude-calibrated and spatially restored in the inherited quotient proof; the two fixed-coefficient Euler solutions are never identified under either scaling. No fixed-mass model or equality of `int rho_i` has entered.

For clarity, reuse the old exact pair quantities: `d=rho_1-rho_2`, `X=D(d_+,(-d)_+)>0`, and

```text
T=int |d| [V_1+V_2-2 Vbar],
V_i=I_1*rho_i=H'(rho_i),
H(s)=3s^(4/3)/4+3s^(8/3)/8,
Vbar=[H(rho_1)-H(rho_2)]/(rho_1-rho_2) where d!=0.
```

The same-pair Euler and polarization identities already reviewed give `D(rho_±,rho_±)=D0+X±[(4/3)D0 t+T/2]`. Substitution into (1), *without adding away the antisymmetric term*, yields the two necessary inequalities

```text
X+T/2 <= D0 U_+(a,b),
X-T/2 <= D0 U_-(a,b),                            (2)
U_±(a,b)=P_±(a,b)-1∓(4/3)t.
```

Equivalently, the actual pair's signed `T` must lie in the complete interval

```text
2X-2D0 U_-(a,b) <= T <= 2D0 U_+(a,b)-2X.       (3)
```

The old separately restored `C` caps have `R_±(t)=(1±t)^(4/3)-1∓(4/3)t` in place of `U_±`. Weighted AM--GM, with weights `7/8,1/8` and `t=(7a+b)/8`, proves

```text
G_±(a,b):=R_±(t)-U_±(a,b)
         =(1±t)^(4/3)-P_±(a,b) >=0,              (4)
```

with equality **exactly** when `a=b`. Thus each side of (2), rather than only their sum, is strictly stronger on any unequal-normalized-deviation pair. The strengthened interval (3) narrows the old interval by `2D0(G_++G_-)` and its center can shift; no sign of `T` is assumed. Adding (2) only after retaining their individual content gives

```text
2X <= D0[P_+(a,b)+P_-(a,b)-2].                  (5)
```

Because `X>0`, an actual distinct pair must satisfy `P_+(a,b)+P_-(a,b)>2`. The old sum instead bounds `2X` by `D0[(1+t)^(4/3)+(1-t)^(4/3)-2]`, a strictly positive quantity for every `0<t<1`; it cannot yield this scalar exclusion by itself.

## Three mandatory discriminators

**Equal-normalized-deviation face.** If `a=b`, then `t=a` and `P_±=(1±a)^(4/3)`, so `G_+=G_-=0` and both inequalities (2) are *exactly* the old reviewed individual lattice interval. No original Euler or equal-energy identity already used above proves `a!=b`, let alone a quantitative mismatch. This face defeats any claim that the adaptation is an unconditional strict selector.

**Near-coalescence with a separate deviation ratio.** The two-variable analytic expansion at `(a,b)=(0,0)` is

```text
P_+(a,b)+P_-(a,b)-2
 = [7a^2+14ab-5b^2]/36 + O((a+b)^4).             (6)
G_±(a,b)=7(a-b)^2/96+O((a+b)^3).
```

On the *formal scalar approach* `b=k a`, `a downarrow 0`, the quadratic coefficient in (6) is `(7+14k-5k^2)/36`. It is negative for `k>(7+2 sqrt(21))/5`; hence (5) would exclude any actual pair whose deviations lie sufficiently near that ratio, independently of the size or sign of `T`. At `k=1`, the gap vanishes identically and the old compatible quadratic budget remains. This is a scalar near-diagonal discriminator, not an assertion that a second original ground branch coalesces or that the old compact-region cubic estimate for `T` controls its full exterior.

**One finite excluded region.** At the rational deviation point `(a,b)=(1/5,4/5)`,

```text
P_+=(6/5)(54/25)^(1/6) < (6/5)(7/6)=7/5,
P_-=(4/5)(4/25)^(1/6) < (4/5)(3/4)=3/5.
```

These are exact inequalities: `(7/6)^6=117649/46656>54/25` and `(3/4)^6=729/4096>4/25`. Thus `P_++P_-<2`; continuity supplies an open finite scalar region excluded by (5). At this point `t=11/40`, and the old `C` sum has a positive right side, so the changed restriction is real. The point is **not** presented as two profiles, an Euler pair, or a PDE counterexample; its actual-pair realizability is unproved.

## What the original two-Euler pair does and does not force

The two common local moments do give one exact diagnostic of the ratio. With `w=|u_1^2-u_2^2|` and `s=u_1^2+u_2^2`,

```text
b/a=(7/2)[int w s / int w].                       (7)
```

The signed equal-`A` and equal-`B` rows say that the positive and negative sets of `u_1^2-u_2^2` carry the same `w` mass and the same `w s` mass. They do **not** determine the common `s` average in (7). The pointwise Euler equations were already used to produce `T` and the exact interaction decomposition; the retrieved source/review set gives no lower bound on (7) forcing the finite excluded region or the near-coalescing threshold, and no lower bound on `X` that would violate (2) throughout the complementary region. A hypothetical actual pair could only be excluded after an additional same-pair radial/Euler correlation proving one of those claims with the full tails and possible coalescence covered. The rational point and scalar expansion cannot substitute for that input.

**Prediction -> evidence -> judgment -> distinct remaining input.** Keeping both local deviations would sharpen the old lattice comparison -> (2)--(4) give a strict individual gain for `a!=b`, and (5)--(6) plus the rational point identify a nonempty excluded *deviation region* -> **SCOPED NEW NECESSARY FINITE-PAIR RESTRICTION / NO ALL-GROUND SELECTOR**. The exact remaining input is a genuine original two-Euler estimate forcing `(a,b)` into the excluded region or forcing `X,T` outside one of (2), uniformly for all distinct pairs including the equal-deviation and near-coalescing faces. Neither another evaluation of the same quotient nor another local constant adjustment supplies it. Stop this standalone lattice test here; parent U-GLOBAL remains OPEN, Stage B, pre-Lean. Independent non-co-design mathematical review is still required before reusing this scoped result. No producer, numerical sweep, canonical/Blueprint edit, or Lean/scaffold work was performed.
