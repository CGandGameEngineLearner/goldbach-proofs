> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Explicit but coarse all-ground finite-q entrance, and cap-initial-input audit

2026-09-27. Author `项目内部记录`. `CHECK_ONLY / NO PRODUCER`. The route was previously co-designed with `项目内部记录`; this note derives an independent **Euler/own-`P` entrance premise** while the frozen soft-core v1/v2 pair-row screen receives separate review. No verdict on that pending review is assumed. Any later mathematical proof using this co-designed route needs a separate nonauthor reviewer, not project lead alone. Scope: fixed Gamma-normalized `(N,alpha,p)=(3,1,3/2)`, finite `q>=12`, every supplied original nonnegative centered full-real-own-`P` ground minimum; no existence, uniqueness, effective uniqueness `Q`, Lean or canonical claim.

## Reuse decision and exact bottleneck

The old `large-q-hard-cap/compactness-proof.md` Sections 2--4 and its actual proof review already pay the all-state quotient/scale, a common peak, and a common `X_2` tail for any `q->infinity` sequence. `near-anchor-uniform-original-highq-proof-root-v1.md` Sections 2--3 and its nonauthor review repeat that mechanism uniformly on a parameter box; neither supplies outward numerical constants or an effective radius comparison to the cap certificate. This note does **not** claim a new compactness theorem. Its changed input is a completely specified, deliberately loose finite-q constant chain at this one anchor and the resulting exact source interval operator. The comparison target is the `701` certificate's **original** actual-cap initial box in `whole-profile-rigorous-256x4-continuum-attempt-spec-sol-v2.md` Section 4 and its reviewed whole-cell addendum, not its final four-update box. The cap inputs include `x in (7/12,5/8)`, contact source mass `[3/5,5/7]`, `h(2)>19/100`, calibrated `Ccap`, energy `Tstar=158873/643125`, `b<=128/45`, `beta<8/5`, and the contact collar floor. Their cap-specific proofs cannot be inferred from a scalar source error alone.

## An explicit original-scale constant chain for all q>=12

Write `A=int u^2`, `B=int u^q`, `D=int(I_1*u^(3/2))u^(3/2)=A+B`, and `b_q=B/A=q/(8q-18)`. Then `1/8<b_q<=2/13`, so `r_A=A/D>=13/15` and `r_B=B/D>=1/9`. The quotient exponents are `e_A=(4q-9)/(3(q-2))<=4/3` and `e_B=1/[3(q-2)]<=1/30`. Denote the fixed Gamma-normalized diagonal HLS constant by `H_*=(2 pi^2)^(-1/3)`; this is the already pinned Frank--Lieb constant specialized to `(3,1)`. The unit-ball trial has `D(1_B1)=2` (integrate the known intersection volume of two unit balls against `1/(2 pi^2 |x-y|^2)`), hence

`c_* := 2/(4 pi/3)^(4/3) <= C_q <= H_*`,
`D_lo := H_*^(-3) <= D <= D_hi := [c_* (13/15)^(4/3) (1/9)^(1/30)]^(-3)`. (A)

These are the old exact quotient identities with fixed explicit relaxations, not a new minimum comparison. In particular `A<=D_hi`, `A>=(13/15)D_lo`, `B<= (2/15)D_hi`, and `B>=(1/9)D_lo`. Interpolation from L2/Lq gives

`int u^6 <= A^[(q-6)/(q-2)] B^[4/(q-2)] <=D_hi`.

For `rho=u^(3/2)`, therefore `||rho||_4<=D_hi^(1/4)` and `||rho||_(4/3)<=D_hi^(3/4)`. Split `V=I_1*rho` at `|x-y|=1`; the two explicit kernel norms give

`0<V(x)<=V_hi := [(12 pi)^(3/4) D_hi^(1/4) + (4 pi/5)^(1/4) D_hi^(3/4)]/(2 pi^2)`. (B)

Put `U_hi=max(1,V_hi)^(2/21)` and `rho_hi=U_hi^(3/2)`. The exact scalar law `V=u^(1/2)+u^(q-3/2)` and `q>=12` imply `u(0)<=U_hi`, hence `rho<=rho_hi`. Radial decrease and `A<=D_hi` also give

`rho(r)<=P r^(-9/4)`, `P:=[3D_hi/(4 pi)]^(3/4)`, for `r>0`.

Here is one elementary explicit version of the old tail bootstrap. For `r>=2`, split the Riesz source into `|y|<r/2`, `r/2<=|y|<=2r`, and `|y|>2r`; use `rho_hi` on `|y|<1`, the displayed `P r^(-9/4)` elsewhere, the kernel bounds `4/r^2`, `int_(|x-y|<3r)|x-y|^(-2)dy=12 pi r`, and `4/|y|^2` respectively. The result is

`V(r)<=C_0 r^(-5/4)`,
`C_0=(8/pi)[rho_hi/3+(4P/3)2^(-3/4)] +(6/pi)2^(9/4)P +(32/(5pi))2^(-5/4)P`. (C)

Since `u<=V^2`, this gives `rho(r)<=C_0^3 r^(-15/4)` for `r>=2`, so the complete physical source mass satisfies

`S:=int rho <=S_hi:=4 pi[(8/3)rho_hi+(4/3)C_0^3 2^(-3/4)]`. (D)

Repeat the same three-region split for `r>=4`, now using `S_hi` in the inner region and the integrable `r^(-15/4)` density in the other two. One valid explicit ceiling is

`V(r)<=C_2 r^(-2)`,
`C_2=(2/pi^2)S_hi +(6/pi)2^(15/4)C_0^3 +(32/(11pi))2^(-11/4)C_0^3`. (E)

The last two terms initially decay as `r^(-11/4)` and were enlarged to `r^(-2)`. Thus with `T_2=max(25 V_hi,(25/16)C_2)` one has the **whole-space** `V(r)<=T_2/(1+r)^2`. No source support cutoff or chosen branch is used. These constants are intentionally wide but explicit functions of pi and the original equation only.

## Uniform level-one geometry, including a positive radius lower bound

The exact own-`P` peak argument in frozen soft-core v1 gives a contact-only margin for `q>=12`:

`V(0)>=(9/8)8^(-1/20)=:1+Delta_0>1`;

the four leading binomial terms show `(9/8)^20>8`. Strict radial decrease and decay from the reviewed original-state interface give a unique `R>0` with `V(R)=1` for **every** actual minimum in this range. The upper radius bound from (E) is

`R<=R_hi:=max(4,sqrt(C_2))`.

A fully quantitative lower bound follows from (B),(D), without assuming convergence to the cap. For `0<r<=1/16`, compare `V(x)` at `|x|=r` with `V(0)` and split the source at `|y|=2 sqrt(r)` and `|y|=1`. The two singular balls cost at most `(10/pi)rho_hi sqrt(r)`; on the intermediate region the kernel difference is at most `16r|y|^(-3)` and costs `(32/pi)rho_hi r log(1/(2 sqrt(r)))<=(16/pi)rho_hi sqrt(r)`; outside the unit ball it costs at most `(8/pi^2)S_hi r`. Hence

`|V(r)-V(0)| <= L_0 sqrt(r)`, `L_0=(26/pi)rho_hi+(8/pi^2)S_hi`. (F)

If `R<=1/16`, (F) and `V(0)-V(R)>=Delta_0` force `R>=(Delta_0/L_0)^2`; if `R>1/16`, the other branch applies. Set

`R_lo=min(1/16,(Delta_0/L_0)^2)>0`, `x_lo=R_lo/pi`, `x_hi=R_hi/pi`. (G)

Thus every actual contact-normalized state has `x=R/pi in [x_lo,x_hi]`. The interval is explicit, but deliberately far wider than the cap radius band.

## One complete finite-q initial band and its exact coupled update

Let `m=2q-3`, `t_m+t_m^m=1`, `f_1=F_q(1)=t_m^3`, `k_t(s)=(s/t)log((t+s)/|t-s|)`, `k_0=2`, and `g(t)=int_0^1 k_t(s)ds` (`g(1)=1`). Put `h(t)=V(Rt)` and `Y(t)=F_q(h(t))`, where `F_q(v)=z(v)^3` and `v=z+z^m`. Every actual profile is contained in the following complete physical half-line band:

`h(1)=1`, `x in [x_lo,x_hi]`,
`L_h(t)=1` for `0<=t<=1`, and `L_h(t)=x_lo f_1 g(t)` for `t>1`,
`U_h(t)=min[V_hi,T_2/(1+R_lo t)^2]` for `0<=t<1`,
`U_h(1)=1`,
`U_h(t)=min[1,T_2/(1+R_lo t)^2]` for `t>1`.                (H)

Indeed radial decrease pays the unit core/exterior levels; on the exterior, the whole positive core source gives `h(t)>=x f_1 g(t)`; (B),(E),(G) pay the uppers. If a displayed coarse lower exceeds a displayed upper, that would demand an audit of the constants, never clipping. The source band `F_q(L_h)<=Y<=F_q(U_h)` covers **both** core and infinite exterior. In particular `Y>=f_1` on `0<s<1`, while for `s>1`, `Y<=h^3<=T_2^3/(1+R_lo s)^6`. Thus the complete contact integral, `int s^2Y`, and all field integrals converge. The actual contact denominator and far coefficient are

`D_c=int_0^infinity k_1Y=1/x in [1/x_hi,1/x_lo]`,
`beta=lim_(t->infinity)t^2h(t)=2x int_0^infinity s^2Y(s)ds`,
`(2x_lo f_1)/3 <= beta <= (2x_hi/3)[F_q(V_hi)+T_2^3/R_lo^6]`. (I)

The upper beta bound uses `int_1^infinity s^2(1+R_lo s)^(-6)ds<=1/(3R_lo^6)`. These are full-source bounds, not a fixed mass or far coefficient. The original own-`P` and energy constraints remain same-profile correlations: with `z(h)` the scalar inverse root, `u=z(h)^2`,

`int_0^infinity s^2 z(h)^(2q) ds = b_q int_0^infinity s^2 z(h)^4 ds`,
`A=4 pi R^3 int_0^infinity s^2 z(h)^4 ds`, `E_q=A/8+B/(4q)`.

They can tighten a future relaxation only with a justified coupled extremum, not by independent linear capacities.

For exact residual accounting, set

`E_t(h)=int_0^1 k_t(s)[F_q(h(s))-1]ds`
`       +int_1^infinity k_t(s)[F_q(h(s))-h(s)^3]ds`.

Then every actual state satisfies the **same-source** contact ratio

`h(t)=[g(t)+int_1^infinity k_t h^3+E_t(h)]`
`     /[1+int_1^infinity k_1 h^3+E_1(h)]`
`     =[int_0^infinity k_tY]/[int_0^infinity k_1Y]`.        (J)

The scalar error in soft-core v1 is uniform on bounded values, but its exterior part must use its `O(h^(m+2))` tail; it cannot be integrated as a constant over all space. A genuine **simultaneous containing update** reads only the old complete band (H): let `Y_-=F_q(L_h)`, `Y_+=F_q(U_h)`. For fixed field `t` and trial `z`, define

`Phi_-(t,z)=int_0^infinity min{(k_t-z k_1)Y_-,(k_t-z k_1)Y_+}ds`,
`Phi_+(t,z)=int_0^infinity max{(k_t-z k_1)Y_-,(k_t-z k_1)Y_+}ds`. (K)

Each is continuous, strictly decreasing in `z` because every admissible source has contact mass at least `f_1 int_0^1 k_1=f_1>0`; each has one positive root. Those roots enclose the ratio in (J) for **every** actual state, and both equal one at `t=1`. Intersect their output with (H) and valid radial hull directions only after the whole source, contact and tail are retained. One may impose the actual denominator interval in (I) by a same-source constrained extremum, but (K) does not silently include it. A useful width after this one update is unknown; no code or numerical run is specified.

## Quantitative cap-initial-input comparison and stop

No choice of q or scalar source error `eps_src(m,V_hi)->0` makes the **present explicit band** a subset of the old cap certificate's original radius input: by construction `x_lo<=1/(16pi)<7/12`, while `x_hi>=4/pi>5/8`. These inequalities remain true for arbitrarily large q. Its positive tail and beta upper likewise do not imply the cap `beta<8/5`; its source lower is `x_lo f_1 g`, not the independently proved cap `g0` lower. It supplies neither the cap `h(2)>19/100` trace, calibrated `Ccap`, energy `Tstar`, global `b<=128/45`, nor the cap contact-collar floor. Those inputs entered the **original** 701 source initialization and endpoint guards; their hypotheses cannot be relabeled finite-q by scalar closeness. The cap `11/1600` final row gap is not an input-stability modulus for these initial boxes or their four coupled updates. Therefore the proposed direct perturbation from (H) to that original cap initial band is **quantitatively blocked by radius and energy/trace closure**, before any row or producer.

The smallest plausible later closure is an effective, all-ground finite-q **radius/contact-mass and energy/trace/far** enclosure (or a mathematically verified replacement initial box) tight enough to feed a newly justified residual-containing update, plus a complete row sensitivity argument. Some cap-specific pointwise bounds might be weakened if a new entire-source update and all-field row retain strict margins, but the existing certificate supplies no individual slack budget for deleting `Ccap`, `Tstar`, the trace, beta or contact floor. This is an interface question, not an instruction to rerun 701. Separately, a prospective full-space weighted pair row may scale the core weight as `gamma(1-t)`: the cap limiting operator has zero core-to-exterior source variation, so an unscaled core row `<1` may be gratuitous. With finite-q core coefficient `O(1/log m)`, a conditional block-norm design could balance an exterior-to-core term `O(1/gamma)` against core-to-exterior `O(gamma/log m)`. None of those block constants or endpoint limits is proved here, and this does not rescue the missing actual-containing box.

Prediction -> evidence -> judgment -> distinct next test: explicit old all-ground a priori constants might by themselves produce a cap-initial-compatible finite-q band -> (A)--(K) give a valid full-source finite-q band/update, but (G) provably remains outside the cap radius window for every q and the cap energy/trace/far inputs are untransferred -> `VALID COARSE ENTRANCE / CAP-INITIAL PERTURBATION BLOCKED` -> derive an effective actual-ground radius/energy/trace closure or a new initial-box stability lemma **before** any row evaluation, with separate nonauthor review. No finite-q profile is inserted into the cap initial or final box.

## Bound sources and status limits

- `原记录 compactness-proof.md`, SHA256 `7484DA444557B0B61F8FA79AEE07C757878EBA5F22D915F2B3B5470893B213C3`, actual proof review `audits/large-q-hard-cap/proof-review.json`, SHA256 `B74E8BC73D28116D3E4E5E0A70B63EF0C238F4683B230D1716ECECEA39D5CD32`: old all-state scale/peak/tail mechanism.
- `原记录 near-anchor-uniform-original-highq-proof-root-v1.md`, SHA256 `599132086130633EE93461E6298568E9171686CE121283E2B3ECC88B73B7AA4F`, and its Sol nonauthor review SHA256 `B39AB01A4D66AB9D6E312C31826FD8C4B4790368DED13282B277FE91880AEE6C`: qualitative parameter-uniform version, no effective threshold.
- `原记录 whole-profile-rigorous-256x4-continuum-attempt-spec-sol-v2.md` Section 4, `whole-profile-continuum-initial-cell-bounds-addendum-sol-v2.md` SHA256 `4CE9495F782AAC6369F15C3571D1162C12804093F0EBFA5028BC9859E45B5D0D`, and `reviews/whole-profile-initial-cell-bounds-nonauthor-root-v1.md` SHA256 `32CC605105CF77915C90B61C5737C37548334FB4E46E22862D5DB3D5201C6C8A`: actual-cap original initial source and reviewed whole-cell bounds, not finite-q inputs.
- `原记录 finite-q-soft-core-perturbation-screen-v1.md` SHA256 `D738620305F02F6377CDC89E8F2EF325FE4949034239ACC23E710ECA9538CFB3`, with additive correction v2 SHA256 `48F85E5558866D5D2CF18E15C48A524645E4BE656EE1484CC0F70602027F5DA8`: scalar/contact normalization and corrected exterior secant domination; pending independent review, not used as a strict row premise here.
