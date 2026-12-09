> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Same-contact original-ground injectivity from the ordinary one-low gap

2026-09-29 UTC. Author `项目内部记录`. **AUTHOR MATHEMATICAL CLAIM / FRESH NONAUTHOR PROOF REVIEW REQUIRED / NO LEAN OR CANONICAL CREDIT.** This is task A alone under `root-spatial-gap-original-consumers-admission-v135.md` SHA-256 `D83CE6A21940B2EBC33250544C680710AB9FFE5AC96E0B52DB680CBE045B5C56`, following the frozen same-contact reuse check `post-v132-same-contact-gap-consumer-reuse-check-v1.md` SHA-256 `4BDC7B0DBE8EB19B4780FFEE6817EB23506ED129198947918D7B9BAD6BB2C6A4`. Scope: two nonnegative centered radial original Gamma/unit `(N,alpha,p,q)=(3,1,6,10)` full-real own-`P` grounds with the **same actual Maxwell contact** `D>0`, equivalently the same physical support radius `R=6*pi/(5^(5/4)D)`. Their central values are unrestricted and need not agree. The full occupied-ball angular kernel, logarithmic diagonal, zero exterior source and nonzero exterior potential are retained. This result does not compare grounds with different contacts.

The actual normalized chart, edge trace `sigma_i(1-)=1`, contact/radius recovery and original-state scope are source/mandatory erratum/review SHA-256 `2A7E5591BD8DB3F2ED9D3E165794C8769FB9257D85640C65C36549DE9B00B86B` / `0DA6A84B19A04864D062B556B178FB010542FF9865AA374A390E79B228E864E7` / `57D907845F851C467721822448349F8B68F4EF283561F5DA4F0751FFE755A2CD`. The actual linked coefficient floor, including equal contacts, is source/review `14FFA74E8968B218B6332BF5B77FD4D1E906F62C7E6451FF705463947272B4CB` / `67B2D74C6480996166AD577C292590B42B90A5E3C481FA3F5F9CB456E08863CC`. The complete finite Bregman source v2/review `B196F9679DC566E15E5C4840B9776B4F41AA90973A4C4D3A8497B1180B9FCD09` / `8503AADEE005D61B958FC28958FAEF9C7947A917B1D0C797E89CC7F5B6B17CC5` and genuine pointwise projected-pair source/review `184404D13AB238024D87188C75105AB5FEBD29F9CA12D7AAAF935BC2127551E3` / `033FD7065DBD6ECAC3F17DFBE404D19FBFB1E8CBE3C456F47C4AB1F4721933A7` were read for applicability. The proof below subtracts the **original pointwise Euler equations directly**; it does not polarize their actual-difference Bregman scalar identity or transfer an endpoint Hessian to an interpolant. The earlier same-radius Hamiltonian review `2BA3B2C111A423B206C6BE85A78C0602E3EDA00A933D2476E4E3FA778196CDC1` required equal center as an additional hypothesis, so it does not supply this conclusion.

## Conditional theorem with an explicit gap premise

Let `H=L^2((0,1),dr)`, `T_1(r)=r`, `Psi(z)=(5z^(2/3)+z^(-2/3))/6`, and `L_0(s,r)=log((s+r)/|s-r|)`. For two actual occupied sources `sigma_i` on their own unit-normalized balls, put `f_i(r)=r sigma_i(r)` and define the continuous secant

```text
beta(r)=int_0^1 Psi'((1-t)sigma_2(r)+t sigma_1(r))dt,
a_D(r)=D beta(r),
K_D=M_(a_D)-L_0  on H.                                      (1)
```

The integral definition handles `sigma_1(r)=sigma_2(r)` with `beta=Psi'(sigma_i)`. Actual occupied sources have `1<=sigma_i<=M` for some finite `M`, and `Psi'(z)=(5z^(4/3)-1)/(9z^(5/3))>0` on `z>=1`; hence `a_D` is bounded and positive. The complete symmetric `L_0` kernel is Hilbert--Schmidt: near the diagonal, the change `u=s+r`, `v=s-r` bounds its squared integral on the unit square by `(1/2)int_0^2 int_(-u)^u log^2(u/|v|)dv du<infinity`. Thus `K_D` is a bounded self-adjoint operator on ordinary `H`.

The sole **conditional premise** for the following argument is a strict ordinary one-low gap for this very same linked pair:

```text
there exists kappa>0 such that
<g,K_D g> >= kappa ||g||_H^2
for every g in H with <T_1,g>=0.                          (G)
```

No claim about an endpoint Hessian, the nonlinear moment complement, or arbitrary off-band sources is inserted into (G).

**Positive common intercept.** At each radius let `x=sigma_1(r)`, `y=sigma_2(r)` and `c(r)=Psi(x)-beta(r)x=Psi(y)-beta(r)y`. Equality of the two expressions is exactly the secant property. For `x!=y`, write `g(z)=Psi(z)/z=(5z^(-1/3)+z^(-5/3))/6`. Since `g'(z)=-(5/18)(z^(-4/3)+z^(-8/3))<0`,

```text
c(r)=x y [g(y)-g(x)]/(x-y)>0.                            (2)
```

For `x=y=z>=1`, the derivative continuation gives

```text
c(r)=Psi(z)-z Psi'(z)
    =(5/18)(z^(2/3)+z^(-2/3))>0.                         (3)
```

Equations (2)--(3) agree continuously as `x->y`; in particular the common inner edge has `c(1-)=5/9`. The intercept is bounded on the compact actual source range, so the following form integrals are finite.

**Actual null difference and negative direction.** The original normalized Euler equation, with the full ball source, is `D Psi(sigma_i(s))=int_0^1 (r/s)L_0(s,r)sigma_i(r)dr` for `0<s<1`. Multiplication by `s` gives `L_0 f_i=D s Psi(sigma_i(s))`. Consequently the **same operator** (1) satisfies

```text
K_D f_1=K_D f_2=-D r c(r),
K_D(f_1-f_2)=0,                                            (4)
<f_i,K_D f_i>=-D int_0^1 r^2 sigma_i(r)c(r)dr<0.          (5)
```

The strict sign in (5) uses `D>0`, `sigma_i>=1` and (2)--(3). It is not an endpoint second-variation inequality. If the centered grounds are distinct then `h=f_1-f_2!=0`: equality of shapes, together with their common `D` and `R`, reconstructs the same centered original state. Moreover `h` and either `f_i` are independent. If `h=lambda f_1` in `H`, then `sigma_2=(1-lambda)sigma_1` almost everywhere on `(0,1)`; actual continuity through the occupied inner edge and `sigma_i(1-)=1` force `lambda=0`, hence `h=0`, a contradiction.

**Codimension-one lemma and conclusion.** Let `A` be any bounded self-adjoint operator on a real Hilbert space, and let `E` be a closed codimension-one subspace on which `<g,Ag> > 0` for all nonzero `g in E`. There cannot exist a nonzero `h in ker A` and a vector `v` independent of `h` with `<v,Av> < 0`. Indeed `W=span{h,v}` is two-dimensional and meets `E` in a nonzero vector. For every `w=alpha h+beta v` in `W`, self-adjointness and `Ah=0` give `<w,Aw>=beta^2<v,Av> <= 0`, contradicting positivity at that nonzero intersection. Apply the lemma with `A=K_D`, `E=T_1^perp`, `h=f_1-f_2` and `v=f_1`. Equations (4)--(5) and independence contradict (G). Thus under (G), two centered original grounds with the same `D` coincide, **without any equal-center hypothesis**.

## Reviewed v131 instantiation and remaining scope

The later independent saved-result review `reviews/parseval-one-low-fixed-beta-v131-saved-result-nonauthor-solmax-v1.md` SHA-256 `6D65BA7E2505C94EFAC8A9F45BE592F02C654EEEF08850CA96C18B9743839037` accepts the exact complete-kernel v131 scalar result and its analytic transfer to **every actual linked pair**. Its upstream analytic interface/review and v2 execution-control review are SHA-256 `49C011815F763846EE78FC36A35FB45E2E448CEA8630F7159F5E8D7D217B73E5` / `821E0B061D12026CAE073D6BD92A321C614D73C4F7D4369146D1B5DDAD9233EE` / `105A1EBB9F4192EB7534DD0F3799E5ABFA3A72AF5B25E2B7E24274E3313E8860`. The saved review establishes, with `b_5=alpha_joint-(pi/5)sqrt(1-r^2)>1/1000` and `J_upper<213/250`,

```text
<g,(M_(a_12)-L_0)g>
 >=(1-J_upper)int_0^1 b_5(r)g(r)^2dr
 >37/250000 ||g||_H^2       for 0!=g perp T_1.      (6)
```

At equal contacts `D_1=D_2=D`, the same reviewed linked coefficient is exactly `a_12=int_0^1 D Psi'(sigma_2+t(sigma_1-sigma_2))dt=a_D`; hence (6) supplies premise (G) for the two actual grounds, with no equality of central values assumed. This is an **informal source-dependent same-contact exclusion claimed by this author**, still requiring a fresh independent nonauthor review of (2)--(5), the abstract lemma, and this transfer. It does not equate the contacts of arbitrary grounds, settle different physical radii, prove global singleton or the original all-parameter uniqueness theorem, or enter Lean/canonical/Blueprint acceptance.

**Prediction -> evidence -> judgment -> distinct next test.** Prediction: the reviewed ordinary high gap might exclude a same-`D` pair once its low direction is handled by the actual profiles -> the common positive secant intercept produces one negative profile direction and the original Euler subtraction gives an independent null difference, so the codimension-one lemma contradicts the reviewed gap -> `AUTHOR_SAME_CONTACT_INJECTIVITY_PENDING_NONAUTHOR_REVIEW` -> the separately owned unequal-`D` actual-span determinant test is the next distinct finite-pair question; it must use this lemma by citation and cannot infer its missing determinant sign from the present same-contact proof.
