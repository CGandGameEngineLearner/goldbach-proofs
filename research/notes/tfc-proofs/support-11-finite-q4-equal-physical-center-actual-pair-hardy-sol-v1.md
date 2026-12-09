> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Q4 actual-pair Hardy comparison at a common physical center value

2026-09-27 UTC. Author: TFC project records. **AUTHOR ANALYTIC CANDIDATE FOR NONAUTHOR REVIEW.** Fixed original full-real own-`P` ground-minimum tuple `(N,alpha,p,q)=(3,1,3/2,4)`, fixed coefficients, after translation to the common radial center. This proves only that two actual minima with the same **physical central potential** coincide. It does not assert that every minimum has that same center value, radial nondegeneracy, q4 uniqueness, any other parameter region, or Lean acceptance.

## Obligation, nearest old failure, and changed input

The just reviewed one-state center-zero Mellin commutator (`../finite-q4-center-anchored-radial-linear-uniqueness-root-v1.md`, SHA256 `FD9BBC5C5B79DC04F3252AC64C4FB83D0BCB46AFA567392F2769D019178184BF`; independent review `reviews/finite-q4-center-anchored-radial-linear-uniqueness-nonauthor-sol-v1.md`, SHA256 `471BE646FEE0018504CC345F381B2A392DC7466B68E49CAD3E9126B446177A66`) excludes a center-zero field in the **one-state** Jacobi equation. It cannot simply be applied to a finite pair, whose physical secant and two contact radii differ. Earlier cap equal-radius Hamiltonian proof used a zero core coefficient and a zero jump charge; q4 has a genuinely positive smooth core derivative. The changed test here retains the physical finite secant in one coordinate system and asks whether the same Hardy gap survives its positive-derivative part. The prediction is that the complete-source two-pass slope and common original mass give exactly the same strict `48/65` upper after the larger actual radius is paid.

## Original physical pair and common budget

For each actual centered minimum let `u_i(r)` be the physical radial root and `V_i=I_1*(u_i^(3/2))`, with the fixed Gamma kernel `I_1(X)=1/(2*pi^2|X|^2)`. The original Euler law is

    V_i=f(u_i),             f(u)=sqrt(u)+u^(5/2),
    (-Delta)^(1/2)V_i=F(V_i), F(v)=f^(-1)(v)^(3/2).

Set `u_*=1/sqrt(5)`, `v_*=f(u_*)=(6/5)5^(-1/4)`, `rho_*=u_*^(3/2)=5^(-3/4)`. Each actual state has its own unique physical radius `R_i` with `V_i(R_i)=v_*`. Its normalized profile is `h_i(t)=V_i(R_i t)/v_*`, `y_i(t)=F(V_i(R_i t))/rho_*=Phi(h_i(t))=z_i(t)^3`, `h_i=(5z_i+z_i^5)/6`, and

    x_i=R_i*rho_*/(pi*v_*)=R_i*sqrt(5)/(6*pi) <13/25.

The reviewed Euler/own-`P` identities are `B_i=2A_i/7` and ground energy `E_i=A_i/7`; equal minimum energy therefore gives `A_1=A_2=A`, hence `J:=A/C_A=x_i^3 int_0^infinity t^2 z_i(t)^4dt` is common. The admitted smooth quotient and actual collar comparison give `J<173/2500` and `x_i<13/25` for both states (source result `../route-shell-cost-sol/finite-q4-polynomial-gaussian-quarter-result-sol-v1.md`, SHA256 `022D0BFB52D2C89773150D63E662BA1E5E87039D2F208521145C2CCA22235267`; radius result `../finite-q4-actual-collar-excludes-high-radius-root-v1.md`, SHA256 `962B1C2C455EF48E1AE0EC30A26859697CB9669608EB7AC159282AF6192CC094`). Neither radius is set equal to the other, and neither profile is independently rescaled in the subtraction below.

## Positive derivative of the genuine physical secant

Let `W=V_2-V_1`, `V_theta=(1-theta)V_1+theta V_2`, and

    a(r)=int_0^1 F'(V_theta(r))dtheta.

Then the exact full-space finite-difference equation is

    W=I_1*(aW),              (-Delta)^(1/2)W=aW.       (1)

Here `a` is `C^1`, bounded and positive, with the complete far source `aW=O(r^-6)`; it is not either endpoint's Jacobi coefficient. Since `F'(v)=(rho_*/v_*)Phi'(v/v_*)`,

    a'(r)=(rho_*/v_*^2) int_0^1 Phi''(V_theta(r)/v_*) V_theta'(r)dtheta.

All actual radial derivatives are negative. `Phi''(h)<0` only for `h>1`, while `Phi''(h)>0` for `0<h<1`. Thus `a'_+` is supported in `0<r<R_max:=max(R_1,R_2)` and, using the independently checked scalar maximum `sup_(h>=1)|Phi''(h)|<2/5`,

    a'_+(r) <=(rho_*/v_*)*(2/5)*int_0^1[-V_theta'(r)/v_*]dtheta
             <=(rho_*/v_*)*(2/5)*max_i[-h_i'(r/R_i)/R_i].       (2)

The reviewed **same-state full-source** two-pass estimate is

    -h_i'(t) <=K J^(3/4)x_i^(-1/4)t^(-5/4),
    K=9*pi^2/(5*3^(1/4)).                            (3)

The physical change of variables must be done before maximizing the two radii:

    [-h_i'(r/R_i)]/R_i
      <=K J^(3/4)x_i^(-1/4)R_i^(1/4)r^(-5/4)
      =K J^(3/4)(pi*v_*/rho_*)^(1/4)r^(-5/4).         (4)

The radius cancels in (4). Since `R_max=(pi*v_*/rho_*)x_max`, equations (2)-(4) give, for every physical `r>0`,

    (1/2)r^2 a'_+(r)
      <9*pi^3/(25*3^(1/4))（原记录索引：J*x_max）^(3/4)
      <48/65<3/4.                                    (5)

The final comparison is exact: `J*x_max<(173/2500)(13/25)=2249/62500<9/250`, `(9/250)^(3/4)<1/12` because `729*20736<15625000`, `pi^3<32`, and `3^(1/4)>13/10`. The sign and support argument retains the annulus between unequal contacts; it does not discard it or presume that `W` vanishes there. Common `J` is the correct pair linkage; the same bound would remain true using separate universally bounded `J_i`, but common mass is part of the actual-ground-minimum premise.

## Center-zero finite difference and domain

Suppose additionally that the physical center values agree, `V_1(0)=V_2(0)`, so `W(0)=0`. Actual smooth radial regularity gives `W=O(r^2)` at zero. Both actual states have `V_i=O(r^-2)` and `F(V_i)=O(r^-6)` at infinity, so `W=O(r^-2)`, `a=O(r^-4)`, and `aW=O(r^-6)` there. These are properties of the derived potentials; no `H^1` condition is imposed on either original root. They put `W` in the closed Mellin commutator domain exactly as in the reviewed one-state Hardy lemma: `f_W(t)=e^(-t/2)W(e^t)` lies in `L2(dt)`, `(-Delta)^(1/2)W=aW` lies in `L2(dr)`, and the Mellin symbol satisfies `|C(1/2+ik)|^2=k^2+9/4`. Thus `f_W∈H1(dt)` and compact-log approximation gives

    -int_0^infinity W'(r)(-Delta)^(1/2)W(r)dr
          >=(3/4)int_0^infinity W(r)^2/r^2dr.       (6)

For the actual finite secant (1), the same absolutely convergent pairing and paid endpoints give

    -int W'aW dr =(1/2)int_0^infinity a'(r)W(r)^2dr
                 <=(48/65)int_0^infinity W(r)^2/r^2dr. (7)

The negative exterior contribution of `a'` is retained in the equality. The strict gap `3/4-48/65=3/260` forces `W=0`. Since `F` is strictly increasing, `F(V_1)=F(V_2)` gives `u_1=u_2` everywhere. Equality of physical center potential (equivalently equality of physical peak `u_i(0)`) therefore implies equality of the two centered actual minima and, a posteriori, their contact radii.

## Judgment and next distinct test

Prediction: the actual finite secant might keep the one-state Hardy margin despite unequal contact radii. Evidence: the exact physical derivative scaling (4) and complete core-support comparison (5), combined with the same Mellin form (6), exclude a nonzero center-zero **finite pair**. Judgment: this is a stronger actual-pair conditional uniqueness statement than radial kernel dimension one, pending independent exact-file review; it does not establish that all actual minima have equal center value. A distinct next consumer must derive equality/order of the two physical centers from common `A`, own-`P` and the complete Euler source, or exclude two different centers by an actual signed comparison. Repeating center-zero Hardy or treating the two `R_i` as interchangeable would not address that remaining gap.
