> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# RW4: complete regular-window low-alpha anchor kernels



Date: 2026-09-11. Author: `项目内部记录`, with

`项目内部记录` as coauthor of the mechanisms. Status: COMPLETE AUTHOR COMPONENT,

awaiting the combined independent mathematical review. This author wrote

the earlier UL anchor prototype and low-alpha q4 T0; those are disclosed

design exposures, not accepted low-alpha conclusions. The separate actual

family consumer is written by `项目内部记录`.



The actual RW entry is `entry-consumption.json`, SHA256

`DB02A7A1024BDDDE5F11213FFDA8FBA4E531DD9BC408FD4256EE46CB3431EFD9`.

The frozen declaration is `statement-proposed.md`, SHA256

`59BB45A173C679DC8AC60DE2C40F9F10763A7F4A2E8205E9ED46DBC562FE86E3`.

Actual source admission is `../../audits/fractional-left-p2-regular-window/

source-admission-v1/source-admission.json`, SHA256

`D885BD010BDEF25A34B7445ECB2C446902DFD5BD5318AA27957025FE406DD748`.

Its PASS permits authorship; it did not prove this component. Parent OPEN,

Stage B. No canonical publication, new source search, sourcechecker, Stage C,

Lean, scaffold, knowledge reception or novelty claim is involved.



## 1. Exact assertion and source interfaces



Fix an integer N>=2, an order 0<alpha<=1, and a finite q0>=4 satisfying



    m=2/(q0-2),  ell=q0/2=1+1/m,  alpha+m>1.



Every constant may depend on these fixed parameters and the actual base.

There is no uniformity as alpha decreases to zero, alpha+m decreases to

one, or q0 tends to infinity. With d=N-alpha use the ORIGINAL kernel



    A_alpha=Gamma(d/2)/(pi^(N/2)2^alpha Gamma(alpha/2)),

    I_alpha(x)=A_alpha |x|^(-d),

    D(f,g)=int int I_alpha(x-y)f(x)g(y)dxdy, D(f)=D(f,f).



Let u0 be the unique centered original nonnegative p=2,q=q0 ground state,

rho=u0^2 and V=I_alpha*rho. The accepted base interface and the elementary

reflection argument below give R>0 with



    rho=(V-1)_+^m, {rho>0}={V>1}=B_R, V(R)=1.             (1.1)



Put, ignoring the null sphere,



    a=m(V-1)^(m-1)1_(B_R)

      =rho^(2-ell)/(ell-1)1_(B_R).                       (1.2)



**Anchor assertion.** If v is real, radial, continuous and tends to zero

at infinity, and satisfies the absolutely convergent integral equation



    v=I_alpha*(a v),                                     (1.3)



then v=0. Thus the kernel of 1-T0 on X=C0_rad(R^N), T0v=I_alpha*(a v),

is trivial. For q0=4, a=1_(B_R); the assertion includes N=2 and all

0<alpha<=1. No sign, zero-mass, H1 or physical potential-L2 hypothesis

is imposed on v. In particular zero mass of a v is derived, not assumed.



The unchanged U-P2-MASS interface supplies the unique original base,

bounded continuous compact density positive in its ball, and the following

derived common-mass minimum, with M=int rho:



    F[f]=(1/q0)int f^ell-(1/4)D(f), int f=M, f>=0.        (1.4)



The competitor class is all f whose square roots belong to L2 intersect

Lq0. The common mass follows from full-real own-P minimality and its exact

quotient consumer; it is not an extra assumption on original ground states.

The exact accepted objects are `../p2-fixed-mass/consumer-proof.md`

(E6ECAB2D50F4AB1E80A255B268C81323F6036B7CFFB7882520A765C2FCB559A5),

its `source-interface.md`

(ADDF1866A71D9A6150BF0F2A63B16B35A81867ABC90D8E97BB082EDE61518970),

and `../../audits/p2-fixed-mass/verification.json`

(2179147080CEACAB1E43F521C238CDE6CA18F25290E631C652B05CAAE2217793,

actual PASS). Their exact range is N>=1, 0<alpha<N, p=2, q>=4. Their

historical pending-author prose does not supersede the actual later review.

GHLM's published Theorem 1.3(b) supplies bounded continuous ball support,

not the C1 conclusion at the present parameters; we prove C1 below.



For the negative interaction we use ONLY the admitted non-strict height

convexity interface in `../fractional-height-jump/uniqueness-proof.md`,

Section 5, with its N2 geometric component `lens-convexity-n2.md`

(8A5ED09B926BA96BD898181DC23D1C6D0C8090278D3B26E33F8253693E95D651)

and actual `../../audits/fractional-height-jump/proof-review.json`

(B82721352500EBBCC7B7AABCA7B74F8D90356D86975D32F73B0271AEE7D075D6).

The accepted scope of that geometric/energy interface includes all N>=2

and 0<alpha<N. Its earlier p>2 uniqueness conclusion is not a premise.

Section 6 below gives the actual present continuous-height consumer and

the normalization. DYY stationary Definition 3.1 is not used.



The fixed source pins are GHLM JLMS 111(3), e70115 (2025), published PDF

2F8CC0805CBDA860AEF46199CF43D11DCF5077CBE168E4439CFCF061AD5545B2;

DYY arXiv:1908.09782v1 PDF

A77269983D67BC49214B1CEE758A3C700C98615DEEEE7B89B8921DEA59CE7326;

and CGHMV arXiv:2003.01093v2 PDF

C9E22D60AD9AC3439DBCF8E473338ED41174816BA3A5CA8969DD50A7B8D0F97A.

Their full workspace paths and extraction hashes are in the selected input

manifest. DYY Lemma 2.1, (2.8)-(2.11), Lemma 4.1 and Proposition 4.5

are used at the already reviewed height/energy interfaces with the corrected

lens coefficient. CGHMV (2.2)-(2.3) supplies the Poisson convention; all

linear signed-source, energy and endpoint consumers are calculated below.

Neither CGHMV's smooth-only Schauder statement nor its plasma exponent>=1

regularity theorem is applied to the rough sublinear base. We prove the

needed Riesz regularity directly. Liu--Moroz N>=3 and other newly selected

source snippets are not proof premises. No old alpha>1 theorem is widened.



## 2. Direct regularity, strict slope and singular radial coefficients



### 2.1. Elementary local Riesz gains, with the cancellations exposed



We record the precise elementary fact used in this proof. Let f be L1

with bounded local values and let I_alpha*f be defined, for fixed

0<alpha<=1<N. On smaller compact sets a bounded local source gives C^b

for every 0<b<alpha (and every b<1 at alpha=1). A local C^beta source,

0<beta<1, gives every C^b with b<alpha+beta when alpha+beta<=1; when

alpha+beta>1 it gives C^{1,tau} for every 0<tau<alpha+beta-1. Remote

L1 source pieces contribute smooth functions with derivative bounds on

the smaller set. No assumption that the original potential is smooth

is part of this fact.



Here is a proof sufficient also for iteration. Use nested compact spatial

cutoffs for f, and write k=chi I_alpha, where chi is a smooth radial

cutoff equal to one near zero. The difference (I_alpha-k)*f is smooth

on the relevant compact set; each derivative is bounded by the local

source bound and the remote L1 bound. For compact bounded f, a split at

|z|=2|h| in the convolution increment gives



    |Delta_h(k*f)| <= C |h|^alpha                 (alpha<1),

    |Delta_h(k*f)| <= C |h|(1+|log |h||)          (alpha=1).



Indeed |k(z)|<=C|z|^(alpha-N) and

|grad k(z)|<=C|z|^(alpha-N-1); the near integral is O(|h|^alpha)

and the far integral is C|h| int_(|h|)^1 t^(alpha-2)dt, plus a smooth

cutoff term. The estimate is uniform on the smaller compact set.



If f is C^beta, use the exact cancellation



    int [k(z+h)-k(z)] dz=0



to subtract f(x) inside that increment. The near part is now

O(|h|^(alpha+beta)); at the shifted singularity |z|<=3|h|, the factor

|f(x-z)-f(x)| is bounded by C|h|^beta. The far part is at most

C|h| int_(|h|)^1 t^(alpha+beta-2)dt plus O(|h|). This proves the

gain below one, including a logarithmic modulus at equality and hence

any strict exponent loss. The sign of f is immaterial.



When alpha+beta>1, the actual gradient is the continuous canceled integral



    grad(k*f)(x)=int grad k(z)[f(x-z)-f(x)]dz.             (2.0a)



The local absolute bound is int_0^1 t^(alpha+beta-2)dt<infinity.

The odd derivative of radial k has zero integral on every centered

truncated domain; this is the distributional cancellation behind (2.0a).

To avoid differentiating a rough function, mollify compact f. Its C^beta

norm stays bounded, and (2.0a) for the mollified functions converges

uniformly by discarding a small ball and then using uniform convergence

on its complement. Their potentials converge uniformly too. The uniform

gradient limit proves that the limiting potential is C1 and satisfies

(2.0a). For the gradient increment, its part |z|<2|h| is

O(|h|^(alpha+beta-1)); on the rest use

|Delta_h f(x-z)-Delta_h f(x)|<=2[f]_beta |h|^beta.

The integral there is C|h|^beta int_(|h|)^1 t^(alpha-2)dt. For alpha<1

this is O(|h|^(alpha+beta-1)); at alpha=1 it is

O(|h|^beta(1+|log |h||)), which gives any tau<beta. This proves the

claimed C^{1,tau} gain directly for rough data.



The same proof can be iterated at all interior integer orders. If a

localized source is C^{k,beta}, transfer k distributional derivatives

to that compact source and apply the preceding estimate to each one.

The remote remainder is smooth. Nested cutoffs lose radius but not

validity. Local composition with a smooth function preserves these

norms on compact value intervals. Thus equations with a smooth local

scalar nonlinearity, or a smooth local linear coefficient, bootstrap

from a bounded solution to C^infinity on every compact interior set.

This conclusion uses finitely many such gains for each requested order,

not a cited rough-data Schauder theorem.



Apply this to the base. Identity (1.1) follows already from the bounded-
source reflection argument (2.1), which needs no derivative; its use
here does not depend on the later derivative-strictness calculation.
Its bounded compact rho initially gives V in
C^b globally for b<alpha (b<1 at alpha=1); smooth tails give uniform

global versions. The scalar inequality



    |(t-1)_+^m-(s-1)_+^m|<=|t-s|^m, 0<m<=1,



makes rho C^{m b}. While b<1, iterate to any exponent less than

min(1,alpha+m b). Since alpha+m>1, select a small fixed loss e>0

with alpha-e+m>1, start with b0 in (0,alpha-e), and iterate

b_(j+1)=alpha-e+m b_j until m b_j>1-alpha. This happens in finitely

many steps: for m<1 the limiting value (alpha-e)/(1-m) exceeds one;

for m=1 the gains are positive. Stop before crossing the exponent one

and choose b in ((1-alpha)/m,1) at that step. The next source gain

uses alpha+m b>1 and proves



    V in C_b^{1,tau}(R^N) for some tau>0,

    rho globally m-Holder and compact
       (Lipschitz, not asserted C1, when m=1).           (2.0b)


For alpha=1 any initial positive b suffices. At integer coincidences

we use the already stated strict loss. Outside a ball larger than the

support, differentiation under the nonsingular integral gives

|V(x)|=O(|x|^(-d)), |grad V(x)|=O(|x|^(-d-1)). Inside B_R the scalar

(V-1)^m is smooth on each smaller compact value interval, so the local

gain also proves V,rho in C^infinity there, including at the center.



### 2.2. Derivative strictness without a low-alpha sphere formula



The reflection calculation is valid since rho is bounded compact and

I_alpha is locally integrable. For 0<=r1<r2 set x_i=r_i e,

c=(r1+r2)/2, H={y:y.e<c}, and let T reflect in its boundary. Then



    V(x1)-V(x2)=int_H [I_alpha(x1-y)-I_alpha(x2-y)]

                            [rho(y)-rho(Ty)]dy>0.         (2.1)



The brackets are nonnegative, and a cap near -R e gives strictness.

This works at exterior observation points as well. Together with the

equation and continuity it proves (1.1) everywhere, not only almost

everywhere on the positive ball.



Strict order alone does not imply a nonzero derivative. Fix r>0 and

take r1=r, r2=r+h with h>0. There is a fixed compact positive-measure

cap E inside B_R near -R e such that, for every sufficiently small h,

E is contained in H_h, its reflected image lies outside B_R, and

(r e-y).e>0 on E. Restrict the nonnegative integral (2.1) to E, divide

by h, and let h decrease to zero. On E the kernels are smooth and the

distances are bounded away from zero; hence dominated convergence gives



    -V'(r) >= d A_alpha int_E

                   (r-y.e)|r e-y|^(-d-2)rho(y)dy >0.    (2.1a)



The left derivative exists by (2.0b). This proves V'(r)<0 for EVERY

r>0. No differentiated indicator-ball surface kernel is being used.

In particular V'(R) is finite and strictly negative. By C1 and (1.1),



    V(r)-1 asymp R-r, rho(r) asymp (R-r)^m,

    a(r) asymp (R-r)^(m-1) as r increases to R.           (2.3)



For completeness the exact boundary gradient formula is now legitimate:



    V'(R)=-d A_alpha int_(B_R)

                  (R-y.e)|R e-y|^(-d-2)rho(y)dy<0.       (2.2)



Near R e, rho(y)<=C(R-|y|)^m<=C|R e-y|^m, so its absolute radial

majorant is int_0^epsilon t^(alpha+m-2)dt. This is finite precisely

because alpha+m>1. Formula (2.0a), with rho(R e)=0 and the smooth

far term restored, gives (2.2); thus no initially unjustified full

derivative integral is needed. Also rho'=a V'<0 on (0,R). At the

center rho and a are smooth, positive and bounded, and a is bounded

below on smaller balls.



### 2.3. Radial Lr control of the singular coefficient and all pairings



Let omega_N=|B_1|, |S^(N-1)|=N omega_N. The UNNORMALIZED angular kernel is



    K(r,t)=A_alpha int_(S^(N-1))|r e-t omega|^(-d)d omega,

    (I_alpha*f)(r)=int_0^infinity K(r,t)f(t)t^(N-1)dt.    (2.5)



For r,t in a fixed annulus bounded away from zero, the small-angle

part has |r e-t omega|^2 asymp (r-t)^2+theta^2 and surface measure

|S^(N-2)|sin^(N-2)(theta)dtheta. This includes N=2 with |S^0|=2.

Integration of theta^(N-2)((r-t)^2+theta^2)^(-d/2) gives



    K(r,t)<=C(1+|r-t|^(alpha-1))       if alpha<1,

    K(r,t)<=C(1+log_+(1/|r-t|))        if alpha=1.         (2.5a)



The far angular part is bounded. The diagonal value may be infinity;

it has zero t-measure and causes no trouble in these integrals. Choose



    1/alpha<z<1/(1-m)  (m<1),

    1/alpha<z<infinity (m=1),                           (2.5b)



where at alpha=1 the left inequality is z>1. Such z exists exactly

under alpha+m>1. The conjugate exponent z'=z/(z-1) satisfies

(1-alpha)z'<1 for alpha<1. Hence (2.5a) has a uniformly bounded L^{z'}

norm in t on the annulus; every finite logarithmic power is integrable

when alpha=1. Meanwhile (2.3) gives a in L^z there, since z(1-m)<1.



Holder in the radial variable, retaining t^(N-1), proves the bounded

potential of the boundary part. If observation and source annuli are

separated, use their positive distance and the L1 mass. The remaining

source is bounded compact, including the center, and the ordinary local

integrability of I_alpha applies. Thus



    L_a=||I_alpha*a||_infinity<infinity.                  (2.6)



It also proves a useful uniform truncation fact. The supremum of the

potential of a 1_(R-epsilon<|x|<R) is at most C times its radial L^z

norm plus its L1 norm, and therefore tends to zero. Away from that

layer a times any bounded radial b is a bounded compact source. Such

a source has a continuous Riesz potential by translation continuity of

the locally integrable kernel, with vanishing tails. Approximation in

the just proved uniform potential norm gives I_alpha*(a b) continuous

and decaying. In particular T0 maps X to X. The same argument, first

at fixed truncation and then uniformly in ||b||_infinity<=1, gives

equicontinuity and uniformly vanishing tails, so T0 is compact on X.

Only the no-eigenvector conclusion will be needed below.



For any measurable f supported in B_R with ||f||_a^2=int f^2/a finite,

write f=a b. Tonelli, symmetry and 2|b(x)b(y)|<=b(x)^2+b(y)^2 yield



    D(|f|)<=L_a ||f||_a^2.                               (2.7)



Truncation proves this without presupposing finiteness of D. Applying

the same inequality to t|b| and t^(-1)|c| and optimizing t gives

|D(f,g)|<=L_a||f||_a||g||_a. This estimate is valid even for nonradial

f,g: radiality was used to establish (2.6) for the weight a. In every

spatial radial pairing the additional |S^(N-1)| appears in dx, while

the kernel K already has the inner angular integral. No hidden angular

normalization or coefficient L^sigma hypothesis is used.



## 3. Dilation and zero mass for an arbitrary Jacobi direction



For now let q0>4, so 0<m<1, and suppose v satisfies (1.3). Put eta=a v

and Z(x)=x.grad V(x). These are radial. Eta is compact and in L1,

Z is bounded on B_R, and



    ||eta||_a^2=int a v^2<infinity,

    D(eta)=int eta v=||eta||_a^2.                         (3.1)



All absolute interactions in this section are finite by (2.6)–(2.7).

The density rho belongs to W^(1,1)(R^N): it is smooth in the ball, its

derivative near R is bounded by C(R-r)^(m-1), and it has zero continuous

trace at R. Integrating by parts on B_(R-epsilon), the omitted boundary

term is O(epsilon^m), so no surface measure occurs in its weak derivative.

At the center rho is smooth. Hence



    x.grad rho=a Z in L1(R^N).                          (3.2)



Differentiating the exact dilation identity for Riesz potentials yields



    Z=alpha V+I_alpha*(a Z).                            (3.3)



Here is a precise way to justify this when a is unbounded. For

rho_lambda(x)=rho(lambda x), dilation is differentiable in L1 at lambda=1 with derivative

x.grad rho. This follows first for compact smooth functions by the

fundamental theorem of calculus, then for compact W1,1 functions by their

W1,1 approximation, keeping all dilation parameters in a compact interval.

The elementary change of variables says



    I_alpha*rho_lambda(x)=lambda^(-alpha)V(lambda x).



Convolution with I_alpha is continuous from compact-support L1 into local

distributions: its pairing with a compact smooth test uses a bounded

convolution of that test on the fixed source support. Differentiation thus

gives (3.3) in distributions. Its right side is bounded continuous by the

radial estimate (2.5), since Z is bounded continuous on the source ball;

the left side is continuous. Equality consequently holds pointwise. This

avoids any invalid general L1-to-L-infinity Riesz claim.



Pair (3.3) with eta. Symmetry, justified by (2.6) and the boundedness of

v,Z on the source, gives



    int eta Z=alpha int eta V+int (a Z)v

              =alpha int eta V+int eta Z.



Since alpha>0, int eta V=0. Likewise V=I_alpha*rho and (1.3) give

int rho v=int V eta=0; the absolute mixed integral is bounded by

||v||_infinity int a V. Finally a(V-1)=m rho on B_R, so



    0=int eta V=m int rho v+int eta,

    int eta=0.                                         (3.4)



Thus zero mass has been derived for every field in the stated kernel

class. It was not stipulated by treating (1.3) as a constrained Hessian.



## 4. Height coordinate, exact tangent, and endpoint estimates



Let M=int rho. For 0<s<M define h(s)>0 uniquely by



    int min(rho(x),h(s)) dx=s.



Strict decrease and continuity give h(0+)=0, h(M-)=rho(0). For 0<r<R,

write s(r)=int min(rho(x),rho(r))dx. Then



    h(s(r))=rho(r), h'(s(r))=1/(omega_N r^N),

    s'(r)=omega_N r^N rho'(r)<0,

    h''(s(r))=-N/[omega_N^2 r^(2N+1)rho'(r)]>0.          (4.1)



All these functions are smooth on the open intervals. In particular h'

and h'' have strictly positive minima on each compact height interval.

This uses the derivative sign in (2.1a), not just strict order.



Define



    K_eta(r)=int_(B_r) eta,

    H(s(r))=K_eta(r)/(omega_N r^N).                       (4.2)



Eta and H are smooth for 0<r<R. Indeed a is smooth there by Section

2.1 and the positive base value. Localize (1.3) with nested cutoffs.

The remote part of a v is L1 and separated, hence smooth; the local

bounded source first gives a positive Holder gain. Multiplication by

the smooth a preserves local Holder regularity. The explicit incremental

lemma in Section 2.1, then its differentiated versions, gives every

interior order after finitely many steps at each order. This includes

the center. No derivative of a across R or global C1 Jacobi field is

assumed.



Differentiating the radial integral in (4.2), with H_r denoting the

derivative of H(s(r)), gives the exact tangent relation



    eta(r)=H(s(r))+(r/N)H_r(r).                          (4.3)



The use of an interior mean is consistent with height differentiation:

at fixed s the derivative of int min(rho_t,h_t(s)) is

int_(outside B_r)eta+|B_r|H; (3.4) converts it to (4.2).



Near R, zero mass and |eta|<=C a give



    |K_eta(r)|=|int_(B_R\B_r)eta|<=C(R-r)^m,

    |H(s(r))|<=C(R-r)^m<=C rho(r).                      (4.4)



Near the center both a and eta are bounded, a is bounded below positively,

and H is bounded by its mean formula. It follows, in particular, that

int_0^M h^(ell-3)H^2 ds is finite: near s=0 use H=O(h), and near s=M

the height stays positively bounded. Finiteness is not needed as a hidden

quadratic remainder; the proof below uses compact interior curves.



Choose 0<epsilon<R/8 and smooth radial cutoffs chi_epsilon, zero for

r<=epsilon and r>=R-epsilon, equal to one for

2epsilon<=r<=R-2epsilon, between zero and one, and with

|chi_epsilon'|<=C/epsilon. Set



    H_epsilon(s(r))=chi_epsilon(r)H(s(r)),

    eta_epsilon=chi_epsilon eta+(r/N)chi_epsilon' H.      (4.5)



Then H_epsilon is smooth and compactly supported in (0,M). Its induced

eta_epsilon has zero mass, because its radial primitive is

omega_N r^N chi_epsilon(r)H(s(r)), zero at both endpoints. Moreover



    ||eta_epsilon-eta||_a^2=O(epsilon^m)+O(epsilon^N)

                         ->0.                          (4.6)



For completeness, the discarded eta at the boundary contributes at most

C int_(R-2epsilon<|x|<R)a=O(epsilon^m). The derivative cutoff term is

supported where epsilon<=R-r<=2epsilon, with H=O(epsilon^m),

|chi'|=O(epsilon^(-1)) and 1/a=O(epsilon^(1-m)); its squared weighted

integral has exponent 2m-2+1-m+1=m. The radial volume factor is bounded

above and below there. Near zero, r chi' is bounded, H and eta are

bounded, 1/a is bounded, and the volume is O(epsilon^N). This proves

(4.6) without a stronger unweighted norm of eta. By (2.7),



    D(eta_epsilon)->D(eta),

    ||eta_epsilon||_a^2-D(eta_epsilon)->0.                (4.7)



## 5. The legal two-sided height curves and their actual derivatives



Fix epsilon, abbreviate H_epsilon by H_c, and set h_t=h+t H_c. On its

compact support, h',h'' have positive minima and H_c',H_c'' are bounded.

For some t_c>0, therefore, h_t'>0 and h_t''>0 for |t|<t_c. Outside that

support h_t=h. Thus it remains an increasing convex height function,

agreeing with the original at both endpoints. No t_c uniform in epsilon

is required. Define the reconstructed density by



    rho_t(x)=int_0^M 1_(|x|<(omega_N h_t'(s))^(-1/N))

                                    h_t'(s) ds.         (5.1)



Tonelli gives int rho_t=M exactly. The radii decrease from R to zero;

the latter endpoint follows from h'(s(r))=1/(omega_N r^N). Hence rho_t

is radial, nonincreasing, continuous, supported in the same B_R, and

bounded by int_0^M h_t'=rho(0). Its square root is a legal original

fixed-mass L2 intersect Lq0 competitor. These assertions also follow

from the reviewed DYY reconstruction interface, but the mass and bounds

are direct here.



All changes occur in a fixed radial annulus compactly inside B_R, for

|t| sufficiently small. Indeed outside the compact support of H_c' the

layer radii are unchanged. Above all modified radii there is no change;

below all of them the change integrates to t int H_c'=0. On the

intermediate annulus let s_t(r) solve



    h_t'(s_t(r))=1/(omega_N r^N).



The derivative in s is positively bounded there; implicit differentiation

is legitimate to every needed order, and (5.1) gives



    rho_t(r)=h_t(s_t(r)),

    dot rho_0=H_c-h'H_c'/h''=H_c+(r/N)(H_c)_r

              =eta_epsilon.                            (5.2)



The last equality uses (4.1). This family is twice differentiable as a

bounded density supported in that fixed annulus, and its acceleration

zeta_epsilon=ddot rho_0 is bounded with int zeta_epsilon=0. The exact

mass identity implies the last assertion by differentiation on the fixed

annulus. Thus no expansion across the singular boundary is being assumed.



## 6. The positive entropy Hessian excludes the q0>4 kernel



The density derivative of (1.4), on B_R, is



    F'[rho]=(ell/q0)rho^(ell-1)-(1/2)V=-1/2.             (6.1)



In the curves of Section 5 the density stays bounded away from zero on

the changing annulus, and the Riesz kernel is locally integrable. Ordinary

second differentiation of its local and bilinear terms is justified by

bounded compact majorants. Using int zeta_epsilon=0, (6.1) cancels the

entire acceleration term. Since 1/a=(ell-1)rho^(ell-2), the result is



    d^2/dt^2 F[rho_t]|_(t=0)

      =(1/2)[int eta_epsilon^2/a-D(eta_epsilon)].        (6.2)



For the height expression, layer cake gives the exact mass-M identity



    int rho_t^ell=ell int_0^M h_t^(ell-1)ds.             (6.3)



For example substitute the height into the superlevel formula and use

|{rho_t>h_t(s)}|=1/h_t'(s). Thus the second derivative of the entropy in

(1.4), whose coefficient is 1/q0=1/(2ell), is



    ((ell-1)(ell-2)/2) int_0^M h^(ell-3)H_epsilon^2 ds.  (6.4)



This factor retains the actual physical energy normalization.



The negative Riesz term -(1/4)D is convex in t on the same legal height

curve by the admitted non-strict DYY interaction interface, including

the accepted N2 correction stated in Section 1. Its exact geometry is

the convex normalized two-ball threshold integral as a function of the

two positive inverse volumes, including all tangencies. For N>=3 the

retained corrected coefficient is

C_N=N c_(N-1)/(2^(N-1)c_N), not its misprinted N^2-smaller value.

In the active lens its coefficient determinant is C_N^2 S^N/4>0,

S=(R+r+1)(-R+r+1)(R-r+1)(R+r-1). At N=2 the admitted direct disk

proof gives C_2=2/pi, coefficient determinant S^2/pi^2 and ACTUAL

Hessian determinant S^2/(16pi^2); global C1 matching pays all tangent

regimes. We use only non-strict convexity of the resulting interaction.



To expose the present threshold consumer, the reconstruction has ball

volume 1/h_t'(s). Therefore h_t'(s)1_(B_(r_t(s))) is a mass-one layer.

The interaction is the double integral over s1,s2 of the normalized

two-ball kernel integral, with affine inverse volumes h_t'(s_i). For

W=-I_alpha/2 let W_L=max(W,-L). It is a constant -L plus a positive

superposition int_0^infinity W_L'(b)1_(distance>b)db of threshold

kernels, with total weight L and W_L increasing to zero at infinity.

Each threshold interaction is convex; Tonelli applies to that finite

nonnegative weight, with the constant part harmless. As L increases,

the energies converge to -(1/4)D: all curve densities are uniformly

bounded and supported in B_R, and |W| is locally integrable. Passing

the non-strict convexity inequality to this finite limit is legitimate.

This checks the singular negative kernel without differentiating it

or importing a stationary-state hypothesis.



To verify its probability convention exactly, normalize rho_t/M and use height
bar h_t(s)=h_t(Ms)/M on (0,1). Its derivative is h_t'(Ms), so its layer

radii are unchanged and reconstruction gives precisely rho_t/M. The

interaction in (1.4) is M^2 times that of the probability density with

kernel W=-I_alpha/2. This positive factor preserves convexity. Apply

the theorem between the two legal endpoints t=+-t0 with 0<t0<t_c; the

intermediate height is exactly h_t. If they coincide the interaction

is constant. The finite-dimensional differentiation above proves the

interaction has a genuine second derivative at zero, so convexity makes

that derivative nonnegative. Consequently



    (1/2)[||eta_epsilon||_a^2-D(eta_epsilon)]

       >=((ell-1)(ell-2)/2) int_0^M

                                  h^(ell-3)H_epsilon^2 ds.       (6.5)



If eta were nonzero, its radial primitive and hence H would be nonzero

on some compact interior height interval. Choose a closed smaller

interval on which the positive integral of h^(ell-3)H^2 is c0>0.

For all sufficiently small epsilon the cutoff is one there. Since

ell>2, the right side of (6.5) is bounded below by the fixed positive

number (ell-1)(ell-2)c0/2. Its left side tends to zero by (4.7), a

contradiction. Thus eta=0, and (1.3) gives v=0.



This proves the assertion for every finite q0>4. It uses an explicit

quadratic lower bound along approximating legal directions. The incorrect

inference from strict convexity alone to a positive Hessian is absent.

At ell=2 the coefficient in (6.4) vanishes; the following argument is

needed at q0=4.



## 7. The q0=4 central subtraction and explicit extension



Now q0=4, m=1, rho=(V-1)_+, a=1_(B_R). Suppose h in X satisfies

h=I_alpha*(a h). To distinguish this field from the height function of

the previous sections, that height function is no longer used. Put



    Z=V-1, c=h(0)/Z(0), w=h-c Z,

    Z=I_alpha*(a Z)-1, Z(0)>0,

    w(0)=0, w=c+I_alpha*g, g=a w.                      (7.1)



The exterior limit of w is c; it is not assumed constant outside B_R.

The source g is real signed, bounded compact and in L1 intersect L2,

and may jump at the sphere. We make NO global C1 assertion about w.

Equation (7.1) gives a bounded continuous potential with exterior limit

c, and the direct local gain in Section 2.1 makes w smooth on each

side of R, including at the center. The low-alpha weighted extension

bounds below handle the sphere without a classical Jacobi derivative

there. The nonlinear base was proved C1 separately; its regularity

does not transfer to the indicator source.



Set s=alpha/2 and



    d_s=2^(2s-1)Gamma(s)/Gamma(1-s)>0,

    P_(s,y)(z)=Gamma(N/2+s)/(pi^(N/2)Gamma(s))

                y^(2s)(|z|^2+y^2)^(-N/2-s),

    Q_y(z)=A_alpha(|z|^2+y^2)^(-d/2).



The radial beta integral gives int P_(s,y)=1. Define U=P_(s,y)*w. The

exact Poisson–Riesz identity and its consequence are



    P_(s,y)*I_alpha=Q_y,

    U=c+Q_y*g.                                         (7.2)



Here is also a normalization check independent of any energy-solution

assumption. With Fourier convention hat f(xi)=int exp(-i x.xi)f(x)dx,

the Gaussian integral representation



    (|z|^2+y^2)^(-nu)

      =Gamma(nu)^(-1) int_0^infinity t^(nu-1)

                                    exp(-t|z|^2-t y^2)dt



and the Fourier transform of a Gaussian give, with the constants above,



    hat P_(s,y)(xi)=phi_s(y|xi|),

    hat Q_y(xi)=|xi|^(-alpha)phi_s(y|xi|),

    phi_s(t)=1/Gamma(s) int_0^infinity
                    u^(s-1)exp(-u-t^2/(4u))du.          (7.3)


These are tempered-distribution identities; their constants follow directly.
For P use nu=N/2+s in the Gaussian formula and substitute u=t y^2
in its Fourier parameter integral. For Q use nu=N/2-s and substitute
u=|xi|^2/(4t); its factor 4^s cancels 2^alpha, leaving
|xi|^(-alpha)/Gamma(s) times the same integral. The function phi_s
tends to one at zero by dominated convergence in (7.3). This also
checks the mass normalization of P and the original Riesz limit of Q.
Positive-kernel Tonelli first for |g|, and then
signed splitting, makes (7.2) a pointwise identity for y>0. Its absolute

convolutions are finite since I_alpha*|g| is bounded and P has mass one.



Direct differentiation, or (7.3), shows U solves



    U_rr+(N-1)U_r/r+U_yy+(1-alpha)U_y/y=0               (7.4)



for r>0,y>0. Differentiating Q gives the particularly useful exact normal

identity



    y^(1-alpha) U_y=-(1/d_s) P_(1-s,y)*g.              (7.5)



Indeed d A_alpha equals

2^(1-alpha)Gamma((N+2-alpha)/2)/(pi^(N/2)Gamma(alpha/2)),

which is 1/d_s times the normalization of P_(1-s,y). This verifies the
minus sign and every coefficient; the dual Poisson kernel also has mass
one, since 0<1-s<1.

The extension has the actual global weak meaning, including the sphere.
Since w is bounded uniformly continuous, the mass-one approximate identity
gives U(.,y)->w uniformly as y decreases to zero. Moreover (7.5) converges
to -g/d_s in L1(R^N), by the approximate-identity property for g in L1;
no sphere value of g is selected. For a smooth compact test psi on the
closed upper half-space, integrate the PDE on y>epsilon. The bottom term
is -int epsilon^(1-alpha)U_y(x,epsilon)psi(x,epsilon)dx. It converges
to (1/d_s)int g(x)psi(x,0)dx. The weighted energy proved independently
in Section 9 and Cauchy--Schwarz let the bulk integral converge, since
int y^(1-alpha)|grad psi|^2 is finite for alpha<2. Hence

    int_(y>0) y^(1-alpha)grad U.grad psi
                    =(1/d_s)int g(x)psi(x,0)dx.          (7.6)

Signed g and the nonzero constant c are allowed. Constants contribute
zero gradient; no vanishing exterior constant or physical potential-L2
condition was assumed in obtaining either the weak equation or trace.


## 8. Trace bounds, differentiated Hamiltonian, and the sphere jump



For every 0<y<=1, the exact dual normal formula (7.5) gives



    |U_y(x,y)|<=||g||_infinity y^(alpha-1)/d_s.



For alpha<1 differentiate Q_y for y>0 and integrate its absolute

gradient against the bounded signed source:



    |grad_x U(x,y)|

      <= d A_alpha |S^(N-1)| ||g||_infinity

           int_0^infinity t^N(t^2+y^2)^(-(N-alpha+2)/2)dt

      = C ||g||_infinity y^(alpha-1).                   (8.1a)



The rescaled integral is finite since the endpoint powers are t^N

at zero and t^(alpha-2) at infinity. At alpha=1 the latter diverges

logarithmically; split |x-z|<1 and its complement instead. The first

piece is bounded by

C||g||_infinity int_0^1 t^N(t^2+y^2)^(-(N+1)/2)dt

<=C||g||_infinity(1+|log y|). On the complement |grad Q_y|<=C,

so its contribution is <=C||g||_1. In all cases the bound is uniform

in x, including the center and points on the sphere. Consequently



    y^(1-alpha)(|grad_x U|^2+|U_y|^2)

      <=C y^(alpha-1)               (0<alpha<1),

      <=C(1+|log y|^2)              (alpha=1).           (8.1b)



Both are integrable at zero for every fixed alpha>0. This replaces

the invalid low-alpha bounded-Jacobi-gradient shortcut. For y>=1,

first Poisson derivatives have L1 norm O(y^(-1)), directly by scaling

the explicit kernel. Convolution with bounded w gives the integrable

weighted bound C y^(-1-alpha). Hence



    E_H(r)=(d_s/2) int_0^infinity

                        y^(1-alpha)(U_r^2-U_y^2)dy       (8.2)



is finite and continuous on the whole closed radial half-line. For

each y>0 the extension is smooth in x; the displayed radius-independent

majorants permit dominated convergence through R and at zero. This is

energy continuity, not normal-trace convergence across a jump.



We next justify differentiation of (8.2) away from R. The field w is

smooth locally there by the direct nested-cutoff Riesz gains of Section

2.1, now applied with a constant coefficient on each side; the exterior

remote source is smooth directly. Fix a compact radial

interval J in (0,infinity) avoiding R. Localize w for the horizontal

derivatives of P*w and g for the dual convolution in (7.5). On the

local part transfer derivatives to their smooth compact cutoffs; on

the remote part distances are bounded below. These give, for 0<y<=1,



    |U_r|+|U_rr|<=C_J,

    |U_y|+|U_ry|<=C_J y^(alpha-1).                      (8.3)



For clarity, the remote derivative of P_(1-s,y)*g is O(y^(2-alpha));

its local derivative is bounded. Multiplying by y^(alpha-1) in (7.5)

proves the second line. The remote horizontal derivatives of P_(s,y)

are O(y^alpha), with bounded local derivatives. Thus the differentiated

energy integrands at zero are bounded by C_J(y^(1-alpha)+y^(alpha-1)).

At infinity first and second Poisson derivative L1 norms are

O(y^(-1)) and O(y^(-2)), giving C y^(-2-alpha). This pays ordinary

differentiation under the improper integral in (8.2).



The normal identity gives y^(1-alpha)U_y->-g/d_s locally away from R,

while U_r->w' locally there by the cutoff approximate-identity

argument. The compact local piece of w is smooth; the remote piece is

bounded and its differentiated Poisson integral is O(y^alpha).

Thus no global gradient of w is used. At infinity y^(1-alpha)U_r U_y->0
by the first derivative
bounds. Substitute (7.4) into the derivative of (8.2), integrate by

parts on epsilon<y<L, and pass to the endpoints using these bounds:



    E_H'(r)=-d_s(N-1)/r int_0^infinity y^(1-alpha)U_r^2dy

                       -g(r)w'(r).                    (8.4)



In particular, the bottom boundary product contributes -g w', with

the sign in (7.5). Define on each open side of R



    Phi(r)=E_H(r)+a(r)w(r)^2/2.



Because a is constant there and g=a w, (8.4) gives



    Phi'(r)=-d_s(N-1)/r int_0^infinity

                                      y^(1-alpha)U_r^2dy<=0.       (8.5)



At the sphere E_H and w are continuous, and a drops by exactly one:



    Phi(R+)-Phi(R-)=-w(R)^2/2<=0.                       (8.6)



This is the radial one-dimensional jump, with no added surface-area

factor. It makes Phi globally nonincreasing when its one-sided values

are included. The coefficient (N-1)/r in (8.5) is obtained directly

from the radial PDE. A retained intermediate CGHMV display omits it

before its next display restores it; that intermediate line is not

used here. Neither a continuous-coefficient crossing formula nor a

vanishing value of w on the sphere was assumed.



## 9. Actual finite homogeneous extension energy and the infinity limit



No unweighted L2 assumption on I_alpha*g is needed. At N=2,alpha=1
a nonzero source mass would give an r^(-1) tail and a logarithmically
divergent L2 norm. The finite Fourier quantity used here is instead


    int_(R^N) |xi|^(-alpha)|hat g(xi)|^2 dxi<infinity.   (9.1)



For |xi|<1 use |hat g|<=||g||_1, and the radial integral is

int_0^1 t^(N-1-alpha)dt=1/(N-alpha). For |xi|>=1 use g in L2 and

|xi|^(-alpha)<=1. Thus (9.1) holds exactly under N>alpha; in dimension

two the denominator is 2-alpha, not 2-2alpha.



The multiplier in (7.3) satisfies


    phi_s''+(1-alpha)phi_s'/t-phi_s=0,

    phi_s(0)=1, lim_(t->0)t^(1-alpha)phi_s'(t)=-1/d_s,

    phi_s,phi_s' decay exponentially at infinity.



Here these facts need no unproved special-function asymptotic. Differentiate
the Gaussian integral for t>0. Integration of
partial_u[u^(s-1)exp(-u-t^2/(4u))] is zero at its endpoints and gives
the displayed ODE. In the derivative integral substitute u=t^2/(4v):

    t^(1-2s)phi_s'(t)
      =-2^(1-2s)/Gamma(s) int_0^infinity
                      v^(-s)exp(-v-t^2/(4v))dv
      ->-2^(1-2s)Gamma(1-s)/Gamma(s)=-1/d_s.

Dominated convergence is valid since 0<s<1. For t>=1 split the
exponential into two equal factors and use u+t^2/(4u)>=t. The remaining
integral bounds phi_s by C exp(-t/2), and phi_s' by C t exp(-t/2);
the derivative's small-u singularity is controlled by exp(-1/(8u)).
This proves the required decay. Multiplying the ODE by phi_s and
integrating by parts on finite intervals, then using these endpoint
limits and monotone convergence of the nonnegative integrand, yields


    int_0^infinity t^(1-alpha)(phi_s'^2+phi_s^2)dt=1/d_s.           (9.2)



For a potential with Fourier transform cut to an annulus

epsilon<|xi|<L, Plancherel, (7.3), and t=y|xi| therefore give its

weighted extension-gradient energy. Letting the cutoffs exhaust all

frequencies results in the exact identity for the actual U of (7.2):



    int_(R^N) int_0^infinity y^(1-alpha)|grad U|^2 dy dx

       =1/[d_s(2pi)^N] int_(R^N)

                             |xi|^(-alpha)|hat g|^2 dxi<infinity. (9.3)



Here is the limiting justification. Each frequency-truncated potential

is L2, so its calculation is legitimate. By (9.1) the corresponding

gradients are Cauchy in the weighted L2 space, since their difference

has the same formula with the difference of cutoff multipliers.

The truncated potentials converge to I_alpha*g in distributions:

near xi=0 local integrability uses N>alpha and bounded hat g; at

infinity a Schwartz test and g in L2 suffice. Their extensions and

gradients likewise converge distributionally on every compact subset

with y>0 to Q_y*g and its derivatives, by (7.3). Thus the weighted

L2 limit is the actual gradient. The isometric energy limit proves

(9.3). The constant c has zero gradient and is added after this

argument. No Fourier L2 norm is assigned to that constant or to the

uncut potential.



Radial integration in (9.3) includes the precise factor



    |S^(N-1)| int_0^infinity r^(N-1)

          int_0^infinity y^(1-alpha)(U_r^2+U_y^2)dy dr.



Since r^(N-1)>=1 for r>=1, it controls int_1^infinity |E_H(r)|dr.

The local a w^2 term is bounded compact, so Phi belongs to

L1((1,infinity),dr). A monotone finite real function in this space

must have limit zero; a nonzero or infinite limit would contradict

absolute integrability. Consequently



    lim_(r->infinity)Phi(r)=0.                          (9.4)



The vanishing of a outside B_R alone would not prove this limit.



## 10. The center, strict dissipation and the N=2 conclusion



For each y>0 smooth radial symmetry gives U_r(0,y)=0. Dominated

continuity of E_H, already established in Section 8, and w(0)=0 give



    Phi(0)=-(d_s/2) int_0^infinity

                                  y^(1-alpha)U_y(0,y)^2dy<=0.     (10.1)



Combining (8.5)–(8.6), (9.4), and (10.1),



    0>=Phi(0)>=Phi(r)>=0,



including both one-sided sphere values. Thus Phi vanishes identically.

Since N-1>0, (8.5) makes U_r(r,y)=0 for every r>0 different from R

and every y>0: its squared integral vanishes and the derivative is

continuous for positive y. Smoothness in the open upper half-space

extends this through R and to the center. Hence U is constant in x

for each y; its Poisson trace makes w constant in x, and w(0)=0

makes w=0. Finally (7.1) gives h=cZ, while h tends to zero and Z

tends to -1. Therefore c=0 and h=0. This proves (1.3) at q0=4.



Every dimension and exponent restriction is explicit. N>alpha pays

the Riesz normalization and low-frequency homogeneous energy. The

regular-window condition alpha+m>1 pays C1 of the nonlinear base and,

when m<1, the radial L^z coefficient interval (2.5b). At q0=4 it holds

automatically for every alpha>0. The horizontal small-height bounds

use alpha<1 or the separate logarithmic alpha=1 split; the vertical

square needs alpha>0. The off-sphere differentiated energy needs only

0<alpha<2. N>=2 supplies N-1>0, which equals one at N=2. There is no

N-2 division, N>=3-only embedding, or physical potential-L2 hypothesis.

The proof asserts nothing at N=1, alpha=0, or alpha+m<=1 for m<1.



## 11. Exact output, dependency direction and author verification



For every fixed N>=2,0<alpha<=1,finite q0>=4 with alpha+m>1, the

actual centered original p2 base has bounded compact density, V in C1,

V'(r)<0 for every r>0, and the precise boundary comparabilities (2.3).

Its singular radial coefficient has finite bounded potential by (2.6),

T0 maps X compactly to X, and every v in X satisfying v=T0v is zero.

Both q0>4 and the indicator q0=4 case have been proved in this component,

including N=2, by the actual arguments above. No unproved uniform gap

as q0 approaches four was used.



The actual-family consumer must separately prove bounded height, moving

norm/quotient compactness, both physical scales, uniform C1 convergence,

actual inverse Jacobians, L1/L^z secant control, and full pair-operator

norm convergence. It may consume the base slope and the exclusion of a

norm-one real C0_rad limiting kernel. We do not consume that forthcoming

consumer, so the base and kernel arguments do not form a cycle. The two

authors coordinated identical elementary increment estimates; each text

proves its required version. The present component does not imply any

uniform left-p2 width by itself and is not a new public sublemma stage.



The selected input snapshot `anchor-kernels-inputs-before.json` was taken

at 2026-09-11T20:13:54.658892+00:00, AFTER the disclosed present selected

reading and BEFORE writing this component. It binds 24 immutable objects.

The exact declaration/contract, source-applicability/reuse prose, actual

independent source report, entry semantics, p2 consumer/interface, accepted

N2 geometric proof and verdict, and full low-alpha q4 T0 were read in this

turn. The UL alpha>1 component was read in selected chunks, with its prior

authorship and complete reading disclosed; it supplies reusable manuscript

calculations only, not accepted mathematical credit outside its scope.

Some initial tool displays were truncated; omitted source prose was then

recovered by targeted reads. The DYY (2.11), Proposition 4.5 statement and

threshold consumer, and the CGHMV Poisson/normal constants were checked

at their actual pinned extraction loci. PDFs are byte-bound, not newly

rendered. This is not a fresh whole-primary-proof or transitive-closure

review. No new external theorem or search is imported.



The adjacent author-checks file records the mathematical checks and the

actual selected-input/output readback. It is author verification, not

independent acceptance. All old files and canonical state remain untouched.

The parent remains OPEN at Stage B until its original obligations and

independent reviews are complete, with the explicit stop BEFORE Stage C.

