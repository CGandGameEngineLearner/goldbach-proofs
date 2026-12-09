> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Critical alpha-zero rigidity to the left of p=2: joined author proof

CANDIDATE_COMPLETE_PROOF. Author: `项目内部记录`, with the explicitly attributed prior component authors and reviewers. 2026-09-11. This is source-dependent Stage B authorship awaiting a separate complete nonauthor proof review. Parent OPEN; no Lean, Stage C, novelty, publication or knowledge-reception credit.

The exact unchanged declaration is `statement-proposed-v2.md`, SHA256 `37943E1CBFC5B109B0A8932866363A255034F40DD85DFB586427173CB2560F3C`, 5561 bytes. The actual entry report, source qualifications, fidelity report and final receipt have been read and their assigned hashes checked. Its verdict is PASS_SOURCE_APPLICABILITY_COVERAGE_STATEMENT_FIDELITY_ENTRY. This clears proof entrance; it is not a verdict on this manuscript. The old pending-source language in the preserved component notes and proof-plan is historical.

The author's earlier v1 statement-only reading was fresh-context blind; its v2 clarification was a same-reader follow-up. The subsequent dependency plan and this proof are explicitly source-exposed authorship. Neither is an independent proof review, and neither changes the preserved blind-reading chronology.

## 1. Exact theorem, admitted interfaces, and notation [D0]

Fix an integer N>=1. Write S=|S^(N-1)|, including S=2 for N=1, omega=S/N, nu=N/2, and kappa=-(psi(nu)+psi(1))/2-log2. All physical integrals are Lebesgue integrals on R^N. For real functions define, whenever finite,

    H(f,g)=int_(0<|z|<1)|z|^(-N)
                 int [f(x-z)-f(x)][g(x-z)-g(x)] dx dz,
    T(f,g)=int_(|z|>1)|z|^(-N) int f(x)g(x-z) dx dz,
    J(f,g)=kappa int fg-H(f,g)/(2S)+T(f,g)/S.

Use H(f), T(f), J(f) for the diagonal expressions. H(f) is allowed to be infinite before membership in its form domain is established. On

    M_m={f>=0 measurable: int f^m=int f^2=1}, 1<=m<2,

the far form is finite: at m=1 use correlation L1 and the bounded far kernel; at 1<m<2 use Young with correlation exponent m/(2-m) and dual exponent m/[2(m-1)]>1 for the far kernel. Set J(f)=-infinity when H(f)=infinity, and J_m=sup_(M_m)J. A centered radial maximizer below always means radial nonincreasing about the origin and maximizing over this FULL class.

We use the following already reviewed results, at their exact admitted scopes.

**Q2P.** For every fixed N>=1 and p>1, with m=2/p, q=2p, J_m is finite real and attained by at least one centered radial global maximizer. For every 0<alpha<min(N,N(p-1)), original nonnegative ground states exist, and every such state has a decreasing center. For every alpha_j->0+, every choice of those states and every such centering, the normalized densities have a subsequence converging strongly in the two declared density powers to a centered radial full-class maximizer; the corresponding roots converge in L2 and L^(2p). The original predicate is stated again in Section 16. This is `../critical-alpha-zero-q2p/proof-v1.md`, SHA256 `1342F85CB566A0BC0318F8F0689AFDA4C64A24885E97F6BC13FD558141164CC7`, with actual proof review and acceptance bound in the author input receipt. Its proof supplies the exact finite-form scaling used below.

**P2.** For m=1 there is exactly one centered radial global maximizer f_* in the full M_1; it has finite H. Put J_1=J(f_*). This is the reviewed `../critical-alpha-zero-p2-rigidity/proof-v1.md`, SHA256 `2D5B746920FEC2DAB21A971A2E52AFCBDD4BDDD35C815C5EBD48C9A21FA27322`. No support, regularity, nearby-m uniqueness or nondegeneracy is imported from it.

**Scalar string interface.** The narrowly admitted Kwaśnicki--Mucha Theorem 3.1 and Appendix A supply the generalized-string correspondence and scalar minimizing inequality for the complete Bernstein function constructed in Section 9. Exact conventions and corrections are implemented in Section 11 and Appendix A. This is not a direct import of their Euclidean nodal theorem.

**Physical regularity interface.** The narrowly admitted Feulefack--Jarohs--Weth Corollary 1.4 gives a bounded continuous representative, zero on the boundary and exterior, for EVERY weak logarithmic Dirichlet eigenfunction in the full finite-near-form space on a ball, for N>=1. Its exact form match is checked in Section 10. All source qualifications in the entry's `source-applicability-details.md`, SHA256 `86652E7CAD94BA49AC4B2D5CF0D363F325F809BE64553E2B30DE7094EFCE03EE`, are binding; Appendix A records their restricted uses.

The scalar Krein foundation, standard closed-form representation/spectral calculus, the analytic Pick characterization of complete Bernstein functions, elementary Fourier/Hilbert-space facts and planar Jordan separation are named general mathematical inputs. Source admission does not mean a foundation-free reproof. All new nonlinear, radial algebra and extension consumers are proved below rather than assumed from a T0 or PASS label.

We will prove that there exists one eta_N in (0,1/3), before all maximizer choices, such that every 1<=m<1+eta_N has exactly one centered radial full-class maximizer. Then we prove precisely the fixed-p original-state whole-sequence conclusions of the declaration.

## 2. Global normalization, full support at m>1, and the weak Euler identity [D1]

For nonzero nonnegative g with A=int g^m>0, B=int g^2>0 and finite near form, set

    c=(A/B)^(1/(2-m)), d^N=1/(c^2 B), g_new(x)=c g(x/d).

Then int g_new^m=int g_new^2=1. The exact finite-form scaling is

    J(c g(./d))=c^2 d^N[J(g)+B log d].                 (2.1)

It follows either from the finite Gamma-normalized Riesz expansion in Q2P or directly by moving the unit cutoff through a finite annulus; this annulus is controlled by ||g||_2^2. Thus scaling preserves finite H. Full-class maximality is equivalent to the legal comparison

    Psi_m(g):=J(g)/B + m log B/[N(2-m)]
                           -2 log A/[N(2-m)] <= J_m. (2.2)

Let 1<m<2 and let f be ANY centered radial global maximizer. Its H is finite because J_m is real. Suppose f vanished outside a finite ball. Choose a nonzero nonnegative smooth bump phi in a separated annulus. Then

    A(f+t phi)=1+t^m A(phi), B(f+t phi)=1+t^2 B(phi),
    J(f+t phi)=J_m+2t J(f,phi)+t^2J(phi),
    J(f,phi)=(1/S)int int f(x)phi(y)|x-y|^(-N)dxdy>0.

The separated cross integral is finite since f is locally L1. Near increment polarization and the far term give its displayed sign. For t>0 small the normalization changes are O(t^m)+O(t^2)=o(t), while the gain is strictly linear, contradicting (2.2). Hence f has no finite essential support endpoint. Radial nonincrease implies a positive essential lower bound on every fixed compact ball: take its positive finite value at a larger positive radius. This is profile- and radius-dependent; no uniform lower bound is assumed.

Every real compact smooth phi therefore allows both signs of f+t phi for small |t|. Differentiating (2.2), using Lm differentiability, L2 differentiability and the finite near cross form, gives

    J(f,phi)=lambda_m int f^(m-1)phi+mu_m int f phi,
    lambda_m=m/[N(2-m)], mu_m=J_m-lambda_m.          (2.3)

No pointwise equation on rough f is inferred. Put, for smooth compact phi,

    Lphi(x)=kappa phi(x)
      +(1/S)int_(|z|<1)[phi(x-z)-phi(x)]|z|^(-N)dz
      +(1/S)int_(|z|>1)phi(x-z)|z|^(-N)dz.          (2.4)

The near integral is absolutely bounded by a first derivative; the far term is bounded and O(|x|^(-N)) outside a large ball. Thus Lphi belongs to L^a for every 1<a<=infinity. Holder against f in Lm, the increment bound ||phi(.-z)-phi||_(m')<=|z|||grad phi||_(m'), and the far convolution bound justify absolute Fubini and

    J(f,phi)=int f Lphi,
    L(phi(./R))(x)=(Lphi)(x/R)+(log R)phi(x/R).    (2.5)

The covariance retains the intermediate annulus when the cutoff moves from 1 to 1/R; its weighted measure is S log R, with positive sign. These arguments use no prior L1 membership of f.

## 3. Uniform tails and all-choice compactness as m -> 1+ [D2]

Restrict temporarily to 1<m<=4/3. Interpolation gives ||f||_(4/3)<=1, so Young and the fixed far-kernel L2 norm give

    0<=T(f)<=sqrt(S/N).

The centered volume-one ball indicator b belongs to every M_m and has finite H: its translated symmetric difference is O(|z|) near zero. Let J_b=J(b). Then

    J_b<=J_m<=kappa+1/sqrt(NS),
    1/N<=lambda_m<=2/N, |mu_m|<=C_N, H(f)<=C_N.    (3.1)

Throughout this section constants depend only on N and fixed test choices, not on the chosen maximizer.

Choose one nonnegative smooth radial phi, equal to one on B_2 and supported in B_3. Its L4 and Linfinity norms, and those of Lphi, bound their L^(m') norms uniformly because m'>=4. Insert phi_R=phi(./R) in (2.3)-(2.5). For R>=2,

    lambda_m int f^(m-1)phi_R
      <=R^(N/m')[L0+(log R+C_N)P0],
    lambda_m omega(2R)^N f(2R)^(m-1)
      <=lambda_m int f^(m-1)phi_R.

Consequently, for a.e. r>=4,

    f(r)^(m-1)<=C(1+log r)r^(-N/m)
                 <=Q(r):=C(1+log r)r^(-3N/4).    (3.2)

Choose fixed D and R0>=4 such that Q(r)<=D r^(-N/2) for r>=4 and Q(r)<=theta=1/2 for r>=R0. With K=1/(m-1), for m<=5/4 (K>=4), retain K while splitting four spatial powers:

    f(r)<=Q(r)^K<=theta^(K-4)D^4 r^(-2N), r>=R0,
    int_(|x|>R) f <=theta^(K-4)D^4(S/N)R^(-N), R>=R0. (3.3)

The core Holder bound is at most max(1,|B_R0|^(1/5)), so all such actual maximizers have uniformly bounded L1 mass. This is a conclusion for actual maxima; M_m alone would not supply it.

Their masses tend to one uniformly as m->1+. For any H0>1, the region f>H0 contributes at most H0^(-2/3)+H0^(-1) to int(f^m+f), by int f^2=1. On B_R0 with f<=H0, z^m->z uniformly on [0,H0]. Outside B_R0, f<1 and |f^m-f|<=f, whose integral tends to zero by (3.3). First let m->1 and then H0->infinity. This proves

    int |f^m-f|->0, int f->1.                     (3.4)

Let m_j->1+ be any sequence and choose arbitrary centered radial global maximizers f_j. Radial integration gives

    f_j(r)<=min((omega r^N)^(-1/m_j),(omega r^N)^(-1/2)). (3.5)

Helly and diagonal selection on positive radial annuli yield a.e. convergence to radial nonincreasing f. For each delta>0, (3.5) supplies an integrable square majorant outside B_delta; its tail uses m_j<=4/3. Thus convergence is strong L2 there. A weak L2 subsequence has the same f; Fatou gives ||f||_2<=1.

To exclude a central spike, set e_j=f_j-f. For fixed z!=0 choose delta<|z|/3. The core part of e_j and its z-translate have disjoint supports, while the exterior part tends to zero in L2. Hence <e_j,e_j(.-z)>->0. Weak convergence removes the mixed pairings with f, and

    corr_(f_j)(z)->corr_f(z),
    ||f_j(.-z)-f_j||_2^2 ->2-2corr_f(z).           (3.6)

If ||f||_2^2<1, continuity of L2 translations makes the latter limit bounded below by a positive constant for all sufficiently small |z|. Fatou in the uniform H bound (3.1) would force int_0^delta dr/r<infinity, a contradiction. Therefore ||f||_2=1 and convergence is strong L2 globally. Fatou gives finite H(f). Core Cauchy--Schwarz and (3.3) give strong L1; (3.4) yields int f=1. Moreover f=0 a.e. outside B_R0.

Use P2 only at m=1 to denote the unique centered radial full-class maximizer by f_*. Since f_* in L1 intersect L2,

    A_m=int f_*^m->1,
    g_m(x)=A_m^(1/(2-m)) f_*(x/d_m),
    d_m^N=A_m^(-2/(2-m)),
    J(g_m)=J_1-2log A_m/[N(2-m)] ->J_1.           (3.7)

This is a legal finite-form M_m trial by (2.1), so liminf J_m>=J_1. On a selected limit f above, strong L1/L2 implies strong L4/3; Young gives convergence of correlations in L2, hence T(f_j)->T(f). The negative sign of H and Fatou give limsup J_(m_j)<=J(f)<=J_1. Thus f attains J_1 and equals f_* by P2. Applying this argument to every subsequence proves, for EVERY maximizer choice,

    f_m->f_* strongly in L1 and L2, J_m->J_1,
    lambda_m->1/N, mu_m->mu_*:=J_1-1/N.            (3.8)

The same tail establishes that f_* has finite essential radial support B_R*, with 0<R*<=R0. Its nonzero mass ensures positive radius, and radial nonincrease gives a positive essential lower bound on every B_r, r<R*. No support assertion was imported from P2. No monotonicity of m_j was used.

## 4. Distinct normalized pairs: coercivity and signed compactness [D3]

Suppose m_j=1+epsilon_j->1+ and at each j there are distinct centered radial global maximizers f_1j,f_2j in the SAME M_mj. Put

    Z_j=||f_1j-f_2j||_2>0, h_j=(f_1j-f_2j)/Z_j,
    a_j=(f_1j^epsilon_j-f_2j^epsilon_j)/(f_1j-f_2j).

At equality of the two positive values define a_j=epsilon_j f_1j^(epsilon_j-1). Their positivity and finiteness hold a.e. away from the irrelevant origin. Thus a_j>0 a.e. Each h_j has finite near form and finite L1/L4/3, initially without uniform bounds.

Apply (2.2) to (1-t)f_1+t f_2 and (1-t)f_2+t f_1 for 0<=t<=1. These curves are nonnegative finite-form competitors, and right derivatives at zero are <=0. Lm differentiation and near increment Cauchy--Schwarz are legitimate. Writing delta=f_1-f_2, subtraction of their derivatives gives

    X_j^2:=lambda_j int a_j h_j^2 <=J(h_j)-mu_j.   (4.1)

Indeed the two brackets J(f_i,delta)-mu int f_i delta-lambda int f_i^epsilon delta have signs >=0 and <=0 respectively. The multiplier is common because both values are J_m. Holder bounds int f_i^epsilon f_k<=1, so the positive cross-difference integral defining X_j is finite before estimates use it. No global rough Euler test has been taken, and no rate relating Z_j to epsilon_j is needed.

The decreasing derivative of t^epsilon gives

    a_j>=epsilon_j max(f_1j,f_2j)^(epsilon_j-1),
    v_j:=(lambda_j a_j)^(-1)
         <=N K_j max(f_1j,f_2j)^(1-epsilon_j), K_j=1/epsilon_j.

For K_j>=6, (3.2) implies, on r>=R0,

    v_j(r)<=N K_j theta^(K_j-5)D^4 r^(-2N).       (4.2)

Hence eta_j^2=int_(|x|>R0)v_j->0 and b_j=esssup_(|x|>R0)v_j->0. Weighted Cauchy--Schwarz and the unit L2 norm of h_j yield

    ||h_j||_1<=|B_R0|^(1/2)+eta_j X_j,
    int_(|x|>R0)|h_j|<=eta_j X_j,
    int_(|x|>R0)h_j^2<=b_j X_j^2.                 (4.3)

The signed far form obeys

    |T(h_j)|<=sqrt(S/N)||h_j||_(4/3)^2
             <=sqrt(S/N)||h_j||_1||h_j||_2.

Together with bounded mu_j, (4.1) gives

    X_j^2+H(h_j)/(2S)<=C0+C1|B_R0|^(1/2)+C1 eta_j X_j.

Scalar Young absorption proves uniform bounds on X_j, H(h_j), and ||h_j||_1. Formula (4.3) provides BOTH spatial tails; radiality of a signed h_j would not by itself do so.

Use the unitary Fourier transform with phase exp(-i x dot xi). Plancherel and nonnegative Tonelli give for any L2 function, including infinite H,

    H(v)=int M_N(xi)|vhat(xi)|^2 dxi,
    M_N(xi)=2int_(|z|<1)(1-cos(xi dot z))|z|^(-N)dz. (4.4)

On the spherical cap |omega_1|>=1/2 let its measure be gamma_N>0; in N=1 it consists of both points of S^0. Integration by parts bounds |int_1^a cos u du/u|<=3. Restricting the radial integral to this cap, and enlarging a constant below frequency 2, gives

    M_N(xi)>=2gamma_N log(2+|xi|)-C_N.             (4.5)

Thus the L2 Fourier tail is uniformly O(1/log(2+M)). Let P_M be Fourier projection onto B_M and C_R multiplication by 1_B_R. Then

    ||h_j-P_M C_R h_j||_2
      <=||(1-P_M)h_j||_2+||(1-C_R)h_j||_2.

The first term is small with M; the second is uniformly small with R, using (4.3) for late j and ordinary tails for finitely many early j. P_M C_R is Hilbert--Schmidt: its kernel is the L2 inverse transform of 1_BM, translated and restricted in the second coordinate to B_R. It is therefore compact, by finite simple-kernel approximation. Passing to a subsequence,

    h_j->h strongly in L2, ||h||_2=1, H(h)<infinity.

The limit is radial. Formula (4.3) gives h=0 off B_R0 and vanishing exterior L1 error; core Cauchy--Schwarz proves h_j->h in L1 also.

## 5. Actual support, interior equation and both moments [D4]

Let w_ij=f_ij^epsilon_j. For a smooth compact phi supported in |x|>R*, (2.3), (3.8) and bounded Lphi show

    int w_ij phi ->int W phi,
    W(x)=(N/S)int_(B_R*)f_*(y)|x-y|^(-N)dy.       (5.1)

This is distributional convergence obtained from the genuine Euler identities, not a pointwise assumption. Separation and mass one make W smooth and radial outside R*, and

    W'(r)=-(N^2/S)int f_*(y)(r-y_1)|r e_1-y|^(-N-2)dy<0. (5.2)

For R*<a<b, radial order bounds f_ij(b) by its average on a<|x|<b, which tends to zero. Consequently w_ij<=1 eventually outside b. This implies W<=1 there; strict decrease gives 0<W(r)<1 for EVERY r>R*, without assigning a boundary value at R*.

The monotone radial w_ij converge uniformly to W on compact separated annuli: squeeze their values between normalized smooth shell averages on either side, use (5.1) and continuity of W, and then a finite grid with monotonicity. For any delta>0, it follows that there is theta_delta<1 with

    f_ij(r)^epsilon_j<=theta_delta, r>=R*+delta

for both i and late j. On a bounded exterior annulus this bounds v_j by N K_j theta_delta^(K_j-1). Beyond a fixed R1>=max(R0,R*+delta), combine it with four powers of Q in (3.2):

    v_j(r)<=N K_j theta_delta^(K_j-5)D^4 r^(-2N).

Both the integral and essential supremum of v_j over the entire exterior of B_(R*+delta) tend to zero. The already bounded X_j and weighted estimates (4.3) force both h_j tails to disappear there. Hence h=0 a.e. off the ACTUAL closed ball B_R*.

On every B_r, r<R*, positive limiting mass in a larger interior annulus and radial order give f_ij>=c_r>0 for late j. Thus

    0<a_j<=epsilon_j c_r^(epsilon_j-1)=O_r(epsilon_j).

Subtract the two compact smooth-test Euler identities and divide by Z_j. Strong L1 against bounded Lphi and the last estimate prove

    J(h,phi)=mu_* int h phi, phi in C_c^infinity(B_R*). (5.3)

Equal L2 normalizations give int(f_1j+f_2j)h_j=0, hence by strong L2

    int f_*h=0.                                  (5.4)

Equal L^mj normalizations instead give int b_j^norm h_j=0, where

    b_j^norm=int_0^1[(1-t)f_2j+t f_1j]^epsilon_j dt. (5.5)

On B_r, f_ij^epsilon_j->1 in L2. To check unbounded central heights, split at H0>max(1,c_r): on c_r<=f_ij<=H0 the convergence is uniform, while for epsilon_j<=1/4 the squared error above H0 is at most

    2H0^(-2+2epsilon_j)int f_ij^2
       +2H0^(-2)int f_ij^2 <=4H0^(-3/2).

Let j then H0 tend to infinity. Since b_j^norm lies between the endpoint powers, it also tends to one in L2(B_r). For every |x|>=R*/2 the radial unit-L2 bound provides a common finite upper bound for f_ij and hence for b_j^norm. Strong L1 of h_j therefore bounds the outer part of (5.5), in the limit, by C int_(|x|>=r)|h|. This tends to zero as r increases to R*, because h is supported on the ball and its sphere has measure zero. The inner integral tends to int_Br h by strong L2. Consequently

    int h=0.                                    (5.6)

This pays both moments, including the boundary and far contribution.

## 6. All physical ball form tests are legal [D4]

Let D_R be the real L2 functions zero a.e. off B_R with finite H, with squared norm ||v||_2^2+H(v). We prove C_c^infinity(B_R) is dense in D_R. Mollification converges in this norm: for every z its increment error tends to zero in L2 and is bounded in squared norm by 4||v(.-z)-v||_2^2, so dominated convergence applies in the finite near integral.

For 1/2<=s<1, set v_s(x)=v(x/s). Direct change of variables gives

    H(v_s)=s^N int_(|z|<1/s)|z|^(-N)||v(.-z)-v||_2^2 dz
       <=s^N[H(v)+4S log(1/s)||v||_2^2].          (6.1)

Dilation is uniformly bounded in the form norm near one. For smooth compact v it converges strongly in that norm since the L2 and gradient L2 differences tend to zero and H(w)<=S||grad w||_2^2/2. Apply this estimate only to smooth approximants; a three-term argument using the uniform dilation bound proves v_s->v for arbitrary v in D_R. Contract its support into B_sR and then mollify at radius less than (1-s)R/2. This proves the asserted ball density for every N>=1, with no boundary trace assumption.

On D_R, J is continuous in this norm. The near pairing uses Cauchy--Schwarz, and the far pairing is bounded by ||v||_1||w||_1<=|B_R|||v||_2||w||_2. The local term is L2-continuous. Equation (5.3) therefore extends to EVERY real v in D_R*:

    J(h,v)=mu_* int hv,
    J(h)=mu_*, J(h,f_*)=0.                        (6.2)

The last equalities use ||h||_2=1 and (5.4), and f_* in D_R*. Thus h is a physical full-form ball eigenfunction, not merely a radial or interior distributional mode. These equations will separately permit the physical regularity import and the exact nonlinear self-test.

## 7. The maximal radial regional form and its actual spectral basis [D5]

For the moment fix any R>0. For radial g supported on B_R set x=r^2/R^2 and g(r)=u(x). Let H_nu=L2((0,1),w dx), w=x^(nu-1), and distinguish the volume factor

    C_R=S R^N/2, ||g||_2^2=C_R||u||_H_nu^2.       (7.1)

For r,s>0 with r!=s, the angular identity is

    int_(S^(N-1))|r e-s omega|^(-N)domega
                =S max(r,s)^(2-N)/|r^2-s^2|.      (7.2)

For N>=2 this follows by integrating the harmonic function (1-|z|^2)/|z-omega|^N over omega for |z|<1: its spherical average is radial, harmonic, and smooth at zero, hence constant S. Differentiation verifies harmonicity; the logarithmic radial harmonic alternative in N=2 is excluded by smoothness at zero. Rescaling gives (7.2). For N=1 the two terms 1/|r-s|+1/(r+s) give it directly. No diagonal value is used below without a cancelling difference.

Define

    K(x,y)=max(x,y)^(1-nu)/|x-y|,
    q_T(u,v)=(1/2)int_0^1 int_0^1
         (u(x)-u(y))(v(x)-v(y))K(x,y)w(x)w(y)dxdy,
    Q_T={u in H_nu:q_T(u)<infinity}.               (7.3)

This nonnegative form is closed: u->u(x)-u(y) is a closed map from H_nu into the weighted off-diagonal L2 space. Indeed an a.e.-convergent subsequence of an H_nu limit identifies the second graph limit with that difference. The kernel measure is positive and sigma-finite off the diagonal. Polynomials lie in Q_T and are dense in H_nu, since continuous functions are dense for the finite absolutely continuous weight and uniform polynomial approximation applies. Let T be the associated nonnegative self-adjoint operator.

For a polynomial p, the actual operator formula is the absolutely convergent integral

    Tp(x)=int_0^x (p(x)-p(y))(y/x)^(nu-1)/(x-y)dy
                  +int_x^1(p(x)-p(y))/(y-x)dy.    (7.4)

The absolute integrals are at most Cx/nu and C(1-x) by Lipschitz continuity of p. This proves finite regional energy and bounded Tp. Unsymmetrized pairing against any v in H_nu is absolutely integrable because H_nu embeds in L1(w). Fubini and symmetry yield q_T(p,v)=<Tp,v> for every v in Q_T. Thus p belongs to the ACTUAL operator domain.

Geometric sums give, for n>=1,

    T x^n=k_n x^n-sum_(k=0)^(n-1)x^k/(n-k),
    k_n=H_n+sum_(k=0)^(n-1)1/(nu+k), k_0=0.      (7.5)

The first integral contributes x^n sum 1/(nu+k); the second contributes H_n x^n minus the displayed lower-degree sum. Let P_n be the orthonormal polynomials in H_nu with positive leading coefficient. Degree preservation and symmetry imply TP_n is orthogonal to every polynomial of degree <n, and (7.5) determines its leading coefficient. Hence TP_n=k_n P_n. These polynomials form a complete orthonormal basis. The resolvent on that complete basis determines the whole self-adjoint operator and its square root, so

    Dom(T)={u:sum k_n^2|u_n|^2<infinity},
    Q_T={u:sum k_n|u_n|^2<infinity},
    q_T(u)=sum k_n|u_n|^2.                        (7.6)

This identifies the MAXIMAL integral form; it does not presume polynomial form-core density for that form.

## 8. Jacobi polynomial closure, endpoint domains and chain rule [D5,D7]

Start on polynomials with

    d(p,q)=int_0^1 a(x)p'(x)q'(x)dx,
    a(x)=x^nu(1-x).

This is closable in H_nu. If polynomials tend to zero in H_nu and their derivatives are Cauchy in L2(a dx), interior distributional differentiation identifies the derivative limit as zero on every compact subinterval of (0,1); the weights there are comparable with positive constants. Exhaustion proves closability. Define Q_D as the polynomial closure in ||u||_H_nu^2+d(u).

Its exact domain is

    Q_D={u in H_nu:u is AC_loc(0,1), int_0^1 a|u'|^2<infinity}. (8.1)

The forward inclusion follows from ordinary local H1 convergence on every interior interval. For the converse, first truncate u to [-M,M]. This converges in H_nu and weighted derivative energy: the derivative of the removed part is u' where |u|>M and zero elsewhere up to null sets; local AC functions have zero derivative a.e. on each level set. Dominated convergence applies. For bounded u, flatten to the constants u(epsilon),u(1-epsilon) on the two endpoint intervals. The H_nu error tends to zero by boundedness and integrability of w, and the derivative error is precisely bounded by the original energy on the removed tails. The flattened function is ordinary H1 on its remaining compact interior interval and constant near the endpoints. Smooth it there, preserving constant neighborhoods of the endpoints. Finally approximate the derivative of a C1 function uniformly by a polynomial and integrate, matching one value. This gives C1 polynomial approximation. Since both w and a are integrable, convergence is in the required form norm. This proves (8.1), including nu<1 and both degenerate endpoints, with no vanishing trace condition imposed.

The local AC chain rule now gives d(C(u))<=d(u) for a real 1-Lipschitz contraction C. A finite C(0) is harmless because the base measure is finite. Constants belong to Q_D and have zero energy. Restrictions of a local AC function to a union of its nonzero intervals with zero values at the cut endpoints remain local AC, with the corresponding indicator multiplying the derivative; (8.1) gives membership whenever the retained derivative has finite energy.

Let D be the nonnegative self-adjoint operator of this closed local form. On polynomials, integration by parts has no endpoint term, since a vanishes at both endpoints and nu>0. Thus

    Dp=-x(1-x)p''-[nu-(nu+1)x]p'.                 (8.2)

The identity against polynomial tests extends to every Q_D test by its defining closure, so these are actual operator-domain polynomials. The leading coefficient on x^n is lambda_n=n(n+nu). The same symmetry and orthogonality argument as in Section 7 gives

    DP_n=lambda_n P_n,
    Dom(D)={u:sum lambda_n^2|u_n|^2<infinity},
    Q_D={u:sum lambda_n|u_n|^2<infinity}.          (8.3)

Thus the chosen endpoint realization is determined by the polynomial closure and its complete spectrum. No different reflecting or Dirichlet realization is substituted.

## 9. Complete Bernstein multiplier and the entire physical form [D5]

Put

    b(z)=sqrt(z+nu^2/4)-nu/2,
    F(z)=psi(b(z)+1)-psi(1)+psi(b(z)+nu)-psi(nu).

Since b(lambda_n)=n, the digamma recurrence gives F(lambda_n)=k_n. The complete spectral descriptions in (7.6),(8.3) therefore imply T=F(D) as entire self-adjoint operators and closed forms.

For c>0, the locally uniformly convergent series

    G_c(z)=psi(c+z)-psi(c)
          =sum_(j>=0) z/[(j+c)(j+c+z)]            (9.1)

has the positive Stieltjes-form measure sum_(j>=0)(j+c)^(-1)delta_(j+c), whose integral against (1+t)^(-1) is finite. It is analytic off the negative axis, Pick (each summand has nonnegative imaginary part in the upper half-plane), and nonnegative on the positive axis. Thus it is complete Bernstein by the analytic/Stieltjes characterization. The principal square-root function b has the same analytic Pick and positivity properties. Its nonreal image does not hit a negative real pole of G_c. Therefore G_1 composed with b and G_nu composed with b, and their sum F, are complete Bernstein. The special-case composition here follows directly from those analytic properties. Also

    F(0)=0, F'(0)=[psi'(1)+psi'(nu)]/nu>0,
    F(lambda)=log lambda-psi(1)-psi(nu)+o(1).      (9.2)

The last assertion uses psi(t)=log t+O(1/t) and b(lambda)=sqrt(lambda)+O(1). In particular F is unbounded, positive for positive arguments, and F(lambda)/lambda->0.

We identify the physical killing term directly. For a physical z in B_R, let ell_z(omega) be the distance to the sphere along the ray from z in direction omega. For epsilon<R-|z|,

    int_(B_R minus B_epsilon(z))|z-y|^(-N)dy+S log epsilon
       =int_S log ell_z(omega)domega
       =(S/2)log(R^2-|z|^2).                    (9.3)

Indeed ell_z(omega)ell_z(-omega)=R^2-|z|^2; opposite rays give the last equality, also for S^0. This yields the interior finite-part identity L1_B_R=kappa+(1/2)log(R^2-r^2). Using (7.2), for polynomial radial profiles one obtains

    Lg=[kappa+logR+(1/2)log(1-x)]u-(1/2)Tu.

The FULL form identity holds for every radial L2 zero-exterior g, including infinite positive energies. Define

    E_reg=(1/S)int_B_R int_B_R (g(z)-g(y))^2|z-y|^(-N)dydz.

Its part with |z-y|>1 and the far interaction are finite, bounded by a fixed-ball L2 constant. Splitting the near increments into inside-inside and inside-outside pairs gives

    H(g)/S-2T(g)/S
      =E_reg+(2/S)int_B_R |g(z)|^2
          [int_(B_R^c,|z-y|<1)|z-y|^(-N)dy
              -int_(B_R,|z-y|>1)|z-y|^(-N)dy]dz.

The second inner term is bounded by |B_R|. The bracket equals -(S/2)log(R^2-|z|^2) by (9.3). Adding 2logR||g||_2^2 turns it into the nonnegative weight V(x)=-log(1-x). Tonelli and (7.2) give E_reg=C_R q_T(u). Consequently

    -2J(g)+2(kappa+logR)||g||_2^2
       =C_R[q_T(u)+int_0^1 V|u|^2w dx].          (9.4)

All possibly infinite terms in this identity are nonnegative after the displayed shift; no difference of infinities is used. Thus the radial finite-near-form domain is exactly

    Q_A=Q_T intersect L2((0,1),Vw dx).

The sum form q_A=q_T+int V|u|^2w is nonnegative and closed. It is densely defined because polynomials have finite q_T and finite logarithmic-potential integral. Let A=F(D) dot-plus V denote its FORM SUM operator; no equality with an intersection of operator domains is asserted. Polarization of (9.4) gives the whole weak physical operator, under the unitary map U_R g=sqrt(C_R)g(R sqrt(x)), as

    L_Delta=-2L=beta_R I+A,
    beta_R=2log2+psi(1)+psi(nu)-2logR=-2(kappa+logR). (9.5)

C_R is the volume factor; beta_R is the spectral shift. They are never identified.

Since k_n tends to infinity, a bounded Q_T set has spectral tail beyond M bounded by q_T/k_(M+1). Hence its inclusion in H_nu is compact, and the stronger Q_A inclusion is compact as well. A has discrete nonnegative spectrum, finite multiplicities and only finitely many eigenvalues below each fixed finite level.

Take R=R*. Equation (6.2) for all radial finite-form tests and (9.4) show that hbar=U_R*h is a nonzero full-form eigenfunction of A:

    q_A(hbar,v)=Lambda<hbar,v>, v in Q_A,
    Lambda=-2mu_*-beta_R*=2(kappa+logR*-mu_*).     (9.6)

No pointwise boundary condition beyond the actual form has been imposed. This argument has not differentiated a moving fractional Jacobi weight at order zero.

## 10. The continuous bounded physical eigenfunction entrance [D6]

For all g,v in the physical D_R*, the admitted FJW logarithmic form is

    E_L(g,v)=H(g,v)/S-2T(g,v)/S+rho_N int gv,
    rho_N=2log2+psi(N/2)-gamma=-2kappa,

where psi(1)=-gamma. Therefore E_L=-2J exactly. Equation (6.2) says

    E_L(h,v)=-2mu_* int hv for EVERY v in D_R*.

The domain is precisely the source's zero-exterior L2 finite-near-form domain, as is also confirmed directly by the density argument of Section 6. B_R* is a bounded Lipschitz domain with the exterior-sphere property. The admitted Corollary 1.4 therefore gives h a bounded representative continuous on the closed ball, vanishing on its boundary and exterior. It applies to sign-changing eigenfunctions at any eigenvalue and multiplicity; -2mu_* need not be positive.

Since this representative is a.e. radial and continuous, it is radial everywhere: equality with each fixed rotation holds a.e. and hence everywhere by continuity. Thus hbar(x)=sqrt(C_R*)h(R* sqrt(x)) is continuous on [0,1], including the center and boundary. It belongs to Q_A by (9.6).

This is the exact admitted source application, with Appendix A's corrections and dimension-one ball use. No boundary quotient, comparison with f_*, Hopf lemma, principal-eigenfunction assertion, or global Holder estimate is taken from it.

## 11. A positive generalized-string extension for the actual Jacobi form [D7]

Apply the admitted scalar Krein correspondence to the nonzero complete Bernstein F of Section 9. Use A_string for its locally finite nonnegative Borel string measure, to distinguish it from the sum-form operator A. Its canonical representation is on [0,infinity), since F(0)=0: at lambda=0 the fundamental solutions 1,s in the finite-length Dirichlet convention give F(0)=1/L. Finite-length Neumann alternatives have the same infinite-half-line representation with a zero tail measure.

There are continuous scalar functions phi_lambda, nonnegative, nonincreasing and convex, with phi_lambda(0)=1, 0<=phi_lambda<=1, satisfying phi_lambda''=lambda phi_lambda A_string in the measure sense, such that

    int_0^infinity |phi_lambda'|^2 ds
      +int_[0,infinity)lambda|phi_lambda|^2 A_string(ds)=F(lambda). (11.1)

For every locally AC scalar competitor a(s) with prescribed bottom a(0), in the canonical finite-energy class, the left energy is at least F(lambda)|a(0)|^2, with equality exactly for a(0)phi_lambda. The factor lambda stays inside the nonnegative horizontal integral, so lambda=0 never denotes zero times an infinite integral. At lambda=0 the minimizer is the constant a(0); it is not required to decay or to have finite integral against A_string when its horizontal eigenvalue is zero.

The source's reciprocal/initial-value misprints are not used. With fundamental initial data f_N(0)=1,f_N'(0-)=0,f_D(0)=0,f_D'(0-)=1, the consistent construction is

    F(lambda)=lim f_N/f_D,
    phi_lambda=f_N-F(lambda)f_D,
    phi_lambda(0)=1, -phi_lambda'(0-)=F(lambda).

The monotonicity approximation uses coefficients c>F decreasing to F, not c>1/F. The Wronskian gives (f_D/f_N)'=1/f_N^2, and the scalar energy proof uses Stieltjes integration, retaining atoms. Its cross cancellation also follows directly: phi phi' vanishes at infinity, |phi'(s)|<=1/s, and a finite derivative-energy competitor is O(sqrt(s)), so the boundary cross term vanishes. The scalar equality plus positive difference energy gives minimization and uniqueness.

There is no bottom atom for THIS F: (11.1) gives F(lambda)>=lambda A_string({0}); (9.2) then forces A_string({0})=0. Thus the right initial derivative agrees with the pre-atom derivative. Interior atoms and gaps remain allowed; no density, strict positivity or smoothness of A_string is presumed.

For H_nu-valued v(s), use the canonical locally H1-in-s strongly continuous representative and define

    E_ext(v)=int_0^infinity||v_s||_H_nu^2 ds
              +int_[0,infinity)d(v(s)) A_string(ds). (11.2)

Horizontal membership in Q_D is required for A_string-a.e. height. The bottom trace is v(0) in H_nu. Local L2-in-s bounds follow from the trace and vertical derivative. Strong continuity plus local finiteness of the string also supplies local H_nu-norm integrability against its measure.

For f=sum f_n P_n in Q_T=Q_(F(D)), put

    U_f(s)=sum f_n phi_(lambda_n)(s)P_n.           (11.3)

The series converges in H_nu for every s and is strongly continuous, since |phi|<=1. Partial-sum derivative tails have square integral bounded by sum F(lambda_n)|f_n|^2 and converge in L2(ds;H_nu). Values converge uniformly in H_nu on compact height intervals. This establishes the locally H1 representative. Parseval, nonnegative Tonelli and (11.1) give horizontal membership for A_string-a.e. height and

    E_ext(U_f)=sum F(lambda_n)|f_n|^2=q_T(f).      (11.4)

Conversely apply the scalar inequality to every coefficient of an arbitrary finite-energy v. Parseval and Tonelli yield

    q_T(v(0))<=E_ext(v).                          (11.5)

U_f is the unique minimizer for its fixed trace. If two minimizers had that trace, the quadratic midpoint identity would force their difference to have zero E_ext; its vertical derivative is zero and its bottom is zero, hence it vanishes in H_nu at every height. The constant horizontal mode creates no ambiguity when the bottom is fixed. Variation against zero-bottom competitors and polarization give the ALL-test identity

    E_ext(U_f,v)=q_T(f,v(0))                      (11.6)

for every finite-energy v. This construction replaces the Euclidean Fourier resolution by the complete actual Jacobi resolution. It does not import a Euclidean logarithmic-growth nodal theorem.

## 12. Joint continuity and legal individual nodal pieces [D7,D8]

For a real polynomial p the extension U_p is a finite spectral sum, hence jointly continuous on [0,infinity) times [0,1]. Let M=||p||_infinity. Pointwise clipping to [-M,M] preserves its bottom p and does not increase either energy term: horizontally use (8.1) and its local chain rule, vertically use the scalar Sobolev chain rule and Fubini, or the corresponding H_nu-valued chain inequality. It is a legal competitor in (11.5). Uniqueness at fixed bottom therefore gives the clipping equal to U_p as an extension. Strong H_nu continuity makes this equality hold at each height; the finite spectral sum's joint continuity and positive w measure on every interior interval upgrade it to

    |U_p(s,x)|<=||p||_infinity for every (s,x).    (12.1)

For a real continuous f on [0,1], take polynomials p_k->f uniformly. Linearity and (12.1) applied to p_k-p_l make U_(p_k) uniformly Cauchy on the WHOLE closed half-strip. Its uniform limit is jointly continuous and equals f at s=0. For each height it agrees in H_nu with the spectral expression (11.3), by the multiplier bound phi<=1. If f in Q_T this is its finite-energy minimizing extension already constructed. This proves the required continuity without the false all-time heat-summability condition for logarithmic growth.

Apply this to the bounded continuous hbar in (9.6), and write U=U_hbar. Let Omega be a connected component of {U!=0} in the open half-strip s>0,0<x<1. Put v=1_Omega U. At every interior boundary point of Omega, U=0: otherwise a connected nonzero neighborhood would belong to a single component. Consequently on each horizontal or vertical line the selected set is a union of whole nonzero intervals of the continuous restriction to that line; no nonzero value is cut.

For w-a.e. x, the vertical representative is locally AC in s and agrees with continuous U on that line. Restricting an AC function to a union of its nonzero intervals and making it zero elsewhere preserves local AC and multiplies its derivative by the same indicator. To see this for arbitrarily many intervals, use finite disjoint intervals first, note zero endpoint values and the inherited total-variation bound, and exhaust; the integral of the retained derivative reconstructs the restricted function. The derivative square integral is no larger. Fubini then gives v locally H1-in-s with v_s=1_Omega U_s in ds times w dx. Its local H_nu norm is bounded by that of U.

For A_string-a.e. s>0, the horizontal slice lies in Q_D and is locally AC. The same line argument gives derivative 1_Omega U_x with inherited weighted energy. Formula (8.1) proves membership in the ACTUAL polynomial-closure domain, including both endpoints. No pointwise elliptic equation in an imagined string density is being used. At a horizontal endpoint the restricted bounded continuous slice has a limit: if U is nonzero there, one connected same-sign neighborhood determines its component; if U vanishes there, |v|<=|U| gives limit zero. Positive-height atoms cause no exception to this A_string-a.e. argument; Section 11 excluded the bottom atom for this F. Thus

    E_ext(v)<=E_ext(U),
    v_s=1_Omega U_s, v_x=1_Omega U_x              (12.2)

in their respective ds and A_string measures.

The H_nu bottom trace g=v(0) exists. If hbar(x)!=0 at an interior bottom point, joint continuity gives a same-sign rectangle next to it. All its nonzero interior points lie in one component. Thus the trace is hbar on those bottom portions attached to Omega and zero elsewhere. At a zero of hbar, |v(s,x)|<=|U(s,x)| gives bottom limit zero. Bounded convergence, using the finite measure w dx and joint continuity on compact strips, identifies this pointwise description with the H_nu trace. In particular |g|<=|hbar|, hbar g=g^2, and different nodal pieces have disjoint traces.

By (11.5), g in Q_T; the inequality |g|<=|hbar| gives int Vg^2w<infinity. Thus g in Q_A and may be tested in (9.6). Equations (11.6),(12.2) and the eigen-equation give

    E_ext(v)+int Vg^2w
       =E_ext(U,v)+int V hbar g w
       =q_A(hbar,g)=Lambda||g||_H_nu^2.          (12.3)

Every nonempty nodal piece has nonzero trace. If g=0, positivity in (12.3) forces E_ext(v)=0. Zero vertical derivative and zero bottom imply v(s)=0 in H_nu at every s, contrary to U being continuous and nonzero on the nonempty open Omega, which gives positive H_nu norm at some height. No unique continuation or strict positivity of A_string is required. Different pieces have disjoint derivatives in both energy measures by (12.2).

## 13. A finite weak nodal index and the outer one-sign collar [D8]

By Section 9, A has compact form embedding. Enumerate its eigenvalues from index one, with multiplicity, and let M be the total number of eigenvalues <=Lambda. This finite M includes the WHOLE Lambda eigenspace. If U had M+1 distinct nodal domains, their nonzero disjoint traces would be linearly independent. Choose a nonzero linear combination v of the M+1 nodal restrictions so that its bottom g is L2(w)-orthogonal to the first M eigenfunctions. Disjointness ensures g!=0 and removes all derivative and potential cross terms. Summing (12.3) gives

    E_ext(v)+int Vg^2w=Lambda||g||_H_nu^2.

The minimizing inequality and L2-orthogonal spectral min-max give instead

    E_ext(v)+int Vg^2w
       >=q_A(g)>=lambda_(M+1)(A)||g||_H_nu^2
       >Lambda||g||_H_nu^2,

a contradiction. Thus U has at most M nodal domains. No assertion that this linear combination is harmonic is needed. No simplicity, second-eigenvalue identification, uniform spectral index bound or first-index nodal theorem has been invoked.

Suppose hbar had positive and negative values in every collar (1-delta,1). Every nonzero bottom point attaches to one of the finitely many nodal domains, as proved above. Finite pigeonhole gives a fixed positive domain Omega_+ and a fixed negative domain Omega_- each with attached bottom points arbitrarily close to 1. Choose

    a<b<c<d<1

with a,c attached to Omega_+ and b,d attached to Omega_-. The nonzero bottom rectangles provide short arcs into the prescribed domains. Open connected subsets of the plane are polygonally path connected; join the two positive rectangles through Omega_+ and remove loops to obtain a compact simple arc from a to c, with its interior in the open half-strip. A second such arc joins b to d through Omega_-. They are disjoint because the domains are disjoint.

The positive arc and the bottom interval [a,c] form a Jordan curve. Just above b is on its bounded upper side and just above d is outside it. The negative arc cannot join its endpoints without crossing the positive arc or the bottom interval. Its interior lies in the open half-strip, so the latter is impossible. Nor can it use a vertical edge or infinity: both arcs are compact and their interiors have 0<x<1,s>0. This contradiction proves that for some delta>0, hbar is either nonnegative or nonpositive throughout (1-delta,1), with zeros allowed.

Under r=R* sqrt(x) this is an actual one-sign outer physical collar for h. The conclusion is qualitative; no logarithmic boundary quotient, nonzero trace derivative, Hopf comparison, or explicit number of radial sign changes is asserted.

## 14. An actually feasible one-sided perturbation excludes the pair kernel [D9]

Choose sigma in {+1,-1} so that sigma h>=0 on the outer collar just obtained. If h vanishes throughout that collar either choice works. Choose r0<R* so that this sign holds for r>r0. On B_r0 the function f_* has a positive essential lower bound c0 by Section 3, and h is bounded by Section 10. Consequently

    g=f_*+sigma t h>=0

for every sufficiently small t>0, for example t<c0/(1+||h||_infinity). On the outer collar the perturbation is nonnegative in the chosen direction; outside B_R* both functions vanish. This is a genuine feasible straight direction. It requires no relative bound on the same-sign collar and no regularity of f_*.

Both f_* and h belong to D_R*, so g has finite form. This competitor need not be radial nonincreasing; full-class global maximality permits it. Equations (5.4),(5.6),(6.2) give exactly

    int g=1, int g^2=1+t^2,
    J(g)=J_1+mu_*t^2, mu_*=J_1-1/N.              (14.1)

Apply the full-M1 normalized comparison (2.2). Substitution yields

    Psi_1(g)-J_1
       =[log(1+t^2)-t^2/(1+t^2)]/N.              (14.2)

For z>0, log(1+z)-z/(1+z) vanishes at z=0 and has derivative z/(1+z)^2>0. Thus (14.2) is strictly positive for every allowed nonzero t, with leading term t^4/(2N). This contradicts global maximality of f_* over M_1.

The contradiction excludes exactly the normalized-pair kernel with the two proved zero moments and full weak equation. It is not unrestricted radial nondegeneracy. No clipping loss was dropped: we did not clip. A qualitative compact form approximation would not by itself control its admissible amplitude at quartic order; the actual one-sided collar argument supplies the feasible direction instead.

## 15. One eta_N before all maximizer choices [D10]

For this fixed N, Q2P supplies finite real J_m and a centered radial global maximizer for every 1<=m<2; P2 supplies uniqueness at m=1. Suppose no positive neighborhood of 1 had uniqueness for all its m. For each j choose

    1<m_j<1+min(1/6,1/j)

with two distinct centered radial GLOBAL maximizers. Such pairs exist by failure of uniqueness and the already known attainment. The m_j tend to 1+, without needing monotonicity. Sections 2-6 apply to these arbitrary choices and produce the norm-one two-moment full-ball eigenfunction h. Sections 7-14 exclude it. This contradiction proves that there is epsilon_N>0 such that all 1<m<1+epsilon_N have the required uniqueness. Replace it by any positive eta_N<=min(epsilon_N/2,1/4). Then eta_N in (0,1/3), and the entire interval 1<=m<1+eta_N has exactly one centered radial global maximizer f_(N,m), modulo a.e. equality.

The choice depends only on N and precedes m and every maximizer or original-state selection. No collar, feasible amplitude or eigenvalue index is required to be uniform over hypothetical h: each putative bad sequence produces its own h and is contradicted. The uniform upstream bounds were uniform over actual maximizer choices, which is what this sequence argument needs. Finite near form follows from attaining a finite real value, rather than being an extra condition on competitors. No numerical eta_N or N-independent estimate is extracted.

## 16. Every fixed-p original state and the whole normalized sequence [D10]

Fix p with 2/(1+eta_N)<p<=2, set q=2p and m=2/p. Then 1<=m<1+eta_N. Let alpha_j->0+ be arbitrary with 0<alpha_j<min(N,N(p-1)), and choose arbitrary original nonnegative ground states u_j.

Here the exact predicate is: u is real, nonnegative, nonzero, belongs to X=L2(R^N) intersect L^(2p)(R^N), solves a.e.

    u+u^(2p-1)=(I_alpha*u^p)u^(p-1),
    I_alpha(x)=Gamma((N-alpha)/2)|x|^(alpha-N)
                    /[pi^(N/2)2^alpha Gamma(alpha/2)],

and, putting for every real z in X

    D_alpha(z)=int(I_alpha*|z|^p)|z|^p,
    E_alpha(z)=(1/2)int|z|^2+(1/(2p))int|z|^(2p)
                                      -(1/(2p))D_alpha(z),
    P_alpha(z)=(N/2)int|z|^2+(N/(2p))int|z|^(2p)
                                  -((N+alpha)/(2p))D_alpha(z),

one has P_alpha(u)=0 and E_alpha(u)<=E_alpha(z) for EVERY real nonzero z in X satisfying its OWN P_alpha(z)=0. The strict alpha range makes the usual HLS interpolation exponent lie between 2 and 2p, so these terms are finite. A radial minimizer, a local minimizer or an arbitrary stationary solution is not substituted.

Q2P supplies existence at every such tuple and a decreasing center for every such state. Choose ANY y_j such that x->u_j(y_j+x) equals a radial nonincreasing function a.e. Define

    A_j=int u_j^2>0, B_j=int u_j^(2p)>0,
    c_j=(A_j/B_j)^(1/(2-m)), d_j^N=1/(c_j^2 B_j), d_j>0,
    rho_j(x)=c_j u_j(y_j+x/d_j)^p,
    w_j(x)=c_j^(1/p)u_j(y_j+x/d_j).

Positive finiteness of A_j,B_j follows from the exact nonzero X predicate. The coordinate change has dx=d_j^N dt, giving

    int rho_j^m=c_j^m d_j^N A_j=c_j^(m-2)A_j/B_j=1,
    int rho_j^2=c_j^2 d_j^N B_j=1,
    w_j^p=rho_j.                                 (16.1)

This is precisely Q2P's normalization. In its root coordinates gamma_j=(A_j/B_j)^(1/(2p-2)), ell_j^N=gamma_j^2 A_j. Since 1/(2-m)=p/(2p-2), c_j=gamma_j^p, and

    ell_j^N=gamma_j^2 A_j=gamma_j^(2p)B_j=c_j^2 B_j=d_j^(-N).

Thus ell_j=1/d_j and gamma_j=c_j^(1/p). At p=2 this reduces to c_j=A_j/B_j and d_j^N=B_j/A_j^2, exactly P2. Translations preserve all integrals; positive dilation preserves the decreasing-center property. These are endpoint coordinates, not amplitude/spatial equivalences for original fixed-coefficient uniqueness.

Apply Q2P to every subsequence of these already selected states and centers. It supplies a further subsequence converging strongly in Lm and L2 to some centered radial full-class maximizer. Section 15 makes every such limit f_(N,m). If

    ||rho_j-f_(N,m)||_m+||rho_j-f_(N,m)||_2

failed to tend to zero, a subsequence bounded below by a positive number would have the further convergent subsequence just described, a contradiction. Hence both density norms converge along the WHOLE original sequence.

For a,b>=0 and p>1, concavity gives |a^(1/p)-b^(1/p)|^p<=|a-b|. Raising to 2/p and to 2, respectively, and integrating yields

    ||w_j-f_(N,m)^(1/p)||_2^2
                       <=int|rho_j-f_(N,m)|^m ->0,
    ||w_j-f_(N,m)^(1/p)||_(2p)^(2p)
                       <=||rho_j-f_(N,m)||_2^2 ->0.

This proves all four declared modes for every original-state and decreasing-center choice. p is fixed during alpha->0. No simultaneous varying-p/alpha limit, convergence rate or finite-alpha uniqueness has been asserted.

## Appendix A. Exact source imports and qualifications carried by this proof

The actual entry's five assigned hashes were checked before authorship; its `verification.json` is `A2DDFFC1BDE06D4936EA8253C3932F42F704356A1995284BA8DA223E09076129` and final receipt is `3DCC1535C7DB1D599520417D5F01E2A63FB389C8150DD00D9B9FA335DC103A91`. The source detail document named in Section 1 is incorporated at its entire narrow scope. These are source-application decisions, not assumptions replacing the new proof. The complete primary proof readings were performed and recorded by the intake and entry reviewers; this author read their full actual decisions and detailed corrections, not freshly all primary PDFs. The local derivations in Sections 2-16 have been joined explicitly.

**KM.** The pinned primary is the published 39-page d-nb copy, https://d-nb.info/1160020892/34, PDF SHA256 `7DFBAD7F7FC26F4B4DF936D67C773D82D2A3547BA6C0E855F9C67E3F518BFE34`. ArXiv 1707.02475 is associated metadata, not a claimed byte-identical PDF. Only Theorem 3.1's scalar generalized-string correspondence/minimization and the Appendix A measure/trace conventions are imported. Section 11 implements the corrected coefficient F, trace one, approximation c>F down to F, pre-atom derivative convention, infinite canonical string, constant zero mode, and removal of the actual bottom atom by sublinearity. The general foundation of Krein correspondence remains an explicit established source input. No smooth positive string density, UCP, first-index nodal count or Euclidean heat-integrability premise is imported. KM's stated radial nodal theorem has an omitted proof; our Sections 12-13 prove their own qualitative collar assertion.

**FJW.** The pinned arXiv 2010.10448v2 PDF is `A15B5C0ECA2DB7CFF42C266D1566745E7F9D149BB3C71BDCBBA87A21CE7B87C7`. The only imported conclusion is Corollary 1.4 for every full-form ball eigenfunction under the exact normalization in Section 10. Its admitted proof uses fixed-index fractional approximants, uniform boundedness and interior/boundary equicontinuity, and simultaneous L2-orthogonal eigenbasis extraction with full multiplicity. Thus it applies to every eigenfunction, not one favorable basis vector. The following literal auxiliary statements are excluded or corrected in that use:

- Logarithmic first eigenvalues are merely bounded below and may be negative under dilation; no general positivity is used. Energy orthogonality cannot replace L2 orthogonality across a zero eigenvalue; the actual argument uses the L2 min-max formula.
- Low-frequency constants are enlarged to control both |log r| and (log r)^2 integrals. The higher regularity of the localized Riesz potential is an INTERIOR estimate, not a global estimate across its forcing cutoff.
- The scale in Corollary 4.3 is r^(-3s), as in its proof. The expansion of tau_N(s)delta^(-2s) has coefficient rho_N-2log delta; consequently g_delta(s) has coefficient lambda_(k,L)-rho_N+2log delta. Harmless factors in the Lemma 4.4 estimates are enlarged; no sharp numerical value is used.
- The fractional energy keeps the coefficient C_(N,s)/2 in its full double integral. For a function zero off a set U with |U|=|B_r|, its two cross regions give directly E_s(u)>=tau_N(s)r^(-2s)||u||_2^2, with tau_N(s)=4^s Gamma(N/2+s)/[Gamma(N/2)Gamma(1-s)]. On 0<s<=1/4, log(tau_N(s))/(2s) is bounded below. Small fixed r makes this coefficient >1 and gives the needed negative-part maximum principle, without a questionable printed radius constant.
- The limiting barrier calculation is uniform only on compact sets separated from the barrier's zero set; the shifted exterior-ball barrier uses exactly that separation. A torsion comparison handles a fixed positive-s interval. The small-s nested interior estimates use C^s and C^(3s), 0<s<=1/4, not a uniform positive Holder exponent as s->0.

These qualifications restrict the proof chain of the admitted corollary. They do not assert the correctness of every statement in FJW or provide additional estimates for f_*.

**Boundary/Poisson auxiliaries.** The relevant Chen--Weth 1710.03416v6 PDF is `B86FFE39BEF58850557EFD09A45B7E2D0B0728D12C91594D2CFBC78D7427D6D8`. Its actual logarithmic barrier uses 0<tau<1/2, is zero on the obstacle, behaves as (-log distance)^(-tau) outside it, and has a positive bounded C1 continuation away from the boundary with an EXPONENTIALLY DECAYING tail. That tail supplies the required square integrability. The angular constant is S/2 (one in N=1); combining positive and negative leading terms leaves the factor (1-2tau)/(1-tau)>0. This auxiliary upper regularity device is not a Hopf or relative bound for f_* or h.

The JSW 1910.12297v2 PDF is `E6B05BBA0D943B8DDEC20D9DC489323CA420EE5A3A10D9C616FC707D3D81C679`; its addendum is `914ECC72303244FC2A3CC5584C37F98D8A54208DE2673336A84862ACFF293ECD`. The addendum's solution-map derivative sign is unrelated to the imported continuity result. The corrected exterior Kelvin expression is gamma_(N,s)(|x-z|^2-r^2)_+^s/|x-z|^N. Its general N>=2 statements are not transferred wholesale to N=1. For the actual small-s ball consumer, 0<s<=1/4 ensures N-2s>0 even for N=1, and the interval Poisson/torsion formulas with bounded Gamma coefficients supply that precise dimension interface.

Bucur 1502.06468v4, PDF `7381843E424E8B6F2650CA98D518A0F55F795EE5873B1587CC90123A4DA3CEB4`, supplies the ball Poisson formula and its normalization 2/[S Gamma(s)Gamma(1-s)], with the elementary two-point angular sum and beta normalization also valid in N=1. A smooth cutoff times a merely continuous datum is not smooth: first mollify on increasing compact sets and then choose cutoffs so that local uniform convergence and weighted L1 convergence both hold. The actual continuity consumer uses those two convergences for bounded data continuous near the ball with controlled tail. This proof does not silently replace a continuous-data theorem by a more general measurable-data theorem.

DKK 1509.08529v1, PDF `EA30437DA8DD70139B17E29D3A0007C4D05E9EC98A79DF2524B696359D59A06C`, is used in that admitted regularity chain only through its legitimate positive-order ball torsion formula

    (-Delta)^s(1-|x|^2)_+^s
       =4^s Gamma(1+s)Gamma(N/2+s)/Gamma(N/2), |x|<1.

It holds in N=1 as well. Scaling gives torsion on B_R and weak comparison gives the required positive-s boundary estimate. Its parameter alpha is 2s, its symbol is |xi|^(2s), and L_Delta is log(-Delta), with symbol 2log|xi|. DKK's weighted fractional polynomial formula is not an ordinary fractional Dirichlet eigenbasis and does not itself justify an order-zero differentiation or the entire logarithmic form domain. Sections 7-9 supplied that direct calculation instead. Classical special-function contour, Riesz/Fourier and spectral facts in these sources remain named standard inputs, not newly claimed foundational proofs.

## Appendix B. Authorship, coverage of duties and result boundary

The joined nonlinear work in Sections 2-6 develops the previously authored MASS, uniform-mass and normalized-pair notes of root and `项目内部记录`; the direct algebra in Sections 7-9 develops their Jacobi-CBF calculation. Sections 11-14 join root's positive-extension and one-sided-feasibility mechanism with the endpoint-domain and bottom-atom supplements supplied by `项目内部记录`. The actual component hashes, precise roles and reviews are bound by `author-inputs-before-v1.json`, with 123 fresh input pins. That capture occurred after the actual entry and preparatory readings, before this manuscript, and is not labelled a blind pre-reading capture. The narrow source intake by `项目内部记录` and actual independent entry review remain separately attributed.

All eleven proof-plan duties are represented: D0 in Section 1 and Appendix A; D1 in Section 2; D2 in Section 3; D3 in Section 4; D4 in Sections 5-6; D5 in Sections 7-9; D6 in Section 10; D7 in Sections 8,11-12; D8 in Sections 12-13; D9 in Section 14; D10 in Sections 15-16. No T0 conclusion is used only because its file carried an affirmative label. The actual estimates, operator domains, source matches and nonlinear contradiction are given here.

This manuscript asserts a complete author proof of the exact v2 scoped theorem, subject to the explicitly admitted source dependencies and its forthcoming independent whole-proof review. It asserts neither independent acceptance of itself nor formal verification. The original broader uniqueness and remaining limits stay OPEN. No all-nonradial classification, unrestricted radial nondegeneracy, finite-alpha new uniqueness, simultaneous varying-p/alpha convergence, rate, numerical eta_N, explicit profile, new support/regularity theorem as a declared output, novelty, parent solution, Stage C, Lean, publication or knowledge reception is claimed.
