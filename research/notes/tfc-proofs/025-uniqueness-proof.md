> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# All-fractional near-critical uniqueness: aligned original supports

Author 项目内部记录. Date 2026-09-10.
Status: COMPLETE_AUTHOR_COMPOSITE_PENDING_INDEPENDENT_REVIEW.
Exact statement: statement.md, F0D5C986E9D14D1FDDDA32212BD7F767EB1A552412F4A2D6C573111FDB1EA065.
Actual source/fidelity admission: admission.json,
C31A8BD6ECAF809461C3E4127ED6EED84F1E3C648E9B8D3495B51CED6D865A1C.
This complete proof was composed after reading that actual admission report.
Its input map is proof-inputs.json. No Lean, numerical experiment or CAS.

The following frozen author components form part of this composite and must
receive complete independent mathematical assessment in this consumer:

- G: ../remaining-fractional-design/critical-q-support-alignment-conditional-screen.md,
  23D7CB307598D48F39A6E71CFE1B1EE257541ABD1E556C4953970700E1B0EE0A.
  Author 项目内部记录. Consume its exact alignment, divided
  derivative, coefficient estimates, signed-source compactness, boundary
  condition and scalar identities. The optional fixed-state functional C1
  observation in its Section 2 is not needed: the exact secant identity suffices.
- B: ../remaining-fractional-design/borderline-logarithmic-balance-conditional-screen.md,
  632E12154126A69459C5E0A115FBA46A0BD9D55658C9233633839708C30B0955.
  Author 项目内部记录. Consume its entire new logarithmic calculation at the actual
  arbitrary-original-state inputs, as detailed below.
- S: ../remaining-fractional-design/critical-potential-linear-kernel-source-screen.md,
  4F9901E30974E319217356934F9D0731594ED53503432C09614810EE2B58E149.
  Author 项目内部记录. Consume its full exact sphere
  conjugation and kernel in every declared dimension, including N=1.
  Its optional critical-map derivative is not needed.

Root read all three in full. G's conditional equality comparison is paid by
B here, and G's conditional spectrum is paid by the actual S consumer here.
Their earlier preparatory labels are preserved; no standalone acceptance is
inferred from them. A bounded check of B by the G author found no issue but
does not substitute for this complete independent review. The separate C0
alpha>1 theorem is not used to transfer angular estimates to smaller alpha.

## 1. Original statement, exact equalities and arbitrary-state reduction

Fix
\[
 N\ge1,\quad 0<\alpha<\min(2,N),\quad p>2,\quad
 m=N-\alpha,\quad r=\frac{2Np}{N+\alpha},\quad
 a=\frac{N+\alpha}{m},\quad p_2=\frac{2(N+\alpha)}N.
\]
We prove that there is epsilon(N,alpha,p)>0 for which every pair of
original ground states at any fixed r<q<r+epsilon differs only by translation.

Original means u>=0 nonzero in L2 intersect Lq, the unchanged unit equation
\[
 u+u^{q-1}=(I_\alpha*u^p)u^{p-1},\quad
 I_\alpha(x)=\frac{\Gamma(m/2)}
 {\pi^{N/2}2^\alpha\Gamma(\alpha/2)}|x|^{-m},
\]
and attainment of the minimum of the unchanged E on ALL real nonzero
original-space functions satisfying their own P=0. No mass, regularity,
peak or tail assumption is added. No existence or artificial scaling
equivalence is asserted.

For clarity, denote the original scalar integrals by
\[
 A=\int u^2,\quad B_q=\int u^q,\quad
 \mathcal D=\int(I_\alpha*u^p)u^p.
\]
The original Nehari/Pohozaev identities give
\[
 \mathcal D=A+B_q,\qquad
 A=\vartheta(q)\mathcal D,\quad
 \vartheta(q)=\frac{(N+\alpha)q-2Np}{Np(q-2)},\qquad
 E=\frac{\alpha}{2Np}\mathcal D.                    \tag{1}
\]
Consequently two original minimizers at the SAME fixed q have equal E,
hence equal mathcal D and equal A (also equal B_q). This derived equality
is not a common-mass constraint imposed on the minimization class.

If the theorem were false, select q_j strictly decreasing to r and at each
q_j two original ground states that are not translates. Use the existing
reviewed all-state symmetry to center them radially nonincreasing; in N=1
this means even and nonincreasing in |x|. The reviewed compact-support
structure, Maxwell law, critical profile and all-p tail conclusions apply
separately to both arbitrary sequences. No original branch is selected.

Put, for i=1,2,
\[
 M_i=u_i(0),\quad \mu_i=M_i^{2-q},\quad
 \ell_i^\alpha=M_i^{q-2p},\quad w_i(x)=u_i(\ell_i x)/M_i,\quad
 \rho_i=w_i^p,\quad v_i=I_\alpha*\rho_i,\quad S_i=R_i/\ell_i.
\]
All these quantities come from the actual states. Define
\[
 c_0=\frac{\Gamma(m/2)}{2^\alpha\Gamma((N+\alpha)/2)},\quad
 a_0=c_0^{-1/\alpha},\quad
 V(x)=(1+|x|^2/a_0^2)^{-m/2}.
\]
From the actual base and tail reviews in the input map,
\[
 \mu_i\to0,\quad S_i\to\infty,\quad v_i\to V\text{ in }X_m,\quad
 \rho_i\le C\langle x\rangle^{-\beta}\ (\beta>N),\quad
 R_i M_i^{p/(N+\alpha)}\to C_R>0.                  \tag{2}
\]
The constants can be chosen common to this pair of sequences. X_m uses
norm sup_x <x>^m|h(x)|. The positive limiting density mass in a fixed ball
also gives v_i>=c<x>^{-m}; use just that ball in the positive Riesz
integral, where |x-y|<=C<x>. Hence
\[
 c\langle x\rangle^{-m}\le v_i(x)\le C\langle x\rangle^{-m}. \tag{3}
\]
This derives the lower bound consumed in G, rather than inserting it as
an extra premise. All these field statements need only continuous
potentials, not a spatial derivative at the actual boundary.

## 2. Actual peak comparability, with the new logarithmic equality case

Write delta=q-r and b=q-p, tau=q-2. The actual tail theorem already gives:

- if 2<p<p_2, mu_i/delta tends to the same finite positive constant;
- if p>p_2, M_i delta^{(N+alpha)/(Np)} tends to the same finite positive
  constant.

Thus c_j=M_2/M_1 tends to one for both strict sectors. In the first sector,
use c_j=(mu_1/mu_2)^{1/tau} and tau->r-2>0. In the second it is immediate
at the common delta. These are actual consequences for arbitrary states.

Here is the new equality consumer B, included in the complete proof rather
than assumed. At p=p_2, r=4 and b_0=r-p=2m/N. The reviewed support and far
field, and delta log M->0, give
\[
 S^m V_b(q)\mu^{b/\tau}\to a_0^m,\quad
 \frac{\log S}{\log(1/\mu)}\to\frac1N,\quad
 \delta\log S\to0,\quad t^m v(t)\to a_0^m           \tag{4}
\]
in the original uniform far-field/large-index sense. Here
\[
 L(q)=\left[\frac{q(p-2)}{2(q-p)}\right]^{1/(q-2)},
 \qquad V_b(q)=L^{2-p}+L^{q-p}
\]
is the unchanged reviewed Maxwell constant.

On the actual support the high branch has w^b<=v and w comparable to
v^{1/b}; this follows from its lower trace w>=L mu^{1/tau}.
For each fixed 0<theta<1 the negative-power relative correction satisfies
\[
 \sup_{K\le t\le S^\theta}\mu/w(t)^\tau
     \le C\mu S^{\theta m\tau/b}=O(\mu^{1-\theta})\to0. \tag{5}
\]
Indeed the support law keeps mu S^{m tau/b} between fixed positive constants.
No smallness is asserted up to the support boundary itself.

Set d_q=2m/b. Since (N-d_q)log S->0, t^{N-d_q}=1+o(1) uniformly on
[K,S]. Thus integral_K^{S^theta} t^{N-1-d_q}dt is asymptotic to
theta log S, and the corresponding integral up to S to log S. The uniform
far coefficient sandwiches w^2 on [K,S^theta] using (5), while w^2<=v^{2/b}
gives the same upper coefficient on [K,S]. The fixed core contributes at
most |B_K| because w<=1, and w=0 beyond S. With sequence limit first,
then far-coefficient error to zero and theta to one, this proves
\[
 \frac{\int w^2}{\log S}\to |S^{N-1}|a_0^N,\qquad
 \frac{\int w^2}{\log(1/\mu)}
       \to\frac{|S^{N-1}|a_0^N}{N}.               \tag{6}
\]
These estimates are proved in full in B Sections 2--3, with the indicated
order of limits; they do not claim convergence to a finite L2 profile.

The normalized version of (1) is exactly
\[
 \mu\int w^2=\vartheta(q)\mathcal D_{\rm norm},\qquad
 \mathcal D_{\rm norm}=\int(I_\alpha\rho)\rho
                    \to a_0^N J_N,\quad
 J_N=\frac{\pi^{N/2}\Gamma(N/2)}{\Gamma(N)}.
\]
The prefactor is M^{2-2p}ell^{-alpha}=mu. The nonlinear energy convergence
is an actual base conclusion, also obtained directly from its common density
envelope and strong profile convergence. At p=p_2, theta(q)=delta/[2(q-2)].
Consequently
\[
 \frac{\mu\log(1/\mu)}{\delta}\to
 K_N=\frac{N J_N}{4|S^{N-1}|}
    =\frac{N\Gamma(N/2)^2}{8\Gamma(N)}>0.            \tag{7}
\]
Taking logarithms gives log(1/mu)/|log delta|->1 and
mu~K_N delta/|log delta|. Since delta log(1/mu)->0,
M^2=mu^{-2/(2+delta)}~1/mu. For any two same-q states these universal
positive equivalents give c_j=M_2/M_1->1 also at equality.

We have therefore paid actual comparability for EVERY p>2, including N=1,
without a public comparability hypothesis. Combining c_j->1 with (2)
gives R_2/R_1->1. Since ell_2/ell_1=c_j^{(q-2p)/alpha}, also
S_2/S_1->1. The conditional equality input in G is now supplied.

## 3. Exact common support, retained coefficient and full X_m compactness

Use G's actual transformations
\[
 c=M_2/M_1,\quad \lambda=S_2/S_1,\quad
 \widehat w_2(x)=c w_2(\lambda x),\quad
 \widehat v_2(x)=c^b v_2(\lambda x),\quad
 K=\lambda^\alpha c^{q-2p}=(R_2/R_1)^\alpha.
\]
Direct kernel scaling and mu_1=c^{q-2}mu_2 give
\[
 \widehat v_2=K I_\alpha(\widehat w_2^p),\qquad
 v_1=\mu_1 w_1^{2-p}+w_1^b,\quad
 \widehat v_2=\mu_1\widehat w_2^{2-p}+\widehat w_2^b
 \quad\hbox{on }B_{S_1}.                           \tag{8}
\]
Both densities vanish outside B_S1 and have the SAME one-sided boundary
trace L(q)^p mu_1^{p/(q-2)}. Both potentials have boundary value
V_b(q)mu_1^{b/(q-2)}. These statements use potential continuity and the
original interior trace, not an alpha>1 derivative.

Every point of the straight segment between v_1 and widehat v_2 stays
above the same Maxwell threshold on the common ball. The high inverse
w(v) has
\[
 f'_{\mu_1}(w)=w^{1-p}[b w^{q-2}-(p-2)\mu_1],\qquad
 b(1-2/q)w^{q-2}\le b w^{q-2}-(p-2)\mu_1\le b w^{q-2}. \tag{9}
\]
Its ordinary divided derivative A_j for w^p is therefore legal on the
whole segment. Extend A_j by zero off the common ball and put
Delta_j=v_1-widehat v_2. Subtraction gives the EXACT global equation
\[
 \Delta_j=I_\alpha(A_j\Delta_j)+(1-K)\widehat v_2/K, \tag{10}
\]
with
\[
 \Delta_j(S_1)=0,\qquad
 \Delta_j(0)=1+\mu_1-c^b-\mu_1c^{2-p}.              \tag{11}
\]
There is no annular or surface derivative in (10): the two density domains
are exactly identical before subtraction. The changed peak and coefficient
remain present. G Sections 1--2 supply the complete algebra and the legal
fixed-domain interpretation, including all alpha>0 and N=1. Its optional
functional C1 observation is not used.

If Delta_j=0, strict monotonicity of this same high inverse at the center
gives c=1 from (11). The aligned densities then agree; (10) or (8), with
their positive nonzero potential, forces K=1. The exact K relation gives
lambda=1. Equal actual M give equal ell, and the original centered
functions coincide. Thus every chosen distinct pair has
\[
 d_j=\|\Delta_j\|_{X_m}>0,\quad
 H_j=\Delta_j/d_j,\quad t_j=(1-K)/d_j,\quad \|H_j\|_{X_m}=1. \tag{12}
\]
Each finite d_j is finite because both potentials have compact integrable
bounded sources and hence belong to X_m. By Section 2, c,lambda,K->1 and
widehat v_2->V in X_m. The latter follows by the bounded dilation operator
on X_m and the explicit continuity V(lambda .)->V in that norm. Thus
d_j->0 and both fields have common two-sided bounds of the form (3).

For any fixed small epsilon_0 in (0,alpha), (9) gives for large j
\[
 0\le A_j(x)\le C\langle x\rangle^{-(2\alpha-\epsilon_0)},\qquad
 |A_jH_j|\le C\langle x\rangle^{-(N+\alpha-\epsilon_0)}. \tag{13}
\]
The first exponent comes from m(2p-q)/(q-p)->2alpha; the second uses
|H_j|<=<x>^{-m}. Its strict integrability margin is present even for
small alpha. Constants need not be uniform as alpha approaches zero.
The Riesz volume-kernel split therefore bounds I_alpha(A_jH_j) in X_m.
Evaluating (10)/d at zero, with widehat v_2(0)->1, proves |t_j|<=C.
The peak relation also gives |c-1|<=Cd_j, and then |lambda-1|<=Cd_j
from log K=alpha log lambda+(q-2p)log c, as proved in G. Only the bound
on t is needed for the following limit.

For completeness, the compactness being used is in the FULL weighted
norm. A family of signed densities f_j bounded by C<x>^{-beta}, beta>N,
has locally equicontinuous Riesz potentials and uniform X_m bounds.
Moreover, for T>=1 and |x|>2T,
\[
 \left||x|^m I_\alpha f_j(x)-c_\alpha\int f_j\right|
 \le C T/|x|+C T^{N-\beta}+C|x|^{N-\beta}.          \tag{14}
\]
The core uses the smooth far-kernel ratio, the middle density mass uses
beta>N, and the comparable-radius singularity is integrated in N-dimensional
volume with alpha>0. Absolute envelopes pay signed sources. These are
exactly G Section 5's complete region estimates; no first moment or angular
surface integral is hidden. Extract masses and local potentials; (14)
controls their far coefficients uniformly, giving precompactness in X_m.

Apply this to f_j=A_jH_j, and use (10) and widehat v_2->V. After a
subsequence,
\[
 t_j\to t,\qquad H_j\to H\text{ in }X_m,\qquad
 \|H\|_{X_m}=1,\qquad
 H-a I_\alpha(V^{a-1}H)=t V.                       \tag{15}
\]
Local inverse convergence gives A_j->a V^{a-1}; every fixed ball is
eventually in B_S1. Equation (13) and local convergence identify the
limiting density in L1 and its potential. Thus (15) has its actual
source, not an unspecified weak far contribution.

Finally the real boundary value (11) survives: S_1->infinity and X_m
convergence imply S_1^m H(S_1)->0. Equation (15) has a definite far
coefficient by (14), since V^{a-1}H is integrable. Therefore
\[
 \lim_{\rho\to\infty}\rho^m H(\rho)=0,\qquad
 \lim_{T\to\infty}\limsup_j
       \sup_{\rho>T}\rho^m|H_j(\rho)|=0.            \tag{16}
\]
This is the actual moving-boundary information. Local C0 convergence
alone would not imply it.

## 4. Exact all-dimensional spectral consumer

Let Lh=h-aI_alpha(V^{a-1}h). The explicit critical identity
I_alpha(V^a)=V gives L V=(1-a)V, where 1-a=-2alpha/m!=0.
For H in (15), set h=H-tV/(1-a), so h in X_m and Lh=0.

We now consume the complete component S, including its N=1 case, at the
actual chosen source. With omega=S(x/a_0), phi(omega)=h(x)/V(x) is bounded
and therefore lies in the source's L2(S^N) space. The exact stereographic
Jacobian and chordal formula give
\[
 I_\alpha(V^{a-1}h)=c V T\phi,\qquad
 c=\frac{\Gamma((N+\alpha)/2)}
          {2^\alpha\pi^{N/2}\Gamma(\alpha/2)},\quad
 T\phi(\omega)=\int_{S^N}|\omega-\eta|^{-m}\phi(\eta)d\eta .
\]
All changes of variables are absolute since V^{a-1}|h|<=C V^a, whose
tail exponent is N+alpha. The zeroth Beta integral is
\[
 e_0=\frac{2^\alpha\pi^{N/2}\Gamma(\alpha/2)}
                  {\Gamma((N+\alpha)/2)},\qquad c e_0=1.
\]
The selected corrected Frank--Lieb 1010.5821v3 Section 4.2/Corollary 4.3,
with beta=m/2, has the exact eigenvalue ratios
\[
 e_\ell/e_0=\frac{(m/2)_\ell}{((N+\alpha)/2)_\ell}.  \tag{17}
\]
Weighted kernel integrability has exponent alpha/2-1>-1. Integer beta
uses its fixed-degree Pochhammer limit, not a literal undefined Gamma
quotient. The bounded symmetric operator follows from finite row and
column integrals, and its complete harmonic decomposition is the actual
one in that source. In dimension one use its special normalization and
the two explicit prescriptions for (4.8), as read in the new source gate.

As a direct N=1 check of the imported ratio, set beta=(1-alpha)/2 and
k(theta)=(2sin(theta/2))^{-2beta}. For
e_l=integral_0^{2pi} k(theta)cos(l theta)dtheta, integrate the derivative of
sin(theta)k(theta)cos(l theta). The boundary vanishes as
theta^{1-2beta}, and the remaining terms are integrable since beta<1/2.
This gives
\[
 (l+1-\beta)e_{l+1}+(1-\beta-l)e_{l-1}-2\beta e_l=0 .
\]
Using e_{-1}=e_1, the l=0 case yields e_1/e_0=beta/(1-beta).
Induction gives (beta)_l/(1-beta)_l, exactly (17). The zeroth integral
is the same displayed e_0 at N=1. This internal computation verifies the
special circle normalization; the full spectral completeness remains the
chosen source's decomposition.

The ratio in (17) is 1/a only at ell=1, decreasing strictly afterward,
while ell=0 has ratio one. Thus h belongs exactly to the degree-one
space. In Euclidean coordinates this is the span of the translations
of V and
\[
 Z=mV/2+x\cdot\nabla V=(m/2)V\,\omega_{N+1}.
\]
Radial O(N) invariance removes all translation coordinates. For N=1,
evenness removes omega_1 and retains omega_2, with the same conclusion.
The actual inhomogeneous field is consequently
\[
 H=\frac{t}{1-a}V+sZ.                              \tag{18}
\]
This is a source-consumer kernel proof in X_m, not physical Euclidean
L2, a Fredholm inverse, an IFT, or a conclusion from optimizer uniqueness.

Because V and Z have far coefficients a_0^m and -m a_0^m/2 respectively,
the actual zero coefficient (16) gives
\[
 s=\frac{2t}{m(1-a)},\qquad
 H=\frac{t}{1-a}\left(V+\frac2m Z\right).           \tag{19}
\]
In particular its weighted tail tends to zero, consistently with (16).
This still leaves t; a boundary or spectral calculation alone has not
finished uniqueness.

## 5. Equal original square norms remove the remaining scalar

Use the derived equality A(u_1)=A(u_2) from (1), along with the exact
coordinate map, to obtain
\[
 \int \widehat w_2^2=K^{-N/\alpha}\int w_1^2.
\]
The full calculation is in G Section 6; in original coordinates
widehat w_2(x)=u_2(ell_1(R_2/R_1)x)/M_1, so the only integration factor
is (R_1/R_2)^N=K^{-N/alpha}.

On the common ball, let C_{2,j} be the divided derivative of the same
high inverse squared, extended by zero outside. Its exact ordinary
derivative is
\[
 \frac{d(w^2)}{dv}=
 \frac{2w^p}{b w^{q-2}-(p-2)\mu_1}.
\]
Therefore, with A_j^w=integral w_1^2,
\[
 \int C_{2,j}H_j=
 \frac{1-K^{-N/\alpha}}{d_j}\,A_j^w,\qquad
 \frac{1-K^{-N/\alpha}}{d_j}\to-\frac N\alpha\,t.   \tag{20}
\]
The sign follows from K-1=-t_j d_j. The Taylor remainder divided by
d_j tends to zero because d_j->0 and t_j is bounded.

If 2<p<p_2, put b_*=r-p and k=(p+2-r)/b_*.
The actual finite-L2 tail conclusion gives
A_j^w->L_2=integral w_*^2 in (0,infinity). Local inverse convergence
gives C2_j->(2/b_*)V^k. Its product with H_j is dominated by an
integrable envelope because
\[
 mk+m=2m/b_*=2(N+\alpha)/p>N.
\]
Thus (20) has the legal limit
\[
 \frac2{b_*}\int V^k H=-\frac N\alpha\,t L_2.        \tag{21}
\]
The required integrals are finite and the outer integration-by-parts
boundary vanishes, since V^{k+1}=w_*^2 and k+1=2/b_*.
Specifically
\[
 \int V^k Z=(m/2-Nb_*/2)L_2.
\]
Insert (19) into (21), using 1-a=-2alpha/m. The left hand side becomes
(t/alpha)(N-2m/b_*)L_2, so
\[
 \frac{2t}{\alpha}\left(N-\frac{m}{b_*}\right)L_2=0.
\]
But m/b_*=(N+alpha)/p<N because p>2 and alpha<N. Therefore t=0.

If p>=p_2, including equality, local profile convergence and the
non-L2 critical root imply A_j^w->infinity by Fatou; no divergence rate
is needed at this point. On the entire common ball the interpolated
roots are uniformly comparable to w_1. Indeed both potentials are
two-sided comparable to <x>^{-m}, their inverse uses the same mu_1,
and (9) supplies the uniform high-branch margin. Hence, even when
p+2-q is negative,
\[
 C_{2,j}\le C w_1^{p+2-q},\qquad
 w_1^{q-p}\asymp\langle x\rangle^{-m}.              \tag{22}
\]
For any eta>0, (16) gives a fixed large T and then j large such that
|H_j(x)|<=C eta<x>^{-m} for |x|>T. On this part of B_S1, (22) yields
\[
 |C_{2,j}H_j|\le C\eta w_1^{p+2-q+(q-p)}
                     =C\eta w_1^2.               \tag{23}
\]
On the fixed core B_T, C2_j H_j is uniformly bounded by local positive
inverse convergence. Divide its integral by A_j^w and use A_j^w->infinity:
\[
 \limsup_j\frac{|\int C_{2,j}H_j|}{A_j^w}\le C\eta.
\]
Let eta decrease to zero. Equation (20) forces t=0 again. This argument
does not interchange a divergent limiting pairing; the possibly large
outer mass is retained and divided out using the actual square norm.

In both cases (19) now gives H=0, contradicting the exact preserved
norm ||H||_(X_m)=1 in (15).

## 6. Original conclusion and scope of the new result

Every possible arbitrary same-q countersequence led to a contradiction.
If no uniform epsilon existed, such a strictly decreasing sequence could
be chosen successively, so one epsilon depending only on N,alpha,p works
for every original pair at every q in the asserted right strip. Centered
states must coincide; the reviewed all-state symmetry translates this
back to uniqueness up to one translation. The zero-difference recovery
in Section 3 pays the original peaks, spatial scales and fixed coefficients.

The exact declaration is therefore proved by this author composite,
pending independent complete assessment. It includes N=1, all fractional
alpha in (0,min(2,N)), alpha=1 when N>1, and every p>2 including p_2.
It neither asserts q=r nor an explicit epsilon, all-q uniqueness,
existence, the remaining p<2 cases, or completion of the full original
problem. The logarithmic result (7) is a derived internal mathematical
output of this consumer, not a prior unreviewed assumption.

Information update: the earlier C0 alpha>1 route paid separate shell and
parameter fields. Exact support/trace alignment removes that surface
term before taking differences, at the price of an explicit scalar K.
Actual rate comparisons, full X_m compactness and the ORIGINAL equal
square norm pay that price. The new mechanism handles small alpha
without borrowing an illegal angular estimate. A zero far coefficient,
rather than only a center normalization, removes the surviving kernel
freedom.

Historical C0/old X_m results and source caveats remain unchanged.
The selected Frank--Lieb primary and its declared transitive limits,
the original Maxwell attribution tension and the optional unavailable
thesis retain their exact scope. No novelty, canonical knowledge receipt,
official publication, Lean or whole-parent completion is inferred from
this author document. Parent OPEN; ordinary authorized research continues
after actual independent review and one grouped macro registration.

