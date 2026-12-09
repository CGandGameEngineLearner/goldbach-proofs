> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Original-scale hard-cap limit of every large-q ground-state sequence

Author `项目内部记录`, 2026-09-10. Complete source-dependent INFORMAL author proof,
pending independent full mathematical review. The conditional compactness
component was authored by `项目内部记录`; its entire consumed
chain is composed and justified below. The preparatory source/design screen
was authored by `项目内部记录`. Neither component is
treated as a previously accepted hard-cap theorem.

This proof follows actual source/design admission
`audits/large-q-hard-cap/admission.json`, SHA256
6F041629DA84CDD35BA076CCE2E7B80FD4198AE21E7E71AC7C80D857292DC4ED,
and the separately frozen declaration-first fidelity. Its operative statement
is `statement.md`, SHA256
4437D6D734C6FCCE27A0A0F323FDAEF60DEA8E49C172E842BE1DB569D7FA7183.
The exact consumed mathematical and context inputs are in `proof-inputs.json`.
Source admission is not a mathematical verdict on this proof.

## 1. The theorem and the precise individual inputs

Fix
\[
 N\ge2,\quad0<\alpha<\min(2,N),\quad
 1+\alpha/N<p<2,\quad
 a=2-p,\quad m=N-\alpha,\quad K=p/a,\quad H=N(p-1)-\alpha>0.
\]
Let any sequence of finite admissible exponents \(q_j\to\infty\) and any
original nonnegative nonzero ground state \(u_j\) at each exponent be given.
Original means the Gamma-normalized unit equation in the original
\(L^2\cap L^{q_j}\) domain, with the minimum of the original energy over
**all real nonzero competitors on their own original Pohozaev constraint**.
No fixed mass, selected branch, H1 assumption or initial uniform estimate is
introduced. Existence at each exponent is not an additional conclusion.

Each state is centered by the existing all-original-state symmetry result.
This only translates it. There will be no amplitude or spatial dilation of
the sequence, no mass normalization, and no quotienting of original scales.
Discard finitely many indices whenever necessary below; eventually \(q_j>2p\).

The actual source-dependent individual profile interface is Sections 2--4 of
`fractional-threshold-design/large-q-original-profile-applicability.md`, SHA256
C70F6E6A0AA8EC8852A312F5B3885892AAAB8E2645FBE87BA81130C0DB5900F9.
The current admission checks this interface for **every fixed finite q>2p**,
not just the old q<=2p or one-dimensional sector. It supplies
\[
 u_j>0\text{ continuous, bounded, radial nonincreasing},\quad
 \rho_j=u_j^p\in L^1,\quad
 V_j=I_\alpha*\rho_j=u_j^a+u_j^{q_j-p},\quad
 V_j\in X_m,
 \tag{1.1}
\]
where \(\|h\|_{X_s}=\sup_x\langle x\rangle^s|h(x)|\).
The constants in these facts are individual. Only finite weighted norms,
positivity, continuity and the exact equation are used; no individual
constant is asserted uniform. Its gradient, C1 or kernel conclusions are
unneeded. The all-state symmetry source and actual independent acceptance
are bound separately. Original radial existence alone is not this bridge.

We use the fixed HLS inequality at \(t=2N/(N+\alpha)\), with the original
positive Gamma kernel multiplier. Frank--Lieb 1010.5821v3, (1.1)/Theorem 2.1,
is the checked source. No sharp equality case, critical bubble, sphere
spectrum, hard-cap compactness or fixed-probability theorem is imported.
All q-uniform estimates and all limiting conclusions are proved below.

The conclusion is exactly the declared original-scale subsequential limit:
\(u_j\to u\) uniformly and strongly in L2, \(\rho_j\to u^p\) uniformly and
strongly in L1, and \(V_j\to V\) uniformly. The positive continuous radial
limits vanish at infinity and satisfy
\[
 u(0)=1,\qquad u=\min(V^{1/a},1),\qquad
 V=I_\alpha*\min(V^K,1).
 \tag{1.2}
\]
We will also prove the retained positive reaction, exact limiting identities
and the full capped own-P variational property in Sections 7--8. No cap
uniqueness, cap nondegeneracy, whole-sequence convergence to a single profile
or finite-large-q uniqueness is asserted.

## 2. Absolute scale bounds from the original minimum

At a fixed q write
\[
 A(z)=\int|z|^2,\quad B_q(z)=\int|z|^q,\quad
 D(z)=\int(I_\alpha*|z|^p)|z|^p,\quad C_q(z)=A(z)/2+B_q(z)/q.
\]
For a nonzero original competitor, D is positive and finite: its critical
root exponent \(pt=2Np/(N+\alpha)\) lies strictly between 2 and q, so HLS
and interpolation apply. Set
\[
 e_A(q)=\frac{q(N+\alpha)-2Np}{N(q-2)},\qquad
 e_B(q)=\frac{2H}{N(q-2)}.
 \tag{2.1}
\]
Both are positive, their sum is \((N+\alpha)/N\), and
\(2e_A+qe_B=2p\). The quotient
\(Q_q(z)=D(z)/(A(z)^{e_A}B_q(z)^{e_B})\) is invariant under positive
amplitude and spatial scaling.

Every original state attains the global maximum \(\mathcal C_q\) of this
quotient. We recall the complete comparison, so the all-state quantifier
does not depend on a forward optimizer construction. Given a real competitor
z, let \(\widetilde z(x)=c|z|(x/t_0)\), choosing positive c,t0 by
\[
 c^{q-2}=\frac{B_q(u)A(z)}{A(u)B_q(z)},\qquad
 t_0^N=\frac{A(u)}{c^2 A(z)}.
\]
Then \(A(\widetilde z)=A(u)\), \(B_q(\widetilde z)=B_q(u)\). A larger
quotient would therefore give a larger D at the same C. For any nonzero w,
its spatial dilation \(w_s(x)=w(x/s)\) has its own original P=0 exactly at
\[
 s^\alpha=\frac{2pN C_q(w)}{(N+\alpha)D(w)}.
 \tag{2.2}
\]
There its energy is
\[
 E_q(w_s)=\frac{\alpha}{N+\alpha}s^N C_q(w)
  =c_{N,\alpha,p} C_q(w)^{(N+\alpha)/\alpha}D(w)^{-N/\alpha}.
 \tag{2.3}
\]
This is strictly decreasing in D at fixed C. Since the original u already
has P=0, a larger quotient produces a legal competitor with energy below
its minimum, a contradiction. All transformations are only in this
competitor argument, not a normalization of the sequence.

HLS/interpolation give \(\mathcal C_q\le C_H\), with C_H independent of q.
The legal trial function \(1_{B_1}\) gives the exact independent lower bound
\[
 \mathcal C_q\ge
 \frac{D(1_{B_1})}{|B_1|^{(N+\alpha)/N}}=:c_*>0.
 \tag{2.4}
\]
Local integrability of the Riesz kernel on a bounded ball ensures the
numerator is finite and positive. No regularity of this competitor is
required by the original real L2/Lq comparison class.

Multiplication of the original equation by u is legal since A,B,D are
finite; it gives \(D=A+B\). Its own P identity then gives
\[
 \frac{B}{A}=\frac{H}{N+\alpha-2Np/q}.
 \tag{2.5}
\]
Thus \(r_A=A/D\) and \(r_B=B/D\) tend respectively to
\((N+\alpha)/(Np)\) and \(H/(Np)\), with both uniformly bounded away
from zero for large q. The exact quotient equality reads
\[
 D=\left(\mathcal C_q r_A^{e_A(q)}r_B^{e_B(q)}\right)^{-N/\alpha}.
 \tag{2.6}
\]
The exponents are uniformly bounded and nonnegative. Equations (2.4)--(2.6)
prove, uniformly over all chosen original states and all sufficiently large j,
\[
 0<c\le A_j,B_j,D_j\le C<\infty.
 \tag{2.7}
\]
No convergence of the best constants was assumed.

## 3. Fixed-exponent potential control and peaks tending to one

Choose a fixed \(Q_0>\max(2p,Np/\alpha)\). Once \(q_j\ge Q_0\), interpolation
between L2 and Lqj, using (2.7) and \(\|u_j\|_{q_j}=B_j^{1/q_j}\), bounds
\(\|u_j\|_{Q_0}\) uniformly. Consequently
\[
 \|\rho_j\|_s+\|\rho_j\|_t\le C,\qquad
 s=Q_0/p>N/\alpha,\quad t=2/p>1.
 \tag{3.1}
\]
Here t is an auxiliary exponent, not the HLS exponent of Section 1. Splitting
the potential at \(|x-y|=1\), Holder with s controls the near part because
\(m s'<N\); Holder with t controls the exterior because
\[
 m t'=2(N-\alpha)/(2-p)>N.
\]
The latter follows from \(Np>2\alpha\), which follows from
\(Np>N+\alpha>2\alpha\). Both kernel integrals are finite independently of x.
Therefore
\[
 \|V_j\|_\infty\le C. \tag{3.2}
\]
This step does not use a uniform density L1 bound.

For \(M_j=u_j(0)=\|u_j\|_\infty\), (1.1) and (2.5) give
\[
 M_j^{q_j-p}\le V_j(0)\le C,
 \qquad M_j^{q_j-2}\ge B_j/A_j\ge c>0.
 \tag{3.3}
\]
Taking roots with exponents tending to infinity proves \(M_j\to1\).
In particular u_j and rho_j are now uniformly bounded everywhere. The lower
peak bound comes from the two exact constraints, not merely a norm upper bound.

## 4. Uniform tails: individual finite norms before absorption

Radial nonincrease and (2.7) imply \(u_j(r)^2\le C r^{-N}\) for r>0.
Since \(V_j\ge u_j^a>0\), the actual source coefficient satisfies
\[
 W_j=\rho_j/V_j\le u_j^{p-a}=u_j^{2p-2}
       \le C r^{-N(p-1)}.
 \tag{4.1}
\]
The strict inequality \(N(p-1)>\alpha\) has a fixed positive margin. For
every eta>0 there is a radius R>=1, independent of large j, such that
\(W_j(y)\le\eta |y|^{-\alpha}\) when |y|>R.

For each fixed \(0<\sigma<m\), the elementary kernel bound
\[
 I_\alpha*(1_{|y|>R}|y|^{-\alpha}\langle y\rangle^{-\sigma})(x)
       \le C_\sigma\langle x\rangle^{-\sigma}
 \tag{4.2}
\]
holds with a constant independent of R>=1. Here is a direct proof. For
\(r=|x|\ge2\), split at |y|<r/2, r/2<=|y|<=2r, and |y|>2r, retaining
the cutoff |y|>R. The three bounds are respectively
\[
 Cr^{-m}\int_1^{r/2}s^{N-1-\alpha-\sigma}\,ds,
 \quad Cr^{-\alpha-\sigma}\int_{|h|<3r}|h|^{-m}\,dh,
 \quad C\int_{2r}^{\infty}s^{-1-\sigma}\,ds.
\]
Each is at most \(C_\sigma r^{-\sigma}\), using \(0<\sigma<m\).
Empty integrals contribute zero. On |x|<2 the source is cut off from zero,
the kernel is locally integrable, and the far integral converges. This proves
(4.2) without a derivative estimate or an assumption alpha>1.

For each individual j, \(V_j\in X_m\subset X_\sigma\) is already supplied
by (1.1). Now decompose the actual equation as
\[
 V_j=F_j+I_\alpha*(1_{|y|>R} W_j V_j),\qquad
 F_j=I_\alpha*(1_{|y|\le R}\rho_j).
\]
At fixed R the newly uniform density bound gives \(\|F_j\|_{X_\sigma}\le C_R\):
on a fixed enlarged ball use local kernel integrability, and outside use the
bounded core mass times \(|x|^{-m}\). Equation (4.2) yields
\[
 \|V_j\|_{X_\sigma}\le C_R+\eta C_\sigma\|V_j\|_{X_\sigma}.
\]
Choose eta so that \(\eta C_\sigma<1/2\). Subtraction is legitimate because
each norm is finite before the inequality. We conclude
\[
 V_j(x)\le C_\sigma'\langle x\rangle^{-\sigma}. \tag{4.3}
\]
Every constant here is newly uniform; the old individual constants only
initialized finiteness and do not enter the resulting bound.

The original strict parameter inequality is equivalent to
\(mp/a>N+\alpha\). Choose sigma<m sufficiently close to m so that
\(\beta=\sigma p/a>N\), and set \(\beta_2=2\sigma/a>\beta>N\).
The global equation implies \(u_j\le V_j^{1/a}\), hence
\[
 \rho_j(x)\le C\langle x\rangle^{-\beta},\qquad
 u_j(x)^2\le C\langle x\rangle^{-\beta_2}. \tag{4.4}
\]
In particular both density mass and root L2 tails are uniformly integrable.
A further three-region split gives the sharp potential upper bound
\[
 V_j(x)\le C\langle x\rangle^{-m}. \tag{4.5}
\]
Indeed for large r the core |y|<r/2 is bounded by r^{-m} times the uniform
mass. In the comparable annulus the density envelope gives
\(Cr^{-\beta}\int_{|h|<3r}|h|^{-m}dh=Cr^{\alpha-\beta}\), and the outer
region has the same bound. Since beta>N, these are smaller than Cr^{-m}.
For bounded x use the uniform density and mass bounds.

## 5. Compactness and the scalar inverse at the unchanged scale

The potentials are locally equicontinuous uniformly in j. To verify this
without a spatial derivative, take x,x' in a fixed compact set. In balls
of radius delta around the kernel singularities, bounded density bounds
the integrals by \(C\delta^\alpha\). Away from those balls and within a
fixed large source ball the kernel is uniformly continuous, and density
mass is uniformly bounded. The distant source integral has uniformly small
kernel and uniformly bounded mass. First choose delta small and the source
ball large, then |x-x'| small. This is a uniform modulus on every compact
set. Arzela--Ascoli and a diagonal extraction give locally uniform V_j->V.
The common tail (4.5) upgrades it to uniform convergence on all space.

Let g_q be the increasing inverse of \(s\mapsto s^a+s^{q-p}\) on
\([0,\infty)\). For every fixed v>=0,
\[
 g_q(v)\longrightarrow g_\infty(v):=\min(v^{1/a},1). \tag{5.1}
\]
For 0<=v<1 the roots are bounded by v^{1/a}<1, so their large-power term
vanishes and the remaining equation gives the limit. For v>1, the bound
\(g_q(v)\le v^{1/(q-p)}\) gives limsup<=1. A subsequential limit below
one would give \(v=s^a<1\), a contradiction. For v=1 the roots are below
one; the same contradiction rules out any limit below one. This also covers
v=0 by the exact zero root. Each g_q is increasing in v and g_infinity is
continuous; a finite partition of any compact v interval brackets g_q by
its values at partition endpoints and proves compact-uniform convergence.
Monotonicity in q is unnecessary and is not assumed.

All V_j lie in one bounded interval by (3.2). The uniform convergence of
V_j, (5.1), and uniform continuity of g_infinity on this interval imply
\[
 u_j=g_{q_j}(V_j)\to u=g_\infty(V)\quad\hbox{uniformly on all space}.
 \tag{5.2}
\]
Uniform boundedness and continuity of s^p on a common compact interval
give uniform \(\rho_j\to\rho=u^p\). The envelopes (4.4) pass to the
limits and dominate the squared root differences and density differences.
Dominated convergence proves
\[
 \|u_j-u\|_2\to0,\qquad\|\rho_j-\rho\|_1\to0. \tag{5.3}
\]
For instance \(|u_j-u|^2\le2u_j^2+2u^2\) has the second envelope; both
limits are a.e. and in fact uniform. This is strong compactness at the
original fixed scale, not a weak or normalized conclusion.

For completeness, the potential limit is exactly the potential of the
limiting density. For any fixed delta>0, the difference on |x-y|<delta is
bounded by \(C\delta^\alpha\|\rho_j-\rho\|_\infty\); on its complement
it is bounded by \(C\delta^{-m}\|\rho_j-\rho\|_1\). Both tend to zero,
uniformly in x. Therefore
\[
 V=I_\alpha*\rho=I_\alpha*\min(V^K,1). \tag{5.4}
\]
The original Gamma multiplier has never changed.

## 6. Nonzero, continuous positive profiles with a genuine tail

Uniform convergence preserves continuity and radial nonincrease of V,u,rho.
Equation (3.3) gives u(0)=1. Continuity then gives a set of positive measure
where u>0, so \(A_\infty=\int u^2>0\) and rho is nonzero. Since the Riesz
kernel is positive, (5.4) gives V(x)>0 at every x, whence u(x)>0 and rho(x)>0
everywhere. The common decaying envelopes and (4.5) give decay of all three
limits. Also 0<u<=1 by (5.2). In particular this limiting density is not
a ball indicator; it retains a positive whole-space tail.

The extraction was made from an arbitrary sequence of arbitrary original
states. Thus every such sequence admits a subsequence with all these
properties. No uniqueness of that subsequential limit has been used, and
no whole-sequence convergence to one universal profile follows here.

## 7. The nonvanishing reaction and the exact limiting constraint

Retain the undivided large-power term through the pointwise equation:
\[
 u_j^{q_j}=\rho_j(V_j-u_j^a)\ge0. \tag{7.1}
\]
It converges pointwise to \(\rho(V-u^a)=(V-1)_+\). For V<=1 this is zero;
for V>1 one has u=rho=1, so it equals V-1. The right side of (7.1) is at
most \(C\rho_j\), dominated by the integrable first envelope in (4.4).
Consequently
\[
 B_j\to B_\infty:=\int(V-1)_+,
 \qquad D_j=\int\rho_j V_j\to D_\infty:=\int\rho V.
 \tag{7.2}
\]
The D convergence also follows from uniform potentials and strong L1
density. Taking limits in (2.5) and D=A+B yields
\[
 B_\infty=\frac{H}{N+\alpha}A_\infty>0,\qquad
 D_\infty=\frac{Np}{N+\alpha}A_\infty. \tag{7.3}
\]
Thus the cap is active on a nonempty open set: continuity and positive
integral imply V>1 somewhere. The undivided reaction has not vanished.

For a real root variable z define
\[
 E_\infty(z)=\frac12\int|z|^2-\frac1{2p}D(z),\qquad
 P_\infty(z)=\frac N2\int|z|^2-\frac{N+\alpha}{2p}D(z).
\]
Equation (7.3) gives the limit's own \(P_\infty(u)=0\). Since B_j is
bounded and q_j tends to infinity, only B_j/q_j disappears, and
\[
 E_{q_j}(u_j)\to E_\infty(u)
     =\frac{\alpha}{2(N+\alpha)}A_\infty>0. \tag{7.4}
\]
Replacing B_j by zero before this passage would give a wrong limiting
balance; (7.1)--(7.3) pay exactly the retained reaction in the statement.

## 8. Legal recovery for the entire real capped own-P class

Let z be any real nonzero L2 function with |z|<=1 a.e. and
\(P_\infty(z)=0\). Its interaction is finite without any L1 density or
smoothness premise: since \(pt=2Np/(N+\alpha)>2\), the cap and L2 imply
\(\int|z|^{pt}\le\int|z|^2<\infty\), so HLS applies. D is strictly
positive. For each finite q_j>=2, z belongs to the original L2/Lq_j class
and \(B_{q_j}(z)\le A(z)\). Restore the original finite-q constraint by
\(z_{s_j}(x)=z(x/s_j)\), where (2.2) and the competitor's own P_infinity
give
\[
 s_j^\alpha=\frac{2pN C_{q_j}(z)}{(N+\alpha)D(z)}
      =1+\frac{2B_{q_j}(z)}{q_j A(z)}\longrightarrow1. \tag{8.1}
\]
The dilation preserves the cap, real character and nonzero L2/Lq_j domain.
It has its own original P_qj=0, exactly rather than up to an error.
Using (2.3),
\[
 E_{q_j}(z_{s_j})=\frac{\alpha}{N+\alpha}s_j^N C_{q_j}(z)
       \longrightarrow\frac{\alpha}{2(N+\alpha)}A(z)=E_\infty(z).
 \tag{8.2}
\]
The final equality uses this z's own limiting constraint. By the original
global minimum, \(E_{q_j}(u_j)\le E_{q_j}(z_{s_j})\). Along the already
chosen subsequence, (7.4) and (8.2) imply \(E_\infty(u)\le E_\infty(z)\).
This works for each arbitrary real capped own-P competitor; the subsequence
does not depend on z, since its convergence was fixed before any comparison.
Together with u's own cap, nonzero character and P_infinity identity, it
proves exactly the declared minimizing property. There is no prescribed
integral rho, probability constraint, branch selection or H1 restriction.

## 9. Scope of the composed result and remaining parent work

Sections 2--8 prove all seven obligations in the actual admission. The
q-independent quotient trial fixes the absolute scale; fixed-exponent
Holder estimates fix the potential and peak scale; the original strict
gap N(p-1)>alpha supplies an exterior coefficient small enough for a
legitimate finite-norm absorption. The resulting uniform tails pay strong
compactness and retain the positive reaction. Exact spatial restoration
pays the entire capped own-P comparison class.

This complete author proof requires independent review of every consumed
conditional component and interface before informal acceptance. It does
not claim novelty, library receipt, canonical publication or machine proof.
The old individual profile interface and classical HLS/symmetry sources
remain explicitly source-dependent; they are not silently upgraded to
formal proofs. No ordinary-gradient or shell derivative estimate was used.

The parent uniqueness problem is still OPEN. Cap uniqueness and its
linearized kernel, followed by a justified transfer to all finite-large-q
original states, remain different obligations. The original alpha endpoint
question is also distinct from this q-limit. This internal result would
return C to B for a concrete next test under continuous authorization.
No Lean, scaffold or formalization has been started.
