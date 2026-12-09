> Internally reviewed paper proof candidate; peer review and Lean verification are pending. The dependency on the stronger TF-014 and TF-015 stationary-class interfaces is retained.

# Remark 1.1: the explicit profile and the radial index-one class

This paper argument tests the exact frozen card `L-tfc-remark11-explicit-optimizer`. It uses the stronger, paper-reviewed stationary-class results inside TF-014 and TF-015. Those inputs are project-internal mathematical results. This record is not a Lean proof or a public acceptance receipt.

## 1. Target and cited inputs

Let $N\ge 1$, $0<\alpha<N$, $p=(N+\alpha+2)/(N+1)$, and $q=2(N+2)/(N+1)$. For the Gamma-normalized Riesz operator $I_\alpha$, put $A(w)=\int|w|^2$, $B(w)=\int|w|^q$, and $D(w)=\int|w|^p I_\alpha(|w|^p)$. The target is
\[
  Q(w)=\frac{D(w)}{A(w)^{2\alpha/N}B(w)^{(N-\alpha)/N}}
  \le Q(v),\qquad v(x)=(1+|x|^2)^{-(N+1)/2},
\]
for all nonzero real $L^2\cap L^q$, with the Gamma expression in the frozen card as $Q(v)$.

The admissibility differences are
\[
  p-1-\frac\alpha N=\frac{N-\alpha}{N(N+1)},\qquad
  q-\frac{2Np}{N+\alpha}=\frac{4\alpha}{(N+1)(N+\alpha)},\qquad
  2p-q=\frac{2\alpha}{N+1}.
\]
In particular $1<p<2$, and $q<2p$.

- GHLM Theorem 1.2 and Lemma 2.3 give a nonnegative radial nonincreasing quotient maximizer and a positive amplitude/spatial rescaling of that maximizer which is an original full-P ground state. These scalings preserve $Q$. [Paper of record](https://doi.org/10.1112/jlms.70115)
- TF-014, in its proof §§1–2 and §§7–9, puts the centered original ground potential in the class of positive bounded continuous radial exact integral solutions with individual two-sided tails of order $N-\alpha$ and exactly one radial eigenvalue above $1$ for the compact Birman–Schwinger operator. The same argument proves at most one member of that class for $0<\alpha<\min(2,N)$, $q\le 2p$. Proof · Review
- TF-015 makes the same class unique at $2<\alpha<N$, $p<2$, throughout $q>2Np/(N+\alpha)$, and admits each centered original ground into it. Proof · Continuation, §7 and original-ground consumer · Review

## 2. Exact stationary profile

Use the constant
\[
C_0=\frac{\Gamma((N-\alpha)/2)}{2^\alpha\Gamma((N+\alpha)/2)}.
\]
The ordinary Riesz bubble identity gives, for $b>0$,
\[
 I_\alpha(b+|x|^2)^{-(N+\alpha)/2}
 = C_0 b^{-\alpha/2}(b+|x|^2)^{-(N-\alpha)/2}.
\]
It follows from the stereographic transform of the constant spherical mode. The constant is obtained by evaluating at the Euclidean origin and using the beta integral. Differentiate at $b=1$. For $b$ in a compact interval about $1$, the derivative of the source is bounded by a fixed multiple of $(1+|x|^2)^{-(N+\alpha+2)/2}$, which is integrable against the Riesz kernel at each fixed $x$. Since $v^p=(1+|x|^2)^{-(N+\alpha+2)/2}$, this gives
\[
 I_\alpha v^p
 = \frac{C_0}{N+\alpha}\left[
    \alpha(1+|x|^2)^{-(N-\alpha)/2}
   +(N-\alpha)(1+|x|^2)^{-(N-\alpha+2)/2}\right].
\]

Choose $a,b_0>0$ by $a^{q-2}=(N-\alpha)/\alpha$ and $a^{2p-2}b_0^{-\alpha/2}=(N+\alpha)/(C_0\alpha)$. Then $u_*(x)=a v(\sqrt{b_0}x)$ satisfies the fixed-coefficient equation, as is seen by matching the two powers in $V_*=I_\alpha u_*^p=u_*^{2-p}+u_*^{q-p}$. Both coefficients are positive, so its potential is positive, bounded, radial, continuous and comparable to $(1+|x|^2)^{-(N-\alpha)/2}$. The profile is an actual exact stationary solution and is in $L^2\cap L^q$.

## 3. An exact index-one test

Write $d=2-p$ and $F(V)=(f^{-1}(V))^p$ for $f(u)=u^{2-p}+u^{q-p}$, $u>0$. The physical linearized operator applied to a real $L^2$ test is $T=\sqrt{F'(V_*)}I_\alpha\sqrt{F'(V_*)}$, with
\[
 F'(V_*)=\frac{p\,u_*^{2p-2}}{d+(q-p)u_*^{q-2}}.
\]
The unitary change $y=\sqrt{b_0}x$ moves the two square-root factors and the kernel so that the weight $F'(V_*)$ becomes $b_0^{-\alpha/2} F'(V_*(y/\sqrt{b_0}))$. Substituting the two scale equations gives
\[
 b_0^{-\alpha/2} F'(V_*(y/\sqrt{b_0}))
 = \frac{c}{C_0}\frac{(1+|y|^2)^{-\alpha}}{N+2+\alpha|y|^2},
 \qquad c=\frac{p(N+\alpha)}{2-p}.
\]
Under stereographic projection set $t=(1-|y|^2)/(1+|y|^2)$, $h=1+t$, $D_s=N+2+\alpha|y|^2$, and $W=c/D_s$. The operator $C_0^{-1}(1+|y|^2)^{-\alpha/2}I_\alpha(1+|y|^2)^{-\alpha/2}$ becomes the spherical integral operator $S$ with normalized constant eigenvalue 1. Indeed, $|\omega-\eta|=|y-z|\sqrt{\Omega(y)\Omega(z)}$, $\Omega(y)=2/(1+|y|^2)$, and the Jacobian is $\Omega^N$. The unitary $L^2$ factors cancel the corresponding kernel weights. The remaining constant is fixed by the bubble identity on the constant mode. Use probability surface measure in the following norms. [Frank–Lieb, Appendix A](https://arxiv.org/pdf/1010.5821#page=9)

On the degree-$\ell$ spherical harmonics, $S$ has eigenvalue
\[
k_\ell=\frac{((N-\alpha)/2)_\ell}{((N+\alpha)/2)_\ell}.
\]
This is Corollary 4.3 with their kernel parameter equal to $(N-\alpha)/2$. Their separate circle normalization includes $N=1$. Ratios of successive eigenvalues are strictly below $1$, and all eigenvalues are positive. In particular $c k_1=N+\alpha+2$ and $c k_2=N+2-\alpha$. In these coordinates $T$ is unitarily equivalent to $M_{\sqrt W} S M_{\sqrt W}$. It is compact self-adjoint because $W$ is bounded and $S$ is compact. The latter follows from $k_\ell\to0$ and finite-dimensional eigenspaces. [Frank–Lieb, §4.2](https://arxiv.org/pdf/1010.5821#page=8)

Let $g=\sqrt W Y$ for any $Y\in L^2(S^N)$, and use a.e. weights below, ignoring the single pole $h=0$. Then
\[
  W^{-1}=k_2+\frac{k_1-k_2}{h},\qquad
  \|Y\|^2=\int |g|^2/W.
\]
On the closed codimension-one subspace $\int\sqrt W Y=0$, put $z=\Pi_1g$. Since degree-one harmonics are antipodally odd and $t$ is odd, $\int h|z|^2=\|z\|^2$. Weighted Cauchy applied to $\langle g,z\rangle=\|z\|^2$ gives $\|z\|^2\le\int |g|^2/h$. This integral is finite on the stated form domain, since $k_1-k_2>0$ and $\int |g|^2/W<\infty$. Therefore
\[
 \langle g,Sg\rangle
 \le k_2\|g\|^2+(k_1-k_2)\|\Pi_1g\|^2
 \le \int |g|^2/W .
\]
This bounds the negative index of $1-T$ by one. The same codimension-one argument restricts to radial functions, since every map commutes with the Euclidean rotations about the stereographic axis, including reflection for $N=1$.

For a radial strict test take $g=h$ and $Y=h/\sqrt W$. It is in $L^2$ because $h^2/W=k_2 h^2+(k_1-k_2)h$, including at the limiting pole. The mean and mean-square of $t$ are $0,1/(N+1)$. Hence the interaction minus the norm is
\[
 \langle h,Sh\rangle-\int h^2/W=(1-k_1)+\frac{k_1-k_2}{N+1}>0.
\]
There is exactly one radial eigenvalue above $1$ counted with multiplicity. No assertion about absence of full-space translation kernel is needed.

## 4. Global comparison and the missing endpoint

For $\alpha\ne2$ the exact $V_*$ is in the same radial index-one class as the centered original ground obtained from a maximizing profile. TF-014 or TF-015 identifies their potentials. The fixed inverse $f^{-1}$ identifies their underlying normalized profiles. The quotient is invariant under the two positive scalings and translation. Therefore $Q(v)=\sup Q$ over the full real comparison class, by the maximizing property of the GHLM profile.

At $\alpha=2<N$, fix a bounded compactly supported nonzero $w$. Take $\alpha\uparrow2$. The kernel prefactors stay bounded and a common local integrable majorant is a fixed multiple of $|x-y|^{2-\varepsilon-N}$. The powers $p_\alpha$ vary continuously and $q$ stays fixed. Dominated convergence gives $Q_2(w)\le Q_2(v)$, using the explicit constant below to pass on the right. For arbitrary real nonzero $w\in L^2\cap L^q$, the nonnegative $w_j=\min(|w|,j)\,1_{B_j}$ increase to $|w|$. Both moments and the nonnegative kernel interaction converge by monotone convergence, with $A,B>0$ in the limit. The bound passes to the full class. This argument needs no assertion of uniqueness among arbitrary Newton stationary solutions.

Finally, the beta integral yields
\[
 A(v)=\pi^{N/2}\frac{\Gamma(N/2+1)}{\Gamma(N+1)},\quad
 b_q:=B(v)/A(v)=\frac{N+2}{2(N+1)},\quad
 D(v)=\frac{C_0}{N+\alpha}[\alpha A(v)+(N-\alpha)B(v)].
\]
The last identity is the product of the explicit potential and source. These give $v\in L^2\cap L^q$, $A(v)>0$, and
\[
 Q(v)=\frac{N(N+\alpha+2)}{N+2}
       \frac{\Gamma((N-\alpha)/2)}{2^{\alpha+1}\Gamma((N+\alpha)/2+1)}
       \left(\frac{b_q}{A(v)}\right)^{\alpha/N}.
\]
This is the frozen expression, and is continuous at $\alpha=2<N$. [GHLM, Remark 1.1 and Appendix A](https://doi.org/10.1112/jlms.70115)
