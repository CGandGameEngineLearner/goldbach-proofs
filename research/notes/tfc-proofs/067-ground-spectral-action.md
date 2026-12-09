> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Route252 ground spectral action

**RIGOROUS_PARTIAL_RESULT.** Author 项目内部记录, 2026-11-28. Independent review pending. The claim concerns all centered nonnegative grounds in the original full-real own-P class at the fixed Gamma/unit tuple \((3,1,3/2,4)\). Every state uses the same physical \(R=10\) analysis chart and keeps its own source mass and complete tails.

## Exact original action on the sphere

Write \(w=\sqrt u\), \(\rho=w^3\), \(V=I_1*\rho=w+w^5\), with \(I_1(x)=(2\pi^2|x|^2)^{-1}\). Put \(v=(1+r^2/100)^{-1}\), \(t=2v-1\), \(\omega=S(x/10)\) and \(W=V/v\). The sphere volume element is \(d\Omega=v^3dx/125\). The chordal identity is
\[
|\omega-\eta|^2=\frac{4}{100}v(x)v(y)|x-y|^2 .
\]
Changing variables in the full convolution, dividing by \(v(x)\), and multiplying the kernel conversion \(4/100\) by the measure factor \(125\) gives
\[
 W=T_0N,\qquad N=5v^{-2}\rho,\qquad
 T_0(\omega,\eta)=\frac{1}{2\pi^2|\omega-\eta|^2}.
\]
On a ground, this \(N\) equals the Route196 \(N_{10}(\omega,W)\) because \(V\) lies in its physical band. The omitted stereographic pole has zero sphere volume. The formulas integrate the full physical source. Route196 proof（原记录索引：common-scale-seven-low.md） and independent review（原记录索引：common-scale-seven-low.md）.

Use the real radial Hilbert space \(H=L^2_{\rm rad}(S^3,d\Omega)\) with the ordinary volume norm. For radial functions \(d\Omega=4\pi\sqrt{1-t^2}\,dt\). In particular \(\|U_l\|_H^2=2\pi^2\), by \(U_l(\cos\theta)=\sin((l+1)\theta)/\sin\theta\). The complete radial basis is \(U_l\) and the orthonormal basis is \(e_l=U_l/\sqrt{2\pi^2}\). To check the factor in the reviewed spectrum, rotation invariance diagonalizes \(T_0\) on the sphere harmonics of each degree. At the north pole,
\[
 (T_0U_l)(1)=\frac{1}{\pi}\int_0^\pi(1+\cos\theta)U_l(\cos\theta)\,d\theta=1 .
\]
The cosine expansion of \(U_l(\cos\theta)\) has constant coefficient \(1\) and no \(\cos\theta\) term for even \(l\), and \(\cos\theta\) coefficient \(2\) and zero constant coefficient for odd \(l\). Dividing by \(U_l(1)=l+1\) gives \(T_0U_l=U_l/(l+1)\). Write \(L=T_0^{-1}\), \(\lambda_l=l+1\), and \(W=\sum_{l\ge0}x_l U_l\) with \(x_l=\langle W,e_l\rangle_H/\sqrt{2\pi^2}\). Route196's orthonormal low coordinates are \(c_l=\sqrt{2\pi^2}\,x_l\).

The reviewed ground bounds \(0<w<1\) and \(r^2V\le48\) give \(0<W\le62/25\) by taking the minimum of \(2+r^2/50\) and \(48/r^2+12/25\) for \(r>0\). Hence \(W\in H\). Since \(w\le V=vW\), the true stationary source satisfies \(0<N\le5vW^3\), so \(N\in H\). If \(N=\sum n_l U_l\), then \(x_l=n_l/\lambda_l\). This pays \(W\in D(L)\) and \(LW=N\) with \(\sum\lambda_l^2x_l^2<\infty\) directly from the stationary equation. Here \(L=(1-\Delta_{S^3})^{1/2}\) on the radial basis, since \(-\Delta_{S^3}U_l=l(l+2)U_l\). The graph energy \(\|LW\|_H^2\) is the squared \(H^1(S^3)\) norm in this convention. At \(r=0\), \(v=1\) and \(W=V>0\). At the far pole \(v=0\), the full-source asymptotic gives \(W=m/(50\pi)>0\), where \(m=\int_0^\infty r^2\rho(r)\,dr\). In particular \(N\) tends to zero there by the displayed source bound.

Define \(A=\int_{\mathbb R^3}u^2\), \(B=\int_{\mathbb R^3}u^4\) and \(D=\int_{\mathbb R^3} V\rho\). The Jacobian and the stationary equation give the exact identity
\[
 D=125\int_{S^3}v^{-2}W\rho\,d\Omega
   =25\langle W,N\rangle_H
   =50\pi^2\sum_{l\ge0}\lambda_l x_l^2 .                 \tag{1}
\]
Multiplying \(V=w+w^5\) by \(\rho=w^3\) gives \(D=A+B\). Own-P means \(3A/2+3B/4-4D/3=0\), so \(B=2A/7\), \(D=9A/7\) and \(E=A/2+B/4-D/3=A/7\). For every ground \(E=g\), the original infimum over the nonzero full-real own-P class. Thus \(D=9g\).

## Exact all-ground ellipsoid

Route234 certified that its positive stationary competitor is on its own original P manifold. Its frozen full degree-509 U-constant bound, with the corrected radius error allowance, is
\[
 A_{\rm ground}\le A_{\rm competitor}\le250\pi^2 n/d ,
\]
where
\[
 n=277719101830822407068413473217364339758390514616179200088,\qquad
 d=6277101735386680763835789423207666416102355444464034512896=2^{192}.
\]
The variational implication is \(g\le E_{\rm competitor}\). The competitor bound gives an upper endpoint for \(g\). Route234 proof（原记录索引：certified-root-ownP-consumer.md） and independent review（原记录索引：certified-root-ownP-consumer.md）.

Consequently every original ground satisfies
\[
 S:=\sum_{l\ge0}\lambda_lx_l^2=\frac{9g}{50\pi^2}
 \ \le\ C:=\frac{45n}{7d},\qquad
 \sum_{l=0}^{6}\lambda_lx_l^2\le C .                    \tag{2}
\]
The equivalent orthonormal-coordinate cut is \(\sum_{l=0}^6\lambda_lc_l^2\le 2\pi^2 C\). Route196's old cut has \(\sum_{l=0}^6 x_l^2\le3844/625\). Translating the older independently reviewed smooth-trial \(A\) cap into these spectral coordinates also gives a looser action ellipsoid, of radius parameter \(C_{\rm old}=(9/350)(256\sqrt{231}/343)\).

## True-state sector and complete tail

For \(r<\infty\), the multiplier of this same state is
\[
 q:=\frac{N}{W}=\frac{5w^2}{v(1+w^4)}
 \le \frac{5w^2}{1+w^4}+\frac{12}{5}\frac{w}{(1+w^4)^2}
 \ <\ \kappa:=\frac{467}{128}<4 .                       \tag{3}
\]
The first inequality uses \(r^2w(1+w^4)\le48\). The first term is at most \(5/2\) by \(2w^2\le1+w^4\), which follows from \((1-w^2)^2\ge0\). The derivative of \(z/(1+z^4)^2\) is \((1-7z^4)/(1+z^4)^3\). Its maximum for \(z\ge0\) is \(7^{-1/4}(7/8)^2<245/512\), using \(7^{-1/4}<5/8\) from \(4096<4375\). Therefore \(q<5/2+(12/5)(245/512)=467/128\). At the center \(q<5/2\). At the far pole \(q\le5vW^2\to0\), so the endpoint extension of \(q\) is zero.

Pointwise \(N^2<\kappa WN\) at each finite radius, with \(N>0\). Integrating and using \(LW=N\) yields the strict sector inequality
\[
 \frac{\|LW\|_H^2}{2\pi^2}<\kappa S,\qquad
 \sum_{l\ge0}\lambda_l(\lambda_l-\kappa)x_l^2<0 .         \tag{4}
\]
For \(k=3\) or \(7\) set
\[
 S_k=\sum_{l<k}\lambda_lx_l^2,\qquad
 M_k=\sum_{l<k}\lambda_l(\kappa-\lambda_l)x_l^2.
\]
All \(\lambda_l\) in the tail \(l\ge k\) are at least \(k+1>\kappa\). Equations (2) and (4) prove \(M_k>0\) and the following conditional bounds:
\[
 \begin{aligned}
 & S_k\le \frac{D}{50\pi^2}\le C,\qquad
   0\le \frac{D}{50\pi^2}-S_k\le C-S_k,\qquad
   \frac{D}{50\pi^2}-S_k<\frac{M_k}{k+1-\kappa},\\
 & \sum_{l\ge k}\lambda_l^2x_l^2
       <\frac{k+1}{k+1-\kappa}\,M_k .                  \tag{5}
 \end{aligned}
\]
Indeed \(\lambda(\lambda-\kappa)\ge(k+1-\kappa)\lambda\) and \(\lambda(\lambda-\kappa)\ge(1-\kappa/(k+1))\lambda^2\) for \(\lambda\ge k+1\). Thus from the first three coefficients (5) bounds the entire action tail, the normalized squared \(H^{1/2}\) norm of the tail, and its normalized squared \(H^1\) norm. For use in the seven-coordinate residual, (4) also requires
\[
 M_7=M_3-\sum_{l=3}^6\lambda_l(\lambda_l-\kappa)x_l^2>0 .
\]
The sector concerns one true state at a time. Route196's all-real difference bound and complete nonlinear reconstruction from seven modes continue to govern the residual map.

## Exact coordinate tests and fixed trial check

The old and new parameters satisfy
\[
 \frac14<\frac9{35}< C<\frac{99549}{350000}
 <\frac{225}{784}< C_{\rm old}<1<\frac{3844}{625} .
\]
For \(9/35<C\), use \(25n>d\). The Route234 reviewed rational inequality \(250n/d<11061/1000\) yields the displayed upper for \(C\). For \(225/784<C_{\rm old}\), use \(\sqrt{231}>15\) and \(225\cdot120050=27011250<27095040=34560\cdot784\). The upper \(C_{\rm old}<1\) follows from \(\sqrt{231}<16\). Thus the normalized seven-vector \((15/28,0,\ldots,0)\) passes the Route196 radius, the looser old-action ellipsoid and the projected sector inequality. Its low action alone excludes it from the new ellipsoid, independently of all higher coefficients.

For a surviving test that includes the complete Route196 high reconstruction, take \(x_0=s=1/8\) and \(x_1=\cdots=x_6=0\). Use the volume-normalized \(L^2\) norm \(\|f\|_{\rm av}=\|f\|_H/\sqrt{2\pi^2}\) and let \(h\) be the exact Route196 high field. For the constant low input \(s\), \(vs\) is in the extension band because \(vs\le s\) and \(r^2vs\le100s<48\). Hence \(0\le N_{10}(\omega,s)\le5vs^3\). The reviewed \(7/8\) high contraction and the \(1/8\) norm of the high part of \(T_0\) give \(\|h\|_{\rm av}\le\|N_{10}(\cdot,s)\|_{\rm av}\le5s^3\). The exact high equation then gives \(\|Lh\|_{\rm av}\le\|N_{10}(\cdot,s+h)\|_{\rm av}\le5s^3+7\|h\|_{\rm av}\le40s^3\). Thus the completed spectral action is at most \(s^2+200s^6=537/32768<1/4\), since each high \(\lambda_l\ge8\). Its sector sum is at most \(-(\kappa-1)s^2+1600s^6=-289/8192<0\). This vector survives both spectral conditions. Its degree-zero residual is nonzero because the absolute degree-zero coefficient of \(N_{10}(\cdot,s+h)\) is at most \(40s^3<s\).

The old unscaled smooth quotient trial \(u_{\rm tr}(r)=(1+r^2)^{-2}\) has \(D_{\rm tr}=9\pi^2/256\) in the reviewed calculation. For its own source \(\rho_{\rm tr}=u_{\rm tr}^{3/2}\) and convolution \(V_{\rm tr}=I_1*\rho_{\rm tr}\), (1) holds directly with \(N_{\rm tr}=5v^{-2}\rho_{\rm tr}\). Both fields have finite \(H\) norm since \(\rho_{\rm tr}=O(r^{-6})\) and the potential is bounded with \(O(r^{-2})\) tail. Equivalently the convolution is \(V_{\rm tr}=(r^2+3)/(8(1+r^2)^2)\), given by applying the same sphere diagonalization at \(R=1\) to the degree-one source \(\tfrac12 v_1\), \(v_1=(1+r^2)^{-1}\). Its \(S=9/12800\) lies inside both action ellipsoids. Its graph energy is \(\|N_{\rm tr}\|_H^2/(2\pi^2)=703/128000\), since \(\|N_{\rm tr}\|_H^2=(1/5)\int (1+r^2/100)(1+r^2)^{-6}\,dx\) and the two integrals without and with the factor \(r^2\) are \(7\pi^2/128\) and \(3\pi^2/128\) by the radial beta integral. The graph-energy to action ratio \(703/90>4\) therefore excludes this trial's full profile from the sector. Its role is the reviewed variational quotient comparison. The separate Route234 stationary competitor meets the action upper by its own-P identity and its certified cap. Reviewed smooth trial（原记录索引：finite-q4-smooth-quotient-trial-mass-peak-nonauthor-sol-v1.md）.

## Scope and reuse

The fixed chart, full spectrum, complete high reconstruction, physical peak and mass envelope, Pohozaev identities, and Route234 cap are existing inputs. Formula (1) is a direct consequence of the existing chart and spectrum. The quantitative result here combines it with the corrected Route234 own-P cap in the normalized seven-coordinate domain and supplies (3)–(5) for complete actual-state tails. The algebraic coordinate tests verify a strict change in the necessary domain. Earlier source-moment cuts and local reference certificates have different consumers. The reuse comparison is bounded to the declared local records.

Ground identification, a global filtered zero count or a strict global original-pair comparison, and original fixed-q4 uniqueness remain open. Coverage remains incomplete. Verification in this record consists of exact identities and elementary comparisons for independent review.
