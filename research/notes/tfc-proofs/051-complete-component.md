> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Joint p-to-two and critical-q component
项目内部证明稿。
Status: COMPLETE INFORMAL AUTHOR COMPONENT, awaiting independent complete mathematical review. This is the UQ1/UQ2 component of the single admitted uniform-q macro, not an independent acceptance or a separate publication.

The unchanged parent declaration has SHA256
`573561782FEE48CEFF16F0002F008C72CDF63D75F47F39F9BEC3D23D1ED35C14`.
Actual source admission is `../../../audits/fractional-p2-right-uniform-q/source-semantic-admission.md`, SHA256 `3B915C3618389A8CD81673FB0DFFBFE545FA923892467B411E33E812BFD187EE`, with the actual verdict/final readback and root consumption pinned in `input-map.json`. Its pressure-only-neighborhood exclusion is retained; no pressure theorem is used in this component.

The author previously wrote source screens and distinct components and has retained the root's design context. This is not blind or independent review. The old fixed-p profile/tail/alignment proofs were read as prototypes. Every parameter-dependent estimate needed below is proved jointly; their fixed-p constants are not called uniform. No additional source search, checker, numerical/CAS calculation, canonical write, Stage C or Lean is used.

## 1. Component assertion and actual primitive interfaces

Fix an integer N>=1 and 0<alpha<min(2,N). Set

    m=N-alpha, t=2N/(N+alpha), t'=2N/m,
    r0=2t=4N/(N+alpha), b0=r0-2=2m/(N+alpha),
    a=(N+alpha)/m=2/b0.

In particular m>0, 1<t<2, b0>0 and a>1. Let

    p_j=2+epsilon_j>2, epsilon_j->0,
    r_j=p_j t, q_j=r_j+delta_j, delta_j>0, delta_j->0.

There is NO relation between epsilon_j and delta_j and neither sequence needs to be monotone. Eventually 2<q_j<2p_j, b_j=q_j-p_j->b0 and tau_j=q_j-2->b0. Finitely many initial indices never affect a conclusion.

For each j, take ANY actual nonnegative original ground state u_j: it is nonzero in L2(R^N) intersect L^{q_j}, satisfies the original unit-coefficient equation with the exact Gamma kernel, and attains the minimum of E_j over ALL real nonzero functions in that original space with their OWN P_j=0. Center it by the actual accepted every-state symmetry theorem. There is no H1, mass, support, branch, closeness, uniform peak or tail hypothesis.

The original structural theorem gives a bounded radial nonincreasing representative, positive on B_{R_j}, zero outside, and a continuous bounded radial potential. Its interior representative has the central value M_j=u_j(0)=ess sup u_j. The separately reviewed original full-P Maxwell law supplies its actual inner trace L_j, with

    L_j^{tau_j}=q_j epsilon_j/(2b_j),
    Vb_j=L_j^{-epsilon_j}+L_j^{b_j},
    (I_alpha*u_j^{p_j})(R_j)=Vb_j.                 (1.1)

These are accepted individual-state interfaces, not new assumptions on the public class. The historical GHLM numerical jump/class-attribution tension remains unresolved; this proof consumes the actual separately reviewed variational shell law, not numerical evidence.

Write the original Riesz prefactor as

    c_R=Gamma(m/2)/(pi^{N/2} 2^alpha Gamma(alpha/2)).

The corrected Frank--Lieb source supplies sharp bilinear HLS on the FIXED density space L^t, including signed inputs, and classifies all nonnegative nonzero equality densities in every N, including N=1. In this normalization put

    c0=Gamma(m/2)/(2^alpha Gamma((N+alpha)/2)),
    a0=c0^{-1/alpha},
    J_N=pi^{N/2} Gamma(N/2)/Gamma(N),
    C_H=c0 J_N^{-alpha/N},
    rho_*(x)=(1+|x|^2/a0^2)^{-(N+alpha)/2},
    V(x)=(1+|x|^2/a0^2)^{-m/2}, w_*=rho_*^{1/2}.

Thus I_alpha rho_*=V. Define the two distinct finite positive constants

    D_*=a0^N J_N=C_H^{-N/alpha}=int V rho_*,
    L_*=int rho_*=a0^N pi^{N/2} Gamma(alpha/2)/Gamma((N+alpha)/2),
    kappa_*=(N+alpha)/(2N b0) * D_*/L_*.             (1.2)

The component proves, for every such original sequence, in the ACTUAL peak gauge

    ell_j^alpha=M_j^{q_j-2p_j}, mu_j=M_j^{2-q_j},
    w_j(x)=u_j(ell_j x)/M_j, rho_j=w_j^{p_j},
    v_j=I_alpha rho_j, S_j=R_j/ell_j,

that

    M_j,S_j->infinity, ell_j,mu_j->0,
    rho_j->rho_* strongly in L^t and L1,
    w_j->w_* locally uniformly and strongly in L2,
    v_j->V in X_m,  ||h||_{X_m}=sup_x <x>^m |h(x)|,
    delta_j log M_j->0, delta_j log S_j->0,
    mu_j/delta_j->kappa_*>0,
    R_j M_j^{p_j/(N+alpha)}->a0.                    (1.3)

It also proves that two arbitrary centered original states at the SAME (p_j,q_j) coincide for every sufficiently large j. Equivalently, for this fixed N,alpha there is a positive joint-corner width eta such that original states are unique modulo translation whenever 0<p-2<eta and 0<q-2Np/(N+alpha)<eta. This is only the joint critical component; the compact-middle and q-four parts of the parent macro are outside it. Existence at each finite admissible tuple remains the exact original GHLM existence interface, not construction of a state at delta=0.

## 2. Full-real-own-P maximality and joint sharp-norm bounds

For a fixed member (p,q) of the parameter sequence and a nonzero real z in L2 intersect Lq, let

    A(z)=int |z|^2, B(z)=int |z|^q,
    D(z)=int (I_alpha*|z|^p)|z|^p,
    C(z)=A(z)/2+B(z)/q,
    P(z)=NC(z)-(N+alpha)D(z)/(2p), E(z)=C(z)-D(z)/(2p).

With r=pt and

    theta=((N+alpha)q-2Np)/(Np(q-2)),
    1/r=theta/2+(1-theta)/q,                         (2.1)

one has 0<theta<1. Interpolation and HLS imply

    0<D(z)<=C_H A(z)^{p theta} B(z)^{2p(1-theta)/q}.

All quantities are finite; positivity follows from the positive kernel and nonzero density. Define Q(z) as D divided by this denominator and C_{p,q}=sup Q over this FULL real class. This supremum is finite and positive without assuming an optimizer.

For each such z choose positive finite A_scale,s_scale by

    A_scale^{q-2}=(1-theta)A(z)/(theta B(z)),
    s_scale^alpha=[A_scale^2 A(z)+A_scale^q B(z)]/[A_scale^{2p}D(z)],

and set y(x)=A_scale |z|(x/s_scale). Direct changes of variables give

    D(y)=A(y)+B(y), A(y)=theta D(y), B(y)=(1-theta)D(y).

Equation (2.1) gives P(y)=0 and E(y)=alpha D(y)/(2Np). Thus y is a legal original competitor; it need not solve the equation. No restricted auxiliary minimization replaces full-real-own-P minimality.

For an actual original state, multiply its a.e. equation by u and integrate. The preceding HLS bound makes every term integrable. Nehari plus its own P=0 give the same three identities. Q is invariant under both of the above transformations and, on these identities,

    Q=K_theta D^{-alpha/N},
    K_theta=theta^{-p theta}(1-theta)^{-2p(1-theta)/q}.

Since E(u)<=E(y), D(u)<=D(y), hence Q(u)>=Q(z) for EVERY original real z. Therefore every state, not just a constructed radial optimizer, satisfies

    Q(u)=C_{p,q}, D(u)=(K_theta/C_{p,q})^{N/alpha},
    A(u)=theta D(u), B(u)=(1-theta)D(u).             (2.2)

In particular two original minimizers at identical (p,q) have exactly equal D,A and B. This is a consequence, not a common-mass premise.

We next take the JOINT limit. For a fixed T use the legal trial

    z_{j,T}=(1+|x|^2)^{-(N+alpha)/(2p_j)} 1_{B_T}.

Its density is the same fixed truncated HLS bubble for every j. With T fixed, p_j->2, q_j/p_j->t, theta_j->0 and dominated convergence on the finite ball show that Q(z_{j,T}) tends to its density HLS quotient. Then T->infinity makes that quotient tend to C_H by strong L^t cutoff convergence and bilinear HLS. Combined with C_{p,q}<=C_H this proves C_{p_j,q_j}->C_H. Since p_j stays bounded, p_j theta_j log theta_j->0, so K_{theta_j}->1 as well.

Consequently, with n_j=||u_j^{p_j}||_t,

    D(u_j)->D_*,
    D(u_j)/C_H <= n_j^2 <= D(u_j)/C_{p_j,q_j},
    n_j^2->D_*/C_H, D(u_j)/n_j^2->C_H.              (2.3)

This argument uses no continuity of a selected state branch or fixed-p result. It proves the same bounds for any arbitrary sequence in the joint regime.

## 3. Peak divergence, actual jump control and local compactness

Set H_j^orig=N(p_j-1)-alpha->m>0. The exact identities yield

    A(u_j)/B(u_j)=(N+alpha)delta_j/[q_j H_j^orig].

Since B(u_j)<=M_j^{q_j-2}A(u_j), M_j^{tau_j}>=c/delta_j for large j. As tau_j stays in a compact positive interval, M_j->infinity. Then ell_j->0, mu_j->0, and mu_j<=A/B=O(delta_j).

Crucially, (1.1) gives

    log L_j=(log epsilon_j+log(q_j/(2b_j)))/tau_j,
    L_j->0, epsilon_j log L_j->0,
    L_j^{-epsilon_j}->1, L_j^{b_j}->0, Vb_j->1.     (3.1)

There is no assertion about delta_j |log L_j| or epsilon_j log M_j. Either can be uncontrolled at this stage and neither is used below.

The exact convolution scaling and original equation give

    v_j=M_j^{-b_j}(I_alpha*u_j^{p_j})(ell_j .),
    v_j=mu_j w_j^{-epsilon_j}+w_j^{b_j} on B_{S_j},
    v_j(0)=1+mu_j, v_j(S_j)=M_j^{-b_j}Vb_j.         (3.2)

Radial nonincrease of the density implies radial nonincrease of its potential by reflection pairing, with kernel truncation and Tonelli justifying the locally integrable singularity. Thus 0<=v_j<=1+mu_j everywhere and the exterior potential is at most the boundary potential. On the support w_j>=L_j/M_j; hence the negative-power correction is at most L_j^{-epsilon_j}M_j^{-b_j}. Outside, w_j=0 and v_j<=Vb_j M_j^{-b_j}. As b_j->b0>0, (3.1) proves the GLOBAL bound

    ||v_j-w_j^{b_j}||_infinity <=C M_j^{-b_j}->0.    (3.3)

Negative powers are never evaluated in vacuum. Either value on the boundary sphere changes no integral. Formula (3.3), not fictitious continuity across the actual jump, controls that jump.

A direct density-norm change of variables gives the sign-critical identity

    ||rho_j||_t=M_j^{-(N+alpha)delta_j/(2alpha)} n_j. (3.4)

Eventually M_j>1, so these norms are uniformly bounded by (2.3). The HLS quotient is invariant under the same change, giving

    D_R(rho_j)/||rho_j||_t^2->C_H,                 (3.5)

where D_R is the Riesz bilinear form on densities.

Here is local potential compactness with joint constants. On a fixed ball B_K, split the difference of potentials at |y|<=2K+2 and its complement. In the first region 0<=rho_j<=1 and L1 translation continuity of the truncated kernel gives a common modulus. On the second, the kernel derivative is bounded by C_K |y|^{-m-1}; the difference is at most

    C_K |x-x'| int |y|^{-m}rho_j(y)dy
       =C_K |x-x'| v_j(0)/c_R.

Thus v_j are locally equicontinuous and bounded. From any subsequence extract a further one with v_j->v locally uniformly, v(0)=1 and 0<=v<=1. Uniform continuity of the inverse powers on a fixed compact positive exponent interval and (3.3) give

    w_j->w=v^{1/b0}, rho_j->rho=w^2=v^a

locally uniformly. In particular rho is nonzero. Reflexivity and (3.4) give a further weak L^t limit, identified with this rho by compactly supported tests. Bilinear HLS gives the bounded linear map I_alpha:L^t->L^{t'}. Its weak convergence and the local uniform convergence identify

    v=I_alpha rho, rho=v^a.                         (3.6)

There is no free remote constant: the weak L^{t'} limit fixes the actual potential distribution. Its continuous representative agrees with v locally.

## 4. Strong fixed-density norm and exact bubble normalization

We give the splitting argument rather than import compactness of near optimizers. If f_j->f a.e. with bounded L^t norm, h_j=f_j-f, then for each eta>0 the elementary mean-value/Young bound is

    ||A+B|^t-|A|^t|<=eta |A|^t+C_eta |B|^t.

For e_j=|f_j|^t-|h_j|^t-|f|^t, e_j->0 a.e. and
(|e_j|-eta |h_j|^t)_+ is bounded by (C_eta+1)|f|^t. Dominated convergence followed by eta->0 proves

    ||f_j||_t^t=||f||_t^t+||f_j-f||_t^t+o(1).       (4.1)

Apply this to rho_j and rho. Weak convergence and bilinear HLS make the cross term D_R(rho,rho_j-rho) tend to zero. Along a further subsequence set A0=||rho||_t^t>0 and B0=lim||rho_j-rho||_t^t>=0. Equations (3.5), (4.1) and HLS for the signed residual imply

    C_H(A0+B0)^{2/t}<=C_H A0^{2/t}+C_H B0^{2/t}.

Since 2/t>1 and A0>0, B0=0. Thus rho_j->rho strongly in L^t and rho attains HLS equality. This proves the exclusion of every residual without a tail assumption.

The actual equality classification gives rho=C(1+|x-z|^2/gamma^2)^{-(N+alpha)/2}. Since rho<=1 and rho(0)=1, its unique peak fixes C=1 and z=0. The center potential is

    (I_alpha rho)(0)
      =c_R |S^{N-1}| gamma^alpha B(alpha/2,N/2)/2
      =c0 gamma^alpha.

The beta integral is finite for N,alpha>0, including N=1. As v(0)=1, gamma=a0. Equation (3.6) gives exactly rho=rho_*, v=V and w=w_*. Every initial subsequence admits a further subsequence with these same limits, so the local uniform and strong L^t conclusions hold for the whole sequence.

The critical density norm satisfies

    ||rho_*||_t^t=a0^N J_N=D_*,
    ||rho_*||_t^2=D_*/C_H.

Compare this with (2.3), (3.4) and strong convergence. The positive ratio M_j^{-(N+alpha)delta_j/(2alpha)} tends to one. Taking logarithms proves

    delta_j log M_j->0.                             (4.2)

For every fixed ball, w_* has a strictly positive minimum there. Local uniform convergence therefore makes the actual support contain that ball eventually, proving S_j->infinity. No growth rate for S_j has been presupposed.

## 5. Actual support absorption, with no vanishing-trace loss

HLS and (3.4) give a common L^{t'} norm for v_j. Radial nonincrease then gives v_j(s)<=C s^{-m/2}. Evaluate this at the ACTUAL boundary in (3.2). By Vb_j>=c>0,

    c M_j^{-b_j}<=C S_j^{-m/2},
    S_j<=C M_j^{2b_j/m}, delta_j log S_j->0.         (5.1)

The last conclusion follows from (4.2) and bounded b_j. This deliberately crude bound precedes all weighted absorption and uses the potential threshold, whose limit is one.

Define W_j=rho_j/v_j on positivity and zero elsewhere. Positivity of the potential makes this well-defined. The actual equation gives

    0<=W_j<=w_j^{2p_j-q_j}.                         (5.2)

Strong L^t density convergence makes rho_j^t=w_j^{r_j} tight. Radial integration on s/2<|x|<s shows that for every h>0 there are K>=1 and j0 with

    w_j(s)^{r_j}<=h s^{-N}, s>K, j>=j0.

Indeed the annulus lies in a chosen tight tail after increasing K, and its volume is a fixed multiple of s^N. Put eta_j=2p_j-q_j, so eta_j/r_j->alpha/N>0. For K<s<=S_j,

    W_j(s)<=h^{eta_j/r_j}s^{-alpha+N delta_j/r_j}
       <=h^{eta_j/r_j}S_j^{N delta_j/r_j}s^{-alpha}.

By (5.1) the middle factor tends to one. First choose h sufficiently small, then j sufficiently large. Consequently, for every prescribed eta>0,

    W_j(x)<=eta |x|^{-alpha} for |x|>K, j>=j0.      (5.3)

Off support this is automatic. No factor L_j^{-delta_j}, 1/epsilon_j, delta_j|log L_j| or epsilon_j log M_j occurs.

For fixed 0<sigma<m the following elementary volume-kernel estimate is uniform for K>=1:

    I_alpha1_{|y|>K}|y|^{-alpha}<y>^{-sigma}（原记录索引：x）
         <=C_sigma <x>^{-sigma}.                   (5.4)

For r=|x|>2 split into |y|<r/2, r/2<=|y|<=2r and |y|>2r. The first bound is C r^{-m} integral_1^{r/2}s^{m-sigma-1}ds<=C r^{-sigma}, since sigma<m. In the second the weight is at most C r^{-alpha-sigma} and the kernel integral is O(r^alpha). In the third the integrand has tail order |y|^{-N-sigma}, giving C r^{-sigma}. For bounded x, K>=1 removes a singularity at y=0 and the same local integrability and tail integral bound give a constant. This proves (5.4) in every allowed N,alpha.

Each individual v_j has finite X_sigma norm BEFORE absorption: its bounded compact density gives a bounded potential and an O(|x|^{-m}) tail, with constants possibly depending on that state. The core potential I_alpha(1_{B_K}rho_j) has a UNIFORM X_sigma norm because rho_j<=1 on a fixed ball. In the exact identity v_j=I_alpha(W_j v_j), (5.3)-(5.4) now imply

    ||v_j||_{X_sigma}<=C_K+eta C_sigma ||v_j||_{X_sigma}.

Choose eta C_sigma<1/2. Legitimate absorption of the already finite norm gives a uniform bound for large j. There is no use of infinity<=C+eta infinity.

Choose sigma<m sufficiently close to m, then a fixed b_+>b0 sufficiently close that beta=2sigma/b_+>N. This is possible because 2m/b0=N+alpha>N. Eventually b_j<=b_+. On the actual support, w_j^{b_j}<=v_j, so

    w_j^2<=C<x>^{-beta}, rho_j=w_j^{p_j}<=w_j^2
          <=C<x>^{-beta}.                           (5.5)

The second inequality uses p_j>2 and w_j<=1. Outside support both vanish. The same fixed integrable envelope and local convergence prove rho_j->rho_* in L1 and w_j->w_* in L2. This strict finite-L2 margin persists jointly at p=2 because alpha is fixed and positive.

All bounds just obtained are uniform along arbitrary joint sequences. Whenever a uniform sufficiently-small-parameter formulation is needed, its failure supplies a bad joint sequence, to which the same argument applies. Thus no state-dependent p-width is hidden in these sequential conclusions. No uniformity as alpha approaches an excluded endpoint is asserted.

## 6. Sharp tails, the common rate and actual pair comparability

We record the volume estimate used for both positive and later signed sources. If |f_j(x)|<=C<x>^{-beta} with beta>N, then I_alpha f_j have uniform X_m bounds and, for r=|x|>2T>=2,

    |r^m I_alpha f_j(x)-c_R int f_j|
       <=C T/r+C T^{N-beta}+C r^{N-beta}.           (6.1)

On |y|<=T, expand |x-y|^{-m}/r^{-m}=1+O(T/r). On T<|y|<r/2 use the uniformly bounded normalized kernel and the density tail O(T^{N-beta}). On r/2<=|y|<=2r bound |f_j| by C r^{-beta}, retain the whole kernel singularity with integral O(r^alpha), and multiply by r^m. The outer |y|>2r has the same O(r^{N-beta}) bound by radial integration. The subtracted density-mass tails obey these bounds as well. Absolute envelopes justify the signed case; no first moment or angular surface integral is needed.

The same three-region split gives the uniform X_m bound. Local kernel translation continuity gives equicontinuity on bounded sets. Apply (6.1) to rho_j and rho_*, using their L1 convergence. First make T large, then the observation radius large relative to T, then j large on the fixed inner ball. This proves

    v_j->V in X_m,
    lim_{T->infinity} limsup_j sup_{|x|>T}
       ||x|^m v_j(x)-c_R int rho_j|=0.              (6.2)

Since c_R int rho_*=a0^m and S_j->infinity, evaluation at the real boundary gives

    S_j^m M_j^{-b_j} Vb_j->a0^m.                    (6.3)

The exact exponent identity

    (q-2p)/alpha+(q-p)/m
        =-p/(N+alpha)+N(q-r)/(alpha m)

and (4.2) convert this into R_j M_j^{p_j/(N+alpha)}->a0, as Vb_j->1. In particular R_j->0. These are original radii, not freely chosen scales.

The normalized Nehari/Pohozaev identities are also exact:

    mu_j int w_j^2=theta_j D_R(rho_j).

Strong L^t convergence gives D_R(rho_j)->D_*, and (5.5) gives int w_j^2->L_*>0. Since

    theta_j/delta_j=(N+alpha)/(Np_j(q_j-2))
                  ->(N+alpha)/(2N b0),

we obtain mu_j/delta_j->kappa_* with (1.2). Explicitly,

    kappa_*=(N+alpha)^2/(4Nm)
      * Gamma(N/2)Gamma((N+alpha)/2)
        /[Gamma(N)Gamma(alpha/2)]>0.                (6.4)

This is a common limit for ALL actual states; it does not depend on a selected branch.

Now take two arbitrary centered states at each common (p_j,q_j). Suppress j temporarily and label them i=1,2. Apply the preceding argument to each sequence. Let

    c_j=M_2/M_1=(mu_1/mu_2)^{1/(q-2)}.

The common positive limit (6.4) gives c_j->1. Equation (6.3), with the same Vb and b for the pair, then gives S_2/S_1->1. The exact ell_2/ell_1=c_j^{(q-2p)/alpha} gives R_2/R_1->1 as well. No comparability is postulated, and no rate for epsilon_j log M_i is needed.

## 7. Exact common support and uniformly controlled divided derivatives

Put Lambda=S_2/S_1 and define on the actual first support scale

    w_hat(x)=c w_2(Lambda x),
    v_hat(x)=c^b v_2(Lambda x),
    K=Lambda^alpha c^{q-2p}=(R_2/R_1)^alpha.

Direct kernel scaling and mu_1=c^{q-2}mu_2 give

    v_hat=K I_alpha(w_hat^p),
    v_1=mu_1 w_1^{-epsilon}+w_1^b,
    v_hat=mu_1 w_hat^{-epsilon}+w_hat^b on B_{S_1}. (7.1)

Both densities vanish outside B_{S_1}; their inner traces are the same (L/M_1)^p. Both continuous potentials have boundary value Vb M_1^{-b}. Thus

    Delta=v_1-v_hat has Delta(S_1)=0,
    Delta(0)=1+mu_1-c^b-mu_1 c^{-epsilon}.          (7.2)

There is no moving-annulus term: the supports have been aligned BEFORE subtracting. No derivative through the jump or singular sphere integral has been taken.

Let f_mu(w)=mu w^{-epsilon}+w^b and take its high inverse above the common Maxwell threshold. For every root on this region,

    f_mu'(w)=w^{1-p}[b w^{q-2}-epsilon mu],
    b(1-2/q)w^{q-2}<=b w^{q-2}-epsilon mu<=b w^{q-2}. (7.3)

Indeed w>=L/M_1 and L^{q-2}=q epsilon/(2b). The lower multiplicative constant stays bounded away from zero since q->r0>2. Straight interpolation between v_1 and v_hat stays above that same threshold on the common ball. Its roots w_theta therefore remain on the high branch. Define its averaged derivatives A_j for w^p and C_j for w^2, extended by zero outside the ball. At a coincident pair value these are the ordinary derivatives. The exact formulas are

    d(w^p)/dv=p w^{2p-2}/[b w^{q-2}-epsilon mu],
    d(w^2)/dv=2 w^p/[b w^{q-2}-epsilon mu].          (7.4)

No parameter differentiability or uniform open neighborhood of a limiting scalar inverse is needed for these divided differences.

Since c,Lambda,K->1 and v_i->V in X_m, also v_hat->V in X_m: dilation by Lambda near one is bounded on X_m, and the explicit V(Lambda .) tends to V in that norm. Hence the segment has the uniform upper bound v_theta<=C<x>^{-m}. By w_theta^b<=v_theta and (7.3)-(7.4),

    A_j<=C w_theta^{2p-q} averaged in theta,
    C_j<=C w_theta^{p+2-q} averaged in theta.        (7.5)

Both powers are strictly positive for all large j; their limiting value is 4-r0>0. Consequently, for any fixed 0<zeta<alpha and all large j,

    0<=A_j,C_j<=C<x>^{-(2alpha-zeta)}.              (7.6)

The exponents before relaxing the bound are respectively m(2p-q)/b and m(p+2-q)/b, both tending to 2alpha. ONLY the upper root estimate was used. A lower comparison involving 1/(p-2) is unnecessary and is not imported from the old fixed-p proof.

On any fixed ball the interpolated roots converge uniformly to w_*=V^{1/b0}. To see this without assuming a uniform inverse, bound their negative-power term by the common trace estimate C M_1^{-b}->0 as in (3.3); their positive powers converge to V, and b->b0. These roots are then uniformly bounded away from zero on that ball. Equations (7.4) imply the crucial coincident limits

    A_j->a V^{a-1}, C_j->a V^{a-1}
                          locally uniformly.       (7.7)

The equality of these two limits uses p_j->2. It is not an identity for a fixed p>2.

## 8. A nonzero pair difference has a full weighted limit

Subtract (7.1) to obtain the exact global identity

    Delta=I_alpha(A_j Delta)+(1-K)v_hat/K.           (8.1)

If Delta=0 identically, high-branch strictness at the center gives c=1; the aligned densities are equal and (8.1), with their nonzero positive potential, gives K=1. Then Lambda=1, the original ell and peaks coincide, and the original centered states agree. Thus a pair of distinct centered states has e_j=||Delta||_{X_m}>0.

Suppose an infinite sequence of distinct pairs exists and restrict to it. Both potentials belong to X_m for each j by their compact sources, and e_j->0 by the preceding convergence. Set

    H_j=Delta/e_j, z_j=(1-K)/e_j, ||H_j||_{X_m}=1.

Equation (7.6) gives |A_j H_j|<=C<x>^{-(N+alpha-zeta)}, an integrable envelope since zeta<alpha. The elementary bounds (6.1) give a common X_m bound on I_alpha(A_j H_j). Evaluate (8.1)/e_j at zero; v_hat(0)/K->1, so |z_j|<=C. There is no division by a small boundary value. For completeness, (7.2) and the derivative of c^b+mu_1 c^{-epsilon}, which tends to b0 uniformly near c=1, give |c-1|<=C e_j. The logarithm of K=Lambda^alpha c^{q-2p} then gives |Lambda-1|<=C e_j. These controlled ratios are consequences of the exact difference equation, not assumptions.

A family of signed sources bounded by C<x>^{-beta} with beta>N has potentials precompact in X_m. Local equicontinuity follows from the same kernel translation split as above. Extract a convergent subsequence of their bounded masses and a locally uniform subsequence of their potentials. Estimate (6.1) controls the far coefficient uniformly: for any tolerance first choose T, then a large observation radius, and finally the local convergence index. The local and far pieces give Cauchy convergence in the FULL X_m norm. This proves the asserted precompactness rather than only local convergence.

Apply it to A_j H_j and use (8.1) and v_hat->V. Along a subsequence,

    z_j->z, H_j->H in X_m, ||H||_{X_m}=1,
    H=I_alpha(a V^{a-1}H)+z V.                     (8.2)

Indeed every fixed ball is eventually in B_{S_1}; (7.7) and local convergence identify the limiting signed density there, and (7.6) supplies L1 domination. Thus the limit has exactly the displayed source, not a remote defect.

The real moving boundary survives full weighted convergence. Since H_j(S_1)=0 and S_1->infinity, S_1^m H(S_1)->0. Equation (8.2) has a definite far coefficient by (6.1), so this implies

    lim_{r->infinity} r^m H(r)=0.                   (8.3)

Because V=I_alpha rho_*, that coefficient in (8.2) is exactly

    c_R [int a V^{a-1}H+z L_*].

All integrals are absolutely finite: V^{a-1}H has tail order N+alpha. Hence (8.3) gives the first scalar identity

    int a V^{a-1}H=-z L_*.                         (8.4)

This is a signed density-mass identity from the actual far field; it is not merely a local normalization.

## 9. Exact original square norm cancels the remaining scalar

Equation (2.2) gives A(u_1)=A(u_2) at their common parameters. In original coordinates

    w_hat(x)=u_2(ell_1(R_2/R_1)x)/M_1.

Changing variables therefore gives the exact relation

    int w_hat^2=K^{-N/alpha} int w_1^2.             (9.1)

The comparison has imposed no equal-mass constraint; (9.1) follows from original minimality. The averaged derivative C_j in (7.4) yields

    int C_j H_j=[(1-K^{-N/alpha})/e_j] int w_1^2.  (9.2)

By bounded z_j, e_j->0 and K=1-z_j e_j, the bracket tends to -(N/alpha)z. The square integral tends to L_* by the newly joint tail theorem. On the left, (7.6) and |H_j|<=<x>^{-m} supply the same integrable envelope as in Section 8; (7.7) and local convergence give

    int a V^{a-1}H=-(N/alpha)z L_*.                (9.3)

The identity of the limiting coefficients for w^p and w^2, proved in (7.7), is essential here. Combining (8.4) and (9.3),

    (N/alpha-1)z L_*=0.

Since L_*>0 and N>alpha, z=0. Thus

    H=a I_alpha(V^{a-1}H), ||H||_{X_m}=1,
    H radial (even if N=1), lim r^m H(r)=0.         (9.4)

This pays the full original constraint cancellation without a derivative of a moving sphere, a divergent pairing, or a fixed-p inverse constant.

## 10. Exact all-N spherical kernel removes the remaining field

We instantiate the previously reviewed all-N critical spherical kernel at the actual space in (9.4). Put X=x/a0, omega=stereographic(X), and phi(omega)=H(x)/V(x). Since V is two-sided comparable to <x>^{-m} and H belongs to X_m, phi is bounded and hence belongs to L2(S^N). The point omitted by stereographic projection is null.

The chordal identity and Jacobian give, with ordinary surface measure,

    I_alpha(V^{a-1}H)=c V T phi,
    T phi(omega)=int_{S^N}|omega-eta|^{-m}phi(eta)d eta,
    c=Gamma((N+alpha)/2)/(2^alpha pi^{N/2}Gamma(alpha/2)).

For clarity the constant is c_R a0^alpha 2^{-alpha}=c; the density powers cancel the Jacobian because m+(N+alpha)=2N. All changes of variables are absolute, since V^{a-1}|H|<=C V^a and its Euclidean tail is N+alpha. The zeroth eigenvalue is

    e0=2^alpha pi^{N/2}Gamma(alpha/2)/Gamma((N+alpha)/2), c e0=1.

The corrected Frank--Lieb Section 4.2/Corollary 4.3, with parameter m/2, supplies the complete spherical harmonic decomposition and

    e_l/e0=((m/2)_l)/(((N+alpha)/2)_l).             (10.1)

The singular row integral is finite because alpha>0; row and column bounds give a bounded symmetric L2 operator. Use the finite Pochhammer expression at integer parameters instead of an undefined intermediate Gamma quotient. The accepted original aligned-support consumer explicitly checks the source's special N=1 normalization and its replacement formulas for (4.8); the same fixed N,alpha sphere operator is used here, with no p-dependent parameter to extend.

As a direct normalization check in N=1, for beta=(1-alpha)/2 in (0,1/2), the even kernel k(theta)=(2 sin(theta/2))^{-2beta} has Fourier coefficients e_l. Integrating the derivative of sin(theta) k(theta) cos(l theta) gives

    (l+1-beta)e_{l+1}+(1-beta-l)e_{l-1}-2beta e_l=0.

The boundary term vanishes like theta^{1-2beta}, and all remaining terms are integrable. At l=0, e_{-1}=e_1 gives e_1/e0=beta/(1-beta); induction gives (beta)_l/(1-beta)_l, exactly (10.1). Thus the circle convention is the one actually consumed, not a higher-dimensional formula without its endpoint convention.

Equation (9.4) becomes phi=a c T phi. The ratio in (10.1) equals 1/a only at l=1: l=0 has ratio 1, l=1 has m/(N+alpha)=1/a, and each subsequent ratio is strictly smaller. Hence H is in the degree-one space. Its Euclidean representatives are translations of V and

    Z=(m/2)V+x dot grad V.

Radial O(N) invariance removes all translation coordinates. At N=1, evenness removes the odd circle coordinate and retains only the dilation coordinate. Thus H=s Z for a real constant s. The explicit bubble gives

    lim_{r->infinity} r^m Z(r)=-(m/2)a0^m !=0.

The zero coefficient in (9.4) forces s=0. This contradicts ||H||_{X_m}=1. No uniqueness-of-extremizers-to-nondegeneracy inference was used; the exact spectral decomposition and actual weighted-to-sphere map pay the kernel statement.

## 11. Exact original conclusion and limits of this component

An infinite sequence of distinct centered pairs in the joint regime is impossible. If a sequence of arbitrary same-parameter pairs had infinitely many distinct centered members, restrict to those indices and obtain the contradiction above. Thus they agree eventually. Undo only their initial translations. The zero-difference case in Section 8 explicitly recovers actual peaks, radii, ell and the fixed coefficients, so amplitude or dilation is not part of the public equivalence.

If no positive joint-corner width existed, choose for each integer j a tuple with 0<p_j-2<1/j and 0<q_j-2Np_j/(N+alpha)<1/j and a distinct original pair. The preceding contradiction excludes it. Existence at each such finite admissible tuple is the separately admitted exact original theorem; it does not enter any optimizer selection in this proof. The result proved by this author component is precisely the joint critical corner and the every-state limits (1.3), not the full all-q parent declaration.

Every new uniform step has a fixed positive margin depending only on N,alpha: q-2 and b stay away from zero; 2/t>1; the actual threshold potential tends to one; sigma can satisfy 2sigma/b_+>N; the two pair-density exponents tend to 2alpha; the spectral ratio has its stated exact eigenspace; and N/alpha-1>0. None claims uniformity in alpha at zero, alpha=N, or alpha=2. N=1 with alpha<1 and alpha=1 in higher dimension are included through volume-kernel estimates and the actual circle spectral convention, without angular-surface differentiation.

The old fixed-p proofs and their receipts remain unchanged. The source-admission exclusion, original numerical-attribution caveat, optional primary-source limits and full-real-own-P class remain in force. The author asserts completion of this component's argument and reports no remaining mathematical interface inside it; independent full proof review is still required. The macro's other components and whole parent remain open, formalization NOT_STARTED, with no canonical publication or knowledge credit from this file.
