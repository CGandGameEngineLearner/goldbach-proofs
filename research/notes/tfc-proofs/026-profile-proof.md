> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Every-state critical-q profile in the fixed peak gauge
项目内部证明稿。
Operative declaration: statement.md, SHA256
7146B5413E7452A0773A093EF5B2E2BEEC471727D0A695BC346D4B4305D0E50F.
Actual independent source admission:
../../audits/critical-q-profile/independent-admission.json,
8BF53BB1F4C5B712ECB4BF300DD794D7F834A4F66967E704110549FC1C63FCBE.
Parent OPEN. No Lean, formal acceptance, fixed-q uniqueness, or novelty claim.

## 1. Class, admitted inputs, and notation

Fix N>=1, 0<alpha<min(2,N), p>2. Write
r=2Np/(N+alpha), t=r/p=2N/(N+alpha), m=N-alpha.
Thus 2<p<r<2p and 1<t<2. Let q_j>r decrease to r.
All eventual arguments can discard finitely many indices, so q_j<2p below.

For each j, u_j is ANY nonnegative nonzero ORIGINAL ground state: it solves the
unit-coefficient Gamma-Riesz equation a.e., belongs to L2 intersect L^{q_j},
and minimizes E_j over ALL real nonzero functions in that space with their
OWN P_j=0. This proof asserts no existence. Real competitors use absolute
values in their Ls norms and in their Riesz densities. There is no common
mass, H1, peak bound, tail envelope, or preferred branch premise.

The separately reviewed every-state symmetry consumer permits centering u_j
as radial nonincreasing about zero. The original GHLM Theorem 1.3(c),
Lemma 3.2 and interior statement Lemma 3.4 give boundedness, a positivity
ball B_{R_j}, continuous bounded potential, and interior continuity/smoothness.
The exact reviewed full-P Maxwell shell law gives the actual inner trace
L_j=L(q_j), where

    L(q)^{q-2}=q(p-2)/(2(q-p)),
    V_j(R_j)=L_j^{2-p}+L_j^{q_j-p}.

The source here is the separately reviewed variational shell argument, not
a claim that the numerical discussion in GHLM already states that exact law.
Its historical numerical-source attribution tension remains unchanged.
In particular L_j is bounded above and away from zero as q_j tends to r.
No finite boundary derivative, whole-space H1, or regularity across the jump
is used. Radial monotonicity implies L_j<=u_j<=M_j inside support, where
M_j=u_j(0)=ess sup u_j.

For an arbitrary admissible real function z at exponent q, set

    A(z)=integral |z|^2, B_q(z)=integral |z|^q,
    D(z)=integral (I_alpha*|z|^p)|z|^p,
    C(z)=A(z)/2+B_q(z)/q,
    E(z)=C(z)-D(z)/(2p),
    P(z)=N C(z)-(N+alpha)D(z)/(2p).

For signed density inputs h,k in L^t, use the bilinear notation
D_R(h,k)=integral (I_alpha*h)k and D_R(h)=D_R(h,h).
Its absolute double integral is bounded by C_H||h||_t||k||_t.
The admitted corrected Frank--Lieb v3 Theorem 2.1, mapped by
lambda=N-alpha, supplies this sharp HLS inequality and its equality cases
in every N including N=1. Multiplication by the original Riesz constant gives

    C_H = Gamma((N-alpha)/2) /
          [2^alpha pi^{alpha/2} Gamma((N+alpha)/2)]
          * [Gamma(N)/Gamma(N/2)]^{alpha/N}.                 (1.1)

A nonzero nonnegative equality density is a positive multiple of a translated
and dilated (1+|x|^2)^{-(N+alpha)/2}. No classification of arbitrary solutions
of a critical PDE is imported. No near-optimizer compactness theorem is used.
We prove directly that our limit is a nonzero optimizer before classification.

## 2. Exact all-state quotient maximality from the original minimum

For q>r let

    theta=[(N+alpha)q-2Np]/[Np(q-2)].
    1/r=theta/2+(1-theta)/q.                               (2.1)

Then 0<theta<1, and theta->0 as q decreases to r.
Interpolation and HLS show, for every admissible nonzero real z,

    0<D(z)<=C_H A(z)^{p theta} B_q(z)^{2p(1-theta)/q}.

The strict positivity follows from the positive Riesz kernel and nonzero
density; finiteness follows from interpolation. Define

    Q_q(z)=D(z)/[A(z)^{p theta}B_q(z)^{2p(1-theta)/q}],
    C_q=sup_{0!=z in L2 intersect Lq} Q_q(z).                (2.2)

Thus 0<C_q<=C_H. No optimizer is assumed.

Here is the full consumer from original ground-state minimality, rather than
an inverse of a source's optimizer-to-solution construction. For any such z,
choose positive finite a,s by

    a^{q-2}=(1-theta) A(z)/(theta B_q(z)),
    s^alpha=[a^2 A(z)+a^q B_q(z)]/[a^{2p}D(z)],

and put y(x)=a|z|(x/s). It stays in the original space and is nonzero. Direct
changes of variables give

    A(y)=a^2s^N A(z), B_q(y)=a^qs^N B_q(z),
    D(y)=a^{2p}s^{N+alpha}D(z)=A(y)+B_q(y).
    A(y)=theta D(y), B_q(y)=(1-theta)D(y).                 (2.3)

Equation (2.1) implies P(y)=0. This y is a legal competitor; it need not
solve the original equation. Also E(y)=alpha D(y)/(2Np).

Multiplication of the actual original equation by u and integration is legal:
all three terms are finite by the preceding interpolation/HLS bound. It gives
D(u)=A(u)+B_q(u). Combining with its own P(u)=0 yields (2.3) for every actual
ground state u as well. Equivalently,

    A(u)/B_q(u)=[(N+alpha)(q-r)]/[q H],
    H=N(p-1)-alpha>0.                                    (2.4)

Both Q_q and (2.2) are invariant under the finite amplitude and space
transformations just used: their denominator has amplitude degree 2p and
spatial degree N+alpha by (2.1). For every function satisfying (2.3),

    Q_q=K_theta D^{-alpha/N},
    K_theta=theta^{-p theta}(1-theta)^{-2p(1-theta)/q}.     (2.5)

Now E(u)<=E(y) by the ORIGINAL full-real-P minimum, so D(u)<=D(y).
Since alpha>0, (2.5) gives Q_q(u)>=Q_q(y)=Q_q(z) for every z. Consequently

    Q_q(u)=C_q,
    D(u)=(K_theta/C_q)^{N/alpha}.                         (2.6)

This proves maximality for every original ground state and fixes its D at each
q, without imposing a fixed density mass or treating arbitrary stationary
points as ground states.

## 3. The sharp limit and ORIGINAL critical norms

We next prove C_q->C_H with the approximation order specified. The nonnegative
critical HLS density H_0(x)=(1+|x|^2)^{-(N+alpha)/2} is in L^t. Its root
H_0^{1/p} need not belong to L2, so do not insert it directly into (2.2).
For each fixed T>0, use the bounded compactly supported test

    z_T=H_0^{1/p} 1_{B_T}.

It is in every original L2 intersect Lq. With T fixed, dominated convergence
on the finite ball and theta->0 give

    lim_{q down r} Q_q(z_T)
       =D_R(H_0 1_{B_T})/||H_0 1_{B_T}||_t^2.

As T->infinity, the density cutoffs converge strongly in L^t. The bilinear HLS
bound makes the numerator converge to D_R(H_0), and the displayed quotient
tends to C_H by the admitted equality theorem. First taking q->r with T fixed,
then T->infinity, proves liminf C_q>=C_H; the uniform upper bound proves

    C_q -> C_H, K_theta -> 1,
    D(u_j) -> d_*=C_H^{-N/alpha}.                         (3.1)

The second limit in the first line uses theta log theta->0.
Let n_j=||u_j^p||_t. HLS, interpolation, and (2.6) give the two-sided squeeze

    D(u_j)/C_H <= n_j^2
        <= A(u_j)^{p theta_j} B_{q_j}(u_j)^{2p(1-theta_j)/q_j}
         = D(u_j)/C_{q_j}.

It follows that

    n_j^2 -> d_*/C_H,                                    (3.2)
    D(u_j)/n_j^2 -> C_H.                                 (3.3)

These are derived ORIGINAL norm bounds and near-optimality for every chosen
state, not added compactness hypotheses.

## 4. Actual peak normalization and the discontinuous branch

From u_j^{q_j}<=M_j^{q_j-2}u_j^2 and (2.4),

    M_j^{q_j-2} >= B_{q_j}(u_j)/A(u_j)
                 =q_j H/[(N+alpha)(q_j-r)] -> infinity.

As q_j->r>2, this implies M_j->infinity. Define precisely as in the statement

    ell_j^alpha=M_j^{q_j-2p},
    mu_j=M_j^{2-q_j},
    w_j(x)=u_j(ell_j x)/M_j, rho_j=w_j^p,
    v_j=I_alpha*rho_j.

Since q_j-2p stays bounded away from zero on the negative side,
ell_j->0. Also

    0<mu_j<=A(u_j)/B_{q_j}(u_j)->0.                       (4.1)

The convolution change of variables gives

    v_j(x)=M_j^{p-q_j} V_j(ell_j x).                      (4.2)

Inside the actual support of w_j, dividing the original equation by its
positive u_j^{p-1} yields

    v_j=mu_j w_j^{2-p}+w_j^{q_j-p}.                       (4.3)

In particular 0<=w_j<=1 and v_j(0)=1+mu_j. This inverse formula is used only
inside positivity; it is never extended at zero with a negative power.

We record why the exterior is also controlled. A radial nonincreasing
nonnegative density convolved with the strictly radial decreasing Riesz kernel
has a radial nonincreasing potential. This can be seen directly by pairing
points across the perpendicular bisector of x and x', with |x|<|x'| on one
ray: on the side closer to the origin, the paired density difference and the
kernel-distance difference are both nonnegative. Truncation/Tonelli justifies
the pairing for our bounded compact densities and locally integrable kernel.
Thus 0<=v_j<=v_j(0)=1+mu_j everywhere, and the outside-support potential is at
most its boundary value. Using the exact trace law, (4.2), and (4.3), one has

    sup_inside |v_j-w_j^{q_j-p}|
       <=L_j^{2-p} M_j^{p-q_j},
    sup_outside |v_j-w_j^{q_j-p}|
       <=(L_j^{2-p}+L_j^{q_j-p}) M_j^{p-q_j}.

The coefficients are uniformly bounded near r; p-q_j tends to the strictly
negative number p-r. Hence

    ||v_j-w_j^{q_j-p}||_infinity -> 0.                    (4.4)

Boundary values on the sphere may be assigned either trace value; the same
bound holds and does not affect the a.e. class. Formula (4.4) controls the
actual jump, rather than assuming continuity of w_j.

Finally the normalization has a crucial critical-norm sign. A direct change
of variables, using N/t=(N+alpha)/2 and r=2Np/(N+alpha), gives

    ||rho_j||_t
      =M_j^{-p}ell_j^{-N/t} n_j
      =M_j^{-(N+alpha)(q_j-r)/(2alpha)} n_j.              (4.5)

Eventually M_j>1, so these norms are bounded by the already derived bounded
n_j. The critical quotient is invariant under amplitude and space scaling;
therefore (3.3) also yields

    D_R(rho_j)/||rho_j||_t^2 -> C_H.                     (4.6)

No lower norm bound is assumed here; it will follow from the actual peak.

## 5. Nonzero local limit, weak convergence, and the Riesz potential

We spell out local equicontinuity rather than assume compactness from a label.
Here 0<=rho_j<=1 and the actual center Riesz moment is v_j(0)<=2 eventually.
For x,x' in a fixed ball B_K, split the potential difference into
|y|<=2K+2 and its complement. On the first part, density bounded by one and
L1 translation continuity of the locally integrable kernel on a slightly
larger bounded ball give a uniform modulus tending to zero with |x-x'|.
On the second part, the elementary derivative bound for |x-y|^{alpha-N}
gives a bound by

    C_K |x-x'| integral |y|^{alpha-N}rho_j(y)dy
        <= C'_K |x-x'| v_j(0).

All constants include the fixed Gamma normalization. These bounds are uniform
in j. Together with 0<=v_j<=2, a diagonal Arzela--Ascoli argument gives, along
any initial subsequence and then a further subsequence,

    v_j -> v locally uniformly, 0<=v<=1, v(0)=1.

By (4.4), joint uniform continuity of (s,b)->s^{1/b} for
0<=s<=2, b in a compact positive neighborhood of r-p, and q_j-p->r-p, imply

    w_j -> w=v^{1/(r-p)}, rho_j -> rho=w^p
          locally uniformly.                            (5.1)

This also explains why the small actual jumps do not obstruct the limit:
w_j are uniformly approximated locally by continuous inverse powers of v_j.
In particular w(0)=rho(0)=1, so rho is nonzero and continuous.

The bound (4.5) and reflexivity of L^t, with 1<t<infinity, give a weakly
convergent further subsequence. Local uniform convergence identifies its
weak limit as this same rho, using compactly supported tests and their
density in L^{t'}. Thus rho_j weakly converges to rho in L^t.

There is no unaccounted constant or remote-potential defect in the limiting
equation. Indeed the bilinear HLS inequality implies the bounded map
I_alpha:L^t->L^{t'}: for every k in L^t, the functional D_R(h,k) has bound
C_H||h||_t||k||_t, and duality identifies the convolution distribution.
Consequently I_alpha*rho_j weakly converges to I_alpha*rho in L^{t'}.
For every compactly supported smooth test, its integrals also converge by
the local uniform convergence of v_j. Hence

    v=I_alpha*rho a.e., and v=w^{r-p}.                    (5.2)

This argument establishes the actual potential limit by a bounded linear
operator and weak convergence; it does not assume a tail moment tends to zero.
After equality classification below, the convolution is continuous, so (5.2)
holds pointwise for its canonical representative.

## 6. Direct norm splitting and exclusion of every residual

For completeness, prove the norm splitting used here. If f_j->f a.e. and
sup||f_j||_t<infinity for t>1, put h_j=f_j-f. For each epsilon>0, the elementary
mean-value/Young inequality gives, for real a,b,

    ||a+b|^t-|a|^t| <= epsilon |a|^t + C_epsilon |b|^t.

Set e_j=|f_j|^t-|h_j|^t-|f|^t. Then e_j->0 a.e. and

    (|e_j|-epsilon |h_j|^t)_+
          <=(C_epsilon+1)|f|^t.

The left side tends to zero a.e., so dominated convergence applies. The
bounded L^t norms of h_j imply limsup integral |e_j|
<=epsilon sup_j ||h_j||_t^t; let epsilon->0. We have proved

    ||f_j||_t^t=||f||_t^t+||f_j-f||_t^t+o(1).            (6.1)

This is the admitted Brezis--Lieb interface, with its proof supplied internally;
weak convergence alone would not have sufficed.

Apply (6.1) to rho_j and rho. Set h_j=rho_j-rho. Weak convergence and the
bounded bilinear HLS functional with rho fixed give
D_R(rho,h_j)->0, including for signed h_j. Thus

    D_R(rho_j)=D_R(rho)+D_R(h_j)+o(1).                    (6.2)

All these double integrals are absolutely finite by bilinear HLS. Choose a
further subsequence on which the bounded norm powers converge, and write

    a=||rho||_t^t>0, b=lim ||h_j||_t^t>=0.

Equations (4.6), (6.1), (6.2) and HLS for rho and h_j yield

    C_H(a+b)^{2/t}
      =lim D_R(rho_j)
      <=C_H a^{2/t}+C_H b^{2/t}.                         (6.3)

The equality on the first line is legitimate because a>0 implies the norm
does not vanish, and (4.6) is an actual quotient limit. Since 2/t>1, if
a>0 and b>0 then (a+b)^{2/t}>a^{2/t}+b^{2/t}. Therefore b=0. We conclude

    rho_j -> rho strongly in L^t,
    D_R(rho)=C_H||rho||_t^2.                             (6.4)

This is the exclusion of all critical-norm residuals, proved for actual
normalized states. It does not rely on an assumed tightness or prescribed tail.

## 7. Equality classification and exact peak-gauge matching

The actual nonzero nonnegative rho in (6.4) satisfies precisely the admitted
HLS equality hypotheses. Hence for some C>0, gamma>0 and z in R^N,

    rho(x)=C(1+|x-z|^2/gamma^2)^{-(N+alpha)/2}.

Since rho<=1 and rho(0)=1, its unique maximum must occur at zero and have value
one: z=0 and C=1. Put s=(N+alpha)/2. It remains to fix gamma; an unspecified
dilation would not prove the declaration.

By (5.2), v=w^{r-p}, and hence v(0)=1. For this explicit smooth decaying bubble,
its potential is continuous: local boundedness controls the kernel singularity,
and the polynomial density decay controls the remote integral uniformly on
compact x sets. Thus its a.e. equality with continuous v holds everywhere.
At the center, direct polar integration gives

    (I_alpha*rho)(0)
       =c_alpha |S^{N-1}| integral_0^infinity
                  a^{alpha-1}(1+a^2/gamma^2)^{-s} da
       =c_alpha |S^{N-1}| gamma^alpha/2
                   B(alpha/2,N/2)
       =c0 gamma^alpha,

where c_alpha is the original Riesz prefactor,
|S^{N-1}|=2 pi^{N/2}/Gamma(N/2), and

    c0=Gamma((N-alpha)/2)/(2^alpha Gamma((N+alpha)/2)).

The beta integral follows by y=a^2/gamma^2 and then y=z/(1-z);
it is finite since alpha,N>0, and works in N=1 as well.
Consequently c0 gamma^alpha=1, or gamma=a0=c0^{-1/alpha}.
Using w=rho^{1/p} and (5.2) now proves the precise pair

    w(x)=w_*(x)=(1+|x|^2/a0^2)^{-(N+alpha)/(2p)},
    v(x)=v_*(x)=(1+|x|^2/a0^2)^{-(N-alpha)/2}.            (7.1)

The potential exponent uses (N+alpha)(r-p)/(2p)=(N-alpha)/2.
No arbitrary amplitude or spatial equivalence remains.

Every initial subsequence admits a further subsequence with the same local
and strong limit (7.1), by the preceding boundedness and compactness argument.
If any of the whole-sequence local uniform or strong L^t conclusions failed,
an initial subsequence with the corresponding distance bounded below would
contradict that property. Therefore the entire sequence converges in all
those asserted topologies. Moreover, for nonnegative a,b and p>1,

    |a^{1/p}-b^{1/p}|^p<=|a-b|.

Raising to t and integrating proves w_j->w_* strongly in L^{pt}=L^r.

## 8. Scaled support and logarithmic peak rate

For every fixed K>0, w_* is strictly positive on the compact ball B_K.
Whole-sequence local uniform convergence implies w_j>0 on that ball for all
sufficiently large j. Since its actual positivity set is B_{R_j/ell_j},
the normalized radius exceeds every fixed K eventually. Thus
R_j/ell_j->infinity. This gives no growth rate for R_j itself.

To obtain the last assertion, rather than infer it from mere peak blow-up,
compute the limiting critical norm in the same normalization. Let

    J_N=integral (1+|x|^2)^{-N}dx
       =pi^{N/2}Gamma(N/2)/Gamma(N).

The displayed HLS constant (1.1) is exactly
C_H=c0 J_N^{-alpha/N}. Thus

    integral w_*^r=a0^N J_N=C_H^{-N/alpha}=d_*.
    ||w_*^p||_t^2=d_*^{2/t}=d_*/C_H,                    (8.1)

where 2/t=(N+alpha)/N. Strong convergence, (3.2), and (4.5) now imply

    M_j^{-(N+alpha)(q_j-r)/(2alpha)}
         =||rho_j||_t/n_j -> 1.

Taking logarithms of this positive ratio gives
(q_j-r) log M_j ->0, as claimed. This is a subexponential restriction at
the critical exponent; no polynomial upper peak rate follows here.

## 9. Paid interfaces and scope

The proof derives, for EVERY original ground-state sequence: the exact
all-state interpolation-quotient maximality; its sharp limit; the original
critical norm bound; the sign-correct peak norm bound; actual branch/jump
control; nonvanishing and local potential compactness; a defect-free weak
potential limit; direct norm splitting and strict exclusion of a residual;
the exact HLS equality hypotheses; center/amplitude/Gamma scale matching;
whole-sequence local and strong convergence; support escape and the logarithmic
rate. Each source is bound separately in proof-inputs.json.

This is a critical-q profile theorem at fixed alpha. It does not prove
uniqueness at a fixed admissible q>r, solve the separately labeled alpha limit,
or construct a ground state at the excluded endpoint q=r. No strong L2
convergence, precise moving-boundary rate, nondegeneracy, or implicit-function
claim has been made. The known p-dependent L2 and parameter-derivative tail
thresholds remain later duties. This proof imports the actual shell law and
symmetry only at their reviewed full-original-ground-state scopes, and does
not erase historical source-attribution cautions.

All reasoning is informal hand analysis. Independent full proof review is
required before claiming this internal result. Parent uniqueness remains OPEN;
no Lean, numerical experiment, canonical knowledge reception, novelty, or
whole-problem completion is certified here.

