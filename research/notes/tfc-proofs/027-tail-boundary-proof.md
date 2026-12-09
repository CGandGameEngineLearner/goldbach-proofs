> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Complete grouped critical-q tail and boundary consumer

Author of this composition and outer argument: 项目内部记录.
Authors of the two full conditional proof components: 项目内部记录.
Status: COMPLETE INFORMAL AUTHOR PROOF, pending grouped independent review.
No fixed-q uniqueness or Lean. Parent OPEN.

Operative declaration: tail-boundary-statement.md,
SHA256 8916481F46605E9D423C099B589D56E1448E8A9124C8BD13F8686BBFACBAF39E.
Actual same-macro source/fidelity admission:
../../audits/critical-q-profile/tail-boundary-admission.json,
SHA256 3378FD9AF483C8A428756187E9E19344417FB8E44D28F06B0302E20CCDB3EEB2.

## 1. Proof components and exact original consumer

This is a composite proof, not an assertion that an unreviewed author note is
an accepted external theorem. Its complete mathematical proof includes these
two frozen component texts, whose arguments the grouped reviewer must assess:

(A) ../remaining-fractional-design/
critical-q-general-tail-support-conditional-screen.md,
SHA256 9B913EED17B69B89E4241517BE706B1ADDF2541935CC88E8A5A6C375C2A1E84C.
Its Sections 2--5 contain the full all-p weighted absorption, density envelope,
uniform far-field proof and support-scale algebra. It has NOT received a
separate mathematical PASS before this composite.

(B) ../remaining-fractional-design/
critical-q-finite-l2-balance-conditional-screen.md,
SHA256 EECD2335891D643C1C54331E2CEE3EDD02870DC733BA9ADA0F6C3EFBF97ECEDF.
Its full conditional argument has an actual independent review
../../audits/critical-q-profile/finite-l2-balance-conditional-review.json,
SHA256 7B2414B97D453BA76646EDC2C2F1A0E19CE484023487486DF206A22444CC78D7.
That earlier verdict is CONDITIONAL and its disclosed reading order remains
unchanged; it is not itself an unconditional original-state result.

Both components assume precisely conclusions 1--4 of the base declaration
statement.md, SHA7146B541..., plus the original reviewed symmetry and shell law.
Those assumptions are now supplied by the ACTUAL complete base proof
profile-proof.md, SHAC9CA5DBE..., and its independent informal review JSON
9849D7F1E27E34F4FFDAC183E9C572EC115E609E87962925EAA99168499FE1EE.
No proposed theorem or prospective PASS supplies a premise here.

To check that this is the same consumer, fix N>=1, 0<alpha<min(2,N), p>2,
r=2Np/(N+alpha), and ANY q_j>r down to r with ANY actual original ground
states. Their domain is the original L2 intersect L^{q_j}; they solve the
unit-coefficient Gamma-Riesz equation and minimize over ALL real nonzero
own-P competitors. Centering follows from the reviewed every-state symmetry,
not selection of a special optimizer. The symbols M_j,R_j,ell_j,mu_j,w_j,
rho_j,v_j and S_j=R_j/ell_j are exactly the actual ones in the declaration.

The base theorem therefore supplies M_j,S_j->infinity, ell_j,mu_j->0,
local uniform profile convergence, strong L^r convergence, and
(q_j-r)log M_j->0 for this arbitrary sequence. The actual exact Maxwell trace
L_j=L(q_j) and V_b(q_j)=L_j^{2-p}+L_j^{q_j-p} have the same reviewed full-P
scope. L_j has a finite strictly positive limit. The historical source
numerical-attribution tension remains in these dependencies. No H1, imposed
mass, sharp tail or boundary derivative has been added.

## 2. All-p conclusions from component (A), with scope and limits explicit

The proof of (A) Sections 2--5 is part of this proof at every p>2.
Its central estimate uses the ACTUAL positive trace to control the varying
exponent: with W_j=rho_j/v_j on support, zero outside,

    W_j <= (M_j/L_j)^{q_j-r} w_j^{2p-r},
    (M_j/L_j)^{q_j-r}->1, 2p-r=r alpha/N.

Radial nonincrease and strong L^r tightness thus give
W_j(x)<=eta |x|^{-alpha} outside one fixed sufficiently large radius.
Its explicit three-region kernel calculation is valid for every
0<sigma<m=N-alpha. Each individual compact-source potential has finite
X_sigma norm BEFORE absorption. The exact equation v_j=I_alpha(W_j v_j)
then gives a UNIFORM X_sigma bound. No finite-L2 restriction enters these
steps; that restriction appeared only in component (B)'s later L2 passage.

Choosing Nm/(N+alpha)<sigma<m and a fixed b_+>r-p sufficiently close yields
beta=sigma p/b_+>N. Since w_j^{q_j-p}<=v_j on positivity and w_j=0 outside,

    0<=rho_j<=C<x>^{-beta}

for all large j. This is one fixed integrable envelope for the chosen
sequence. Local uniform convergence and dominated convergence prove
rho_j->rho_*=w_*^p strongly in L1.

For clarity, the important uniform far-field remainder in component (A) is,
for z=|x|>2K>=2,

    |z^m v_j(x)-c_alpha integral rho_j|
       <= C K/z + C K^{N-beta} + C z^{N-beta}.           (2.1)

It follows by separating |y|<=K, K<|y|<z/2, z/2<=|y|<=2z and |y|>2z.
The comparable-radius region retains the local kernel singularity and uses
its integral of order z^alpha, giving z^{N-beta} after multiplication by
z^m. This estimate is uniform in j after one onset index and in direction;
no first moment or Newton shell theorem is assumed.

The same envelope gives v_j<=C<x>^{-m} by the inner/middle/outer Riesz split.
First K->infinity, then z>=T->infinity in (2.1), proves a bound uniform for
all sufficiently large j and all |x|>=T. It is stronger than the declared
lim_T limsup_j sup assertion, so items 1--3 follow with their actual
quantifier order.

The beta integral yields c_alpha integral rho_*=a0^m. At the ACTUAL boundary,

    v_j(S_j)=M_j^{p-q_j} V_b(q_j).

Since S_j->infinity, (2.1) can be evaluated there. Thus

    S_j/M_j^{(q_j-p)/m} -> C_R=a0 V_b(r)^{-1/m}.         (2.2)

The exact exponent identity

    (q-2p)/alpha+(q-p)/m
       =-p/(N+alpha)+N(q-r)/(alpha m)

and the base logarithmic rate turn (2.2) into

    R_j M_j^{p/(N+alpha)} -> C_R.                       (2.3)

This proves item 4, including R_j->0. It concerns the real original support,
not a freely normalized radius, and it retains p=p_L2 in items 1--4.

A useful direct consequence for later use, without a new source premise, is
v_j->v_* in X_m. On any fixed ball this is base local convergence. Off a
large ball, (2.1), mass convergence, and the corresponding far-field formula
for v_* bound |x|^m|v_j-v_*|; <x>^m is comparable there. Taking first the
large radius and then j gives the asserted weighted convergence. This does
not assert convergence of boundary derivatives or a parameter derivative.

## 3. The finite-L2 item is an unconditional composition

Now restrict ONLY in this section to 2<p<p_L2=2(N+alpha)/N.
All of component (B)'s explicitly conditional premises have just been
verified for our arbitrary original sequence. Its Sections 2--3 use the
same actual-jump absorption as (A). Its Section 4 chooses

    N(r-p)/2<sigma<m

and then b_+>r-p with N b_+/2<sigma. This is possible precisely in the
declared strict finite-L2 range. The bound
w_j^2<=C<x>^{-2sigma/b_+} is a common integrable majorant, including outside
support where w_j=0. It proves strong L2 convergence, not merely convergence
of a formal pointwise profile.

The varying integral integral w_j^{q_j} tends to integral w_*^r: on compact
balls use joint power continuity; outside use w_j^{q_j}<=w_j^r and base
strong L^r tightness. Original Nehari and own-P give, at EVERY j,

    [integral u_j^2]/[integral u_j^{q_j}]
       =(N+alpha)(q_j-r)/(q_j H), H=N(p-1)-alpha.
    mu_j integral w_j^2/integral w_j^{q_j}
       =(N+alpha)(q_j-r)/(q_j H).                       (3.1)

This is independently derived from the original identities; no narrower
corollary heading in GHLM is imported. Its component-(B) beta integral
calculation therefore gives exactly

    mu_j/(q_j-r) -> (N+alpha)/(r H)
        * Gamma(N/2)Gamma((N+alpha)/p) /
          [Gamma(N)Gamma((N+alpha)/p-N/2)].

This proves item 5 as an UNCONDITIONAL consumer of the separately reviewed
base theorem and the full conditional proof. It does not change the old
conditional artifact's verdict or assert this formula outside its range.

## 4. The outer potential for p>p_L2

For the rest of the proof fix p>p_L2 instead. All-p items 1--4 continue to
apply. Put b_j=q_j-p, b_*=r-p=pm/(N+alpha), and define

    U_j(z)=u_j(R_j z), mathcalV_j(z)=V_j(R_j z).

Here V_j=I_alpha*u_j^p is the ORIGINAL potential. The scaling formula in
the base proof is exact:

    mathcalV_j(z)=M_j^{b_j} v_j(S_j z).                 (4.1)

Let K be any compact subset of the punctured open ball 0<|z|<1.
There are 0<epsilon<1 and t_0<1 with epsilon<=|z|<=t_0 on K.
Using S_j->infinity in the UNIFORM far-field estimate (2.1), uniformly on K,

    (S_j|z|)^m v_j(S_j z) -> a0^m.

Equation (2.2), before fixing the varying exponent, also gives

    M_j^{b_j} S_j^{-m} -> V_b(r)/a0^m.

Combining these two ACTUAL limits in (4.1) proves

    mathcalV_j(z) -> V_b(r)|z|^{-m} uniformly on K.      (4.2)

There is a global bound on the punctured unit ball, needed to prevent loss
at its singular center. The sharp bound from Section 2 and
<x>^{-m}<=(|x|)^{-m} for x!=0 yield

    mathcalV_j(z)
       <= C M_j^{b_j} <S_j z>^{-m}
       <= C M_j^{b_j} S_j^{-m}|z|^{-m}
       <= C' |z|^{-m}, 0<|z|<1.                        (4.3)

The constants are uniform for all sufficiently large j. This is valid even
when S_j|z| is small. No point-source equation has been imposed on a finite-j
state; the point-source potential in (4.2) is the proved outer limit.

## 5. The actual high inverse and strong outer L2

Write f_q(s)=s^{2-p}+s^{q-p}. For s>=L(q), direct differentiation gives

    f_q'(s)=s^{1-p}[(2-p)+(q-p)s^{q-2}]>0.

Indeed its bracket at L(q) is
(p-2)(q/2-1)>0 by the exact Maxwell formula, and the bracket increases with s.
Moreover f_q(s)->infinity as s->infinity. Thus f_q has a unique continuous
high-branch inverse from [V_b(q),infinity) to [L(q),infinity).

Inside B1, the actual original profile satisfies

    U_j(z)>=L(q_j), f_{q_j}(U_j(z))=mathcalV_j(z).       (5.1)

For every compact K as above, (4.2) stays strictly above V_b(r), and (4.3)
bounds it above. Also U_j^{q_j-p}<=mathcalV_j; since b_j has a positive
lower bound, U_j is uniformly bounded above on K and below by L(q_j)>c.
On this fixed compact positive s range, f_{q_j}->f_r uniformly and their
positive derivatives stay bounded away from zero wherever needed above L(q_j).
Alternatively every convergent scalar subsequence in (5.1) has the single
high-branch limit. Compactness then gives UNIFORM convergence on K to

    U_*(z)=f_r^{-1,high}(V_b(r)|z|^{-m}), 0<|z|<1.      (5.2)

Define U_*=0 outside B1. Its value at zero or the unit sphere is irrelevant
to all L2 assertions. It has inner boundary value L(r)>0; the real jump is
retained, not filled by a continuous extension through vacuum.

It remains to prove global L2 convergence rather than rely on (5.2).
Let tau=m/b_*=(N+alpha)/p<N/2. From (4.3) and
U_j^{b_j}<=mathcalV_j on B1,

    U_j(z)^2<=C |z|^{-2m/b_j}<=C |z|^{-2tau},
                                  0<|z|<1,           (5.3)

after adjusting a common constant: b_j>=b_*>0, and the fixed constants to
power 2/b_j are uniformly bounded. For 0<|z|<1 the indicated exponent
inequality has precisely this direction. Off B1 both U_j and U_* vanish
a.e. Since 2tau<N, the majorant in (5.3) is integrable on B1; it also bounds
the pointwise limit. The annular convergence gives a.e. convergence away
from the null center and sphere. Dominated convergence now proves

    U_j->U_* strongly in L2,
    A_j^out=integral U_j^2 -> A_out=integral U_*^2.

The limiting integral is finite by (5.3) and strictly positive because
U_*>=L(r)>0 on B1 away from its center. This pays both the singular center
and the actual outer jump. No H1 or pointwise boundedness at z=0 is claimed.

## 6. Exact physical-radius and peak constants above p_L2

The original base proof supplies, at each exponent q_j,

    A(u_j)=theta_j D(u_j),
    theta_j=(N+alpha)(q_j-r)/[Np(q_j-2)],
    D(u_j)->d_*=C_H^{-N/alpha}.

Therefore

    A(u_j)/(q_j-r)->theta'_* d_*,
    theta'_*= (N+alpha)/[Np(r-2)]>0.                    (6.1)

The original-to-outer change of variables has no amplitude factor:
u_j(x)=U_j(x/R_j). Thus

    A(u_j)=R_j^N A_j^out.

Together with the proved nonzero finite A_out, (6.1) gives

    R_j^N/(q_j-r)->theta'_* d_*/A_out.                 (6.2)

Raise (2.3) to the Nth power and combine with (6.2). All quantities are
positive, so inversion and fixed positive roots are legitimate:

    M_j^{Np/(N+alpha)}(q_j-r)
       -> C_R^N A_out/(theta'_*d_*),
    M_j(q_j-r)^{(N+alpha)/(Np)}
       ->[C_R^N A_out/(theta'_*d_*)]^{(N+alpha)/(Np)}.  (6.3)

These are exactly the two constants in item 6. They are derived from the
original minimum through its actual norm identities, not fitted from a
trial profile or a choice of normalization.

## 7. Final consumer scope and what has not been proved

Sections 1--2 with the full component (A) prove all-p items1--4, including
p=p_L2. Section3 explicitly consumes the actual base result and reviewed
conditional component (B) to prove item5 only for p<p_L2. Sections4--6 give
the full new outer argument and item6 only for p>p_L2. Every statement
quantifies over arbitrary original ground-state sequences; no existence,
selected branch or additional mass/tail hypothesis has been introduced.

There is no L2 or logarithmic borderline-rate claim at p=p_L2 beyond the
all-p support result. There is no parameter derivative, spectral assertion,
boundary regularity theorem, fixed-q uniqueness or whole-parent completion.
Weighted potential convergence noted in Section2 is only convergence of the
functions in X_m; it is not differentiability through moving level sets.

The grouped independent reviewer must read the actual full component (A),
check its unconditional interface here, assess component (B)'s unchanged
conditional proof/review and its actual base consumer, and review every step
of the outer argument. An author component's label is not mathematical
acceptance. The exact source/byte map is tail-boundary-proof-inputs.json.
No new external theorem, numerical/CAS experiment, source search, canonical
publication, knowledge reception or Lean is used by this proof.

