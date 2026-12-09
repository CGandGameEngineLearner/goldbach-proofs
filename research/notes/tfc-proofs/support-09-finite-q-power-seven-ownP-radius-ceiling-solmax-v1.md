> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Finite-q full-tail power-seven trial and a quantitative upper contact radius

2026-09-27 UTC. Author: `项目内部记录`. This is an author-side bounded analytic test at exactly `(N,alpha,p)=(3,1,3/2)`, for finite admissible `q>=12` and every supplied original nonnegative centered full-real `L2 intersect Lq` own-`P` ground minimum. The Gamma kernel and original coefficients remain fixed. Independent nonauthor mathematical review is required before using the new radius conclusion. No producer, parameter scan, canonical/Blueprint edit, Goal, automation, Lean or scaffold.

## Pre-derivation reuse and ownership decision

Recorded 2026-09-27 21:04 UTC, before the durable derivation below. Fingerprint: use the **same legal full-tail** source `rho_7=min(1,r^-7)` and root `u_7=rho_7^(2/3)` from the reviewed hard-cap energy trial, but restore this root to its **finite-q own Pohozaev constraint**. The intended original-state consumer is a common upper bound on each actual finite-q contact radius `x=R/pi`, potentially `x<5/8`, from that state's own `A=int u^2`, complete core/exterior source, exact level-one contact identity, and the reviewed complete exterior Holder kernel norm. The cheapest falsifier is whether the finite-q energy correction plus the nonflat core error erases the old strict Holder gap at `x=5/8`. This does not author the lower-radius reaction dual assigned elsewhere.

Reuse decision: `ADAPT_DELTA`. The hard-cap trial and `x<5/8` implication are already proved and independently reviewed, but their cap energy `817/1000` and flat core cannot be substituted into finite q. The Sep27 `route-owned-cap/finite-q-all-ground-initial-band-and-cap-input-audit-v1.md` (SHA256 `185B416DC2DF056EC3803FD32EA6421893D3056CDC9F59428A714E17693E1DE3`) and its nonauthor review (SHA256 `48C2382C0C063FC0BCE2452969969D59615794EE5AFC90A4E0C68AC7A2C6CBF8`) supply a valid but deliberately coarse all-ground finite-q peak/tail/contact band whose upper radius stays outside the cap input for every q. The reviewed soft-core scalar law is available at v1/v2/review SHA256 `D738620305F02F6377CDC89E8F2EF325FE4949034239ACC23E710ECA9538CFB3`, `48F85E5558866D5D2CF18E15C48A524645E4BE656EE1484CC0F70602027F5DA8`, and `DF6B5A62302E40D8926D634253E226998BA45024FBBD4F4CFC5DDE0F7A5C48E6`. Focused Sep27 searches for finite-q power-seven/own-P restored energy and radius/Hölder variants found no same-class completed derivation; this is an inspected-path finding only. Current assignment from root makes this worker the sole author of this upper-radius test. Stop if the finite-q self-restoration fails, the core source error cannot be bounded uniformly over all actual minima, or the old Holder gap is lost.

Bound old hard-cap inputs read in full: `原记录 tfc4h-power-seven-competitor-root-v1.md` SHA256 `EB4A7F611A0E67EE10874DAAEF7CD7E2A6C8EA71C4A78096FE327FEEEC461DBE`, nonauthor review SHA256 `7F2BE1FF10D195E39885A2352448F92AEE84F45FFE36873A6CE6799F2B8843BD`; `tfc4h-full-tail-holder-radius-5over8-r13-v1.md` SHA256 `B25409BB5393DAD91CDD3E2B32C66BFD684440C17D7F2B2EC73E2755D2467F6B`, nonauthor review SHA256 `13DC09E93C312129D08FBA35A394DAE42BBABB0E7F2866029AE9585E35A77FE3`; original contact/Holder source and review SHA256 `D167A870BFF48307869529D9BAD99898211B115DF9C3AA616768A098A8B18577` / `C942BDB4ACACB881DB4298BE607983210EC71E054A6CFDE9B309FDBD675E6648`. The frozen original-class contract is SHA256 `35CCCE0DF76B68DFB4E51878FA3CEC216A4158DA3855EB83B413B88724B6E803`.

## Exact finite-q own-P trial

For a supplied actual original ground state, write A=int_(R3)u^2, B=int_(R3)u^q, D=int_(R3)(I_1*u^(3/2))u^(3/2). At this triple the original energy and spatial Pohozaev functional are

    E_q(u)=A/2+B/q-D/3,
    P_q(u)=3A/2+3B/q-4D/3.

For every nonzero legal root v, spatial dilation v_a(x)=v(x/a) gives A(v_a)=a^3 A(v), B(v_a)=a^3 B(v), D(v_a)=a^4 D(v). Its own P_q=0 dilation is therefore

    a_q(v)=9[A(v)+2B(v)/q]/[8D(v)].

On its own P_q=0, E_q(v_a)=a^3[A(v)/8+B(v)/(4q)]. An actual global own-P ground minimum has E_q(u) no larger than this legal restored trial; its own energy is E_q(u)=A/8+B/(4q), so A<=8E_q(u).

Take the reviewed complete-tail root u_7(r)=1 for 0<=r<=1 and r^(-14/3) for r>1. It is nonnegative, continuous, and belongs to the original full-real L2 intersect Lq class for all q>=12; no H1 requirement is imposed. Its Riesz density is u_7^(3/2)=rho_7=min(1,r^-7), with the entire infinite tail included. The old reviewed integrals are

    A_7=112*pi/57,
    D_7=28(11-2 log 2)/75.

The new finite-q integral is exact:

    B_7(q)=4*pi*[1/3+3/(14q-9)].

Put b_7(q)=2B_7(q)/(q A_7), a_infty=9A_7/(8D_7), and C_7=(81/32)(112/57)^4/D_7^3. The old independent review proves C_7<817/1000. Direct own-P restoration, without inserting a cap state as a finite-q trial, gives

    a_q(u_7)=a_infty[1+b_7(q)],
    E_q((u_7)_(a_q))=[a_infty^3 A_7/8][1+b_7(q)]^4.

The bracketed leading energy is exactly the old legal cap power-seven trial energy. With A_ball=9*pi^4/16, every actual finite-q own-P ground minimum satisfies the explicit finite-q, q-dependent upper bound

    A <= A_ball C_7[1+b_7(q)]^4
      < A_ball (817/1000)[1+b_7(q)]^4.               (1)

The factor in (1) matters. The hard-cap number 817/1000 is not asserted directly for a finite-q ground minimum. The bound is uniform over every actual state at the same q and tends to the reviewed strict cap ceiling as q tends to infinity. Since B_7(q) decreases in q>=12 and B_7(12)/A_7=38/53, we have b_7(q)<=76/(53q).

## The exact finite-q contact and complete exterior Holder row

The independently reviewed original-state peak, radial strict decrease, and full tail provide a unique physical R>0 with V(R)=1 for every q>=12. Set x=R/pi and h(s)=V(Rs). Let m=2q-3 and z(v)>=0 solve v=z+z^m, so u=z(V)^2 and the exact source is F_q(V)=z(V)^3. Let t_m in (0,1) solve t_m+t_m^m=1. Radial order gives h>=1 on 0<=s<=1 and h<=1 outside, hence z(h(s))>=t_m in the core. Define the actual, nonflat moments

    K_q=int_0^1 s^2 z(h(s))^4 ds >= t_m^4/3,
    T_q=int_1^infinity s^2 z(h(s))^4 ds >0.

The full original A, including the actual core and infinite exterior, is A=4*pi*R^3(K_q+T_q). Since A_ball/(4*pi^4)=9/64, equation (1) implies

    T_q <= [9 C_7/(64x^3)][1+b_7(q)]^4 -t_m^4/3.   (2)

The old cap formula is recovered only in the limit; its finite-q core term -1/3 is replaced by the paid lower bound -t_m^4/3.

The Gamma-normalized radial equation is h(t)=x int_0^infinity k_t(s)z(h(s))^3 ds, with k_t(s)=(s/t)log((t+s)/|t-s|), k_0=2. At contact int_0^1 k_1(s)ds=1. Write

    C_q=int_0^1 k_1(s)z(h(s))^3 ds,
    e_q=int_1^infinity k_1(s)z(h(s))^3 ds=1/x-C_q.

The reviewed q-uniform peak is h<=M:=max(1,V_hi), where the explicit constants from the reviewed Sep27 all-ground band are

    c_*=2/(4*pi/3)^(4/3),
    D_hi=[c_*(13/15)^(4/3)*(1/9)^(1/30)]^(-3),
    V_hi=[(12*pi)^(3/4)*D_hi^(1/4)
          +(4*pi/5)^(1/4)*D_hi^(3/4)]/(2*pi^2).

The reviewed scalar source error, not a derivative convergence assertion, gives

    epsilon_q=max{3 log(m)/m, M^(3/m)-1},
    |F_q(v)-min(v^3,1)|<=epsilon_q, 0<=v<=M.

Thus |C_q-1|<=epsilon_q, because h>=1 throughout the unit core and its whole k_1 mass equals one. In particular,

    e_q >= (1-x)/x-epsilon_q.                     (3)

Outside contact the complete source is z(h)^3. The exact old complete-kernel Holder calculation applies to this positive finite-q source without assuming z(h)=h:

    e_q^4 <= J T_q^3,
    J=int_1^infinity k_1(s)^4/s^6 ds=7*pi^4/15. (4)

Indeed k_1 z^3=[k_1/s^(3/2)] [s^2 z^4]^(3/4). Both integrals retain the moving logarithm and infinite exterior. The common reviewed X2 potential tail gives z(h)<=h=O(s^-2), so T_q and the contact convolution are finite. Equations (1)--(4) are for every actual original ground minimum, with its own R and nonflat core; no cap profile closeness or common source mass is used.

## One explicit sufficient q range and exclusion of x>=5/8

The scalar equation for t_m gives delta_m:=1-t_m=t_m^m<=log(m)/m for m>=e, as reviewed in the soft-core source. Bernoulli gives t_m^4>=(1-delta_m)^4>=1-4delta_m. The elementary log(m)<=sqrt(m) for m>=1 makes 4log(m)/m<=1/1000 whenever m>=16,000,000.

Define the explicit, deliberately very conservative threshold

    m_0=max{16,000,000, ceil[3 log M/log(1001/1000)]},
    Q_rad=ceil[(m_0+3)/2].                         (5)

For every finite admissible q>=Q_rad, m=2q-3>=m_0, and the monotonicity of log(m)/m beyond e gives

    epsilon_q<=1/1000,  t_m^4>=999/1000,
    b_7(q)<=76/(53q)<1/1000.                      (6)

The last inequality is automatic since q exceeds eight million. Put a=1001/1000, d=999/3000, and

    C=(9/64)(817/1000)a^4,
    Tbar(x)=C/x^3-d.

By (2) and (6), 0<T_q<Tbar(x) for every actual state. Also a^4<1005/1000 and C<1/8 by positive rational arithmetic. The core energy alone gives

    x^3 <= [27 C_7/(64t_m^4)][1+b_7(q)]^4 < 27/64,

because (817/1000)(1005/1000)<999/1000. Hence every actual state already has x<3/4. On this range e(x)-1/1000>0, where e(x)=(1-x)/x. A necessary consequence of (3)--(4) is

    [e(x)-1/1000]^4 <= J Tbar(x)^3.              (7)

At x_0=5/8, the upper budget is

    Tbar(x_0)=[7353/15625]a^4-333/1000
             <7353/15625（原记录索引：1000）-333/1000
             =437328/3125000 <7/50.             (8)

The reviewed hard-cap endpoint arithmetic used pi<22/7 to prove

    (3/5)^4-1639792/36015（原记录索引：50）^3=1093/234375>0,
    J<1639792/36015.

Lowering 3/5 by 1/1000 decreases its fourth power by at most 4(3/5)^3/1000=108/125000, strictly less than 1093/234375. Therefore

    (599/1000)^4 > J(7/50)^3 > J Tbar(x_0)^3.    (9)

So (7) fails at x_0, with a positive strict rational margin.

To rule out every larger possible x rather than just the endpoint, restrict to x in [5/8,3/4) with Tbar(x)>0; if Tbar<=0, the actual T_q>0 has already failed. Define

    Q(x)=[e(x)-1/1000]^4/Tbar(x)^3
        =x^5(1-a*x)^4/(C-d*x^3)^3.

Its logarithmic derivative is

    Q'(x)/Q(x)=5/x-4a/(1-a*x)+9d*x^2/(C-d*x^3).

The denominator terms are positive on this actual admissible range. The last term exceeds 4a/(1-a*x) whenever d*x^2(9-5a*x)>4aC. Uniformly for 5/8<=x<3/4,

    d>3/10, x^2>3/8, 9-5a*x>5
    imply d*x^2(9-5a*x)>9/16,
    while 4aC<4(101/100)(1/8)=101/200<9/16.

Thus Q'(x)>0. Equation (9) says Q(x_0)>J, so (7) fails for all x>=x_0 where Tbar>0. We conclude the **author-side quantitative all-ground upper-radius result**

    R/pi < 5/8 for every actual finite-q ground minimum
    at this fixed triple and every admissible q>=Q_rad. (10)

The huge explicit Q_rad is a valid sufficient condition from coarse source constants, not an optimized uniqueness threshold. Equation (10) alone says nothing about a lower radius, same-q pair exclusion, an all-ground X_sigma distance eta(q), the old cap profile/trace/far boxes, a complete finite-q pair row, or an explicit uniqueness Q. In particular, the finite-q states have not been inserted into the hard-cap 701 certificate.

## Judgment and next distinct test

Prediction -> evidence -> update -> distinct next test: finite-q self-restoration and the nonflat core might consume the old strict x=5/8 Holder gap -> the exact factor [1+b_7(q)]^4, core lower t_m^4/3, source error epsilon_q and full exterior Holder give the conservative explicit range (5) and the uniform contradiction (7)--(10) -> AUTHOR_SCOPED_FINITE_Q_UPPER_RADIUS_CANDIDATE / NONAUTHOR REVIEW REQUIRED -> after independent review, combine this upper bound with the separately owned finite-q lower-radius work and test one same-source, full-tail contact-mass/trace enclosure against the original cap-initial inputs. That next test must retain the finite-q residual and establish its own containing constants before any whole-field row evaluation. Parent remains OPEN / Stage B / pre-Lean.
