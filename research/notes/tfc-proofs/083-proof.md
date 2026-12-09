> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Matching strong-penalty bounds: sharp value and every radial height response

Author/coordinator: 项目内部记录. This is a compact synthesis, not independent review of the two input proofs. project lead contributed their strategies. Actual synthesis began after reading both final independent deliveries, at the observed clock 2026-10-03 03:25:06 UTC. Declaration strong-penalty-join-preparation/declaration.json and actual dispatch check precede this calculation. Parent OPEN, formalization NOT_STARTED. CANDIDATE_COMPLETE_SCOPED_INFORMAL_SYNTHESIS; the new coefficient join requires its own nonauthor review.

## Exact inputs and limits of reuse

The entire lower proof large-penalty-design/design.md, SHA256 682682BEA4469DA3C7D5C0D59E35F462DB5E775D1D522D6D1EBD7B751D359C93, equations1-10, and its entire actual independent findings33DBB964D0940DE60B2A23CC0DF0DC9F058D5B0E95233B22AF08DF509AF59BB8 were read. Delivery CEAD0C9B7165A7CB9583161D9A2DD038281CE61FE39E551BB9574069053E049A gives PASS_COMPLETE_SCOPED_FIXED_TRIAL_STRONG_PENALTY_LOWER_VALUE.

The entire upper large-penalty-global-bound/design.md, SHA256 12B9ED4164F84C4C40374E25A5888030CEB23A92331B31FC0BB772C0CBC07D1A, L1-L22, and entire actual independent findings1C09979F7A6D2E2DA473B9522A9B9A22DF6117BC379812B75F13134D890F1464 were read. Final delivery DEB294156BF5950CFF7C32131CCE940616816E1FD03D77E512482ED19CA6E193 gives PASS_COMPLETE_SCOPED_GLOBAL_RADIAL_PROFILE_UPPER_ALL_STATE_RATES_AND_RESPONSE_UPPER. Its lower premise is explicitly still conditional, because that reviewer did not read the other author's result. This synthesis pays that exact interface; it does not rewrite either review as broader.

All complete physical-domain, radial/full sharp-value, exact-gauge, existence and qualified old-source interfaces remain at those independently reviewed scopes. The arguments below add no imported external theorem and no new audit of their whole source graph. The frozen original-ratio proof is not used to prove this model theorem.

## Statement and identical model class

N=3. Let sigma=4*pi, Omega be the centered ball of volume one and radius R, and B=1_Omega. Put W(x)=1+log(2+|x|),

    H(v)=int_(|z|<1)|z|^-3 ||v(.+z)-v||_2^2 dz,
    E_phys={real v: H(v)+int W v^2<infinity},
    T(v)=int_(|z|>1)|z|^-3 int v(x)v(x+z) dx dz,
    J(v)=kappa_3 ||v||_2^2-H(v)/(2 sigma)+T(v)/sigma,
    kappa_3=(EulerGamma-psi(3/2))/2-log2.

Use the complete signed physical form, with its reviewed far absolute integrability. For nonnegative f define Ent(f)=int f^2 log f and M(f)=int f^2(log f)^2, both extended by zero at height zero. The full NONRADIAL competitor class is

    A={f>=0 in E_phys: ||f||_2=1, Ent(f)=0, M(f)<infinity},
    F_s(f)=J(f)-(s/2)M(f), S_s=max_A F_s, J_B=J(B).

The inputs pay finiteness, attainment by a centered radial nonincreasing global A maximizer, and equality with the radial sharp value for every fixed s>0. We do not add radiality to A, or claim every nonradial maximizer is already classified.

The lower defines K_B(x)=kappa_3+(1/2)log(R^2-|x|^2) on Omega, has K_B in L2(Omega) and int_Omega K_B=J_B. Define

    q_B=1_Omega (K_B-J_B), c_B=||q_B||_2^2>0.

Then

    lim_(s->infinity) s(S_s-J_B)=2c_B.                         (R1)

For EVERY s_j->infinity and EVERY choice of centered radial nonincreasing GLOBAL A maximizers f_j at those same penalties,

    s_j f_j log f_j -> 2q_B strongly in L2(R^3),                (R2)
    s_j^2 M(f_j) -> 4c_B,
    s_j H(f_j-B) -> 0,                                       (R3)
    s_j(f_j-B) -> 2q_B weakly in L2(W dx).                     (R4)

The already paid uniform bound ||f_j-B||_(L2(W))=O(1/s_j) also holds. These are full-space model statements. No strong raw scaled-error convergence, model uniqueness/nondegeneracy, arbitrary nonradial profile classification, original uniform large-s epsilon return or original uniqueness follows here.

## Proof of the one new coefficient interface

The upper L12 pays the real L2 multiplier field b_B=(-log|D|)B and J(B,h)=<b_B,h> for every real physical-form h. In particular this applies to every smooth compact interior h with mean zero. The lower equation4 gives J(B,h)=int_Omega K_B h for exactly those tests. Their dense mean-zero subspace in L2(Omega) is already paid in lower equations9-10. Consequently the L2 function b_B|_Omega-K_B is a constant a.e. The two means equal J_B: the upper has <b_B,B>=J(B) by its actual operator/form pairing; the lower establishes its mean via the complete finite physical integrals. Since |Omega|=1, the constant is zero. Thus

    1_Omega b_B-J_B B=q_B  a.e.

This also checks the two constants without importing an unproved boundary test, a pointwise exterior formula or an operator domain for an arbitrary error. The upper response coefficient 2||1_Omega b_B-J_B B||_2^2 is exactly the lower coefficient 2||P_0 K_B||_2^2=2c_B.

## Matching and every actual maximizing choice

The independent lower gives liminf s(S_s-J_B)>=2c_B by taking the s limit for each fixed legal trial first and only then optimizing over a dense mean-zero class. No moving singular trial is needed in this synthesis. Upper L21 gives the matching limsup, hence (R1).

For any sequence and choices in the statement, upper L17-L21 permits extraction of raw weak response g, log-height weak response ell, variance norm limit v, and retained near defect d>=0. With Lambda=lim s(S_s-J_B), its exact complete identity is

    Lambda=2c_B-||g-2q_B||_2^2/2
                    -||ell 1_(Omega^c)||_2^2/2
                    -(v-||ell||_2^2)/2-d.

Each subtracted term is nonnegative; the full signed far remainder was paid by the upper and tends to zero. Equation(R1) forces every such term to vanish. Thus g=2q_B, ell=2q_B, v=4c_B and d=0. Weak convergence of ell_j together with convergence of its L2 norm proves (R2). Since v_j=s_j^2 M(f_j) and d_j=s_j H(f_j-B)/(2sigma), (R3) follows. The unique extracted raw weak limit gives (R4) in the weighted space used by the upper. A subsequence contradiction upgrades each conclusion from an extracted subsequence to every sequence and every allowed maximizing choice. This uses existence of an actual radial global maximizer, not selection of a preferred branch.

The weighted raw sequence is bounded, but equality of the LOG-HEIGHT norm does not identify its RAW norm. Upper L22 retains s_j(1_{f_j>1/2}-B) on a shrinking concentric shell. Nothing in this synthesis removes that possible contribution. Thus (R4) remains weak; a subsequent geometric diagnostic must not assume it is strong.

## Original consumer and coordinator decision

This closes a global first-response selection statement of the joint-corner MODEL. The original capture maps alpha=k epsilon^2, m=2-epsilon,n=2+tau epsilon to s=tau/k at fixed finite positive s under its own paid quantifiers. No result here interchanges s->infinity with epsilon->0 or gives a uniform original width, normalized actual-pair estimate or all-parameter theorem. Parent U-GLOBAL is OPEN.

Prediction -> evidence -> judgment: complementary independent lower/upper bounds do join because their ball fields and full classes agree. They select the same leading value and every radial log-height response, including all limiting costs. Distinct next decision remains actual-pair exclusion, with a bounded check of whether moving-boundary raw concentration invalidates a proposed comparison coordinate. No automatic higher-order coefficient campaign is authorized by this result. Original_obligation_delta=[]; canonical/Blueprint/Lean acceptance=false. New synthesis independent review is pending.
