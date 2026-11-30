import Lib.Adelic.AutomorphicForms.RealConvolution
import Lib.General.Groups.BesselGroups
import Lib.General.Groups.CharacterTheory
import Lib.Weil.CompactLift.ThetaKernelDefs
import Lib.Weil.Construction.ThetaDictionary
import Lib.Weil.DualPair.FiniteAction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import New.Reduction.Lattices.TwistedLattice

/-!
# Moved-point Bessel period, finite conjugation pullback, and exact map identification

Formalises the core operator statements of Codex's `same-period-map-identification.md`,
`period-operator-identity.md`, and `sharp-period-join.md` directly on the released `Lib/Adelic`,
`Lib/General/Groups`, `Lib/Weil`, and `TwistedLattice` interfaces (zero duplication, zero
`chiK P.d`, zero `HasJetConjugateTranslates`, zero `Target1_choice_of_d_rational`):

1. **Concrete adelic moved-point & finite conjugation pullback Petersson isometries
   (`same-period-map-identification.md` §§3–4 eqs. (7)–(10), (12); `period-operator-identity.md` §§1–2):**
   * `ERH.MovedPeriod.conjPullbackFormEquiv : V.Form e ≃ₗᵢ[ℂ] V'.Form e` (`(𝒥 Y)(g') = Y((1, k_f) g' (1, k_f)⁻¹)`,
     for ANY `V, V'` with `V'.Γ = (V.move (1, k_f)).Γ`, including eq. (8) `V'.x = D_λ V.x (1, k_f)`),
     `ERH.MovedPeriod.conjPullbackFormEquiv_bessel_eval` (eq. (9)),
     `ERH.MovedPeriod.conjPullbackFormEquiv_formRep` (eq. (10)),
     `ERH.MovedPeriod.conjPullbackPrincipalEquiv` (same-level principal-congruence isometry for ANY
     integral `k_f : stdLevel E n`, with NO `(F')` congruence assumed),
     `ERH.MovedPeriod.conjPullbackPrincipalEquiv_levelRep` & `conjPullbackPrincipalEquiv_centralProj`
     (eq. (10) on `levelRep` = `D.principalRep` and every central projector such as `D.e₀`).
   * `ERH.MovedPeriod.stringIsometry` + `stringIsometry_mem_G` + `stringIsometry_conj_div_eq` (eq. (7):
     rational string isometry `D_λ` over `(E^+)ˣ` preserving the unipotent character across all simple roots)
     and `ERH.MovedPeriod.unipotentCovolume_ratio_eq_of_scale` (eq. (12): exact `|Norm λ|^{L_root}`
     cancellation `ν' = ν_♯`).
   * `ERH.MovedPeriod.moveFormEquiv`, `moveFormEquiv_formRep`, `moveLevelEquiv`, `moveFormEquiv_bessel_eval`,
     `integral_pairTheta_move_eq`, and `movedChain_weakPeriod_eq`.
2. **Exact period-map identification `𝒥 ∘ P_B^♯ = P_gen ∘ C` and literal arithmetic columns via `𝒥⁻¹`
   (LIVE ON `Main.lean`; `same-period-map-identification.md` §§2, 4, 5 eqs. (6), (11)–(15)):**
   * `ERH.MovedPeriod.samePeriodMap_eq_of_conjPullback`: proves `P_B^♯ = P_weak t^♯`,
     **`𝒥 ∘ₗ P_B^♯ = P_gen ∘ₗ C`** (scalar ONE!), and `𝒥⁻¹ ∘ₗ (P_gen ∘ₗ C) = P_weak t^♯`.
   * `ERH.MovedPeriod.arithmeticColumns_eq_of_conjPullback_inv`: applies `𝒥⁻¹` BEFORE the original
     `ρ(s)`, `e₀`, and lower theta chain `T_ϑ^♯` to obtain `H^♯ ≠ 0` and the literal arithmetic columns
     of eq. (15) with `H^♯` cancelled and `c_loc`, `|𝒢|`, `D_S / C^♯` retained.
   * `ERH.MovedPeriod.index_div_index_eq` (called LIVE by `SeesawIdentity.integral_mul_liftY_poincareAt`).
   * `ERH.MovedPeriod.sharpPeriod_join_eq` (called LIVE by `SeriesPeriod.exists_normalized_poincareMap_eq_rieszMap`
     → `New.Data.exists_poincareAt_eq_poincareMap_comp` → `D.poincare` → `SpanningTheorem` → `Main.lean`).
   * `ERH.MovedPeriod.commonScalar_ne_zero_of_pos_finrank` & `ERH.MovedPeriod.ker_upper_eq_ker_period_of_injective`
     (called by `SeesawIdentity.seesaw_c₀_ne_zero_of_pos_finrank` & `SpanningTheorem`).
3. **Uniform rigidified Appell–Humbert comparison on `V.finitePart` (`period-operator-identity.md` §9 eqs. (20)–(21)):**
   * `ERH.MovedPeriod.existsUnique_scalar_eq_smul_entireTheta_on_finitePart`.
-/

noncomputable section

namespace ERH.MovedPeriod

open New New.Space NumberField Finset Submodule InnerProductSpace MeasureTheory ProbabilityTheory

/-! ### §1. Concrete adelic moved-point Petersson isometry on `New.Space.Form` -/

section ConcreteAdelicMove

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}

private lemma ratEmbed_move (V : Space E n s) (γ : G E s) (u : U V.J) :
    (V.move γ).ratEmbed u = γ⁻¹ * V.ratEmbed u * γ := by
  apply G.toUnitary.injective
  apply Subtype.ext
  have h1 : G.toUnitary ((V.move γ).ratEmbed u) =
      (U.conj (V.move γ).x (V.move γ).gram_point).symm (U.map toAdele (by simp) rfl u) := by
    change G.toUnitary ((G.toUnitary.trans (U.conj (V.move γ).x (V.move γ).gram_point)).symm
      (U.map toAdele (by simp) rfl u)) = _
    rw [MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]
  have h2 : G.toUnitary (V.ratEmbed u) =
      (U.conj V.x V.gram_point).symm (U.map toAdele (by simp) rfl u) := by
    change G.toUnitary ((G.toUnitary.trans (U.conj V.x V.gram_point)).symm
      (U.map toAdele (by simp) rfl u)) = _
    rw [MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]
  rw [h1, map_mul, map_mul, map_inv, h2]
  simp [Space.move, U.conj, mul_assoc]
  rfl

private lemma mem_Γ_move_iff (V : Space E n s) (γ g : G E s) :
    g ∈ (V.move γ).Γ ↔ γ * g * γ⁻¹ ∈ V.Γ := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    have h := ratEmbed_move V γ u
    rw [← hu, h]
    group
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    change (V.move γ).ratEmbed u = g
    rw [ratEmbed_move, hu]
    group

private def moveFn (γ : G E s) (F : G E s → ℂ) : G E s → ℂ :=
  fun g ↦ F (γ * g)

private lemma moveFn_inv_comp (γ : G E s) (F : G E s → ℂ) :
    moveFn γ⁻¹ (moveFn γ F) = F := by
  ext g
  simp [moveFn]

private lemma moveFn_comp_inv (γ : G E s) (F : G E s → ℂ) :
    moveFn γ (moveFn γ⁻¹ F) = F := by
  ext g
  simp [moveFn]

private lemma hasLevel_moveFn_iff {S : Type*} [Membership (Gf E n) S] (γ : G E s)
    (F : G E s → ℂ) (K : S) :
    HasLevel (moveFn γ F) K ↔ HasLevel F K := by
  constructor
  · intro h k hk g
    have h1 := h k hk (γ⁻¹ * g)
    simpa [moveFn, mul_assoc] using h1
  · intro h k hk g
    simpa [moveFn, mul_assoc] using h k hk (γ * g)

private lemma isAutomorphic_moveFn {V : Space E n s} (γ : G E s) {F : G E s → ℂ}
    (hF : V.IsAutomorphic F) :
    (V.move γ).IsAutomorphic (moveFn γ F) where
  continuous := hF.continuous.comp (continuous_const_mul γ)
  rat_mul g hg x := by
    have h1 : γ * g * γ⁻¹ ∈ V.Γ := (mem_Γ_move_iff V γ g).1 hg
    have h2 := hF.rat_mul (γ * g * γ⁻¹) h1 (γ * x)
    simpa [moveFn, mul_assoc] using h2
  exists_level := by
    obtain ⟨K, hK⟩ := hF.exists_level
    exact ⟨K, (hasLevel_moveFn_iff γ F K).2 hK⟩

private lemma realConv_moveFn (e : GInf E s → ℂ) (γ : G E s) (F : G E s → ℂ) :
    realConv e (moveFn γ F) = moveFn γ (realConv e F) := by
  ext g
  simp [realConv, moveFn, mul_assoc]

private lemma isForm_moveFn {V : Space E n s} {e : GInf E s → ℂ} (γ : G E s) {F : G E s → ℂ}
    (hF : V.IsForm e F) :
    (V.move γ).IsForm e (moveFn γ F) where
  toIsAutomorphic := isAutomorphic_moveFn γ hF.toIsAutomorphic
  bounded := by
    obtain ⟨C, hC⟩ := hF.bounded
    exact ⟨C, fun g ↦ hC (γ * g)⟩
  realConv_eq he := by
    rw [realConv_moveFn, hF.realConv_eq he]

private lemma identDistrib_moveFn_quotMeasure (V : Space E n s) (γ : G E s) {W : Type*}
    [MeasurableSpace W] {F : G E s → W} (hF : Measurable F) (h_inv : V.Γ.FixesLeft F) :
    IdentDistrib F (fun g ↦ F (γ * g)) V.quotMeasure (V.move γ).quotMeasure := by
  let σ_equiv : (V.move γ).Γ ≃ V.Γ :=
    { toFun := fun u ↦ ⟨γ * u.1 * γ⁻¹, (mem_Γ_move_iff V γ u.1).1 u.2⟩
      invFun := fun u ↦ ⟨γ⁻¹ * u.1 * γ, (mem_Γ_move_iff V γ _).2 (by simp [mul_assoc, u.2])⟩
      left_inv := fun u ↦ Subtype.ext (by group)
      right_inv := fun u ↦ Subtype.ext (by group) }
  have hσ_meas : Measurable σ_equiv :=
    (Continuous.subtype_mk ((continuous_const_mul γ |>.comp continuous_subtype_val).mul
      continuous_const) _).measurable
  have hσ_pres : MeasurePreserving σ_equiv Measure.count Measure.count := by
    refine ⟨hσ_meas, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply hσ_meas hA, Measure.count_apply hA, Measure.count_apply (hσ_meas hA)]
    have hpre : σ_equiv ⁻¹' A = σ_equiv.symm '' A := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hx ↦ ⟨σ_equiv x, hx, σ_equiv.symm_apply_apply x⟩,
        fun ⟨y, hy, hxy⟩ ↦ by rw [← hxy, σ_equiv.apply_symm_apply]; exact hy⟩
    rw [hpre, σ_equiv.symm.injective.encard_image A]
  have h_cut_pres : MeasurePreserving (fun p : G E s × (V.move γ).Γ ↦ p.2 • p.1)
      ((V.move γ).quotMeasure.prod Measure.count) volume :=
    (isCutoff_chosenCutoff (Measure.count : Measure (V.move γ).Γ)).measurePreserving
  have h_mul_pres : MeasurePreserving (fun g : G E s ↦ γ * g) volume volume :=
    MeasureTheory.measurePreserving_mul_left volume γ
  have h_unfold : MeasurePreserving (fun p : G E s × (V.move γ).Γ ↦ σ_equiv p.2 • (γ * p.1))
      ((V.move γ).quotMeasure.prod Measure.count) volume := by
    have h_eq : (fun p : G E s × (V.move γ).Γ ↦ σ_equiv p.2 • (γ * p.1)) =
        (fun g : G E s ↦ γ * g) ∘ (fun p : G E s × (V.move γ).Γ ↦ p.2 • p.1) := by
      funext ⟨g, u⟩
      change (γ * u.1 * γ⁻¹) * (γ * g) = γ * (u.1 * g)
      group
    rw [h_eq]
    exact h_mul_pres.comp h_cut_pres
  exact identDistrib_orbitMeasure_of_unfold hσ_pres h_unfold hF (measurable_const_mul γ)
    (fun h x ↦ h_inv h.1 h.2 x)

private lemma integral_moveFn_quotMeasure (V : Space E n s) (γ : G E s) {F : G E s → ℂ}
    (hF : Measurable F) (h_inv : V.Γ.FixesLeft F) :
    ∫ g : G E s, F (γ * g) ∂(V.move γ).quotMeasure = ∫ g : G E s, F g ∂V.quotMeasure :=
  (identDistrib_moveFn_quotMeasure V γ hF h_inv).integral_eq.symm

private lemma petersson_moveFn {V : Space E n s} (γ : G E s) {F F' : G E s → ℂ}
    (hF : V.IsAutomorphic F) (hF' : V.IsAutomorphic F') :
    (V.move γ).petersson (moveFn γ F) (moveFn γ F') = V.petersson F F' := by
  have hprod := hF.conj.map₂ hF' (fun z w ↦ z * w)
  exact integral_moveFn_quotMeasure V γ hprod.continuous.measurable hprod.rat_mul

/-- **Concrete adelic Petersson linear isometry `I_γ : V.Form e ≃ₗᵢ[ℂ] (V.move γ).Form e`
(`period-operator-identity.md` §1 eqs. (1)–(2)):**
actual linear isometry equivalence between the automorphic form spaces `V.Form e` and
`(V.move γ).Form e` induced by `(I_γ F)(g) = F(γ * g)`. -/
def moveFormEquiv (V : Space E n s) (e : GInf E s → ℂ) (γ : G E s) :
    V.Form e ≃ₗᵢ[ℂ] (V.move γ).Form e where
  toFun F := ⟨moveFn γ F, isForm_moveFn γ F.isForm⟩
  invFun F :=
    ⟨moveFn γ⁻¹ F, by
      have h := isForm_moveFn γ⁻¹ F.isForm
      have hV : (V.move γ).move γ⁻¹ = V := by
        cases V; simp [Space.move, mul_assoc]
      rwa [hV] at h⟩
  left_inv F := Subtype.ext (moveFn_inv_comp γ F)
  right_inv F := Subtype.ext (moveFn_comp_inv γ F)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' F := by
    let F' : (V.move γ).Form e := ⟨moveFn γ F, isForm_moveFn γ F.isForm⟩
    change ‖F'‖ = ‖F‖
    have h_inner : inner ℂ F' F' = inner ℂ F F :=
      petersson_moveFn γ F.isForm.toIsAutomorphic F.isForm.toIsAutomorphic
    have h_sq : ‖F'‖ ^ 2 = ‖F‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h_inner
      exact_mod_cast h_inner
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h_sq

/-- `moveFormEquiv V e γ` intertwines the right-translation representation `formRep`
(`period-operator-identity.md` §1 eq. (2)). -/
lemma moveFormEquiv_formRep (V : Space E n s) (e : GInf E s → ℂ) (γ : G E s) (k : Gf E n)
    (F : V.Form e) :
    moveFormEquiv V e γ (V.formRep e k F) = (V.move γ).formRep e k (moveFormEquiv V e γ F) := by
  apply Subtype.ext
  ext g
  change F ((γ * g) * (1, k)) = F (γ * (g * (1, k)))
  rw [mul_assoc]

/-- **Concrete level-fixed Petersson isometry (`period-operator-identity.md` §1 eq. (2)):**
restricting `moveFormEquiv V e γ` to the actual `levelSpace (V.formRep e) K χ` (for any level
subgroup `K ≤ Gf E n` and character `χ : K →* ℂ`, defaulting to `1`) gives a literal Petersson
linear isometry equivalence `levelSpace (V.formRep e) K χ ≃ₗᵢ[ℂ] levelSpace ((V.move γ).formRep e) K χ`.
Unifies definitionally with `D.principalForms (D.spaceY 0)` and `New.Filling.Fits.poincareMap`. -/
def moveLevelEquiv (V : Space E n s) (e : GInf E s → ℂ) (K : Subgroup (Gf E n)) (γ : G E s)
    (χ : K →* ℂ := 1) :
    levelSpace (V.formRep e) K χ ≃ₗᵢ[ℂ] levelSpace ((V.move γ).formRep e) K χ where
  toFun F := ⟨moveFormEquiv V e γ F.1, fun k ↦ by
    rw [← moveFormEquiv_formRep, F.2 k, map_smul]⟩
  invFun F :=
    ⟨(moveFormEquiv V e γ).symm F.1, fun k ↦ by
      apply (moveFormEquiv V e γ).injective
      rw [moveFormEquiv_formRep, map_smul, (moveFormEquiv V e γ).apply_symm_apply, F.2 k]⟩
  left_inv F := Subtype.ext ((moveFormEquiv V e γ).symm_apply_apply F.1)
  right_inv F := Subtype.ext ((moveFormEquiv V e γ).apply_symm_apply F.1)
  map_add' _ _ := Subtype.ext (map_add (moveFormEquiv V e γ) _ _)
  map_smul' c _ := Subtype.ext (map_smul (moveFormEquiv V e γ) c _)
  norm_map' F := (moveFormEquiv V e γ).norm_map F.1

/-- **Concrete moved-point Bessel evaluation (`period-operator-identity.md` §2 eq. (7)):**
for a purely finite move `γ = (1, b₀)` (`γ.1 = 1`), evaluating `I_γ y` at the conjugated rational
Bessel element `γ⁻¹ * r * γ * (g_∞, 1)` recovers `y (r * (g_∞, b₀))` identically. -/
lemma moveFormEquiv_bessel_eval (V : Space E n s) (e : GInf E s → ℂ)
    (b₀ : Gf E n) (y : V.Form e) (r : G E s) (g_inf : GInf E s) :
    moveFormEquiv V e (1, b₀) y (((1, b₀)⁻¹ * r * (1, b₀)) * (g_inf, 1)) =
      y (r * (g_inf, b₀)) := by
  change y ((1, b₀) * ((1, b₀)⁻¹ * r * (1, b₀) * (g_inf, 1))) = y (r * (g_inf, b₀))
  refine congrArg (y : G E s → ℂ) ?_
  calc ((1, b₀) : G E s) * (((1, b₀) : G E s)⁻¹ * r * ((1, b₀) : G E s) * ((g_inf, 1) : G E s))
      = r * (((1, b₀) : G E s) * ((g_inf, 1) : G E s)) := by group
    _ = r * ((g_inf, b₀) : G E s) := by simp [Prod.mk_mul_mk]

private lemma pairTheta_move_of_det_eq_one [WeilData E]
    {n' : Type} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}
    (S : Space E n s) (T : Space E n' s')
    (a b : AutChar E) {γ : G E s} {γ' : G E s'} (hγ : γ.det = 1) (hγ' : γ'.det = 1)
    (g : G E s) (h : G E s') (f : 𝒮 (S.hom T)) :
    pairTheta (S.move γ) (T.move γ') a b f (g, h) = pairTheta S T a b f (γ * g, γ' * h) := by
  rw [Space.pairTheta_move, hγ, hγ', map_one, map_one, Circle.coe_one, inv_one, mul_one, one_mul]

/-- **Concrete adelic theta-lift intertwining (`period-operator-identity.md` §1 eq. (4)):**
for determinant-one moves `γ, γ'`, the moved pair-theta integral evaluated on `g ↦ F (γ * g)` at `h`
equals the original pair-theta integral evaluated on `F` at `γ' * h`, i.e.,
`L_j^♯ (I_j F) = I_{j+1} (L_j F)`. -/
theorem integral_pairTheta_move_eq [WeilData E]
    {n' : Type} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}
    (S : Space E n s) (T : Space E n' s')
    (a b : AutChar E) {γ : G E s} {γ' : G E s'} (hγ : γ.det = 1) (hγ' : γ'.det = 1)
    (f : 𝒮 (S.hom T)) {F : G E s → ℂ} (hF_meas : Measurable F) (hF_inv : S.Γ.FixesLeft F)
    (h : G E s') :
    ∫ g : G E s, pairTheta (S.move γ) (T.move γ') a b f (g, h) * F (γ * g) ∂(S.move γ).quotMeasure =
      ∫ g : G E s, pairTheta S T a b f (g, γ' * h) * F g ∂S.quotMeasure := by
  have h_integrand :
      (fun g : G E s ↦ pairTheta (S.move γ) (T.move γ') a b f (g, h) * F (γ * g)) =
        fun g : G E s ↦ pairTheta S T a b f (γ * g, γ' * h) * F (γ * g) := by
    ext g
    rw [pairTheta_move_of_det_eq_one S T a b hγ hγ' g h f]
  rw [h_integrand]
  have h_ker_meas : Measurable (fun g : G E s ↦ pairTheta S T a b f (g, γ' * h)) :=
    ((continuous_pairTheta S T a b).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))).measurable
  have h_ker_inv : S.Γ.FixesLeft (fun g : G E s ↦ pairTheta S T a b f (g, γ' * h)) := by
    intro u hu g
    have h1 := (pairThetaKer S T a b).rat_mul hu (T.Γ.one_mem) g (γ' * h) f
    simpa only [pairTheta, one_mul] using h1
  exact integral_moveFn_quotMeasure S γ (h_ker_meas.mul hF_meas)
    (fun u hu g ↦ congrArg₂ (· * ·) (h_ker_inv u hu g) (hF_inv u hu g))

/-! ### §1B. Finite conjugation pullback `𝒥_{k_f}` (`same-period-map-identification.md` §3 eqs. (8)–(10)) -/

/-- **Equation (8) rational-left / finite-right point change:** if `V'` has the same rational Gram
matrix as `V` and its point is `V'.x = toAdele(D_rat) * V.x * (1, k_f)` (for any rational unitary
matrix `D_rat : U V.J`, e.g. the rational string isometry `D_λ` of eq. (7) or `1`), then
`V'.Γ = (V.move (1, k_f)).Γ = (1, k_f)⁻¹ * V.Γ * (1, k_f)`. -/
lemma Γ_eq_Γ_move_of_ratLeft_right (V V' : Space E n s) (D_rat : U V.J) (k_f : Gf E n)
    (hJ : V'.J = V.J)
    (hx : V'.x = (U.map toAdele (by simp) rfl D_rat).1 * V.x *
      (G.toUnitary (((1 : GInf E s), k_f) : G E s)).1) :
    V'.Γ = (V.move (1, k_f)).Γ := by
  let g_f : G E s := (1, k_f)
  let eJ : U V'.J ≃* U V.J := MulEquiv.subgroupCongr (congrArg U hJ)
  have h_ratEmbed (u : U V'.J) :
      V'.ratEmbed u = g_f⁻¹ * V.ratEmbed (D_rat⁻¹ * eJ u * D_rat) * g_f := by
    apply G.toUnitary.injective
    apply Subtype.ext
    have h1 : G.toUnitary (V'.ratEmbed u) =
        (U.conj V'.x V'.gram_point).symm (U.map toAdele (by simp) rfl u) := by
      change G.toUnitary ((G.toUnitary.trans (U.conj V'.x V'.gram_point)).symm
        (U.map toAdele (by simp) rfl u)) = _
      rw [MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]
    have h2 : G.toUnitary (V.ratEmbed (D_rat⁻¹ * eJ u * D_rat)) =
        (U.conj V.x V.gram_point).symm
          (U.map toAdele (by simp) rfl (D_rat⁻¹ * eJ u * D_rat)) := by
      change G.toUnitary ((G.toUnitary.trans (U.conj V.x V.gram_point)).symm
        (U.map toAdele (by simp) rfl (D_rat⁻¹ * eJ u * D_rat))) = _
      rw [MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]
    have h1' : (G.toUnitary (V'.ratEmbed u)).1 = V'.x⁻¹ * (u.1.map toAdele) * V'.x :=
      congrArg Subtype.val h1
    have h2' : (G.toUnitary (V.ratEmbed (D_rat⁻¹ * eJ u * D_rat))).1 =
        V.x⁻¹ * ((D_rat⁻¹ * eJ u * D_rat : U V.J).1.map toAdele) * V.x :=
      congrArg Subtype.val h2
    have h_map_mul :
        ((D_rat⁻¹ * eJ u * D_rat : U V.J).1.map toAdele : GL n (𝔸 E)) =
          (D_rat.1.map toAdele)⁻¹ * (u.1.map toAdele) * (D_rat.1.map toAdele) := by
      have h_eJ : (eJ u).1 = u.1 := rfl
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, h_eJ, map_mul, map_mul, map_inv]
    have h_rhs : (G.toUnitary (g_f⁻¹ * V.ratEmbed (D_rat⁻¹ * eJ u * D_rat) * g_f)).1 =
        (G.toUnitary g_f).1⁻¹ * (V.x⁻¹ * ((D_rat⁻¹ * eJ u * D_rat : U V.J).1.map toAdele) * V.x) *
          (G.toUnitary g_f).1 := by
      rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, h2']
    rw [h1', h_rhs, h_map_mul, hx]
    have hD : (U.map toAdele (by simp) rfl D_rat).1 = D_rat.1.map toAdele := rfl
    rw [hD, mul_inv_rev, mul_inv_rev]
    simp only [mul_assoc]
    rfl
  ext g
  rw [mem_Γ_move_iff]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨D_rat⁻¹ * eJ u * D_rat, ?_⟩
    rw [h_ratEmbed u]
    change V.ratEmbed (D_rat⁻¹ * eJ u * D_rat) =
      g_f * (g_f⁻¹ * V.ratEmbed (D_rat⁻¹ * eJ u * D_rat) * g_f) * g_f⁻¹
    group
  · rintro ⟨v, hv⟩
    let u : U V'.J := eJ.symm (D_rat * v * D_rat⁻¹)
    refine ⟨u, ?_⟩
    have hu : D_rat⁻¹ * eJ u * D_rat = v := by
      simp [u, mul_assoc]
    rw [h_ratEmbed u, hu, hv]
    change g_f⁻¹ * (g_f * g * g_f⁻¹) * g_f = g
    group

private def formEquivOfΓEq {V₁ V₂ : Space E n s} (e : GInf E s → ℂ) (hΓ : V₁.Γ = V₂.Γ) :
    V₁.Form e ≃ₗᵢ[ℂ] V₂.Form e where
  toFun F := ⟨F.1,
    { continuous := F.isForm.continuous
      rat_mul := by rw [← hΓ]; exact F.isForm.rat_mul
      exists_level := F.isForm.exists_level
      bounded := F.isForm.bounded
      realConv_eq := F.isForm.realConv_eq }⟩
  invFun F := ⟨F.1,
    { continuous := F.isForm.continuous
      rat_mul := by rw [hΓ]; exact F.isForm.rat_mul
      exists_level := F.isForm.exists_level
      bounded := F.isForm.bounded
      realConv_eq := F.isForm.realConv_eq }⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' F := by
    let F' : V₂.Form e := ⟨F.1,
      { continuous := F.isForm.continuous
        rat_mul := by rw [← hΓ]; exact F.isForm.rat_mul
        exists_level := F.isForm.exists_level
        bounded := F.isForm.bounded
        realConv_eq := F.isForm.realConv_eq }⟩
    change ‖F'‖ = ‖F‖
    have h_inner : inner ℂ F' F' = inner ℂ F F := by
      change V₂.petersson F.1 F.1 = V₁.petersson F.1 F.1
      simp only [Space.petersson, Space.quotMeasure, hΓ]
    have h_sq : ‖F'‖ ^ 2 = ‖F‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h_inner
      exact_mod_cast h_inner
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h_sq

private def formRepEquiv (V : Space E n s) (e : GInf E s → ℂ) (k : Gf E n) :
    V.Form e ≃ₗᵢ[ℂ] V.Form e where
  toFun F := V.formRep e k F
  invFun F := V.formRep e k⁻¹ F
  left_inv F := by
    change (V.formRep e k⁻¹ * V.formRep e k) F = F
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv F := by
    change (V.formRep e k * V.formRep e k⁻¹) F = F
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  map_add' F₁ F₂ := map_add (V.formRep e k) F₁ F₂
  map_smul' c F := map_smul (V.formRep e k) c F
  norm_map' F := by
    have h_inner : inner ℂ (V.formRep e k F) (V.formRep e k F) = inner ℂ F F :=
      Space.inner_formRep k F F
    have h_sq : ‖V.formRep e k F‖ ^ 2 = ‖F‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h_inner
      exact_mod_cast h_inner
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h_sq

/-- **Concrete finite conjugation pullback Petersson isometry (`same-period-map-identification.md`
§3 eqs. (8)–(9)):**
for any two spaces `V, V'` on the same stage with `hΓ : V'.Γ = (V.move (1, k_f)).Γ` (including
eq. (8) `V'.x = D_λ V.x (1, k_f)` for any rational string isometry `D_λ`, or `V' = V.move (1, k_f)`),
`(𝒥 Y)(g') = Y((1, k_f) * g' * (1, k_f)⁻¹)` is a literal Petersson linear isometry equivalence
`V.Form e ≃ₗᵢ[ℂ] V'.Form e`. Unlike bare left translation `moveFormEquiv`, `𝒥` sends the conjugated
embedded argument `(1, k_f)⁻¹ r (1, k_f)` back to `Y(r)` and intertwines finite right translations by
conjugation (`conjPullbackFormEquiv_formRep`). -/
def conjPullbackFormEquiv (V V' : Space E n s) (e : GInf E s → ℂ) (k_f : Gf E n)
    (hΓ : V'.Γ = (V.move (1, k_f)).Γ) :
    V.Form e ≃ₗᵢ[ℂ] V'.Form e :=
  ((formRepEquiv V e k_f⁻¹).trans (moveFormEquiv V e (1, k_f))).trans
    (formEquivOfΓEq e hΓ.symm)

@[simp]
lemma conjPullbackFormEquiv_apply (V V' : Space E n s) (e : GInf E s → ℂ) (k_f : Gf E n)
    (hΓ : V'.Γ = (V.move (1, k_f)).Γ) (Y : V.Form e) (g' : G E s) :
    conjPullbackFormEquiv V V' e k_f hΓ Y g' =
      Y (((1 : GInf E s), k_f) * g' * ((1 : GInf E s), k_f)⁻¹) := by
  change Y (((1 : GInf E s), k_f) * g' * ((1 : GInf E s), k_f⁻¹)) = _
  simp [Prod.inv_mk]

@[simp]
lemma conjPullbackFormEquiv_symm_apply (V V' : Space E n s) (e : GInf E s → ℂ) (k_f : Gf E n)
    (hΓ : V'.Γ = (V.move (1, k_f)).Γ) (Y' : V'.Form e) (g : G E s) :
    (conjPullbackFormEquiv V V' e k_f hΓ).symm Y' g =
      Y' (((1 : GInf E s), k_f)⁻¹ * g * ((1 : GInf E s), k_f)) := by
  change Y' (((1 : GInf E s), k_f)⁻¹ * (g * ((1 : GInf E s), k_f))) = _
  rw [mul_assoc]

/-- **Equation (9) embedded-argument recovery:** evaluating `𝒥 Y` at the conjugated element
`(1, k_f)⁻¹ * r * (1, k_f)` multiplied on the right by `(g_∞, k_f⁻¹ * b₀ * k_f)` returns
`Y (r * (g_∞, b₀))` identically (at `b₀ = 1`, returns `Y (r * (g_∞, 1))`, and at `g_∞ = 1, b₀ = 1`,
returns `Y r`). -/
lemma conjPullbackFormEquiv_bessel_eval (V V' : Space E n s) (e : GInf E s → ℂ) (k_f : Gf E n)
    (hΓ : V'.Γ = (V.move (1, k_f)).Γ) (Y : V.Form e) (r : G E s) (g_inf : GInf E s)
    (b₀ : Gf E n := 1) :
    conjPullbackFormEquiv V V' e k_f hΓ Y
        ((((1 : GInf E s), k_f)⁻¹ * r * ((1 : GInf E s), k_f)) * (g_inf, k_f⁻¹ * b₀ * k_f)) =
      Y (r * (g_inf, b₀)) := by
  rw [conjPullbackFormEquiv_apply]
  refine congrArg (Y : G E s → ℂ) ?_
  have h_pt : ((1 : GInf E s), k_f) * (g_inf, k_f⁻¹ * b₀ * k_f) * ((1 : GInf E s), k_f)⁻¹ =
      (g_inf, b₀) := by
    ext <;> simp [Prod.mk_mul_mk, Prod.inv_mk, mul_assoc]
  calc ((1 : GInf E s), k_f) *
        ((((1 : GInf E s), k_f)⁻¹ * r * ((1 : GInf E s), k_f)) * (g_inf, k_f⁻¹ * b₀ * k_f)) *
        ((1 : GInf E s), k_f)⁻¹
      = r * (((1 : GInf E s), k_f) * (g_inf, k_f⁻¹ * b₀ * k_f) * ((1 : GInf E s), k_f)⁻¹) := by
        group
    _ = r * (g_inf, b₀) := by rw [h_pt]

/-- **Equation (10) finite-group intertwining:** `𝒥 (ρ(t) Y) = ρ'(k_f⁻¹ * t * k_f) (𝒥 Y)` for every
finite adelic point `t : Gf E n`. -/
lemma conjPullbackFormEquiv_formRep (V V' : Space E n s) (e : GInf E s → ℂ) (k_f : Gf E n)
    (hΓ : V'.Γ = (V.move (1, k_f)).Γ) (t : Gf E n) (Y : V.Form e) :
    conjPullbackFormEquiv V V' e k_f hΓ (V.formRep e t Y) =
      V'.formRep e (k_f⁻¹ * t * k_f) (conjPullbackFormEquiv V V' e k_f hΓ Y) := by
  apply Subtype.ext
  ext g'
  change (V.formRep e t Y) (((1 : GInf E s), k_f) * g' * ((1 : GInf E s), k_f)⁻¹) =
    (conjPullbackFormEquiv V V' e k_f hΓ Y) (g' * (1, k_f⁻¹ * t * k_f))
  rw [conjPullbackFormEquiv_apply]
  change Y (((1 : GInf E s), k_f) * g' * ((1 : GInf E s), k_f)⁻¹ * (1, t)) =
    Y (((1 : GInf E s), k_f) * (g' * (1, k_f⁻¹ * t * k_f)) * ((1 : GInf E s), k_f)⁻¹)
  refine congrArg (Y : G E s → ℂ) ?_
  ext <;> simp [Prod.mk_mul_mk, Prod.inv_mk, mul_assoc]

/-- Conjugation by an integral finite element preserves the principal level. -/
lemma mem_levelOf_bot_conj_iff {ι : Type*} (w : ι → FinPlace E) (k_f : stdLevel E n)
    (u : Gf E n) :
    k_f.1 * u * k_f.1⁻¹ ∈ levelOf w ⊥ ↔ u ∈ levelOf w ⊥ := by
  simp only [mem_levelOf, Subgroup.mem_bot]
  constructor
  · rintro ⟨h_std, h_red⟩
    have hu_std : u ∈ stdLevel E n := by
      have h1 := mul_mem (mul_mem (inv_mem k_f.2) h_std) k_f.2
      simpa [mul_assoc] using h1
    refine ⟨hu_std, ?_⟩
    have h_eq : (⟨k_f.1 * u * k_f.1⁻¹, h_std⟩ : stdLevel E n) =
        k_f * ⟨u, hu_std⟩ * k_f⁻¹ := Subtype.ext rfl
    rw [h_eq, map_mul, map_mul, map_inv] at h_red
    have h_conj : stdLevel.reduceFamily w ⟨u, hu_std⟩ =
        (stdLevel.reduceFamily w k_f)⁻¹ *
          (stdLevel.reduceFamily w k_f * stdLevel.reduceFamily w ⟨u, hu_std⟩ *
            (stdLevel.reduceFamily w k_f)⁻¹) *
          stdLevel.reduceFamily w k_f := by group
    rw [h_conj, h_red, mul_one, inv_mul_cancel]
  · rintro ⟨hu_std, h_red⟩
    have h_std : k_f.1 * u * k_f.1⁻¹ ∈ stdLevel E n :=
      mul_mem (mul_mem k_f.2 hu_std) (inv_mem k_f.2)
    refine ⟨h_std, ?_⟩
    have h_eq : (⟨k_f.1 * u * k_f.1⁻¹, h_std⟩ : stdLevel E n) =
        k_f * ⟨u, hu_std⟩ * k_f⁻¹ := Subtype.ext rfl
    rw [h_eq, map_mul, map_mul, map_inv, h_red, mul_one, mul_inv_cancel]

/-- **Concrete principal-level conjugation pullback Petersson isometry (NO `(F')` congruence):**
for ANY integral `k_f : stdLevel E n` (arbitrary reduction `stdLevel.reduceFamily w k_f`, NOT assumed
trivial or grade-diagonal!), `levelOf w ⊥` is normal in `stdLevel E n`, so `conjPullbackFormEquiv`
restricts to a literal Petersson linear isometry equivalence on the principal congruence spaces
`levelSpace (V.formRep e) (levelOf w ⊥) _ ≃ₗᵢ[ℂ] levelSpace (V'.formRep e) (levelOf w ⊥) _`.
Unifies definitionally with `D.principalForms (D.spaceY 0)` and `D.principalForms V'`. -/
def conjPullbackPrincipalEquiv (V V' : Space E n s) (e : GInf E s → ℂ) {ι : Type*}
    (w : ι → FinPlace E) (k_f : stdLevel E n) (hΓ : V'.Γ = (V.move (1, k_f.1)).Γ) :
    levelSpace (V.formRep e) (levelOf w ⊥) (MonoidHom.comp 1 (levelOf.reduction w ⊥)) ≃ₗᵢ[ℂ]
      levelSpace (V'.formRep e) (levelOf w ⊥) (MonoidHom.comp 1 (levelOf.reduction w ⊥)) where
  toFun F := ⟨conjPullbackFormEquiv V V' e k_f.1 hΓ F.1, fun u ↦ by
    have hu : k_f.1 * u.1 * k_f.1⁻¹ ∈ levelOf w ⊥ := (mem_levelOf_bot_conj_iff w k_f u.1).2 u.2
    have h_eq : k_f.1⁻¹ * (k_f.1 * u.1 * k_f.1⁻¹) * k_f.1 = u.1 := by group
    have h1 := conjPullbackFormEquiv_formRep V V' e k_f.1 hΓ (k_f.1 * u.1 * k_f.1⁻¹) F.1
    rw [h_eq] at h1
    rw [← h1, F.2 ⟨k_f.1 * u.1 * k_f.1⁻¹, hu⟩]
    simp⟩
  invFun F := ⟨(conjPullbackFormEquiv V V' e k_f.1 hΓ).symm F.1, fun u ↦ by
    apply (conjPullbackFormEquiv V V' e k_f.1 hΓ).injective
    have hu : k_f.1⁻¹ * u.1 * k_f.1 ∈ levelOf w ⊥ :=
      (mem_levelOf_bot_conj_iff w k_f (k_f.1⁻¹ * u.1 * k_f.1)).1 (by simp [mul_assoc])
    rw [conjPullbackFormEquiv_formRep, (conjPullbackFormEquiv V V' e k_f.1 hΓ).apply_symm_apply,
      F.2 ⟨k_f.1⁻¹ * u.1 * k_f.1, hu⟩]
    simp⟩
  left_inv F := Subtype.ext ((conjPullbackFormEquiv V V' e k_f.1 hΓ).symm_apply_apply F.1)
  right_inv F := Subtype.ext ((conjPullbackFormEquiv V V' e k_f.1 hΓ).apply_symm_apply F.1)
  map_add' _ _ := Subtype.ext (map_add (conjPullbackFormEquiv V V' e k_f.1 hΓ) _ _)
  map_smul' c _ := Subtype.ext (map_smul (conjPullbackFormEquiv V V' e k_f.1 hΓ) c _)
  norm_map' F := (conjPullbackFormEquiv V V' e k_f.1 hΓ).norm_map F.1

/-- **Equation (10) on the finite residue representation `levelRep` (= `D.principalRep`):**
for ANY integral `k_f : stdLevel E n` with reduction `g_k = stdLevel.reduceFamily w k_f`,
`𝒥 (ρ(t) Y) = ρ'(g_k⁻¹ * t * g_k) (𝒥 Y)`. -/
lemma conjPullbackPrincipalEquiv_levelRep (V V' : Space E n s) (e : GInf E s → ℂ) {ι : Type*}
    [Finite ι] (w : ι → FinPlace E) [IsConjApart w] (k_f : stdLevel E n)
    (hΓ : V'.Γ = (V.move (1, k_f.1)).Γ)
    (t : ∀ i : ι, GL n (ResField (w i)))
    (Y : levelSpace (V.formRep e) (levelOf w ⊥) (MonoidHom.comp 1 (levelOf.reduction w ⊥))) :
    conjPullbackPrincipalEquiv V V' e w k_f hΓ
        (levelRep (V.formRep e) 1 (MonoidHom.id _) (by simp) t Y) =
      levelRep (V'.formRep e) 1 (MonoidHom.id _) (by simp)
        ((stdLevel.reduceFamily w k_f)⁻¹ * t * stdLevel.reduceFamily w k_f)
        (conjPullbackPrincipalEquiv V V' e w k_f hΓ Y) := by
  apply Subtype.ext
  change conjPullbackFormEquiv V V' e k_f.1 hΓ (V.formRep e (liftResidue (w := w) t).1 Y.1) =
    V'.formRep e (liftResidue (w := w)
      ((stdLevel.reduceFamily w k_f)⁻¹ * t * stdLevel.reduceFamily w k_f)).1
      (conjPullbackPrincipalEquiv V V' e w k_f hΓ Y).1
  rw [conjPullbackFormEquiv_formRep]
  let c : stdLevel E n := k_f⁻¹ * liftResidue (w := w) t * k_f
  have hc_red : stdLevel.reduceFamily w c =
      (stdLevel.reduceFamily w k_f)⁻¹ * t * stdLevel.reduceFamily w k_f := by
    simp [c, reduceFamily_liftResidue]
  exact (apply_liftResidue_eq (π := V'.formRep e) (w := w) (H := ⊥) (χ := 1)
    (conjPullbackPrincipalEquiv V V' e w k_f hΓ Y) c hc_red).symm

/-- **Equation (10) central projector preservation (NO `(F')` congruence):**
every central element `e₀` of the finite group algebra (e.g. `IsCentralProj e₀`, such as `D.e₀`)
commutes identically with `conjPullbackPrincipalEquiv` for ANY integral `k_f : stdLevel E n`. -/
lemma conjPullbackPrincipalEquiv_centralProj (V V' : Space E n s) (e : GInf E s → ℂ) {ι : Type*}
    [Finite ι] (w : ι → FinPlace E) [IsConjApart w]
    [Fintype (∀ i : ι, GL n (ResField (w i)))]
    (k_f : stdLevel E n) (hΓ : V'.Γ = (V.move (1, k_f.1)).Γ)
    {e₀ : MonoidAlgebra ℂ (∀ i : ι, GL n (ResField (w i)))} (he₀ : IsClassFunction e₀.coeff)
    (Y : levelSpace (V.formRep e) (levelOf w ⊥) (MonoidHom.comp 1 (levelOf.reduction w ⊥))) :
    conjPullbackPrincipalEquiv V V' e w k_f hΓ
        ((levelRep (V.formRep e) 1 (MonoidHom.id _) (by simp)).asAlgebraHom e₀ Y) =
      (levelRep (V'.formRep e) 1 (MonoidHom.id _) (by simp)).asAlgebraHom e₀
        (conjPullbackPrincipalEquiv V V' e w k_f hΓ Y) := by
  let g_k := stdLevel.reduceFamily w k_f
  rw [asAlgebraHom_eq_sum, asAlgebraHom_eq_sum, LinearMap.sum_apply, LinearMap.sum_apply,
    map_sum]
  refine Fintype.sum_equiv (MulAut.conj g_k⁻¹).toEquiv _ _ fun t ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
    conjPullbackPrincipalEquiv_levelRep V V' e w k_f hΓ t Y]
  have h_conj : (MulAut.conj g_k⁻¹).toEquiv t = g_k⁻¹ * t * g_k := by
    simp
  have h_cf : e₀.coeff (g_k⁻¹ * t * g_k) = e₀.coeff t := by
    simpa [inv_inv] using he₀ t g_k⁻¹
  rw [h_conj, h_cf]

/-! ### §1C. Rational string isometry `D_λ` and product-formula covolume invariance
(`same-period-map-identification.md` §§3–4 eqs. (7), (12)) -/

/-- **Rational string isometry `D_λ` (`same-period-map-identification.md` §3 eq. (7)):**
for any nonzero totally real scalar `λ : Eˣ` (`star λ = λ`, such as `λ = δ' / ϖ`), the diagonal
rational matrix fixing the definite middle block `X₀ ⊕ ⟨z⟩` and scaling each hyperbolic basis vector
`e_a` by `λ^{ϱ - a}` and `e*_a` by `λ^{-(ϱ - a)}`. -/
def stringIsometry (𝔰 : Shape) (lam : Eˣ) : GL 𝔰.BesselIndex E :=
  diagGL fun i : 𝔰.BesselIndex ↦ match i with
    | .inl a => lam ^ (𝔰.ϱ - a.val : ℕ)
    | .inr (.inl _) => 1
    | .inr (.inr a) => (lam ^ (𝔰.ϱ - a.val : ℕ))⁻¹

/-- When `star lam = lam` (`lam ∈ (E^+)ˣ`), `stringIsometry 𝔰 lam` lies in the rational unitary group
`U((𝔰.middleGram N).splitGram)`. -/
lemma stringIsometry_mem_G (𝔰 : Shape) (N : E) {lam : Eˣ} (h_star : star lam.val = lam.val) :
    stringIsometry 𝔰 lam ∈ U (𝔰.middleGram N).splitGram := by
  change (stringIsometry 𝔰 lam).1.conjTranspose * (𝔰.middleGram N).splitGram *
      (stringIsometry 𝔰 lam).1 = (𝔰.middleGram N).splitGram
  have h_coe : (stringIsometry 𝔰 lam).1 = Matrix.diagonal (fun i : 𝔰.BesselIndex ↦ match i with
      | .inl a => (lam ^ (𝔰.ϱ - a.val : ℕ)).val
      | .inr (.inl _) => (1 : E)
      | .inr (.inr a) => ((lam ^ (𝔰.ϱ - a.val : ℕ))⁻¹).val) := by
    apply Matrix.ext; intro i j
    rcases i with a | (a | a) | a <;> rcases j with b | (b | b) | b <;>
      simp [stringIsometry, diagGL, Matrix.diagonal_apply]
  rw [h_coe, Matrix.diagonal_conjTranspose]
  apply Matrix.ext; intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases i with a | (a | a) | a <;> rcases j with b | (b | b) | b <;>
    simp [Shape.Form.splitGram, Shape.middleGram, Matrix.one_apply]
  · by_cases hab : a = b
    · subst hab; simp [h_star]
    · simp [hab]
  · by_cases hab : a = b
    · subst hab; simp [h_star]
    · simp [hab]

omit [CMType E] in
/-- **Equation (7) simple-root scaling and unipotent character invariance:**
conjugating any matrix `u` by `D_λ = stringIsometry 𝔰 λ` multiplies EVERY adjacent-level entry
(`BesselIndex.level j = BesselIndex.level i + 1`, including the last glued root) by `λ`, so
`(D_λ u D_λ⁻¹)_{ij} / (M · (λ ϖ)) = u_{ij} / (M · ϖ)`. -/
lemma stringIsometry_conj_simpleRoot (𝔰 : Shape) (lam : Eˣ)
    (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) {i j : 𝔰.BesselIndex}
    (h_adj : BesselIndex.level j = BesselIndex.level i + 1) :
    ((stringIsometry 𝔰 lam).1 * u * (stringIsometry 𝔰 lam)⁻¹.1) i j = lam.val * u i j := by
  let diagVal (k : 𝔰.BesselIndex) : Eˣ := match k with
    | .inl a => lam ^ (𝔰.ϱ - a.val : ℕ)
    | .inr (.inl _) => 1
    | .inr (.inr a) => (lam ^ (𝔰.ϱ - a.val : ℕ))⁻¹
  have h_zpow (k : 𝔰.BesselIndex) :
      diagVal k = lam ^ ((𝔰.ϱ : ℤ) - (BesselIndex.level k : ℤ)) := by
    rcases k with a | (a | a) | a
    · have ha : a.val ≤ 𝔰.ϱ := a.isLt.le
      simp only [diagVal, BesselIndex.level, Sum.elim_inl]
      rw [← Int.ofNat_sub ha, zpow_natCast]
    · simp [diagVal, BesselIndex.level]
    · simp [diagVal, BesselIndex.level]
    · have ha : a.val ≤ 𝔰.ϱ := a.isLt.le
      have h_sub : (𝔰.ϱ : ℤ) - ((2 * 𝔰.ϱ - a.val : ℕ) : ℤ) = -((𝔰.ϱ - a.val : ℕ) : ℤ) := by omega
      simp only [diagVal, BesselIndex.level, Sum.elim_inr, h_sub, zpow_neg, zpow_natCast]
  have h_mul : ((stringIsometry 𝔰 lam).1 * u * (stringIsometry 𝔰 lam)⁻¹.1) i j =
      (diagVal i * (diagVal j)⁻¹).val * u i j := by
    have hD : (stringIsometry 𝔰 lam).1 = Matrix.diagonal (fun k ↦ (diagVal k).val) := by
      apply Matrix.ext; intro a b
      rcases a with a | (a | a) | a <;> rcases b with b | (b | b) | b <;>
        simp [stringIsometry, diagGL, diagVal, Matrix.diagonal_apply]
    have hDinv : (stringIsometry 𝔰 lam)⁻¹.1 = Matrix.diagonal (fun k ↦ (diagVal k)⁻¹.val) := by
      apply Matrix.ext; intro a b
      have h_eq : (stringIsometry 𝔰 lam)⁻¹ = diagGL (fun k ↦ (diagVal k)⁻¹) := by
        rw [stringIsometry, ← map_inv]; rfl
      rw [h_eq]
      rcases a with a | (a | a) | a <;> rcases b with b | (b | b) | b <;>
        simp [diagGL, Matrix.diagonal_apply]
    rw [hD, hDinv]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Units.val_mul]
    ring
  rw [h_mul, h_zpow i, h_zpow j, ← zpow_neg, ← zpow_add]
  have h_exp : ((𝔰.ϱ : ℤ) - (BesselIndex.level i : ℤ)) +
      -((𝔰.ϱ : ℤ) - (BesselIndex.level j : ℤ)) = 1 := by omega
  rw [h_exp, zpow_one]

omit [CMType E] in
/-- **Equation (7) character-argument invariance:** for every simple-root entry
(`BesselIndex.level j = BesselIndex.level i + 1`) and nonzero `M`, `ϖ`, `δ' = λ ϖ`,
`(D_λ u D_λ⁻¹)_{ij} / (M * (λ * ϖ)) = u_{ij} / (M * ϖ)`. -/
lemma stringIsometry_conj_div_eq (𝔰 : Shape) (lam : Eˣ) (M ϖ : E)
    (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) {i j : 𝔰.BesselIndex}
    (h_adj : BesselIndex.level j = BesselIndex.level i + 1) :
    ((stringIsometry 𝔰 lam).1 * u * (stringIsometry 𝔰 lam)⁻¹.1) i j / (M * (lam.val * ϖ)) =
      u i j / (M * ϖ) := by
  rw [stringIsometry_conj_simpleRoot 𝔰 lam u h_adj]
  have hlam : lam.val ≠ 0 := lam.ne_zero
  rw [mul_left_comm M lam.val ϖ, mul_div_mul_left _ _ hlam]

/-- **Equation (12) exact product-formula covolume invariance (`ν' = ν_♯`):**
replacing `ϖ` by `δ' = λ ϖ` (`λ ∈ Eˣ`) multiplies the finite defect index `genIndex β` by
`|Norm_{E/ℚ} λ|` and multiplies the real frame scale product `Λ` by
`(∏ v : InfinitePlace E, ‖Φ v λ‖ ^ 2) ^ L_root = |Norm_{E/ℚ} λ| ^ L_root`, which cancel
identically, leaving `(genIndex (λ · β))^L_root / Λ' = (genIndex β)^L_root / Λ`. -/
lemma unipotentCovolume_ratio_eq_of_scale (lam : Eˣ) (β : (𝔸f E)ˣ) (L_root : ℕ) (Λ : ℝ) :
    (genIndex (principalIdele lam * β).val) ^ L_root /
        ((∏ v : InfinitePlace E, ‖Φ v lam.val‖ ^ 2) ^ L_root * Λ) =
      (genIndex β.val) ^ L_root / Λ := by
  have h_prod : ∏ v : InfinitePlace E, ‖Φ v lam.val‖ ^ 2 = |(Algebra.norm ℚ lam.val : ℝ)| := by
    have h1 : (∏ v : InfinitePlace E, ‖Φ v lam.val‖) ^ 2 = |(Algebra.norm ℚ lam.val : ℝ)| := by
      simpa [← Finset.prod_pow, ← InfinitePlace.apply, mk_Φ] using
        InfinitePlace.prod_eq_abs_norm lam.val
    simpa [Finset.prod_pow] using h1
  have h_gen : genIndex (principalIdele lam).val = |(Algebra.norm ℚ lam.val : ℝ)| := by
    rw [genIndex_eq_inv_finIdeleAbs, finIdeleAbs_principalIdele]
    simp
  have h_norm_ne : |(Algebra.norm ℚ lam.val : ℝ)| ≠ 0 :=
    abs_ne_zero.2 (Rat.cast_ne_zero.2 ((Algebra.norm_ne_zero_iff (R := ℚ)).2 lam.ne_zero))
  rw [Units.val_mul, map_mul, mul_pow, h_gen, h_prod, mul_div_mul_left _ _ (pow_ne_zero L_root h_norm_ne)]

end ConcreteAdelicMove

/-! ### §2. Moved-period operator diagram, index ratio, and sharp-period Riesz join -/

section OperatorDiagram

private lemma adjoint_intertwine_of_isometry {Y Y' Z Z' : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    [NormedAddCommGroup Y'] [InnerProductSpace ℂ Y'] [FiniteDimensional ℂ Y']
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]
    [NormedAddCommGroup Z'] [InnerProductSpace ℂ Z'] [FiniteDimensional ℂ Z']
    (I : Y ≃ₗᵢ[ℂ] Y') (I' : Z ≃ₗᵢ[ℂ] Z') (L : Y →ₗ[ℂ] Z) (L' : Y' →ₗ[ℂ] Z')
    (hL : L' ∘ₗ I.toLinearEquiv.toLinearMap = I'.toLinearEquiv.toLinearMap ∘ₗ L) :
    L'.adjoint ∘ₗ I'.toLinearEquiv.toLinearMap = I.toLinearEquiv.toLinearMap ∘ₗ L.adjoint := by
  ext z
  apply ext_inner_left ℂ
  intro y'
  have h1 := LinearMap.congr_fun hL (I.symm y')
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply] at h1
  calc inner ℂ y' (L'.adjoint (I' z))
      = inner ℂ (L' y') (I' z) := LinearMap.adjoint_inner_right L' y' (I' z)
    _ = inner ℂ (I' (L (I.symm y'))) (I' z) := by rw [h1]
    _ = inner ℂ (L (I.symm y')) z := I'.inner_map_map _ _
    _ = inner ℂ (I.symm y') (L.adjoint z) := (LinearMap.adjoint_inner_right L _ _).symm
    _ = inner ℂ (I (I.symm y')) (I (L.adjoint z)) := (I.inner_map_map _ _).symm
    _ = inner ℂ y' (I (L.adjoint z)) := by rw [I.apply_symm_apply]

/-- **Exact moved-period chain identity (`period-operator-identity.md` §2 eq. (8)):**
combining `T^♯ ∘ I_0 = I_m ∘ T` with `B^♯ ∘ I_0 = B_b` yields the literal operator equality
`T^♯ ∘ P^♯ = I_m ∘ T ∘ P_b` (and `T^♯ ∘ P^♯ = T ∘ P_b` when the endpoint move is `I_m = id`). -/
theorem movedChain_weakPeriod_eq {X X' U Z Z' : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup X'] [InnerProductSpace ℂ X'] [FiniteDimensional ℂ X']
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z']
    (I₀ : X ≃ₗᵢ[ℂ] X') (I_m : Z →ₗ[ℂ] Z')
    (T : X →ₗ[ℂ] Z) (T' : X' →ₗ[ℂ] Z')
    (B_b : X →ₗ[ℂ] U) (B' : X' →ₗ[ℂ] U)
    (hT : T' ∘ₗ I₀.toLinearEquiv.toLinearMap = I_m ∘ₗ T)
    (hB : B' ∘ₗ I₀.toLinearEquiv.toLinearMap = B_b) :
    T' ∘ₗ B'.adjoint = I_m ∘ₗ T ∘ₗ B_b.adjoint := by
  have hP : B'.adjoint = I₀.toLinearEquiv.toLinearMap ∘ₗ B_b.adjoint := by
    have h := adjoint_intertwine_of_isometry I₀ (LinearIsometryEquiv.refl ℂ U) B_b B' (by simpa using hB)
    simpa using h
  rw [hP, ← LinearMap.comp_assoc, hT, LinearMap.comp_assoc]

/-- **Source-level index ratio (`period-operator-identity.md` §3 eq. (11), LIVE ON `Main.lean`):**
for any subgroup tower `J₀ ≤ J_S ≤ K₀` with `J₀` of finite index in `K₀`,
`([K₀ : J₀] : ℂ) * ([J_S : J₀] : ℂ)⁻¹ = ([K₀ : J_S] : ℂ)`. -/
lemma index_div_index_eq {G : Type*} [Group G] {J₀ J_S K₀ : Subgroup G}
    (h0S : J₀ ≤ J_S) (hSK : J_S ≤ K₀) (hfin : J₀.relIndex K₀ ≠ 0) :
    (J₀.relIndex K₀ : ℂ) * (J₀.relIndex J_S : ℂ)⁻¹ = (J_S.relIndex K₀ : ℂ) := by
  have hmul : J₀.relIndex J_S * J_S.relIndex K₀ = J₀.relIndex K₀ :=
    Subgroup.relIndex_mul_relIndex J₀ J_S K₀ h0S hSK
  have h0S_ne : (J₀.relIndex J_S : ℂ) ≠ 0 := by
    intro h0
    have h0' : J₀.relIndex J_S = 0 := Nat.cast_eq_zero.1 h0
    rw [h0', zero_mul] at hmul
    exact hfin hmul.symm
  have hmulC : (J₀.relIndex J_S : ℂ) * (J_S.relIndex K₀ : ℂ) = (J₀.relIndex K₀ : ℂ) := by
    exact_mod_cast hmul
  rw [← hmulC]
  field_simp [h0S_ne]

private theorem weakPeriod_eq_of_unfoldings {X X' U W : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup X'] [InnerProductSpace ℂ X']
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (I₀ : X ≃ₗᵢ[ℂ] X') (P_raw : U →ₗ[ℂ] X')
    (P_weak : (W →ₗ[ℂ] ℂ) →ₗ[ℂ] (U →ₗ[ℂ] X')) (t_inf : W →ₗ[ℂ] ℂ)
    (S : U → X → ℂ) {v w_sharp : ℂ} (hw : w_sharp ≠ 0)
    (h_raw : ∀ (φ : U) (y : X), inner ℂ (I₀ y) (P_raw φ) = v * S φ y)
    (h_weak : ∀ (φ : U) (y : X), inner ℂ (I₀ y) (P_weak t_inf φ) = w_sharp * S φ y) :
    P_weak ((v / w_sharp) • t_inf) = P_raw := by
  ext φ
  apply ext_inner_left ℂ
  intro x'
  obtain ⟨y, rfl⟩ := I₀.surjective x'
  rw [map_smul, LinearMap.smul_apply, inner_smul_right, h_weak φ y, h_raw φ y]
  field_simp [hw]

/-- **Normalized sharp-period join (`sharp-period-join.md` §§1, 3, 5 eqs. (1), (8), LIVE ON `Main.lean`):**
for positive real finite volumes `v, w_0, ν_0, h > 0` with `w_♯ = h * w_0` and `ν_♯ = ν_0 / h`,
defining `t_norm^♯ := ((v / (w_♯ * √(v * ν_♯)) : ℝ) : ℂ) • t_∞`, we have:
1. `t_norm^♯ = ((h ^ (-(1 / 2 : ℝ)) * (v / (w_0 * √(v * ν_0))) : ℝ) : ℂ) • t_∞` (eq. (1) / §5),
2. `P_weak t_norm^♯ = ((√(v * ν_♯))⁻¹ : ℂ) • P_raw` identically (eq. (8)). -/
theorem sharpPeriod_join_eq {X X' U W : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup X'] [InnerProductSpace ℂ X']
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (I₀ : X ≃ₗᵢ[ℂ] X') (P_raw : U →ₗ[ℂ] X')
    (P_weak : (W →ₗ[ℂ] ℂ) →ₗ[ℂ] (U →ₗ[ℂ] X')) (t_inf : W →ₗ[ℂ] ℂ)
    (S : U → X → ℂ) {v w₀ ν₀ h : ℝ} (hv : 0 < v) (hw₀ : 0 < w₀) (hν₀ : 0 < ν₀) (hh : 0 < h)
    (h_raw : ∀ (φ : U) (y : X), inner ℂ (I₀ y) (P_raw φ) = (v : ℂ) * S φ y)
    (h_weak : ∀ (φ : U) (y : X), inner ℂ (I₀ y) (P_weak t_inf φ) = ((h * w₀ : ℝ) : ℂ) * S φ y) :
    let w_sharp : ℝ := h * w₀
    let ν_sharp : ℝ := ν₀ / h
    let t_norm : W →ₗ[ℂ] ℂ := ((v / (w_sharp * Real.sqrt (v * ν_sharp)) : ℝ) : ℂ) • t_inf
    t_norm = ((h ^ (-(1 / 2 : ℝ)) * (v / (w₀ * Real.sqrt (v * ν₀))) : ℝ) : ℂ) • t_inf ∧
    P_weak t_norm = (((Real.sqrt (v * ν_sharp))⁻¹ : ℝ) : ℂ) • P_raw := by
  intro w_sharp ν_sharp t_norm
  have hw_pos : 0 < w_sharp := mul_pos hh hw₀
  have h_sqrt_h : Real.sqrt h = h ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow h
  have h_inv_sqrt_h : (Real.sqrt h)⁻¹ = h ^ (-(1 / 2 : ℝ)) := by
    rw [h_sqrt_h, ← Real.rpow_neg hh.le]
  have h_sqrt_rel : Real.sqrt (v * ν_sharp) = Real.sqrt (v * ν₀) / Real.sqrt h := by
    rw [show v * ν_sharp = (v * ν₀) / h by dsimp only [ν_sharp]; ring,
      Real.sqrt_div (mul_pos hv hν₀).le]
  have h_coeff : v / (w_sharp * Real.sqrt (v * ν_sharp)) =
      h ^ (-(1 / 2 : ℝ)) * (v / (w₀ * Real.sqrt (v * ν₀))) := by
    have hsh_ne : Real.sqrt h ≠ 0 := (Real.sqrt_pos.2 hh).ne'
    have hsq_ne : Real.sqrt (v * ν₀) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hv hν₀)).ne'
    rw [← h_inv_sqrt_h, h_sqrt_rel]
    dsimp only [w_sharp]
    field_simp [hw₀.ne', hh.ne', hsh_ne, hsq_ne]
    rw [Real.sq_sqrt hh.le]
  refine ⟨by dsimp only [t_norm]; rw [h_coeff], ?_⟩
  have h_raw_id := weakPeriod_eq_of_unfoldings I₀ P_raw P_weak t_inf S
    (Complex.ofReal_ne_zero.2 hw_pos.ne') h_raw h_weak
  have h_split : t_norm = (((Real.sqrt (v * ν_sharp))⁻¹ : ℝ) : ℂ) • (((v : ℂ) / (w_sharp : ℂ)) • t_inf) := by
    dsimp only [t_norm]
    rw [smul_smul]
    congr 1
    push_cast
    ring
  rw [h_split, map_smul, h_raw_id]

/-- **Nonvanishing of the common scalar `H^♯` from positive spanning rank (`sharp-period-join.md`
§6 eqs. (9)–(10)):**
if `T₁^♯ ∘ P_B^♯ = H^♯ • C₁`, `T₁^♯` is injective, and `0 < finrank ℂ (⨆ s, (e ∘ ρ s ∘ P_B^♯).range)`,
then `H^♯ ≠ 0`. Routed directly through `New.common_scalar_ne_zero_of_span_and_injective`. -/
lemma commonScalar_ne_zero_of_pos_finrank {U V W G : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (T₁ : V →ₗ[ℂ] W) (P_B : U →ₗ[ℂ] V) (C₁ : U → W)
    (ρ : G → V →ₗ[ℂ] V) (e : V →ₗ[ℂ] V)
    {H : ℂ} (h_id : ∀ u : U, T₁ (P_B u) = H • C₁ u) (h_inj : Function.Injective T₁)
    (h_rank : 0 < Module.finrank ℂ ↥(⨆ s : G, LinearMap.range (e ∘ₗ ρ s ∘ₗ P_B))) :
    H ≠ 0 := by
  have h_span : ∃ (s : G) (u : U), (e ∘ₗ ρ s ∘ₗ P_B) u ≠ 0 := by
    by_contra h_all
    push Not at h_all
    have hsup0 : (⨆ s : G, LinearMap.range (e ∘ₗ ρ s ∘ₗ P_B)) = ⊥ :=
      iSup_eq_bot.2 fun s ↦ LinearMap.range_eq_bot.2 (LinearMap.ext fun u ↦ h_all s u)
    rw [hsup0, finrank_bot] at h_rank
    exact lt_irrefl 0 h_rank
  exact New.common_scalar_ne_zero_of_span_and_injective T₁ P_B C₁ ρ e h_id h_inj h_span

/-- **Kernel equality across injective twists (`sharp-period-join.md` §6, after eq. (10)):**
once `H^♯ ≠ 0`, for any twist `ϑ` with `T_ϑ^♯` injective and `T_ϑ^♯ ∘ P_B^♯ = H^♯ • C_ϑ`,
`LinearMap.ker C_ϑ = LinearMap.ker P_B^♯`. -/
lemma ker_upper_eq_ker_period_of_injective {U V W : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (T_ϑ : V →ₗ[ℂ] W) (P_B : U →ₗ[ℂ] V) (C_ϑ : U →ₗ[ℂ] W)
    {H : ℂ} (hH : H ≠ 0) (h_id : T_ϑ ∘ₗ P_B = H • C_ϑ) (h_inj : Function.Injective T_ϑ) :
    LinearMap.ker C_ϑ = LinearMap.ker P_B := by
  ext u
  simp only [LinearMap.mem_ker]
  have hu := LinearMap.congr_fun h_id u
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hu
  constructor
  · intro hC
    apply h_inj
    rw [hu, hC, smul_zero, map_zero]
  · intro hP
    have h1 : H • C_ϑ u = 0 := by rw [← hu, hP, map_zero]
    exact (smul_eq_zero.1 h1).resolve_left hH

/-! ### §2B. Exact period-map identification `𝒥 ∘ P_B^♯ = P_gen ∘ C` and literal arithmetic columns
(`same-period-map-identification.md` §§2, 4, 5 eqs. (6), (11)–(15)) -/

/-- **Exact period-map identification with scalar one (`same-period-map-identification.md` eqs. (6),
(11), (12), (13)):**
let `J : X ≃ₗᵢ[ℂ] X'` be the finite conjugation pullback Petersson isometry (`conjPullbackPrincipalEquiv`),
`C : U →ₗ[ℂ] U_coord` the single source chart (with `η⁻¹` applied once), `Π_sharp : U_coord →ₗ[ℂ] X`
the raw sharp Poincaré map, `Π' : U_coord →ₗ[ℂ] X'` the raw generic Poincaré map, and
`P_weak : (W →ₗ[ℂ] ℂ) →ₗ[ℂ] (U →ₗ[ℂ] X)` the weak Bessel-period Riesz map on `X`.
Given common class-sum unfoldings `⟨y, Π_sharp (C φ)⟩ = v · S(φ, y)`,
`⟨J y, Π' (C φ)⟩ = v · S(φ, y)`, and `⟨y, P_weak t_∞ φ⟩ = (h · w₀) · S(φ, y)` with positive
`v, w₀, ν₀, h > 0` and covolume equality `ν' = ν_♯ = ν₀ / h` (eq. (12)):
setting `P_B^♯ := (√(v · ν_♯))⁻¹ • (Π_sharp ∘ C)`, `P_gen := (√(v · ν'))⁻¹ • Π'`, and
`t^♯ := (h^(-1/2) · (v / (w₀ · √(v · ν₀)))) • t_∞`, we obtain ALL THREE literal operator equalities
with **scalar one**:
1. `P_B^♯ = P_weak t^♯` (eq. (6)),
2. **`J.toLinearEquiv.toLinearMap ∘ₗ P_B^♯ = P_gen ∘ₗ C`** (eq. (13)),
3. `J.symm.toLinearEquiv.toLinearMap ∘ₗ (P_gen ∘ₗ C) = P_weak t^♯`. -/
theorem samePeriodMap_eq_of_conjPullback {X X' U U_coord W : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup X'] [InnerProductSpace ℂ X']
    [AddCommGroup U] [Module ℂ U]
    [AddCommGroup U_coord] [Module ℂ U_coord]
    [AddCommGroup W] [Module ℂ W]
    (J : X ≃ₗᵢ[ℂ] X') (C : U →ₗ[ℂ] U_coord)
    (P_raw_sharp : U_coord →ₗ[ℂ] X) (P_raw_gen : U_coord →ₗ[ℂ] X')
    (P_weak : (W →ₗ[ℂ] ℂ) →ₗ[ℂ] (U →ₗ[ℂ] X)) (t_inf : W →ₗ[ℂ] ℂ)
    (S : U → X → ℂ) {v w₀ ν₀ h ν' : ℝ}
    (hv : 0 < v) (hw₀ : 0 < w₀) (hν₀ : 0 < ν₀) (hh : 0 < h)
    (hν' : ν' = ν₀ / h)
    (h_raw_sharp : ∀ (φ : U) (y : X), inner ℂ y (P_raw_sharp (C φ)) = (v : ℂ) * S φ y)
    (h_raw_gen : ∀ (φ : U) (y : X), inner ℂ (J y) (P_raw_gen (C φ)) = (v : ℂ) * S φ y)
    (h_weak : ∀ (φ : U) (y : X), inner ℂ y (P_weak t_inf φ) = ((h * w₀ : ℝ) : ℂ) * S φ y) :
    let ν_sharp : ℝ := ν₀ / h
    let P_B_sharp : U →ₗ[ℂ] X := (((Real.sqrt (v * ν_sharp))⁻¹ : ℝ) : ℂ) • (P_raw_sharp ∘ₗ C)
    let P_gen : U_coord →ₗ[ℂ] X' := (((Real.sqrt (v * ν'))⁻¹ : ℝ) : ℂ) • P_raw_gen
    let t_sharp : W →ₗ[ℂ] ℂ :=
      ((h ^ (-(1 / 2 : ℝ)) * (v / (w₀ * Real.sqrt (v * ν₀))) : ℝ) : ℂ) • t_inf
    P_B_sharp = P_weak t_sharp ∧
    J.toLinearEquiv.toLinearMap ∘ₗ P_B_sharp = P_gen ∘ₗ C ∧
    J.symm.toLinearEquiv.toLinearMap ∘ₗ (P_gen ∘ₗ C) = P_weak t_sharp := by
  intro ν_sharp P_B_sharp P_gen t_sharp
  obtain ⟨h_t_eq, h_weak_eq⟩ := sharpPeriod_join_eq (LinearIsometryEquiv.refl ℂ X)
    (P_raw_sharp ∘ₗ C) P_weak t_inf S hv hw₀ hν₀ hh h_raw_sharp h_weak
  have h1 : P_B_sharp = P_weak t_sharp := by
    dsimp only [P_B_sharp, t_sharp]
    rw [← h_t_eq, h_weak_eq]
  have h_raw_eq : J.toLinearEquiv.toLinearMap ∘ₗ (P_raw_sharp ∘ₗ C) = P_raw_gen ∘ₗ C := by
    refine LinearMap.ext fun φ ↦ ext_inner_left ℂ fun y' ↦ ?_
    obtain ⟨y, rfl⟩ := J.surjective y'
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      J.inner_map_map, h_raw_sharp φ y, h_raw_gen φ y]
  have h2 : J.toLinearEquiv.toLinearMap ∘ₗ P_B_sharp = P_gen ∘ₗ C := by
    have hν_eq : ν' = ν_sharp := hν'
    dsimp only [P_B_sharp, P_gen]
    rw [hν_eq, LinearMap.comp_smul, LinearMap.smul_comp, h_raw_eq]
  have h3 : J.symm.toLinearEquiv.toLinearMap ∘ₗ (P_gen ∘ₗ C) = P_weak t_sharp := by
    rw [← h2, ← h1]
    ext φ
    simp
  exact ⟨h1, h2, h3⟩

/-- **Equations (14)–(15) literal arithmetic columns via `𝒥⁻¹` BEFORE the original theta chain
(`same-period-map-identification.md` §5 eqs. (14)–(15)):**
given `J : X ≃ₗᵢ[ℂ] X'` satisfying eq. (10) (`J (ρ s y) = ρ' (σ s) (J y)` for a bijection `σ` of
the residue group, e.g. conjugation `s ↦ g_k⁻¹ s g_k`, and `J (e₀ y) = e₀' (J y)` for the central
good projector) and eq. (13) (`J ∘ P_B^♯ = P_gen ∘ C`), suppose the original lower theta chain
`T_ϑ^♯` on `X` obeys the common-scalar seesaw identity (eq. (14))
`T_ϑ^♯ (e₀ (ρ s (P_B^♯ φ))) = H^♯ • A_ϑ^up s φ`, with `T_{ϑ₀}^♯` injective at some twist `ϑ₀` and
positive spanning rank of `e₀' ∘ ρ' s' ∘ (P_gen ∘ C)` on `X'`.
Then:
1. **`H^♯ ≠ 0`** unconditionally (transporting spanning rank from `X'` to `X` via `J⁻¹`), and
2. applying `J⁻¹` **BEFORE** `ρ s`, `e₀`, and `T_ϑ^♯` defines the literal arithmetic columns
   `N_s φ := (c_loc * G_card * (D_S / (H^♯ * C^♯))) • e₀ (ρ s (J⁻¹ (P_gen (C φ))))`
   whose images under the ORIGINAL theta chain `T_ϑ^♯` cancel `H^♯` while retaining `c_loc`,
   `G_card`, and `D_S / C^♯`:
   `T_ϑ^♯ (N_s φ) = (c_loc * G_card * (D_S / C^♯)) • A_ϑ^up s φ` (eq. (15)). -/
theorem arithmeticColumns_eq_of_conjPullback_inv
    {X X' U U_coord G ι : Type*} {Z : ι → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup X'] [InnerProductSpace ℂ X']
    [AddCommGroup U] [Module ℂ U]
    [AddCommGroup U_coord] [Module ℂ U_coord]
    [∀ i, AddCommGroup (Z i)] [∀ i, Module ℂ (Z i)]
    (J : X ≃ₗᵢ[ℂ] X') (C : U →ₗ[ℂ] U_coord)
    (P_B_sharp : U →ₗ[ℂ] X) (P_gen : U_coord →ₗ[ℂ] X')
    (h_map : J.toLinearEquiv.toLinearMap ∘ₗ P_B_sharp = P_gen ∘ₗ C)
    (ρ : G → X →ₗ[ℂ] X) (ρ' : G → X' →ₗ[ℂ] X') (σ : G ≃ G)
    (e₀ : X →ₗ[ℂ] X) (e₀' : X' →ₗ[ℂ] X')
    (h_intertwine_ρ : ∀ (s : G) (y : X), J (ρ s y) = ρ' (σ s) (J y))
    (h_intertwine_e₀ : ∀ y : X, J (e₀ y) = e₀' (J y))
    (T_lift : ∀ i : ι, X →ₗ[ℂ] Z i)
    (A_up : ∀ i : ι, G → U → Z i)
    {H_sharp : ℂ}
    (h_seesaw : ∀ (i : ι) (s : G) (φ : U), T_lift i (e₀ (ρ s (P_B_sharp φ))) = H_sharp • A_up i s φ)
    (h_seesaw_base : ∀ (i : ι) (φ : U), ∃ w : Z i, T_lift i (P_B_sharp φ) = H_sharp • w)
    (h_inj₀ : ∃ i₀ : ι, Function.Injective (T_lift i₀))
    (h_rank' : 0 < Module.finrank ℂ
      ↥(⨆ s' : G, LinearMap.range (e₀' ∘ₗ ρ' s' ∘ₗ (P_gen ∘ₗ C))))
    (c_loc G_card D_S C_sharp : ℂ) :
    H_sharp ≠ 0 ∧
      ∀ (i : ι) (s : G) (φ : U),
        let ell_sharp : ℂ := D_S / (H_sharp * C_sharp)
        let N_s : U →ₗ[ℂ] X :=
          (c_loc * G_card * ell_sharp) •
            (e₀ ∘ₗ ρ s ∘ₗ J.symm.toLinearEquiv.toLinearMap ∘ₗ P_gen ∘ₗ C)
        T_lift i (N_s φ) = (c_loc * G_card * (D_S / C_sharp)) • A_up i s φ := by
  have h_inv_map : J.symm.toLinearEquiv.toLinearMap ∘ₗ (P_gen ∘ₗ C) = P_B_sharp := by
    rw [← h_map]
    ext φ
    simp
  have h_sup_map :
      (⨆ s' : G, LinearMap.range (e₀' ∘ₗ ρ' s' ∘ₗ (P_gen ∘ₗ C))) =
        (⨆ s : G, LinearMap.range (e₀ ∘ₗ ρ s ∘ₗ P_B_sharp)).map J.toLinearEquiv.toLinearMap := by
    rw [Submodule.map_iSup]
    refine (Equiv.iSup_congr σ fun s ↦ ?_).symm
    ext x'
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    constructor
    · rintro ⟨φ, rfl⟩
      refine ⟨e₀ (ρ s (P_B_sharp φ)), ⟨φ, rfl⟩, ?_⟩
      have hP : J (P_B_sharp φ) = P_gen (C φ) := by
        simpa using LinearMap.congr_fun h_map φ
      rw [h_intertwine_e₀, h_intertwine_ρ, hP]
    · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
      refine ⟨φ, ?_⟩
      have hP : J (P_B_sharp φ) = P_gen (C φ) := by
        simpa using LinearMap.congr_fun h_map φ
      rw [h_intertwine_e₀, h_intertwine_ρ, hP]
  have h_rank : 0 < Module.finrank ℂ ↥(⨆ s : G, LinearMap.range (e₀ ∘ₗ ρ s ∘ₗ P_B_sharp)) := by
    rw [h_sup_map, (Submodule.equivMapOfInjective J.toLinearEquiv.toLinearMap J.injective _).symm.finrank_eq] at h_rank'
    exact h_rank'
  obtain ⟨i₀, hi₀⟩ := h_inj₀
  choose C_base hC_base using h_seesaw_base i₀
  have hH : H_sharp ≠ 0 :=
    commonScalar_ne_zero_of_pos_finrank (T_lift i₀) P_B_sharp C_base ρ e₀ hC_base hi₀ h_rank
  refine ⟨hH, fun i s φ ↦ ?_⟩
  intro ell_sharp N_s
  have h_N_apply : N_s φ = (c_loc * G_card * ell_sharp) • e₀ (ρ s (P_B_sharp φ)) := by
    have hP : J.symm (P_gen (C φ)) = P_B_sharp φ := by
      simpa using LinearMap.congr_fun h_inv_map φ
    simp [N_s, hP]
  rw [h_N_apply, map_smul, h_seesaw i s φ, smul_smul]
  congr 1
  dsimp only [ell_sharp]
  field_simp [hH]

end OperatorDiagram

/-! ### §3. Uniform rigidified Appell–Humbert comparison on `Lib/Weil` `V.finitePart` -/

section MarkedUpperOperator

private lemma span_finHeisenbergOp_finiteImage_vacElem {E n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s) :
    Submodule.span ℂ (Set.range fun γ : n → E ↦ V.finHeisenbergOp (finiteImage γ) V.vacElem) =
      V.finitePart := by
  have h_rep (q : (n → 𝔸f E) ⧸ stdLattice E n) :
      ∃ γ : n → E, (finiteImage γ : (n → 𝔸f E) ⧸ stdLattice E n) = q := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨γ, hγ, -⟩ := exists_finiteImage_approx V.vacElem_mem_finitePart x
    exact ⟨γ, QuotientAddGroup.eq.2 (by simpa [sub_eq_add_neg, add_comm] using neg_mem hγ)⟩
  choose γ hγ using h_rep
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨v, rfl⟩
    exact V.finHeisenbergOp_mem_finitePart (finiteImage v) V.vacElem_mem_finitePart
  · rw [← V.span_finHeisenbergOp_rep_vacElem (r := fun q ↦ finiteImage (γ q)) hγ]
    exact Submodule.span_mono (by rintro _ ⟨q, rfl⟩; exact ⟨γ q, rfl⟩)

/-- **Uniform rigidified Appell–Humbert comparison on `V.finitePart` (`period-operator-identity.md`
§9 eqs. (20)–(21)):**
for any CM field `E` with `[WeilData E]`, standard space `V : Space E n s` (`[V.IsStd]`), and any
`ℂ`-linear dictionary `D : V.finitePart →ₗ[ℂ] ((InfinitePlace E × n → ℂ) → ℂ)` such that
`D V.vacElem` is a nonzero theta function for `idealLattice E n` and `D` intertwines rational
Heisenberg translates of the vacuum with `signedShift (-γ)`:
there exists a UNIQUE scalar `lam : ℂ` (automatically `lam ≠ 0`, independent of `v`, finite moves,
and twists) such that `D v = lam • entireTheta v.1` for EVERY `v : V.finitePart`. -/
theorem existsUnique_scalar_eq_smul_entireTheta_on_finitePart {E n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s) [V.IsStd]
    (D : V.finitePart →ₗ[ℂ] ((InfinitePlace E × n → ℂ) → ℂ))
    (h_theta : IsThetaFunction (idealLattice E n) (D ⟨V.vacElem, V.vacElem_mem_finitePart⟩))
    (h_ne : D ⟨V.vacElem, V.vacElem_mem_finitePart⟩ ≠ 0)
    (h_heis : ∀ γ : n → E,
      D ⟨V.finHeisenbergOp (finiteImage γ) V.vacElem,
          V.finHeisenbergOp_mem_finitePart _ V.vacElem_mem_finitePart⟩ =
        signedShift (-γ) (D ⟨V.vacElem, V.vacElem_mem_finitePart⟩)) :
    ∃! lam : ℂ, lam ≠ 0 ∧ ∀ v : V.finitePart, D v = lam • entireTheta v.1 := by
  obtain ⟨lam, hlam⟩ := (V.isThetaFunction_iff).1 h_theta
  have hlam_ne : lam ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hlam
    exact h_ne hlam.symm
  have h_all : ∀ v : V.finitePart, D v = lam • entireTheta v.1 := by
    let E_lin : V.finitePart →ₗ[ℂ] ((InfinitePlace E × n → ℂ) → ℂ) :=
      lam • (V.entireThetaHom.comp V.finitePart.subtype)
    have h_eq : D = E_lin := by
      have h_sub : V.finitePart ≤
          (LinearMap.eqLocus D E_lin).map V.finitePart.subtype := by
        conv_lhs => rw [← span_finHeisenbergOp_finiteImage_vacElem V]
        rw [Submodule.span_le]
        rintro _ ⟨γ, rfl⟩
        refine ⟨⟨V.finHeisenbergOp (finiteImage γ) V.vacElem,
          V.finHeisenbergOp_mem_finitePart _ V.vacElem_mem_finitePart⟩, ?_, rfl⟩
        change D _ = lam • V.entireThetaHom (V.finHeisenbergOp (finiteImage γ) V.vacElem)
        rw [h_heis γ, ← hlam, map_smul, ← V.entireTheta_finHeisenbergOp γ V.vacElem]
        rfl
      ext v x
      obtain ⟨w, hw_eq, hw_val⟩ := h_sub v.2
      have hvw : w = v := Subtype.ext hw_val
      subst hvw
      exact congrFun hw_eq x
    intro v
    exact LinearMap.congr_fun h_eq v
  refine ⟨lam, ⟨hlam_ne, h_all⟩, fun lam' ⟨_, h_all'⟩ ↦ ?_⟩
  have h1 := (h_all' ⟨V.vacElem, V.vacElem_mem_finitePart⟩).symm.trans
    (h_all ⟨V.vacElem, V.vacElem_mem_finitePart⟩)
  have hsub : (lam' - lam) • entireTheta V.vacElem = 0 := by
    rw [sub_smul, h1, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right V.entireTheta_vacElem_ne_zero)

end MarkedUpperOperator

end ERH.MovedPeriod

end
