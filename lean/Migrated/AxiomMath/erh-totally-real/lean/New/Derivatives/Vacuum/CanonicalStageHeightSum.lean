import Lib.CM.Colmez.BaseChangeChart
import Lib.CM.Colmez.ChartLinear
import Lib.CM.Colmez.DegreeBaseChange
import Lib.CM.Colmez.FaltingsHeightReindex
import Lib.General.NumberTheory.PadicLimitsValuation
import New.Derivatives.Divisibility.MarkedStageExitChart
import New.Derivatives.Vacuum.CanonicalStageChart
import New.Derivatives.Vacuum.ConjugateHostEndpoint
import New.Derivatives.Vacuum.ConjugateJetReduction
import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.MarkedGenericFibre
import New.Derivatives.Vacuum.MarkedLieReading
import New.Derivatives.Vacuum.StageMarkedTangentDescent
import New.Derivatives.Vacuum.YuanZhangJointBridge
import New.Derivatives.Vacuum.YuanZhangMarkedBridge
import New.Derivatives.Vacuum.YuanZhangScaledBridge

/-!
# M0 / M1 Marked-Height Sum (`EF-PLAN-002 · C-HEIGHT-SUM`, `carbon-29 → carbon-5`)

Supplies the exact marked-height sum (`hμ_det`, `C/END-22`) on the agreed M0 physical realization
`ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left` and on
frozen M1 `ERH.JointStageRealization P s` against the unconditional canonical bottom family
`ERH.bottomCMModelFamily P`, consuming `erh-14`/`erh-1` and `carbon-4`'s `YuanZhangScaledBridge` /
`YuanZhangMarkedBridge` / `YuanZhangJointBridge` normalization and `FirstMapVacuumBound` — with
**zero** constancy proof or duplication (`h_const` stays an explicit premise supplied by
`carbon-21` `C-HEIGHT-SCALE`):

1. **§1 (`log_absNorm_gen_div_finrank_eq_log_fractionalIdeal_absNorm`):**
   Base-change norm invariance for any nonzero fractional ideal `I : FractionalIdeal (𝓞 K)⁰ K`
   principalized over a finite extension `K ≤ T` by `β : T`:
   `(1 / [T : ℚ]) * log |Nm_{T/ℚ}(β)| = (1 / [K : ℚ]) * log (FractionalIdeal.absNorm I : ℝ)`
   (via `New.Arakelov.absNorm_map_algebraMap` + `avgOverComplexEmbs_comap`).
2. **§2 (`markedAxisFractionalIdeal`, `markedPrincipalCMStage_heightSum_eq_sub_axisNorm`,
   `markedPrincipalCMStage_detHeight_iff`):**
   General `MarkedPrincipalCMStage` marked-height sum defect identity and exact `↔` equivalence.
3. **§3 (`canonicalAxisIdeal`, `canonicalCMStageOver_heightSum_eq_sub_axisNorm`,
   `canonicalCMStageOver_detHeight_iff`, `canonicalCMStageOver_detHeight_of_axisIdeal_prod_norm_eq_one`,
   `canonicalCMStageOver_detHeight_of_h_eig`, `canonicalCMStageOver_heightSum_ge_of_integral_axes`,
   `canonicalCMStageOver_exists_axisNormalized_detHeight`, + M1 `modelStage_*` specializations):**
   Exact M0/M1 specialization on `ERH.canonicalCMStageOver` and `ERH.JointStageRealization.modelStage`.
4. **§4 (`conj_yz_of_{canonicalCMStageOver,jointStageRealization}_of_axisProdNorm_and_constancy`,
   `conj_yz_of_jointStageRealization_modelStage_of_axisProdNorm_and_constancy`):**
   Direct `C-HEIGHT-SUM → C-CONJ-ASSEMBLE` (`carbon-5`) consumer theorems feeding `EndpointInputs.lean`
   on the model-defined table `stageLogScale` / `modelStageLogScale`, keeping `h_const` (`carbon-21`)
   and `h_axis_norm` / `h_eig` (`M-TANGENT`) explicit.
5. **§5 (`xLinearMatrix` = `JR.linearPartX.val`, `xColumnContentIdeal`, exact determinant-to-column-content
   identity, 6-way equivalence, automatic unramified unit Jacobian, & non-vacuous 1D `p`-adic
   column-primitivity / hybrid suppliers):**
   Combines `modelStage_heightSum_eq_add_xColumnContentNorm` with `carbon-4`'s
   `YuanZhangJointBridge.sum_avg_canonicalScaledReciprocity_eq_log_norm_det_linearPartX` to prove
   unconditionally:
   `(2 / [JR.model.K : ℚ]) * log |Nm (det (xLinearMatrix JR))| = stageDiscrCorrection P s + (2 / [JR.model.K : ℚ]) * ∑ τ, log (absNorm (xColumnContentIdeal JR τ))`.
   Hence global unit determinant (`|Nm(det)| = 1`) is **impossible** whenever `xLinearMatrix` is
   integral and `0 < stageDiscrCorrection P s`; by contrast, 1D `p`-adic column primitivity
   (`∀ p τ, ∃ i, ‖ιₚ (xLinearMatrix JR i τ)‖ = 1`, zero determinant hypothesis) is strictly
   equivalent to `hμ_det`, `carbon-4`'s `log |Nm(det)| = stageDiscrCorrection`, and `carbon-5`'s
   `h_eig`, AND implies `‖ιₚ (det (xLinearMatrix JR))‖ = 1` at every unramified prime
   `p ∤ (discr (P.E s)).natAbs`.
6. **§6–§7 (`all_properties_of_eigenChart_and_scale_eq`, `absNorm_det_xLinearMatrix_pow_four_mul_discrK_eq`,
   `norm_det_xLinearMatrix_eq_one_of_not_dvd_q₁`, `norm_det_xLinearMatrix_eq_one_at_d`,
   `all_properties_of_nonSplit_padicPrimitiveColumns`):**
   Cancels `P.d` from the power-4 determinant identity, sharpening automatic unit Jacobian to every
   `p ∤ P.q₁ s` (including `p = P.d`), and gives conditional eigen-chart / `CanonicalStageChart`
   discharge under matching upper scales and `(W₀, hW₀, h0_W₀)` + `JointStageSplitLevelData`.
7. **§8 (`modelStage_hasPrimitiveMarkedAxes_iff_h_eig`, `all_properties_of_hasPrimitiveMarkedAxes`,
   `modelStage_detHeight_tfae_of_hasIntegralMarkedTangents_with_primitiveMarkedAxes`,
   `exists_ofFactory_with_detHeight_and_q₁_unitJacobian_of_hasPrimitiveMarkedAxes`,
   `exists_oneScale_primitiveMarkedAxes_profile`, `exists_jointStageRealization_oneScale_of_affineOpen`):**
   Proves the exact two-way `ONE-SCALE` equivalence
   `ERH.HasPrimitiveMarkedAxes JR.modelStage JR.model.s_upper ↔ HasPrimitiveJointAxesAt JR`
   (zero `D2` hypothesis), extends the 6-way `TFAE` to a 7-way `TFAE`, upgrades `carbon-8`'s
   `JointStageRealization.exists_ofFactory_of_hasPrimitiveMarkedAxes` with `hμ_det` and
   `p ∤ P.q₁ s` (including `p = P.d`) unit Jacobian, and exposes the `K`-independent ONE-SCALE
   primitive-axes profile with `HasSplitWildOriginDisk` and `HasPrimitiveMarkedAxes`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Module New New.Space New.Arakelov
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel ERH.ConjugateHostEndpoint
open scoped Classical nonZeroDivisors

namespace ERH.CanonicalHeightSum

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-! ## §1. Fractional-Ideal Norm Invariance Under Principalizing Base Change -/

section FractionalIdealBaseChange

/-- For any finitely generated `𝓞 K`-lattice `L ⊆ (ι → K)` and coordinate `τ : ι`, the coordinate
line `{ c : K | Pi.single τ c ∈ L }` is a fractional ideal of `𝓞 K` in `K`. -/
def axisFractionalIdeal {K : Type} [Field K] [NumberField K]
    {ι : Type} [DecidableEq ι]
    (L : Submodule (𝓞 K) (ι → K)) (hL : L.FG) (τ : ι) :
    FractionalIdeal (𝓞 K)⁰ K where
  val := L.comap (LinearMap.single (𝓞 K) (fun _ : ι ↦ K) τ)
  property := by
    obtain ⟨S, hS⟩ := hL
    have hex (v : ι → K) : ∃ d : (𝓞 K)⁰, IsLocalization.IsInteger (𝓞 K) (d.1 • v τ) := by
      obtain ⟨a, d, hd, hEq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (v τ)
      refine ⟨⟨d, hd⟩, a, ?_⟩
      change algebraMap (𝓞 K) K a = algebraMap (𝓞 K) K d * v τ
      have hd0 : (algebraMap (𝓞 K) K d : K) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
      rw [← hEq, mul_div_cancel₀ _ hd0]
    choose d hd using hex
    let D : (𝓞 K)⁰ := ∏ v ∈ S, d v
    refine ⟨D.1, D.2, fun x hx ↦ ?_⟩
    have hmem : Pi.single τ x ∈ Submodule.span (𝓞 K) (S : Set (ι → K)) := by
      rw [hS]; exact hx
    have hclear : ∀ w ∈ Submodule.span (𝓞 K) (S : Set (ι → K)),
        IsLocalization.IsInteger (𝓞 K) (D.1 • w τ) := by
      intro w hw
      refine Submodule.span_induction (p := fun w _ ↦ IsLocalization.IsInteger (𝓞 K) (D.1 • w τ))
        ?_ ?_ ?_ ?_ hw
      · intro v hv
        obtain ⟨a, ha⟩ := hd v
        have hsplit : D = d v * ∏ u ∈ S.erase v, d u :=
          (Finset.mul_prod_erase S d hv).symm
        let rest : 𝓞 K := (∏ u ∈ S.erase v, d u).1
        refine ⟨rest * a, ?_⟩
        have hD_eq : D.1 = (d v).1 * rest := by
          have := congrArg Subtype.val hsplit
          simpa [rest] using this
        change algebraMap (𝓞 K) K (rest * a) = algebraMap (𝓞 K) K D.1 * v τ
        rw [map_mul, ha, hD_eq, map_mul]
        change algebraMap (𝓞 K) K rest * (algebraMap (𝓞 K) K (d v).1 * v τ) = _
        ring
      · exact ⟨0, by simp⟩
      · intro u v _ _ hu hv
        obtain ⟨a, ha⟩ := hu
        obtain ⟨b, hb⟩ := hv
        exact ⟨a + b, by rw [map_add, ha, hb, Pi.add_apply, smul_add]⟩
      · intro r u _ hu
        obtain ⟨a, ha⟩ := hu
        refine ⟨r * a, ?_⟩
        rw [map_mul, ha, Pi.smul_apply]
        change algebraMap (𝓞 K) K r * (D.1 • u τ) = D.1 • (r • u τ)
        rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
        ring
    simpa [Pi.single_eq_same] using hclear (Pi.single τ x) hmem

@[simp]
lemma mem_axisFractionalIdeal_iff {K : Type} [Field K] [NumberField K]
    {ι : Type} [DecidableEq ι]
    (L : Submodule (𝓞 K) (ι → K)) (hL : L.FG) (τ : ι) (c : K) :
    c ∈ axisFractionalIdeal L hL τ ↔ Pi.single τ c ∈ L :=
  Iff.rfl

lemma axisFractionalIdeal_eq_one_iff {K : Type} [Field K] [NumberField K]
    {ι : Type} [DecidableEq ι]
    (L : Submodule (𝓞 K) (ι → K)) (hL : L.FG) (τ : ι) :
    axisFractionalIdeal L hL τ = 1 ↔
      ∀ c : K, Pi.single τ c ∈ L ↔ c ∈ (algebraMap (𝓞 K) K).range := by
  constructor
  · intro h c
    change c ∈ axisFractionalIdeal L hL τ ↔ _
    rw [h]
    exact FractionalIdeal.mem_one_iff (𝓞 K)⁰
  · intro h
    ext c
    exact (h c).trans (FractionalIdeal.mem_one_iff (𝓞 K)⁰).symm

lemma absNorm_pos_of_ne_zero {K : Type} [Field K] [NumberField K]
    {I : FractionalIdeal (𝓞 K)⁰ K} (hI : I ≠ 0) :
    (0 : ℝ) < (FractionalIdeal.absNorm I : ℝ) := by
  have h0 : FractionalIdeal.absNorm I ≠ 0 :=
    fun h ↦ hI (FractionalIdeal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h0)

private lemma exists_coeIdeal_eq_of_le_one {K : Type} [Field K] [NumberField K]
    {I : FractionalIdeal (𝓞 K)⁰ K} (hle : I ≤ 1) :
    ∃ J : Ideal (𝓞 K), (J : FractionalIdeal (𝓞 K)⁰ K) = I := by
  refine ⟨Submodule.comap (Algebra.linearMap (𝓞 K) K) I.coeToSubmodule, ?_⟩
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hx
    obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).1 (hle hx)
    exact ⟨a, hx, rfl⟩

lemma absNorm_le_one_of_one_le {K : Type} [Field K] [NumberField K]
    {I : FractionalIdeal (𝓞 K)⁰ K} (h1 : 1 ≤ I) :
    (FractionalIdeal.absNorm I : ℝ) ≤ 1 := by
  have hI0 : I ≠ 0 := fun h0 ↦ by
    rw [h0] at h1
    exact one_ne_zero (le_bot_iff.1 h1)
  have hinv_le : I⁻¹ ≤ 1 := by
    have hmul : I⁻¹ * 1 ≤ I⁻¹ * I := mul_le_mul_right h1 I⁻¹
    simpa [inv_mul_cancel₀ hI0] using hmul
  obtain ⟨J, hJ⟩ := exists_coeIdeal_eq_of_le_one hinv_le
  have hJ0 : J ≠ ⊥ := by
    intro hbot
    rw [hbot, FractionalIdeal.coeIdeal_bot] at hJ
    exact (inv_ne_zero hI0) hJ.symm
  have hJ_pos : 1 ≤ J.absNorm := Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 hJ0)
  have hnorm_inv : (FractionalIdeal.absNorm I : ℝ)⁻¹ = (J.absNorm : ℝ) := by
    have hq : FractionalIdeal.absNorm I⁻¹ = (J.absNorm : ℚ) := by
      rw [← hJ, FractionalIdeal.coeIdeal_absNorm]
    rw [map_inv₀] at hq
    exact_mod_cast hq
  have hJ_ge : (1 : ℝ) ≤ (J.absNorm : ℝ) := by exact_mod_cast hJ_pos
  have hpos : (0 : ℝ) < (FractionalIdeal.absNorm I : ℝ) := absNorm_pos_of_ne_zero hI0
  rw [← inv_le_inv₀ (by positivity) hpos, inv_one, hnorm_inv]
  exact hJ_ge

lemma eq_one_of_one_le_of_absNorm_eq_one {K : Type} [Field K] [NumberField K]
    {I : FractionalIdeal (𝓞 K)⁰ K} (h1 : 1 ≤ I)
    (hnorm : (FractionalIdeal.absNorm I : ℝ) = 1) : I = 1 := by
  have hI0 : I ≠ 0 := fun h0 ↦ by
    rw [h0] at h1
    exact one_ne_zero (le_bot_iff.1 h1)
  have hinv_le : I⁻¹ ≤ 1 := by
    have hmul : I⁻¹ * 1 ≤ I⁻¹ * I := mul_le_mul_right h1 I⁻¹
    simpa [inv_mul_cancel₀ hI0] using hmul
  obtain ⟨J, hJ⟩ := exists_coeIdeal_eq_of_le_one hinv_le
  have hJ_norm : J.absNorm = 1 := by
    have hq : FractionalIdeal.absNorm I⁻¹ = (J.absNorm : ℚ) := by
      rw [← hJ, FractionalIdeal.coeIdeal_absNorm]
    rw [map_inv₀] at hq
    have hR : (J.absNorm : ℝ) = 1 := by
      have : (J.absNorm : ℝ) = (FractionalIdeal.absNorm I : ℝ)⁻¹ := by exact_mod_cast hq.symm
      rw [this, hnorm, inv_one]
    exact_mod_cast hR
  have hJ_top : J = ⊤ := Ideal.absNorm_eq_one_iff.1 hJ_norm
  rw [hJ_top, FractionalIdeal.coeIdeal_top] at hJ
  simpa using congrArg Inv.inv hJ.symm

/-- **Exact base-change norm formula for a principalized fractional ideal:**
if `K ≤ T` are number subfields of `ℂ`, `I : FractionalIdeal (𝓞 K)⁰ K` is nonzero, and `β : T`
(`β ≠ 0`) generates `Submodule.span (𝓞 T) ((IntermediateField.inclusion hKT) '' (I : Set K))`, then
`(1 / [T : ℚ]) * log |Nm_{T/ℚ}(β)| = (1 / [K : ℚ]) * log (FractionalIdeal.absNorm I : ℝ)`. -/
theorem log_absNorm_gen_div_finrank_eq_log_fractionalIdeal_absNorm
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (hKT : K ≤ T) {I : FractionalIdeal (𝓞 K)⁰ K} (hI : I ≠ 0)
    {β : T} (hβ : β ≠ 0)
    (hspan : Submodule.span (𝓞 T) ((IntermediateField.inclusion hKT) '' (I : Set K)) =
      Submodule.span (𝓞 T) {β}) :
    (1 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ β : ℝ)| =
      (1 / (Module.finrank ℚ K : ℝ)) * Real.log (FractionalIdeal.absNorm I : ℝ) := by
  let : Algebra K T := (IntermediateField.inclusion hKT).toAlgebra
  -- Clear denominators of `I` by a nonzero `d : 𝓞 K`: `d • I = J` for an integral ideal `J : Ideal (𝓞 K)`.
  obtain ⟨d, hd_mem, hd_clear⟩ := I.isFractional
  have hdK0 : (algebraMap (𝓞 K) K d : K) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd_mem
  let dI : FractionalIdeal (𝓞 K)⁰ K := FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d) * I
  have hmem_dI (x : K) : x ∈ dI ↔ ∃ y ∈ I, algebraMap (𝓞 K) K d * y = x := by
    constructor
    · intro hx
      have hinv : (algebraMap (𝓞 K) K d)⁻¹ ∈
          FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d)⁻¹ :=
        FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ _
      have hy : (algebraMap (𝓞 K) K d)⁻¹ * x ∈ I := by
        have hmul := FractionalIdeal.mul_mem_mul hinv hx
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdK0, map_one, one_mul] at hmul
        exact hmul
      exact ⟨(algebraMap (𝓞 K) K d)⁻¹ * x, hy, mul_inv_cancel_left₀ hdK0 x⟩
    · rintro ⟨y, hy, rfl⟩
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ _) hy
  have hdI_le : dI ≤ 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (hmem_dI x).1 hx
    exact (FractionalIdeal.mem_one_iff (𝓞 K)⁰).2 (hd_clear y hy)
  obtain ⟨J, hJ_coe⟩ := exists_coeIdeal_eq_of_le_one hdI_le
  have hJ0 : J ≠ ⊥ := by
    intro hbot
    rw [hbot, FractionalIdeal.coeIdeal_bot] at hJ_coe
    have hne : dI ≠ 0 := mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.2 hdK0) hI
    exact hne hJ_coe.symm
  -- Lift `d` to `𝓞 T` and show `(d_T : T) * β ∈ range (algebraMap (𝓞 T) T)`.
  let dT : 𝓞 T := algebraMap (𝓞 K) (𝓞 T) d
  have hdT_coe : (algebraMap (𝓞 T) T dT : T) = algebraMap K T (algebraMap (𝓞 K) K d) := rfl
  have hdT_mul_mem : ∀ y ∈ Submodule.span (𝓞 T) ((IntermediateField.inclusion hKT) '' (I : Set K)),
      algebraMap (𝓞 T) T dT * y ∈ (algebraMap (𝓞 T) T).range := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ ↦
        algebraMap (𝓞 T) T dT * y ∈ (algebraMap (𝓞 T) T).range)
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, ha⟩ := hd_clear x hx
      refine ⟨algebraMap (𝓞 K) (𝓞 T) a, ?_⟩
      change algebraMap K T (algebraMap (𝓞 K) K a) =
        algebraMap K T (algebraMap (𝓞 K) K d) * algebraMap K T x
      rw [← map_mul, ha]
      rfl
    · exact ⟨0, by simp⟩
    · intro u v _ _ hu hv
      obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      exact ⟨a + b, by rw [map_add, ha, hb, mul_add]⟩
    · intro r u _ hu
      obtain ⟨a, ha⟩ := hu
      refine ⟨r * a, ?_⟩
      rw [map_mul, ha]
      change algebraMap (𝓞 T) T r * (algebraMap (𝓞 T) T dT * u) =
        algebraMap (𝓞 T) T dT * (algebraMap (𝓞 T) T r * u)
      ring
  obtain ⟨cO, hcO⟩ := hdT_mul_mem β (hspan.symm ▸ Submodule.subset_span (Set.mem_singleton β))
  -- Identify `J.map (algebraMap (𝓞 K) (𝓞 T)) = Ideal.span {cO}` by comparing images in `T`.
  have hmap_eq : J.map (algebraMap (𝓞 K) (𝓞 T)) = Ideal.span {cO} := by
    have hinj : Function.Injective (algebraMap (𝓞 T) T) :=
      IsFractionRing.injective (𝓞 T) T
    have himg : Submodule.map (Algebra.linearMap (𝓞 T) T) (J.map (algebraMap (𝓞 K) (𝓞 T))) =
        Submodule.map (Algebra.linearMap (𝓞 T) T) (Ideal.span {cO}) := by
      have hLHS : Submodule.map (Algebra.linearMap (𝓞 T) T) (J.map (algebraMap (𝓞 K) (𝓞 T))) =
          Submodule.span (𝓞 T) ((fun x : K ↦ algebraMap K T x) '' (dI : Set K)) := by
        rw [Ideal.map, Submodule.map_span]
        congr 1
        ext z
        simp only [Set.mem_image, SetLike.mem_coe]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨algebraMap (𝓞 K) K a, hJ_coe ▸ ⟨a, ha, rfl⟩, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          have hx' : x ∈ (J : FractionalIdeal (𝓞 K)⁰ K) := hJ_coe.symm ▸ hx
          obtain ⟨a, ha, rfl⟩ := hx'
          exact ⟨algebraMap (𝓞 K) (𝓞 T) a, ⟨a, ha, rfl⟩, rfl⟩
      have hRHS : Submodule.map (Algebra.linearMap (𝓞 T) T) (Ideal.span {cO}) =
          Submodule.span (𝓞 T) {algebraMap (𝓞 T) T dT * β} := by
        change Submodule.map (Algebra.linearMap (𝓞 T) T) (Submodule.span (𝓞 T) {cO}) = _
        rw [Submodule.map_span, Set.image_singleton]
        change Submodule.span (𝓞 T) {algebraMap (𝓞 T) T cO} = _
        rw [hcO]
      rw [hLHS, hRHS]
      have hdI_set : (fun x : K ↦ algebraMap K T x) '' (dI : Set K) =
          (fun y : T ↦ algebraMap (𝓞 T) T dT * y) '' ((IntermediateField.inclusion hKT) '' (I : Set K)) := by
        ext z
        simp only [Set.mem_image, SetLike.mem_coe]
        constructor
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨y, hy, rfl⟩ := (hmem_dI x).1 hx
          refine ⟨algebraMap K T y, ⟨y, hy, rfl⟩, ?_⟩
          rw [hdT_coe, ← map_mul]
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          refine ⟨algebraMap (𝓞 K) K d * y, (hmem_dI _).2 ⟨y, hy, rfl⟩, ?_⟩
          rw [hdT_coe, map_mul]
          rfl
      rw [hdI_set]
      have hmul_span :
          Submodule.span (𝓞 T)
              ((fun y : T ↦ algebraMap (𝓞 T) T dT * y) ''
                ((IntermediateField.inclusion hKT) '' (I : Set K))) =
            Submodule.map (LinearMap.mulLeft (𝓞 T) (algebraMap (𝓞 T) T dT))
              (Submodule.span (𝓞 T) ((IntermediateField.inclusion hKT) '' (I : Set K))) := by
        rw [Submodule.map_span]
        rfl
      rw [hmul_span, hspan, Submodule.map_span, Set.image_singleton]
      rfl
    ext a
    constructor
    · intro ha
      have hmem : algebraMap (𝓞 T) T a ∈ Submodule.map (Algebra.linearMap (𝓞 T) T) (Ideal.span {cO}) :=
        himg ▸ ⟨a, ha, rfl⟩
      obtain ⟨b, hb, hab⟩ := hmem
      exact (hinj hab) ▸ hb
    · intro ha
      have hmem : algebraMap (𝓞 T) T a ∈
          Submodule.map (Algebra.linearMap (𝓞 T) T) (J.map (algebraMap (𝓞 K) (𝓞 T))) :=
        himg.symm ▸ ⟨a, ha, rfl⟩
      obtain ⟨b, hb, hab⟩ := hmem
      exact (hinj hab) ▸ hb
  -- Take `Ideal.absNorm` of `J.map = span {cO}` and compare logarithms!
  have habs_map : (J.absNorm : ℝ) ^ Module.finrank K T =
      |(Algebra.norm ℚ (algebraMap (𝓞 T) T cO) : ℝ)| := by
    have h1 := congrArg Ideal.absNorm hmap_eq
    rw [New.Arakelov.absNorm_map_algebraMap J, Ideal.absNorm_span_singleton] at h1
    have h1R : (J.absNorm : ℝ) ^ Module.finrank K T = ((Algebra.norm ℤ cO).natAbs : ℝ) := by
      exact_mod_cast h1
    have hnorm_coe : (Algebra.norm ℚ (algebraMap (𝓞 T) T cO) : ℝ) = (Algebra.norm ℤ cO : ℝ) := by
      have hq : ((Algebra.norm ℤ cO : ℤ) : ℚ) = Algebra.norm ℚ (cO : T) :=
        Algebra.coe_norm_int cO
      exact_mod_cast hq.symm
    rw [h1R, hnorm_coe, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hdT_ne : (algebraMap (𝓞 T) T dT : T) ≠ 0 := by
    rw [hdT_coe]
    exact (map_ne_zero (algebraMap K T)).2 hdK0
  have hnm_dT_ne : |(Algebra.norm ℚ (algebraMap (𝓞 T) T dT) : ℝ)| ≠ 0 :=
    abs_ne_zero.2 (Rat.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hdT_ne))
  have hnm_β_ne : |(Algebra.norm ℚ β : ℝ)| ≠ 0 :=
    abs_ne_zero.2 (Rat.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hβ))
  have hlog_map :
      (Module.finrank K T : ℝ) * Real.log (J.absNorm : ℝ) =
        Real.log |(Algebra.norm ℚ (algebraMap (𝓞 T) T dT) : ℝ)| +
          Real.log |(Algebra.norm ℚ β : ℝ)| := by
    have h2 := congrArg Real.log habs_map
    rw [Real.log_pow, hcO, map_mul, Rat.cast_mul, abs_mul, Real.log_mul hnm_dT_ne hnm_β_ne] at h2
    exact h2
  -- Relate `log |Nm_T(dT)| / [T:ℚ] = log |Nm_K(d)| / [K:ℚ]` via `avgOverComplexEmbs_comap`.
  have h_d_scale :
      (1 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 T) T dT) : ℝ)| =
        (1 / (Module.finrank ℚ K : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 K) K d) : ℝ)| := by
    have hcomap : avgOverComplexEmbs T (fun ρ ↦ Real.log (‖ρ (algebraMap (𝓞 T) T dT)‖ ^ 2)) =
        avgOverComplexEmbs K (fun ρ ↦ Real.log (‖ρ (algebraMap (𝓞 K) K d)‖ ^ 2)) :=
      New.avgOverComplexEmbs_comap hKT (fun ρ ↦ Real.log (‖ρ (algebraMap (𝓞 K) K d)‖ ^ 2))
    have h2 :=
      calc (2 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 T) T dT) : ℝ)|
          = avgOverComplexEmbs T (fun ρ ↦ Real.log (‖ρ (algebraMap (𝓞 T) T dT)‖ ^ 2)) :=
            (ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq hdT_ne).symm
        _ = avgOverComplexEmbs K (fun ρ ↦ Real.log (‖ρ (algebraMap (𝓞 K) K d)‖ ^ 2)) := hcomap
        _ = (2 / (Module.finrank ℚ K : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 K) K d) : ℝ)| :=
            ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq hdK0
    have h2' :
        2 * ((1 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 T) T dT) : ℝ)|) =
          2 * ((1 / (Module.finrank ℚ K : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 K) K d) : ℝ)|) := by
      have hL : 2 * ((1 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 T) T dT) : ℝ)|) =
          (2 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 T) T dT) : ℝ)| := by ring
      have hR : 2 * ((1 / (Module.finrank ℚ K : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 K) K d) : ℝ)|) =
          (2 / (Module.finrank ℚ K : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 K) K d) : ℝ)| := by ring
      rw [hL, hR, h2]
    linarith
  -- Relate `J.absNorm = |Nm_K(d)| * FractionalIdeal.absNorm I`.
  have hJ_split :
      Real.log (J.absNorm : ℝ) =
        Real.log |(Algebra.norm ℚ (algebraMap (𝓞 K) K d) : ℝ)| +
          Real.log (FractionalIdeal.absNorm I : ℝ) := by
    have hq := congrArg FractionalIdeal.absNorm hJ_coe
    rw [FractionalIdeal.coeIdeal_absNorm, map_mul, FractionalIdeal.absNorm_span_singleton] at hq
    have hR : (J.absNorm : ℝ) =
        |(Algebra.norm ℚ (algebraMap (𝓞 K) K d) : ℝ)| * (FractionalIdeal.absNorm I : ℝ) := by
      exact_mod_cast hq
    have hnm_dK_ne : |(Algebra.norm ℚ (algebraMap (𝓞 K) K d) : ℝ)| ≠ 0 :=
      abs_ne_zero.2 (Rat.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hdK0))
    rw [hR, Real.log_mul hnm_dK_ne (absNorm_pos_of_ne_zero hI).ne']
  have htower : (Module.finrank ℚ T : ℝ) = (Module.finrank ℚ K : ℝ) * (Module.finrank K T : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ K T).symm
  have hK_pos : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hKT_pos : (Module.finrank K T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hdiv :
      (1 / (Module.finrank ℚ K : ℝ)) * Real.log (J.absNorm : ℝ) =
        (1 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 T) T dT) : ℝ)| +
          (1 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ β : ℝ)| := by
    have h1 := congrArg (fun x : ℝ ↦ (1 / (Module.finrank ℚ T : ℝ)) * x) hlog_map
    rw [mul_add] at h1
    have hL : (1 / (Module.finrank ℚ T : ℝ)) * ((Module.finrank K T : ℝ) * Real.log (J.absNorm : ℝ)) =
        (1 / (Module.finrank ℚ K : ℝ)) * Real.log (J.absNorm : ℝ) := by
      rw [htower]
      field_simp [hK_pos, hKT_pos]
    rw [hL] at h1
    exact h1
  rw [hJ_split, mul_add, h_d_scale] at hdiv
  linarith

end FractionalIdealBaseChange

/-! ## §2. General `MarkedPrincipalCMStage` Intrinsic-Axis Marked-Height Sum -/

section GeneralStageHeightSum

/-- Finiteness of `canonicalMarkedAxisLattice S powers hvac` for any `MarkedPrincipalCMStage`. -/
theorem markedAxisLattice_fg {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hvac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac) :
    let R := canonicalScaledReciprocity (TM := TM) S powers hvac
    letI : NumberField R.field := R.numberField
    (canonicalMarkedAxisLattice (TM := TM) S powers hvac).FG := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  let R := canonicalScaledReciprocity (TM := TM) S powers hvac
  let : NumberField R.field := R.numberField
  exact ERH.TateReciprocity.markedAxisLattice_fg _ _
    (lieLattice_fg powers.relativeDimension (canonicalChart_isLieChart S powers))

/-- Intrinsic `τ`-th marked-axis fractional ideal of `canonicalMarkedAxisLattice S powers hvac`. -/
def markedAxisFractionalIdeal {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hvac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac) (τ : P.Φ s) :
    letI : NumberField (canonicalScaledReciprocity (TM := TM) S powers hvac).field :=
      (canonicalScaledReciprocity (TM := TM) S powers hvac).numberField
    FractionalIdeal (𝓞 (canonicalScaledReciprocity (TM := TM) S powers hvac).field)⁰
      (canonicalScaledReciprocity (TM := TM) S powers hvac).field :=
  letI : NumberField (canonicalScaledReciprocity (TM := TM) S powers hvac).field :=
    (canonicalScaledReciprocity (TM := TM) S powers hvac).numberField
  axisFractionalIdeal (canonicalMarkedAxisLattice (TM := TM) S powers hvac)
    (markedAxisLattice_fg S powers hvac) τ

theorem markedAxisFractionalIdeal_ne_zero {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hvac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac) (τ : P.Φ s) :
    letI : NumberField (canonicalScaledReciprocity (TM := TM) S powers hvac).field :=
      (canonicalScaledReciprocity (TM := TM) S powers hvac).numberField
    markedAxisFractionalIdeal S powers hvac τ ≠ 0 := by
  let R := canonicalScaledReciprocity (TM := TM) S powers hvac
  let : NumberField R.field := R.numberField
  obtain ⟨T, hNFT, hRF, β, hβ0, hβ_span, -, -, -⟩ :=
    ERH.MarkedCotangent.exists_scaledReciprocity_axisGenerators_detHeight S powers
      (canonicalChart_isLieChart S powers) R
  intro h0
  have hset : { c : R.field | Pi.single τ c ∈
      ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
        (lieLattice S.principal.group (canonicalChartCoords S powers)) } = {0} := by
    ext c
    change c ∈ markedAxisFractionalIdeal S powers hvac τ ↔ c = 0
    rw [h0]
    exact FractionalIdeal.mem_zero_iff (𝓞 R.field)⁰
  have hsp := hβ_span τ
  rw [hset, Set.image_singleton, map_zero, Submodule.span_zero_singleton] at hsp
  have hβ_mem : β τ ∈ (⊥ : Submodule (𝓞 T) T) :=
    hsp ▸ Submodule.subset_span (Set.mem_singleton (β τ))
  exact hβ0 τ ((Submodule.mem_bot (𝓞 T)).1 hβ_mem)

/-- **Unconditional marked-height sum formula for ANY `MarkedPrincipalCMStage` (ZERO `h_eig`,
ZERO choice of `(T, β)`!):** -/
theorem markedPrincipalCMStage_heightSum_eq_sub_axisNorm
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hvac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac) :
    letI : NumberField (canonicalScaledReciprocity (TM := TM) S powers hvac).field :=
      (canonicalScaledReciprocity (TM := TM) S powers hvac).numberField
    ∑ τ : P.Φ s,
        avgOverComplexEmbs (canonicalScaledReciprocity (TM := TM) S powers hvac).field
          (fun emb ↦ Real.log (‖(canonicalScaledReciprocity (TM := TM) S powers hvac).scale emb τ‖ ^ 2)) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s -
        (2 / (Module.finrank ℚ (canonicalScaledReciprocity (TM := TM) S powers hvac).field : ℝ)) *
          ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ) := by
  let R := canonicalScaledReciprocity (TM := TM) S powers hvac
  let : NumberField R.field := R.numberField
  obtain ⟨T, hNFT, hRF, β, hβ0, hβ_span, -, hdet_R, -⟩ :=
    ERH.MarkedCotangent.exists_scaledReciprocity_axisGenerators_detHeight S powers
      (canonicalChart_isLieChart S powers) R
  have hprod_log :
      (2 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (∏ τ : P.Φ s, β τ) : ℝ)| =
        (2 / (Module.finrank ℚ R.field : ℝ)) *
          ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ) := by
    have hsplit_prod :
        Real.log |(Algebra.norm ℚ (∏ τ : P.Φ s, β τ) : ℝ)| =
          ∑ τ : P.Φ s, Real.log |(Algebra.norm ℚ (β τ) : ℝ)| := by
      rw [map_prod, Rat.cast_prod, Finset.abs_prod,
        Real.log_prod fun τ _ ↦ abs_ne_zero.2 (Rat.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 (hβ0 τ)))]
    rw [hsplit_prod, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hterm := log_absNorm_gen_div_finrank_eq_log_fractionalIdeal_absNorm hRF
      (markedAxisFractionalIdeal_ne_zero S powers hvac τ) (hβ0 τ) (hβ_span τ)
    have hL : (2 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (β τ) : ℝ)| =
        2 * ((1 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (β τ) : ℝ)|) := by ring
    have hR : (2 / (Module.finrank ℚ R.field : ℝ)) *
          Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ) =
        2 * ((1 / (Module.finrank ℚ R.field : ℝ)) *
          Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ)) := by ring
    rw [hL, hR, hterm]
  rw [hdet_R, hprod_log]

/-- **Exact `↔` characterization of flagship `hμ_det` for ANY `MarkedPrincipalCMStage`:** -/
theorem markedPrincipalCMStage_detHeight_iff
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hvac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac) :
    letI : NumberField (canonicalScaledReciprocity (TM := TM) S powers hvac).field :=
      (canonicalScaledReciprocity (TM := TM) S powers hvac).numberField
    (∑ τ : P.Φ s,
        avgOverComplexEmbs (canonicalScaledReciprocity (TM := TM) S powers hvac).field
          (fun emb ↦ Real.log (‖(canonicalScaledReciprocity (TM := TM) S powers hvac).scale emb τ‖ ^ 2)) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s) ↔
    ∏ τ : P.Φ s, (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ) = 1 := by
  let R := canonicalScaledReciprocity (TM := TM) S powers hvac
  let : NumberField R.field := R.numberField
  have hsum := markedPrincipalCMStage_heightSum_eq_sub_axisNorm S powers hvac
  have hpos_all (τ : P.Φ s) :
      (0 : ℝ) < (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ) :=
    absNorm_pos_of_ne_zero (markedAxisFractionalIdeal_ne_zero S powers hvac τ)
  have hprod_pos :
      (0 : ℝ) < ∏ τ : P.Φ s, (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ) :=
    Finset.prod_pos fun τ _ ↦ hpos_all τ
  have hlog_prod :
      ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ) =
        Real.log (∏ τ : P.Φ s, (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ)) :=
    (Real.log_prod fun τ _ ↦ (hpos_all τ).ne').symm
  have hdeg_pos : (0 : ℝ) < 2 / (Module.finrank ℚ R.field : ℝ) :=
    div_pos two_pos (Nat.cast_pos.2 Module.finrank_pos)
  rw [hsum, hlog_prod]
  constructor
  · intro hEq
    have hzero : (2 / (Module.finrank ℚ R.field : ℝ)) *
        Real.log (∏ τ : P.Φ s, (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ)) = 0 := by
      linarith
    have hlog0 : Real.log (∏ τ : P.Φ s, (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ)) = 0 :=
      (mul_eq_zero.1 hzero).resolve_left hdeg_pos.ne'
    exact ((Real.log_eq_zero.1 hlog0).resolve_left hprod_pos.ne').resolve_right (by linarith)
  · intro hprod1
    rw [hprod1, Real.log_one, mul_zero, sub_zero]

/-- **Integral-axes lower bound & sharpness (`D2` → `≥`, equality ↔ `h_eig`) on ANY
`MarkedPrincipalCMStage`:** -/
theorem markedPrincipalCMStage_heightSum_ge_of_integral_axes
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hvac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac)
    (h_int :
      letI : NumberField (canonicalScaledReciprocity (TM := TM) S powers hvac).field :=
        (canonicalScaledReciprocity (TM := TM) S powers hvac).numberField
      ∀ τ : P.Φ s,
        Pi.single τ (1 : (canonicalScaledReciprocity (TM := TM) S powers hvac).field) ∈
          canonicalMarkedAxisLattice (TM := TM) S powers hvac) :
    letI : NumberField (canonicalScaledReciprocity (TM := TM) S powers hvac).field :=
      (canonicalScaledReciprocity (TM := TM) S powers hvac).numberField
    (2 * (Module.finrank P.F (P.E s) : ℝ) *
        (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
      ERH.MarkedCotangent.stageDiscrCorrection P s ≤
        ∑ τ : P.Φ s,
          avgOverComplexEmbs (canonicalScaledReciprocity (TM := TM) S powers hvac).field
            (fun emb ↦ Real.log (‖(canonicalScaledReciprocity (TM := TM) S powers hvac).scale emb τ‖ ^ 2))) ∧
    ((∑ τ : P.Φ s,
        avgOverComplexEmbs (canonicalScaledReciprocity (TM := TM) S powers hvac).field
          (fun emb ↦ Real.log (‖(canonicalScaledReciprocity (TM := TM) S powers hvac).scale emb τ‖ ^ 2)) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s) ↔
      ∀ (τ : P.Φ s) (y : (canonicalScaledReciprocity (TM := TM) S powers hvac).field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := TM) S powers hvac ↔
          y ∈ (algebraMap (𝓞 (canonicalScaledReciprocity (TM := TM) S powers hvac).field)
            (canonicalScaledReciprocity (TM := TM) S powers hvac).field).range) := by
  let R := canonicalScaledReciprocity (TM := TM) S powers hvac
  let : NumberField R.field := R.numberField
  have hone_le (τ : P.Φ s) :
      (1 : FractionalIdeal (𝓞 R.field)⁰ R.field) ≤ markedAxisFractionalIdeal S powers hvac τ := by
    intro x hx
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 R.field)⁰).1 hx
    have hsm : r • (1 : R.field) ∈ markedAxisFractionalIdeal S powers hvac τ :=
      (markedAxisFractionalIdeal S powers hvac τ).coeToSubmodule.smul_mem r (h_int τ)
    simpa [Algebra.smul_def] using hsm
  have hle_one (τ : P.Φ s) :
      (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ) ≤ 1 :=
    absNorm_le_one_of_one_le (hone_le τ)
  have hpos (τ : P.Φ s) :
      (0 : ℝ) < (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ) :=
    absNorm_pos_of_ne_zero (markedAxisFractionalIdeal_ne_zero S powers hvac τ)
  have hlog_le (τ : P.Φ s) :
      Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ) ≤ 0 :=
    Real.log_nonpos (hpos τ).le (hle_one τ)
  have hsum_le :
      ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ) ≤ 0 :=
    Finset.sum_nonpos fun τ _ ↦ hlog_le τ
  have hdeg_pos : (0 : ℝ) ≤ 2 / (Module.finrank ℚ R.field : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · rw [markedPrincipalCMStage_heightSum_eq_sub_axisNorm S powers hvac]
    have hmul : (2 / (Module.finrank ℚ R.field : ℝ)) *
        ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hdeg_pos hsum_le
    linarith
  · rw [markedPrincipalCMStage_detHeight_iff S powers hvac]
    constructor
    · intro hprod1 τ
      have hterm1 : (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ) = 1 := by
        by_contra hne
        have hlt : (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ) < 1 :=
          lt_of_le_of_ne (hle_one τ) hne
        have hprod_lt :
            ∏ σ : P.Φ s, (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac σ) : ℝ) < 1 := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ)]
          have hrest_pos : 0 < ∏ σ ∈ Finset.univ.erase τ,
              (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac σ) : ℝ) :=
            Finset.prod_pos fun σ _ ↦ hpos σ
          have hrest_le : ∏ σ ∈ Finset.univ.erase τ,
              (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac σ) : ℝ) ≤ 1 := by
            rw [← Real.log_nonpos_iff hrest_pos.le,
              Real.log_prod fun σ _ ↦ (hpos σ).ne']
            exact Finset.sum_nonpos fun σ _ ↦ hlog_le σ
          nlinarith
        linarith
      exact (axisFractionalIdeal_eq_one_iff _ _ τ).1
        (eq_one_of_one_le_of_absNorm_eq_one (hone_le τ) hterm1)
    · intro h_eig
      refine Finset.prod_eq_one fun τ _ ↦ ?_
      have h1 : markedAxisFractionalIdeal S powers hvac τ = 1 :=
        (axisFractionalIdeal_eq_one_iff _ _ τ).2 (h_eig τ)
      rw [h1, FractionalIdeal.absNorm_one, Rat.cast_one]

end GeneralStageHeightSum

/-! ## §3. Exact M0 Marked-Height Sum on `ERH.canonicalCMStageOver` & `ERH.JointStageRealization` -/

section M0HeightSum

/-- The M0 endpoint compositum field `ERH.canonicalCMStageField P s ⊔ TM.K` (matching
`EndpointInputs.lean:302–309`). -/
abbrev stageField (P : Parameters k) (s : ℕ) (TM : ERH.ThetaModel P s) : IntermediateField ℚ ℂ :=
  ERH.canonicalCMStageField P s ⊔ TM.K

instance stageField_numberField (P : Parameters k) (s : ℕ) (TM : ERH.ThetaModel P s) :
    NumberField (stageField P s TM) :=
  { to_finiteDimensional :=
      IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) TM.K }

/-- The M0 extended theta model on `stageField P s TM` (preserving `s_upper`, `F_vac`, and `v = 1`
definitionally). -/
abbrev stageThetaModel {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s) (hv : TM.v = 1) :
    ERH.ThetaModel P s :=
  TM.extendField_of_v_eq_one hv (stageField P s TM) le_sup_right

/-- The agreed M0 physical stage `ERH.canonicalCMStageOver P s (stageField P s TM) le_sup_left`. -/
abbrev stageOver (P : Parameters k) (s : ℕ) (TM : ERH.ThetaModel P s) :
    MarkedPrincipalCMStage P s (stageField P s TM) :=
  ERH.canonicalCMStageOver P s (stageField P s TM) le_sup_left

/-- Unconditional `HasMarkedThetaPowers` on `stageOver P s TM`. -/
theorem stageOver_powers (P : Parameters k) (s : ℕ) (TM : ERH.ThetaModel P s) :
    HasMarkedThetaPowers (E := P.E s) (stageOver P s TM).principal (stageOver P s TM).uniformisation :=
  ERH.canonicalCMStageOver_powers P s (stageField P s TM) le_sup_left

/-- Transported vacuum section equality `hvac` on `stageOver P s TM`. -/
theorem stageOver_hvac {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s) (hv : TM.v = 1)
    (hvac : (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
      TM.F_vac) :
    (stageOver P s TM).chart.sectionFunction (stageOver P s TM).principal.section =
      (stageThetaModel TM hv).F_vac :=
  (ERH.canonicalCMStageOver_sectionFunction_eq P s (stageField P s TM) le_sup_left).symm.trans hvac

/-- The canonical model-defined `ScaledReciprocity` on the agreed M0 realization `stageOver P s TM`. -/
abbrev stageReciprocity {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s) (hv : TM.v = 1)
    (hvac : (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
      TM.F_vac) :
    (stageOver P s TM).ScaledReciprocity (TM := stageThetaModel TM hv)
      (canonicalChartCoords (stageOver P s TM) (stageOver_powers P s TM)) :=
  canonicalScaledReciprocity (TM := stageThetaModel TM hv) (stageOver P s TM)
    (stageOver_powers P s TM) (stageOver_hvac TM hv hvac)

/-- The canonical model-defined log-scale table `emb ↦ τ ↦ log ‖R.scale emb τ‖²` on M0 `stageOver`. -/
abbrev stageLogScale {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s) (hv : TM.v = 1)
    (hvac : (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
      TM.F_vac)
    (emb : (stageReciprocity TM hv hvac).field →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ :=
  Real.log (‖(stageReciprocity TM hv hvac).scale emb τ‖ ^ 2)

/-- **Intrinsic `τ`-th marked-axis fractional ideal** of `canonicalMarkedAxisLattice` over
`R.field` on the agreed M0 realization `ERH.canonicalCMStageOver` (independent of any choice of
principalizing extension `T` or generators `β`!). -/
abbrev canonicalAxisIdeal {P : Parameters k} {s : ℕ}
    (TM : ERH.ThetaModel P s) (hv : TM.v = 1)
    (hvac : (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
      TM.F_vac) (τ : P.Φ s) :
    letI : NumberField (stageReciprocity TM hv hvac).field :=
      (stageReciprocity TM hv hvac).numberField
    FractionalIdeal (𝓞 (stageReciprocity TM hv hvac).field)⁰
      (stageReciprocity TM hv hvac).field :=
  markedAxisFractionalIdeal (TM := stageThetaModel TM hv) (stageOver P s TM)
    (stageOver_powers P s TM) (stageOver_hvac TM hv hvac) τ

theorem canonicalAxisIdeal_ne_zero {P : Parameters k} {s : ℕ}
    (TM : ERH.ThetaModel P s) (hv : TM.v = 1)
    (hvac : (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
      TM.F_vac) (τ : P.Φ s) :
    letI : NumberField (stageReciprocity TM hv hvac).field :=
      (stageReciprocity TM hv hvac).numberField
    canonicalAxisIdeal TM hv hvac τ ≠ 0 :=
  markedAxisFractionalIdeal_ne_zero (TM := stageThetaModel TM hv) (stageOver P s TM)
    (stageOver_powers P s TM) (stageOver_hvac TM hv hvac) τ

/-- **UNCONDITIONAL M0 Marked-Height Sum Identity (`EF-PLAN-002 · C-HEIGHT-SUM`, ZERO `h_eig`,
ZERO `h_const`, ZERO `hAvg`, ZERO choice of `(T, β)`!):**
consumes `carbon-4`'s `YuanZhangScaledBridge.exists_scaledReciprocity_axisGenerators_detHeight`,
`erh-14`'s `New.Arakelov.faltingsHeight`, and `ERH.bottomCMModelFamily P` to prove the exact
marked-height sum on the agreed M0 realization `ERH.canonicalCMStageOver`. -/
theorem canonicalCMStageOver_heightSum_eq_sub_axisNorm
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s) (hv : TM.v = 1)
    (hvac : (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
      TM.F_vac) :
    letI : NumberField (stageReciprocity TM hv hvac).field :=
      (stageReciprocity TM hv hvac).numberField
    ∑ τ : P.Φ s,
        avgOverComplexEmbs (stageReciprocity TM hv hvac).field
          (fun emb ↦ stageLogScale TM hv hvac emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s -
        (2 / (Module.finrank ℚ (stageReciprocity TM hv hvac).field : ℝ)) *
          ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (canonicalAxisIdeal TM hv hvac τ) : ℝ) :=
  markedPrincipalCMStage_heightSum_eq_sub_axisNorm (TM := stageThetaModel TM hv)
    (stageOver P s TM) (stageOver_powers P s TM) (stageOver_hvac TM hv hvac)

/-- **EXACT `↔` Characterization of Flagship `hμ_det` (`C/END-22`) on M0 `ERH.canonicalCMStageOver`:**
the marked-height sum of the model-defined table `stageLogScale` equals
`2 * [P.E s : P.F] * (ERH.bottomCMModelFamily P).height Φ_vac + stageDiscrCorrection P s`
**IF AND ONLY IF** `∏ τ, (FractionalIdeal.absNorm (canonicalAxisIdeal τ) : ℝ) = 1`! -/
theorem canonicalCMStageOver_detHeight_iff
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s) (hv : TM.v = 1)
    (hvac : (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
      TM.F_vac) :
    letI : NumberField (stageReciprocity TM hv hvac).field :=
      (stageReciprocity TM hv hvac).numberField
    (∑ τ : P.Φ s,
        avgOverComplexEmbs (stageReciprocity TM hv hvac).field
          (fun emb ↦ stageLogScale TM hv hvac emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s) ↔
    ∏ τ : P.Φ s, (FractionalIdeal.absNorm (canonicalAxisIdeal TM hv hvac τ) : ℝ) = 1 :=
  markedPrincipalCMStage_detHeight_iff (TM := stageThetaModel TM hv)
    (stageOver P s TM) (stageOver_powers P s TM) (stageOver_hvac TM hv hvac)

/-- **Sharp `h_eig`-FREE M0 `hμ_det` supplier (`C-HEIGHT-SUM`):**
proves flagship `hμ_det` on M0 `ERH.canonicalCMStageOver` directly from
`∏ τ, (FractionalIdeal.absNorm (canonicalAxisIdeal τ) : ℝ) = 1` (strictly weaker than `h_eig` and
requiring ZERO class-group principalization over `R.field`!). -/
theorem canonicalCMStageOver_detHeight_of_axisIdeal_prod_norm_eq_one
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s) (hv : TM.v = 1)
    (hvac : (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
      TM.F_vac)
    (h_prod :
      letI : NumberField (stageReciprocity TM hv hvac).field :=
        (stageReciprocity TM hv hvac).numberField
      ∏ τ : P.Φ s, (FractionalIdeal.absNorm (canonicalAxisIdeal TM hv hvac τ) : ℝ) = 1) :
    letI : NumberField (stageReciprocity TM hv hvac).field :=
      (stageReciprocity TM hv hvac).numberField
    ∑ τ : P.Φ s,
        avgOverComplexEmbs (stageReciprocity TM hv hvac).field
          (fun emb ↦ stageLogScale TM hv hvac emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s :=
  (canonicalCMStageOver_detHeight_iff TM hv hvac).2 h_prod

/-- **M0 `hμ_det` supplier from marked-axis primitivity `h_eig` (`M-TANGENT`):**
1-line specialization of `canonicalCMStageOver_detHeight_of_axisIdeal_prod_norm_eq_one`. -/
theorem canonicalCMStageOver_detHeight_of_h_eig
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s) (hv : TM.v = 1)
    (hvac : (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
      TM.F_vac)
    (h_eig :
      letI : NumberField (stageReciprocity TM hv hvac).field :=
        (stageReciprocity TM hv hvac).numberField
      ∀ (τ : P.Φ s) (y : (stageReciprocity TM hv hvac).field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := stageThetaModel TM hv) (stageOver P s TM)
          (stageOver_powers P s TM) (stageOver_hvac TM hv hvac) ↔
          y ∈ (algebraMap (𝓞 (stageReciprocity TM hv hvac).field)
            (stageReciprocity TM hv hvac).field).range) :
    letI : NumberField (stageReciprocity TM hv hvac).field :=
      (stageReciprocity TM hv hvac).numberField
    ∑ τ : P.Φ s,
        avgOverComplexEmbs (stageReciprocity TM hv hvac).field
          (fun emb ↦ stageLogScale TM hv hvac emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s := by
  let : NumberField (stageReciprocity TM hv hvac).field :=
    (stageReciprocity TM hv hvac).numberField
  refine canonicalCMStageOver_detHeight_of_axisIdeal_prod_norm_eq_one TM hv hvac ?_
  refine Finset.prod_eq_one fun τ _ ↦ ?_
  have h1 : canonicalAxisIdeal TM hv hvac τ = 1 :=
    (axisFractionalIdeal_eq_one_iff _ _ τ).2 (h_eig τ)
  rw [h1, FractionalIdeal.absNorm_one, Rat.cast_one]

/-- **Integral-axes lower bound & sharpness (`D2` → `≥`, equality ↔ `h_eig`) on M0 `canonicalCMStageOver`:** -/
theorem canonicalCMStageOver_heightSum_ge_of_integral_axes
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s) (hv : TM.v = 1)
    (hvac : (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
      TM.F_vac)
    (h_int :
      letI : NumberField (stageReciprocity TM hv hvac).field :=
        (stageReciprocity TM hv hvac).numberField
      ∀ τ : P.Φ s,
        Pi.single τ (1 : (stageReciprocity TM hv hvac).field) ∈
          canonicalMarkedAxisLattice (TM := stageThetaModel TM hv) (stageOver P s TM)
            (stageOver_powers P s TM) (stageOver_hvac TM hv hvac)) :
    letI : NumberField (stageReciprocity TM hv hvac).field :=
      (stageReciprocity TM hv hvac).numberField
    (2 * (Module.finrank P.F (P.E s) : ℝ) *
        (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
      ERH.MarkedCotangent.stageDiscrCorrection P s ≤
        ∑ τ : P.Φ s,
          avgOverComplexEmbs (stageReciprocity TM hv hvac).field
            (fun emb ↦ stageLogScale TM hv hvac emb τ)) ∧
    ((∑ τ : P.Φ s,
        avgOverComplexEmbs (stageReciprocity TM hv hvac).field
          (fun emb ↦ stageLogScale TM hv hvac emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s) ↔
      ∀ (τ : P.Φ s) (y : (stageReciprocity TM hv hvac).field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := stageThetaModel TM hv) (stageOver P s TM)
          (stageOver_powers P s TM) (stageOver_hvac TM hv hvac) ↔
          y ∈ (algebraMap (𝓞 (stageReciprocity TM hv hvac).field)
            (stageReciprocity TM hv hvac).field).range) :=
  markedPrincipalCMStage_heightSum_ge_of_integral_axes (TM := stageThetaModel TM hv)
    (stageOver P s TM) (stageOver_powers P s TM) (stageOver_hvac TM hv hvac) h_int

/-- **UNCONDITIONAL M0 axis-normalized height sum (`ZERO h_eig`!):**
specializes `carbon-4`'s `YuanZhangScaledBridge.exists_scaledReciprocity_axisGenerators_detHeight`
directly onto the agreed M0 stage `ERH.canonicalCMStageOver P s (stageField P s TM) le_sup_left`. -/
theorem canonicalCMStageOver_exists_axisNormalized_detHeight
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s) (hv : TM.v = 1)
    (hvac : (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
      TM.F_vac) :
    letI : NumberField (stageReciprocity TM hv hvac).field :=
      (stageReciprocity TM hv hvac).numberField
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (hRF : (stageReciprocity TM hv hvac).field ≤ T)
      (β : P.Φ s → T),
      (∀ τ, β τ ≠ 0) ∧
      (∀ τ, Submodule.span (𝓞 T)
          ((IntermediateField.inclusion hRF) '' (canonicalAxisIdeal TM hv hvac τ : Set _)) =
          Submodule.span (𝓞 T) {β τ}) ∧
      (∑ τ : P.Φ s, avgOverComplexEmbs T (fun ρ' ↦
          Real.log (‖ρ' (β τ) *
            (stageReciprocity TM hv hvac).scale (ρ'.comp (IntermediateField.inclusion hRF)) τ‖ ^ 2)) =
        2 * (Module.finrank P.F (P.E s) : ℝ) *
            (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
          ERH.MarkedCotangent.stageDiscrCorrection P s) := by
  let : NumberField (stageReciprocity TM hv hvac).field :=
    (stageReciprocity TM hv hvac).numberField
  obtain ⟨T, hNFT, hRF, β, hβ0, hβ_span, -, -, hdet_prim⟩ :=
    ERH.MarkedCotangent.exists_scaledReciprocity_axisGenerators_detHeight (TM := stageThetaModel TM hv)
      (stageOver P s TM) (stageOver_powers P s TM)
      (canonicalChart_isLieChart (stageOver P s TM) (stageOver_powers P s TM))
      (stageReciprocity TM hv hvac)
  exact ⟨T, hNFT, hRF, β, hβ0, hβ_span, hdet_prim⟩

/-- **Unconditional marked-height sum formula on `carbon-24`'s `ERH.JointStageRealization P s`:** -/
theorem jointStageRealization_heightSum_eq_sub_axisNorm
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    letI : NumberField (stageReciprocity JR.model JR.v_eq_one JR.hvac).field :=
      (stageReciprocity JR.model JR.v_eq_one JR.hvac).numberField
    ∑ τ : P.Φ s,
        avgOverComplexEmbs (stageReciprocity JR.model JR.v_eq_one JR.hvac).field
          (fun emb ↦ stageLogScale JR.model JR.v_eq_one JR.hvac emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s -
        (2 / (Module.finrank ℚ (stageReciprocity JR.model JR.v_eq_one JR.hvac).field : ℝ)) *
          ∑ τ : P.Φ s,
            Real.log (FractionalIdeal.absNorm (canonicalAxisIdeal JR.model JR.v_eq_one JR.hvac τ) : ℝ) :=
  canonicalCMStageOver_heightSum_eq_sub_axisNorm JR.model JR.v_eq_one JR.hvac

/-- **Exact `↔` characterization of flagship `hμ_det` on `carbon-24`'s `ERH.JointStageRealization P s`:** -/
theorem jointStageRealization_detHeight_iff
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    letI : NumberField (stageReciprocity JR.model JR.v_eq_one JR.hvac).field :=
      (stageReciprocity JR.model JR.v_eq_one JR.hvac).numberField
    (∑ τ : P.Φ s,
        avgOverComplexEmbs (stageReciprocity JR.model JR.v_eq_one JR.hvac).field
          (fun emb ↦ stageLogScale JR.model JR.v_eq_one JR.hvac emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s) ↔
    ∏ τ : P.Φ s, (FractionalIdeal.absNorm (canonicalAxisIdeal JR.model JR.v_eq_one JR.hvac τ) : ℝ) = 1 :=
  canonicalCMStageOver_detHeight_iff JR.model JR.v_eq_one JR.hvac

/-- **Sharp `h_eig`-FREE M1 `hμ_det` supplier on `ERH.JointStageRealization P s`:** -/
theorem jointStageRealization_detHeight_of_axisIdeal_prod_norm_eq_one
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_prod :
      letI : NumberField (stageReciprocity JR.model JR.v_eq_one JR.hvac).field :=
        (stageReciprocity JR.model JR.v_eq_one JR.hvac).numberField
      ∏ τ : P.Φ s, (FractionalIdeal.absNorm (canonicalAxisIdeal JR.model JR.v_eq_one JR.hvac τ) : ℝ) = 1) :
    letI : NumberField (stageReciprocity JR.model JR.v_eq_one JR.hvac).field :=
      (stageReciprocity JR.model JR.v_eq_one JR.hvac).numberField
    ∑ τ : P.Φ s,
        avgOverComplexEmbs (stageReciprocity JR.model JR.v_eq_one JR.hvac).field
          (fun emb ↦ stageLogScale JR.model JR.v_eq_one JR.hvac emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s :=
  (jointStageRealization_detHeight_iff JR).2 h_prod

/-- **Integral-axes lower bound & sharpness (`D2` → `≥`, equality ↔ `h_eig`) on `ERH.JointStageRealization P s`:** -/
theorem jointStageRealization_heightSum_ge_of_integral_axes
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_int :
      letI : NumberField (stageReciprocity JR.model JR.v_eq_one JR.hvac).field :=
        (stageReciprocity JR.model JR.v_eq_one JR.hvac).numberField
      ∀ τ : P.Φ s,
        Pi.single τ (1 : (stageReciprocity JR.model JR.v_eq_one JR.hvac).field) ∈
          canonicalMarkedAxisLattice (TM := stageThetaModel JR.model JR.v_eq_one)
            (stageOver P s JR.model) (stageOver_powers P s JR.model)
            (stageOver_hvac JR.model JR.v_eq_one JR.hvac)) :
    letI : NumberField (stageReciprocity JR.model JR.v_eq_one JR.hvac).field :=
      (stageReciprocity JR.model JR.v_eq_one JR.hvac).numberField
    (2 * (Module.finrank P.F (P.E s) : ℝ) *
        (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
      ERH.MarkedCotangent.stageDiscrCorrection P s ≤
        ∑ τ : P.Φ s,
          avgOverComplexEmbs (stageReciprocity JR.model JR.v_eq_one JR.hvac).field
            (fun emb ↦ stageLogScale JR.model JR.v_eq_one JR.hvac emb τ)) ∧
    ((∑ τ : P.Φ s,
        avgOverComplexEmbs (stageReciprocity JR.model JR.v_eq_one JR.hvac).field
          (fun emb ↦ stageLogScale JR.model JR.v_eq_one JR.hvac emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s) ↔
      ∀ (τ : P.Φ s) (y : (stageReciprocity JR.model JR.v_eq_one JR.hvac).field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := stageThetaModel JR.model JR.v_eq_one)
          (stageOver P s JR.model) (stageOver_powers P s JR.model)
          (stageOver_hvac JR.model JR.v_eq_one JR.hvac) ↔
          y ∈ (algebraMap (𝓞 (stageReciprocity JR.model JR.v_eq_one JR.hvac).field)
            (stageReciprocity JR.model JR.v_eq_one JR.hvac).field).range) :=
  canonicalCMStageOver_heightSum_ge_of_integral_axes JR.model JR.v_eq_one JR.hvac h_int

/-- **Direct M1 `JR.modelStage` `ScaledReciprocity`** (ZERO `⊔` compositum — matches `carbon-7`
Wave 32 `EndpointInputs.lean:322–340` & `carbon-1` `h_eig_modelStage_of_jointStageRealization_primitive_X_columns`
verbatim!). -/
abbrev modelStageReciprocity {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    JR.modelStage.ScaledReciprocity (TM := JR.model)
      (canonicalChartCoords JR.modelStage JR.modelStage_powers) :=
  canonicalScaledReciprocity (TM := JR.model) JR.modelStage JR.modelStage_powers JR.hvac_modelStage

/-- **Direct M1 `JR.modelStage` log-scale table `emb ↦ τ ↦ log ‖R.scale emb τ‖²`:** -/
abbrev modelStageLogScale {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (emb : (modelStageReciprocity JR).field →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ :=
  Real.log (‖(modelStageReciprocity JR).scale emb τ‖ ^ 2)

/-- **Direct M1 `JR.modelStage` intrinsic `τ`-th marked-axis fractional ideal** (ZERO `⊔` compositum!). -/
abbrev modelStageAxisIdeal {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (τ : P.Φ s) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    FractionalIdeal (𝓞 (modelStageReciprocity JR).field)⁰ (modelStageReciprocity JR).field :=
  markedAxisFractionalIdeal (TM := JR.model) JR.modelStage JR.modelStage_powers JR.hvac_modelStage τ

/-- **Unconditional direct M1 `JR.modelStage` marked-height sum formula (ZERO `h_eig`, ZERO `⊔`!):** -/
theorem modelStage_heightSum_eq_sub_axisNorm
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    ∑ τ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity JR).field
          (fun emb ↦ modelStageLogScale JR emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s -
        (2 / (Module.finrank ℚ (modelStageReciprocity JR).field : ℝ)) *
          ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (modelStageAxisIdeal JR τ) : ℝ) :=
  markedPrincipalCMStage_heightSum_eq_sub_axisNorm (TM := JR.model)
    JR.modelStage JR.modelStage_powers JR.hvac_modelStage

/-- **Exact `↔` characterization of flagship `hμ_det` directly on M1 `JR.modelStage`:** -/
theorem modelStage_detHeight_iff
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    (∑ τ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity JR).field
          (fun emb ↦ modelStageLogScale JR emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s) ↔
    ∏ τ : P.Φ s, (FractionalIdeal.absNorm (modelStageAxisIdeal JR τ) : ℝ) = 1 :=
  markedPrincipalCMStage_detHeight_iff (TM := JR.model)
    JR.modelStage JR.modelStage_powers JR.hvac_modelStage

/-- **Sharp `h_eig`-FREE M1 `JR.modelStage` `hμ_det` supplier:** -/
theorem modelStage_detHeight_of_axisIdeal_prod_norm_eq_one
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_prod :
      letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
      ∏ τ : P.Φ s, (FractionalIdeal.absNorm (modelStageAxisIdeal JR τ) : ℝ) = 1) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    ∑ τ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity JR).field
          (fun emb ↦ modelStageLogScale JR emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s :=
  (modelStage_detHeight_iff JR).2 h_prod

/-- **M1 `JR.modelStage` `hμ_det` supplier from marked-axis primitivity `h_eig` (`M-TANGENT`):** -/
theorem modelStage_detHeight_of_h_eig
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_eig :
      letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
      ∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
          JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
          y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
            (modelStageReciprocity JR).field).range) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    ∑ τ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity JR).field
          (fun emb ↦ modelStageLogScale JR emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s := by
  let : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
  refine modelStage_detHeight_of_axisIdeal_prod_norm_eq_one JR ?_
  refine Finset.prod_eq_one fun τ _ ↦ ?_
  have h1 : modelStageAxisIdeal JR τ = 1 := (axisFractionalIdeal_eq_one_iff _ _ τ).2 (h_eig τ)
  rw [h1, FractionalIdeal.absNorm_one, Rat.cast_one]

/-- **Integral-axes lower bound & sharpness (`D2` → `≥`, equality ↔ `h_eig`) directly on M1 `JR.modelStage`:** -/
theorem modelStage_heightSum_ge_of_integral_axes
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_int :
      letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
      ∀ τ : P.Φ s,
        Pi.single τ (1 : (modelStageReciprocity JR).field) ∈
          canonicalMarkedAxisLattice (TM := JR.model)
            JR.modelStage JR.modelStage_powers JR.hvac_modelStage) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    (2 * (Module.finrank P.F (P.E s) : ℝ) *
        (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
      ERH.MarkedCotangent.stageDiscrCorrection P s ≤
        ∑ τ : P.Φ s,
          avgOverComplexEmbs (modelStageReciprocity JR).field
            (fun emb ↦ modelStageLogScale JR emb τ)) ∧
    ((∑ τ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity JR).field
          (fun emb ↦ modelStageLogScale JR emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s) ↔
      ∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
          JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
          y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
            (modelStageReciprocity JR).field).range) :=
  markedPrincipalCMStage_heightSum_ge_of_integral_axes (TM := JR.model)
    JR.modelStage JR.modelStage_powers JR.hvac_modelStage h_int

end M0HeightSum

/-! ## §4. Direct `C-HEIGHT-SUM → C-CONJ-ASSEMBLE` (`carbon-5`) Endpoint Payload Suppliers -/

section ConjugateAssemblySuppliers

/-- **`EF-PLAN-002 · C-HEIGHT-SUM → C-CONJ-ASSEMBLE` (`carbon-5`) supplier for `h_conj_yz`
(`EndpointInputs.lean:311–324`):**
on the agreed M0 realization `ERH.canonicalCMStageOver`, outputs the exact 3-part `h_conj_yz P`
conjunction on the **model-defined table** `(stageReciprocity ...).field` / `stageLogScale` from:
1. `h_axis_norm`: `∏ τ, (FractionalIdeal.absNorm (canonicalAxisIdeal τ) : ℝ) = 1` (strictly weaker
   than `h_eig`, ZERO principalization over `R.field` needed!), and
2. `h_const`: scale constancy on `stageLogScale` (explicit premise from `carbon-21` `C-HEIGHT-SCALE`,
   zero constancy duplicated here!). -/
theorem conj_yz_of_canonicalCMStageOver_of_axisProdNorm_and_constancy
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    {s₁ : ℕ}
    (h_axis_norm : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (stageReciprocity (TM s) (hv s) (hvac s)).field :=
        (stageReciprocity (TM s) (hv s) (hvac s)).numberField
      ∏ τ : P.Φ s, (FractionalIdeal.absNorm (canonicalAxisIdeal (TM s) (hv s) (hvac s) τ) : ℝ) = 1)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (stageReciprocity (TM s) (hv s) (hvac s)).field :=
        (stageReciprocity (TM s) (hv s) (hvac s)).numberField
      ∀ τ₁ τ₂ : P.Φ s,
        avgOverComplexEmbs (stageReciprocity (TM s) (hv s) (hvac s)).field
            (fun emb ↦ stageLogScale (TM s) (hv s) (hvac s) emb τ₁) =
          avgOverComplexEmbs (stageReciprocity (TM s) (hv s) (hvac s)).field
            (fun emb ↦ stageLogScale (TM s) (hv s) (hvac s) emb τ₂)) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) :=
  ⟨fun s ↦ (stageReciprocity (TM s) (hv s) (hvac s)).field,
   fun s ↦ (stageReciprocity (TM s) (hv s) (hvac s)).numberField,
   fun s ↦ stageLogScale (TM s) (hv s) (hvac s),
   s₁,
   fun s hs τ₁ τ₂ ↦ h_const s hs τ₁ τ₂,
   fun s hs ↦ canonicalCMStageOver_detHeight_of_axisIdeal_prod_norm_eq_one
     (TM s) (hv s) (hvac s) (h_axis_norm s hs),
   fun s _ ↦ (stageReciprocity (TM s) (hv s) (hvac s)).raw⟩

/-- **End-to-end M0 `ERH.HasOneSidedConjugateDatum` caller (`C-HEIGHT-SUM → C-CONJ-ASSEMBLE`):**
combines `conj_yz_of_canonicalCMStageOver_of_axisProdNorm_and_constancy`,
`YuanZhangMarkedBridge.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight`
(consuming `erh-1`'s `hAvg` on `ERH.bottomCMModelFamily P`), and `carbon-29`'s
`FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura`! -/
theorem eventually_hasOneSidedConjugateDatum_of_canonicalCMStageOver_of_axisProdNorm_and_constancy
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    {s₁ : ℕ}
    (h_axis_norm : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (stageReciprocity (TM s) (hv s) (hvac s)).field :=
        (stageReciprocity (TM s) (hv s) (hvac s)).numberField
      ∏ τ : P.Φ s, (FractionalIdeal.absNorm (canonicalAxisIdeal (TM s) (hv s) (hvac s) τ) : ℝ) = 1)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (stageReciprocity (TM s) (hv s) (hvac s)).field :=
        (stageReciprocity (TM s) (hv s) (hvac s)).numberField
      ∀ τ₁ τ₂ : P.Φ s,
        avgOverComplexEmbs (stageReciprocity (TM s) (hv s) (hvac s)).field
            (fun emb ↦ stageLogScale (TM s) (hv s) (hvac s) emb τ₁) =
          avgOverComplexEmbs (stageReciprocity (TM s) (hv s) (hvac s)).field
            (fun emb ↦ stageLogScale (TM s) (hv s) (hvac s) emb τ₂)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  obtain ⟨F, hNF, μ_emb, s₁', hμ_const, hμ_det, h_raw⟩ :=
    conj_yz_of_canonicalCMStageOver_of_axisProdNorm_and_constancy P TM hv hvac h_axis_norm h_const
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM) F μ_emb
    (fun s hs τ ↦ ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
      P s (ERH.bottomCMModelFamily P) hAvg (μ_emb s) (hμ_const s hs) (hμ_det s hs) τ)
    h_raw

/-- **`EF-PLAN-002 · C-HEIGHT-SUM → C-CONJ-ASSEMBLE` (`carbon-5`) M1 supplier on `ERH.JointStageRealization`:**
outputs the exact 3-part `h_conj_yz P` conjunction of `EndpointInputs.lean:311–324` on the frozen
M1 realization `JR : ∀ s, ERH.JointStageRealization P s`, taking ONLY `h_axis_norm`
(`∏ τ, absNorm (canonicalAxisIdeal τ) = 1`, strictly weaker than `h_eig`) and `h_const` (`carbon-21`). -/
theorem conj_yz_of_jointStageRealization_of_axisProdNorm_and_constancy
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (h_axis_norm : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (stageReciprocity (JR s).model (JR s).v_eq_one (JR s).hvac).field :=
        (stageReciprocity (JR s).model (JR s).v_eq_one (JR s).hvac).numberField
      ∏ τ : P.Φ s,
        (FractionalIdeal.absNorm (canonicalAxisIdeal (JR s).model (JR s).v_eq_one (JR s).hvac τ) : ℝ) = 1)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (stageReciprocity (JR s).model (JR s).v_eq_one (JR s).hvac).field :=
        (stageReciprocity (JR s).model (JR s).v_eq_one (JR s).hvac).numberField
      ∀ τ₁ τ₂ : P.Φ s,
        avgOverComplexEmbs (stageReciprocity (JR s).model (JR s).v_eq_one (JR s).hvac).field
            (fun emb ↦ stageLogScale (JR s).model (JR s).v_eq_one (JR s).hvac emb τ₁) =
          avgOverComplexEmbs (stageReciprocity (JR s).model (JR s).v_eq_one (JR s).hvac).field
            (fun emb ↦ stageLogScale (JR s).model (JR s).v_eq_one (JR s).hvac emb τ₂)) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (JR s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_canonicalCMStageOver_of_axisProdNorm_and_constancy P
    (fun s ↦ (JR s).model) (fun s ↦ (JR s).v_eq_one) (fun s ↦ (JR s).hvac) h_axis_norm h_const

/-- **End-to-end M1 `ERH.HasOneSidedConjugateDatum` caller on `ERH.JointStageRealization`:** -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_of_axisProdNorm_and_constancy
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    {s₁ : ℕ}
    (h_axis_norm : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (stageReciprocity (JR s).model (JR s).v_eq_one (JR s).hvac).field :=
        (stageReciprocity (JR s).model (JR s).v_eq_one (JR s).hvac).numberField
      ∏ τ : P.Φ s,
        (FractionalIdeal.absNorm (canonicalAxisIdeal (JR s).model (JR s).v_eq_one (JR s).hvac τ) : ℝ) = 1)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (stageReciprocity (JR s).model (JR s).v_eq_one (JR s).hvac).field :=
        (stageReciprocity (JR s).model (JR s).v_eq_one (JR s).hvac).numberField
      ∀ τ₁ τ₂ : P.Φ s,
        avgOverComplexEmbs (stageReciprocity (JR s).model (JR s).v_eq_one (JR s).hvac).field
            (fun emb ↦ stageLogScale (JR s).model (JR s).v_eq_one (JR s).hvac emb τ₁) =
          avgOverComplexEmbs (stageReciprocity (JR s).model (JR s).v_eq_one (JR s).hvac).field
            (fun emb ↦ stageLogScale (JR s).model (JR s).v_eq_one (JR s).hvac emb τ₂)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (JR s).model.s_upper :=
  eventually_hasOneSidedConjugateDatum_of_canonicalCMStageOver_of_axisProdNorm_and_constancy P
    (fun s ↦ (JR s).model) (fun s ↦ (JR s).v_eq_one) (fun s ↦ (JR s).hvac) hAvg h_axis_norm h_const

/-- **Direct M1 `JR.modelStage` `C-HEIGHT-SUM → C-CONJ-ASSEMBLE` (`carbon-5`) supplier for `h_conj_yz`
(`EndpointInputs.lean:327–340`, ZERO `⊔` compositum!):**
outputs the exact 3-part `h_conj_yz P` conjunction on `modelStageReciprocity (JR s)` directly from
`h_axis_norm` (`∏ τ, absNorm (modelStageAxisIdeal (JR s) τ) = 1`, strictly weaker than `h_eig`)
and `h_const` (`carbon-21`). -/
theorem conj_yz_of_jointStageRealization_modelStage_of_axisProdNorm_and_constancy
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (h_axis_norm : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (modelStageReciprocity (JR s)).field :=
        (modelStageReciprocity (JR s)).numberField
      ∏ τ : P.Φ s, (FractionalIdeal.absNorm (modelStageAxisIdeal (JR s) τ) : ℝ) = 1)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (modelStageReciprocity (JR s)).field :=
        (modelStageReciprocity (JR s)).numberField
      ∀ τ₁ τ₂ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity (JR s)).field
            (fun emb ↦ modelStageLogScale (JR s) emb τ₁) =
          avgOverComplexEmbs (modelStageReciprocity (JR s)).field
            (fun emb ↦ modelStageLogScale (JR s) emb τ₂)) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (JR s).model.s_upper (F s) (μ_emb s)) :=
  ⟨fun s ↦ (modelStageReciprocity (JR s)).field,
   fun s ↦ (modelStageReciprocity (JR s)).numberField,
   fun s ↦ modelStageLogScale (JR s),
   s₁,
   fun s hs τ₁ τ₂ ↦ h_const s hs τ₁ τ₂,
   fun s hs ↦ modelStage_detHeight_of_axisIdeal_prod_norm_eq_one (JR s) (h_axis_norm s hs),
   fun s _ ↦ (modelStageReciprocity (JR s)).raw⟩

/-- **Direct M1 `JR.modelStage` end-to-end `ERH.HasOneSidedConjugateDatum` caller:** -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_modelStage_of_axisProdNorm_and_constancy
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    {s₁ : ℕ}
    (h_axis_norm : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (modelStageReciprocity (JR s)).field :=
        (modelStageReciprocity (JR s)).numberField
      ∏ τ : P.Φ s, (FractionalIdeal.absNorm (modelStageAxisIdeal (JR s) τ) : ℝ) = 1)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (modelStageReciprocity (JR s)).field :=
        (modelStageReciprocity (JR s)).numberField
      ∀ τ₁ τ₂ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity (JR s)).field
            (fun emb ↦ modelStageLogScale (JR s) emb τ₁) =
          avgOverComplexEmbs (modelStageReciprocity (JR s)).field
            (fun emb ↦ modelStageLogScale (JR s) emb τ₂)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (JR s).model.s_upper := by
  obtain ⟨F, hNF, μ_emb, s₁', hμ_const, hμ_det, h_raw⟩ :=
    conj_yz_of_jointStageRealization_modelStage_of_axisProdNorm_and_constancy P JR h_axis_norm h_const
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile (fun s ↦ (JR s).model)) F μ_emb
    (fun s hs τ ↦ ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
      P s (ERH.bottomCMModelFamily P) hAvg (μ_emb s) (hμ_const s hs) (hμ_det s hs) τ)
    h_raw

end ConjugateAssemblySuppliers

/-! ## §5. Direct `JR.model.X` Jacobian Column-Content & Unit-Determinant Marked-Height Sum (`M-TANGENT → C-HEIGHT-SUM`) -/

section XJacobianHeightSum

open MvPowerSeries Matrix

/-- The 1st-order Jacobian matrix `M i τ = coeff (single τ 1) (JR.model.X i)` of the origin chart
coordinates `JR.model.X` over `JR.model.K` (ZERO `R.field` or `canonicalMarkedAxisLattice`!). -/
def xLinearMatrix {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    Matrix (P.Φ s) (P.Φ s) JR.model.K :=
  Matrix.of fun i τ ↦ MvPowerSeries.coeff (Finsupp.single τ 1) (JR.model.X i)

/-- The `τ`-th column content fractional ideal `Finset.univ.sup (fun i ↦ spanSingleton (xLinearMatrix JR i τ))`
in `JR.model.K` (ZERO `R.field`, ZERO `(T, β)`!). -/
def xColumnContentIdeal {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (τ : P.Φ s) : FractionalIdeal (𝓞 JR.model.K)⁰ JR.model.K :=
  Finset.univ.sup fun i : P.Φ s ↦ FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR i τ)

private lemma coeToSubmodule_finset_sup_spanSingleton {K : Type} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] (v : ι → K) :
    (Finset.univ.sup fun i : ι ↦ FractionalIdeal.spanSingleton (𝓞 K)⁰ (v i)).coeToSubmodule =
      Submodule.span (𝓞 K) (Set.range v) := by
  apply le_antisymm
  · have hle : ∀ S : Finset ι,
        (S.sup fun i : ι ↦ FractionalIdeal.spanSingleton (𝓞 K)⁰ (v i)).coeToSubmodule ≤
          Submodule.span (𝓞 K) (Set.range v) := by
      intro S
      induction S using Finset.induction with
      | empty =>
        rw [Finset.sup_empty]
        intro x hx
        have hx0 : x = 0 := (FractionalIdeal.mem_zero_iff (𝓞 K)⁰).1 hx
        rw [hx0]; exact Submodule.zero_mem _
      | insert a s ha ih =>
        rw [Finset.sup_insert]
        intro x hx
        change x ∈ ((FractionalIdeal.spanSingleton (𝓞 K)⁰ (v a) : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule ⊔
          (s.sup fun i : ι ↦ FractionalIdeal.spanSingleton (𝓞 K)⁰ (v i)).coeToSubmodule) at hx
        obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
        refine Submodule.add_mem _ ?_ (ih hw)
        rw [FractionalIdeal.coeToSubmodule_spanSingleton] at hu
        exact Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self a)) hu
    exact hle Finset.univ
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact (Finset.le_sup (f := fun j : ι ↦ FractionalIdeal.spanSingleton (𝓞 K)⁰ (v j))
      (Finset.mem_univ i)) (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ (v i))

/-- Base-change norm invariance for ANY nonzero fractional ideal `I` of `K` extended to `K ≤ F`
(no principalizing extension needed!). -/
theorem log_fractionalIdeal_absNorm_baseChange
    {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F] (hKF : K ≤ F)
    {I : FractionalIdeal (𝓞 K)⁰ K} (hI : I ≠ 0)
    {I_F : FractionalIdeal (𝓞 F)⁰ F}
    (hspan : I_F.coeToSubmodule =
      Submodule.span (𝓞 F) ((IntermediateField.inclusion hKF) '' (I : Set K))) :
    I_F ≠ 0 ∧
      (1 / (Module.finrank ℚ F : ℝ)) * Real.log (FractionalIdeal.absNorm I_F : ℝ) =
        (1 / (Module.finrank ℚ K : ℝ)) * Real.log (FractionalIdeal.absNorm I : ℝ) := by
  let : Algebra K F := (IntermediateField.inclusion hKF).toAlgebra
  have hI_F_ne : I_F ≠ 0 := by
    intro h0
    obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hI
      ext x
      rw [FractionalIdeal.mem_zero_iff (𝓞 K)⁰]
      exact ⟨hall x, fun hx ↦ hx ▸ I.zero_mem⟩
    have hxF : IntermediateField.inclusion hKF x ∈ I_F := by
      change IntermediateField.inclusion hKF x ∈ I_F.coeToSubmodule
      rw [hspan]
      exact Submodule.subset_span ⟨x, hxI, rfl⟩
    rw [h0, FractionalIdeal.mem_zero_iff (𝓞 F)⁰] at hxF
    exact hx0 ((IntermediateField.inclusion hKF).injective (hxF.trans (map_zero _).symm))
  refine ⟨hI_F_ne, ?_⟩
  obtain ⟨d, hd_mem, hd_clear⟩ := I.isFractional
  have hdK0 : (algebraMap (𝓞 K) K d : K) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd_mem
  let dI : FractionalIdeal (𝓞 K)⁰ K := FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d) * I
  have hmem_dI (x : K) : x ∈ dI ↔ ∃ y ∈ I, algebraMap (𝓞 K) K d * y = x := by
    constructor
    · intro hx
      have hinv : (algebraMap (𝓞 K) K d)⁻¹ ∈
          FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d)⁻¹ :=
        FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ _
      have hy : (algebraMap (𝓞 K) K d)⁻¹ * x ∈ I := by
        have hmul := FractionalIdeal.mul_mem_mul hinv hx
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdK0, map_one, one_mul] at hmul
        exact hmul
      exact ⟨(algebraMap (𝓞 K) K d)⁻¹ * x, hy, mul_inv_cancel_left₀ hdK0 x⟩
    · rintro ⟨y, hy, rfl⟩
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ _) hy
  have hdI_le : dI ≤ 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (hmem_dI x).1 hx
    exact (FractionalIdeal.mem_one_iff (𝓞 K)⁰).2 (hd_clear y hy)
  obtain ⟨J, hJ_coe⟩ := exists_coeIdeal_eq_of_le_one hdI_le
  have hJ0 : J ≠ ⊥ := by
    intro hbot
    rw [hbot, FractionalIdeal.coeIdeal_bot] at hJ_coe
    exact (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.2 hdK0) hI) hJ_coe.symm
  let dF : 𝓞 F := algebraMap (𝓞 K) (𝓞 F) d
  have hdF_coe : (algebraMap (𝓞 F) F dF : F) = algebraMap K F (algebraMap (𝓞 K) K d) := rfl
  have hdF_ne : (algebraMap (𝓞 F) F dF : F) ≠ 0 := by
    rw [hdF_coe]; exact (map_ne_zero (algebraMap K F)).2 hdK0
  let dI_F : FractionalIdeal (𝓞 F)⁰ F :=
    FractionalIdeal.spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F dF) * I_F
  have hmem_dIF (x : F) : x ∈ dI_F ↔ ∃ y ∈ I_F, algebraMap (𝓞 F) F dF * y = x := by
    constructor
    · intro hx
      have hinv : (algebraMap (𝓞 F) F dF)⁻¹ ∈
          FractionalIdeal.spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F dF)⁻¹ :=
        FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ _
      have hy : (algebraMap (𝓞 F) F dF)⁻¹ * x ∈ I_F := by
        have hmul := FractionalIdeal.mul_mem_mul hinv hx
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdF_ne, map_one, one_mul] at hmul
        exact hmul
      exact ⟨(algebraMap (𝓞 F) F dF)⁻¹ * x, hy, mul_inv_cancel_left₀ hdF_ne x⟩
    · rintro ⟨y, hy, rfl⟩
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ _) hy
  have hmap_coe : ((J.map (algebraMap (𝓞 K) (𝓞 F)) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) = dI_F := by
    apply FractionalIdeal.coeToSubmodule_injective
    have hLHS : ((J.map (algebraMap (𝓞 K) (𝓞 F)) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule =
        Submodule.span (𝓞 F) ((fun x : K ↦ algebraMap K F x) '' (dI : Set K)) := by
      change Submodule.map (Algebra.linearMap (𝓞 F) F) (J.map (algebraMap (𝓞 K) (𝓞 F))) = _
      rw [Ideal.map, Submodule.map_span]
      congr 1
      ext z
      simp only [Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨algebraMap (𝓞 K) K a, hJ_coe ▸ ⟨a, ha, rfl⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        have hx' : x ∈ (J : FractionalIdeal (𝓞 K)⁰ K) := hJ_coe.symm ▸ hx
        obtain ⟨a, ha, rfl⟩ := hx'
        exact ⟨algebraMap (𝓞 K) (𝓞 F) a, ⟨a, ha, rfl⟩, rfl⟩
    have hRHS : dI_F.coeToSubmodule =
        Submodule.map (LinearMap.mulLeft (𝓞 F) (algebraMap (𝓞 F) F dF)) I_F.coeToSubmodule := by
      ext z
      change z ∈ dI_F ↔ ∃ y ∈ I_F, algebraMap (𝓞 F) F dF * y = z
      exact hmem_dIF z
    change ((J.map (algebraMap (𝓞 K) (𝓞 F)) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule =
      dI_F.coeToSubmodule
    rw [hLHS, hRHS, hspan, Submodule.map_span]
    congr 1
    ext z
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := (hmem_dI x).1 hx
      refine ⟨algebraMap K F y, ⟨y, hy, rfl⟩, ?_⟩
      change algebraMap (𝓞 F) F dF * algebraMap K F y = _
      rw [hdF_coe, ← map_mul]
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨algebraMap (𝓞 K) K d * y, (hmem_dI _).2 ⟨y, hy, rfl⟩, ?_⟩
      change algebraMap K F (algebraMap (𝓞 K) K d * y) = algebraMap (𝓞 F) F dF * algebraMap K F y
      rw [map_mul, hdF_coe]
  have hnorm_K : (J.absNorm : ℝ) =
      |(Algebra.norm ℚ (algebraMap (𝓞 K) K d) : ℝ)| * (FractionalIdeal.absNorm I : ℝ) := by
    have hq := congrArg FractionalIdeal.absNorm hJ_coe
    rw [FractionalIdeal.coeIdeal_absNorm, map_mul, FractionalIdeal.absNorm_span_singleton] at hq
    exact_mod_cast hq
  have hnorm_F : (J.absNorm : ℝ) ^ Module.finrank K F =
      |(Algebra.norm ℚ (algebraMap (𝓞 F) F dF) : ℝ)| * (FractionalIdeal.absNorm I_F : ℝ) := by
    have hq := congrArg FractionalIdeal.absNorm hmap_coe
    rw [FractionalIdeal.coeIdeal_absNorm, New.Arakelov.absNorm_map_algebraMap J, map_mul,
      FractionalIdeal.absNorm_span_singleton] at hq
    exact_mod_cast hq
  have hnm_dK_ne : |(Algebra.norm ℚ (algebraMap (𝓞 K) K d) : ℝ)| ≠ 0 :=
    abs_ne_zero.2 (Rat.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hdK0))
  have hnm_dF_ne : |(Algebra.norm ℚ (algebraMap (𝓞 F) F dF) : ℝ)| ≠ 0 :=
    abs_ne_zero.2 (Rat.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hdF_ne))
  have hlog_K : Real.log (J.absNorm : ℝ) =
      Real.log |(Algebra.norm ℚ (algebraMap (𝓞 K) K d) : ℝ)| +
        Real.log (FractionalIdeal.absNorm I : ℝ) := by
    rw [hnorm_K, Real.log_mul hnm_dK_ne (absNorm_pos_of_ne_zero hI).ne']
  have hlog_F : (Module.finrank K F : ℝ) * Real.log (J.absNorm : ℝ) =
      Real.log |(Algebra.norm ℚ (algebraMap (𝓞 F) F dF) : ℝ)| +
        Real.log (FractionalIdeal.absNorm I_F : ℝ) := by
    have h1 := congrArg Real.log hnorm_F
    rw [Real.log_pow, Real.log_mul hnm_dF_ne (absNorm_pos_of_ne_zero hI_F_ne).ne'] at h1
    exact h1
  have h_d_scale :
      (1 / (Module.finrank ℚ F : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 F) F dF) : ℝ)| =
        (1 / (Module.finrank ℚ K : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 K) K d) : ℝ)| := by
    have hcomap : avgOverComplexEmbs F (fun ρ ↦ Real.log (‖ρ (algebraMap (𝓞 F) F dF)‖ ^ 2)) =
        avgOverComplexEmbs K (fun ρ ↦ Real.log (‖ρ (algebraMap (𝓞 K) K d)‖ ^ 2)) :=
      New.avgOverComplexEmbs_comap hKF (fun ρ ↦ Real.log (‖ρ (algebraMap (𝓞 K) K d)‖ ^ 2))
    have h2 :=
      calc (2 / (Module.finrank ℚ F : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 F) F dF) : ℝ)|
          = avgOverComplexEmbs F (fun ρ ↦ Real.log (‖ρ (algebraMap (𝓞 F) F dF)‖ ^ 2)) :=
            (ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq hdF_ne).symm
        _ = avgOverComplexEmbs K (fun ρ ↦ Real.log (‖ρ (algebraMap (𝓞 K) K d)‖ ^ 2)) := hcomap
        _ = (2 / (Module.finrank ℚ K : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 K) K d) : ℝ)| :=
            ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq hdK0
    have hL : 2 * ((1 / (Module.finrank ℚ F : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 F) F dF) : ℝ)|) =
        (2 / (Module.finrank ℚ F : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 F) F dF) : ℝ)| := by ring
    have hR : 2 * ((1 / (Module.finrank ℚ K : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 K) K d) : ℝ)|) =
        (2 / (Module.finrank ℚ K : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 K) K d) : ℝ)| := by ring
    linarith
  have htower : (Module.finrank ℚ F : ℝ) = (Module.finrank ℚ K : ℝ) * (Module.finrank K F : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ K F).symm
  have hK_pos : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hKF_pos : (Module.finrank K F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hdiv :
      (1 / (Module.finrank ℚ K : ℝ)) * Real.log (J.absNorm : ℝ) =
        (1 / (Module.finrank ℚ F : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 F) F dF) : ℝ)| +
          (1 / (Module.finrank ℚ F : ℝ)) * Real.log (FractionalIdeal.absNorm I_F : ℝ) := by
    have h1 := congrArg (fun x : ℝ ↦ (1 / (Module.finrank ℚ F : ℝ)) * x) hlog_F
    rw [mul_add] at h1
    have hL : (1 / (Module.finrank ℚ F : ℝ)) * ((Module.finrank K F : ℝ) * Real.log (J.absNorm : ℝ)) =
        (1 / (Module.finrank ℚ K : ℝ)) * Real.log (J.absNorm : ℝ) := by
      rw [htower]
      field_simp [hK_pos, hKF_pos]
    rw [hL] at h1
    exact h1
  rw [hlog_K, mul_add, h_d_scale] at hdiv
  linarith

/-- On ANY global étale chart covering the integral zero section over `Spec (𝓞 K)`, the Lie lattice
equals the standard integral lattice `𝓞 K ^ ι`! -/
theorem mem_lieLattice_iff_range_of_isEtaleChart_zero
    {K : Type} [Field K] [NumberField K]
    {A : Over (Spec (of (𝓞 K)))} [AddObj A]
    {O : Type} [Ring O] [ModuleObj O A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of K)}
    (hz : IsLieChart A (genericBase K) V z m)
    (h0 : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 K)))) ⟶ A).left V)
    (c : ι → K) :
    c ∈ lieLattice A z ↔ ∀ i : ι, c i ∈ (algebraMap (𝓞 K) K).range := by
  rw [mem_lieLattice_iff A z hz]
  have h0_int : LandsIn (0 : Over.mk (intDualBase K) ⟶ A).left V := by
    have hcomp : (0 : Over.mk (intDualBase K) ⟶ A).left =
        intDualBase K ≫ (0 : Over.mk (𝟙 (Spec (of (𝓞 K)))) ⟶ A).left := by
      have : (Over.homMk (intDualBase K) (by simp) :
          Over.mk (intDualBase K) ⟶ Over.mk (𝟙 (Spec (of (𝓞 K))))) ≫
            (0 : Over.mk (𝟙 (Spec (of (𝓞 K)))) ⟶ A) = 0 := AddMonObj.comp_zero _
      exact (congrArg CommaMorphism.left this).symm
    rw [hcomp]
    exact h0.comp _
  let q_incl : Over.mk (genDualBase K) ⟶ Over.mk (intDualBase K) :=
    Over.homMk (Spec.map (ofHom (dualIncl K))) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp])
  have hq_left (y : Over.mk (intDualBase K) ⟶ A) : q_incl ≫ y = genericTangent A y :=
    Over.OverMorphism.ext rfl
  have hdual_snd (x : TrivSqZeroExt (𝓞 K) (𝓞 K)) :
      (dualIncl K x).snd = algebraMap (𝓞 K) K x.snd := by
    induction x using TrivSqZeroExt.ind with
    | inl_add_inr r m =>
      simp [dualIncl, Algebra.smul_def]
      rfl
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have hcomp := IsEtaleChart.tangentCoords_comp (z := z) h0_int hy q_incl rfl
    refine ⟨(tangentCoords z y i).snd, ?_⟩
    change algebraMap (𝓞 K) K (tangentCoords z y i).snd = (tangentCoords z (genericTangent A y) i).snd
    rw [← hq_left, hcomp]
    exact (hdual_snd (tangentCoords z y i)).symm
  · intro hc
    choose a ha using hc
    obtain ⟨y, ⟨hy_inf, hy_coords⟩, -⟩ :=
      hz.isEtaleChart.existsUnique_tangentCoords_eq h0_int
        (isSqZeroExt_fstHom (R := 𝓞 K) (M := 𝓞 K))
        (fun i ↦ TrivSqZeroExt.inr (a i)) (fun i ↦ TrivSqZeroExt.fst_inr (𝓞 K) (a i))
    refine ⟨y, hy_inf, ?_⟩
    funext i
    have hcomp := IsEtaleChart.tangentCoords_comp (z := z) h0_int hy_inf q_incl rfl
    change (tangentCoords z (genericTangent A y) i).snd = c i
    rw [← hq_left, hcomp, Function.comp_apply, hy_coords]
    change (dualIncl K (TrivSqZeroExt.inr (a i))).snd = c i
    rw [hdual_snd, TrivSqZeroExt.snd_inr, ha i]

/-- Canonical `𝓞 (P.E s)`-linear group base-change morphism from `JR.modelStage` to `JR.chartStage`
preserving the complex uniformisation points `chart.point z` identically! -/
theorem exists_baseChange_modelStage_to_chartStage
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    letI := JR.chartStage.action
    letI := JR.modelStage.action
    ∃ p : (Over.map (specMap (ringOfIntegersIncl JR.chartField_le_modelK))).obj
        JR.modelStage.principal.group ⟶ JR.chartStage.principal.group,
      IsGroupBaseChange (R := 𝓞 (P.E s)) (specMap (ringOfIntegersIncl JR.chartField_le_modelK)) p ∧
      ∀ z : P.Φ s × Unit → ℂ, JR.modelStage.chart.point z ≫ p.left = JR.chartStage.chart.point z := by
  let : ModuleObj (𝓞 (P.E s)) (ERH.canonicalCMStage P s).principal.group :=
    (ERH.canonicalCMStage P s).action
  let : ModuleObj (𝓞 (P.E s)) (ERH.canonicalCMStageOver P s JR.chartField JR.le_chartField).principal.group :=
    JR.chartStage.action
  let : ModuleObj (𝓞 (P.E s)) (ERH.canonicalCMStageOver P s JR.model.K JR.le_modelK).principal.group :=
    JR.modelStage.action
  obtain ⟨π₀, -, cart₀, -, mark₀, -⟩ :=
    ERH.canonicalCMStageOver_chartFrame P s JR.chartField JR.le_chartField
  obtain ⟨π₁, -, cart₁, -, mark₁, -⟩ :=
    ERH.canonicalCMStageOver_chartFrame P s JR.model.K JR.le_modelK
  have hb : specMap (ringOfIntegersIncl JR.chartField_le_modelK) ≫
      specMap (ringOfIntegersIncl JR.le_chartField) =
      specMap (ringOfIntegersIncl JR.le_modelK) := by
    simp only [specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (ofHom f)) (RingHom.ext fun _ ↦ rfl)
  obtain ⟨p, hp, hcomp⟩ := New.IsGroupBaseChange.exists_factorThrough cart₀ cart₁ hb
  refine ⟨p, hp, fun z ↦ ?_⟩
  let A₀ := ERH.canonicalCMStageOver P s JR.chartField JR.le_chartField
  let A₁ := ERH.canonicalCMStageOver P s JR.model.K JR.le_modelK
  change A₁.chart.point z ≫ p.left = A₀.chart.point z
  refine cart₀.isPullback.hom_ext ?_ ?_
  · exact (Category.assoc (A₁.chart.point z) p.left π₀.left).trans
      ((congrArg (A₁.chart.point z ≫ ·) hcomp).trans ((mark₁ z).trans (mark₀ z).symm))
  · have hw1 : A₁.chart.point z ≫ A₁.principal.group.hom =
        CubicalFibreModel.complexBase JR.model.K.val.toRingHom :=
      (A₁.chart.expMap z).w
    have hw0 : A₀.chart.point z ≫ A₀.principal.group.hom =
        CubicalFibreModel.complexBase JR.chartField.val.toRingHom :=
      (A₀.chart.expMap z).w
    have hbc_c : CubicalFibreModel.complexBase JR.model.K.val.toRingHom ≫
        specMap (ringOfIntegersIncl JR.chartField_le_modelK) =
        CubicalFibreModel.complexBase JR.chartField.val.toRingHom := by
      simp only [CubicalFibreModel.complexBase, specMap, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      exact congrArg (fun f ↦ Spec.map (ofHom f)) (RingHom.ext fun _ ↦ rfl)
    exact (Category.assoc (A₁.chart.point z) p.left A₀.principal.group.hom).trans
      ((congrArg (A₁.chart.point z ≫ ·) p.w).trans
        ((Category.assoc (A₁.chart.point z) A₁.principal.group.hom _).symm.trans
          ((congrArg (· ≫ specMap (ringOfIntegersIncl JR.chartField_le_modelK)) hw1).trans
            (hbc_c.trans hw0.symm))))

/-- Pulls back the fixed affine étale origin chart `JR.originCoords` onto `JR.modelStage`, promotes
it to an `𝓞 (P.E s)`-Lie chart `(V_M, z_M, m_M)` containing the integral zero section, and
identifies its directional derivative along `s_upper * v` with `(xLinearMatrix JR) *ᵥ v`. -/
private theorem exists_modelStage_originLieChart_xLinearMatrix
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    letI := JR.modelStage.action
    ∃ (V_M : JR.modelStage.principal.group.left.Opens)
      (z_M : P.Φ s → Γ(JR.modelStage.principal.group.left, V_M))
      (m_M : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of JR.model.K)),
      IsLieChart JR.modelStage.principal.group (genericBase JR.model.K) V_M z_M m_M ∧
      LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 JR.model.K)))) ⟶
        JR.modelStage.principal.group).left V_M ∧
      ∀ v : P.Φ s → ℂ,
        (xLinearMatrix JR).map JR.model.K.val.toRingHom *ᵥ v =
          JR.modelStage.chart.coordinateDeriv z_M (fun y ↦ JR.model.s_upper y.1 * v y.1) := by
  let : ModuleObj (𝓞 (P.E s)) JR.chartStage.principal.group := JR.chartStage.action
  let : ModuleObj (𝓞 (P.E s)) JR.modelStage.principal.group := JR.modelStage.action
  obtain ⟨p, hp, hmark⟩ := exists_baseChange_modelStage_to_chartStage JR
  let V_M : JR.modelStage.principal.group.left.Opens := p.left ⁻¹ᵁ JR.originOpen
  let z_M : P.Φ s → Γ(JR.modelStage.principal.group.left, V_M) := pullChart p JR.originCoords
  have hz_M_etale : IsEtaleChart JR.modelStage.principal.group.hom V_M z_M :=
    JR.originCoords_isEtale.baseChange hp
  have h0_M : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 JR.model.K)))) ⟶
      JR.modelStage.principal.group).left V_M := by
    let b01 := specMap (ringOfIntegersIncl JR.chartField_le_modelK)
    have h0_comp : (0 : Over.mk (𝟙 (Spec (of (𝓞 JR.model.K)))) ⟶
        JR.modelStage.principal.group).left ≫ p.left =
        b01 ≫
          (0 : Over.mk (𝟙 (Spec (of (𝓞 JR.chartField)))) ⟶ JR.chartStage.principal.group).left := by
      have h1 : (Over.map b01).map
          (0 : Over.mk (𝟙 (Spec (of (𝓞 JR.model.K)))) ⟶ JR.modelStage.principal.group) ≫ p =
          (0 : (Over.map b01).obj
            (Over.mk (𝟙 (Spec (of (𝓞 JR.model.K))))) ⟶ JR.chartStage.principal.group) :=
        (hp.linear (U := Over.mk (𝟙 (Spec (of (𝓞 JR.model.K)))))).map_zero
      have h2 : (Over.homMk b01 (by simp) :
          (Over.map b01).obj
            (Over.mk (𝟙 (Spec (of (𝓞 JR.model.K))))) ⟶
            Over.mk (𝟙 (Spec (of (𝓞 JR.chartField))))) ≫
            (0 : Over.mk (𝟙 (Spec (of (𝓞 JR.chartField)))) ⟶ JR.chartStage.principal.group) = 0 :=
        AddMonObj.comp_zero _
      exact congrArg CommaMorphism.left (h1.trans h2.symm)
    exact landsIn_preimage.2 (h0_comp ▸ JR.origin_landsIn.comp _)
  -- Promote `z_M` to an `𝓞 (P.E s)`-Lie chart over `genericBase JR.model.K` via `exists_isLieChart_on_base`.
  let eFin : P.Φ s ≃ Fin (Fintype.card (P.Φ s)) := Fintype.equivFin (P.Φ s)
  have hz_fin : IsEtaleChart JR.modelStage.principal.group.hom V_M (z_M ∘ eFin.symm) :=
    hz_M_etale.reindex eFin.symm
  obtain ⟨m_fin, hm_fin⟩ := hz_fin.exists_isLieChart_on_base (O := 𝓞 (P.E s))
    (𝟙 (Spec (of (𝓞 JR.model.K)))) h0_M
  have hz_fin_gen : IsLieChart JR.modelStage.principal.group (genericBase JR.model.K) V_M
      (z_M ∘ eFin.symm) (fun a ↦ (m_fin a).map (ofHom (algebraMap (𝓞 JR.model.K) JR.model.K))) :=
    hm_fin (Category.comp_id _)
  have hz_M_lie : IsLieChart JR.modelStage.principal.group (genericBase JR.model.K) V_M z_M
      (fun a ↦ ((m_fin a).map (ofHom (algebraMap (𝓞 JR.model.K) JR.model.K))).submatrix eFin eFin) := by
    have hre := hz_fin_gen.reindex eFin
    have hcomp_eq : (z_M ∘ eFin.symm) ∘ eFin = z_M := by ext i; simp
    simpa only [hcomp_eq] using hre
  -- Identify `xLinearMatrix JR *ᵥ v = JR.modelStage.chart.coordinateDeriv z_M (s_upper * v)` via `JR.X_reads`.
  have hX_deriv (v : P.Φ s → ℂ) :
      (xLinearMatrix JR).map JR.model.K.val.toRingHom *ᵥ v =
        JR.modelStage.chart.coordinateDeriv z_M (fun y ↦ JR.model.s_upper y.1 * v y.1) := by
    funext i
    have hread := congrArg (PowerSeries.coeff 1) (JR.X_reads i v)
    have hLHS :
        PowerSeries.coeff 1
          (rename (fun _ : P.Φ s ↦ ()) (rescale v ((JR.model.X i).map JR.model.K.val.toRingHom))) =
        ((xLinearMatrix JR).map JR.model.K.val.toRingHom *ᵥ v) i := by
      change MvPowerSeries.coeff (Finsupp.single () 1)
          (rename (fun _ : P.Φ s ↦ ()) (rescale v ((JR.model.X i).map JR.model.K.val.toRingHom))) = _
      rw [MvPowerSeries.coeff_rename]
      have hset :
          { d : P.Φ s →₀ ℕ | Finsupp.mapDomain (fun _ : P.Φ s ↦ ()) d = Finsupp.single () 1 } =
            Set.range (fun τ : P.Φ s ↦ Finsupp.single τ 1) := by
        ext d
        simp only [Set.mem_ofPred_eq, Set.mem_range]
        constructor
        · intro hd
          have hsum : ∑ τ : P.Φ s, d τ = 1 := by
            have h1 : (Finsupp.mapDomain (fun _ : P.Φ s ↦ ()) d).sum (fun _ n ↦ n) = 1 := by
              rw [hd]; simp
            rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
              Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h1
            exact h1
          obtain ⟨τ, hτ_pos⟩ : ∃ τ : P.Φ s, 0 < d τ := by
            by_contra h0
            push Not at h0
            have : ∑ τ : P.Φ s, d τ = 0 := Finset.sum_eq_zero fun τ _ ↦ Nat.eq_zero_of_le_zero (h0 τ)
            omega
          have hd_eq : d = Finsupp.single τ 1 := by
            ext σ
            by_cases hστ : σ = τ
            · subst hστ
              have hle : d σ ≤ ∑ τ' : P.Φ s, d τ' :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ σ)
              simp only [Finsupp.single_eq_same]; omega
            · have hle : d σ + d τ ≤ ∑ τ' : P.Φ s, d τ' := by
                have h2 : ∑ τ' ∈ ({σ, τ} : Finset (P.Φ s)), d τ' ≤ ∑ τ' : P.Φ s, d τ' :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
                rwa [Finset.sum_pair hστ] at h2
              simp only [Finsupp.single_eq_of_ne hστ]; omega
          exact ⟨τ, hd_eq.symm⟩
        · rintro ⟨τ, rfl⟩
          rw [Finsupp.mapDomain_single]
      rw [show (∑ x ∈ _, _) = ∑ x ∈ Finset.univ.image (fun τ : P.Φ s ↦ Finsupp.single τ 1),
          MvPowerSeries.coeff x (rescale v ((JR.model.X i).map JR.model.K.val.toRingHom)) from
        Finset.sum_congr (by
          ext d
          simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
            Finset.mem_image, Finset.mem_univ, true_and]
          have := Set.ext_iff.1 hset d
          simpa [eq_comm] using this) (fun _ _ ↦ rfl)]
      rw [Finset.sum_image (fun a _ b _ h ↦ by
        by_contra hne
        have h1 := congrArg (fun f : P.Φ s →₀ ℕ ↦ f a) h
        simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h1)]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, xLinearMatrix, Matrix.of_apply]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_map, mul_comm]
    have hRHS :
        PowerSeries.coeff 1
          (taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (JR.originCoords i) _
              ((ERH.canonicalCMStageOver P s JR.chartField JR.le_chartField).chart.point
                (fun y ↦ JR.model.s_upper y.1 * (c * v y.1))) -
            PointFn.ofSection (JR.originCoords i) _
              ((ERH.canonicalCMStageOver P s JR.chartField JR.le_chartField).chart.point 0))) =
        JR.modelStage.chart.coordinateDeriv z_M (fun y ↦ JR.model.s_upper y.1 * v y.1) i := by
      have hfn :
          (fun c : ℂ ↦
            PointFn.ofSection (JR.originCoords i) (of ℂ)
              ((ERH.canonicalCMStageOver P s JR.chartField JR.le_chartField).chart.point
                (fun y ↦ JR.model.s_upper y.1 * (c * v y.1))) -
            PointFn.ofSection (JR.originCoords i) (of ℂ)
              ((ERH.canonicalCMStageOver P s JR.chartField JR.le_chartField).chart.point 0)) =
          (fun c : ℂ ↦
            PointFn.ofSection (z_M i) (of ℂ)
              (JR.modelStage.chart.point (c • (fun y : P.Φ s × Unit ↦ JR.model.s_upper y.1 * v y.1))) -
            PointFn.ofSection (z_M i) (of ℂ) (JR.modelStage.chart.point 0)) := by
        funext c
        have harg : (fun y : P.Φ s × Unit ↦ JR.model.s_upper y.1 * (c * v y.1)) =
            c • (fun y : P.Φ s × Unit ↦ JR.model.s_upper y.1 * v y.1) := by
          ext y; simp [Pi.smul_apply]; ring
        have hpt1 : PointFn.ofSection (z_M i) (of ℂ)
            (JR.modelStage.chart.point (c • (fun y : P.Φ s × Unit ↦ JR.model.s_upper y.1 * v y.1))) =
            PointFn.ofSection (JR.originCoords i) (of ℂ)
              (JR.chartStage.chart.point (c • (fun y : P.Φ s × Unit ↦ JR.model.s_upper y.1 * v y.1))) := by
          rw [← hmark (c • (fun y : P.Φ s × Unit ↦ JR.model.s_upper y.1 * v y.1))]
          exact New.ofSection_pull (p := p) (JR.originCoords i) (of ℂ)
            (JR.modelStage.chart.point (c • (fun y : P.Φ s × Unit ↦ JR.model.s_upper y.1 * v y.1)))
        have hpt0 : PointFn.ofSection (z_M i) (of ℂ) (JR.modelStage.chart.point 0) =
            PointFn.ofSection (JR.originCoords i) (of ℂ) (JR.chartStage.chart.point 0) := by
          rw [← hmark 0]
          exact New.ofSection_pull (p := p) (JR.originCoords i) (of ℂ) (JR.modelStage.chart.point 0)
        rw [harg, hpt1, hpt0]
        rfl
      rw [hfn, New.coeff_taylorAtZero, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
      have h0_pt : LandsIn (JR.modelStage.chart.point 0) V_M := by
        change LandsIn (JR.modelStage.chart.expMap 0).left V_M
        rw [map_zero]
        exact hz_M_lie.zero_landsIn (specMap_comp_genericBase JR.model.K.val.toRingHom)
      have hana : AnalyticAt ℂ (fun u ↦ PointFn.ofSection (z_M i) (of ℂ)
          (JR.modelStage.chart.point u)) 0 :=
        (JR.modelStage.chart.holomorphic 0 (PointFn.isRegularOn_ofSection (z_M i)) h0_pt).2
      have hlin : HasDerivAt (fun c : ℂ ↦ c • (fun y : P.Φ s × Unit ↦ JR.model.s_upper y.1 * v y.1))
          (fun y : P.Φ s × Unit ↦ JR.model.s_upper y.1 * v y.1) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const
          (fun y : P.Φ s × Unit ↦ JR.model.s_upper y.1 * v y.1)
      have hf0 : HasFDerivAt (fun u ↦ PointFn.ofSection (z_M i) (of ℂ) (JR.modelStage.chart.point u))
          (fderiv ℂ (fun u ↦ PointFn.ofSection (z_M i) (of ℂ) (JR.modelStage.chart.point u)) 0)
          ((0 : ℂ) • (fun y : P.Φ s × Unit ↦ JR.model.s_upper y.1 * v y.1)) := by
        rw [zero_smul]
        exact hana.differentiableAt.hasFDerivAt
      have hcomp := (hf0.comp_hasDerivAt (x := (0 : ℂ)) hlin).sub_const
          (PointFn.ofSection (z_M i) (of ℂ) (JR.modelStage.chart.point 0))
      exact hcomp.deriv
    exact hLHS.symm.trans (hread.trans hRHS)
  exact ⟨V_M, z_M, _, hz_M_lie, h0_M, hX_deriv⟩

/-- **Exact characterization of `canonicalMarkedAxisLattice` on Wave-32 `JR.modelStage` in terms of
`xLinearMatrix JR` alone** (proving `xLinearMatrix JR` is invertible AND identifying
`v ∈ canonicalMarkedAxisLattice ↔ ∀ i, ((xLinearMatrix JR).map inc *ᵥ v) i ∈ 𝓞 R.field`!). -/
theorem mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    let R := modelStageReciprocity JR
    letI : NumberField R.field := R.numberField
    (xLinearMatrix JR).det ≠ 0 ∧
    ∀ v : P.Φ s → R.field,
      v ∈ canonicalMarkedAxisLattice (TM := JR.model)
          JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
        ∀ i : P.Φ s,
          ((xLinearMatrix JR).map (IntermediateField.inclusion R.extendsModel).toRingHom *ᵥ v) i ∈
            (algebraMap (𝓞 R.field) R.field).range := by
  let R := modelStageReciprocity JR
  let : NumberField R.field := R.numberField
  let : ModuleObj (𝓞 (P.E s)) JR.modelStage.principal.group := JR.modelStage.action
  obtain ⟨V_M, z_M, m_M, hz_M_lie, h0_M, hX_deriv⟩ :=
    exists_modelStage_originLieChart_xLinearMatrix JR
  -- Compare `z_M` against `w := canonicalChartCoords JR.modelStage JR.modelStage_powers` via `chartChangeEquiv`!
  let w := canonicalChartCoords JR.modelStage JR.modelStage_powers
  have hw := canonicalChart_isLieChart JR.modelStage JR.modelStage_powers
  let f : (P.Φ s → JR.model.K) ≃ₗ[JR.model.K] (P.Φ s → JR.model.K) :=
    New.Arakelov.chartChangeEquiv z_M hw hz_M_lie (New.Arakelov.genDualBase_eq JR.model.K)
  let G : Matrix (P.Φ s) (P.Φ s) JR.model.K :=
    LinearMap.toMatrix' (f : (P.Φ s → JR.model.K) →ₗ[JR.model.K] (P.Φ s → JR.model.K))
  have hG_unit : IsUnit G.det := by
    let f_inv := f.symm
    let G_inv : Matrix (P.Φ s) (P.Φ s) JR.model.K :=
      LinearMap.toMatrix' (f_inv : (P.Φ s → JR.model.K) →ₗ[JR.model.K] (P.Φ s → JR.model.K))
    have hmul : G * G_inv = 1 := by
      rw [← LinearMap.toMatrix'_mul]
      change LinearMap.toMatrix' (f.toLinearMap.comp f.symm.toLinearMap) = 1
      simp
    exact isUnit_iff_exists_inv.2 ⟨G_inv.det, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
  -- Prove `(xLinearMatrix JR).map inc = G.map inc * R.matrix.val` -> `det (xLinearMatrix JR) ≠ 0`!
  have hX_eq_GR : (xLinearMatrix JR).map (IntermediateField.inclusion R.extendsModel).toRingHom =
      G.map (IntermediateField.inclusion R.extendsModel).toRingHom * R.matrix.val := by
    ext i j
    have hchain := New.Arakelov.fderiv_chart_eq_mulVec hw hz_M_lie JR.model.K.val.toRingHom
      JR.modelStage.geometricChart.chart.expMap (JR.modelStage.geometricChart.chart.holomorphic 0)
      (fun p ↦ JR.model.s_upper p.1 * (Pi.single j (1 : ℂ) : P.Φ s → ℂ) p.1)
    have h1 := congrFun (hX_deriv (Pi.single j 1)) i
    have h2 := R.native (Pi.single j 1)
    have h_eq : ((xLinearMatrix JR).map JR.model.K.val.toRingHom *ᵥ Pi.single j 1) i =
        ((G.map JR.model.K.val.toRingHom) *ᵥ (R.matrix.val.map R.field.val *ᵥ Pi.single j 1)) i := by
      rw [h1, h2]
      exact congrFun hchain i
    have hL : ((xLinearMatrix JR).map JR.model.K.val.toRingHom *ᵥ Pi.single j 1) i =
        (((xLinearMatrix JR).map (IntermediateField.inclusion R.extendsModel).toRingHom i j : R.field) : ℂ) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hR : ((G.map JR.model.K.val.toRingHom) *ᵥ (R.matrix.val.map R.field.val *ᵥ Pi.single j 1)) i =
        (((G.map (IntermediateField.inclusion R.extendsModel).toRingHom * R.matrix.val) i j : R.field) : ℂ) := by
      have hG_eq : G.map JR.model.K.val.toRingHom =
          (G.map (IntermediateField.inclusion R.extendsModel).toRingHom).map R.field.val := by
        ext a b; rfl
      rw [hG_eq, Matrix.mulVec_mulVec, ← Matrix.map_mul]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    exact hL.symm.trans (h_eq.trans hR)
  have hdet_ne : (xLinearMatrix JR).det ≠ 0 := by
    intro h0
    let incR := (IntermediateField.inclusion R.extendsModel).toRingHom
    have hmap0 : ((xLinearMatrix JR).map incR).det = 0 := by
      change (incR.mapMatrix (xLinearMatrix JR)).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    have hG_det : (G.map incR).det = incR G.det := by
      change (incR.mapMatrix G).det = incR G.det
      exact (RingHom.map_det incR G).symm
    rw [hX_eq_GR, Matrix.det_mul, hG_det] at hmap0
    have hG_ne : incR G.det ≠ 0 := (map_ne_zero _).2 hG_unit.ne_zero
    have hR_ne : R.matrix.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 R.matrix.isUnit).ne_zero
    exact mul_ne_zero hG_ne hR_ne hmap0
  refine ⟨hdet_ne, fun v ↦ ?_⟩
  let incR := (IntermediateField.inclusion R.extendsModel).toRingHom
  let B_X : GL (P.Φ s) R.field :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero ((xLinearMatrix JR).map incR) (by
      change (incR.mapMatrix (xLinearMatrix JR)).det ≠ 0
      rw [← RingHom.map_det]
      exact (map_ne_zero _).2 hdet_ne)
  have hB_X : ∀ x : P.Φ s → ℂ, B_X.val.map R.field.val *ᵥ x =
      JR.modelStage.geometricChart.chart.coordinateDeriv z_M (fun p ↦ JR.model.s_upper p.1 * x p.1) := by
    intro x
    have hmap : B_X.val.map R.field.val = (xLinearMatrix JR).map JR.model.K.val.toRingHom := by
      ext a b; rfl
    rw [hmap]
    exact hX_deriv x
  have hlat_eq :
      canonicalMarkedAxisLattice (TM := JR.model) JR.modelStage JR.modelStage_powers JR.hvac_modelStage =
        ERH.TateReciprocity.markedAxisLattice R.extendsModel B_X
          (lieLattice JR.modelStage.principal.group z_M) :=
    ERH.ConjugateHostEndpoint.markedAxisLattice_eq_of_isLieChart JR.modelStage R.extendsModel
      hz_M_lie hw B_X R.matrix hB_X R.native
  rw [hlat_eq, ERH.TateReciprocity.mem_markedAxisLattice_iff]
  -- Identify `extLattice (coordMap JR.model.K R.field) (lieLattice JR.modelStage z_M) = stdLattice R.field`!
  let : Algebra JR.model.K R.field := (IntermediateField.inclusion R.extendsModel).toAlgebra
  have hstd_eq :
      extLattice (K' := R.field) (coordMap JR.model.K R.field (P.Φ s))
        (lieLattice JR.modelStage.principal.group z_M) =
      Submodule.span (𝓞 R.field) (Set.range fun i : P.Φ s ↦ (Pi.single i 1 : P.Φ s → R.field)) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      have hu_int := (mem_lieLattice_iff_range_of_isEtaleChart_zero hz_M_lie h0_M u).1 hu
      choose a ha using hu_int
      have hdecomp : coordMap JR.model.K R.field (P.Φ s) u =
          ∑ i : P.Φ s, (algebraMap (𝓞 JR.model.K) (𝓞 R.field) (a i)) •
            (Pi.single i (1 : R.field) : P.Φ s → R.field) := by
        funext j
        simp only [coordMap_apply, Function.comp_apply, Finset.sum_apply, Pi.smul_apply,
          Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          ← ha j]
        change algebraMap JR.model.K R.field (algebraMap (𝓞 JR.model.K) JR.model.K (a j)) =
          algebraMap (𝓞 R.field) R.field (algebraMap (𝓞 JR.model.K) (𝓞 R.field) (a j)) * 1
        rw [mul_one]; rfl
      rw [hdecomp]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      have h1_mem : (Pi.single i (1 : JR.model.K) : P.Φ s → JR.model.K) ∈
          lieLattice JR.modelStage.principal.group z_M := by
        rw [mem_lieLattice_iff_range_of_isEtaleChart_zero hz_M_lie h0_M]
        intro j
        by_cases hj : j = i
        · subst hj; exact ⟨1, by simp⟩
        · exact ⟨0, by simp [Pi.single_eq_of_ne hj]⟩
      refine Submodule.subset_span ⟨Pi.single i 1, h1_mem, ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj; simp [coordMap_apply]
      · simp [coordMap_apply, Pi.single_eq_of_ne hj]
  rw [hstd_eq]
  change B_X.val *ᵥ v ∈ Submodule.span (𝓞 R.field)
      (Set.range fun i : P.Φ s ↦ (Pi.single i 1 : P.Φ s → R.field)) ↔ _
  constructor
  · intro hv i
    refine Submodule.span_induction (p := fun w _ ↦ w i ∈ (algebraMap (𝓞 R.field) R.field).range)
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      by_cases hji : i = j
      · subst hji; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Pi.single_eq_of_ne hji]⟩
    · exact ⟨0, by simp⟩
    · intro u w _ _ hu hw
      obtain ⟨a, ha⟩ := hu; obtain ⟨b, hb⟩ := hw
      exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
    · intro r u _ hu
      obtain ⟨a, ha⟩ := hu
      exact ⟨r * a, by rw [map_mul, ha]; rfl⟩
  · intro hv
    choose a ha using hv
    have hdecomp : B_X.val *ᵥ v =
        ∑ i : P.Φ s, a i • (Pi.single i (1 : R.field) : P.Φ s → R.field) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      change (B_X.val *ᵥ v) j = algebraMap (𝓞 R.field) R.field (a j) * 1
      rw [mul_one, ha j]
      rfl
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Exact `R.field`-FREE, `canonicalMarkedAxisLattice`-FREE marked-height sum formula on Wave-32
`JR.modelStage` directly in terms of the Jacobian column-content ideals of `JR.model.X`!**
Holds **100% UNCONDITIONALLY** (ZERO `h_eig`, ZERO `h_const`, ZERO `hAvg`, ZERO `(T, β)`)! -/
theorem modelStage_heightSum_eq_add_xColumnContentNorm
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    ∑ τ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity JR).field
          (fun emb ↦ modelStageLogScale JR emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s +
        (2 / (Module.finrank ℚ JR.model.K : ℝ)) *
          ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) := by
  let R := modelStageReciprocity JR
  let : NumberField R.field := R.numberField
  obtain ⟨hdet_ne, hmem_iff⟩ := mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix JR
  have hcol_ne (τ : P.Φ s) : xColumnContentIdeal JR τ ≠ 0 := by
    intro h0
    have hzero_col (i : P.Φ s) : xLinearMatrix JR i τ = 0 := by
      have hle : FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR i τ) ≤ 0 :=
        h0 ▸ Finset.le_sup (f := fun j ↦ FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR j τ))
          (Finset.mem_univ i)
      have hm := hle (FractionalIdeal.mem_spanSingleton_self (𝓞 JR.model.K)⁰ _)
      exact (FractionalIdeal.mem_zero_iff (𝓞 JR.model.K)⁰).1 hm
    exact hdet_ne (Matrix.det_eq_zero_of_column_eq_zero τ hzero_col)
  have hterm (τ : P.Φ s) :
      (1 / (Module.finrank ℚ R.field : ℝ)) *
          Real.log (FractionalIdeal.absNorm (modelStageAxisIdeal JR τ) : ℝ) =
        -(1 / (Module.finrank ℚ JR.model.K : ℝ)) *
          Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) := by
    let inc := IntermediateField.inclusion R.extendsModel
    let cR : FractionalIdeal (𝓞 R.field)⁰ R.field :=
      Finset.univ.sup fun i : P.Φ s ↦ FractionalIdeal.spanSingleton (𝓞 R.field)⁰ (inc (xLinearMatrix JR i τ))
    have hsup_K : (xColumnContentIdeal JR τ).coeToSubmodule =
        Submodule.span (𝓞 JR.model.K) (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ) :=
      coeToSubmodule_finset_sup_spanSingleton (fun i : P.Φ s ↦ xLinearMatrix JR i τ)
    have hsup_R : cR.coeToSubmodule =
        Submodule.span (𝓞 R.field) (Set.range fun i : P.Φ s ↦ inc (xLinearMatrix JR i τ)) :=
      coeToSubmodule_finset_sup_spanSingleton (fun i : P.Φ s ↦ inc (xLinearMatrix JR i τ))
    have hcR_span : cR.coeToSubmodule =
        Submodule.span (𝓞 R.field) (inc '' (xColumnContentIdeal JR τ : Set JR.model.K)) := by
      rw [hsup_R]
      apply le_antisymm
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨i, rfl⟩
        refine Submodule.subset_span ⟨xLinearMatrix JR i τ, ?_, rfl⟩
        change xLinearMatrix JR i τ ∈ (xColumnContentIdeal JR τ).coeToSubmodule
        rw [hsup_K]
        exact Submodule.subset_span ⟨i, rfl⟩
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨x, hx, rfl⟩
        have hx' : x ∈ Submodule.span (𝓞 JR.model.K) (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ) :=
          hsup_K ▸ hx
        refine Submodule.span_induction (p := fun x _ ↦
            inc x ∈ Submodule.span (𝓞 R.field) (Set.range fun i : P.Φ s ↦ inc (xLinearMatrix JR i τ)))
          ?_ ?_ ?_ ?_ hx'
        · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
        · rw [map_zero]; exact Submodule.zero_mem _
        · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
        · intro r u _ hu
          have hsm : inc (r • u) = (ringOfIntegersIncl R.extendsModel r) • inc u := by
            change inc (algebraMap (𝓞 JR.model.K) JR.model.K r * u) =
              algebraMap (𝓞 R.field) R.field (ringOfIntegersIncl R.extendsModel r) * inc u
            rw [map_mul]; rfl
          rw [hsm]; exact Submodule.smul_mem _ _ hu
    obtain ⟨hcR_ne, hnorm_cR⟩ :=
      log_fractionalIdeal_absNorm_baseChange R.extendsModel (hcol_ne τ) hcR_span
    -- Show `modelStageAxisIdeal JR τ = cR⁻¹`!
    have haxis_inv : modelStageAxisIdeal JR τ = cR⁻¹ := by
      have hmem_axis (y : R.field) : y ∈ modelStageAxisIdeal JR τ ↔
          ∀ i : P.Φ s, inc (xLinearMatrix JR i τ) * y ∈ (algebraMap (𝓞 R.field) R.field).range := by
        change Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
          JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔ _
        rw [hmem_iff (Pi.single τ y)]
        refine forall_congr' fun i ↦ ?_
        have hmv : ((xLinearMatrix JR).map inc.toRingHom *ᵥ Pi.single τ y) i =
            inc (xLinearMatrix JR i τ) * y := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hmv]
      ext y
      rw [hmem_axis y]
      have hmem_inv : y ∈ cR⁻¹ ↔ ∀ a ∈ cR, a * y ∈ (1 : FractionalIdeal (𝓞 R.field)⁰ R.field) := by
        constructor
        · intro hy a ha
          have hm := FractionalIdeal.mul_mem_mul ha hy
          rwa [mul_inv_cancel₀ hcR_ne] at hm
        · intro h
          have hle : cR * FractionalIdeal.spanSingleton (𝓞 R.field)⁰ y ≤ 1 := by
            rw [FractionalIdeal.mul_le]
            intro a ha b hb
            rw [FractionalIdeal.mem_spanSingleton] at hb
            obtain ⟨r, rfl⟩ := hb
            have h1 : a * y ∈ (1 : FractionalIdeal (𝓞 R.field)⁰ R.field) := h a ha
            have h2 := (1 : FractionalIdeal (𝓞 R.field)⁰ R.field).coeToSubmodule.smul_mem r h1
            have h3 : a * (r • y) = r • (a * y) := by
              rw [Algebra.smul_def, Algebra.smul_def]; ring
            exact h3.symm ▸ h2
          have hmul : cR⁻¹ * (cR * FractionalIdeal.spanSingleton (𝓞 R.field)⁰ y) ≤ cR⁻¹ * 1 :=
            mul_le_mul_right hle cR⁻¹
          rw [← mul_assoc, inv_mul_cancel₀ hcR_ne, one_mul, mul_one] at hmul
          exact hmul (FractionalIdeal.mem_spanSingleton_self (𝓞 R.field)⁰ y)
      rw [hmem_inv]
      constructor
      · intro hall a ha
        have ha' : a ∈ Submodule.span (𝓞 R.field) (Set.range fun i : P.Φ s ↦ inc (xLinearMatrix JR i τ)) :=
          hsup_R ▸ ha
        refine Submodule.span_induction (p := fun a _ ↦
            a * y ∈ (1 : FractionalIdeal (𝓞 R.field)⁰ R.field)) ?_ ?_ ?_ ?_ ha'
        · rintro _ ⟨i, rfl⟩
          exact (FractionalIdeal.mem_one_iff (𝓞 R.field)⁰).2 (hall i)
        · rw [zero_mul]; exact (1 : FractionalIdeal (𝓞 R.field)⁰ R.field).zero_mem
        · intro u v _ _ hu hv
          rw [add_mul]; exact (1 : FractionalIdeal (𝓞 R.field)⁰ R.field).coeToSubmodule.add_mem hu hv
        · intro r u _ hu
          have hsm : (r • u) * y = r • (u * y) := by rw [Algebra.smul_def, Algebra.smul_def]; ring
          rw [hsm]; exact (1 : FractionalIdeal (𝓞 R.field)⁰ R.field).coeToSubmodule.smul_mem r hu
      · intro h i
        have hi : inc (xLinearMatrix JR i τ) ∈ cR :=
          (Finset.le_sup (f := fun j : P.Φ s ↦
            FractionalIdeal.spanSingleton (𝓞 R.field)⁰ (inc (xLinearMatrix JR j τ)))
            (Finset.mem_univ i)) (FractionalIdeal.mem_spanSingleton_self (𝓞 R.field)⁰ _)
        exact (FractionalIdeal.mem_one_iff (𝓞 R.field)⁰).1 (h _ hi)
    rw [haxis_inv, map_inv₀, Rat.cast_inv, Real.log_inv]
    linarith [hnorm_cR]
  rw [modelStage_heightSum_eq_sub_axisNorm JR]
  have hsum_eq :
      (2 / (Module.finrank ℚ R.field : ℝ)) *
          ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (modelStageAxisIdeal JR τ) : ℝ) =
        -(2 / (Module.finrank ℚ JR.model.K : ℝ)) *
          ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hL : (2 / (Module.finrank ℚ R.field : ℝ)) *
        Real.log (FractionalIdeal.absNorm (modelStageAxisIdeal JR τ) : ℝ) =
        2 * ((1 / (Module.finrank ℚ R.field : ℝ)) *
          Real.log (FractionalIdeal.absNorm (modelStageAxisIdeal JR τ) : ℝ)) := by ring
    have hR : -(2 / (Module.finrank ℚ JR.model.K : ℝ)) *
        Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) =
        2 * (-(1 / (Module.finrank ℚ JR.model.K : ℝ)) *
          Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ)) := by ring
    rw [hL, hR, hterm τ]
  rw [hsum_eq]
  ring

/-- **EXACT `R.field`-FREE `↔` characterization of flagship `hμ_det` (`C/END-22`) directly in terms
of the column-content ideals of `JR.model.X`!** -/
theorem modelStage_detHeight_iff_xColumnContentNorm
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    (∑ τ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity JR).field
          (fun emb ↦ modelStageLogScale JR emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s) ↔
    ∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) = 1 := by
  let R := modelStageReciprocity JR
  let : NumberField R.field := R.numberField
  obtain ⟨hdet_ne, -⟩ := mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix JR
  have hcol_ne (τ : P.Φ s) : xColumnContentIdeal JR τ ≠ 0 := by
    intro h0
    have hzero_col (i : P.Φ s) : xLinearMatrix JR i τ = 0 := by
      have hle : FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR i τ) ≤ 0 :=
        h0 ▸ Finset.le_sup (f := fun j ↦ FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR j τ))
          (Finset.mem_univ i)
      exact (FractionalIdeal.mem_zero_iff (𝓞 JR.model.K)⁰).1
        (hle (FractionalIdeal.mem_spanSingleton_self (𝓞 JR.model.K)⁰ _))
    exact hdet_ne (Matrix.det_eq_zero_of_column_eq_zero τ hzero_col)
  have hpos_all (τ : P.Φ s) : (0 : ℝ) < (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) :=
    absNorm_pos_of_ne_zero (hcol_ne τ)
  have hprod_pos : (0 : ℝ) < ∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) :=
    Finset.prod_pos fun τ _ ↦ hpos_all τ
  have hlog_prod :
      ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) =
        Real.log (∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ)) :=
    (Real.log_prod fun τ _ ↦ (hpos_all τ).ne').symm
  have hdeg_pos : (0 : ℝ) < 2 / (Module.finrank ℚ JR.model.K : ℝ) :=
    div_pos two_pos (Nat.cast_pos.2 Module.finrank_pos)
  rw [modelStage_heightSum_eq_add_xColumnContentNorm JR, hlog_prod]
  constructor
  · intro hEq
    have hzero : (2 / (Module.finrank ℚ JR.model.K : ℝ)) *
        Real.log (∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ)) = 0 := by
      linarith
    have hlog0 : Real.log (∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ)) = 0 :=
      (mul_eq_zero.1 hzero).resolve_left hdeg_pos.ne'
    exact ((Real.log_eq_zero.1 hlog0).resolve_left hprod_pos.ne').resolve_right (by linarith)
  · intro hprod1
    rw [hprod1, Real.log_one, mul_zero, add_zero]

/-- **`xLinearMatrix JR` and `carbon-4`'s `JR.linearPartX.val` (`YuanZhangJointBridge.lean`) are
definitionally the exact same matrix (ZERO change-of-basis factor)!** -/
@[simp]
lemma xLinearMatrix_eq_linearPartX {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    xLinearMatrix JR = JR.linearPartX.val := rfl

/-- **EXACT UNCONDITIONAL DETERMINANT-TO-COLUMN-CONTENT IDENTITY on Wave-32 `ERH.JointStageRealization`:**
combining `modelStage_heightSum_eq_add_xColumnContentNorm` (`C-HEIGHT-SUM`) with `carbon-4`'s
`YuanZhangJointBridge.sum_avg_canonicalScaledReciprocity_eq_log_norm_det_linearPartX` (`C-HEIGHT-BRIDGE`)
gives, for EVERY `JR : ERH.JointStageRealization P s` (ZERO integrality or primitivity hypotheses):
```
(2 / [JR.model.K : ℚ]) * Real.log |Nm_{JR.model.K / ℚ} (det (xLinearMatrix JR))|
  = stageDiscrCorrection P s
    + (2 / [JR.model.K : ℚ]) * ∑ τ, Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ))
```
-/
theorem log_absNorm_det_xLinearMatrix_eq_stageDiscrCorrection_add_sum_columnContent
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    (2 / (Module.finrank ℚ JR.model.K : ℝ)) *
        Real.log |(Algebra.norm ℚ (xLinearMatrix JR).det : ℝ)| =
      ERH.MarkedCotangent.stageDiscrCorrection P s +
        (2 / (Module.finrank ℚ JR.model.K : ℝ)) *
          ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) := by
  have h1 := JR.sum_avg_canonicalScaledReciprocity_eq_log_norm_det_linearPartX
  have h2 := modelStage_heightSum_eq_add_xColumnContentNorm JR
  change ∑ τ : P.Φ s,
      avgOverComplexEmbs (modelStageReciprocity JR).field
        (fun emb ↦ modelStageLogScale JR emb τ) =
    2 * (Module.finrank P.F (P.E s) : ℝ) *
        (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
      (2 / (Module.finrank ℚ JR.model.K : ℝ)) *
        Real.log |(Algebra.norm ℚ (xLinearMatrix JR).det : ℝ)| at h1
  linarith

/-- **EXACT LOG-FREE POWER-4 IDENTITY** relating `|Nm(det (xLinearMatrix JR))|`, the stage
discriminant ratio `|discr (P.E s)| / (|discr k| * P.d)^[P.E s : P.F]`, and the product of column
content norms `∏ τ, FractionalIdeal.absNorm (xColumnContentIdeal JR τ)` unconditionally on EVERY
`JR : ERH.JointStageRealization P s`! -/
theorem absNorm_det_xLinearMatrix_pow_four_mul_eq
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    |(Algebra.norm ℚ (xLinearMatrix JR).det : ℝ)| ^ 4 *
        ((((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) ^ Module.finrank P.F (P.E s)) ^
          Module.finrank ℚ JR.model.K =
      ((NumberField.discr (P.E s)).natAbs : ℝ) ^ Module.finrank ℚ JR.model.K *
        (∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ)) ^ 4 := by
  obtain ⟨hdet_ne, -⟩ := mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix JR
  have hcol_ne (τ : P.Φ s) : xColumnContentIdeal JR τ ≠ 0 := by
    intro h0
    have hzero_col (i : P.Φ s) : xLinearMatrix JR i τ = 0 := by
      have hle : FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR i τ) ≤ 0 :=
        h0 ▸ Finset.le_sup (f := fun j ↦ FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR j τ))
          (Finset.mem_univ i)
      exact (FractionalIdeal.mem_zero_iff (𝓞 JR.model.K)⁰).1
        (hle (FractionalIdeal.mem_spanSingleton_self (𝓞 JR.model.K)⁰ _))
    exact hdet_ne (Matrix.det_eq_zero_of_column_eq_zero τ hzero_col)
  have hpos_det : (0 : ℝ) < |(Algebra.norm ℚ (xLinearMatrix JR).det : ℝ)| :=
    abs_pos.2 (Rat.cast_ne_zero.2 ((Algebra.norm_ne_zero_iff).2 hdet_ne))
  have hpos_dk : (0 : ℝ) < ((NumberField.discr k).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero k))
  have hpos_d : (0 : ℝ) < (P.d : ℝ) := Nat.cast_pos.2 P.d_prime.pos
  have hpos_dE : (0 : ℝ) < ((NumberField.discr (P.E s)).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero (P.E s)))
  have hpos_col (τ : P.Φ s) : (0 : ℝ) < (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) :=
    absNorm_pos_of_ne_zero (hcol_ne τ)
  have hpos_prod : (0 : ℝ) < ∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) :=
    Finset.prod_pos fun τ _ ↦ hpos_col τ
  have hdeg_pos : (0 : ℝ) < (Module.finrank ℚ JR.model.K : ℝ) :=
    Nat.cast_pos.2 Module.finrank_pos
  have hid := log_absNorm_det_xLinearMatrix_eq_stageDiscrCorrection_add_sum_columnContent JR
  have hlog_prod :
      ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) =
        Real.log (∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ)) :=
    (Real.log_prod fun τ _ ↦ (hpos_col τ).ne').symm
  rw [hlog_prod] at hid
  have hmul :
      4 * Real.log |(Algebra.norm ℚ (xLinearMatrix JR).det : ℝ)| +
        (Module.finrank ℚ JR.model.K : ℝ) *
          ((Module.finrank P.F (P.E s) : ℝ) * Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ))) =
      (Module.finrank ℚ JR.model.K : ℝ) * Real.log ((NumberField.discr (P.E s)).natAbs : ℝ) +
        4 * Real.log (∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ)) := by
    have hscaled := congrArg (fun x : ℝ ↦ (2 * (Module.finrank ℚ JR.model.K : ℝ)) * x) hid
    dsimp only [ERH.MarkedCotangent.stageDiscrCorrection] at hscaled
    field_simp [hdeg_pos.ne'] at hscaled
    linarith
  have hlog_eq :
      Real.log (|(Algebra.norm ℚ (xLinearMatrix JR).det : ℝ)| ^ 4 *
          ((((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) ^ Module.finrank P.F (P.E s)) ^
            Module.finrank ℚ JR.model.K) =
        Real.log (((NumberField.discr (P.E s)).natAbs : ℝ) ^ Module.finrank ℚ JR.model.K *
          (∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ)) ^ 4) := by
    rw [Real.log_mul (pow_pos hpos_det 4).ne' (pow_pos (pow_pos (mul_pos hpos_dk hpos_d) _) _).ne',
      Real.log_mul (pow_pos hpos_dE _).ne' (pow_pos hpos_prod 4).ne',
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith
  exact Real.log_injOn_pos
    (Set.mem_Ioi.2 (mul_pos (pow_pos hpos_det 4) (pow_pos (pow_pos (mul_pos hpos_dk hpos_d) _) _)))
    (Set.mem_Ioi.2 (mul_pos (pow_pos hpos_dE _) (pow_pos hpos_prod 4))) hlog_eq

/-- **INTEGRAL LOWER BOUND & OBSTRUCTION TO GLOBAL UNIT DETERMINANT (`lead-c 16:28 UTC` Item D):**
whenever `xLinearMatrix JR` has integral entries over `𝓞 JR.model.K`, each column content ideal
`xColumnContentIdeal JR τ ≤ 1` has `absNorm ≥ 1`, so:
1. `stageDiscrCorrection P s ≤ (2 / [JR.model.K : ℚ]) * log |Nm (det (xLinearMatrix JR))|`, AND
2. if `0 < stageDiscrCorrection P s` (e.g. whenever `P.E s` has ramification over `P.F`), then
   `|(Algebra.norm ℚ (xLinearMatrix JR).det : ℝ)| ≠ 1` — a global unit Jacobian determinant is
   **mathematically impossible** (confirming `carbon-4`'s 16:24 UTC note)! -/
theorem log_absNorm_det_xLinearMatrix_ge_stageDiscrCorrection_of_integral
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_int : ∀ i τ : P.Φ s, xLinearMatrix JR i τ ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range) :
    ERH.MarkedCotangent.stageDiscrCorrection P s ≤
      (2 / (Module.finrank ℚ JR.model.K : ℝ)) *
        Real.log |(Algebra.norm ℚ (xLinearMatrix JR).det : ℝ)| := by
  obtain ⟨hdet_ne, -⟩ := mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix JR
  have hcol_ne (τ : P.Φ s) : xColumnContentIdeal JR τ ≠ 0 := by
    intro h0
    have hzero_col (i : P.Φ s) : xLinearMatrix JR i τ = 0 := by
      have hle : FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR i τ) ≤ 0 :=
        h0 ▸ Finset.le_sup (f := fun j ↦ FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR j τ))
          (Finset.mem_univ i)
      exact (FractionalIdeal.mem_zero_iff (𝓞 JR.model.K)⁰).1
        (hle (FractionalIdeal.mem_spanSingleton_self (𝓞 JR.model.K)⁰ _))
    exact hdet_ne (Matrix.det_eq_zero_of_column_eq_zero τ hzero_col)
  have hcol_le (τ : P.Φ s) : xColumnContentIdeal JR τ ≤ 1 :=
    Finset.sup_le fun i _ x hx ↦ by
      rw [FractionalIdeal.mem_spanSingleton] at hx
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨a, ha⟩ := h_int i τ
      exact (FractionalIdeal.mem_one_iff (𝓞 JR.model.K)⁰).2 ⟨r * a, by rw [map_mul, ha]; rfl⟩
  have hnorm_ge (τ : P.Φ s) : (1 : ℝ) ≤ (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) := by
    obtain ⟨J, hJ⟩ := exists_coeIdeal_eq_of_le_one (hcol_le τ)
    have hJ0 : J ≠ ⊥ := fun hbot ↦ by
      rw [hbot, FractionalIdeal.coeIdeal_bot] at hJ
      exact hcol_ne τ hJ.symm
    have hJ_pos : 1 ≤ J.absNorm := Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 hJ0)
    have hq : FractionalIdeal.absNorm (xColumnContentIdeal JR τ) = (J.absNorm : ℚ) := by
      rw [← hJ, FractionalIdeal.coeIdeal_absNorm]
    rw [hq]
    exact_mod_cast hJ_pos
  have hsum_nonneg :
      (0 : ℝ) ≤ ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) :=
    Finset.sum_nonneg fun τ _ ↦ Real.log_nonneg (hnorm_ge τ)
  have hdeg_nonneg : (0 : ℝ) ≤ 2 / (Module.finrank ℚ JR.model.K : ℝ) := by positivity
  rw [log_absNorm_det_xLinearMatrix_eq_stageDiscrCorrection_add_sum_columnContent JR]
  linarith [mul_nonneg hdeg_nonneg hsum_nonneg]

/-- **Explicit obstruction:** on any `JR : ERH.JointStageRealization P s` with integral
`xLinearMatrix JR`, if `0 < stageDiscrCorrection P s`, then `|Nm (det (xLinearMatrix JR))| ≠ 1`. -/
theorem not_absNorm_det_xLinearMatrix_eq_one_of_integral_of_pos
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_int : ∀ i τ : P.Φ s, xLinearMatrix JR i τ ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range)
    (hpos : 0 < ERH.MarkedCotangent.stageDiscrCorrection P s) :
    |(Algebra.norm ℚ (xLinearMatrix JR).det : ℝ)| ≠ 1 := by
  intro h1
  have hge := log_absNorm_det_xLinearMatrix_ge_stageDiscrCorrection_of_integral JR h_int
  rw [h1, Real.log_one, mul_zero] at hge
  linarith

/-- **All-prime `p`-adic column-primitivity criterion for an integral ideal to equal `⊤`:**
if `K ⊆ ℂ` is a number field, `v : ι → 𝓞 K` is a finite family of algebraic integers, and at every
prime `p` and every `[PadicPlace p]` some entry `v i` is a `p`-adic unit (`‖ιₚ (v i : ℂ)‖ = 1`),
then `Ideal.span (Set.range v) = ⊤`! -/
theorem ideal_span_eq_top_of_forall_padicPlace_exists_norm_eq_one
    {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} (v : ι → 𝓞 K)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ i : ι, ‖ιₚ ((v i : K) : ℂ)‖ = 1) :
    Ideal.span (Set.range v) = ⊤ := by
  by_contra hne
  obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal (Ideal.span (Set.range v)) hne
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have hv0 : ∀ i : ι, v i = 0 := fun i ↦ by
      have : v i ∈ (⊥ : Ideal (𝓞 K)) := hbot ▸ hle (Ideal.subset_span ⟨i, rfl⟩)
      exact Ideal.mem_bot.1 this
    have _ : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
    obtain ⟨ι₂, -⟩ := exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
      (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2))
      (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl 2)).injective
    let _ : PadicPlace 2 := ⟨complexToCp (p := 2) ι₂⟩
    obtain ⟨i, hi⟩ := h_prim 2
    simp [hv0 i] at hi
  let w : FinPlace K := ⟨P, hP_max.isPrime, hP_ne_bot⟩
  obtain ⟨p, -, -, hp_mem : (p : 𝓞 K) ∈ w.asIdeal, hp : p.Prime, -⟩ :=
    w.asIdeal.exists_prime_and_absNorm_eq_pow
  have _ : Fact p.Prime := ⟨hp⟩
  let liftΩ : K →ₐ[ℚ] New.Ω := IsAlgClosed.lift
  let _ : Algebra K New.Ω := liftΩ.toRingHom.toAlgebra
  obtain ⟨θ, hθ⟩ : ∃ θ : New.Ω →+* PadicAlgCl p, (intQpBar p).comap θ = placeOver w :=
    exists_comap_intQpBar_eq (w.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.mpr hp_mem)
  have h_place : placeOfEmb (θ.comp (algebraMap K New.Ω)) = w :=
    (isPlaceOver_placeOfEmb θ).unique (by simpa [hθ] using w.isPlaceOver_placeOver)
  let φ : K →+* PadicAlgCl p := θ.comp (algebraMap K New.Ω)
  have _ : Countable K :=
    (Module.finBasis ℚ K).equivFun.toEquiv.countable_iff.2 inferInstance
  obtain ⟨ιp, hιp⟩ : ∃ ιp : ℂ ≃+* PadicAlgCl p, ∀ x : K, ιp (K.val x) = φ x :=
    exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl K.val.toRingHom φ K.val.injective
      φ.injective
  let _ : PadicPlace p := ⟨complexToCp (p := p) ιp⟩
  obtain ⟨i, hi⟩ := h_prim p
  have hvi_mem : v i ∈ w.asIdeal := hle (Ideal.subset_span ⟨i, rfl⟩)
  have hval_lt : w.valuation K (v i : K) < 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem w (v i)).2 hvi_mem
  have h_equiv := isEquiv_placeOfEmb (σ := φ)
  rw [← h_place] at hval_lt
  have h_not_ge : ¬ (1 : NNReal) ≤ (NormedField.valuation (K := PadicAlgCl p)) (φ (v i : K)) := by
    intro hge
    have h1 := (h_equiv 1 (v i : K)).1 (by simpa [Valuation.comap_apply] using hge)
    have h1' : (1 : WithZero (Multiplicative ℤ)) ≤ (placeOfEmb φ).valuation K (v i : K) := by
      simpa [φ] using h1
    exact not_le_of_gt hval_lt h1'
  have h_val_φ : (NormedField.valuation (K := PadicAlgCl p)) (φ (v i : K)) < 1 :=
    lt_of_not_ge h_not_ge
  have hnorm_lt : ‖φ (v i : K)‖ < 1 := NNReal.coe_lt_coe.2 h_val_φ
  have hnorm_eq : ‖ιₚ ((v i : K) : ℂ)‖ = ‖φ (v i : K)‖ :=
    (norm_algebraMap' ℂ_[p] (ιp (K.val (v i : K)))).trans (congrArg norm (hιp (v i : K)))
  linarith

/-- **STRICTLY WEAKER 1-DIMENSIONAL `p`-ADIC COLUMN-PRIMITIVITY DISCHARGE OF `h_eig` + `C/END-22`
(`hμ_det`) ON WAVE-32 `JR.modelStage` (ZERO DETERMINANT HYPOTHESIS!):**
matches `carbon-2`'s `CMCartierMarkedStage` 1-dimensional per-mark nonvanishing
`∀ τ, ∃ i, ‖coeff (single τ 1) (X i)‖_p = 1` at EVERY prime `p` (even at ramified/wild/`p = 2`
primes where `‖det‖_p` is NOT required to be `1`!) and proves:
1. `∀ τ, xColumnContentIdeal JR τ = 1`,
2. FULL `h_eig` on Wave-32 `JR.modelStage`, AND
3. exact flagship `hμ_det` (`C/END-22`) on Wave-32 `JR.modelStage`! -/
theorem h_eig_and_detHeight_of_xLinearMatrix_padicPrimitiveColumns
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_int_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1)
    (h_prim_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    (∀ τ : P.Φ s, xColumnContentIdeal JR τ = 1) ∧
    (∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
        JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
        y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
          (modelStageReciprocity JR).field).range) ∧
    (∑ τ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity JR).field
          (fun emb ↦ modelStageLogScale JR emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s) := by
  let R := modelStageReciprocity JR
  let : NumberField R.field := R.numberField
  have h_int : ∀ i τ : P.Φ s, xLinearMatrix JR i τ ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range := by
    intro i τ
    have hint_C : IsIntegral ℤ ((xLinearMatrix JR i τ : JR.model.K) : ℂ) :=
      New.isIntegral_of_forall_padicPlace_norm_le_one fun p _ _ ↦ h_int_p p i τ
    have hint_K : IsIntegral ℤ (xLinearMatrix JR i τ) :=
      (isIntegral_algHom_iff JR.model.K.val.toRingHom.toIntAlgHom JR.model.K.val.injective).1 hint_C
    exact ⟨⟨xLinearMatrix JR i τ, hint_K⟩, rfl⟩
  choose v hv using h_int
  have hcol_eq_one (τ : P.Φ s) : xColumnContentIdeal JR τ = 1 := by
    have htop : Ideal.span (Set.range fun i : P.Φ s ↦ v i τ) = ⊤ :=
      ideal_span_eq_top_of_forall_padicPlace_exists_norm_eq_one (fun i ↦ v i τ) fun p _ _ ↦ by
        obtain ⟨i, hi⟩ := h_prim_p p τ
        exact ⟨i, by simpa only [hv i τ] using hi⟩
    have h1_mem : (1 : 𝓞 JR.model.K) ∈ Ideal.span (Set.range fun i : P.Φ s ↦ v i τ) := by
      rw [htop]; exact Submodule.mem_top
    apply le_antisymm
    · refine Finset.sup_le fun i _ x hx ↦ ?_
      rw [FractionalIdeal.mem_spanSingleton] at hx
      obtain ⟨r, rfl⟩ := hx
      exact (FractionalIdeal.mem_one_iff (𝓞 JR.model.K)⁰).2
        ⟨r * v i τ, by rw [map_mul, hv i τ]; rfl⟩
    · intro x hx
      obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 JR.model.K)⁰).1 hx
      have hsup_K : (xColumnContentIdeal JR τ).coeToSubmodule =
          Submodule.span (𝓞 JR.model.K) (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ) :=
        coeToSubmodule_finset_sup_spanSingleton (fun i : P.Φ s ↦ xLinearMatrix JR i τ)
      change algebraMap (𝓞 JR.model.K) JR.model.K r ∈ (xColumnContentIdeal JR τ).coeToSubmodule
      rw [hsup_K]
      have h1_span : (1 : JR.model.K) ∈
          Submodule.span (𝓞 JR.model.K) (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ) := by
        have hmap : algebraMap (𝓞 JR.model.K) JR.model.K 1 ∈
            Submodule.map (Algebra.linearMap (𝓞 JR.model.K) JR.model.K)
              (Ideal.span (Set.range fun i : P.Φ s ↦ v i τ)) :=
          ⟨1, h1_mem, rfl⟩
        rw [Submodule.map_span] at hmap
        have himg : (Algebra.linearMap (𝓞 JR.model.K) JR.model.K) ''
            Set.range (fun i : P.Φ s ↦ v i τ) =
            Set.range (fun i : P.Φ s ↦ xLinearMatrix JR i τ) := by
          ext z; simp only [Set.mem_image, Set.mem_range]
          exact ⟨by rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hv i τ).symm⟩,
            by rintro ⟨i, rfl⟩; exact ⟨v i τ, ⟨i, rfl⟩, hv i τ⟩⟩
        rw [himg, map_one] at hmap
        exact hmap
      have hsm := Submodule.smul_mem _ r h1_span
      simpa [Algebra.smul_def, mul_one] using hsm
  have h_eig :
      ∀ (τ : P.Φ s) (y : R.field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
          JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
          y ∈ (algebraMap (𝓞 R.field) R.field).range := by
    obtain ⟨-, hmem_iff⟩ := mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix JR
    let inc := IntermediateField.inclusion R.extendsModel
    intro τ y
    rw [hmem_iff (Pi.single τ y)]
    have hmv (i : P.Φ s) :
        ((xLinearMatrix JR).map inc.toRingHom *ᵥ Pi.single τ y) i = inc (xLinearMatrix JR i τ) * y := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    change (∀ i : P.Φ s, ((xLinearMatrix JR).map inc.toRingHom *ᵥ Pi.single τ y) i ∈
      (algebraMap (𝓞 R.field) R.field).range) ↔ _
    simp_rw [hmv]
    constructor
    · intro hall
      have h1_mem : (1 : JR.model.K) ∈ (xColumnContentIdeal JR τ).coeToSubmodule := by
        rw [hcol_eq_one τ]
        exact (FractionalIdeal.mem_one_iff (𝓞 JR.model.K)⁰).2 ⟨1, map_one _⟩
      have hsup_K : (xColumnContentIdeal JR τ).coeToSubmodule =
          Submodule.span (𝓞 JR.model.K) (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ) :=
        coeToSubmodule_finset_sup_spanSingleton (fun i : P.Φ s ↦ xLinearMatrix JR i τ)
      have h1_span : (1 : JR.model.K) ∈
          Submodule.span (𝓞 JR.model.K) (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ) :=
        hsup_K ▸ h1_mem
      have hind : ∀ x ∈ Submodule.span (𝓞 JR.model.K) (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ),
          inc x * y ∈ (algebraMap (𝓞 R.field) R.field).range := by
        intro x hx
        refine Submodule.span_induction (p := fun x _ ↦
            inc x * y ∈ (algebraMap (𝓞 R.field) R.field).range) ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨i, rfl⟩; exact hall i
        · rw [map_zero, zero_mul]; exact ⟨0, map_zero _⟩
        · intro u w _ _ hu hw
          obtain ⟨a, ha⟩ := hu; obtain ⟨b, hb⟩ := hw
          exact ⟨a + b, by rw [map_add, ha, hb, map_add, add_mul]⟩
        · intro r u _ hu
          obtain ⟨a, ha⟩ := hu
          refine ⟨ringOfIntegersIncl R.extendsModel r * a, ?_⟩
          rw [map_mul, ha]
          change algebraMap (𝓞 R.field) R.field (ringOfIntegersIncl R.extendsModel r) * (inc u * y) =
            inc (algebraMap (𝓞 JR.model.K) JR.model.K r * u) * y
          rw [map_mul, mul_assoc]
          rfl
      have h1_res := hind 1 h1_span
      rw [map_one, one_mul] at h1_res
      exact h1_res
    · rintro ⟨a, rfl⟩ i
      refine ⟨ringOfIntegersIncl R.extendsModel (v i τ) * a, ?_⟩
      rw [map_mul, ← hv i τ]
      rfl
  exact ⟨hcol_eq_one, h_eig, modelStage_detHeight_of_h_eig JR h_eig⟩

/-- **Direct Wave-32 1-dimensional `p`-adic column-primitivity `h_conj_yz` (`EndpointInputs.lean:327–340`)
supplier for `carbon-5` (`C-CONJ-ASSEMBLE`, ZERO determinant bound required!):** -/
theorem conj_yz_of_jointStageRealization_of_padicPrimitiveColumns_and_constancy
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (h_int_p : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
        ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ ≤ 1)
    (h_prim_p : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
        ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ = 1)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (modelStageReciprocity (JR s)).field :=
        (modelStageReciprocity (JR s)).numberField
      ∀ τ₁ τ₂ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity (JR s)).field
            (fun emb ↦ modelStageLogScale (JR s) emb τ₁) =
          avgOverComplexEmbs (modelStageReciprocity (JR s)).field
            (fun emb ↦ modelStageLogScale (JR s) emb τ₂)) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (JR s).model.s_upper (F s) (μ_emb s)) :=
  ⟨fun s ↦ (modelStageReciprocity (JR s)).field,
   fun s ↦ (modelStageReciprocity (JR s)).numberField,
   fun s ↦ modelStageLogScale (JR s),
   s₁,
   fun s hs τ₁ τ₂ ↦ h_const s hs τ₁ τ₂,
   fun s hs ↦ (h_eig_and_detHeight_of_xLinearMatrix_padicPrimitiveColumns
     (JR s) (h_int_p s hs) (h_prim_p s hs)).2.2,
   fun s _ ↦ (modelStageReciprocity (JR s)).raw⟩

/-- **COMPLETE 6-WAY EQUIVALENCE (`TFAE`) ON WAVE-32 `JR : ERH.JointStageRealization P s` WITH
INTEGRAL `xLinearMatrix JR` (`lead-c 16:28 UTC` Item D — unifying `C-HEIGHT-SUM`, `carbon-4`
`C-HEIGHT-BRIDGE`, `carbon-5` `C-CONJ-ASSEMBLE`, and `carbon-8`/`carbon-2` `M-TANGENT`!):**
under `p`-adic integrality `h_int_p : ∀ p i τ, ‖ιₚ (xLinearMatrix JR i τ)‖ ≤ 1`, ALL SIX of the
following are strictly equivalent:
1. flagship `hμ_det` (`C/END-22`) on `modelStageLogScale JR`,
2. `carbon-4`'s `(2 / [JR.model.K : ℚ]) * log |Nm (det JR.linearPartX)| = stageDiscrCorrection P s`,
3. `∏ τ, FractionalIdeal.absNorm (xColumnContentIdeal JR τ) = 1`,
4. `∀ τ, xColumnContentIdeal JR τ = 1`,
5. `carbon-5`'s `HasPrimitiveJointAxesAt JR` (`h_eig` on `JR.modelStage`),
6. 1-dimensional `p`-adic column primitivity `∀ p τ, ∃ i, ‖ιₚ (xLinearMatrix JR i τ)‖ = 1`! -/
theorem modelStage_detHeight_tfae_of_integral_xLinearMatrix
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_int_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    List.TFAE
      [ (∑ τ : P.Φ s,
            avgOverComplexEmbs (modelStageReciprocity JR).field
              (fun emb ↦ modelStageLogScale JR emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s),
        ((2 / (Module.finrank ℚ JR.model.K : ℝ)) *
            Real.log |(Algebra.norm ℚ JR.linearPartX.val.det : ℝ)| =
          ERH.MarkedCotangent.stageDiscrCorrection P s),
        (∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) = 1),
        (∀ τ : P.Φ s, xColumnContentIdeal JR τ = 1),
        (∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
          Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
            JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
            y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
              (modelStageReciprocity JR).field).range),
        (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
          ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1) ] := by
  let R := modelStageReciprocity JR
  let : NumberField R.field := R.numberField
  have h_int : ∀ i τ : P.Φ s, xLinearMatrix JR i τ ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range := by
    intro i τ
    have hint_C : IsIntegral ℤ ((xLinearMatrix JR i τ : JR.model.K) : ℂ) :=
      New.isIntegral_of_forall_padicPlace_norm_le_one fun p _ _ ↦ h_int_p p i τ
    have hint_K : IsIntegral ℤ (xLinearMatrix JR i τ) :=
      (isIntegral_algHom_iff JR.model.K.val.toRingHom.toIntAlgHom JR.model.K.val.injective).1 hint_C
    exact ⟨⟨xLinearMatrix JR i τ, hint_K⟩, rfl⟩
  obtain ⟨hdet_ne, -⟩ := mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix JR
  have hcol_ne (τ : P.Φ s) : xColumnContentIdeal JR τ ≠ 0 := by
    intro h0
    have hzero_col (i : P.Φ s) : xLinearMatrix JR i τ = 0 := by
      have hle : FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR i τ) ≤ 0 :=
        h0 ▸ Finset.le_sup (f := fun j ↦ FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR j τ))
          (Finset.mem_univ i)
      exact (FractionalIdeal.mem_zero_iff (𝓞 JR.model.K)⁰).1
        (hle (FractionalIdeal.mem_spanSingleton_self (𝓞 JR.model.K)⁰ _))
    exact hdet_ne (Matrix.det_eq_zero_of_column_eq_zero τ hzero_col)
  have hcol_le (τ : P.Φ s) : xColumnContentIdeal JR τ ≤ 1 :=
    Finset.sup_le fun i _ x hx ↦ by
      rw [FractionalIdeal.mem_spanSingleton] at hx
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨a, ha⟩ := h_int i τ
      exact (FractionalIdeal.mem_one_iff (𝓞 JR.model.K)⁰).2 ⟨r * a, by rw [map_mul, ha]; rfl⟩
  have hnorm_ge (τ : P.Φ s) : (1 : ℝ) ≤ (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) := by
    obtain ⟨J, hJ⟩ := exists_coeIdeal_eq_of_le_one (hcol_le τ)
    have hJ0 : J ≠ ⊥ := fun hbot ↦ by
      rw [hbot, FractionalIdeal.coeIdeal_bot] at hJ
      exact hcol_ne τ hJ.symm
    have hJ_pos : 1 ≤ J.absNorm := Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 hJ0)
    have hq : FractionalIdeal.absNorm (xColumnContentIdeal JR τ) = (J.absNorm : ℚ) := by
      rw [← hJ, FractionalIdeal.coeIdeal_absNorm]
    rw [hq]
    exact_mod_cast hJ_pos
  tfae_have 1 ↔ 2 := JR.canonicalScaledReciprocity_detHeight_iff_log_norm_det_linearPartX
  tfae_have 1 ↔ 3 := modelStage_detHeight_iff_xColumnContentNorm JR
  tfae_have 3 → 4 := by
    intro hprod τ
    have hnorm_eq : (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) = 1 := by
      have hrest : (1 : ℝ) ≤ ∏ σ ∈ Finset.univ.erase τ,
          (FractionalIdeal.absNorm (xColumnContentIdeal JR σ) : ℝ) := by
        have hsub (S : Finset (P.Φ s)) :
            (1 : ℝ) ≤ ∏ σ ∈ S, (FractionalIdeal.absNorm (xColumnContentIdeal JR σ) : ℝ) := by
          induction S using Finset.induction with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.prod_insert ha]
            nlinarith [hnorm_ge a]
        exact hsub (Finset.univ.erase τ)
      have hsplit : (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) *
          ∏ σ ∈ Finset.univ.erase τ, (FractionalIdeal.absNorm (xColumnContentIdeal JR σ) : ℝ) = 1 :=
        (Finset.mul_prod_erase Finset.univ
          (fun σ ↦ (FractionalIdeal.absNorm (xColumnContentIdeal JR σ) : ℝ))
          (Finset.mem_univ τ)).trans hprod
      have hle1 : (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) ≤ 1 := by
        nlinarith [hnorm_ge τ]
      exact le_antisymm hle1 (hnorm_ge τ)
    obtain ⟨J, hJ⟩ := exists_coeIdeal_eq_of_le_one (hcol_le τ)
    have hJ_norm : J.absNorm = 1 := by
      have hq : FractionalIdeal.absNorm (xColumnContentIdeal JR τ) = (J.absNorm : ℚ) := by
        rw [← hJ, FractionalIdeal.coeIdeal_absNorm]
      have hR : (J.absNorm : ℝ) = 1 := by
        have : (J.absNorm : ℝ) = (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) := by
          exact_mod_cast hq.symm
        exact this.trans hnorm_eq
      exact_mod_cast hR
    rw [← hJ, Ideal.absNorm_eq_one_iff.1 hJ_norm, FractionalIdeal.coeIdeal_top]
  tfae_have 4 → 6 := by
    intro hcol p _ _ τ
    by_contra hall
    push Not at hall
    have hlt (i : P.Φ s) : ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ < 1 :=
      lt_of_le_of_ne (h_int_p p i τ) (hall i)
    have h1_mem : (1 : JR.model.K) ∈ (xColumnContentIdeal JR τ).coeToSubmodule := by
      rw [hcol τ]
      exact (FractionalIdeal.mem_one_iff (𝓞 JR.model.K)⁰).2 ⟨1, map_one _⟩
    have hsup_K : (xColumnContentIdeal JR τ).coeToSubmodule =
        Submodule.span (𝓞 JR.model.K) (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ) :=
      coeToSubmodule_finset_sup_spanSingleton (fun i : P.Φ s ↦ xLinearMatrix JR i τ)
    have h1_span : (1 : JR.model.K) ∈
        Submodule.span (𝓞 JR.model.K) (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ) :=
      hsup_K ▸ h1_mem
    have hind : ∀ x ∈ Submodule.span (𝓞 JR.model.K) (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ),
        ‖ιₚ ((x : JR.model.K) : ℂ)‖ < 1 := by
      intro x hx
      refine Submodule.span_induction (p := fun x _ ↦ ‖ιₚ ((x : JR.model.K) : ℂ)‖ < 1)
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩; exact hlt i
      · simp
      · intro u w _ _ hu hw
        have hadd : ιₚ (((u + w : JR.model.K) : ℂ)) = ιₚ ((u : JR.model.K) : ℂ) + ιₚ ((w : JR.model.K) : ℂ) := by
          simp
        rw [hadd]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hu hw)
      · intro r u _ hu
        have hmul : ιₚ (((r • u : JR.model.K) : ℂ)) =
            ιₚ (((r : JR.model.K) : ℂ)) * ιₚ ((u : JR.model.K) : ℂ) := by
          change ιₚ (JR.model.K.val (algebraMap (𝓞 JR.model.K) JR.model.K r * u)) = _
          simp
        rw [hmul, norm_mul]
        have hr_le : ‖ιₚ (((r : JR.model.K) : ℂ))‖ ≤ 1 :=
          New.norm_iota_le_one_of_isIntegral (r.2.map JR.model.K.val.toIntAlgHom) p
        exact (mul_le_of_le_one_left (norm_nonneg _) hr_le).trans_lt hu
    have h1_lt := hind 1 h1_span
    simp at h1_lt
  tfae_have 6 → 5 := fun h_prim ↦
    (h_eig_and_detHeight_of_xLinearMatrix_padicPrimitiveColumns JR h_int_p h_prim).2.1
  tfae_have 5 → 1 := fun h_eig ↦ modelStage_detHeight_of_h_eig JR h_eig
  tfae_finish

/-- **AUTOMATIC UNRAMIFIED-PRIME UNIT JACOBIAN (`M-TANGENT` / `D1` bonus):**
on any Wave-32 `JR : ERH.JointStageRealization P s` with integral `xLinearMatrix JR`, if
`∏ τ, absNorm (xColumnContentIdeal JR τ) = 1` (equivalently `hμ_det`, `h_eig`, or 1D `p`-adic column
primitivity!), then at **EVERY prime `p` not dividing `(NumberField.discr (P.E s)).natAbs`** and
every `[PadicPlace p]`, **`‖ιₚ (((xLinearMatrix JR).det : JR.model.K) : ℂ)‖ = 1`** holds
AUTOMATICALLY! -/
theorem norm_det_xLinearMatrix_eq_one_of_not_dvd_discr
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_int_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1)
    (h_prod : ∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) = 1)
    (p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (hndvd : ¬ p ∣ (NumberField.discr (P.E s)).natAbs) :
    ‖ιₚ (((xLinearMatrix JR).det : JR.model.K) : ℂ)‖ = 1 := by
  have h_int : ∀ i τ : P.Φ s, xLinearMatrix JR i τ ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range := by
    intro i τ
    have hint_C : IsIntegral ℤ ((xLinearMatrix JR i τ : JR.model.K) : ℂ) :=
      New.isIntegral_of_forall_padicPlace_norm_le_one fun q _ _ ↦ h_int_p q i τ
    have hint_K : IsIntegral ℤ (xLinearMatrix JR i τ) :=
      (isIntegral_algHom_iff JR.model.K.val.toRingHom.toIntAlgHom JR.model.K.val.injective).1 hint_C
    exact ⟨⟨xLinearMatrix JR i τ, hint_K⟩, rfl⟩
  choose v hv using h_int
  let detInt : 𝓞 JR.model.K := (Matrix.of v).det
  have hdet_coe : (detInt : JR.model.K) = (xLinearMatrix JR).det := by
    change algebraMap (𝓞 JR.model.K) JR.model.K (Matrix.of v).det = _
    rw [RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i τ ↦ hv i τ)
  have hpow4 := absNorm_det_xLinearMatrix_pow_four_mul_eq JR
  rw [h_prod, one_pow, mul_one] at hpow4
  have hnorm_abs : |(Algebra.norm ℚ (xLinearMatrix JR).det : ℝ)| =
      ((Algebra.norm ℤ detInt).natAbs : ℝ) := by
    have hq : ((Algebra.norm ℤ detInt : ℤ) : ℚ) = Algebra.norm ℚ (detInt : JR.model.K) :=
      Algebra.coe_norm_int detInt
    rw [← hdet_coe, ← hq]
    simp only [Rat.cast_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hnorm_abs] at hpow4
  have hnat : (Algebra.norm ℤ detInt).natAbs ^ 4 *
      (((NumberField.discr k).natAbs * P.d) ^ Module.finrank P.F (P.E s)) ^
        Module.finrank ℚ JR.model.K =
      (NumberField.discr (P.E s)).natAbs ^ Module.finrank ℚ JR.model.K := by
    exact_mod_cast hpow4
  have hdvd_pow : (Algebra.norm ℤ detInt).natAbs ^ 4 ∣
      (NumberField.discr (P.E s)).natAbs ^ Module.finrank ℚ JR.model.K :=
    ⟨_, hnat.symm⟩
  have hndvd_norm : ¬ p ∣ (Algebra.norm ℤ detInt).natAbs := by
    intro hdiv
    have hdiv4 : p ∣ (Algebra.norm ℤ detInt).natAbs ^ 4 := dvd_pow hdiv (by decide)
    exact hndvd (hp.out.dvd_of_dvd_pow (hdiv4.trans hdvd_pow))
  have hcop : Nat.Coprime p (Algebra.norm ℤ detInt).natAbs :=
    hp.out.coprime_iff_not_dvd.2 hndvd_norm
  have hnorm_prod_one : ‖ιₚ (((Algebra.norm ℤ detInt : ℤ) : ℂ))‖ = 1 := by
    rw [map_intCast]
    rcases Int.natAbs_eq (Algebra.norm ℤ detInt) with h | h
    · rw [h, Int.cast_natCast]; exact hcop.norm_natCast_eq_one ℂ_[p]
    · rw [h, Int.cast_neg, norm_neg, Int.cast_natCast]; exact hcop.norm_natCast_eq_one ℂ_[p]
  have hprod_eq : ∏ σ : JR.model.K →ₐ[ℚ] ℂ, ‖ιₚ (σ (detInt : JR.model.K))‖ = 1 := by
    have hC : ((Algebra.norm ℤ detInt : ℤ) : ℂ) = ∏ σ : JR.model.K →ₐ[ℚ] ℂ, σ (detInt : JR.model.K) := by
      have hq : ((Algebra.norm ℤ detInt : ℤ) : ℚ) = Algebra.norm ℚ (detInt : JR.model.K) :=
        Algebra.coe_norm_int detInt
      have hC' := congrArg (algebraMap ℚ ℂ) hq
      rw [Algebra.norm_eq_prod_embeddings ℚ ℂ (detInt : JR.model.K)] at hC'
      simpa using hC'
    rw [← norm_prod, ← map_prod, ← hC]
    exact hnorm_prod_one
  have hle_all (σ : JR.model.K →ₐ[ℚ] ℂ) : ‖ιₚ (σ (detInt : JR.model.K))‖ ≤ 1 :=
    New.norm_iota_le_one_of_isIntegral (detInt.2.map σ.toRingHom.toIntAlgHom) p
  have hsplit : ‖ιₚ (JR.model.K.val (detInt : JR.model.K))‖ *
      ∏ σ ∈ Finset.univ.erase JR.model.K.val, ‖ιₚ (σ (detInt : JR.model.K))‖ = 1 :=
    (Finset.mul_prod_erase Finset.univ
      (fun σ : JR.model.K →ₐ[ℚ] ℂ ↦ ‖ιₚ (σ (detInt : JR.model.K))‖)
      (Finset.mem_univ JR.model.K.val)).trans hprod_eq
  have hrest_le : ∏ σ ∈ Finset.univ.erase JR.model.K.val, ‖ιₚ (σ (detInt : JR.model.K))‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun σ _ ↦ norm_nonneg _) (fun σ _ ↦ hle_all σ)
  have hrest_nonneg : 0 ≤ ∏ σ ∈ Finset.univ.erase JR.model.K.val, ‖ιₚ (σ (detInt : JR.model.K))‖ :=
    Finset.prod_nonneg fun σ _ ↦ norm_nonneg _
  rw [← hdet_coe]
  change ‖ιₚ (JR.model.K.val (detInt : JR.model.K))‖ = 1
  exact le_antisymm (hle_all JR.model.K.val) (by nlinarith [norm_nonneg (ιₚ (JR.model.K.val (detInt : JR.model.K)))])

/-- **Prime-by-prime implication:** at any fixed prime `p` and `[PadicPlace p]`, if a square matrix
`M` has `p`-adic integral entries `‖ιₚ (M i τ)‖ ≤ 1` and `p`-adic unit determinant `‖ιₚ (det M)‖ = 1`,
then every column of `M` has a `p`-adic unit entry (`∀ τ, ∃ i, ‖ιₚ (M i τ)‖ = 1`). -/
lemma exists_padic_column_unit_of_norm_det_eq_one
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M : Matrix ι ι ℂ)
    (h_int : ∀ i τ : ι, ‖ιₚ (M i τ)‖ ≤ 1)
    (h_det : ‖ιₚ M.det‖ = 1) (τ₀ : ι) :
    ∃ i : ι, ‖ιₚ (M i τ₀)‖ = 1 := by
  by_contra hall
  push Not at hall
  have hlt (i : ι) : ‖ιₚ (M i τ₀)‖ < 1 := lt_of_le_of_ne (h_int i τ₀) (hall i)
  have hterm_lt (σ : Equiv.Perm ι) :
      ‖ιₚ ((Equiv.Perm.sign σ : ℤ) • ∏ τ : ι, M (σ τ) τ)‖ < 1 := by
    rw [zsmul_eq_mul, map_mul, map_intCast, map_prod, norm_mul, norm_prod]
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ_[p])‖ ≤ 1 :=
      IsUltrametricDist.norm_intCast_le_one ℂ_[p] _
    have hprod_lt : ∏ τ : ι, ‖ιₚ (M (σ τ) τ)‖ < 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
      have hrest : ∏ τ ∈ Finset.univ.erase τ₀, ‖ιₚ (M (σ τ) τ)‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun τ _ ↦ norm_nonneg _) (fun τ _ ↦ h_int (σ τ) τ)
      have hrest_nn : 0 ≤ ∏ τ ∈ Finset.univ.erase τ₀, ‖ιₚ (M (σ τ) τ)‖ :=
        Finset.prod_nonneg fun τ _ ↦ norm_nonneg _
      nlinarith [hlt (σ τ₀), norm_nonneg (ιₚ (M (σ τ₀) τ₀))]
    exact (mul_le_of_le_one_left (Finset.prod_nonneg fun τ _ ↦ norm_nonneg _) hsign).trans_lt hprod_lt
  have hsum_lt : ∀ S : Finset (Equiv.Perm ι),
      ‖∑ σ ∈ S, ιₚ ((Equiv.Perm.sign σ : ℤ) • ∏ τ : ι, M (σ τ) τ)‖ < 1 := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hterm_lt a) ih)
  have hdet_eq : ιₚ M.det = ∑ σ : Equiv.Perm ι, ιₚ ((Equiv.Perm.sign σ : ℤ) • ∏ τ : ι, M (σ τ) τ) := by
    rw [Matrix.det_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq] at h_det
  linarith [hsum_lt Finset.univ]

/-- **NON-VACUOUS PRIME-BY-PRIME HYBRID `M-TANGENT` / `D1` → `h_eig` + `hμ_det` + AUTOMATIC
UNRAMIFIED UNIT JACOBIAN SUPPLIER (`lead-c 16:28 UTC` Item D):**
on Wave-32 `JR : ERH.JointStageRealization P s`, from `p`-adic integrality `h_int_p` and, at each
prime `p` and `[PadicPlace p]`, **EITHER** `‖ιₚ (det (xLinearMatrix JR))‖ = 1` (valid at unramified
primes `p ∤ discr (P.E s)`) **OR** 1D column primitivity `∀ τ, ∃ i, ‖ιₚ (xLinearMatrix JR i τ)‖ = 1`
(required at ramified primes `p ∣ discr (P.E s)` where unit determinant is impossible!), proves:
1. `∀ τ, xColumnContentIdeal JR τ = 1`,
2. FULL `h_eig` (`HasPrimitiveJointAxesAt JR`) on `JR.modelStage`,
3. exact flagship `hμ_det` (`C/END-22`),
4. `carbon-4`'s `(2 / [JR.model.K : ℚ]) * log |Nm (det JR.linearPartX)| = stageDiscrCorrection P s`, AND
5. automatic unit Jacobian `‖ιₚ (det (xLinearMatrix JR))‖ = 1` at every prime `p ∤ (discr (P.E s)).natAbs`! -/
theorem h_eig_and_detHeight_of_xLinearMatrix_hybrid_padic
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_int_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1)
    (h_hybrid : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ‖ιₚ (((xLinearMatrix JR).det : JR.model.K) : ℂ)‖ = 1 ∨
        ∀ τ : P.Φ s, ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    (∀ τ : P.Φ s, xColumnContentIdeal JR τ = 1) ∧
    (∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
        JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
        y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
          (modelStageReciprocity JR).field).range) ∧
    (∑ τ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity JR).field
          (fun emb ↦ modelStageLogScale JR emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
    ((2 / (Module.finrank ℚ JR.model.K : ℝ)) *
        Real.log |(Algebra.norm ℚ JR.linearPartX.val.det : ℝ)| =
      ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ (NumberField.discr (P.E s)).natAbs →
        ‖ιₚ (((xLinearMatrix JR).det : JR.model.K) : ℂ)‖ = 1) := by
  have h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1 := by
    intro p _ _ τ
    rcases h_hybrid p with hdet | hcol
    · have hdetM : ((xLinearMatrix JR).map JR.model.K.val.toRingHom).det =
          ((xLinearMatrix JR).det : ℂ) := by
        simpa using (JR.model.K.val.toRingHom.map_det (xLinearMatrix JR)).symm
      exact exists_padic_column_unit_of_norm_det_eq_one
        ((xLinearMatrix JR).map JR.model.K.val.toRingHom)
        (fun i τ' ↦ h_int_p p i τ') (by rw [hdetM]; exact hdet) τ
    · exact hcol τ
  obtain ⟨hcol, heig, hdetH⟩ :=
    h_eig_and_detHeight_of_xLinearMatrix_padicPrimitiveColumns JR h_int_p h_prim
  have hprod : ∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) = 1 :=
    Finset.prod_eq_one fun τ _ ↦ by rw [hcol τ, FractionalIdeal.absNorm_one, Rat.cast_one]
  refine ⟨hcol, heig, hdetH,
    (JR.canonicalScaledReciprocity_detHeight_iff_log_norm_det_linearPartX).1 hdetH,
    fun p _ _ hndvd ↦ norm_det_xLinearMatrix_eq_one_of_not_dvd_discr JR h_int_p hprod p hndvd⟩

/-- **Direct Wave-32 non-vacuous hybrid prime-by-prime `h_conj_yz` (`EndpointInputs.lean:327–340`)
supplier for `carbon-5` (`C-CONJ-ASSEMBLE`):**
accepts unit Jacobian at good primes (`p ∤ discr(P.E s)`) AND 1D column primitivity at ramified
primes (`p ∣ discr(P.E s)`), with ZERO vacuous global unit-determinant hypothesis! -/
theorem conj_yz_of_jointStageRealization_of_hybrid_padic_and_constancy
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (h_int_p : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
        ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ ≤ 1)
    (h_hybrid : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ‖ιₚ (((xLinearMatrix (JR s)).det : (JR s).model.K) : ℂ)‖ = 1 ∨
          ∀ τ : P.Φ s, ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ = 1)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (modelStageReciprocity (JR s)).field :=
        (modelStageReciprocity (JR s)).numberField
      ∀ τ₁ τ₂ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity (JR s)).field
            (fun emb ↦ modelStageLogScale (JR s) emb τ₁) =
          avgOverComplexEmbs (modelStageReciprocity (JR s)).field
            (fun emb ↦ modelStageLogScale (JR s) emb τ₂)) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (JR s).model.s_upper (F s) (μ_emb s)) :=
  ⟨fun s ↦ (modelStageReciprocity (JR s)).field,
   fun s ↦ (modelStageReciprocity (JR s)).numberField,
   fun s ↦ modelStageLogScale (JR s),
   s₁,
   fun s hs τ₁ τ₂ ↦ h_const s hs τ₁ τ₂,
   fun s hs ↦ (h_eig_and_detHeight_of_xLinearMatrix_hybrid_padic
     (JR s) (h_int_p s hs) (h_hybrid s hs)).2.2.1,
   fun s _ ↦ (modelStageReciprocity (JR s)).raw⟩

/-- **EXACT EQUIVALENCE BETWEEN `D2` (`HasIntegralMarkedTangents`) AND INTEGRALITY OF
`xLinearMatrix JR` ON WAVE-32 `JR.modelStage` (`D2 ↔ C-HEIGHT-SUM`):**
unconditionally on any `JR : ERH.JointStageRealization P s`, the global marked tangents of
`JR.modelStage` are integral over `Spec (𝓞 JR.model.K)` **if and only if** every entry of
`xLinearMatrix JR` lies in `𝓞 JR.model.K`! -/
theorem hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_integral
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    JR.modelStage.HasIntegralMarkedTangents (T := JR.model) ↔
      ∀ i τ : P.Φ s, xLinearMatrix JR i τ ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range := by
  let : ModuleObj (𝓞 (P.E s)) JR.modelStage.principal.group := JR.modelStage.action
  obtain ⟨V_M, z_M, m_M, hz_M_lie, h0_M, hX_deriv⟩ :=
    exists_modelStage_originLieChart_xLinearMatrix JR
  let σ : JR.model.K →+* ℂ := JR.model.K.val.toRingHom
  have hvec (τ : P.Φ s) :
      (fun y : P.Φ s × Unit ↦ JR.model.s_upper y.1 * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1) =
        (Pi.single (τ, ()) (JR.model.s_upper τ) : P.Φ s × Unit → ℂ) := by
    funext ⟨i, ⟨⟩⟩
    by_cases h : i = τ <;> simp [h]
  have hfderiv_col (τ i : P.Φ s) :
      fderiv ℂ (fun v ↦ PointFn.ofSection (z_M i) (of ℂ)
        ((JR.modelStage.geometricChart (TM := JR.model)).chart.expMap v).left) 0
        (Pi.single (τ, ()) (JR.model.s_upper τ)) =
      σ (xLinearMatrix JR i τ) := by
    have h1 := congrFun (hX_deriv (Pi.single τ 1)) i
    rw [hvec τ] at h1
    have hL : ((xLinearMatrix JR).map σ *ᵥ Pi.single τ (1 : ℂ)) i = σ (xLinearMatrix JR i τ) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    exact h1.symm.trans hL
  constructor
  · intro hint i τ
    obtain ⟨x, hx, hjet⟩ := hint (τ, ())
    let C := (JR.modelStage.geometricChart (TM := JR.model)).chart
    let w : P.Φ s × Unit → ℂ := Pi.single (τ, ()) (JR.model.s_upper τ)
    obtain ⟨t, ht, j, jet, _, coords⟩ :=
      New.Arakelov.exists_tangent_of_jet (A := JR.modelStage.principal.group) (O := 𝓞 (P.E s))
        σ C.expMap (C.holomorphic 0) w
    have base : specMap (dualMap σ) ≫ genDualBase JR.model.K = t := by
      rw [← ht, ← inlHom_comp_genericBase JR.model.K, ← Spec.map_comp_assoc, ← ofHom_comp,
        dualMap_comp_inlHom, ofHom_comp, Spec.map_comp, Category.assoc]
    let u := New.Arakelov.dualRestrict σ base (genericTangent JR.modelStage.principal.group x)
    have hleft_eq : j.left = u.left := by
      have hjet' : IsJet (fun v ↦ (C.expMap v).left) 0 (LinearMap.applyₗ w) u.left := by
        have hcomp : specMap (dualMap (σ.comp (algebraMap (𝓞 JR.model.K) JR.model.K))) ≫ x.left = u.left := by
          rw [dualMap_comp]
          change Spec.map (ofHom (dualIncl JR.model.K) ≫ ofHom (dualMap σ)) ≫ x.left = _
          rw [Spec.map_comp, Category.assoc]
          rfl
        rwa [← hcomp]
      exact jet.unique hjet'
    have hju : j = u := Over.OverMorphism.ext hleft_eq
    have hcoord_eq : σ (xLinearMatrix JR i τ) = σ (lieCoords JR.modelStage.principal.group z_M x i) := by
      have h1 : σ (xLinearMatrix JR i τ) = (tangentCoords z_M j i).snd :=
        (hfderiv_col τ i).symm.trans (coords z_M hz_M_lie i).symm
      rw [h1, hju]
      change (tangentCoords z_M (New.Arakelov.dualRestrict σ base _) i).snd = _
      rw [New.Arakelov.tangentCoords_dualRestrict σ base
        (hz_M_lie.zero_landsIn (inlHom_comp_genericBase JR.model.K))
        hx.isInfinitesimal_genericTangent]
      simp [snd_dualMap, lieCoords]
    have h_eq : xLinearMatrix JR i τ = lieCoords JR.modelStage.principal.group z_M x i :=
      JR.model.K.val.injective hcoord_eq
    rw [h_eq]
    exact (mem_lieLattice_iff_range_of_isEtaleChart_zero hz_M_lie h0_M
      (lieCoords JR.modelStage.principal.group z_M x)).1 (Submodule.subset_span ⟨x, hx, rfl⟩) i
  · intro h_int ⟨τ, ⟨⟩⟩
    let c : P.Φ s → JR.model.K := fun i ↦ xLinearMatrix JR i τ
    have hc : c ∈ lieLattice JR.modelStage.principal.group z_M :=
      (mem_lieLattice_iff_range_of_isEtaleChart_zero hz_M_lie h0_M c).2 fun i ↦ h_int i τ
    exact New.Arakelov.exists_integral_tangent_of_jet_coords hz_M_lie σ
      (JR.modelStage.geometricChart (TM := JR.model)).chart.expMap
      ((JR.modelStage.geometricChart (TM := JR.model)).chart.holomorphic 0)
      (Pi.single (τ, ()) (JR.model.s_upper τ)) c hc (fun i ↦ hfderiv_col τ i)

/-- **`p`-adic form of `D2` (`HasIntegralMarkedTangents`) ↔ `p`-adic integrality of `xLinearMatrix JR`:** -/
theorem hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_padicIntegral
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    JR.modelStage.HasIntegralMarkedTangents (T := JR.model) ↔
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
        ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1 := by
  rw [hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_integral JR]
  constructor
  · intro h_int p _ _ i τ
    obtain ⟨a, ha⟩ := h_int i τ
    rw [← ha]
    exact New.norm_iota_le_one_of_isIntegral (a.2.map JR.model.K.val.toIntAlgHom) p
  · intro h_int_p i τ
    have hint_C : IsIntegral ℤ ((xLinearMatrix JR i τ : JR.model.K) : ℂ) :=
      New.isIntegral_of_forall_padicPlace_norm_le_one fun p _ _ ↦ h_int_p p i τ
    have hint_K : IsIntegral ℤ (xLinearMatrix JR i τ) :=
      (isIntegral_algHom_iff JR.model.K.val.toRingHom.toIntAlgHom JR.model.K.val.injective).1 hint_C
    exact ⟨⟨xLinearMatrix JR i τ, hint_K⟩, rfl⟩

/-- **Complete 6-way `TFAE` on Wave-32 `JR.modelStage` directly under `D2` (`HasIntegralMarkedTangents`):** -/
theorem modelStage_detHeight_tfae_of_hasIntegralMarkedTangents
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_int : JR.modelStage.HasIntegralMarkedTangents (T := JR.model)) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    List.TFAE
      [ (∑ τ : P.Φ s,
            avgOverComplexEmbs (modelStageReciprocity JR).field
              (fun emb ↦ modelStageLogScale JR emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s),
        ((2 / (Module.finrank ℚ JR.model.K : ℝ)) *
            Real.log |(Algebra.norm ℚ JR.linearPartX.val.det : ℝ)| =
          ERH.MarkedCotangent.stageDiscrCorrection P s),
        (∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) = 1),
        (∀ τ : P.Φ s, xColumnContentIdeal JR τ = 1),
        (∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
          Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
            JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
            y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
              (modelStageReciprocity JR).field).range),
        (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
          ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1) ] :=
  modelStage_detHeight_tfae_of_integral_xLinearMatrix JR
    ((hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_padicIntegral JR).1 h_int)

/-- **Direct `D2` (`HasIntegralMarkedTangents`) + 1D `p`-adic column primitivity → `xColumnContentIdeal = 1`,
`h_eig`, `hμ_det`, `carbon-4`'s `det linearPartX` identity, AND automatic unramified unit Jacobian:** -/
theorem h_eig_and_detHeight_of_hasIntegralMarkedTangents_and_padicPrimitiveColumns
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_int : JR.modelStage.HasIntegralMarkedTangents (T := JR.model))
    (h_prim_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    (∀ τ : P.Φ s, xColumnContentIdeal JR τ = 1) ∧
    (∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
        JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
        y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
          (modelStageReciprocity JR).field).range) ∧
    (∑ τ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity JR).field
          (fun emb ↦ modelStageLogScale JR emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
    ((2 / (Module.finrank ℚ JR.model.K : ℝ)) *
        Real.log |(Algebra.norm ℚ JR.linearPartX.val.det : ℝ)| =
      ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ (NumberField.discr (P.E s)).natAbs →
        ‖ιₚ (((xLinearMatrix JR).det : JR.model.K) : ℂ)‖ = 1) :=
  h_eig_and_detHeight_of_xLinearMatrix_hybrid_padic JR
    ((hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_padicIntegral JR).1 h_int)
    (fun p _ _ ↦ Or.inr (h_prim_p p))

end XJacobianHeightSum

/-! ## §6. Conditional `h_eig`, `hμ_det`, `D2`, 1D Column Primitivity & Unramified Unit Jacobian Under Eigen-Chart / Scale Match (`CanonicalStageChart`) -/

section AutomaticCanonicalStageHeightSum

open MvPowerSeries Matrix

/-- **All-seven discharge on a `JR : ERH.JointStageRealization P s` equipped with a matching
diagonal CM eigen-Lie-chart `(V_e, z_e, t_e, c_eig)` on `JR.modelStage`** satisfying
`JR.model.s_upper τ = JR.model.K.val (c_eig τ) * t_e τ` and exact `𝓞 JR.model.K`-eigenlines
`Pi.single τ x ∈ lieLattice z_e ↔ ∃ a : 𝓞 JR.model.K, x = a * c_eig τ`.
Note: this is conditional on that eigen-chart and scale equality (it does not prove `h_conj_axes`
for an arbitrary joint realization). Under those hypotheses, all seven hold:
1. `D2`: `JR.modelStage.HasIntegralMarkedTangents (T := JR.model)`,
2. all-prime `p`-adic integrality `∀ p i τ, ‖ιₚ (xLinearMatrix JR i τ)‖ ≤ 1`,
3. all-prime 1D `p`-adic column primitivity `∀ p τ, ∃ i, ‖ιₚ (xLinearMatrix JR i τ)‖ = 1`
   (including `p = 2` and all ramified primes `p ∣ discr (P.E s)`),
4. `∀ τ, xColumnContentIdeal JR τ = 1`,
5. `h_eig` (`HasPrimitiveJointAxesAt JR`) on `JR.modelStage`,
6. `hμ_det` (`C/END-22`) on `modelStageLogScale JR`, and
7. unramified unit Jacobian `∀ p ∤ (discr (P.E s)).natAbs, ‖ιₚ (det (xLinearMatrix JR))‖ = 1`. -/
theorem all_properties_of_eigenChart_and_scale_eq
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    {V_e : JR.modelStage.principal.group.left.Opens}
    {z_e : P.Φ s → Γ(JR.modelStage.principal.group.left, V_e)}
    {m_e : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of JR.model.K)}
    (hz_e : letI := JR.modelStage.action
      IsLieChart JR.modelStage.principal.group (genericBase JR.model.K) V_e z_e m_e)
    {t_e : P.Φ s → ℂ} {c_eig : P.Φ s → JR.model.K}
    (ht_e : ∀ τ : P.Φ s, t_e τ ≠ 0)
    (hc_eig : ∀ τ : P.Φ s, c_eig τ ≠ 0)
    (hs_eq : ∀ τ : P.Φ s, JR.model.s_upper τ = JR.model.K.val (c_eig τ) * t_e τ)
    (hder_e : ∀ i j : P.Φ s,
      fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
          PointFn.ofSection (z_e i) (of ℂ) (JR.modelStage.chart.expMap v).left) 0
        (Pi.single (j, ()) 1) = if i = j then (t_e j)⁻¹ else 0)
    (heig_e : ∀ (τ : P.Φ s) (x : JR.model.K),
      Pi.single τ x ∈ lieLattice JR.modelStage.principal.group z_e ↔
        ∃ a : 𝓞 JR.model.K, x = algebraMap (𝓞 JR.model.K) JR.model.K a * c_eig τ) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    JR.modelStage.HasIntegralMarkedTangents (T := JR.model) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1) ∧
    (∀ τ : P.Φ s, xColumnContentIdeal JR τ = 1) ∧
    (∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
        JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
        y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
          (modelStageReciprocity JR).field).range) ∧
    (∑ τ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity JR).field
          (fun emb ↦ modelStageLogScale JR emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ (NumberField.discr (P.E s)).natAbs →
        ‖ιₚ (((xLinearMatrix JR).det : JR.model.K) : ℂ)‖ = 1) := by
  let : ModuleObj (𝓞 (P.E s)) JR.modelStage.principal.group := JR.modelStage.action
  obtain ⟨V_M, z_M, m_M, hz_M_lie, h0_M, hX_deriv⟩ :=
    exists_modelStage_originLieChart_xLinearMatrix JR
  let B_e : GL (P.Φ s) JR.model.K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal c_eig) (by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun τ _ ↦ hc_eig τ)
  have hB_e (v : P.Φ s → ℂ) :
      B_e.val.map JR.model.K.val *ᵥ v =
        JR.modelStage.geometricChart.chart.coordinateDeriv z_e (fun y ↦ JR.model.s_upper y.1 * v y.1) := by
    have hv_sum : (fun y : P.Φ s × Unit ↦ JR.model.s_upper y.1 * v y.1) =
        ∑ j : P.Φ s, (JR.model.s_upper j * v j) • (Pi.single (j, ()) (1 : ℂ) : P.Φ s × Unit → ℂ) := by
      funext ⟨i, ⟨⟩⟩
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    funext i
    change ((Matrix.diagonal c_eig).map JR.model.K.val *ᵥ v) i =
      fderiv ℂ (fun u ↦ PointFn.ofSection (z_e i) (of ℂ) (JR.modelStage.chart.expMap u).left) 0
        (fun y ↦ JR.model.s_upper y.1 * v y.1)
    rw [hv_sum, map_sum]
    simp only [map_smul, smul_eq_mul, hder_e, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, hs_eq i]
    have hL : ((Matrix.diagonal c_eig).map JR.model.K.val *ᵥ v) i = JR.model.K.val (c_eig i) * v i := by
      simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, apply_ite]
    rw [hL]
    field_simp [ht_e i]
  have hB_X (v : P.Φ s → ℂ) :
      JR.linearPartX.val.map JR.model.K.val *ᵥ v =
        JR.modelStage.geometricChart.chart.coordinateDeriv z_M (fun y ↦ JR.model.s_upper y.1 * v y.1) :=
    hX_deriv v
  have hlat_eq :=
    ERH.ConjugateHostEndpoint.markedAxisLattice_eq_of_isLieChart JR.modelStage
      (le_rfl : JR.model.K ≤ JR.model.K) hz_M_lie hz_e JR.linearPartX B_e hB_X hB_e
  -- For every `v : P.Φ s → JR.model.K`, `xLinearMatrix JR *ᵥ v ∈ lieLattice z_M ↔ B_e *ᵥ v ∈ lieLattice z_e`!
  have hmem_ext_self (L : Submodule (𝓞 JR.model.K) (P.Φ s → JR.model.K)) (w : P.Φ s → JR.model.K) :
      letI : Algebra JR.model.K JR.model.K := (IntermediateField.inclusion (le_rfl : JR.model.K ≤ JR.model.K)).toAlgebra
      w ∈ extLattice (K' := JR.model.K) (coordMap JR.model.K JR.model.K (P.Φ s)) L ↔ w ∈ L := by
    let : Algebra JR.model.K JR.model.K := (IntermediateField.inclusion (le_rfl : JR.model.K ≤ JR.model.K)).toAlgebra
    have hcm : ∀ u : P.Φ s → JR.model.K, coordMap JR.model.K JR.model.K (P.Φ s) u = u := fun u ↦ by
      funext j; rfl
    have himg : coordMap JR.model.K JR.model.K (P.Φ s) '' (L : Set (P.Φ s → JR.model.K)) =
        (L : Set (P.Φ s → JR.model.K)) := by
      ext u; simp [hcm]
    change w ∈ Submodule.span (𝓞 JR.model.K) (coordMap JR.model.K JR.model.K (P.Φ s) '' (L : Set _)) ↔ _
    rw [himg, Submodule.span_eq]
  have hcol_inv (τ : P.Φ s) (x : JR.model.K) :
      (∀ i : P.Φ s, xLinearMatrix JR i τ * x ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range) ↔
        x ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range := by
    have hmem_iff := congrArg (fun S ↦ (Pi.single τ x : P.Φ s → JR.model.K) ∈ S) hlat_eq.symm
    simp only [ERH.TateReciprocity.mem_markedAxisLattice_iff, hmem_ext_self] at hmem_iff
    have hM_vec : (JR.linearPartX.val *ᵥ Pi.single τ x) = fun i ↦ xLinearMatrix JR i τ * x := by
      funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply, xLinearMatrix]
    have hBe_vec : (B_e.val *ᵥ Pi.single τ x) = Pi.single τ (c_eig τ * x) := by
      funext i
      by_cases hi : i = τ
      · subst hi; simp [B_e, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply]
      · simp [B_e, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, hi]
    rw [mem_lieLattice_iff_range_of_isEtaleChart_zero hz_M_lie h0_M, hM_vec, hBe_vec, heig_e τ] at hmem_iff
    refine (Iff.of_eq hmem_iff).trans ?_
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, mul_right_cancel₀ (hc_eig τ) (by rw [← ha, mul_comm])⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, mul_comm _ _⟩
  -- Deduce `xColumnContentIdeal JR τ = 1` for every `τ : P.Φ s`!
  obtain ⟨hdet_ne, -⟩ := mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix JR
  have hcol_ne (τ : P.Φ s) : xColumnContentIdeal JR τ ≠ 0 := by
    intro h0
    have hzero_col (i : P.Φ s) : xLinearMatrix JR i τ = 0 := by
      have hle : FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR i τ) ≤ 0 :=
        h0 ▸ Finset.le_sup (f := fun j ↦ FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR j τ))
          (Finset.mem_univ i)
      exact (FractionalIdeal.mem_zero_iff (𝓞 JR.model.K)⁰).1
        (hle (FractionalIdeal.mem_spanSingleton_self (𝓞 JR.model.K)⁰ _))
    exact hdet_ne (Matrix.det_eq_zero_of_column_eq_zero τ hzero_col)
  have hcol_eq_one (τ : P.Φ s) : xColumnContentIdeal JR τ = 1 := by
    have hsup_K : (xColumnContentIdeal JR τ).coeToSubmodule =
        Submodule.span (𝓞 JR.model.K) (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ) :=
      coeToSubmodule_finset_sup_spanSingleton (fun i : P.Φ s ↦ xLinearMatrix JR i τ)
    have hinv_eq_one : (xColumnContentIdeal JR τ)⁻¹ = 1 := by
      ext x
      rw [FractionalIdeal.mem_one_iff (𝓞 JR.model.K)⁰]
      change x ∈ (xColumnContentIdeal JR τ)⁻¹ ↔ x ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range
      rw [← hcol_inv τ x]
      have hmem_inv : x ∈ (xColumnContentIdeal JR τ)⁻¹ ↔
          ∀ a ∈ xColumnContentIdeal JR τ, a * x ∈ (1 : FractionalIdeal (𝓞 JR.model.K)⁰ JR.model.K) := by
        constructor
        · intro hx a ha
          have hm := FractionalIdeal.mul_mem_mul ha hx
          rwa [mul_inv_cancel₀ (hcol_ne τ)] at hm
        · intro h
          have hle : xColumnContentIdeal JR τ * FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ x ≤ 1 := by
            rw [FractionalIdeal.mul_le]
            intro a ha b hb
            rw [FractionalIdeal.mem_spanSingleton] at hb
            obtain ⟨r, rfl⟩ := hb
            have h1 := h a ha
            have h2 := (1 : FractionalIdeal (𝓞 JR.model.K)⁰ JR.model.K).coeToSubmodule.smul_mem r h1
            have h3 : a * (r • x) = r • (a * x) := by rw [Algebra.smul_def, Algebra.smul_def]; ring
            exact h3.symm ▸ h2
          have hmul := mul_le_mul_right hle (xColumnContentIdeal JR τ)⁻¹
          rw [← mul_assoc, inv_mul_cancel₀ (hcol_ne τ), one_mul, mul_one] at hmul
          exact hmul (FractionalIdeal.mem_spanSingleton_self (𝓞 JR.model.K)⁰ x)
      rw [hmem_inv]
      constructor
      · intro h i
        have hi : xLinearMatrix JR i τ ∈ xColumnContentIdeal JR τ :=
          (Finset.le_sup (f := fun j : P.Φ s ↦
            FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR j τ))
            (Finset.mem_univ i)) (FractionalIdeal.mem_spanSingleton_self (𝓞 JR.model.K)⁰ _)
        exact (FractionalIdeal.mem_one_iff (𝓞 JR.model.K)⁰).1 (h _ hi)
      · intro hall a ha
        have ha' : a ∈ Submodule.span (𝓞 JR.model.K) (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ) :=
          hsup_K ▸ ha
        refine Submodule.span_induction (p := fun a _ ↦
            a * x ∈ (1 : FractionalIdeal (𝓞 JR.model.K)⁰ JR.model.K)) ?_ ?_ ?_ ?_ ha'
        · rintro _ ⟨i, rfl⟩
          exact (FractionalIdeal.mem_one_iff (𝓞 JR.model.K)⁰).2 (hall i)
        · rw [zero_mul]; exact (1 : FractionalIdeal (𝓞 JR.model.K)⁰ JR.model.K).zero_mem
        · intro u w _ _ hu hw
          rw [add_mul]; exact (1 : FractionalIdeal (𝓞 JR.model.K)⁰ JR.model.K).coeToSubmodule.add_mem hu hw
        · intro r u _ hu
          have hsm : (r • u) * x = r • (u * x) := by rw [Algebra.smul_def, Algebra.smul_def]; ring
          rw [hsm]; exact (1 : FractionalIdeal (𝓞 JR.model.K)⁰ JR.model.K).coeToSubmodule.smul_mem r hu
    simpa using congrArg Inv.inv hinv_eq_one
  have h_int : ∀ i τ : P.Φ s, xLinearMatrix JR i τ ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range := by
    intro i τ
    have hi : xLinearMatrix JR i τ ∈ (1 : FractionalIdeal (𝓞 JR.model.K)⁰ JR.model.K) := by
      rw [← hcol_eq_one τ]
      exact (Finset.le_sup (f := fun j : P.Φ s ↦
        FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR j τ))
        (Finset.mem_univ i)) (FractionalIdeal.mem_spanSingleton_self (𝓞 JR.model.K)⁰ _)
    exact (FractionalIdeal.mem_one_iff (𝓞 JR.model.K)⁰).1 hi
  have hD2 : JR.modelStage.HasIntegralMarkedTangents (T := JR.model) :=
    (hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_integral JR).2 h_int
  have h_int_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1 :=
    (hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_padicIntegral JR).1 hD2
  have htfae := modelStage_detHeight_tfae_of_integral_xLinearMatrix JR h_int_p
  have h_prim_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1 :=
    (htfae.out 4 6).1 hcol_eq_one
  have h_eig := (htfae.out 4 5).1 hcol_eq_one
  have h_detH := (htfae.out 4 1).1 hcol_eq_one
  have h_prod : ∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) = 1 :=
    (htfae.out 4 3).1 hcol_eq_one
  exact ⟨hD2, h_int_p, h_prim_p, hcol_eq_one, h_eig, h_detH,
    fun p _ _ hndvd ↦ norm_det_xLinearMatrix_eq_one_of_not_dvd_discr JR h_int_p h_prod p hndvd⟩

/-- **Existentially chosen canonical scale profile `(K₀, hK₀, s_upper)` for `h_eig`, `hμ_det`,
`D2`, 1D column primitivity, and unramified unit Jacobian:**
using `CanonicalStageChart.exists_canonicalCMStageOver_free_lieLattice_and_eigenbasis`, produces
an existentially chosen `(K₀, hK₀, s_upper)` such that every `JR : ERH.JointStageRealization P s`
whose coefficient field satisfies `K₀ ≤ JR.model.K` AND whose upper scale matches
`JR.model.s_upper = s_upper` satisfies `D2` (`HasIntegralMarkedTangents`), all-prime 1D `p`-adic
column primitivity, `h_eig` (`HasPrimitiveJointAxesAt JR`), `hμ_det` (`C/END-22`), and unramified
unit Jacobian `‖ιₚ (det (xLinearMatrix JR))‖ = 1` at every `p ∤ (discr (P.E s)).natAbs`.
Note: covers only realizations whose `s_upper` equals this existentially chosen scale; `h_conj_axes`
remains open until the endpoint's constructed realization uses such a primitive scale. -/
theorem exists_canonicalProfile_automatic_h_eig_and_detHeight (P : Parameters k) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (_ : ERH.canonicalCMStageField P s ≤ K₀)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      ∀ (JR : ERH.JointStageRealization P s),
        K₀ ≤ JR.model.K → JR.model.s_upper = s_upper →
        letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
        JR.modelStage.HasIntegralMarkedTangents (T := JR.model) ∧
        (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
          ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1) ∧
        (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
          ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1) ∧
        (∀ τ : P.Φ s, xColumnContentIdeal JR τ = 1) ∧
        (∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
          Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
            JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
            y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
              (modelStageReciprocity JR).field).range) ∧
        (∑ τ : P.Φ s,
            avgOverComplexEmbs (modelStageReciprocity JR).field
              (fun emb ↦ modelStageLogScale JR emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
        (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
          ¬ p ∣ (NumberField.discr (P.E s)).natAbs →
            ‖ιₚ (((xLinearMatrix JR).det : JR.model.K) : ℂ)‖ = 1) := by
  obtain ⟨K₀, _, hK₀, s_upper, hK₀_split, hs_upper, _, hfree⟩ :=
    ERH.VacuumDescent.CanonicalStageChart.exists_canonicalCMStageOver_free_lieLattice_and_eigenbasis P s
  refine ⟨K₀, inferInstance, hK₀, s_upper, hs_upper, fun JR hK₀R hsR ↦ ?_⟩
  obtain ⟨V_e, z_e, t_e, _, c_eig, ht_e, hc_eig, hs_eq, hz_e, hder_e, heig_e⟩ := hfree JR.model.K hK₀R
  exact all_properties_of_eigenChart_and_scale_eq JR hz_e ht_e hc_eig
    (fun τ ↦ hsR.symm ▸ hs_eq τ) hder_e heig_e

open New.Variety New.MarkedFrame in
/-- **Conditional factory-output upgrade of `CanonicalStageChart.exists_jointStageRealization_of_affineOpen`:**
given an affine open neighborhood `(W₀, hW₀, h0_W₀)` of the zero section over `Spec (𝓞 K)`
(with `K₀ ≤ K`) and `L : ERH.JointStageSplitLevelData P s C`, constructs a realization
`R : ERH.JointStageRealization P s` at the existentially chosen scale `s_upper` carrying:
1. `D2`: `R.modelStage.HasIntegralMarkedTangents (T := R.model)`,
2. all-prime 1D `p`-adic column primitivity `∀ p τ, ∃ i, ‖ιₚ (xLinearMatrix R i τ)‖ = 1`,
3. `h_eig` (`HasPrimitiveJointAxesAt R`) on `R.modelStage`,
4. `hμ_det` (`C/END-22`) on `modelStageLogScale R`, and
5. unramified unit Jacobian `∀ p ∤ (discr (P.E s)).natAbs, ‖ιₚ (det (xLinearMatrix R))‖ = 1`.
The initial signed disk on the canonical stage holds at every finite reading of the same upper
scales before `(W₀, hW₀, h0_W₀)` and `L` are supplied (accepted from `erh-6` `00bb57106172`).
Note: constructing `R` remains conditional on `(W₀, hW₀, h0_W₀)` and `JointStageSplitLevelData`. -/
theorem exists_jointStageRealization_with_h_eig_and_detHeight_of_affineOpen
    (P : Parameters k) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (hK₀ : ERH.canonicalCMStageField P s ≤ K₀)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        (ERH.canonicalCMStage P s).HasSplitWildOriginDisk s_upper p) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₀K : K₀ ≤ K),
        let G := ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)
        ∀ (W₀ : G.principal.group.left.Opens) (_ : IsAffineOpen W₀)
          (_ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left W₀),
          ∃ C : ERH.JointStageChartData P s,
            C.chartField = K ∧
            C.s_upper = s_upper ∧
            ERH.JointStageTangentData P s C ∧
            (ERH.JointStageSplitLevelData P s C →
              ∃ R : ERH.JointStageRealization P s,
                letI : NumberField (modelStageReciprocity R).field := (modelStageReciprocity R).numberField
                R.chartField = K ∧
                R.model.a = C.principalScalar ∧
                R.model.s_upper = s_upper ∧
                R.modelStage.HasIntegralMarkedTangents (T := R.model) ∧
                (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
                  ‖ιₚ ((xLinearMatrix R i τ : R.model.K) : ℂ)‖ ≤ 1) ∧
                (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
                  ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix R i τ : R.model.K) : ℂ)‖ = 1) ∧
                (∀ (τ : P.Φ s) (y : (modelStageReciprocity R).field),
                  Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := R.model)
                    R.modelStage R.modelStage_powers R.hvac_modelStage ↔
                    y ∈ (algebraMap (𝓞 (modelStageReciprocity R).field)
                      (modelStageReciprocity R).field).range) ∧
                (∑ τ : P.Φ s,
                    avgOverComplexEmbs (modelStageReciprocity R).field
                      (fun emb ↦ modelStageLogScale R emb τ) =
                  2 * (Module.finrank P.F (P.E s) : ℝ) *
                      (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
                    ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
                (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
                  ¬ p ∣ (NumberField.discr (P.E s)).natAbs →
                    ‖ιₚ (((xLinearMatrix R).det : R.model.K) : ℂ)‖ = 1)) := by
  obtain ⟨K₀, _, hK₀, s_upper, hK₀_split, hs_upper, hK₀_rF, hfree⟩ :=
    ERH.VacuumDescent.CanonicalStageChart.exists_canonicalCMStageOver_free_lieLattice_and_eigenbasis P s
  have disk (p : ℕ) [Fact p.Prime] [PadicPlace p] :
      (ERH.canonicalCMStage P s).HasSplitWildOriginDisk s_upper p := by
    let G := ERH.canonicalCMStageOver P s K₀ hK₀
    let := G.action
    let H := G.toIntegralCMStage P s
    obtain ⟨V, z, t, _, c, ht, _, hscale, hz, hder, hlat⟩ := hfree K₀ le_rfl
    apply (ERH.canonicalCMStage_hasSplitWildOriginDisk_iff_over K₀ hK₀ s_upper).2
    apply IntegralCMStage.HasSignedExitChart.splitWildOriginDisk H
    apply H.exists_signedExitDisk_of_integralLieVectors p s_upper hs_upper _ <|
      (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
        (CategoryTheory.IsPullback.of_hasPullback G.principal.group.hom (integralBase K₀.val.toRingHom p))
        (G.hasMarkedThetaPowers P s).relativeDimension
    rintro ⟨τ, ⟨⟩⟩
    let w : P.Φ s × Unit → ℂ := Pi.single (τ, ()) (s_upper τ)
    have hcoords (i : P.Φ s) :
        fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (CommRingCat.of ℂ) (G.chart.expMap v).left) 0 w =
          K₀.val ((Pi.single τ (c τ) : P.Φ s → K₀) i) := by
      have hw : w = s_upper τ • Pi.single (τ, ()) (1 : ℂ) := by
        ext ⟨j, ⟨⟩⟩
        by_cases hj : j = τ <;> simp [w, hj]
      rw [hw, map_smul, smul_eq_mul, hder i τ]
      by_cases hi : i = τ
      · subst i
        simp [hscale, ht]
      · simp [hi]
    obtain ⟨x, hx, hjet⟩ := New.Arakelov.exists_integral_tangent_of_jet_coords hz K₀.val.toRingHom
      G.chart.expMap (G.chart.holomorphic 0) w (Pi.single τ (c τ))
      ((hlat τ (c τ)).2 ⟨1, by simp⟩) hcoords
    apply integralLieVector_of_integral_tangent K₀.val.toRingHom (H.overPlace p).choose w x hx
    let π := ((Over.mapPullbackAdj (integralBase K₀.val.toRingHom p)).counit.app G.principal.group).left
    have project (a) : atGeneric (H.overPlace p).choose.expMap a ≫ π = (G.chart.expMap a).left :=
      (H.overPlace p).choose_spec.2.1 a
    change IsJet (fun a ↦ atGeneric (H.overPlace p).choose.expMap a ≫ π) 0 _ _
    simp_rw [project]
    exact hjet
  refine ⟨K₀, inferInstance, hK₀, s_upper, hs_upper, disk, fun K _ hK₀K W₀ hW₀ h0_W₀ ↦ ?_⟩
  let G := ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)
  let i₀ := ERH.canonicalCMStageOver_originIdx P s K (hK₀.trans hK₀K)
  have h0_i₀ := ERH.canonicalCMStageOver_originIdx_landsIn P s K (hK₀.trans hK₀K)
  obtain ⟨V_e, z_e, t_e, b_lat, c_eig, ht_e, hc_eig_ne, hs_eq, hz_e, hder_e, hc_eig_iff⟩ :=
    hfree K hK₀K
  obtain ⟨V, z, hV, hV_le, hz, h0_V⟩ :=
    G.exists_global_affine_etale_originChart (fun a τ ↦ hK₀K (hK₀_split a τ))
      V_e z_e hz_e b_lat c_eig hc_eig_ne hc_eig_iff i₀ h0_i₀ W₀ hW₀ h0_W₀
  have hs_fun : s_upper = fun τ ↦ K.val (c_eig τ) * t_e τ := funext hs_eq
  obtain ⟨M_tan, hM_det_ne, hM_deriv, -⟩ :=
    G.exists_integral_tangentMatrix_of_free_lieLattice (fun a τ ↦ hK₀K (hK₀_split a τ))
      V_e z_e t_e ht_e hz_e hder_e b_lat c_eig hc_eig_ne hc_eig_iff V z hz h0_V
  have h_tan (τ j : P.Φ s) :
      deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈ K := by
    rw [hs_fun, hM_deriv τ j]
    exact (algebraMap (𝓞 K) K (M_tan j τ)).2
  have h_rF_K (ρ : InfinitePlace k) : P.hostEmb ρ P.rF ∈ K := hK₀K (hK₀_rF ρ)
  obtain ⟨U₀, X₀, hU₀_one, hU₀_reads, hX₀, hX₀_reads, hX₀_lin_eq⟩ :=
    G.exists_descended_U₀_and_X₀_of_firstOrderTangent s_upper i₀ hV hV_le z hz (h0_V.comp _)
      h_tan h_rF_K
  have hX₀_coeff (τ τ' : P.Φ s) :
      coeff (Finsupp.single τ' 1) (X₀ τ) = algebraMap (𝓞 K) K (M_tan τ τ') := by
    apply K.val.injective
    change K.val (coeff (Finsupp.single τ' 1) (X₀ τ)) = K.val (algebraMap (𝓞 K) K (M_tan τ τ'))
    rw [hX₀_lin_eq τ τ', hs_fun, hM_deriv τ' τ]
  have hX_mat : (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)) =
      M_tan.map (algebraMap (𝓞 K) K) :=
    Matrix.ext fun τ τ' ↦ hX₀_coeff τ τ'
  have hX_det_eq : (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det =
      algebraMap (𝓞 K) K M_tan.det := by
    rw [hX_mat]
    exact (RingHom.map_det (algebraMap (𝓞 K) K) M_tan).symm
  have hX_lin : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det := by
    rw [hX_det_eq]
    exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hM_det_ne)
  let C : ERH.JointStageChartData P s :=
    { chartField := K
      chartField_nf := inferInstance
      le_chartField := hK₀.trans hK₀K
      s_upper := s_upper
      hs_upper := hs_upper
      i₀ := i₀
      V := V
      hV := hV
      hV_le := hV_le
      z := z
      hz := hz
      h0_V := h0_V
      U₀ := U₀
      hU₀_one := hU₀_one
      hU₀_reads := hU₀_reads
      X₀ := X₀
      hX₀ := hX₀
      hX_lin := hX_lin
      hX₀_reads := hX₀_reads }
  have hT : ERH.JointStageTangentData P s C := ⟨fun p _ _ _ τ τ' ↦ by
    change ‖ιₚ (K.val (coeff (Finsupp.single τ' 1) (X₀ τ)))‖ ≤ 1
    rw [hX₀_coeff τ τ']
    exact New.norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) (M_tan τ τ')⟩
  refine ⟨C, rfl, rfl, hT, fun hL ↦ ?_⟩
  let R := ERH.JointStageRealization.ofFactory C hT hL
  have hRK := ERH.JointStageRealization.ofFactory_chartField C hT hL
  have hRa := ERH.JointStageRealization.ofFactory_a C hT hL
  have hRs := ERH.JointStageRealization.ofFactory_s_upper C hT hL
  have hK₀R : K₀ ≤ R.model.K :=
    hK₀K.trans (by change C.chartField ≤ R.model.K; rw [← hRK]; exact R.chartField_le_modelK)
  obtain ⟨V_e', z_e', t_e', _, c_eig', ht_e', hc_eig', hs_eq', hz_e', hder_e', heig_e'⟩ :=
    hfree R.model.K hK₀R
  obtain ⟨hD2, hint_p, hprim_p, -, heig, hdetH, hdet_unram⟩ :=
    all_properties_of_eigenChart_and_scale_eq R hz_e' ht_e' hc_eig'
      (fun τ ↦ hRs.symm ▸ hs_eq' τ) hder_e' heig_e'
  exact ⟨R, hRK, hRa, hRs, hD2, hint_p, hprim_p, heig, hdetH, hdet_unram⟩

/-! ## §7. Exact `P.d`-Free Power-4 Identity, Automatic `p ∤ P.q₁ s` (incl. `p = P.d`!) Unit Jacobian, & Non-Split Hybrid Discharge -/

/-- Exact norm of `Ideal.span {P.rEInt s}` in `𝓞 (P.E s)`: equals `P.d ^ [P.E s : P.F]`. -/
private lemma absNorm_span_rEInt (P : Parameters k) (s : ℕ) :
    (Ideal.span ({P.rEInt s} : Set (𝓞 (P.E s)))).absNorm = P.d ^ Module.finrank P.F (P.E s) := by
  have hrF_norm : (Ideal.span ({P.rFInt} : Set (𝓞 P.F))).absNorm = P.d := by
    have h1 : differentIdeal ℤ (𝓞 P.F) =
        (differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 P.F)) * Ideal.span {P.rFInt} := by
      rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 k) (𝓞 P.F),
        P.differentIdeal_F_eq_span_rFInt, mul_comm]
    have h2 := congrArg Ideal.absNorm h1
    rw [NumberField.absNorm_differentIdeal P.F (𝓞 P.F), map_mul, P.absNorm_map_F,
      NumberField.absNorm_differentIdeal k (𝓞 k), P.natAbs_discr_F_eq] at h2
    exact Nat.eq_of_mul_eq_mul_left
      (pow_pos (Int.natAbs_pos.2 (NumberField.discr_ne_zero k)) 2) h2.symm
  have hmap : Ideal.span ({P.rEInt s} : Set (𝓞 (P.E s))) =
      (Ideal.span ({P.rFInt} : Set (𝓞 P.F))).map (algebraMap (𝓞 P.F) (𝓞 (P.E s))) := by
    rw [← P.differentIdeal_F_eq_span_rFInt, P.map_differentIdeal_F_eq_span_rEInt]
  rw [hmap, New.Arakelov.absNorm_map_algebraMap, hrF_norm]

/-- Exact discriminant factorization `|discr (P.E s)| = P.d ^ [P.E s : P.F] * (P.offHostDifferent s).absNorm`
separating the host ramification `P.d` from the off-host different `P.offHostDifferent s`. -/
lemma natAbs_discr_E_eq_d_pow_mul_absNorm_offHostDifferent (P : Parameters k) (s : ℕ) :
    (NumberField.discr (P.E s)).natAbs =
      P.d ^ Module.finrank P.F (P.E s) * (P.offHostDifferent s).absNorm := by
  have h := congrArg Ideal.absNorm (P.differentIdeal_eq_span_rEInt_mul_offHostDifferent (s := s))
  rw [NumberField.absNorm_differentIdeal (P.E s) (𝓞 (P.E s)), map_mul, absNorm_span_rEInt] at h
  exact h

/-- **EXACT `P.d`-FREE LOG-FREE POWER-4 IDENTITY** on EVERY `JR : ERH.JointStageRealization P s`:
cancels `P.d ^ ([P.E s : P.F] * [JR.model.K : ℚ])` from `absNorm_det_xLinearMatrix_pow_four_mul_eq`
to prove unconditionally:
```
|Nm_{K/ℚ}(det (xLinearMatrix JR))| ^ 4 * (|discr k| ^ [P.E s : P.F]) ^ [K : ℚ]
  = (P.offHostDifferent s).absNorm ^ [K : ℚ] * (∏ τ, absNorm (xColumnContentIdeal JR τ)) ^ 4
```
(showing that `P.d` NEVER enters the determinant norm deficit!). -/
theorem absNorm_det_xLinearMatrix_pow_four_mul_discrK_eq
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    |(Algebra.norm ℚ (xLinearMatrix JR).det : ℝ)| ^ 4 *
        (((NumberField.discr k).natAbs : ℝ) ^ Module.finrank P.F (P.E s)) ^
          Module.finrank ℚ JR.model.K =
      ((P.offHostDifferent s).absNorm : ℝ) ^ Module.finrank ℚ JR.model.K *
        (∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ)) ^ 4 := by
  have hpow4 := absNorm_det_xLinearMatrix_pow_four_mul_eq JR
  have hdE : ((NumberField.discr (P.E s)).natAbs : ℝ) =
      (P.d : ℝ) ^ Module.finrank P.F (P.E s) * ((P.offHostDifferent s).absNorm : ℝ) := by
    exact_mod_cast natAbs_discr_E_eq_d_pow_mul_absNorm_offHostDifferent P s
  have hd_pos : (0 : ℝ) < ((P.d : ℝ) ^ Module.finrank P.F (P.E s)) ^ Module.finrank ℚ JR.model.K :=
    pow_pos (pow_pos (Nat.cast_pos.2 P.d_prime.pos) _) _
  rw [hdE, mul_pow, mul_pow, mul_pow] at hpow4
  have hmul :
      (|(Algebra.norm ℚ (xLinearMatrix JR).det : ℝ)| ^ 4 *
          (((NumberField.discr k).natAbs : ℝ) ^ Module.finrank P.F (P.E s)) ^
            Module.finrank ℚ JR.model.K) *
        ((P.d : ℝ) ^ Module.finrank P.F (P.E s)) ^ Module.finrank ℚ JR.model.K =
      (((P.offHostDifferent s).absNorm : ℝ) ^ Module.finrank ℚ JR.model.K *
          (∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ)) ^ 4) *
        ((P.d : ℝ) ^ Module.finrank P.F (P.E s)) ^ Module.finrank ℚ JR.model.K := by
    linarith
  exact mul_right_cancel₀ hd_pos.ne' hmul

/-- **SHARPENED AUTOMATIC UNIT JACOBIAN FOR EVERY `p ∤ P.q₁ s` (INCLUDING `p = P.d`!!):**
strictly strengthens `norm_det_xLinearMatrix_eq_one_of_not_dvd_discr` from `¬ p ∣ |discr (P.E s)|`
down to **ONLY `¬ p ∣ P.q₁ s`** — proving `‖ιₚ (det (xLinearMatrix JR))‖ = 1` automatically at EVERY
prime `p ∤ P.q₁ s` (in particular at the auxiliary ramified prime `p = P.d`!). -/
theorem norm_det_xLinearMatrix_eq_one_of_not_dvd_q₁
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_int_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1)
    (h_prod : ∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) = 1)
    (p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (hndvd : ¬ p ∣ P.q₁ s) :
    ‖ιₚ (((xLinearMatrix JR).det : JR.model.K) : ℂ)‖ = 1 := by
  have h_int : ∀ i τ : P.Φ s, xLinearMatrix JR i τ ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range := by
    intro i τ
    have hint_C : IsIntegral ℤ ((xLinearMatrix JR i τ : JR.model.K) : ℂ) :=
      New.isIntegral_of_forall_padicPlace_norm_le_one fun q _ _ ↦ h_int_p q i τ
    have hint_K : IsIntegral ℤ (xLinearMatrix JR i τ) :=
      (isIntegral_algHom_iff JR.model.K.val.toRingHom.toIntAlgHom JR.model.K.val.injective).1 hint_C
    exact ⟨⟨xLinearMatrix JR i τ, hint_K⟩, rfl⟩
  choose v hv using h_int
  let detInt : 𝓞 JR.model.K := (Matrix.of v).det
  have hdet_coe : (detInt : JR.model.K) = (xLinearMatrix JR).det := by
    change algebraMap (𝓞 JR.model.K) JR.model.K (Matrix.of v).det = _
    rw [RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i τ ↦ hv i τ)
  have hpow4 := absNorm_det_xLinearMatrix_pow_four_mul_discrK_eq JR
  rw [h_prod, one_pow, mul_one] at hpow4
  have hnorm_abs : |(Algebra.norm ℚ (xLinearMatrix JR).det : ℝ)| =
      ((Algebra.norm ℤ detInt).natAbs : ℝ) := by
    have hq : ((Algebra.norm ℤ detInt : ℤ) : ℚ) = Algebra.norm ℚ (detInt : JR.model.K) :=
      Algebra.coe_norm_int detInt
    rw [← hdet_coe, ← hq]
    simp only [Rat.cast_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hnorm_abs] at hpow4
  have hnat : (Algebra.norm ℤ detInt).natAbs ^ 4 *
      ((NumberField.discr k).natAbs ^ Module.finrank P.F (P.E s)) ^ Module.finrank ℚ JR.model.K =
      (P.offHostDifferent s).absNorm ^ Module.finrank ℚ JR.model.K := by
    exact_mod_cast hpow4
  have hdvd_off : (P.offHostDifferent s).absNorm ∣
      ((NumberField.discr k).natAbs * P.q₁ s) ^ Module.finrank ℚ (P.E s) := by
    let mE : 𝓞 (P.E s) := (((NumberField.discr k).natAbs * P.q₁ s : ℕ) : 𝓞 (P.E s))
    have hle : Ideal.span ({mE} : Set (𝓞 (P.E s))) ≤ P.offHostDifferent s := by
      rw [Ideal.span_singleton_le_iff_mem]
      simpa [mE, Nat.cast_mul] using P.natAbs_discr_mul_q₁_mem_offHostDifferent (s := s)
    have hnorm_dvd := Ideal.absNorm_dvd_absNorm_of_le hle
    rw [Ideal.absNorm_span_singleton] at hnorm_dvd
    have hnorm_mE : (Algebra.norm ℤ mE).natAbs =
        ((NumberField.discr k).natAbs * P.q₁ s) ^ Module.finrank ℚ (P.E s) := by
      change (Algebra.norm ℤ (((NumberField.discr k).natAbs * P.q₁ s : ℕ) : 𝓞 (P.E s))).natAbs = _
      rw [Algebra.norm_natCast, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
    exact hnorm_mE ▸ hnorm_dvd
  have hndvd_dk : ¬ p ∣ (NumberField.discr k).natAbs := fun h_discr ↦ by
    have h_rad : p ∣ New.discrRad k :=
      (New.prime_dvd_discrRad_iff k hp.out).2 (Int.ofNat_dvd_left.2 h_discr)
    exact hndvd ((h_rad.trans P.discrRad_dvd_q₀).mul_right (New.towerDeg s))
  have hndvd_off : ¬ p ∣ (P.offHostDifferent s).absNorm := fun hd ↦ by
    have h1 := hp.out.dvd_of_dvd_pow (hd.trans hdvd_off)
    rcases hp.out.dvd_mul.1 h1 with hdk | hq1
    · exact hndvd_dk hdk
    · exact hndvd hq1
  have hndvd_norm : ¬ p ∣ (Algebra.norm ℤ detInt).natAbs := fun hdiv ↦ by
    have hdiv4 : p ∣ (Algebra.norm ℤ detInt).natAbs ^ 4 := dvd_pow hdiv (by decide)
    exact hndvd_off (hp.out.dvd_of_dvd_pow (hdiv4.trans ⟨_, hnat.symm⟩))
  have hcop : Nat.Coprime p (Algebra.norm ℤ detInt).natAbs :=
    hp.out.coprime_iff_not_dvd.2 hndvd_norm
  have hnorm_prod_one : ‖ιₚ (((Algebra.norm ℤ detInt : ℤ) : ℂ))‖ = 1 := by
    rw [map_intCast]
    rcases Int.natAbs_eq (Algebra.norm ℤ detInt) with h | h
    · rw [h, Int.cast_natCast]; exact hcop.norm_natCast_eq_one ℂ_[p]
    · rw [h, Int.cast_neg, norm_neg, Int.cast_natCast]; exact hcop.norm_natCast_eq_one ℂ_[p]
  have hprod_eq : ∏ σ : JR.model.K →ₐ[ℚ] ℂ, ‖ιₚ (σ (detInt : JR.model.K))‖ = 1 := by
    have hC : ((Algebra.norm ℤ detInt : ℤ) : ℂ) = ∏ σ : JR.model.K →ₐ[ℚ] ℂ, σ (detInt : JR.model.K) := by
      have hq : ((Algebra.norm ℤ detInt : ℤ) : ℚ) = Algebra.norm ℚ (detInt : JR.model.K) :=
        Algebra.coe_norm_int detInt
      have hC' := congrArg (algebraMap ℚ ℂ) hq
      rw [Algebra.norm_eq_prod_embeddings ℚ ℂ (detInt : JR.model.K)] at hC'
      simpa using hC'
    rw [← norm_prod, ← map_prod, ← hC]
    exact hnorm_prod_one
  have hle_all (σ : JR.model.K →ₐ[ℚ] ℂ) : ‖ιₚ (σ (detInt : JR.model.K))‖ ≤ 1 :=
    New.norm_iota_le_one_of_isIntegral (detInt.2.map σ.toRingHom.toIntAlgHom) p
  have hsplit : ‖ιₚ (JR.model.K.val (detInt : JR.model.K))‖ *
      ∏ σ ∈ Finset.univ.erase JR.model.K.val, ‖ιₚ (σ (detInt : JR.model.K))‖ = 1 :=
    (Finset.mul_prod_erase Finset.univ
      (fun σ : JR.model.K →ₐ[ℚ] ℂ ↦ ‖ιₚ (σ (detInt : JR.model.K))‖)
      (Finset.mem_univ JR.model.K.val)).trans hprod_eq
  have hrest_le : ∏ σ ∈ Finset.univ.erase JR.model.K.val, ‖ιₚ (σ (detInt : JR.model.K))‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun σ _ ↦ norm_nonneg _) (fun σ _ ↦ hle_all σ)
  have hrest_nonneg : 0 ≤ ∏ σ ∈ Finset.univ.erase JR.model.K.val, ‖ιₚ (σ (detInt : JR.model.K))‖ :=
    Finset.prod_nonneg fun σ _ ↦ norm_nonneg _
  rw [← hdet_coe]
  change ‖ιₚ (JR.model.K.val (detInt : JR.model.K))‖ = 1
  exact le_antisymm (hle_all JR.model.K.val) (by nlinarith [norm_nonneg (ιₚ (JR.model.K.val (detInt : JR.model.K)))])

/-- **AUTOMATIC AUXILIARY-PRIME (`p = P.d`) UNIT JACOBIAN COROLLARY (`D3` / `H1` `AuxPrimeChartData`):**
even though `P.d` ramifies in `P.F / k` and `P.d ∣ discr (P.E s)`, its ramification occurs solely
between complex-conjugate pairs `{τ, star τ}` and cancels completely from `stageDiscrCorrection`,
so `‖ιₚ (det (xLinearMatrix JR))‖ = 1` holds AUTOMATICALLY at `p = P.d` whenever `xLinearMatrix JR`
is integral with column-content product `1` (equivalently `h_eig` / `hμ_det`)! -/
theorem norm_det_xLinearMatrix_eq_one_at_d
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_int_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1)
    (h_prod : ∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) = 1)
    [PadicPlace P.d] :
    ‖ιₚ (((xLinearMatrix JR).det : JR.model.K) : ℂ)‖ = 1 :=
  letI : Fact P.d.Prime := ⟨P.d_prime⟩
  norm_det_xLinearMatrix_eq_one_of_not_dvd_q₁ JR h_int_p h_prod P.d
    ((P.d_prime.coprime_iff_not_dvd).1 (P.coprime_q₁_d s).symm)

/-- **NON-SPLIT `p`-ADIC 1D COLUMN-PRIMITIVITY DISCHARGE OF ALL SEVEN + `p ∤ P.q₁ s` UNIT JACOBIAN:**
automatically discharges ALL completely split primes from `JR.split_unit` (via `carbon-1`'s
`ConjugateHostEndpoint.h_eig_modelStage_iff_nonSplit_padic_primitive_X_columns`) and proves `D2`,
all-prime `h_int_p` + `h_prim_p`, `∀ τ, xColumnContentIdeal JR τ = 1`, FULL `h_eig`, exact flagship
`hμ_det`, AND automatic unit Jacobian `∀ p, ¬ p ∣ P.q₁ s → ‖ιₚ (det (xLinearMatrix JR))‖ = 1`
(including `p = P.d`!)! -/
theorem all_properties_of_nonSplit_padicPrimitiveColumns
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_ns : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
      (∀ i τ : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1) ∧
      (∀ τ : P.Φ s, ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1)) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    JR.modelStage.HasIntegralMarkedTangents (T := JR.model) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1) ∧
    (∀ τ : P.Φ s, xColumnContentIdeal JR τ = 1) ∧
    (∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
        JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
        y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
          (modelStageReciprocity JR).field).range) ∧
    (∑ τ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity JR).field
          (fun emb ↦ modelStageLogScale JR emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ P.q₁ s → ‖ιₚ (((xLinearMatrix JR).det : JR.model.K) : ℂ)‖ = 1) := by
  have h_eig := (ERH.ConjugateHostEndpoint.h_eig_modelStage_iff_nonSplit_padic_primitive_X_columns JR).2 h_ns
  have h_all := (ERH.ConjugateHostEndpoint.h_eig_modelStage_iff_padic_primitive_X_columns JR).1 h_eig
  have h_int_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1 := fun p _ _ i τ ↦ (h_all p).1 i τ
  have h_prim_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1 := fun p _ _ τ ↦ (h_all p).2 τ
  have hD2 : JR.modelStage.HasIntegralMarkedTangents (T := JR.model) :=
    (hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_padicIntegral JR).2 h_int_p
  obtain ⟨hcol, -, hdetH⟩ :=
    h_eig_and_detHeight_of_xLinearMatrix_padicPrimitiveColumns JR h_int_p h_prim_p
  have h_prod : ∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) = 1 :=
    Finset.prod_eq_one fun τ _ ↦ by rw [hcol τ, FractionalIdeal.absNorm_one, Rat.cast_one]
  exact ⟨hD2, h_int_p, h_prim_p, hcol, h_eig, hdetH,
    fun p _ _ hndvd ↦ norm_det_xLinearMatrix_eq_one_of_not_dvd_q₁ JR h_int_p h_prod p hndvd⟩

/-- **SHARPENED `D2` + NON-SPLIT HYBRID SUPPLIER:**
from `D2` (`HasIntegralMarkedTangents`) and, at each non-split prime `p` (`¬ SplitsCompletely (P.E s) p`),
EITHER `‖ιₚ (det (xLinearMatrix JR))‖ = 1` (valid at all `p ∤ P.q₁ s`, INCLUDING `p = P.d`!) OR
1D column primitivity `∀ τ, ∃ i, ‖ιₚ (xLinearMatrix JR i τ)‖ = 1` (needed ONLY at primes `p ∣ P.q₁ s`!),
discharges ALL SEVEN properties + `∀ p, ¬ p ∣ P.q₁ s → ‖ιₚ (det (xLinearMatrix JR))‖ = 1`! -/
theorem h_eig_and_detHeight_of_hasIntegralMarkedTangents_and_nonSplit_hybrid
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_int : JR.modelStage.HasIntegralMarkedTangents (T := JR.model))
    (h_hybrid : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
      ‖ιₚ (((xLinearMatrix JR).det : JR.model.K) : ℂ)‖ = 1 ∨
        ∀ τ : P.Φ s, ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    JR.modelStage.HasIntegralMarkedTangents (T := JR.model) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1) ∧
    (∀ τ : P.Φ s, xColumnContentIdeal JR τ = 1) ∧
    (∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
        JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
        y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
          (modelStageReciprocity JR).field).range) ∧
    (∑ τ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity JR).field
          (fun emb ↦ modelStageLogScale JR emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ P.q₁ s → ‖ιₚ (((xLinearMatrix JR).det : JR.model.K) : ℂ)‖ = 1) := by
  have h_int_p := (hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_padicIntegral JR).1 h_int
  refine all_properties_of_nonSplit_padicPrimitiveColumns JR fun p _ _ hns ↦ ⟨fun i τ ↦ h_int_p p i τ, fun τ ↦ ?_⟩
  rcases h_hybrid p hns with hdet | hcol
  · have hdetM : ((xLinearMatrix JR).map JR.model.K.val.toRingHom).det =
        ((xLinearMatrix JR).det : ℂ) := by
      simpa using (JR.model.K.val.toRingHom.map_det (xLinearMatrix JR)).symm
    exact exists_padic_column_unit_of_norm_det_eq_one
      ((xLinearMatrix JR).map JR.model.K.val.toRingHom)
      (fun i τ' ↦ h_int_p p i τ') (by rw [hdetM]; exact hdet) τ
  · exact hcol τ

/-- **Conditional `CanonicalStageChart` factory upgrade with `p ∤ P.q₁ s` (including `p = P.d`)
unit Jacobian and `erh-6` initial signed disk:**
strengthens `exists_jointStageRealization_with_h_eig_and_detHeight_of_affineOpen` to derive
`‖ιₚ (det (xLinearMatrix R))‖ = 1` for every `p ∤ P.q₁ s` (in particular `p = P.d`).
Note: constructing `R` remains conditional on `(W₀, hW₀, h0_W₀)` and `JointStageSplitLevelData`. -/
theorem exists_jointStageRealization_with_h_eig_and_q₁_unitJacobian_of_affineOpen
    (P : Parameters k) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (hK₀ : ERH.canonicalCMStageField P s ≤ K₀)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        (ERH.canonicalCMStage P s).HasSplitWildOriginDisk s_upper p) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₀K : K₀ ≤ K),
        let G := ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)
        ∀ (W₀ : G.principal.group.left.Opens) (_ : IsAffineOpen W₀)
          (_ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left W₀),
          ∃ C : ERH.JointStageChartData P s,
            C.chartField = K ∧
            C.s_upper = s_upper ∧
            ERH.JointStageTangentData P s C ∧
            (ERH.JointStageSplitLevelData P s C →
              ∃ R : ERH.JointStageRealization P s,
                letI : NumberField (modelStageReciprocity R).field := (modelStageReciprocity R).numberField
                R.chartField = K ∧
                R.model.a = C.principalScalar ∧
                R.model.s_upper = s_upper ∧
                R.modelStage.HasIntegralMarkedTangents (T := R.model) ∧
                (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
                  ‖ιₚ ((xLinearMatrix R i τ : R.model.K) : ℂ)‖ ≤ 1) ∧
                (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
                  ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix R i τ : R.model.K) : ℂ)‖ = 1) ∧
                (∀ (τ : P.Φ s) (y : (modelStageReciprocity R).field),
                  Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := R.model)
                    R.modelStage R.modelStage_powers R.hvac_modelStage ↔
                    y ∈ (algebraMap (𝓞 (modelStageReciprocity R).field)
                      (modelStageReciprocity R).field).range) ∧
                (∑ τ : P.Φ s,
                    avgOverComplexEmbs (modelStageReciprocity R).field
                      (fun emb ↦ modelStageLogScale R emb τ) =
                  2 * (Module.finrank P.F (P.E s) : ℝ) *
                      (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
                    ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
                (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
                  ¬ p ∣ P.q₁ s → ‖ιₚ (((xLinearMatrix R).det : R.model.K) : ℂ)‖ = 1) ∧
                (∀ [PadicPlace P.d], ‖ιₚ (((xLinearMatrix R).det : R.model.K) : ℂ)‖ = 1)) := by
  obtain ⟨K₀, _, hK₀, s_upper, hs_upper, hdisk, hbuild⟩ :=
    exists_jointStageRealization_with_h_eig_and_detHeight_of_affineOpen P s
  refine ⟨K₀, inferInstance, hK₀, s_upper, hs_upper, hdisk, fun K _ hK₀K W₀ hW₀ h0_W₀ ↦ ?_⟩
  obtain ⟨C, hCK, hCs, hT, hR⟩ := hbuild K hK₀K W₀ hW₀ h0_W₀
  refine ⟨C, hCK, hCs, hT, fun hL ↦ ?_⟩
  obtain ⟨R, hRK, hRa, hRs, hD2, hint_p, hprim_p, heig, hdetH, -⟩ := hR hL
  have hprod : ∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal R τ) : ℝ) = 1 :=
    (modelStage_detHeight_iff_xColumnContentNorm R).1 hdetH
  exact ⟨R, hRK, hRa, hRs, hD2, hint_p, hprim_p, heig, hdetH,
    fun p _ _ hndvd ↦ norm_det_xLinearMatrix_eq_one_of_not_dvd_q₁ R hint_p hprod p hndvd,
    norm_det_xLinearMatrix_eq_one_at_d R hint_p hprod⟩

end AutomaticCanonicalStageHeightSum

/-! ## §8. Exact `ONE-SCALE` Equivalence `ERH.HasPrimitiveMarkedAxes ↔ h_eig`, 7-Way `TFAE`, & Sharp `p ∤ P.q₁ s` Factory Upgrade -/

section OneScalePrimitiveAxesHeightSum

open MvPowerSeries Matrix

/-- General `GL ι K` linear change of a `IsLieChart` over `Spec (𝓞 K)`, transporting both
`lieLattice` (`v ∈ lieLattice (B * z) ↔ B⁻¹ *ᵥ v ∈ lieLattice z`) and complex coordinate
derivatives (`coordinateDeriv (B * z) = B *ᵥ coordinateDeriv z`). -/
private theorem exists_linearChart_of_gl
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {A : Over (Spec (of (𝓞 K)))} [AddObj A]
    {O : Type} [Ring O] [ModuleObj O A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of K)}
    (hz : IsLieChart A (genericBase K) V z m)
    (B : GL ι K) :
    ∃ (V' : A.left.Opens) (hV : V' ≤ V) (w : ι → ι → Γ(A.left, V')),
      IsLieChart A (genericBase K) V' (New.linearChart hV w z)
        (fun r ↦ B.val * m r * (B⁻¹).val) ∧
      (∀ v : ι → K,
        v ∈ lieLattice A (New.linearChart hV w z) ↔
          (B⁻¹).val *ᵥ v ∈ lieLattice A z) ∧
      (∀ {W : Type} [FinComplexSpace W] (σ : K →+* ℂ)
        (e : W →+ (Over.mk (New.Arakelov.complexBase σ) ⟶ A)),
        HolomorphicAt (fun u ↦ (e u).left) 0 →
        ∀ u : W,
          (fun i ↦ fderiv ℂ (fun x ↦
              PointFn.ofSection (New.linearChart hV w z i) (of ℂ) (e x).left) 0 u) =
            B.val.map σ *ᵥ
              (fun j ↦ fderiv ℂ (fun x ↦ PointFn.ofSection (z j) (of ℂ) (e x).left) 0 u)) := by
  have hfrac1 (p : ι × ι) : ∃ (n : 𝓞 K) (d : (𝓞 K)⁰),
      algebraMap (𝓞 K) K n = algebraMap (𝓞 K) K d.1 * B.val p.1 p.2 := by
    obtain ⟨n, d, hd, hEq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (B.val p.1 p.2)
    have hd0 : algebraMap (𝓞 K) K d ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
    exact ⟨n, ⟨d, hd⟩, by rw [← hEq, mul_div_cancel₀ _ hd0]⟩
  have hfrac2 (p : ι × ι) : ∃ (n : 𝓞 K) (d : (𝓞 K)⁰),
      algebraMap (𝓞 K) K n = algebraMap (𝓞 K) K d.1 * (B⁻¹).val p.1 p.2 := by
    obtain ⟨n, d, hd, hEq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) ((B⁻¹).val p.1 p.2)
    have hd0 : algebraMap (𝓞 K) K d ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
    exact ⟨n, ⟨d, hd⟩, by rw [← hEq, mul_div_cancel₀ _ hd0]⟩
  choose n₁ d₁ hn₁ using hfrac1
  choose n₂ d₂ hn₂ using hfrac2
  let D₁ : 𝓞 K := ∏ p : ι × ι, (d₁ p).1
  let D₂ : 𝓞 K := ∏ p : ι × ι, (d₂ p).1
  let d : 𝓞 K := D₁ * D₂
  have hd_ne : d ≠ 0 :=
    mul_ne_zero
      (Finset.prod_ne_zero_iff.2 fun p _ ↦ nonZeroDivisors.ne_zero (d₁ p).2)
      (Finset.prod_ne_zero_iff.2 fun p _ ↦ nonZeroDivisors.ne_zero (d₂ p).2)
  have hdK_ne : algebraMap (𝓞 K) K d ≠ 0 :=
    (map_ne_zero_iff _ RingOfIntegers.coe_injective).2 hd_ne
  let a : ι → ι → 𝓞 K := fun i j ↦
    (∏ q ∈ Finset.univ.erase (i, j), (d₁ q).1) * D₂ * n₁ (i, j)
  let a' : ι → ι → 𝓞 K := fun j i ↦
    D₁ * (∏ q ∈ Finset.univ.erase (j, i), (d₂ q).1) * n₂ (j, i)
  have ha_eq (i j : ι) :
      algebraMap (𝓞 K) K (a i j) = algebraMap (𝓞 K) K d * B.val i j := by
    have hD1 : (d₁ (i, j)).1 * ∏ q ∈ Finset.univ.erase (i, j), (d₁ q).1 = D₁ :=
      Finset.mul_prod_erase Finset.univ (fun q : ι × ι ↦ (d₁ q).1) (Finset.mem_univ (i, j))
    calc algebraMap (𝓞 K) K (a i j)
        = algebraMap (𝓞 K) K (∏ q ∈ Finset.univ.erase (i, j), (d₁ q).1) *
            algebraMap (𝓞 K) K D₂ * algebraMap (𝓞 K) K (n₁ (i, j)) := by
          simp only [a, map_mul]
      _ = algebraMap (𝓞 K) K (∏ q ∈ Finset.univ.erase (i, j), (d₁ q).1) *
            algebraMap (𝓞 K) K D₂ *
            (algebraMap (𝓞 K) K (d₁ (i, j)).1 * B.val i j) := by rw [hn₁ (i, j)]
      _ = (algebraMap (𝓞 K) K (d₁ (i, j)).1 *
            algebraMap (𝓞 K) K (∏ q ∈ Finset.univ.erase (i, j), (d₁ q).1)) *
            algebraMap (𝓞 K) K D₂ * B.val i j := by ring
      _ = algebraMap (𝓞 K) K D₁ * algebraMap (𝓞 K) K D₂ * B.val i j := by
          rw [← map_mul, hD1]
      _ = algebraMap (𝓞 K) K d * B.val i j := by simp only [d, map_mul]
  have ha'_eq (j i : ι) :
      algebraMap (𝓞 K) K (a' j i) = algebraMap (𝓞 K) K d * (B⁻¹).val j i := by
    have hD2 : (d₂ (j, i)).1 * ∏ q ∈ Finset.univ.erase (j, i), (d₂ q).1 = D₂ :=
      Finset.mul_prod_erase Finset.univ (fun q : ι × ι ↦ (d₂ q).1) (Finset.mem_univ (j, i))
    calc algebraMap (𝓞 K) K (a' j i)
        = algebraMap (𝓞 K) K D₁ *
            algebraMap (𝓞 K) K (∏ q ∈ Finset.univ.erase (j, i), (d₂ q).1) *
            algebraMap (𝓞 K) K (n₂ (j, i)) := by
          simp only [a', map_mul]
      _ = algebraMap (𝓞 K) K D₁ *
            algebraMap (𝓞 K) K (∏ q ∈ Finset.univ.erase (j, i), (d₂ q).1) *
            (algebraMap (𝓞 K) K (d₂ (j, i)).1 * (B⁻¹).val j i) := by rw [hn₂ (j, i)]
      _ = algebraMap (𝓞 K) K D₁ *
            (algebraMap (𝓞 K) K (d₂ (j, i)).1 *
              algebraMap (𝓞 K) K (∏ q ∈ Finset.univ.erase (j, i), (d₂ q).1)) *
            (B⁻¹).val j i := by ring
      _ = algebraMap (𝓞 K) K D₁ * algebraMap (𝓞 K) K D₂ * (B⁻¹).val j i := by
          rw [← map_mul, hD2]
      _ = algebraMap (𝓞 K) K d * (B⁻¹).val j i := by simp only [d, map_mul]
  have hB1 : B.val * (B⁻¹).val = 1 := by
    change (B * B⁻¹).val = (1 : GL ι K).val
    rw [mul_inv_cancel]
  have hB2 : (B⁻¹).val * B.val = 1 := by
    change (B⁻¹ * B).val = (1 : GL ι K).val
    rw [inv_mul_cancel]
  have h1 (i i' : ι) : ∑ j, a i j * a' j i' = if i = i' then d * d else 0 := by
    apply RingOfIntegers.coe_injective
    rw [map_sum]
    have hmul : (B.val * (B⁻¹).val) i i' = if i = i' then 1 else 0 := by
      rw [hB1, Matrix.one_apply]
    calc ∑ j, algebraMap (𝓞 K) K (a i j * a' j i')
        = ∑ j, (algebraMap (𝓞 K) K d * B.val i j) *
            (algebraMap (𝓞 K) K d * (B⁻¹).val j i') := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, ha_eq, ha'_eq]
      _ = (algebraMap (𝓞 K) K d * algebraMap (𝓞 K) K d) *
            ∑ j, B.val i j * (B⁻¹).val j i' := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (algebraMap (𝓞 K) K d * algebraMap (𝓞 K) K d) * (if i = i' then 1 else 0) := by
          simpa [Matrix.mul_apply] using congrArg ((algebraMap (𝓞 K) K d * algebraMap (𝓞 K) K d) * ·) hmul
      _ = algebraMap (𝓞 K) K (if i = i' then d * d else 0) := by
          split_ifs <;> simp
  have h2 (j j' : ι) : ∑ i, a' j i * a i j' = if j = j' then d * d else 0 := by
    apply RingOfIntegers.coe_injective
    rw [map_sum]
    have hmul : ((B⁻¹).val * B.val) j j' = if j = j' then 1 else 0 := by
      rw [hB2, Matrix.one_apply]
    calc ∑ i, algebraMap (𝓞 K) K (a' j i * a i j')
        = ∑ i, (algebraMap (𝓞 K) K d * (B⁻¹).val j i) *
            (algebraMap (𝓞 K) K d * B.val i j') := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, ha'_eq, ha_eq]
      _ = (algebraMap (𝓞 K) K d * algebraMap (𝓞 K) K d) *
            ∑ i, (B⁻¹).val j i * B.val i j' := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (algebraMap (𝓞 K) K d * algebraMap (𝓞 K) K d) * (if j = j' then 1 else 0) := by
          simpa [Matrix.mul_apply] using congrArg ((algebraMap (𝓞 K) K d * algebraMap (𝓞 K) K d) * ·) hmul
      _ = algebraMap (𝓞 K) K (if j = j' then d * d else 0) := by
          split_ifs <;> simp
  obtain ⟨V', hV, w, w', hc, hland, hval, hinv1, hinv2⟩ :=
    New.exists_matrix_sections (A := A) V a a' d h1 h2
  have hgen {C : CommRingCat} (φ : of K ⟶ C) :
      Spec.map φ ≫ genericBase K = Spec.map (ofHom (algebraMap (𝓞 K) K) ≫ φ) := by
    rw [genericBase, Spec.map_comp]
  have h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : of K ⟶ C⦄ ⦃t : Spec C ⟶ Spec (of (𝓞 K))⦄,
      Spec.map φ ≫ genericBase K = t → LandsIn (0 : Over.mk t ⟶ A).left V' := by
    intro C φ t ht
    refine hland _ (ofHom (algebraMap (𝓞 K) K) ≫ φ) ?_ (hz.zero_landsIn ht)
      (hdK_ne.isUnit.map φ.hom)
    rw [← hgen φ, ht]
    exact Over.w (0 : Over.mk t ⟶ A)
  have hw0 (i j : ι) :
      PointFn.ofSection (w i j) (of K) (0 : Over.mk (genericBase K) ⟶ A).left = B.val i j := by
    have h0K : LandsIn (0 : Over.mk (genericBase K) ⟶ A).left V' :=
      h0 (φ := 𝟙 (of K)) (by rw [Spec.map_id, Category.id_comp])
    have hv := hval i j (0 : Over.mk (genericBase K) ⟶ A).left
      (ofHom (algebraMap (𝓞 K) K)) (Over.w (0 : Over.mk (genericBase K) ⟶ A)) h0K
    change PointFn.ofSection (w i j) (of K) (0 : Over.mk (genericBase K) ⟶ A).left *
        algebraMap (𝓞 K) K d = algebraMap (𝓞 K) K (a i j) at hv
    rw [ha_eq, mul_comm (algebraMap (𝓞 K) K d)] at hv
    exact mul_right_cancel₀ hdK_ne hv
  have hW_eq : Matrix.of (fun i j ↦
      PointFn.ofSection (w i j) (of K) (0 : Over.mk (genericBase K) ⟶ A).left) = B.val :=
    Matrix.ext hw0
  have hz' : IsLieChart A (genericBase K) V' (New.linearChart hV w z)
      (fun r ↦ B.val * m r * (B⁻¹).val) := by
    refine New.IsLieChart.linear hV hz hc hinv1 hinv2 h0 fun r ↦ ?_
    rw [hW_eq, Matrix.mul_assoc, Matrix.mul_assoc, hB2, Matrix.mul_one]
  have hlieCoords {y : Over.mk (intDualBase K) ⟶ A} (hy : IsIntegralTangent A y) :
      lieCoords A (New.linearChart hV w z) y = B.val *ᵥ lieCoords A z y := by
    funext i
    simp only [lieCoords]
    rw [New.tangentCoords_linearChart hV hc h0 (inlHom_comp_genericBase K)
      hy.isInfinitesimal_genericTangent i]
    change TrivSqZeroExt.sndHom (R := K) (M := K) _ = (B.val *ᵥ fun j ↦ _) i
    rw [map_sum]
    simp only [Matrix.mulVec, dotProduct, hw0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change TrivSqZeroExt.snd (TrivSqZeroExt.inl (B.val i j) *
      tangentCoords z (genericTangent A y) j) = B.val i j * lieCoords A z y j
    simp [lieCoords]
  have hlat (v : ι → K) :
      v ∈ lieLattice A (New.linearChart hV w z) ↔ (B⁻¹).val *ᵥ v ∈ lieLattice A z := by
    rw [mem_lieLattice_iff A _ hz', mem_lieLattice_iff A _ hz]
    constructor
    · rintro ⟨y, hy, h⟩
      refine ⟨y, hy, ?_⟩
      rw [← h, hlieCoords hy, Matrix.mulVec_mulVec, hB2, Matrix.one_mulVec]
    · rintro ⟨y, hy, h⟩
      refine ⟨y, hy, ?_⟩
      rw [hlieCoords hy, h, Matrix.mulVec_mulVec, hB1, Matrix.one_mulVec]
  have hmat_cc : LinearMap.toMatrix'
      (New.Arakelov.chartChangeEquiv (New.linearChart hV w z) hz hz'
        (New.Arakelov.genDualBase_eq K) : (ι → K) →ₗ[K] (ι → K)) = B.val := by
    refine Matrix.ext fun i j ↦ ?_
    rw [LinearMap.toMatrix'_apply]
    change New.Arakelov.chartChange (New.linearChart hV w z) hz
      (New.Arakelov.genDualBase_eq K) (Pi.single j 1) i = B.val i j
    simp only [New.Arakelov.chartChange]
    rw [New.tangentCoords_linearChart hV hc h0 (New.Arakelov.genDualBase_eq K)
      (New.Arakelov.isInfinitesimal_tangentOf hz (New.Arakelov.genDualBase_eq K) (Pi.single j 1)) i]
    change TrivSqZeroExt.sndHom (R := K) (M := K) _ = B.val i j
    rw [map_sum]
    simp only [hw0]
    have hterm (k : ι) :
        TrivSqZeroExt.sndHom (R := K) (M := K) (TrivSqZeroExt.inl (B.val i k) *
          tangentCoords z (New.Arakelov.tangentOf hz (New.Arakelov.genDualBase_eq K)
            (Pi.single (M := fun _ : ι ↦ K) j 1)) k) =
          B.val i k * (Pi.single (M := fun _ : ι ↦ K) j 1) k := by
      have hk := New.Arakelov.snd_tangentCoords_tangentOf hz
        (New.Arakelov.genDualBase_eq K) (Pi.single (M := fun _ : ι ↦ K) j 1) k
      change TrivSqZeroExt.snd (TrivSqZeroExt.inl (B.val i k) *
        tangentCoords z (New.Arakelov.tangentOf hz (New.Arakelov.genDualBase_eq K)
          (Pi.single (M := fun _ : ι ↦ K) j 1)) k) = _
      simp [hk]
    refine (Finset.sum_congr rfl fun k _ ↦ hterm k).trans ?_
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by rw [Pi.single_eq_of_ne hkj, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same, mul_one]
  refine ⟨V', hV, w, hz', hlat, fun {W} _ σ e he u ↦ ?_⟩
  have hf := New.Arakelov.fderiv_chart_eq_mulVec hz hz' σ e he u
  rwa [hmat_cc] at hf

/-- **EXACT TWO-WAY `ONE-SCALE` EQUIVALENCE (`ERH.HasPrimitiveMarkedAxes ↔ h_eig`, ZERO `D2`!):**
on ANY `JR : ERH.JointStageRealization P s`, `carbon-8`'s geometric primitive-axes predicate
`ERH.HasPrimitiveMarkedAxes JR.modelStage JR.model.s_upper` holds **if and only if** `carbon-5`'s
endpoint predicate `HasPrimitiveJointAxesAt JR` (`h_eig` on `canonicalMarkedAxisLattice`) holds! -/
theorem modelStage_hasPrimitiveMarkedAxes_iff_h_eig
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    ERH.HasPrimitiveMarkedAxes JR.modelStage JR.model.s_upper ↔
      (letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
       ∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
         Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
           JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
           y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
             (modelStageReciprocity JR).field).range) := by
  let : ModuleObj (𝓞 (P.E s)) JR.modelStage.principal.group := JR.modelStage.action
  obtain ⟨V_M, z_M, m_M, hz_M_lie, h0_M, hX_deriv⟩ :=
    exists_modelStage_originLieChart_xLinearMatrix JR
  have hmem_ext_self (L : Submodule (𝓞 JR.model.K) (P.Φ s → JR.model.K)) (w : P.Φ s → JR.model.K) :
      letI : Algebra JR.model.K JR.model.K :=
        (IntermediateField.inclusion (le_rfl : JR.model.K ≤ JR.model.K)).toAlgebra
      w ∈ extLattice (K' := JR.model.K) (coordMap JR.model.K JR.model.K (P.Φ s)) L ↔ w ∈ L := by
    let : Algebra JR.model.K JR.model.K :=
      (IntermediateField.inclusion (le_rfl : JR.model.K ≤ JR.model.K)).toAlgebra
    have hcm : ∀ u : P.Φ s → JR.model.K, coordMap JR.model.K JR.model.K (P.Φ s) u = u := fun u ↦ by
      funext j; rfl
    have himg : coordMap JR.model.K JR.model.K (P.Φ s) '' (L : Set (P.Φ s → JR.model.K)) =
        (L : Set (P.Φ s → JR.model.K)) := by
      ext u; simp [hcm]
    change w ∈ Submodule.span (𝓞 JR.model.K)
      (coordMap JR.model.K JR.model.K (P.Φ s) '' (L : Set _)) ↔ _
    rw [himg, Submodule.span_eq]
  constructor
  · rintro ⟨U, w, m, hw, hdual, heig⟩
    have hB_w (v : P.Φ s → ℂ) :
        (1 : GL (P.Φ s) JR.model.K).val.map JR.model.K.val *ᵥ v =
          JR.modelStage.geometricChart.chart.coordinateDeriv w
            (fun y ↦ JR.model.s_upper y.1 * v y.1) := by
      change (1 : Matrix (P.Φ s) (P.Φ s) JR.model.K).map JR.model.K.val *ᵥ v =
        JR.modelStage.chart.coordinateDeriv w (fun y ↦ JR.model.s_upper y.1 * v y.1)
      rw [hdual v, Matrix.map_one JR.model.K.val (map_zero _) (map_one _), Matrix.one_mulVec]
    have hlat_eq :=
      ERH.ConjugateHostEndpoint.markedAxisLattice_eq_of_isLieChart JR.modelStage
        (le_rfl : JR.model.K ≤ JR.model.K) hz_M_lie hw JR.linearPartX 1 hX_deriv hB_w
    have hcol_inv (τ : P.Φ s) (x : JR.model.K) :
        (∀ i : P.Φ s, xLinearMatrix JR i τ * x ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range) ↔
          x ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range := by
      have hmem_iff := congrArg (fun S ↦ (Pi.single τ x : P.Φ s → JR.model.K) ∈ S) hlat_eq.symm
      simp only [ERH.TateReciprocity.mem_markedAxisLattice_iff, hmem_ext_self] at hmem_iff
      have hM_vec : (JR.linearPartX.val *ᵥ Pi.single τ x) = fun i ↦ xLinearMatrix JR i τ * x := by
        funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply, xLinearMatrix]
      have h1_vec : ((1 : GL (P.Φ s) JR.model.K).val *ᵥ Pi.single τ x) = Pi.single τ x := by
        change (1 : Matrix (P.Φ s) (P.Φ s) JR.model.K) *ᵥ Pi.single τ x = Pi.single τ x
        exact Matrix.one_mulVec _
      rw [mem_lieLattice_iff_range_of_isEtaleChart_zero hz_M_lie h0_M, hM_vec, h1_vec, heig τ x] at hmem_iff
      exact Iff.of_eq hmem_iff
    obtain ⟨hdet_ne, -⟩ := mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix JR
    have hcol_ne (τ : P.Φ s) : xColumnContentIdeal JR τ ≠ 0 := by
      intro h0
      have hzero_col (i : P.Φ s) : xLinearMatrix JR i τ = 0 := by
        have hle : FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR i τ) ≤ 0 :=
          h0 ▸ Finset.le_sup
            (f := fun j ↦ FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR j τ))
            (Finset.mem_univ i)
        exact (FractionalIdeal.mem_zero_iff (𝓞 JR.model.K)⁰).1
          (hle (FractionalIdeal.mem_spanSingleton_self (𝓞 JR.model.K)⁰ _))
      exact hdet_ne (Matrix.det_eq_zero_of_column_eq_zero τ hzero_col)
    have hcol_eq_one (τ : P.Φ s) : xColumnContentIdeal JR τ = 1 := by
      have hsup_K : (xColumnContentIdeal JR τ).coeToSubmodule =
          Submodule.span (𝓞 JR.model.K) (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ) :=
        coeToSubmodule_finset_sup_spanSingleton (fun i : P.Φ s ↦ xLinearMatrix JR i τ)
      have hinv_eq_one : (xColumnContentIdeal JR τ)⁻¹ = 1 := by
        ext x
        rw [FractionalIdeal.mem_one_iff (𝓞 JR.model.K)⁰]
        change x ∈ (xColumnContentIdeal JR τ)⁻¹ ↔
          x ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range
        rw [← hcol_inv τ x]
        have hmem_inv : x ∈ (xColumnContentIdeal JR τ)⁻¹ ↔
            ∀ a ∈ xColumnContentIdeal JR τ,
              a * x ∈ (1 : FractionalIdeal (𝓞 JR.model.K)⁰ JR.model.K) := by
          constructor
          · intro hx a ha
            have hm := FractionalIdeal.mul_mem_mul ha hx
            rwa [mul_inv_cancel₀ (hcol_ne τ)] at hm
          · intro h
            have hle : xColumnContentIdeal JR τ *
                FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ x ≤ 1 := by
              rw [FractionalIdeal.mul_le]
              intro a ha b hb
              rw [FractionalIdeal.mem_spanSingleton] at hb
              obtain ⟨r, rfl⟩ := hb
              have h1 := h a ha
              have h2 := (1 : FractionalIdeal (𝓞 JR.model.K)⁰ JR.model.K).coeToSubmodule.smul_mem r h1
              have h3 : a * (r • x) = r • (a * x) := by rw [Algebra.smul_def, Algebra.smul_def]; ring
              exact h3.symm ▸ h2
            have hmul := mul_le_mul_right hle (xColumnContentIdeal JR τ)⁻¹
            rw [← mul_assoc, inv_mul_cancel₀ (hcol_ne τ), one_mul, mul_one] at hmul
            exact hmul (FractionalIdeal.mem_spanSingleton_self (𝓞 JR.model.K)⁰ x)
        rw [hmem_inv]
        constructor
        · intro h i
          have hi : xLinearMatrix JR i τ ∈ xColumnContentIdeal JR τ :=
            (Finset.le_sup (f := fun j : P.Φ s ↦
              FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR j τ))
              (Finset.mem_univ i)) (FractionalIdeal.mem_spanSingleton_self (𝓞 JR.model.K)⁰ _)
          exact (FractionalIdeal.mem_one_iff (𝓞 JR.model.K)⁰).1 (h _ hi)
        · intro hall a ha
          have ha' : a ∈ Submodule.span (𝓞 JR.model.K)
              (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ) := hsup_K ▸ ha
          refine Submodule.span_induction (p := fun a _ ↦
              a * x ∈ (1 : FractionalIdeal (𝓞 JR.model.K)⁰ JR.model.K)) ?_ ?_ ?_ ?_ ha'
          · rintro _ ⟨i, rfl⟩
            exact (FractionalIdeal.mem_one_iff (𝓞 JR.model.K)⁰).2 (hall i)
          · rw [zero_mul]; exact (1 : FractionalIdeal (𝓞 JR.model.K)⁰ JR.model.K).zero_mem
          · intro u w' _ _ hu hw'
            rw [add_mul]; exact (1 : FractionalIdeal (𝓞 JR.model.K)⁰ JR.model.K).coeToSubmodule.add_mem hu hw'
          · intro r u _ hu
            have hsm : (r • u) * x = r • (u * x) := by rw [Algebra.smul_def, Algebra.smul_def]; ring
            rw [hsm]; exact (1 : FractionalIdeal (𝓞 JR.model.K)⁰ JR.model.K).coeToSubmodule.smul_mem r hu
      simpa using congrArg Inv.inv hinv_eq_one
    have h_int : ∀ i τ : P.Φ s, xLinearMatrix JR i τ ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range := by
      intro i τ
      have hi : xLinearMatrix JR i τ ∈ (1 : FractionalIdeal (𝓞 JR.model.K)⁰ JR.model.K) := by
        rw [← hcol_eq_one τ]
        exact (Finset.le_sup (f := fun j : P.Φ s ↦
          FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR j τ))
          (Finset.mem_univ i)) (FractionalIdeal.mem_spanSingleton_self (𝓞 JR.model.K)⁰ _)
      exact (FractionalIdeal.mem_one_iff (𝓞 JR.model.K)⁰).1 hi
    have h_int_p :=
      (hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_padicIntegral JR).1
        ((hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_integral JR).2 h_int)
    exact ((modelStage_detHeight_tfae_of_integral_xLinearMatrix JR h_int_p).out 4 5).1 hcol_eq_one
  · intro h_eig
    let R := modelStageReciprocity JR
    let : NumberField R.field := R.numberField
    let inc : JR.model.K →+* R.field := (IntermediateField.inclusion R.extendsModel).toRingHom
    have hmem_int_iff (z : JR.model.K) :
        inc z ∈ (algebraMap (𝓞 R.field) R.field).range ↔
          z ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range := by
      constructor
      · rintro ⟨a, ha⟩
        have hintR : IsIntegral ℤ (inc z) := ha ▸ a.2
        have hintK : IsIntegral ℤ z :=
          (isIntegral_algHom_iff (IntermediateField.inclusion R.extendsModel).toRingHom.toIntAlgHom
            (IntermediateField.inclusion R.extendsModel).injective).1 hintR
        exact ⟨⟨z, hintK⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨⟨inc (a : JR.model.K), a.2.map inc.toIntAlgHom⟩, rfl⟩
    obtain ⟨V', hV', w, hz', hlat', hfderiv'⟩ :=
      exists_linearChart_of_gl hz_M_lie JR.linearPartX⁻¹
    refine ⟨V', New.linearChart hV' w z_M, _, hz', fun x ↦ ?_, fun τ y ↦ ?_⟩
    · have hf := hfderiv' JR.model.K.val.toRingHom JR.modelStage.chart.expMap
        (JR.modelStage.chart.holomorphic 0) (fun p ↦ JR.model.s_upper p.1 * x p.1)
      have hX := hX_deriv x
      have hmul : (JR.linearPartX⁻¹).val.map JR.model.K.val.toRingHom *
          JR.linearPartX.val.map JR.model.K.val.toRingHom = 1 := by
        rw [← Matrix.map_mul, show (JR.linearPartX⁻¹).val * JR.linearPartX.val = 1 from by
          change (JR.linearPartX⁻¹ * JR.linearPartX).val = (1 : GL (P.Φ s) JR.model.K).val
          rw [inv_mul_cancel],
          Matrix.map_one JR.model.K.val.toRingHom (map_zero _) (map_one _)]
      refine hf.trans ?_
      change (JR.linearPartX⁻¹).val.map JR.model.K.val.toRingHom *ᵥ
        JR.modelStage.chart.coordinateDeriv z_M
          (fun p ↦ JR.model.s_upper p.1 * x p.1) = x
      rw [← hX]
      change ((JR.linearPartX⁻¹).val.map JR.model.K.val.toRingHom *ᵥ
        (JR.linearPartX.val.map JR.model.K.val.toRingHom *ᵥ x)) = x
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    · rw [hlat', inv_inv, mem_lieLattice_iff_range_of_isEtaleChart_zero hz_M_lie h0_M]
      have hM_vec : (JR.linearPartX.val *ᵥ Pi.single τ y) = fun i ↦ xLinearMatrix JR i τ * y := by
        funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply, xLinearMatrix]
      rw [hM_vec]
      have hlatR := (mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix JR).2
        (Pi.single (M := fun _ : P.Φ s ↦ R.field) τ (inc y))
      have hlatR' : Pi.single (M := fun _ : P.Φ s ↦ R.field) τ (inc y) ∈
            canonicalMarkedAxisLattice (TM := JR.model)
              JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
          ∀ i : P.Φ s, xLinearMatrix JR i τ * y ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range := by
        refine hlatR.trans (forall_congr' fun i ↦ ?_)
        have hvecR : ((xLinearMatrix JR).map (IntermediateField.inclusion R.extendsModel).toRingHom *ᵥ
            Pi.single (M := fun _ : P.Φ s ↦ R.field) τ (inc y)) i = inc (xLinearMatrix JR i τ * y) := by
          change ∑ j : P.Φ s, inc (xLinearMatrix JR i j) *
            (Pi.single (M := fun _ : P.Φ s ↦ R.field) τ (inc y)) j =
            inc (xLinearMatrix JR i τ * y)
          simp [Pi.single_apply, map_mul]
        rw [hvecR]
        exact hmem_int_iff (xLinearMatrix JR i τ * y)
      exact hlatR'.symm.trans ((h_eig τ (inc y)).trans (hmem_int_iff y))

/-- **ALL-EIGHT `ONE-SCALE` DISCHARGE FROM `ERH.HasPrimitiveMarkedAxes JR.modelStage JR.model.s_upper`:**
for ANY `JR : ERH.JointStageRealization P s` satisfying `carbon-8`'s geometric predicate
`ERH.HasPrimitiveMarkedAxes JR.modelStage JR.model.s_upper`, proves:
1. `D2`: `JR.modelStage.HasIntegralMarkedTangents (T := JR.model)`,
2. all-prime `p`-adic integrality `∀ p i τ, ‖ιₚ (xLinearMatrix JR i τ)‖ ≤ 1`,
3. all-prime 1D `p`-adic column primitivity `∀ p τ, ∃ i, ‖ιₚ (xLinearMatrix JR i τ)‖ = 1`,
4. `∀ τ, xColumnContentIdeal JR τ = 1`,
5. `h_eig` (`HasPrimitiveJointAxesAt JR`) on `JR.modelStage`,
6. `hμ_det` (`C/END-22`) on `modelStageLogScale JR`,
7. `carbon-4`'s `(2 / [JR.model.K : ℚ]) * log |Nm (det JR.linearPartX)| = stageDiscrCorrection P s`,
8. **sharpened unit Jacobian `∀ p, ¬ p ∣ P.q₁ s → ‖ιₚ (det (xLinearMatrix JR))‖ = 1` (including `p = P.d`)!** -/
theorem all_properties_of_hasPrimitiveMarkedAxes
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (hprim : ERH.HasPrimitiveMarkedAxes JR.modelStage JR.model.s_upper) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    JR.modelStage.HasIntegralMarkedTangents (T := JR.model) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1) ∧
    (∀ τ : P.Φ s, xColumnContentIdeal JR τ = 1) ∧
    (∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
        JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
        y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
          (modelStageReciprocity JR).field).range) ∧
    (∑ τ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity JR).field
          (fun emb ↦ modelStageLogScale JR emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
    ((2 / (Module.finrank ℚ JR.model.K : ℝ)) *
        Real.log |(Algebra.norm ℚ JR.linearPartX.val.det : ℝ)| =
      ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ P.q₁ s → ‖ιₚ (((xLinearMatrix JR).det : JR.model.K) : ℂ)‖ = 1) := by
  have h_eig := (modelStage_hasPrimitiveMarkedAxes_iff_h_eig JR).1 hprim
  have h_all := (ERH.ConjugateHostEndpoint.h_eig_modelStage_iff_padic_primitive_X_columns JR).1 h_eig
  obtain ⟨hD2, hint_p, hprim_p, hcol, h_eig', hdetH, hdet_q1⟩ :=
    all_properties_of_nonSplit_padicPrimitiveColumns JR (fun p _ _ _ ↦ h_all p)
  have hlog_det : (2 / (Module.finrank ℚ JR.model.K : ℝ)) *
      Real.log |(Algebra.norm ℚ JR.linearPartX.val.det : ℝ)| =
      ERH.MarkedCotangent.stageDiscrCorrection P s :=
    ((modelStage_detHeight_tfae_of_integral_xLinearMatrix JR hint_p).out 1 2).1 hdetH
  exact ⟨hD2, hint_p, hprim_p, hcol, h_eig', hdetH, hlog_det, hdet_q1⟩

/-- Same all-eight `ONE-SCALE` discharge directly from `ERH.HasPrimitiveMarkedAxes JR.chartStage JR.model.s_upper`
(transported to `JR.modelStage` via `ERH.HasPrimitiveMarkedAxes.of_canonicalCMStageOver_le`). -/
theorem all_properties_of_chartStage_hasPrimitiveMarkedAxes
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (hprim : ERH.HasPrimitiveMarkedAxes JR.chartStage JR.model.s_upper) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    JR.modelStage.HasIntegralMarkedTangents (T := JR.model) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1) ∧
    (∀ τ : P.Φ s, xColumnContentIdeal JR τ = 1) ∧
    (∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
        JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
        y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
          (modelStageReciprocity JR).field).range) ∧
    (∑ τ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity JR).field
          (fun emb ↦ modelStageLogScale JR emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
    ((2 / (Module.finrank ℚ JR.model.K : ℝ)) *
        Real.log |(Algebra.norm ℚ JR.linearPartX.val.det : ℝ)| =
      ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ P.q₁ s → ‖ιₚ (((xLinearMatrix JR).det : JR.model.K) : ℂ)‖ = 1) :=
  all_properties_of_hasPrimitiveMarkedAxes JR
    (hprim.of_canonicalCMStageOver_le JR.le_chartField JR.chartField_le_modelK)

/-- **COMPLETE 7-WAY `TFAE` ON `JR.modelStage` UNDER `D2` (`HasIntegralMarkedTangents`):**
extends the 6-way `TFAE` to include `carbon-8`'s `ERH.HasPrimitiveMarkedAxes JR.modelStage JR.model.s_upper`! -/
theorem modelStage_detHeight_tfae_of_hasIntegralMarkedTangents_with_primitiveMarkedAxes
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_int : JR.modelStage.HasIntegralMarkedTangents (T := JR.model)) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    List.TFAE
      [ (∑ τ : P.Φ s,
            avgOverComplexEmbs (modelStageReciprocity JR).field
              (fun emb ↦ modelStageLogScale JR emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s),
        ((2 / (Module.finrank ℚ JR.model.K : ℝ)) *
            Real.log |(Algebra.norm ℚ JR.linearPartX.val.det : ℝ)| =
          ERH.MarkedCotangent.stageDiscrCorrection P s),
        (∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) = 1),
        (∀ τ : P.Φ s, xColumnContentIdeal JR τ = 1),
        (∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
          Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
            JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
            y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
              (modelStageReciprocity JR).field).range),
        (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
          ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1),
        ERH.HasPrimitiveMarkedAxes JR.modelStage JR.model.s_upper ] := by
  have h6 := modelStage_detHeight_tfae_of_hasIntegralMarkedTangents JR h_int
  have hiff := modelStage_hasPrimitiveMarkedAxes_iff_h_eig JR
  tfae_have 1 ↔ 2 := h6.out 1 2
  tfae_have 2 ↔ 3 := h6.out 2 3
  tfae_have 3 ↔ 4 := h6.out 3 4
  tfae_have 4 ↔ 5 := h6.out 4 5
  tfae_have 5 ↔ 6 := h6.out 5 6
  tfae_have 5 ↔ 7 := hiff.symm
  tfae_finish

/-- **DIRECT `ONE-SCALE` UPGRADE OF `ERH.JointStageRealization.exists_ofFactory_of_hasPrimitiveMarkedAxes`:**
given ANY `C : ERH.JointStageChartData P s` with `hprim : ERH.HasPrimitiveMarkedAxes C.stage C.s_upper`
and `L : ERH.JointStageSplitLevelData P s C`, produces ONE single `R : ERH.JointStageRealization P s`
at scale `R.model.s_upper = C.s_upper` (zero rescaling!) carrying `HasPrimitiveMarkedAxes` on both
`R.chartStage` and `R.modelStage`, `D2`, all-prime 1D column primitivity, `∀ τ, xColumnContentIdeal R τ = 1`,
`h_eig` (`HasPrimitiveJointAxesAt R`), exact `hμ_det` (`C/END-22`), `carbon-4`'s `det linearPartX`
identity, AND sharpened `∀ p, ¬ p ∣ P.q₁ s → ‖ιₚ (det (xLinearMatrix R))‖ = 1` (including `p = P.d`)! -/
theorem exists_ofFactory_with_detHeight_and_q₁_unitJacobian_of_hasPrimitiveMarkedAxes
    {P : Parameters k} {s : ℕ}
    (C : ERH.JointStageChartData P s)
    (hprim : ERH.HasPrimitiveMarkedAxes C.stage C.s_upper)
    (L : ERH.JointStageSplitLevelData P s C) :
    ∃ R : ERH.JointStageRealization P s,
      letI : NumberField (modelStageReciprocity R).field := (modelStageReciprocity R).numberField
      R.chartField = C.chartField ∧
      R.model.a = C.principalScalar ∧
      R.model.s_upper = C.s_upper ∧
      ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper ∧
      ERH.HasPrimitiveMarkedAxes R.modelStage R.model.s_upper ∧
      R.modelStage.HasIntegralMarkedTangents (T := R.model) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
        ‖ιₚ ((xLinearMatrix R i τ : R.model.K) : ℂ)‖ ≤ 1) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
        ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix R i τ : R.model.K) : ℂ)‖ = 1) ∧
      (∀ τ : P.Φ s, xColumnContentIdeal R τ = 1) ∧
      (∀ (τ : P.Φ s) (y : (modelStageReciprocity R).field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := R.model)
          R.modelStage R.modelStage_powers R.hvac_modelStage ↔
          y ∈ (algebraMap (𝓞 (modelStageReciprocity R).field)
            (modelStageReciprocity R).field).range) ∧
      (∑ τ : P.Φ s,
          avgOverComplexEmbs (modelStageReciprocity R).field
            (fun emb ↦ modelStageLogScale R emb τ) =
        2 * (Module.finrank P.F (P.E s) : ℝ) *
            (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
          ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      ((2 / (Module.finrank ℚ R.model.K : ℝ)) *
          Real.log |(Algebra.norm ℚ R.linearPartX.val.det : ℝ)| =
        ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ¬ p ∣ P.q₁ s → ‖ιₚ (((xLinearMatrix R).det : R.model.K) : ℂ)‖ = 1) ∧
      (∀ [PadicPlace P.d], ‖ιₚ (((xLinearMatrix R).det : R.model.K) : ℂ)‖ = 1) := by
  obtain ⟨R, hCF, ha, hs, hprim_c, -, -, -, -⟩ :=
    ERH.JointStageRealization.exists_ofFactory_of_hasPrimitiveMarkedAxes C hprim L
  have hprim_m : ERH.HasPrimitiveMarkedAxes R.modelStage R.model.s_upper :=
    hprim_c.of_canonicalCMStageOver_le R.le_chartField R.chartField_le_modelK
  obtain ⟨hD2, hint_p, hprim_p, hcol, heig, hdetH, hlog_det, hdet_q1⟩ :=
    all_properties_of_hasPrimitiveMarkedAxes R hprim_m
  have hprod : ∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal R τ) : ℝ) = 1 :=
    Finset.prod_eq_one fun τ _ ↦ by rw [hcol τ, FractionalIdeal.absNorm_one, Rat.cast_one]
  exact ⟨R, hCF, ha, hs, hprim_c, hprim_m, hD2, hint_p, hprim_p, hcol, heig, hdetH, hlog_det,
    hdet_q1, norm_det_xLinearMatrix_eq_one_at_d R hint_p hprod⟩

/-- Helper: a diagonal CM eigen-Lie-chart `(V_e, z_e, t_e, c_eig)` on `G : MarkedPrincipalCMStage P s K`
matching `s_upper τ = K.val (c_eig τ) * t_e τ` with exact `𝓞 K`-eigenlines yields
`ERH.HasPrimitiveMarkedAxes G s_upper` via `exists_linearChart_of_gl` with `diag (c_eig)⁻¹`. -/
private theorem hasPrimitiveMarkedAxes_of_eigenChart_and_scale_eq
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K) {s_upper : P.Φ s → ℂ}
    {V_e : G.principal.group.left.Opens}
    {z_e : P.Φ s → Γ(G.principal.group.left, V_e)}
    {m_e : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of K)}
    (hz_e : letI := G.action
      IsLieChart G.principal.group (genericBase K) V_e z_e m_e)
    {t_e : P.Φ s → ℂ} {c_eig : P.Φ s → K}
    (ht_e : ∀ τ : P.Φ s, t_e τ ≠ 0) (hc_eig : ∀ τ : P.Φ s, c_eig τ ≠ 0)
    (hs_eq : ∀ τ : P.Φ s, s_upper τ = K.val (c_eig τ) * t_e τ)
    (hder_e : ∀ i j : P.Φ s,
      fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
          PointFn.ofSection (z_e i) (of ℂ) (G.chart.expMap v).left) 0
        (Pi.single (j, ()) 1) = if i = j then (t_e j)⁻¹ else 0)
    (heig_e : ∀ (τ : P.Φ s) (x : K),
      Pi.single τ x ∈ lieLattice G.principal.group z_e ↔
        ∃ a : 𝓞 K, x = algebraMap (𝓞 K) K a * c_eig τ) :
    ERH.HasPrimitiveMarkedAxes G s_upper := by
  let : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let B_inv : GL (P.Φ s) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal fun τ ↦ (c_eig τ)⁻¹) (by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun τ _ ↦ inv_ne_zero (hc_eig τ))
  have hB_inv_inv : (B_inv⁻¹).val = Matrix.diagonal c_eig := by
    have hmul : Matrix.diagonal c_eig * B_inv.val = 1 := by
      change Matrix.diagonal c_eig * Matrix.diagonal (fun τ ↦ (c_eig τ)⁻¹) = 1
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun τ ↦ c_eig τ * (c_eig τ)⁻¹) = fun _ ↦ (1 : K) :=
        funext fun τ ↦ mul_inv_cancel₀ (hc_eig τ)
      rw [h1, Matrix.diagonal_one]
    have hmul' := congrArg (· * (B_inv⁻¹).val) hmul
    rw [Matrix.mul_assoc, show B_inv.val * (B_inv⁻¹).val = 1 from by
      change (B_inv * B_inv⁻¹).val = (1 : GL (P.Φ s) K).val
      rw [mul_inv_cancel], Matrix.mul_one, Matrix.one_mul] at hmul'
    exact hmul'.symm
  obtain ⟨V', hV', w, hz', hlat', hfderiv'⟩ := exists_linearChart_of_gl hz_e B_inv
  refine ⟨V', New.linearChart hV' w z_e, _, hz', fun x ↦ ?_, fun τ y ↦ ?_⟩
  · have hf := hfderiv' K.val.toRingHom G.chart.expMap (G.chart.holomorphic 0)
      (fun p ↦ s_upper p.1 * x p.1)
    have hder_vec : (fun j ↦ fderiv ℂ (fun u ↦
        PointFn.ofSection (z_e j) (of ℂ) (G.chart.expMap u).left) 0
          (fun p ↦ s_upper p.1 * x p.1)) =
        fun j ↦ K.val (c_eig j) * x j := by
      have hv_sum : (fun y : P.Φ s × Unit ↦ s_upper y.1 * x y.1) =
          ∑ j : P.Φ s, (s_upper j * x j) • (Pi.single (j, ()) (1 : ℂ) : P.Φ s × Unit → ℂ) := by
        funext ⟨i, ⟨⟩⟩
        rw [Finset.sum_apply]
        simp [Pi.single_apply]
      funext i
      rw [hv_sum, map_sum]
      simp only [map_smul, smul_eq_mul, hder_e, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, hs_eq i]
      field_simp [ht_e i]
    refine hf.trans ?_
    refine (congrArg ((B_inv.val.map K.val.toRingHom) *ᵥ ·) hder_vec).trans ?_
    funext i
    change ((Matrix.diagonal (fun τ ↦ (c_eig τ)⁻¹)).map K.val.toRingHom *ᵥ
      fun j ↦ K.val (c_eig j) * x j) i = x i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.diagonal_apply, apply_ite,
      map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, map_inv₀]
    have hcC : K.val (c_eig i) ≠ 0 := (map_ne_zero K.val).2 (hc_eig i)
    change (K.val (c_eig i))⁻¹ * (K.val (c_eig i) * x i) = x i
    field_simp [hcC]
  · rw [hlat', hB_inv_inv]
    have hvec : Matrix.diagonal c_eig *ᵥ Pi.single τ y = Pi.single τ (c_eig τ * y) := by
      funext i
      by_cases hi : i = τ
      · subst hi; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply]
      · simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, hi]
    rw [hvec, heig_e τ]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, mul_right_cancel₀ (hc_eig τ) (by rw [← ha, mul_comm])⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, mul_comm _ _⟩

/-- Helper: initial signed disk on `ERH.canonicalCMStage P s` at every finite prime `p` from a
diagonal CM eigen-Lie-chart on `ERH.canonicalCMStageOver P s K₀ hK₀` (following `erh-6`
`00bb57106172`). -/
private theorem hasSplitWildOriginDisk_of_eigenChart
    {P : Parameters k} {s : ℕ} {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (hK₀ : ERH.canonicalCMStageField P s ≤ K₀) {s_upper : P.Φ s → ℂ}
    (hs_upper : ∀ τ : P.Φ s, s_upper τ ≠ 0)
    {V : (ERH.canonicalCMStageOver P s K₀ hK₀).principal.group.left.Opens}
    {z : P.Φ s → Γ((ERH.canonicalCMStageOver P s K₀ hK₀).principal.group.left, V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of K₀)}
    (hz : letI := (ERH.canonicalCMStageOver P s K₀ hK₀).action
      IsLieChart (ERH.canonicalCMStageOver P s K₀ hK₀).principal.group (genericBase K₀) V z m)
    {t : P.Φ s → ℂ} {c : P.Φ s → K₀}
    (ht : ∀ τ : P.Φ s, t τ ≠ 0)
    (hscale : ∀ τ : P.Φ s, s_upper τ = K₀.val (c τ) * t τ)
    (hder : ∀ i j : P.Φ s,
      fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
          PointFn.ofSection (z i) (of ℂ) ((ERH.canonicalCMStageOver P s K₀ hK₀).chart.expMap v).left) 0
        (Pi.single (j, ()) 1) = if i = j then (t j)⁻¹ else 0)
    (hlat : ∀ (τ : P.Φ s) (x : K₀),
      Pi.single τ x ∈ lieLattice (ERH.canonicalCMStageOver P s K₀ hK₀).principal.group z ↔
        ∃ a : 𝓞 K₀, x = algebraMap (𝓞 K₀) K₀ a * c τ)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    (ERH.canonicalCMStage P s).HasSplitWildOriginDisk s_upper p := by
  let G := ERH.canonicalCMStageOver P s K₀ hK₀
  let := G.action
  let H := G.toIntegralCMStage P s
  apply (ERH.canonicalCMStage_hasSplitWildOriginDisk_iff_over K₀ hK₀ s_upper).2
  apply IntegralCMStage.HasSignedExitChart.splitWildOriginDisk H
  apply H.exists_signedExitDisk_of_integralLieVectors p s_upper hs_upper _ <|
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      (CategoryTheory.IsPullback.of_hasPullback G.principal.group.hom
        (integralBase K₀.val.toRingHom p))
      (G.hasMarkedThetaPowers P s).relativeDimension
  rintro ⟨τ, ⟨⟩⟩
  let w : P.Φ s × Unit → ℂ := Pi.single (τ, ()) (s_upper τ)
  have hcoords (i : P.Φ s) :
      fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (CommRingCat.of ℂ) (G.chart.expMap v).left) 0 w =
        K₀.val ((Pi.single τ (c τ) : P.Φ s → K₀) i) := by
    have hw : w = s_upper τ • Pi.single (τ, ()) (1 : ℂ) := by
      ext ⟨j, ⟨⟩⟩
      by_cases hj : j = τ <;> simp [w, hj]
    rw [hw, map_smul, smul_eq_mul, hder i τ]
    by_cases hi : i = τ
    · subst i; simp [hscale, ht]
    · simp [hi]
  obtain ⟨x, hx, hjet⟩ := New.Arakelov.exists_integral_tangent_of_jet_coords hz K₀.val.toRingHom
    G.chart.expMap (G.chart.holomorphic 0) w (Pi.single τ (c τ))
    ((hlat τ (c τ)).2 ⟨1, by simp⟩) hcoords
  apply integralLieVector_of_integral_tangent K₀.val.toRingHom
    (H.overPlace p).choose w x hx
  let π := ((Over.mapPullbackAdj (integralBase K₀.val.toRingHom p)).counit.app
    G.principal.group).left
  have project (a) :
      atGeneric (H.overPlace p).choose.expMap a ≫ π = (G.chart.expMap a).left :=
    (H.overPlace p).choose_spec.2.1 a
  change IsJet (fun a ↦
    atGeneric (H.overPlace p).choose.expMap a ≫ π) 0 _ _
  simp_rw [project]
  exact hjet

/-- **`K`-INDEPENDENT `ONE-SCALE` PRIMITIVE-AXES PROFILE ON `ERH.canonicalCMStageOver`:**
chooses ONE threshold field `K₀ ≥ ERH.canonicalCMStageField P s` (containing all `Φ τ (𝓞 (P.E s))`
and `P.hostEmb ρ P.rF`) and ONE fixed nonzero scale `s_upper : P.Φ s → ℂ` BEFORE `K`, unconditionally
carrying:
1. `(ERH.canonicalCMStage P s).HasSplitWildOriginDisk s_upper p` for every prime `p`,
2. `ERH.HasPrimitiveMarkedAxes (ERH.canonicalCMStageOver P s K (hK₀.trans hK)) s_upper` for EVERY
   number field `K ≥ K₀`, and
3. all eight properties (`D2`, all-prime 1D column primitivity, `xColumnContentIdeal = 1`,
   `HasPrimitiveJointAxesAt`, `hμ_det`, `log |Nm det| = stageDiscrCorrection`, and `p ∤ P.q₁ s`
   [including `p = P.d`] unit Jacobian) for every `JR : ERH.JointStageRealization P s` whose
   coefficient field satisfies `K₀ ≤ JR.model.K` and whose upper scale matches `s_upper`.
Note: choosing this profile does not by itself construct `R : ERH.JointStageRealization P s`;
`h_conj_axes` closes once `R` is constructed at this scale `s_upper` from the start. -/
theorem exists_oneScale_primitiveMarkedAxes_profile (P : Parameters k) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (hK₀ : ERH.canonicalCMStageField P s ≤ K₀)
      (s_upper : P.Φ s → ℂ),
      (∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), Φ τ (a : P.E s) ∈ K₀) ∧
      (∀ ρ : InfinitePlace k, P.hostEmb ρ P.rF ∈ K₀) ∧
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        (ERH.canonicalCMStage P s).HasSplitWildOriginDisk s_upper p) ∧
      (∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK : K₀ ≤ K),
        ERH.HasPrimitiveMarkedAxes (ERH.canonicalCMStageOver P s K (hK₀.trans hK)) s_upper) ∧
      (∀ (JR : ERH.JointStageRealization P s),
        K₀ ≤ JR.model.K → JR.model.s_upper = s_upper →
        letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
        JR.modelStage.HasIntegralMarkedTangents (T := JR.model) ∧
        (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
          ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1) ∧
        (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
          ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1) ∧
        (∀ τ : P.Φ s, xColumnContentIdeal JR τ = 1) ∧
        (∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
          Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
            JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
            y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
              (modelStageReciprocity JR).field).range) ∧
        (∑ τ : P.Φ s,
            avgOverComplexEmbs (modelStageReciprocity JR).field
              (fun emb ↦ modelStageLogScale JR emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
        ((2 / (Module.finrank ℚ JR.model.K : ℝ)) *
            Real.log |(Algebra.norm ℚ JR.linearPartX.val.det : ℝ)| =
          ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
        (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
          ¬ p ∣ P.q₁ s → ‖ιₚ (((xLinearMatrix JR).det : JR.model.K) : ℂ)‖ = 1)) := by
  obtain ⟨K₀, _, hK₀, s_upper, hK₀_split, hs_upper, hK₀_rF, hfree⟩ :=
    ERH.VacuumDescent.CanonicalStageChart.exists_canonicalCMStageOver_free_lieLattice_and_eigenbasis P s
  have hprim_all (K : IntermediateField ℚ ℂ) [NumberField K] (hK : K₀ ≤ K) :
      ERH.HasPrimitiveMarkedAxes (ERH.canonicalCMStageOver P s K (hK₀.trans hK)) s_upper := by
    obtain ⟨V_e, z_e, t_e, _, c_eig, ht_e, hc_eig, hs_eq, hz_e, hder_e, heig_e⟩ := hfree K hK
    exact hasPrimitiveMarkedAxes_of_eigenChart_and_scale_eq
      (ERH.canonicalCMStageOver P s K (hK₀.trans hK)) hz_e ht_e hc_eig hs_eq hder_e heig_e
  have hdisk (p : ℕ) [Fact p.Prime] [PadicPlace p] :
      (ERH.canonicalCMStage P s).HasSplitWildOriginDisk s_upper p := by
    obtain ⟨V, z, t, _, c, ht, _, hscale, hz, hder, hlat⟩ := hfree K₀ le_rfl
    exact hasSplitWildOriginDisk_of_eigenChart hK₀ hs_upper hz ht hscale hder hlat p
  refine ⟨K₀, inferInstance, hK₀, s_upper, hK₀_split, hK₀_rF, hs_upper, hdisk, hprim_all,
    fun JR hK₀R hsR ↦ ?_⟩
  have hprim_m : ERH.HasPrimitiveMarkedAxes JR.modelStage JR.model.s_upper := by
    rw [hsR]
    exact hprim_all JR.model.K hK₀R
  exact all_properties_of_hasPrimitiveMarkedAxes JR hprim_m

open New.Variety in
/-- **CONDITIONAL `ONE-SCALE` `CanonicalStageChart` FACTORY THEOREM:**
chooses ONE fixed `(K₀, hK₀, s_upper)` carrying `(ERH.canonicalCMStage P s).HasSplitWildOriginDisk s_upper p`
for every prime `p` and `ERH.HasPrimitiveMarkedAxes (ERH.canonicalCMStageOver P s K _) s_upper` for
every `K ≥ K₀`. Given an affine open `(W₀, hW₀, h0_W₀)` around the zero section over `Spec (𝓞 K)`,
produces `C : ERH.JointStageChartData P s` with `ERH.HasPrimitiveMarkedAxes C.stage C.s_upper`
(feeding `carbon-8`'s `split_unit_of_clearedThetaChart_and_primitiveAxes` directly) and
`JointStageTangentData P s C`; given `L : ERH.JointStageSplitLevelData P s C`, constructs ONE single
`R : ERH.JointStageRealization P s` at scale `s_upper` carrying `HasPrimitiveMarkedAxes` on both
`R.chartStage` and `R.modelStage`, `D2`, all-prime 1D column primitivity, `xColumnContentIdeal = 1`,
`h_eig` (`HasPrimitiveJointAxesAt R`), exact `hμ_det` (`C/END-22`), `log |Nm det| = stageDiscrCorrection`,
and sharpened `∀ p, ¬ p ∣ P.q₁ s → ‖ιₚ (det (xLinearMatrix R))‖ = 1` (including `p = P.d`).
Note: constructing `R` remains conditional on `(W₀, hW₀, h0_W₀)` and `JointStageSplitLevelData`. -/
theorem exists_jointStageRealization_oneScale_of_affineOpen
    (P : Parameters k) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (hK₀ : ERH.canonicalCMStageField P s ≤ K₀)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        (ERH.canonicalCMStage P s).HasSplitWildOriginDisk s_upper p) ∧
      (∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₀K : K₀ ≤ K),
        ERH.HasPrimitiveMarkedAxes (ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)) s_upper) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₀K : K₀ ≤ K),
        let G := ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)
        ∀ (W₀ : G.principal.group.left.Opens) (_ : IsAffineOpen W₀)
          (_ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left W₀),
          ∃ C : ERH.JointStageChartData P s,
            C.chartField = K ∧
            C.s_upper = s_upper ∧
            ERH.HasPrimitiveMarkedAxes C.stage C.s_upper ∧
            ERH.JointStageTangentData P s C ∧
            (ERH.JointStageSplitLevelData P s C →
              ∃ R : ERH.JointStageRealization P s,
                letI : NumberField (modelStageReciprocity R).field := (modelStageReciprocity R).numberField
                R.chartField = K ∧
                R.model.a = C.principalScalar ∧
                R.model.s_upper = s_upper ∧
                ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper ∧
                ERH.HasPrimitiveMarkedAxes R.modelStage R.model.s_upper ∧
                R.modelStage.HasIntegralMarkedTangents (T := R.model) ∧
                (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
                  ‖ιₚ ((xLinearMatrix R i τ : R.model.K) : ℂ)‖ ≤ 1) ∧
                (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
                  ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix R i τ : R.model.K) : ℂ)‖ = 1) ∧
                (∀ τ : P.Φ s, xColumnContentIdeal R τ = 1) ∧
                (∀ (τ : P.Φ s) (y : (modelStageReciprocity R).field),
                  Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := R.model)
                    R.modelStage R.modelStage_powers R.hvac_modelStage ↔
                    y ∈ (algebraMap (𝓞 (modelStageReciprocity R).field)
                      (modelStageReciprocity R).field).range) ∧
                (∑ τ : P.Φ s,
                    avgOverComplexEmbs (modelStageReciprocity R).field
                      (fun emb ↦ modelStageLogScale R emb τ) =
                  2 * (Module.finrank P.F (P.E s) : ℝ) *
                      (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
                    ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
                ((2 / (Module.finrank ℚ R.model.K : ℝ)) *
                    Real.log |(Algebra.norm ℚ R.linearPartX.val.det : ℝ)| =
                  ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
                (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
                  ¬ p ∣ P.q₁ s → ‖ιₚ (((xLinearMatrix R).det : R.model.K) : ℂ)‖ = 1) ∧
                (∀ [PadicPlace P.d], ‖ιₚ (((xLinearMatrix R).det : R.model.K) : ℂ)‖ = 1)) := by
  obtain ⟨K₀, _, hK₀, s_upper, hK₀_split, hs_upper, hK₀_rF, hfree⟩ :=
    ERH.VacuumDescent.CanonicalStageChart.exists_canonicalCMStageOver_free_lieLattice_and_eigenbasis P s
  have hprim_all (K : IntermediateField ℚ ℂ) [NumberField K] (hK : K₀ ≤ K) :
      ERH.HasPrimitiveMarkedAxes (ERH.canonicalCMStageOver P s K (hK₀.trans hK)) s_upper := by
    obtain ⟨V_e, z_e, t_e, _, c_eig, ht_e, hc_eig, hs_eq, hz_e, hder_e, heig_e⟩ := hfree K hK
    exact hasPrimitiveMarkedAxes_of_eigenChart_and_scale_eq
      (ERH.canonicalCMStageOver P s K (hK₀.trans hK)) hz_e ht_e hc_eig hs_eq hder_e heig_e
  have hdisk (p : ℕ) [Fact p.Prime] [PadicPlace p] :
      (ERH.canonicalCMStage P s).HasSplitWildOriginDisk s_upper p := by
    obtain ⟨V, z, t, _, c, ht, _, hscale, hz, hder, hlat⟩ := hfree K₀ le_rfl
    exact hasSplitWildOriginDisk_of_eigenChart hK₀ hs_upper hz ht hscale hder hlat p
  refine ⟨K₀, inferInstance, hK₀, s_upper, hs_upper, hdisk, hprim_all, fun K _ hK₀K W₀ hW₀ h0_W₀ ↦ ?_⟩
  let G := ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)
  let i₀ := ERH.canonicalCMStageOver_originIdx P s K (hK₀.trans hK₀K)
  have h0_i₀ := ERH.canonicalCMStageOver_originIdx_landsIn P s K (hK₀.trans hK₀K)
  obtain ⟨V_e, z_e, t_e, b_lat, c_eig, ht_e, hc_eig_ne, hs_eq, hz_e, hder_e, hc_eig_iff⟩ :=
    hfree K hK₀K
  have hprim_K : ERH.HasPrimitiveMarkedAxes G s_upper :=
    hasPrimitiveMarkedAxes_of_eigenChart_and_scale_eq G hz_e ht_e hc_eig_ne hs_eq hder_e hc_eig_iff
  obtain ⟨V, z, hV, hV_le, hz, h0_V⟩ :=
    G.exists_global_affine_etale_originChart (fun a τ ↦ hK₀K (hK₀_split a τ))
      V_e z_e hz_e b_lat c_eig hc_eig_ne hc_eig_iff i₀ h0_i₀ W₀ hW₀ h0_W₀
  obtain ⟨C, hCK, hCs, hprim_C, hT⟩ :=
    ERH.JointStageChartData.exists_with_tangentData_of_globalEtaleChart_and_primitiveAxes
      K (hK₀.trans hK₀K) (fun ρ ↦ hK₀K (hK₀_rF ρ)) s_upper hs_upper hprim_K i₀ V hV hV_le z hz h0_V
  refine ⟨C, hCK, hCs, hprim_C, hT, fun hL ↦ ?_⟩
  obtain ⟨R, hRK, hRa, hRs, hprim_c, hprim_m, hD2, hint_p, hprim_p, hcol, heig, hdetH,
      hlog_det, hdet_q1, hdet_d⟩ :=
    exists_ofFactory_with_detHeight_and_q₁_unitJacobian_of_hasPrimitiveMarkedAxes C hprim_C hL
  exact ⟨R, hRK.trans hCK, hRa, hRs.trans hCs, hprim_c, hprim_m, hD2, hint_p, hprim_p, hcol,
    heig, hdetH, hlog_det, hdet_q1, hdet_d⟩

end OneScalePrimitiveAxesHeightSum

end ERH.CanonicalHeightSum

end
