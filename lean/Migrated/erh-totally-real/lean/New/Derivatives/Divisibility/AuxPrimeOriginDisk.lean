import New.Derivatives.Divisibility.AuxPrimeCanonicalBlocks
import New.Derivatives.Divisibility.DivisibilityAssembly
import New.Derivatives.Divisibility.MarkedStageExitChart
import New.Derivatives.Divisibility.SplitWildCubicalDisk
import New.Derivatives.Divisibility.SplitWildExitFraction

/-!
# Canonical Auxiliary-Prime Origin Disk & `ReadsTaylor` Package at `p = P.d` (`EF-PLAN-002 · D3`)

Eliminates ALL origin-disk, radius, chart-index, and `ReadsTaylor` premises `(r, hr, D, i, hi, B, hB)`
from `ERH.VacuumDescent.CubicalFibreModel.SignedCharts.HasCanonicalAuxBasis` (`AuxPrimeCanonicalBlocks.lean`)
and `PrincipalThetaModel.hasCanonicalAuxBasis_of_formalGroup` on any `MarkedPrincipalCMStage` /
`ERH.JointStageRealization` carrying `HasIntegralMarkedTangents` (or `HasPrimitiveJointAxesAt`) —
with **ZERO `IsProjEmbedding`**, **ZERO `N₀`**, and **ZERO `hFJ_proj`**:

1. **§1 Exact Radius Identity at `p = P.d` (`auxPrimeMarked_radius_eq_splitWildExitExponent`):**
   combines `New.Parameters.frobPatternWeight_eq_frobPartnerWeight` (`Divisibility.lean:685`),
   `New.Parameters.splitWildPartnerGain_eq_tsum` (`SplitWildWeight.lean:117`), and
   `ERH.AuxPrimeMarked.rate` (`AuxPrimeMarkedRadii.lean:94`) to prove that the mixed ramified/unramified
   auxiliary-prime Cartier radii `(AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s`
   coincide **identically** with the split-wild exit exponents `1 / (P.d - 1) - P.splitWildExitGain s P.d τ`
   for every totally real `k`, every `P : Parameters k`, every `s : ℕ`, every `[PadicPlace P.d]`,
   and every mark `τ : P.Φ s`.
2. **§2 Unconditional Auxiliary-Prime `IntegralMarkedDisk` & `ReadsTaylor` on `MarkedPrincipalCMStage`
   and `ERH.JointStageRealization`:**
   - `MarkedPrincipalCMStage.exists_auxPrimeOriginDisk_of_integralMarkedTangents`: from
     `G.HasIntegralMarkedTangents (T := T)` alone (via `MarkedStageExitChart`), constructs
     `(r, hr, D)` at the exact `AuxPrimeMarked` radii;
   - `JointStageRealization.exists_auxPrimeOriginDisk_and_readsTaylor`: on any
     `R : ERH.JointStageRealization P s` with `R.modelStage.HasIntegralMarkedTangents` (or
     `HasPrimitiveJointAxesAt R`), constructs the complete `(r, hr, D, i, hi, B, hB)` package on
     `R.modelStage` with normalized series `B_norm = R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)`;
   - `JointStageRealization.integralCoeffs_X_auxPrimeRadii`: proves all-order integrality of
     `R.model.X` rescaled by the exact `AuxPrimeMarked` radii from 1st-order tangent integrality
     at `p = P.d` alone.
3. **§3 Unconditional `k = ℚ` unramified-block emptiness (`isEmpty_unramEmb_rat`).**
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Space
  New.Variety New.MarkedFrame MvPowerSeries
open scoped Classical MonoidalCategory

namespace ERH.AuxPrimeOriginDisk

open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

/-! ## §1. Exact Identity Between `AuxPrimeMarked` Radii and `splitWildExitScale` at `p = P.d` -/

section RadiusIdentity

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- At `p = P.d`, `P.splitWildExitGain s P.d τ` equals the exact weighted Frobenius pattern sum
`∑'_{e > 0} P.frobPatternWeight s P.d τ e * P.d⁻¹ ^ e`. -/
theorem splitWildExitGain_at_d_eq_tsum_frobPatternWeight
    (P : Parameters k) (s : ℕ) [PadicPlace P.d] (τ : P.Φ s) :
    (P.splitWildExitGain s P.d τ : ℝ) =
      ∑' e : ℕ, if 0 < e then P.frobPatternWeight s P.d τ e * (P.d : ℝ)⁻¹ ^ e else 0 := by
  have hnot_q1 : ¬P.d ∣ P.q₁ s := P.d_prime.coprime_iff_not_dvd.1 (P.coprime_q₁_d s).symm
  have hnot_discr : ¬(P.d : ℤ) ∣ NumberField.discr k :=
    ERH.not_dvd_discr_of_not_dvd_q₁ P hnot_q1
  rw [P.splitWildExitGain_eq_splitWildPartnerGain_of_dvd_q₁_not_dvd_discr τ,
    P.splitWildPartnerGain_eq_tsum (s := s) (p := P.d) τ]
  refine tsum_congr fun e ↦ ?_
  by_cases he : 0 < e
  · simp only [he, ↓reduceIte, ← P.frobPatternWeight_eq_frobPartnerWeight hnot_q1 hnot_discr he τ,
      div_eq_mul_inv, inv_pow]
  · simp only [he, ↓reduceIte]

/-- **Exact Radius Identity at `p = P.d`:**
for every totally real `k`, every `P : Parameters k`, every `s : ℕ`, every `[PadicPlace P.d]`,
and every mark `τ : P.Φ s`, the mixed ramified/unramified auxiliary-prime Cartier exponent
`AuxPrimeMarked.numer P s τ / AuxPrimeMarked.denom P s` equals `1 / (P.d - 1) - P.splitWildExitGain s P.d τ`
identically! -/
theorem auxPrimeMarked_radius_eq_splitWildExitExponent
    (P : Parameters k) (s : ℕ) [PadicPlace P.d] (τ : P.Φ s) :
    (ERH.AuxPrimeMarked.numer P s τ : ℝ) / ERH.AuxPrimeMarked.denom P s =
      1 / ((P.d : ℝ) - 1) - P.splitWildExitGain s P.d τ := by
  have h1 := ERH.AuxPrimeMarked.rate P s τ
  have h2 := splitWildExitGain_at_d_eq_tsum_frobPatternWeight P s τ
  linarith

/-- **Exact Norm Identity at `p = P.d`:**
`‖(P.exists_splitWildExitScale s P.d τ).choose‖` equals the exact auxiliary-prime Cartier radius
`P.d ^ (-(AuxPrimeMarked.numer P s τ / AuxPrimeMarked.denom P s))`! -/
theorem norm_splitWildExitScale_at_d
    (P : Parameters k) (s : ℕ) [PadicPlace P.d] (τ : P.Φ s) :
    ‖(P.exists_splitWildExitScale s P.d τ).choose‖ =
      (P.d : ℝ) ^ (-((ERH.AuxPrimeMarked.numer P s τ : ℝ) / ERH.AuxPrimeMarked.denom P s)) := by
  rw [(P.exists_splitWildExitScale s P.d τ).choose_spec,
    auxPrimeMarked_radius_eq_splitWildExitExponent P s τ]

end RadiusIdentity

/-! ## §2. Unconditional Auxiliary-Prime `IntegralMarkedDisk` & `ReadsTaylor` Package -/

section OriginDiskAndReadsTaylor

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Unconditional Auxiliary-Prime `IntegralMarkedDisk` from `HasIntegralMarkedTangents` (ZERO `N₀`,
ZERO `IsProjEmbedding`!):**
on ANY `G : MarkedPrincipalCMStage P s T.K` with `G.HasIntegralMarkedTangents (T := T)`,
constructs `(r, hr, D)` at the exact `AuxPrimeMarked` radii on `G` at `p = P.d` via
`DivisibilityAssembly.hasSplitWildOriginDisk_of_integralMarkedTangents` + `norm_splitWildExitScale_at_d`! -/
theorem MarkedPrincipalCMStage.exists_auxPrimeOriginDisk_of_integralMarkedTangents
    {P : Parameters k} {s : ℕ} [PadicPlace P.d]
    (T : ERH.ThetaModel P s) (G : MarkedPrincipalCMStage P s T.K)
    (hinteg : G.HasIntegralMarkedTangents (T := T)) :
    ∃ (r : P.Φ s → ℂ)
      (_ : ∀ τ, ‖ιₚ (r τ)‖ =
        (P.d : ℝ) ^ (-((ERH.AuxPrimeMarked.numer P s τ : ℝ) / ERH.AuxPrimeMarked.denom P s))),
      Nonempty (IntegralMarkedDisk P.d (fun z : P.Φ s × Unit → ℂ ↦
        (G.chart.integralChartPoint (p := P.d) (fun q ↦ (r q.1 * T.s_upper q.1) * z q)).left)) := by
  obtain ⟨r, hr, ⟨D⟩⟩ :=
    ERH.DivisibilityAssembly.hasSplitWildOriginDisk_of_integralMarkedTangents (p := P.d) T G hinteg
  refine ⟨r, fun τ ↦ ?_, ⟨D⟩⟩
  rw [hr τ, ← (P.exists_splitWildExitScale s P.d τ).choose_spec, norm_splitWildExitScale_at_d P s τ]

/-- **All-Order Integrality of `R.model.X` at the Exact `AuxPrimeMarked` Radii (`p = P.d`):**
from ONLY 1st-order tangent integrality of `R.model.X` at `p = P.d` (ZERO global
`HasIntegralMarkedTangents`, ZERO `N₀`, ZERO `HasProjEmbedding`!), proves `WildThetaDisc.IntegralCoeffs`
of `R.model.X` rescaled by any `r : P.Φ s → ℂ` of exact `AuxPrimeMarked` norms! -/
theorem JointStageRealization.integralCoeffs_X_auxPrimeRadii
    {P : Parameters k} {s : ℕ} [PadicPlace P.d]
    (R : ERH.JointStageRealization P s)
    (htan : ∀ j τ : P.Φ s,
      ‖ιₚ (R.model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) (R.model.X j)))‖ ≤ 1)
    {r : P.Φ s → ℂ}
    (hr : ∀ τ, ‖ιₚ (r τ)‖ =
      (P.d : ℝ) ^ (-((ERH.AuxPrimeMarked.numer P s τ : ℝ) / ERH.AuxPrimeMarked.denom P s)))
    (j : P.Φ s) :
    WildThetaDisc.IntegralCoeffs
      (((R.model.X j).map (ιₚ.comp R.model.K.val.toRingHom)).rescale (fun τ ↦ ιₚ (r τ))) := by
  have hint := R.integralCoeffs_X_exitScale_of_firstOrder_tangent_int (p := P.d) htan j
  intro d
  have h1 := hint d
  simp only [MvPowerSeries.coeff_rescale] at h1 ⊢
  have hnorm_eq : ∀ τ : P.Φ s, ‖ιₚ (r τ)‖ = ‖(P.exists_splitWildExitScale s P.d τ).choose‖ :=
    fun τ ↦ (hr τ).trans (norm_splitWildExitScale_at_d P s τ).symm
  have hprod_norm :
      ‖d.prod (fun τ n ↦ (ιₚ (r τ)) ^ n)‖ =
        ‖d.prod (fun τ n ↦ (P.exists_splitWildExitScale s P.d τ).choose ^ n)‖ := by
    simp only [Finsupp.prod, norm_prod]
    exact Finset.prod_congr rfl fun τ _ ↦ by rw [norm_pow, norm_pow, hnorm_eq τ]
  rw [norm_mul, hprod_norm, ← norm_mul]
  exact h1

/-- **Complete Origin-Disk + `ReadsTaylor` Package for `HasCanonicalAuxBasis` on `ERH.JointStageRealization`
(ZERO `N₀`, ZERO `IsProjEmbedding`!):**
given ANY `R : ERH.JointStageRealization P s` with `hinteg : R.modelStage.HasIntegralMarkedTangents`,
constructs ALL SEVEN origin-disk / Taylor-reading inputs `(r, hr, D, i, hi, B, hB)` of
`SignedCharts.HasCanonicalAuxBasis` (`AuxPrimeCanonicalBlocks.lean:825–831`) and
`PrincipalThetaModel.hasCanonicalAuxBasis_of_formalGroup` (`:3269–3285`) on `R.modelStage`, with:
- exact `AuxPrimeMarked` radii `hr`,
- `hi : LandsIn (D.point ≫ chartProjection.left) (R.modelStage.principal.line.opens i)`,
- `hB : ReadsTaylor (B.rescale (fun q ↦ r q.1)) (fun z ↦ R.modelStage.chart.basis (fun q ↦ (r q.1 * R.model.s_upper q.1) * z q) i)`,
- AND normalized series `(MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ = R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)` verbatim! -/
theorem JointStageRealization.exists_auxPrimeOriginDisk_and_readsTaylor
    {P : Parameters k} {s : ℕ} [PadicPlace P.d]
    (R : ERH.JointStageRealization P s)
    (hinteg : R.modelStage.HasIntegralMarkedTangents (T := R.model)) :
    let G := R.modelStage
    let Ch := G.chart
    ∃ (r : P.Φ s → ℂ)
      (B : MvPowerSeries (P.Φ s × Unit) ℂ)
      (D : IntegralMarkedDisk P.d (fun z : P.Φ s × Unit → ℂ ↦
        (Ch.integralChartPoint (p := P.d) (fun q ↦ (r q.1 * R.model.s_upper q.1) * z q)).left))
      (i : G.principal.chart),
      (∀ τ, ‖ιₚ (r τ)‖ =
        (P.d : ℝ) ^ (-((ERH.AuxPrimeMarked.numer P s τ : ℝ) / ERH.AuxPrimeMarked.denom P s))) ∧
      LandsIn (D.point ≫ (chartProjection (σ := R.model.K.val.toRingHom)
          (M := G.principal.model G.parallelogram) (p := P.d)).left)
        (G.principal.line.opens i) ∧
      ReadsTaylor (B.rescale (fun q ↦ r q.1))
        (fun z ↦ Ch.basis (fun q ↦ (r q.1 * R.model.s_upper q.1) * z q) i) ∧
      (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ =
        R.model.U.map (ιₚ.comp R.model.K.val.toRingHom) := by
  intro G Ch
  obtain ⟨r, hr, ⟨D⟩⟩ :=
    MarkedPrincipalCMStage.exists_auxPrimeOriginDisk_of_integralMarkedTangents R.model G hinteg
  obtain ⟨i, hi_zero, hi_cx, hU_reads⟩ := R.exists_integralOriginFrame_modelStage
  -- Show `D.point ≫ chartProjection.left` lands in `G.principal.line.opens i`.
  have hi_D : LandsIn (D.point ≫ (chartProjection (σ := R.model.K.val.toRingHom)
      (M := G.principal.model G.parallelogram) (p := P.d)).left) (G.principal.line.opens i) := by
    let _ : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
    let A := (Over.pullback (integralBase R.model.K.val.toRingHom P.d)).obj G.principal.group
    let p_proj : A.left ⟶ G.principal.group.left :=
      (chartProjection (σ := R.model.K.val.toRingHom)
        (M := G.principal.model G.parallelogram) (p := P.d)).left
    have h0_arg : (fun q : P.Φ s × Unit ↦ (r q.1 * R.model.s_upper q.1) * (0 : P.Φ s × Unit → ℂ) q) = 0 := by
      ext q; simp
    have h_center_A :
        ValuativeArc.genericPt ≫ (specMap (constantCoeff (σ := P.Φ s × Unit) (R := embValRing (p := P.d))) ≫ D.point) =
          (Ch.integralChartPoint (p := P.d) 0).left := by
      have hcomp : ValuativeArc.genericPt ≫ specMap (constantCoeff (σ := P.Φ s × Unit) (R := embValRing (p := P.d))) =
          specMap (embValRing.subtype.comp (constantCoeff (σ := P.Φ s × Unit))) := by
        change Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp]; rfl
      rw [← Category.assoc, hcomp, D.center, h0_arg]
    have h_base : (specMap (constantCoeff (σ := P.Φ s × Unit) (R := embValRing (p := P.d))) ≫ D.point) ≫ A.hom =
        𝟙 (Spec (CommRingCat.of (embValRing (p := P.d)))) := by
      let f_base := (specMap (constantCoeff (σ := P.Φ s × Unit) (R := embValRing (p := P.d))) ≫ D.point) ≫ A.hom
      have h_gen : ValuativeArc.genericPt ≫ f_base = ValuativeArc.genericPt := by
        change ValuativeArc.genericPt ≫ ((specMap (constantCoeff (σ := P.Φ s × Unit)
            (R := embValRing (p := P.d))) ≫ D.point) ≫ A.hom) = _
        rw [← Category.assoc (ValuativeArc.genericPt)
            (specMap (constantCoeff (σ := P.Φ s × Unit) (R := embValRing (p := P.d))) ≫ D.point) A.hom,
          h_center_A]
        exact Limits.pullback.lift_snd _ _ _
      change f_base = _
      rw [← Scheme.Spec.map_preimage f_base,
        show 𝟙 (Spec (CommRingCat.of (embValRing (p := P.d)))) =
          Scheme.Spec.map (𝟙 (Opposite.op (CommRingCat.of (embValRing (p := P.d))))) from
          (Scheme.Spec.map_id _).symm]
      congr 1
      apply Quiver.Hom.unop_inj
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      apply Subtype.ext
      have h1 := congrArg (fun g : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of (embValRing (p := P.d))) ↦
        (Scheme.Spec.preimage g).unop.hom a) h_gen
      have hL : (Scheme.Spec.preimage (ValuativeArc.genericPt ≫ f_base)).unop.hom a =
          ((Scheme.Spec.preimage f_base).unop.hom a : ℂ) := by
        have hcomp : ValuativeArc.genericPt ≫ f_base =
            Scheme.Spec.map ((CommRingCat.ofHom (embValRing (p := P.d)).subtype).op ≫
              Scheme.Spec.preimage f_base) := by
          rw [Scheme.Spec.map_comp, Scheme.Spec.map_preimage]; rfl
        rw [hcomp, Scheme.Spec.preimage_map]; rfl
      have hR : (Scheme.Spec.preimage (ValuativeArc.genericPt (O := embValRing (p := P.d)))).unop.hom a = (a : ℂ) := by
        change (Scheme.Spec.preimage (Scheme.Spec.map (CommRingCat.ofHom (embValRing (p := P.d)).subtype).op)).unop.hom a = _
        rw [Scheme.Spec.preimage_map]; rfl
      rw [hL, hR] at h1
      exact h1
    let x₀ : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := P.d))))) ⟶ A :=
      Over.homMk (specMap (constantCoeff (σ := P.Φ s × Unit) (R := embValRing (p := P.d))) ≫ D.point)
        (h_base.trans (Category.comp_id _).symm)
    have h0_c : (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := P.d))))) ⟶ A).left ≫ p_proj =
        integralBase R.model.K.val.toRingHom P.d ≫
          (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶ G.principal.group).left := by
      let cart := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (integralBase R.model.K.val.toRingHom P.d)
        (A := G.principal.group)
      have h1 : (Over.map (integralBase R.model.K.val.toRingHom P.d)).map (0 : 𝟙_ _ ⟶ A) ≫
          (Over.mapPullbackAdj (integralBase R.model.K.val.toRingHom P.d)).counit.app G.principal.group =
          (0 : (Over.map (integralBase R.model.K.val.toRingHom P.d)).obj (Over.mk (𝟙 _)) ⟶ G.principal.group) :=
        cart.linear (U := Over.mk (𝟙 _)) |>.map_zero
      have h2 : (Over.homMk (integralBase R.model.K.val.toRingHom P.d) (by simp) :
          (Over.map (integralBase R.model.K.val.toRingHom P.d)).obj (Over.mk (𝟙 _)) ⟶ Over.mk (𝟙 _)) ≫
          (0 : Over.mk (𝟙 _) ⟶ G.principal.group) = 0 := AddMonObj.comp_zero _
      exact congrArg CommaMorphism.left (h1.trans h2.symm)
    have h0_pt : ValuativeArc.genericPt ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := P.d))))) ⟶ A).left =
        (Ch.integralChartPoint (p := P.d) 0).left := by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc]
        have hpt0 : Ch.point 0 = complexBase R.model.K.val.toRingHom ≫
            (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶ G.principal.group).left := by
          let q : Over.mk (complexBase R.model.K.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
            Over.homMk (complexBase R.model.K.val.toRingHom)
          change (Ch.expMap 0).left = (q ≫ (0 : Over.mk (𝟙 _) ⟶ G.principal.group)).left
          rw [map_zero, AddMonObj.comp_zero]; rfl
        have hcx_fac : ValuativeArc.genericPt ≫ integralBase R.model.K.val.toRingHom P.d =
            complexBase R.model.K.val.toRingHom := by
          change Spec.map _ ≫ Spec.map _ = Spec.map _
          rw [← Spec.map_comp]; rfl
        rw [show Limits.pullback.fst G.principal.group.hom (integralBase R.model.K.val.toRingHom P.d) = p_proj from rfl,
          h0_c, ← Category.assoc, hcx_fac, ← hpt0]
        exact (Limits.pullback.lift_fst _ _ _).symm
      · rw [Category.assoc]
        have hw : (0 : 𝟙_ _ ⟶ A).left ≫ Limits.pullback.snd G.principal.group.hom (integralBase R.model.K.val.toRingHom P.d) =
            𝟙 _ := Over.w (0 : 𝟙_ _ ⟶ A)
        rw [hw]
        change ValuativeArc.genericPt ≫ 𝟙 _ = _
        rw [Category.comp_id]
        exact (Limits.pullback.lift_snd _ _ _).symm
    have hx₀_eq : x₀ = 0 := bijective_restrict_genericPt.1 (by
      ext
      exact h_center_A.trans h0_pt.symm)
    have h0_D : specMap (constantCoeff (σ := P.Φ s × Unit) (R := embValRing (p := P.d))) ≫ (D.point ≫ p_proj) =
        integralBase R.model.K.val.toRingHom P.d ≫
          (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶ G.principal.group).left := by
      refine (Category.assoc _ _ _).symm.trans ?_
      change x₀.left ≫ p_proj = _
      rw [hx₀_eq]
      exact h0_c
    exact New.MarkedFrame.landsIn_of_constantCoeff (h0_D.symm ▸ hi_zero.comp _)
  -- Construct `B` from `R.model.U` scaled by `c₀ := Ch.basis 0 i ≠ 0`.
  let c₀ : ℂ := Ch.basis 0 i
  have hc₀ : c₀ ≠ 0 := Ch.nonzero 0 i hi_cx
  let U_prod : MvPowerSeries (P.Φ s × Unit) ℂ :=
    MvPowerSeries.rename (Equiv.prodPUnit (P.Φ s)).symm (R.model.U.map R.model.K.val.toRingHom)
  let B : MvPowerSeries (P.Φ s × Unit) ℂ := MvPowerSeries.C c₀ * U_prod
  have hU_const : constantCoeff (R.model.U.map R.model.K.val.toRingHom) = 1 := by
    have h0 := congrArg (PowerSeries.coeff 0) (hU_reads 0)
    rw [New.coeff_taylorAtZero, Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero] at h0
    have harg0 : (fun y : P.Φ s × Unit ↦ R.model.s_upper y.1 * ((0 : ℂ) * (0 : P.Φ s → ℂ) y.1)) = 0 := by
      ext y; simp
    rw [harg0, div_self hc₀] at h0
    have hL : PowerSeries.coeff 0 (rename (fun _ : P.Φ s ↦ ()) (rescale (0 : P.Φ s → ℂ)
        (R.model.U.map R.model.K.val.toRingHom))) =
        constantCoeff (R.model.U.map R.model.K.val.toRingHom) := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      change constantCoeff (rename (fun _ : P.Φ s ↦ ()) (rescale (0 : P.Φ s → ℂ)
        (R.model.U.map R.model.K.val.toRingHom))) = _
      rw [MvPowerSeries.constantCoeff_rename, ← MvPowerSeries.coeff_zero_eq_constantCoeff,
        MvPowerSeries.coeff_rescale]
      simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
    exact hL.symm.trans h0
  have hB_const : constantCoeff B = c₀ := by
    change constantCoeff (MvPowerSeries.C c₀ * U_prod) = c₀
    rw [map_mul, MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_rename, hU_const, mul_one]
  have hB_reads : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ Ch.basis (fun q ↦ (r q.1 * R.model.s_upper q.1) * z q) i) := by
    intro v
    have h_an : AnalyticAt ℂ
        (fun z : ℂ ↦ Ch.basis (fun q ↦ (r q.1 * R.model.s_upper q.1) * (z • v) q) i) 0 := by
      let L_lin : ℂ →L[ℂ] (P.Φ s × Unit → ℂ) :=
        (ContinuousLinearMap.id ℂ ℂ).smulRight (fun q ↦ (r q.1 * R.model.s_upper q.1) * v q)
      have hcomp : (fun z : ℂ ↦ Ch.basis (fun q ↦ (r q.1 * R.model.s_upper q.1) * (z • v) q) i) =
          (fun w ↦ Ch.basis w i) ∘ L_lin := by
        funext z; congr 1; ext q; simp [L_lin]; ring
      rw [hcomp]
      have hL0 : L_lin 0 = 0 := map_zero L_lin
      exact (hL0 ▸ Ch.analytic 0 i hi_cx).comp (L_lin.analyticAt 0)
    refine ⟨h_an, ?_⟩
    have h_eq := hU_reads (fun τ ↦ r τ * v (τ, ()))
    have h_fn :
        (fun z : ℂ ↦ Ch.basis (fun q ↦ (r q.1 * R.model.s_upper q.1) * (z • v) q) i) =
        (fun z : ℂ ↦ c₀ * (Ch.basis (fun y ↦ R.model.s_upper y.1 * (z * (r y.1 * v (y.1, ())))) i / c₀)) := by
      funext z
      rw [mul_div_cancel₀ _ hc₀]
      congr 1; ext ⟨τ, ⟨⟩⟩; simp; ring
    have h_div_an : AnalyticAt ℂ
        (fun z : ℂ ↦ Ch.basis (fun y ↦ R.model.s_upper y.1 * (z * (r y.1 * v (y.1, ())))) i / c₀) 0 := by
      have h_eq' : (fun z : ℂ ↦ Ch.basis (fun y ↦ R.model.s_upper y.1 * (z * (r y.1 * v (y.1, ())))) i / c₀) =
          fun z : ℂ ↦ Ch.basis (fun q ↦ (r q.1 * R.model.s_upper q.1) * (z • v) q) i / c₀ := by
        funext z; congr 2; ext ⟨τ, ⟨⟩⟩; simp; ring
      rw [h_eq']
      exact h_an.div analyticAt_const hc₀
    rw [h_fn, taylorAtZero_mul analyticAt_const h_div_an, taylorAtZero_const, ← h_eq]
    change rename (fun _ : P.Φ s × Unit ↦ ())
        (rescale v ((MvPowerSeries.C c₀ * U_prod).rescale (fun q : P.Φ s × Unit ↦ r q.1))) =
      MvPowerSeries.C c₀ * rename (fun _ : P.Φ s ↦ ())
        (rescale (fun τ ↦ r τ * v (τ, ())) (R.model.U.map R.model.K.val.toRingHom))
    have hresC (w : P.Φ s × Unit → ℂ) : rescale w (MvPowerSeries.C c₀) = MvPowerSeries.C c₀ := by
      rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_C]
    rw [map_mul, hresC, map_mul, hresC, map_mul, MvPowerSeries.rename_C]
    congr 1
    rw [MvPowerSeries.rescale_rescale]
    change rename (fun _ : P.Φ s × Unit ↦ ())
        (rescale (fun q : P.Φ s × Unit ↦ r q.1 * v q)
          (rename (Equiv.prodPUnit (P.Φ s)).symm (R.model.U.map R.model.K.val.toRingHom))) =
      rename (fun _ : P.Φ s ↦ ())
        (rescale (fun τ : P.Φ s ↦ r τ * v (τ, ())) (R.model.U.map R.model.K.val.toRingHom))
    have h_ren_res :
        rescale (fun q : P.Φ s × Unit ↦ r q.1 * v q)
          (rename (Equiv.prodPUnit (P.Φ s)).symm (R.model.U.map R.model.K.val.toRingHom)) =
        rename (Equiv.prodPUnit (P.Φ s)).symm
          (rescale (fun τ : P.Φ s ↦ r τ * v (τ, ())) (R.model.U.map R.model.K.val.toRingHom)) := by
      refine MvPowerSeries.ext fun d ↦ ?_
      rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rename, MvPowerSeries.coeff_rename,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [MvPowerSeries.coeff_rescale]
      have hd : Finsupp.mapDomain (Equiv.prodPUnit (P.Φ s)).symm x = d :=
        (Set.Finite.mem_toFinset _).1 hx
      have hprod : d.prod (fun q e ↦ (r q.1 * v q) ^ e) = x.prod (fun τ e ↦ (r τ * v (τ, ())) ^ e) := by
        rw [← hd, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        rfl
      rw [hprod]
    rw [h_ren_res, MvPowerSeries.rename_rename]
  have hB_norm : (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ =
      R.model.U.map (ιₚ.comp R.model.K.val.toRingHom) := by
    rw [hB_const]
    have hsmul : c₀⁻¹ • B = U_prod := by
      dsimp only [B]
      rw [MvPowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₀, map_one, one_mul]
    rw [hsmul]
    have hren : MvPowerSeries.rename Prod.fst U_prod = R.model.U.map R.model.K.val.toRingHom := by
      dsimp only [U_prod]
      ext d
      rw [MvPowerSeries.rename_rename, MvPowerSeries.coeff_rename]
      let g : P.Φ s → P.Φ s := (Prod.fst : P.Φ s × Unit → P.Φ s) ∘ (Equiv.prodPUnit (P.Φ s)).symm
      have hg : g = id := by ext τ; rfl
      have hmap : ∀ x : P.Φ s →₀ ℕ, Finsupp.mapDomain g x = x := fun x ↦ by
        rw [hg, Finsupp.mapDomain_id]
      change (∑ x ∈ (Set.Finite.toFinset _), _) = _
      rw [Finset.sum_eq_single d]
      · intro b hb hbd
        exfalso; apply hbd
        have h1 : Finsupp.mapDomain g b = d := (Set.Finite.mem_toFinset _).1 hb
        rwa [hmap] at h1
      · intro hmem
        exfalso; apply hmem
        exact (Set.Finite.mem_toFinset _).2 (hmap d)
    rw [hren, MvPowerSeries.map_map]
  exact ⟨r, B, D, i, hr, hi_D, hB_reads, hB_norm⟩

end OriginDiskAndReadsTaylor

/-! ## §3. Unconditional `k = ℚ` Unramified-Block Emptiness -/

/-- For `k = ℚ`, every mark `τ : P.Φ s` lies over the unique ramified prime `(P.d)`, so the
unramified auxiliary-prime block `AuxPrimeMarked.UnramEmb P s` is unconditionally empty! -/
theorem isEmpty_unramEmb_rat (P : Parameters ℚ) (s : ℕ) [PadicPlace P.d] :
    IsEmpty (ERH.AuxPrimeMarked.UnramEmb P s) := by
  refine ⟨fun u ↦ ?_⟩
  have hlt : ‖ιₚ (u.val (P.rE s))‖ < 1 := by
    have hsq : u.val (P.rE s) ^ 2 = -(P.d : ℂ) := by
      rw [← map_pow]
      change u.val (algebraMap P.F (P.E s) P.rF ^ 2) = -(P.d : ℂ)
      rw [← map_pow, P.rF_sq, map_neg, map_neg]
      have hδ : (P.δ : ℚ) = (P.d : ℚ) := by
        simpa using congrArg ((↑) : 𝓞 ℚ → ℚ) P.δ_eq_d_rat
      rw [hδ]; simp
    have hnorm_sq : ‖(ιₚ (u.val (P.rE s)) : ℂ_[P.d])‖ ^ 2 = (P.d : ℝ)⁻¹ := by
      rw [← norm_pow, ← map_pow, hsq, map_neg, norm_neg, map_natCast]
      simpa [Padic.norm_p] using PadicComplex.norm_extends' P.d (P.d : ℚ_[P.d])
    have hlt1 : (P.d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast P.d_prime.one_lt)
    nlinarith [norm_nonneg (ιₚ (u.val (P.rE s)) : ℂ_[P.d])]
  have hnot : ¬‖ιₚ (u.val (P.rE s))‖ < 1 := by
    have hprop := u.property
    simpa [ERH.AuxPrimeMarked.UnramEmb] using hprop
  exact hnot hlt

/-! ## §4. Exact `𝓞 k` Coprime Idempotent Splitting `(P.d) = (P.δ) · c` & Integral Formal-Group Block Splitting -/

section BlockIdempotentSplitting

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Exact `𝓞 k` Ramified/Unramified Coprime Splitting at `p = P.d`:**
since `P.δ ∣ (P.d : 𝓞 k)` (`Ideal.absNorm (Ideal.span {P.δ}) = P.d`) and `P.d ∤ discr k`
(so `(P.δ)` has ramification index `1` over `P.d`), writing `(P.d : 𝓞 k) = P.δ * c` gives
`IsCoprime P.δ c` in `𝓞 k`. Hence for EVERY `N : ℕ`, there exist totally real integers
`e_ram, e_unram : 𝓞 k` with `e_ram + e_unram = 1` that approximate the orthogonal block
projectors onto `RamRow` (`‖ιₚ (Φ τ (P.rE s))‖ < 1`) and `UnramRow` (`¬‖ιₚ (Φ τ (P.rE s))‖ < 1`)
to `P.d ^ (-N)` precision! -/
theorem exists_blockIdempotent_at_d (P : Parameters k) (s : ℕ) [PadicPlace P.d] (N : ℕ) :
    ∃ e_ram e_unram : 𝓞 k,
      e_ram + e_unram = 1 ∧
      (∀ τ : P.Φ s, ‖ιₚ (Φ τ (P.rE s))‖ < 1 →
        ‖ιₚ (Φ τ (algebraMap k (P.E s) e_ram) - 1)‖ ≤ (P.d : ℝ)⁻¹ ^ N ∧
        ‖ιₚ (Φ τ (algebraMap k (P.E s) e_unram))‖ ≤ (P.d : ℝ)⁻¹ ^ N) ∧
      (∀ τ : P.Φ s, ¬‖ιₚ (Φ τ (P.rE s))‖ < 1 →
        ‖ιₚ (Φ τ (algebraMap k (P.E s) e_unram) - 1)‖ ≤ (P.d : ℝ)⁻¹ ^ N ∧
        ‖ιₚ (Φ τ (algebraMap k (P.E s) e_ram))‖ ≤ (P.d : ℝ)⁻¹ ^ N) := by
  have hδ_dvd : P.δ ∣ (P.d : 𝓞 k) :=
    Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {P.δ}))
  obtain ⟨c, hc⟩ := hδ_dvd
  have hmax : (Ideal.span ({P.δ} : Set (𝓞 k))).IsMaximal :=
    P.isPrime_span_δ.1.isMaximal P.isPrime_span_δ.2.1
  have hc_not_mem : c ∉ Ideal.span ({P.δ} : Set (𝓞 k)) := by
    intro hcmem
    have hd_sq : (P.d : 𝓞 k) ∈ Ideal.span ({P.δ} : Set (𝓞 k)) ^ 2 := by
      rw [hc, sq]
      exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hcmem
    have hnot_q1 : ¬P.d ∣ P.q₁ s := P.d_prime.coprime_iff_not_dvd.1 (P.coprime_q₁_d s).symm
    have hnot_discr : ¬(P.d : ℤ) ∣ NumberField.discr k :=
      ERH.not_dvd_discr_of_not_dvd_q₁ P hnot_q1
    let w₀ : FinPlace k := ⟨Ideal.span {P.δ}, P.isPrime_span_δ.1, P.isPrime_span_δ.2.1⟩
    have hd_mem : (P.d : 𝓞 k) ∈ w₀.asIdeal := Ideal.absNorm_mem (Ideal.span {P.δ})
    have hram1 : w₀.asIdeal.ramificationIdx ℤ = 1 :=
      ramificationIdx_eq_one_of_not_dvd_discr hnot_discr hd_mem
    have h_le2 : Ideal.span {(P.d : 𝓞 k)} ≤ w₀.asIdeal ^ 2 :=
      (Ideal.span_singleton_le_iff_mem _).2 hd_sq
    have h_dvd2 : w₀.asIdeal ^ 2 ∣ Ideal.span {(P.d : 𝓞 k)} := Ideal.dvd_iff_le.2 h_le2
    have hd_ne : Ideal.span {(P.d : 𝓞 k)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.2 P.d_prime.ne_zero
    have h_fin : FiniteMultiplicity w₀.asIdeal (Ideal.span {(P.d : 𝓞 k)}) :=
      FiniteMultiplicity.of_prime_left w₀.prime hd_ne
    have h_mul : 2 ≤ multiplicity w₀.asIdeal (Ideal.span {(P.d : 𝓞 k)}) :=
      h_fin.le_multiplicity_of_pow_dvd h_dvd2
    have h_eq_ram : multiplicity w₀.asIdeal (Ideal.span {(P.d : 𝓞 k)}) = w₀.asIdeal.ramificationIdx ℤ := by
      have h_map : (Ideal.span {(P.d : ℤ)}).map (algebraMap ℤ (𝓞 k)) = Ideal.span {(P.d : 𝓞 k)} := by
        rw [Ideal.map_span, Set.image_singleton, map_natCast]
      have h_under : w₀.asIdeal.under ℤ = Ideal.span {(P.d : ℤ)} := by
        have hle : Ideal.span {(P.d : ℤ)} ≤ w₀.asIdeal.under ℤ :=
          (Ideal.span_singleton_le_iff_mem _).2 (by simpa using hd_mem)
        exact (Ideal.IsMaximal.eq_of_le (PrincipalIdealRing.isMaximal_of_irreducible
          (Nat.prime_iff_prime_int.1 P.d_prime).irreducible)
          (Ideal.IsPrime.ne_top (Ideal.IsPrime.under ℤ w₀.asIdeal)) hle).symm
      have : w₀.asIdeal.LiesOver (Ideal.span {(P.d : ℤ)}) := ⟨h_under.symm⟩
      rw [← h_map]
      exact (Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(P.d : ℤ)}) w₀.asIdeal
        (h_map.symm ▸ hd_ne)).symm
    omega
  have hcop : IsCoprime P.δ c := by
    have htop : Ideal.span ({P.δ} : Set (𝓞 k)) ⊔ Ideal.span ({c} : Set (𝓞 k)) = ⊤ := by
      by_contra hne
      have heq := hmax.eq_of_le hne le_sup_left
      have hc_in : c ∈ Ideal.span ({P.δ} : Set (𝓞 k)) ⊔ Ideal.span ({c} : Set (𝓞 k)) :=
        Ideal.mem_sup_right (Ideal.subset_span rfl)
      exact hc_not_mem (heq.symm ▸ hc_in)
    have h1 : (1 : 𝓞 k) ∈ Ideal.span ({P.δ} : Set (𝓞 k)) ⊔ Ideal.span ({c} : Set (𝓞 k)) := by
      rw [htop]; trivial
    rw [Submodule.mem_sup] at h1
    obtain ⟨x, hx, y, hy, hxy⟩ := h1
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 hy
    exact ⟨a, b, by linear_combination hxy⟩
  obtain ⟨a, b, hab⟩ := hcop.pow (m := N) (n := N)
  refine ⟨b * c ^ N, a * P.δ ^ N, by linear_combination hab, fun τ hram ↦ ?_, fun τ hunram ↦ ?_⟩
  · have hδ_norm : ‖ιₚ (Φ τ (algebraMap k (P.E s) (P.δ : k)))‖ = (P.d : ℝ)⁻¹ := by
      rw [show Φ τ (algebraMap k (P.E s) (P.δ : k)) = (P.placeRow s τ).embedding (P.δ : k) from
        (RingHom.congr_fun (P.placeRow_embedding s τ) (P.δ : k)).symm]
      exact ERH.AuxPrimeRamified.norm_delta_eq_inv_d_of_ram P s hram
    have h_eu : ‖ιₚ (Φ τ (algebraMap k (P.E s) ((a * P.δ ^ N : 𝓞 k) : k)))‖ ≤ (P.d : ℝ)⁻¹ ^ N := by
      have hcast : (algebraMap k (P.E s) ((a * P.δ ^ N : 𝓞 k) : k)) =
          algebraMap k (P.E s) (a : k) * algebraMap k (P.E s) (P.δ : k) ^ N := by
        simp [map_mul, map_pow]
      rw [hcast, map_mul, map_pow, map_mul, map_pow, norm_mul, norm_pow, hδ_norm]
      have ha_le : ‖ιₚ (Φ τ (algebraMap k (P.E s) (a : k)))‖ ≤ 1 := by
        have h1 : algebraMap k (P.E s) (a : k) = ((algebraMap (𝓞 k) (𝓞 (P.E s)) a : 𝓞 (P.E s)) : P.E s) := rfl
        rw [h1]
        exact norm_ringOfIntegers_le (ιₚ.comp (Φ τ)) (algebraMap (𝓞 k) (𝓞 (P.E s)) a)
      exact mul_le_of_le_one_left (by positivity) ha_le
    refine ⟨?_, h_eu⟩
    have hsub : Φ τ (algebraMap k (P.E s) ((b * c ^ N : 𝓞 k) : k)) - 1 =
        -Φ τ (algebraMap k (P.E s) ((a * P.δ ^ N : 𝓞 k) : k)) := by
      have hsum : ((b * c ^ N : 𝓞 k) : k) + ((a * P.δ ^ N : 𝓞 k) : k) = 1 := by
        exact_mod_cast (show b * c ^ N + a * P.δ ^ N = 1 by linear_combination hab)
      have h1 := congrArg (fun z : k ↦ Φ τ (algebraMap k (P.E s) z)) hsum
      rw [map_add, map_add, map_one, map_one] at h1
      linear_combination h1
    rw [hsub, map_neg, norm_neg]
    exact h_eu
  · have hrE_norm : ‖ιₚ (Φ τ (P.rE s))‖ = 1 := by
      have hle : ‖ιₚ (Φ τ (P.rE s))‖ ≤ 1 := by
        rw [← P.coe_rEInt]
        exact norm_ringOfIntegers_le (ιₚ.comp (Φ τ)) (P.rEInt s)
      have hge : 1 ≤ ‖ιₚ (Φ τ (P.rE s))‖ := not_lt.1 hunram
      exact le_antisymm hle hge
    have hδ_norm : ‖ιₚ (Φ τ (algebraMap k (P.E s) (P.δ : k)))‖ = 1 := by
      have hsq : Φ τ (P.rE s) ^ 2 = -Φ τ (algebraMap k (P.E s) (P.δ : k)) := by
        rw [← map_pow]
        change Φ τ (algebraMap P.F (P.E s) P.rF ^ 2) = _
        rw [← map_pow, P.rF_sq, map_neg, map_neg]
        rfl
      have h1 := congrArg (fun z : ℂ ↦ ‖ιₚ z‖) hsq
      simp only [map_pow, norm_pow, hrE_norm, one_pow, map_neg, norm_neg] at h1
      exact h1.symm
    have hc_norm : ‖ιₚ (Φ τ (algebraMap k (P.E s) (c : k)))‖ = (P.d : ℝ)⁻¹ := by
      have hmul : Φ τ (algebraMap k (P.E s) (P.δ : k)) * Φ τ (algebraMap k (P.E s) (c : k)) = (P.d : ℂ) := by
        have h1 : ((P.δ : k) * (c : k)) = (P.d : k) := by exact_mod_cast hc.symm
        rw [← map_mul, ← map_mul, h1, map_natCast, map_natCast]
      have h2 := congrArg (fun z : ℂ ↦ ‖ιₚ z‖) hmul
      rw [map_mul, norm_mul, hδ_norm, one_mul, map_natCast, norm_p_eq_inv] at h2
      exact h2
    have h_er : ‖ιₚ (Φ τ (algebraMap k (P.E s) ((b * c ^ N : 𝓞 k) : k)))‖ ≤ (P.d : ℝ)⁻¹ ^ N := by
      have hcast : (algebraMap k (P.E s) ((b * c ^ N : 𝓞 k) : k)) =
          algebraMap k (P.E s) (b : k) * algebraMap k (P.E s) (c : k) ^ N := by
        simp [map_mul, map_pow]
      rw [hcast, map_mul, map_pow, map_mul, map_pow, norm_mul, norm_pow, hc_norm]
      have hb_le : ‖ιₚ (Φ τ (algebraMap k (P.E s) (b : k)))‖ ≤ 1 := by
        have h1 : algebraMap k (P.E s) (b : k) = ((algebraMap (𝓞 k) (𝓞 (P.E s)) b : 𝓞 (P.E s)) : P.E s) := rfl
        rw [h1]
        exact norm_ringOfIntegers_le (ιₚ.comp (Φ τ)) (algebraMap (𝓞 k) (𝓞 (P.E s)) b)
      exact mul_le_of_le_one_left (by positivity) hb_le
    refine ⟨?_, h_er⟩
    have hsub : Φ τ (algebraMap k (P.E s) ((a * P.δ ^ N : 𝓞 k) : k)) - 1 =
        -Φ τ (algebraMap k (P.E s) ((b * c ^ N : 𝓞 k) : k)) := by
      have hsum : ((b * c ^ N : 𝓞 k) : k) + ((a * P.δ ^ N : 𝓞 k) : k) = 1 := by
        exact_mod_cast (show b * c ^ N + a * P.δ ^ N = 1 by linear_combination hab)
      have h1 := congrArg (fun z : k ↦ Φ τ (algebraMap k (P.E s) z)) hsum
      rw [map_add, map_add, map_one, map_one] at h1
      linear_combination h1
    rw [hsub, map_neg, norm_neg]
    exact h_er

/-- **Exact `valRingCp P.d`-Integral Formal-Group Block Projectors at `p = P.d`:**
given ANY formal-group chart `Y : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d]` with formal inverse `Y_inv`
(`constantCoeff (Y j) = 0`, `constantCoeff (Y_inv j) = 0`, `(Y_inv j).subst Y = X j`) whose
`𝓞 (P.E s)`-CM action is `valRingCp P.d`-integral (`∀ b : 𝓞 (P.E s), ∃ E_b, rescale (ιₚ ∘ Φ · b) (Y j) = (seriesToCp (E_b j)).subst Y`),
the exact `ℂ_[P.d]`-analytic block projectors
`Π_ram j := (rescale χ_ram (Y j)).subst Y_inv` and `Π_unram j := (rescale χ_unram (Y j)).subst Y_inv`
have **all coefficients in `valRingCp P.d` (`‖coeff d ·‖ ≤ 1`)**, proved by passing `exists_blockIdempotent_at_d`
to the `P.d`-adic limit (`N → ∞`)! -/
theorem exists_integral_blockProjectors_at_d
    (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (Y Y_inv : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d])
    (hY0 : ∀ j, constantCoeff (Y j) = 0)
    (hYinv0 : ∀ j, constantCoeff (Y_inv j) = 0)
    (hY_inv_left : ∀ j, (Y j).subst Y_inv = MvPowerSeries.X j)
    (hCM : ∀ b : 𝓞 (P.E s),
      ∃ E_b : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d),
        (∀ j, constantCoeff (E_b j) = 0) ∧
        ∀ j, (Y j).rescale (fun τ ↦ ιₚ (Φ τ (b : P.E s))) = (seriesToCp (E_b j)).subst Y) :
    let χ_ram : P.Φ s → ℂ_[P.d] := fun τ ↦ if ‖ιₚ (Φ τ (P.rE s))‖ < 1 then 1 else 0
    let χ_unram : P.Φ s → ℂ_[P.d] := fun τ ↦ if ‖ιₚ (Φ τ (P.rE s))‖ < 1 then 0 else 1
    ∃ (P_ram P_unram : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d)),
      (∀ j, seriesToCp (P_ram j) = ((Y j).rescale χ_ram).subst Y_inv) ∧
      (∀ j, seriesToCp (P_unram j) = ((Y j).rescale χ_unram).subst Y_inv) ∧
      (∀ j, constantCoeff (P_ram j) = 0) ∧
      (∀ j, constantCoeff (P_unram j) = 0) := by
  intro χ_ram χ_unram
  have hY_hs : HasSubst Y := hasSubst_of_constantCoeff_zero hY0
  have hYinv_hs : HasSubst Y_inv := hasSubst_of_constantCoeff_zero hYinv0
  have h_inv_subst (F : MvPowerSeries (P.Φ s) ℂ_[P.d]) :
      (F.subst Y).subst Y_inv = F := by
    rw [MvPowerSeries.subst_comp_subst_apply hY_hs hYinv_hs,
      show (fun j ↦ (Y j).subst Y_inv) = MvPowerSeries.X from funext hY_inv_left,
      MvPowerSeries.subst_self, id_eq]
  -- Continuity of `λ ↦ coeff d (((Y j).rescale λ).subst Y_inv)` on `P.Φ s → ℂ_[P.d]`.
  have h_cont (j : P.Φ s) (d : P.Φ s →₀ ℕ) :
      Continuous (fun lam : P.Φ s → ℂ_[P.d] ↦ coeff d (((Y j).rescale lam).subst Y_inv)) := by
    have h_eq : (fun lam : P.Φ s → ℂ_[P.d] ↦ coeff d (((Y j).rescale lam).subst Y_inv)) =
        fun lam ↦ ∑ a ∈ (Finset.Iic d.degree).biUnion (fun n ↦ (Finset.univ : Finset (P.Φ s)).finsuppAntidiag n),
          (a.prod (fun τ e ↦ lam τ ^ e)) * coeff a (Y j) * coeff d (a.prod fun i e ↦ Y_inv i ^ e) := by
      funext lam
      rw [MvPowerSeries.coeff_subst hYinv_hs]
      rw [finsum_eq_sum_of_support_subset _ (s := (Finset.Iic d.degree).biUnion
          (fun n ↦ (Finset.univ : Finset (P.Φ s)).finsuppAntidiag n))]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [MvPowerSeries.coeff_rescale]
        ring
      · intro a ha
        simp only [Function.mem_support, ne_eq, smul_eq_mul, mul_eq_zero, not_or] at ha
        have hdeg : a.degree ≤ d.degree := by
          by_contra hgt
          push Not at hgt
          apply ha.2
          have hzero : coeff d (a.prod fun i e ↦ Y_inv i ^ e) = 0 := by
            have hle : a.degree ≤ d.degree → False := not_le.2 hgt
            -- Every factor `Y_inv i` has `constantCoeff = 0`, so `a.prod (Y_inv i ^ e)` vanishes below degree `a.degree`.
            have hprod_van : ∀ (S : Finset (P.Φ s)) (f : P.Φ s → ℕ) (m : P.Φ s →₀ ℕ),
                m.degree < ∑ i ∈ S, f i → coeff m (∏ i ∈ S, Y_inv i ^ f i) = 0 := by
              intro S
              induction S using Finset.induction_on with
              | empty => intro _ m hm; simp at hm
              | @insert x S hx ih =>
                intro f m hm
                rw [Finset.prod_insert hx, MvPowerSeries.coeff_mul]
                refine Finset.sum_eq_zero fun pq hpq ↦ ?_
                have hpq_eq : pq.1 + pq.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hpq
                have hsum_deg : pq.1.degree + pq.2.degree = m.degree := by
                  rw [← hpq_eq, map_add]
                rw [Finset.sum_insert hx] at hm
                by_cases h1 : pq.1.degree < f x
                · have hpow_van : ∀ (r : ℕ) (u : P.Φ s →₀ ℕ), u.degree < r → coeff u (Y_inv x ^ r) = 0 := by
                    intro r
                    induction r with
                    | zero => intro u hu; omega
                    | succ r ihr =>
                      intro u hu
                      rw [pow_succ, MvPowerSeries.coeff_mul]
                      refine Finset.sum_eq_zero fun ab hab ↦ ?_
                      have hab_eq : ab.1 + ab.2 = u := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
                      have hdeg_ab : ab.1.degree + ab.2.degree = u.degree := by
                        rw [← hab_eq, map_add]
                      by_cases ha1 : ab.1.degree < r
                      · rw [ihr ab.1 ha1, zero_mul]
                      · have hb0 : ab.2.degree = 0 := by omega
                        have hb_zero : ab.2 = 0 := (Finsupp.degree_eq_zero_iff ab.2).1 hb0
                        rw [hb_zero, MvPowerSeries.coeff_zero_eq_constantCoeff, hYinv0 x, mul_zero]
                  rw [hpow_van (f x) pq.1 h1, zero_mul]
                · rw [ih f pq.2 (by omega), mul_zero]
            exact hprod_van a.support a d hgt
          exact hzero
        exact Finset.mem_biUnion.2 ⟨a.degree, Finset.mem_Iic.2 hdeg,
          Finset.mem_finsuppAntidiag.2
            ⟨(Finset.sum_subset (Finset.subset_univ a.support)
                (fun _ _ h ↦ Finsupp.notMem_support_iff.1 h)).symm, Finset.subset_univ _⟩⟩
    rw [h_eq]
    have hprod_cont (a : P.Φ s →₀ ℕ) :
        Continuous (fun lam : P.Φ s → ℂ_[P.d] ↦ a.prod (fun τ e ↦ lam τ ^ e)) := by
      change Continuous (fun lam : P.Φ s → ℂ_[P.d] ↦ ∏ τ ∈ a.support, lam τ ^ a τ)
      fun_prop
    fun_prop
  -- Bound coefficients of `Π_ram` and `Π_unram` by `1` using `exists_blockIdempotent_at_d`.
  have h_le_one (isRam : Bool) (j : P.Φ s) (d : P.Φ s →₀ ℕ) :
      ‖coeff d (((Y j).rescale (if isRam then χ_ram else χ_unram)).subst Y_inv)‖ ≤ 1 := by
    let target : P.Φ s → ℂ_[P.d] := if isRam then χ_ram else χ_unram
    let seq : ℕ → (P.Φ s → ℂ_[P.d]) := fun N τ ↦
      let e := if isRam then (exists_blockIdempotent_at_d P s N).choose
        else (exists_blockIdempotent_at_d P s N).choose_spec.choose
      ιₚ (Φ τ (algebraMap k (P.E s) (e : k)))
    have h_tend : Filter.Tendsto seq Filter.atTop (nhds target) := by
      rw [tendsto_pi_nhds]
      intro τ
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hd1 : (P.d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast P.d_prime.one_lt)
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hd1) ε hε
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hspec := (exists_blockIdempotent_at_d P s N).choose_spec.choose_spec
      have hdist : dist (seq N τ) (target τ) ≤ (P.d : ℝ)⁻¹ ^ N := by
        rw [dist_eq_norm]
        cases isRam
        · simp only [Bool.false_eq_true, ↓reduceIte, seq, target, χ_unram]
          by_cases hram : ‖ιₚ (Φ τ (P.rE s))‖ < 1
          · simp only [hram, ↓reduceIte, sub_zero]
            exact (hspec.2.1 τ hram).2
          · simp only [hram, ↓reduceIte]
            simpa only [map_sub, map_one] using (hspec.2.2 τ hram).1
        · simp only [↓reduceIte, seq, target, χ_ram]
          by_cases hram : ‖ιₚ (Φ τ (P.rE s))‖ < 1
          · simp only [hram, ↓reduceIte]
            simpa only [map_sub, map_one] using (hspec.2.1 τ hram).1
          · simp only [hram, ↓reduceIte, sub_zero]
            exact (hspec.2.2 τ hram).2
      have hlt : (P.d : ℝ)⁻¹ ^ N < ε := by
        have h1 := hN₀ N hN
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
        exact h1
      exact hdist.trans_lt hlt
    have h_norm_tend : Filter.Tendsto
        (fun N ↦ ‖coeff d (((Y j).rescale (seq N)).subst Y_inv)‖) Filter.atTop
        (nhds ‖coeff d (((Y j).rescale target).subst Y_inv)‖) :=
      ((h_cont j d).norm.continuousAt.tendsto).comp h_tend
    refine le_of_tendsto h_norm_tend (Filter.Eventually.of_forall fun N ↦ ?_)
    let e_int : 𝓞 k := if isRam then (exists_blockIdempotent_at_d P s N).choose
      else (exists_blockIdempotent_at_d P s N).choose_spec.choose
    let b_N : 𝓞 (P.E s) := algebraMap (𝓞 k) (𝓞 (P.E s)) e_int
    obtain ⟨E_b, -, hE_b⟩ := hCM b_N
    have h_seq_eq : seq N = fun τ ↦ ιₚ (Φ τ (b_N : P.E s)) := by
      ext τ; rfl
    rw [h_seq_eq, hE_b j, h_inv_subst (seriesToCp (E_b j)), coeff_map]
    exact (coeff d (E_b j)).property
  let P_ram : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d) :=
    fun j d ↦ ⟨coeff d (((Y j).rescale χ_ram).subst Y_inv), h_le_one true j d⟩
  let P_unram : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d) :=
    fun j d ↦ ⟨coeff d (((Y j).rescale χ_unram).subst Y_inv), h_le_one false j d⟩
  have hram_eq (j : P.Φ s) : seriesToCp (P_ram j) = ((Y j).rescale χ_ram).subst Y_inv := by
    ext d; rfl
  have hunram_eq (j : P.Φ s) : seriesToCp (P_unram j) = ((Y j).rescale χ_unram).subst Y_inv := by
    ext d; rfl
  refine ⟨P_ram, P_unram, hram_eq, hunram_eq, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
    apply Subtype.ext
    change coeff (0 : P.Φ s →₀ ℕ) (((Y j).rescale χ_ram).subst Y_inv) = 0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.constantCoeff_subst hYinv_hs,
      finsum_eq_single _ 0]
    · simp [MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_rescale, hY0 j]
    · intro a ha
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
        by_contra! hall; apply ha; ext i; exact hall i
      simp only [smul_eq_mul, mul_eq_zero, Finsupp.prod, map_prod, map_pow]
      exact Or.inr (Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi)
        (by rw [hYinv0 i, zero_pow hi]))
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
    apply Subtype.ext
    change coeff (0 : P.Φ s →₀ ℕ) (((Y j).rescale χ_unram).subst Y_inv) = 0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.constantCoeff_subst hYinv_hs,
      finsum_eq_single _ 0]
    · simp [MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_rescale, hY0 j]
    · intro a ha
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
        by_contra! hall; apply ha; ext i; exact hall i
      simp only [smul_eq_mul, mul_eq_zero, Finsupp.prod, map_prod, map_pow]
      exact Or.inr (Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi)
        (by rw [hYinv0 i, zero_pow hi]))

/-- **Exact `valRingCp P.d`-Integral Formal-Group Block Splitting `A_hat ≅ A_hat_ram × A_hat_unram` at `p = P.d`:**
given ANY strict formal-group chart `Y : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d]` (`constantCoeff = 0`,
linear part `= X`) whose `𝓞 (P.E s)`-CM action is `valRingCp P.d`-integral (`hCM`), constructs a
strict `valRingCp P.d`-integral coordinate change `W, W_inv : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d)`
(`constantCoeff = 0`, linear part `= X`, `(W j).subst W_inv = X j`, `(W_inv j).subst W = X j`)
such that the decoupled chart `Z j := (seriesToCp (W j)).subst Y` satisfies:
1. `Z j = (Y j).rescale χ_ram` for `j ∈ RamRow` (`‖ιₚ (Φ j (P.rE s))‖ < 1`), depending ONLY on `RamRow` variables;
2. `Z j = (Y j).rescale χ_unram` for `j ∈ UnramRow` (`¬‖ιₚ (Φ j (P.rE s))‖ < 1`), depending ONLY on `UnramRow` variables;
3. For EVERY `b : 𝓞 (P.E s)`, the conjugated `valRingCp P.d`-integral CM endomorphism `E_Z b` on `Z`
   (`(Z j).rescale (ιₚ ∘ Φ · b) = (seriesToCp (E_Z b j)).subst Z`) is **EXACTLY BLOCK-DIAGONAL**:
   its `RamRow` components vanish on any monomial involving an `UnramRow` variable, and its
   `UnramRow` components vanish on any monomial involving a `RamRow` variable! -/
theorem exists_blockDecoupled_formalChart_at_d
    (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (Y : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d])
    (hY1 : ∀ j (d : P.Φ s →₀ ℕ), d.degree ≤ 1 → coeff d (Y j) = coeff d (MvPowerSeries.X j : MvPowerSeries (P.Φ s) ℂ_[P.d]))
    (hCM : ∀ b : 𝓞 (P.E s),
      ∃ E_b : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d),
        (∀ j, constantCoeff (E_b j) = 0) ∧
        ∀ j, (Y j).rescale (fun τ ↦ ιₚ (Φ τ (b : P.E s))) = (seriesToCp (E_b j)).subst Y) :
    let χ_ram : P.Φ s → ℂ_[P.d] := fun τ ↦ if ‖ιₚ (Φ τ (P.rE s))‖ < 1 then 1 else 0
    let χ_unram : P.Φ s → ℂ_[P.d] := fun τ ↦ if ‖ιₚ (Φ τ (P.rE s))‖ < 1 then 0 else 1
    ∃ (W W_inv : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d)),
      (∀ j, constantCoeff (W j) = 0) ∧
      (∀ j (d : P.Φ s →₀ ℕ), d.degree ≤ 1 → coeff d (W j) = coeff d (MvPowerSeries.X j : MvPowerSeries (P.Φ s) (valRingCp P.d))) ∧
      (∀ j, constantCoeff (W_inv j) = 0) ∧
      (∀ j, (W j).subst W_inv = MvPowerSeries.X j) ∧
      (∀ j, (W_inv j).subst W = MvPowerSeries.X j) ∧
      let Z : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d] := fun j ↦ (seriesToCp (W j)).subst Y
      (∀ j, Z j = (Y j).rescale (if ‖ιₚ (Φ j (P.rE s))‖ < 1 then χ_ram else χ_unram)) ∧
      (∀ b : 𝓞 (P.E s),
        ∃ E_Z : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d),
          (∀ j, constantCoeff (E_Z j) = 0) ∧
          (∀ j, (Z j).rescale (fun τ ↦ ιₚ (Φ τ (b : P.E s))) = (seriesToCp (E_Z j)).subst Z) ∧
          (∀ j (d : P.Φ s →₀ ℕ),
            (∃ τ ∈ d.support, decide (‖ιₚ (Φ τ (P.rE s))‖ < 1) ≠ decide (‖ιₚ (Φ j (P.rE s))‖ < 1)) →
              coeff d (E_Z j) = 0)) := by
  intro χ_ram χ_unram
  have hY0 (j : P.Φ s) : constantCoeff (Y j) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, hY1 j 0 (by simp),
      MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.constantCoeff_X]
  obtain ⟨Y_inv, hYinv0, hYinv1, hY_Yinv⟩ := ERH.CMCartierParameters.strictRightInverse Y hY1
  obtain ⟨Y_left, hYleft0, -, hYinv_Yleft⟩ := ERH.CMCartierParameters.strictRightInverse Y_inv hYinv1
  have hY_hs : HasSubst Y := hasSubst_of_constantCoeff_zero hY0
  have hYinv_hs : HasSubst Y_inv := hasSubst_of_constantCoeff_zero hYinv0
  have hYleft_hs : HasSubst Y_left := hasSubst_of_constantCoeff_zero hYleft0
  have hYleft_eq (j : P.Φ s) : Y_left j = Y j := by
    have h1 := congrArg (fun F ↦ F.subst Y_left) (hY_Yinv j)
    rw [MvPowerSeries.subst_comp_subst_apply hYinv_hs hYleft_hs,
      show (fun i ↦ (Y_inv i).subst Y_left) = MvPowerSeries.X from funext hYinv_Yleft,
      MvPowerSeries.subst_self, id_eq, MvPowerSeries.subst_X hYleft_hs] at h1
    exact h1.symm
  have hYinv_Y (j : P.Φ s) : (Y_inv j).subst Y = MvPowerSeries.X j := by
    simpa only [funext hYleft_eq] using hYinv_Yleft j
  obtain ⟨P_ram, P_unram, hPram_eq, hPunram_eq, hPram0, hPunram0⟩ :=
    exists_integral_blockProjectors_at_d P s Y Y_inv hY0 hYinv0 hY_Yinv hCM
  let W : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d) :=
    fun j ↦ if ‖ιₚ (Φ j (P.rE s))‖ < 1 then P_ram j else P_unram j
  have hW0 (j : P.Φ s) : constantCoeff (W j) = 0 := by
    dsimp only [W]; split_ifs <;> [exact hPram0 j; exact hPunram0 j]
  have hW_eq (j : P.Φ s) : seriesToCp (W j) =
      ((Y j).rescale (if ‖ιₚ (Φ j (P.rE s))‖ < 1 then χ_ram else χ_unram)).subst Y_inv := by
    dsimp only [W]; split_ifs <;> [exact hPram_eq j; exact hPunram_eq j]
  have hW1 (j : P.Φ s) (d : P.Φ s →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (W j) = coeff d (MvPowerSeries.X j : MvPowerSeries (P.Φ s) (valRingCp P.d)) := by
    apply Subtype.ext
    have hX_coe : ((coeff d (MvPowerSeries.X j : MvPowerSeries (P.Φ s) (valRingCp P.d)) : valRingCp P.d) : ℂ_[P.d]) =
        coeff d (MvPowerSeries.X j : MvPowerSeries (P.Φ s) ℂ_[P.d]) := by
      simp only [MvPowerSeries.coeff_X]
      split_ifs <;> simp
    rw [hX_coe]
    change coeff d (seriesToCp (W j)) = coeff d (MvPowerSeries.X j : MvPowerSeries (P.Φ s) ℂ_[P.d])
    rw [hW_eq j]
    set χ : P.Φ s → ℂ_[P.d] := if ‖ιₚ (Φ j (P.rE s))‖ < 1 then χ_ram else χ_unram
    have hχj : χ j = 1 := by
      dsimp only [χ, χ_ram, χ_unram]
      by_cases h : ‖ιₚ (Φ j (P.rE s))‖ < 1 <;> simp [h]
    by_cases hd0 : d = 0
    · subst hd0
      have h0 : coeff (0 : P.Φ s →₀ ℕ) (seriesToCp (W j)) = 0 := by
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff, seriesToCp, MvPowerSeries.constantCoeff_map,
          hW0 j, map_zero]
      rw [← hW_eq j, h0, MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.constantCoeff_X]
    · have hdeg1 : d.degree = 1 := by
        have hpos : 0 < d.degree := Nat.pos_of_ne_zero fun h ↦ hd0 ((Finsupp.degree_eq_zero_iff d).1 h)
        omega
      obtain ⟨τ, rfl⟩ : ∃ τ : P.Φ s, d = Finsupp.single τ 1 := by
        obtain ⟨τ, hτ⟩ : ∃ τ, d τ ≠ 0 := by
          by_contra! hall; apply hd0; ext i; exact hall i
        refine ⟨τ, ?_⟩
        ext i
        by_cases hi : i = τ
        · subst hi
          have hle : d i ≤ d.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.2 hτ)
          simp only [Finsupp.single_eq_same]; omega
        · by_contra hne
          have h2 : d i + d τ ≤ d.degree := by
            have hsub : ({i, τ} : Finset (P.Φ s)) ⊆ d.support := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finsupp.mem_support_iff.2 (by simpa [Finsupp.single_eq_of_ne hi] using hne)
              · exact Finsupp.mem_support_iff.2 hτ
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ d x) hsub (fun _ _ _ ↦ Nat.zero_le _)
            rwa [Finset.sum_pair hi] at hle
          have hi_pos : 0 < d i := Nat.pos_of_ne_zero (by simpa [Finsupp.single_eq_of_ne hi] using hne)
          omega
      rw [MvPowerSeries.coeff_subst hYinv_hs, finsum_eq_single _ (Finsupp.single j 1)]
      · rw [MvPowerSeries.coeff_rescale, hY1 j (Finsupp.single j 1) (by simp [Finsupp.degree_single]),
          MvPowerSeries.coeff_X, ite_eq_left rfl, mul_one]
        have hp1 : (Finsupp.single j 1).prod (fun s m ↦ χ s ^ m) = χ j := by simp
        have hp2 : (Finsupp.single j 1).prod (fun s_1 e ↦ Y_inv s_1 ^ e) = Y_inv j := by simp
        rw [hp1, hp2, hχj, one_smul, hYinv1 j (Finsupp.single τ 1) (by simp [Finsupp.degree_single])]
      · intro a ha
        by_cases ha0 : a = 0
        · subst ha0
          simp [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_zero_eq_constantCoeff, hY0 j]
        · by_cases ha1 : a.degree = 1
          · obtain ⟨σ, rfl⟩ : ∃ σ : P.Φ s, a = Finsupp.single σ 1 := by
              obtain ⟨σ, hσ⟩ : ∃ σ, a σ ≠ 0 := by by_contra! hall; apply ha0; ext i; exact hall i
              refine ⟨σ, ?_⟩
              ext i
              by_cases hi : i = σ
              · subst hi
                have hle : a i ≤ a.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.2 hσ)
                simp only [Finsupp.single_eq_same]; omega
              · by_contra hne
                have h2 : a i + a σ ≤ a.degree := by
                  have hsub : ({i, σ} : Finset (P.Φ s)) ⊆ a.support := by
                    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · exact Finsupp.mem_support_iff.2 (by simpa [Finsupp.single_eq_of_ne hi] using hne)
                    · exact Finsupp.mem_support_iff.2 hσ
                  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ a x) hsub (fun _ _ _ ↦ Nat.zero_le _)
                  rwa [Finset.sum_pair hi] at hle
                have hi_pos : 0 < a i := Nat.pos_of_ne_zero (by simpa [Finsupp.single_eq_of_ne hi] using hne)
                omega
            have hσj : σ ≠ j := fun h ↦ ha (h ▸ rfl)
            rw [MvPowerSeries.coeff_rescale, hY1 j (Finsupp.single σ 1) (by simp [Finsupp.degree_single]),
              MvPowerSeries.coeff_X, ite_eq_right (by intro h; apply hσj; have := congrArg (fun f ↦ f σ) h; simp [Finsupp.single_eq_of_ne hσj] at this),
              mul_zero, zero_smul]
          · have ha2 : 2 ≤ a.degree := by
              have hpos : 0 < a.degree := Nat.pos_of_ne_zero fun h ↦ ha0 ((Finsupp.degree_eq_zero_iff a).1 h)
              omega
            -- Product of `≥ 2` series with `constantCoeff = 0` has degree-1 coeff `= 0`.
            have hprod_van : ∀ (S : Finset (P.Φ s)) (f : P.Φ s → ℕ) (m : P.Φ s →₀ ℕ),
                m.degree < ∑ i ∈ S, f i → coeff m (∏ i ∈ S, Y_inv i ^ f i) = 0 := by
              intro S
              induction S using Finset.induction_on with
              | empty => intro _ m hm; simp at hm
              | @insert x S hx ih =>
                intro f m hm
                rw [Finset.prod_insert hx, MvPowerSeries.coeff_mul]
                refine Finset.sum_eq_zero fun pq hpq ↦ ?_
                have hpq_eq : pq.1 + pq.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hpq
                have hsum_deg : pq.1.degree + pq.2.degree = m.degree := by rw [← hpq_eq, map_add]
                rw [Finset.sum_insert hx] at hm
                by_cases h1 : pq.1.degree < f x
                · have hpow_van : ∀ (r : ℕ) (u : P.Φ s →₀ ℕ), u.degree < r → coeff u (Y_inv x ^ r) = 0 := by
                    intro r
                    induction r with
                    | zero => intro u hu; omega
                    | succ r ihr =>
                      intro u hu
                      rw [pow_succ, MvPowerSeries.coeff_mul]
                      refine Finset.sum_eq_zero fun ab hab ↦ ?_
                      have hab_eq : ab.1 + ab.2 = u := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
                      have hdeg_ab : ab.1.degree + ab.2.degree = u.degree := by rw [← hab_eq, map_add]
                      by_cases ha1' : ab.1.degree < r
                      · rw [ihr ab.1 ha1', zero_mul]
                      · have hb0 : ab.2.degree = 0 := by omega
                        rw [(Finsupp.degree_eq_zero_iff ab.2).1 hb0, MvPowerSeries.coeff_zero_eq_constantCoeff,
                          hYinv0 x, mul_zero]
                  rw [hpow_van (f x) pq.1 h1, zero_mul]
                · rw [ih f pq.2 (by omega), mul_zero]
            have hzero := hprod_van a.support a (Finsupp.single τ 1)
              (by rw [Finsupp.degree_single]; exact Nat.lt_of_lt_of_le (by decide : 1 < 2) ha2)
            rw [Finsupp.prod, hzero, smul_zero]
  obtain ⟨W_inv, hWinv0, hWinv1, hW_Winv⟩ := ERH.CMCartierParameters.strictRightInverse W hW1
  obtain ⟨W_left, hWleft0, -, hWinv_Wleft⟩ := ERH.CMCartierParameters.strictRightInverse W_inv hWinv1
  have hW_hs : HasSubst W := hasSubst_of_constantCoeff_zero hW0
  have hWinv_hs : HasSubst W_inv := hasSubst_of_constantCoeff_zero hWinv0
  have hWleft_hs : HasSubst W_left := hasSubst_of_constantCoeff_zero hWleft0
  have hWleft_eq (j : P.Φ s) : W_left j = W j := by
    have h1 := congrArg (fun F ↦ F.subst W_left) (hW_Winv j)
    rw [MvPowerSeries.subst_comp_subst_apply hWinv_hs hWleft_hs,
      show (fun i ↦ (W_inv i).subst W_left) = MvPowerSeries.X from funext hWinv_Wleft,
      MvPowerSeries.subst_self, id_eq, MvPowerSeries.subst_X hWleft_hs] at h1
    exact h1.symm
  have hWinv_W (j : P.Φ s) : (W_inv j).subst W = MvPowerSeries.X j := by
    simpa only [funext hWleft_eq] using hWinv_Wleft j
  let Z : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d] := fun j ↦ (seriesToCp (W j)).subst Y
  have hZ_eq (j : P.Φ s) : Z j = (Y j).rescale (if ‖ιₚ (Φ j (P.rE s))‖ < 1 then χ_ram else χ_unram) := by
    dsimp only [Z]
    rw [hW_eq j, MvPowerSeries.subst_comp_subst_apply hYinv_hs hY_hs,
      show (fun i ↦ (Y_inv i).subst Y) = MvPowerSeries.X from funext hYinv_Y,
      MvPowerSeries.subst_self, id_eq]
  have hZ0 (j : P.Φ s) : constantCoeff (Z j) = 0 := by
    rw [hZ_eq j, ← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_rescale]
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff, hY0 j]
  have hZ_hs : HasSubst Z := hasSubst_of_constantCoeff_zero hZ0
  have hWinv_Z (j : P.Φ s) : (seriesToCp (W_inv j)).subst Z = Y j := by
    have hWcp_hs : HasSubst (fun i ↦ seriesToCp (W i)) :=
      hasSubst_of_constantCoeff_zero fun i ↦ by rw [seriesToCp, constantCoeff_map, hW0 i, map_zero]
    have hWinvcp_hs : HasSubst (fun i ↦ seriesToCp (W_inv i)) :=
      hasSubst_of_constantCoeff_zero fun i ↦ by rw [seriesToCp, constantCoeff_map, hWinv0 i, map_zero]
    change (seriesToCp (W_inv j)).subst (fun i ↦ (seriesToCp (W i)).subst Y) = Y j
    rw [← MvPowerSeries.subst_comp_subst_apply hWcp_hs hY_hs]
    have hmap : (seriesToCp (W_inv j)).subst (fun i ↦ seriesToCp (W i)) = seriesToCp ((W_inv j).subst W) :=
      (MvPowerSeries.map_subst hW_hs (W_inv j)).symm
    rw [hmap, hWinv_W j, seriesToCp, MvPowerSeries.map_X, MvPowerSeries.subst_X hY_hs]
  refine ⟨W, W_inv, hW0, hW1, hWinv0, hW_Winv, hWinv_W, hZ_eq, fun b ↦ ?_⟩
  obtain ⟨E_b, hEb0, hEb⟩ := hCM b
  have hEb_hs : HasSubst E_b := hasSubst_of_constantCoeff_zero hEb0
  let E_Z : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d) :=
    fun j ↦ ((W j).subst E_b).subst W_inv
  have hEZ0 (j : P.Φ s) : constantCoeff (E_Z j) = 0 := by
    dsimp only [E_Z]
    have hWE0 (i : P.Φ s) : constantCoeff ((W i).subst E_b) = 0 := by
      rw [MvPowerSeries.constantCoeff_subst hEb_hs, finsum_eq_single _ 0]
      · simp [MvPowerSeries.coeff_zero_eq_constantCoeff, hW0 i]
      · intro a ha
        obtain ⟨τ, hτ⟩ : ∃ τ, a τ ≠ 0 := by by_contra! hall; apply ha; ext r; exact hall r
        simp only [smul_eq_mul, mul_eq_zero, Finsupp.prod, map_prod, map_pow]
        exact Or.inr (Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hτ) (by rw [hEb0 τ, zero_pow hτ]))
    rw [MvPowerSeries.constantCoeff_subst hWinv_hs, finsum_eq_single _ 0]
    · simp [MvPowerSeries.coeff_zero_eq_constantCoeff, hWE0 j]
    · intro a ha
      obtain ⟨τ, hτ⟩ : ∃ τ, a τ ≠ 0 := by by_contra! hall; apply ha; ext r; exact hall r
      simp only [smul_eq_mul, mul_eq_zero, Finsupp.prod, map_prod, map_pow]
      exact Or.inr (Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hτ) (by rw [hWinv0 τ, zero_pow hτ]))
  have hEZ_subst (j : P.Φ s) : (Z j).rescale (fun τ ↦ ιₚ (Φ τ (b : P.E s))) = (seriesToCp (E_Z j)).subst Z := by
    have hWinvcp_hs : HasSubst (fun i ↦ seriesToCp (W_inv i)) :=
      hasSubst_of_constantCoeff_zero fun i ↦ by rw [seriesToCp, constantCoeff_map, hWinv0 i, map_zero]
    have hEbcp_hs : HasSubst (fun i ↦ seriesToCp (E_b i)) :=
      hasSubst_of_constantCoeff_zero fun i ↦ by rw [seriesToCp, constantCoeff_map, hEb0 i, map_zero]
    have hmap1 : seriesToCp (E_Z j) = ((seriesToCp (W j)).subst (fun i ↦ seriesToCp (E_b i))).subst (fun i ↦ seriesToCp (W_inv i)) := by
      dsimp only [E_Z, seriesToCp]
      rw [MvPowerSeries.map_subst hWinv_hs, MvPowerSeries.map_subst hEb_hs]
    rw [hmap1, MvPowerSeries.subst_comp_subst_apply hWinvcp_hs hZ_hs,
      show (fun i ↦ (seriesToCp (W_inv i)).subst Z) = Y from funext hWinv_Z,
      MvPowerSeries.subst_comp_subst_apply hEbcp_hs hY_hs,
      show (fun i ↦ (seriesToCp (E_b i)).subst Y) = (fun i ↦ (Y i).rescale (fun τ ↦ ιₚ (Φ τ (b : P.E s)))) from
        funext fun i ↦ (hEb i).symm]
    change ((seriesToCp (W j)).subst Y).rescale (fun τ ↦ ιₚ (Φ τ (b : P.E s))) = _
    rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_comp_subst_apply hY_hs (HasSubst.smul_X _)]
    congr 1; funext i; exact (MvPowerSeries.rescale_eq_subst _ _).symm
  -- Prove block-diagonality of `E_Z`: since `Z j` depends only on `j`'s block and `Z` has strict inverse `Z_inv`,
  -- `(seriesToCp (E_Z j))` = `(Z j).rescale (ιₚ ∘ Φ · b) ∘ Z_inv`, and `Z_inv` is ALSO block-diagonal!
  have hZ1 (j : P.Φ s) (d : P.Φ s →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (Z j) = coeff d (MvPowerSeries.X j : MvPowerSeries (P.Φ s) ℂ_[P.d]) := by
    rw [hZ_eq j, MvPowerSeries.coeff_rescale, hY1 j d hd]
    by_cases hdj : d = Finsupp.single j 1
    · subst hdj
      have hχj : (if ‖ιₚ (Φ j (P.rE s))‖ < 1 then χ_ram else χ_unram) j = 1 := by
        dsimp only [χ_ram, χ_unram]; by_cases h : ‖ιₚ (Φ j (P.rE s))‖ < 1 <;> simp [h]
      simp [Finsupp.prod_single_index, hχj]
    · have hX0 : coeff d (MvPowerSeries.X j : MvPowerSeries (P.Φ s) ℂ_[P.d]) = 0 := by
        rw [MvPowerSeries.coeff_X, ite_eq_right hdj]
      rw [hX0, mul_zero]
  obtain ⟨Z_inv, hZinv0, hZinv1, hZ_Zinv⟩ := ERH.CMCartierParameters.strictRightInverse Z hZ1
  have hZinv_hs : HasSubst Z_inv := hasSubst_of_constantCoeff_zero hZinv0
  have hEZ_block (j : P.Φ s) (d : P.Φ s →₀ ℕ)
      (hmix : ∃ τ ∈ d.support, decide (‖ιₚ (Φ τ (P.rE s))‖ < 1) ≠ decide (‖ιₚ (Φ j (P.rE s))‖ < 1)) :
      coeff d (E_Z j) = 0 := by
    apply Subtype.ext
    change coeff d (seriesToCp (E_Z j)) = 0
    -- Apply `rescale χ_j` to `seriesToCp (E_Z j)` where `χ_j` selects `j`'s block!
    let χ_j : P.Φ s → ℂ_[P.d] := if ‖ιₚ (Φ j (P.rE s))‖ < 1 then χ_ram else χ_unram
    have hZ_resc (i : P.Φ s) : (Z i).rescale χ_j =
        if decide (‖ιₚ (Φ i (P.rE s))‖ < 1) = decide (‖ιₚ (Φ j (P.rE s))‖ < 1) then Z i else 0 := by
      rw [hZ_eq i, MvPowerSeries.rescale_rescale]
      by_cases hij : decide (‖ιₚ (Φ i (P.rE s))‖ < 1) = decide (‖ιₚ (Φ j (P.rE s))‖ < 1)
      · rw [ite_eq_left hij]
        have hmul_eq : (if ‖ιₚ (Φ i (P.rE s))‖ < 1 then χ_ram else χ_unram) * χ_j =
            (if ‖ιₚ (Φ i (P.rE s))‖ < 1 then χ_ram else χ_unram) := by
          funext τ
          change (if ‖ιₚ (Φ i (P.rE s))‖ < 1 then χ_ram else χ_unram) τ * χ_j τ = _
          dsimp only [χ_j, χ_ram, χ_unram]
          by_cases hi : ‖ιₚ (Φ i (P.rE s))‖ < 1 <;> by_cases hj : ‖ιₚ (Φ j (P.rE s))‖ < 1
          · by_cases hτ : ‖ιₚ (Φ τ (P.rE s))‖ < 1 <;> simp [hi, hj, hτ]
          · exfalso; simp [hi, hj] at hij
          · exfalso; simp [hi, hj] at hij
          · by_cases hτ : ‖ιₚ (Φ τ (P.rE s))‖ < 1 <;> simp [hi, hj, hτ]
        rw [hmul_eq]
      · rw [ite_eq_right hij]
        have hmul0 : (if ‖ιₚ (Φ i (P.rE s))‖ < 1 then χ_ram else χ_unram) * χ_j = 0 := by
          funext τ
          change (if ‖ιₚ (Φ i (P.rE s))‖ < 1 then χ_ram else χ_unram) τ * χ_j τ = 0
          dsimp only [χ_j, χ_ram, χ_unram]
          by_cases hi : ‖ιₚ (Φ i (P.rE s))‖ < 1 <;> by_cases hj : ‖ιₚ (Φ j (P.rE s))‖ < 1
          · exfalso; exact hij (by simp [hi, hj])
          · by_cases hτ : ‖ιₚ (Φ τ (P.rE s))‖ < 1 <;> simp [hi, hj, hτ]
          · by_cases hτ : ‖ιₚ (Φ τ (P.rE s))‖ < 1 <;> simp [hi, hj, hτ]
          · exfalso; exact hij (by simp [hi, hj])
        rw [hmul0]
        ext a
        rw [MvPowerSeries.coeff_rescale]
        by_cases ha : a = 0
        · subst ha; simp [MvPowerSeries.coeff_zero_eq_constantCoeff, hY0 i]
        · obtain ⟨τ, hτ⟩ : ∃ τ, a τ ≠ 0 := by by_contra! hall; apply ha; ext r; exact hall r
          have hp0 : a.prod (fun x e ↦ (0 : ℂ_[P.d]) ^ e) = 0 :=
            Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hτ) (zero_pow hτ)
          simp [hp0]
    -- Show `seriesToCp (E_Z j)` equals its own `χ_j`-rescaling on `Z` (hence everywhere since `Z` is invertible!).
    have h_same_on_Z : ((seriesToCp (E_Z j)).rescale χ_j).subst Z = (seriesToCp (E_Z j)).subst Z := by
      have hL : ((seriesToCp (E_Z j)).rescale χ_j).subst Z =
          (seriesToCp (E_Z j)).subst (fun i ↦ (Z i).rescale χ_j) := by
        rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_comp_subst_apply (HasSubst.smul_X _) hZ_hs]
        congr 1; funext i
        rw [hZ_resc i]
        change (χ_j i • MvPowerSeries.X i).subst Z = _
        rw [MvPowerSeries.subst_smul hZ_hs, MvPowerSeries.subst_X hZ_hs]
        dsimp only [χ_j, χ_ram, χ_unram]
        by_cases hi : ‖ιₚ (Φ i (P.rE s))‖ < 1 <;> by_cases hj : ‖ιₚ (Φ j (P.rE s))‖ < 1 <;> simp [hi, hj]
      rw [hL]
      have h_sub_resc : (seriesToCp (E_Z j)).subst (fun i ↦ (Z i).rescale χ_j) =
          ((seriesToCp (E_Z j)).subst Z).rescale χ_j := by
        rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_comp_subst_apply hZ_hs (HasSubst.smul_X _)]
        congr 1; funext i
        exact MvPowerSeries.rescale_eq_subst χ_j (Z i)
      rw [h_sub_resc, ← hEZ_subst j, MvPowerSeries.rescale_rescale, mul_comm,
        ← MvPowerSeries.rescale_rescale, hZ_resc j, ite_eq_left rfl, hEZ_subst j]
    have h_eq_resc : (seriesToCp (E_Z j)).rescale χ_j = seriesToCp (E_Z j) := by
      have h1 := congrArg (fun F ↦ F.subst Z_inv) h_same_on_Z
      rw [MvPowerSeries.subst_comp_subst_apply hZ_hs hZinv_hs,
        MvPowerSeries.subst_comp_subst_apply hZ_hs hZinv_hs,
        show (fun i ↦ (Z i).subst Z_inv) = MvPowerSeries.X from funext hZ_Zinv,
        MvPowerSeries.subst_self, id_eq, id_eq] at h1
      exact h1
    rw [← h_eq_resc, MvPowerSeries.coeff_rescale]
    obtain ⟨τ, hτ_supp, hτ_ne⟩ := hmix
    have hχτ : χ_j τ = 0 := by
      dsimp only [χ_j, χ_ram, χ_unram]
      by_cases hτ : ‖ιₚ (Φ τ (P.rE s))‖ < 1 <;> by_cases hj : ‖ιₚ (Φ j (P.rE s))‖ < 1
      · exfalso; exact hτ_ne (by simp [hτ, hj])
      · simp [hτ, hj]
      · simp [hτ, hj]
      · exfalso; exact hτ_ne (by simp [hτ, hj])
    have hp0 : d.prod (fun i e ↦ χ_j i ^ e) = 0 :=
      Finset.prod_eq_zero hτ_supp (by dsimp only; rw [hχτ, zero_pow (Finsupp.mem_support_iff.1 hτ_supp)])
    rw [hp0, zero_mul]
  exact ⟨E_Z, hEZ0, hEZ_subst, hEZ_block⟩

end BlockIdempotentSplitting

end ERH.AuxPrimeOriginDisk
