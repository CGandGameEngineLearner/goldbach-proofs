import Lib.General.Geometry.FrameModelCoefficients
import Lib.Shimura.AbelianScheme.CMIsogenyKernelComparison
import Lib.Shimura.AbelianScheme.CMTypeSpecialization
import Lib.Shimura.AbelianScheme.LinearModelCoefficients
import New.Derivatives.Vacuum.MarkedPeriodSymmetries
import New.Derivatives.Vacuum.MarkedPolarizedConstancy

/-!
# Unconditional Within-Row `hμ_const` (All Totally Real `k`) & Unconditional Full `hμ_const` (`k = ℚ`) on `MarkedPrincipalCMStage`

Owned by `carbon-21` (`EF-PLAN-001` LANE HEIGHTS, receiver `carbon-5`). Proves **unconditionally**
for **EVERY** totally real number field `k`, **EVERY** `P : New.Parameters k`, **EVERY** stage
`s : ℕ`, and **EVERY** `MarkedPrincipalCMStage P s TM.K` with `(powers, hw, dual, h_eig)` (ZERO
extra hypotheses!) that the actual CM-action scale table
`μ η τ = Real.log (‖(S.reciprocityWeil powers hw dual η.toRingHom).scale τ‖ ^ 2)` is **constant
within every `k`-row**:

  `P.placeRow s τ₁ = P.placeRow s τ₂ → avgOverComplexEmbs TM.K (fun η ↦ μ η τ₁) = avgOverComplexEmbs TM.K (fun η ↦ μ η τ₂)`.

In particular:
1. For **EVERY totally real field `k`**, this **deletes `h_within` unconditionally** from
   `MarkedPolarizedConstancy.eventually_hasOneSidedConjugateDatum_of_integralPolarizedIsogenies_rowReps`,
   reducing `hμ_const` from `[E_s : F] * [k : ℚ]` comparisons down to ONLY `[k : ℚ]` row
   representatives (`∀ ρ : InfinitePlace k`, independent of stage `s`)!
2. For **`k = ℚ`**, since `Subsingleton (InfinitePlace ℚ)`, this proves **FULL `hμ_const`
   (`∀ τ₁ τ₂ : P.Φ s`) UNCONDITIONALLY** on `MarkedPrincipalCMStage` (`avg_log_scale_rat_const`)!

## Proof architecture
1. **§1 (`placeRow_eq_iff_exists_galSubgroup_smul`):** `P.galSubgroup s` acts transitively on
   every `k`-row `P.placeRow s τ₁ = P.placeRow s τ₂`.
2. **§2 (`reciprocityWeil_polarizedHom_of_pow`, `avg_log_scale_eq_of_unit_polarizedPowHom`):**
   generalizes `MarkedPolarizedTangent.reciprocityWeil_polarizedHom` & `MarkedPolarizedAverage`
   from `1 • L` to any nonzero power `m • L` (`m ≠ 0`).
3. **§3 (`exists_polarized_galois_aut_complex`):** extracts from `MarkedPeriodSymmetries` +
   `exists_hom_of_hasThetaCoords` + `isSeparatingFamily_atGeneric_of_surjective` the complex
   `g`-semilinear isomorphism `e_ℂ : A_ℂ ≅ A_ℂ^{(g)}` preserving `m_pol • L_ℂ.picClass` (`m_pol = 2 * d ≠ 0`).
4. **§4 (`exists_numberField_polarized_galois_aut`):** descends `(e_ℂ, m_pol • L_ℂ frame)` to a
   finite intermediate field `L ≥ TM.K` via `LinearModelCoefficients.exists_linear_comparison_coefficients`
   + `FrameModelCoefficients.exists_frame_coefficients` + `CMTypeSpecialization.exists_specialization_fixing_algebraic_values`.
5. **§5 (`avg_log_scale_withinRow_eq`, `avg_log_scale_rat_const`,
   `eventually_hasOneSidedConjugateDatum_of_integralPolarizedIsogenies_onlyRowReps`):**
   combines §4 with `MarkedScaleEquivariance.exists_unit_genTangentEquiv_single_of_diagonal_primitive`
   + `GenericFibreHeight.fderiv_chart_genPush_eq_mulVec` + §2 to prove unconditional within-row
   `hμ_const` (and unconditional full `hμ_const` for `k = ℚ`)!
-/

noncomputable section

namespace ERH.MarkedWithinRowConstancy

open CategoryTheory AlgebraicGeometry Limits CommRingCat NumberField New New.Space
  New.Variety New.ThetaTori New.ModelDescent ERH.VacuumDescent
  ERH.VacuumDescent.CubicalFibreModel ERH.MarkedScaleEquivariance
  ERH.MarkedPolarizedConstancy
open scoped Classical MonoidalCategory

/-! ## §1. Transitivity of `P.galSubgroup s` on Every `k`-Row -/

section WithinRowOrbit

/-- **Transitivity of `P.galSubgroup s` on EVERY `k`-row (generalizing `placeRow_eq_basePlace_iff`):**
`P.placeRow s τ₁ = P.placeRow s τ₂ ↔ ∃ u : P.galSubgroup s, u • τ₁ = τ₂`. -/
theorem placeRow_eq_iff_exists_galSubgroup_smul
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (τ₁ τ₂ : P.Φ s) :
    P.placeRow s τ₁ = P.placeRow s τ₂ ↔ ∃ u : P.galSubgroup s, u • τ₁ = τ₂ := by
  constructor
  · intro hrow
    have h_on_k (a : k) : Φ τ₁ (algebraMap k (P.E s) a) = Φ τ₂ (algebraMap k (P.E s) a) := by
      have h1 := RingHom.congr_fun (P.placeRow_embedding s τ₁) a
      have h2 := RingHom.congr_fun (P.placeRow_embedding s τ₂) a
      rw [hrow] at h1
      exact h1.symm.trans h2
    have h_on_F (c : P.F) : Φ τ₁ (algebraMap P.F (P.E s) c) = Φ τ₂ (algebraMap P.F (P.E s) c) := by
      have hc : c ∈ Algebra.adjoin k ({P.rF} : Set P.F) := P.adjoin_rF_eq_top ▸ Algebra.mem_top
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hc
      · rintro _ rfl
        change Φ τ₁ (P.rE s) = Φ τ₂ (P.rE s)
        rw [P.phi_rE s τ₁, P.phi_rE s τ₂, hrow]
      · intro a
        rw [← IsScalarTower.algebraMap_apply k P.F (P.E s), h_on_k a]
      · intro a b _ _ ha hb; simp [map_add, ha, hb]
      · intro a b _ _ ha hb; simp [map_mul, ha, hb]
    let : Algebra P.F ℂ := ((Φ τ₁).comp (algebraMap P.F (P.E s))).toAlgebra
    let φ₁ : P.E s →ₐ[P.F] ℂ := { toRingHom := Φ τ₁, commutes' := fun _ ↦ rfl }
    let φ₂ : P.E s →ₐ[P.F] ℂ := { toRingHom := Φ τ₂, commutes' := fun c ↦ (h_on_F c).symm }
    have h_mem (x : P.E s) : φ₂ x ∈ φ₁.fieldRange := by
      let fP : Polynomial P.F := minpoly P.F x
      have hmon : fP.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
      have hspl : (fP.map (algebraMap P.F (P.E s))).Splits :=
        Normal.splits (F := P.F) (K := P.E s) inferInstance x
      have hev : ((fP.map (algebraMap P.F (P.E s))).map φ₁.toRingHom).eval (φ₂ x) = 0 := by
        rw [Polynomial.map_map,
          show φ₁.toRingHom.comp (algebraMap P.F (P.E s)) = algebraMap P.F ℂ from rfl,
          Polynomial.eval_map, ← Polynomial.aeval_def]
        have h0 : Polynomial.aeval x fP = 0 := minpoly.aeval P.F x
        simpa [Polynomial.aeval_algHom_apply] using congrArg φ₂ h0
      obtain ⟨y, hy⟩ := exists_map_eq_of_splits φ₁.toRingHom (hmon.map _) hspl hev
      exact ⟨y, hy⟩
    let σ₀ : P.E s →ₐ[P.F] P.E s := (AlgEquiv.ofInjectiveField φ₁).symm.toAlgHom.comp
      (φ₂.codRestrict φ₁.fieldRange.toSubalgebra h_mem)
    let g : Gal(P.E s / P.F) :=
      AlgEquiv.ofBijective σ₀
        ⟨σ₀.injective, LinearMap.surjective_of_injective (f := σ₀.toLinearMap) σ₀.injective⟩
    have hg_phi (x : P.E s) : Φ τ₁ (g x) = Φ τ₂ x := by
      change φ₁ ((AlgEquiv.ofInjectiveField φ₁).symm ⟨φ₂ x, h_mem x⟩) = φ₂ x
      exact congrArg Subtype.val (AlgEquiv.apply_symm_apply (AlgEquiv.ofInjectiveField φ₁) _)
    refine ⟨(P.galOfSubgroup s).symm g, ?_⟩
    have hΦ : Φ ((P.galOfSubgroup s).symm g • τ₁) = Φ τ₂ := RingHom.ext fun x ↦ by
      rw [P.phi_smul s, (P.galOfSubgroup s).apply_symm_apply g, hg_phi x]
    rw [← New.mk_Φ ((P.galOfSubgroup s).symm g • τ₁), ← New.mk_Φ τ₂, hΦ]
  · rintro ⟨u, rfl⟩
    exact (P.placeRow_smul s u τ₁).symm

end WithinRowOrbit

/-! ## §2. Generalized Power-Polarized Scale Ratio (`m • L`, `m ≠ 0`) -/

section PolarizedPowerScale

/-- **Power-polarized version of `MarkedPolarizedTangent.reciprocityWeil_polarizedHom`:**
holds for ANY positive multiple `m • L` (`m ≠ 0`) of the principal theta line `S.principal.line`! -/
theorem reciprocityWeil_polarizedHom_of_pow
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (New.Arakelov.genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    (η η' : TM.K →+* ℂ)
    (f : (Over.pullback (complexBase η)).obj S.principal.group ⟶
      (Over.pullback (complexBase η')).obj S.principal.group)
    [IsAdditive f] {m_pol q : ℕ} (hm_pol : m_pol ≠ 0)
    (polar : Pic.pull f.left (m_pol • (S.principal.line.pull
      ((Over.mapPullbackAdj (complexBase η')).counit.app S.principal.group).left).picClass) =
      (m_pol * q) • (S.principal.line.pull
        ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left).picClass) :
    let T := (S.reciprocityPeriods powers hw dual η).val
    let W := S.reciprocityWeil powers hw dual η
    let W' := S.reciprocityWeil powers hw dual η'
    ∀ x y, W'.lieForm.riemannForm (T.homTangent η' f x) (T.homTangent η' f y) =
      q * W.lieForm.riemannForm x y := by
  intro T W W'
  let T' := (S.reciprocityPeriods powers hw dual η').val
  let u := T.uniformisation
  let v := T'.uniformisation
  obtain ⟨Q, expQ : ∀ z, v.expMap (Q z) = u.expMap z ≫ f⟩ :=
    v.universal ((IsAddMonHom.addMonoidHom f _).comp u.expMap) ((u.holomorphicAt 0).comp_hom f.left)
  have lat (l : P.Φ s → ℂ) (hl : l ∈ u.lattice) : Q l ∈ v.lattice := by
    apply (v.eq_zero_iff _).mpr
    rw [expQ, (u.eq_zero_iff _).mp hl, AddMonObj.zero_comp]
  obtain ⟨d, J, N, cls, gen⟩ := powers.conjugateGeneratedPower S.parallelogram η'
  obtain ⟨χ₀', θ₀', ⟨C₀'⟩⟩ := W'.thetaCoords_lieForm (S.reciprocityPeriods powers hw dual η').property
    gen cls
  let Npow := N.pow m_pol
  have gen_pow : Npow.IsLinearSystem := (C₀'.pow m_pol).isLinearSystem
  have cls_pow : Npow.picClass = (m_pol * (d + 1)) • (S.principal.line.pull
      ((Over.mapPullbackAdj (complexBase η')).counit.app S.principal.group).left).picClass := by
    rw [LineBundle.picClass_pow, cls, smul_smul]
  obtain ⟨χ', θ', ⟨C'⟩⟩ := W'.thetaCoords_lieForm (S.reciprocityPeriods powers hw dual η').property
    gen_pow cls_pow
  have generated := gen_pow.pull f.left
  have pulledClass : (Npow.pull f.left).picClass = ((m_pol * (d + 1)) * q) •
      (S.principal.line.pull
        ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left).picClass := by
    rw [← Pic.pull_picClass, cls_pow, mul_comm m_pol (d + 1), mul_smul, map_nsmul, polar,
      smul_smul]
    congr 1
    ring
  obtain ⟨χ, θ, ⟨C⟩⟩ := W.thetaCoords_lieForm (S.reciprocityPeriods powers hw dual η).property
    generated pulledClass
  have CQ := C'.pull Q (fun z ↦ congrArg Over.Hom.left (expQ z)) lat
  have forms := (CQ.riemannForm_eq_of_isFrame C (LineBundle.IsIsomorphic.refl _).choose_spec
    u.holomorphicAt u.atGeneric_add_of_mem).1
  have hU : LandsIn (markedExpMap (M := S.principal.model S.parallelogram) v 0).left U := by
    let _ := S.action
    rw [map_zero]
    exact hw.zero_landsIn (New.Arakelov.specMap_comp_genericBase η')
  have jac (z : P.Φ s → ℂ) : T.homTangent η' f z = Q z := funext (T'.coordinateDeriv_lift Q expQ hU z)
  intro x y
  rw [jac, jac]
  have h := congrArg (fun R : LinearMap.BilinForm ℝ (P.Φ s → ℂ) ↦ R x y) forms
  change ((m_pol * (d + 1)) • W'.lieForm).riemannForm (Q x) (Q y) =
    (((m_pol * (d + 1)) * q) • W.lieForm).riemannForm x y at h
  simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_mul, mul_assoc] at h
  have hm_ne : ((m_pol * (d + 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (mul_ne_zero hm_pol (Nat.succ_ne_zero d))
  have h' : ((m_pol * (d + 1) : ℕ) : ℝ) * W'.lieForm.riemannForm (Q x) (Q y) =
      ((m_pol * (d + 1) : ℕ) : ℝ) * ((q : ℝ) * W.lieForm.riemannForm x y) := by
    simp only [Nat.cast_mul, mul_assoc]
    exact h
  exact mul_left_cancel₀ hm_ne h'

/-- **Unit-scalar `m_pol`-polarized scale-average equality:**
if an integral unit `u : (𝓞 L)ˣ` is realized on every embedding `emb : L →ₐ[ℚ] ℂ` by an additive
automorphism `f_emb : A_η ⟶ A_η` preserving `m_pol • L_η.picClass` (`m_pol ≠ 0`) with
`homTangent η f_emb (Pi.single i 1) = Pi.single j (emb u)`, then `avg (μ · j) = avg (μ · i)`! -/
theorem avg_log_scale_eq_of_unit_polarizedPowHom
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (New.Arakelov.genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    {L : IntermediateField ℚ ℂ} [NumberField L] (inc : TM.K ≤ L)
    {m_pol : ℕ} (hm_pol : m_pol ≠ 0) (u : (𝓞 L)ˣ) (i j : P.Φ s)
    (geom : ∀ emb : L →ₐ[ℚ] ℂ,
      let η := (emb.comp (IntermediateField.inclusion inc)).toRingHom
      ∃ f : (Over.pullback (complexBase η)).obj S.principal.group ⟶
          (Over.pullback (complexBase η)).obj S.principal.group,
        IsAdditive f ∧
        Pic.pull f.left (m_pol • (S.principal.line.pull
          ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left).picClass) =
          m_pol • (S.principal.line.pull
            ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left).picClass ∧
        (S.reciprocityPeriods powers hw dual η).val.homTangent η f (Pi.single i 1) =
          Pi.single j (emb ((u : 𝓞 L) : L))) :
    let μ (η : TM.K →ₐ[ℚ] ℂ) (r : P.Φ s) :=
      Real.log (‖(S.reciprocityWeil powers hw dual η.toRingHom).scale r‖ ^ 2)
    avgOverComplexEmbs TM.K (fun η ↦ μ η j) = avgOverComplexEmbs TM.K (fun η ↦ μ η i) := by
  intro μ
  let incHom := IntermediateField.inclusion inc
  have huL_ne : ((u : 𝓞 L) : L) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 u.ne_zero
  have hpos (η : TM.K →ₐ[ℚ] ℂ) (v : P.Φ s) :
      (S.reciprocityWeil powers hw dual η.toRingHom).scale v ≠ 0 := by
    let W := S.reciprocityWeil powers hw dual η.toRingHom
    let _ := W.weil
    exact inv_ne_zero (mul_ne_zero (mul_ne_zero
      ((S.reciprocityPeriods powers hw dual η.toRingHom).val.vector_ne v)
      ((map_ne_zero _).mpr ((map_ne_zero _).mpr W.correction.ne_zero)))
      (scaleIdele_fst_ne_zero _))
  have hpoint (e : L →ₐ[ℚ] ℂ) :
      Real.log (‖e ((u : 𝓞 L) : L)‖ ^ 2) + μ (e.comp incHom) j = μ (e.comp incHom) i := by
    obtain ⟨f, hadd, hpol, haxis⟩ := geom e
    let _ := hadd
    have hpol' : Pic.pull f.left (m_pol • (S.principal.line.pull
        ((Over.mapPullbackAdj (complexBase (e.comp incHom).toRingHom)).counit.app
          S.principal.group).left).picClass) =
        (m_pol * 1) • (S.principal.line.pull
          ((Over.mapPullbackAdj (complexBase (e.comp incHom).toRingHom)).counit.app
            S.principal.group).left).picClass := by simpa using hpol
    have hrf := reciprocityWeil_polarizedHom_of_pow S powers hw dual _ _ f hm_pol hpol'
      (Pi.single i 1) (Complex.I • Pi.single i 1)
    rw [map_smul, haxis] at hrf
    let W := S.reciprocityWeil powers hw dual (e.comp incHom).toRingHom
    have hmul : ‖e ((u : 𝓞 L) : L)‖ ^ 2 * ‖W.scale j‖ ^ 2 = ‖W.scale i‖ ^ 2 := by
      have h1 := congrArg (Real.pi * ·) hrf
      rw [W.lieForm_axis j (e ((u : 𝓞 L) : L))] at h1
      have h2 : Real.pi * ((1 : ℕ) * W.lieForm.riemannForm (Pi.single i 1) (Complex.I • Pi.single i 1)) =
          ‖W.scale i‖ ^ 2 := by
        simpa using W.lieForm_axis i 1
      exact h1.trans h2
    have hlog := congrArg Real.log hmul
    rw [Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 ((map_ne_zero e).2 huL_ne)))
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (hpos (e.comp incHom) j)))] at hlog
    exact hlog
  have hu_norm : |(Algebra.norm ℚ ((u : 𝓞 L) : L) : ℝ)| = 1 := by
    have hZ : Algebra.norm ℚ ((u : 𝓞 L) : L) = ((Algebra.norm ℤ (u : 𝓞 L) : ℤ) : ℚ) := by
      exact_mod_cast (Algebra.coe_norm_int (u : 𝓞 L)).symm
    have hisUnit : IsUnit (Algebra.norm ℤ (u : 𝓞 L)) := u.isUnit.map (Algebra.norm ℤ)
    rcases Int.isUnit_iff.1 hisUnit with h1 | hneg1
    · rw [hZ, h1]; simp
    · rw [hZ, hneg1]; simp
  have havg_u : avgOverComplexEmbs L (fun e ↦ Real.log (‖e ((u : 𝓞 L) : L)‖ ^ 2)) = 0 := by
    rw [ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq huL_ne, hu_norm, Real.log_one, mul_zero]
  have havg := congrArg (avgOverComplexEmbs L) (funext hpoint)
  change avgOverComplexEmbs L ((fun e ↦ Real.log (‖e ((u : 𝓞 L) : L)‖ ^ 2)) +
      fun e ↦ μ (e.comp incHom) j) = avgOverComplexEmbs L (fun e ↦ μ (e.comp incHom) i) at havg
  rw [avgOverComplexEmbs_add, havg_u, zero_add,
    avgOverComplexEmbs_comap inc (fun η ↦ μ η j),
    avgOverComplexEmbs_comap inc (fun η ↦ μ η i)] at havg
  exact havg

end PolarizedPowerScale

/-! ## §3. Complex `g`-Semilinear Polarized Galois Automorphism on `A_ℂ` -/

section ComplexGaloisAut

/-- Twist a `ModuleObj O A` instance by a ring endomorphism `g : O →+* O`
(`a •_tw x := g a • x`). -/
@[instance_reducible]
def twistedModuleObj {S : Scheme.{0}} {A : Over S} [AddObj A]
    {O : Type} [Ring O] (hM : ModuleObj O A) (g : O →+* O) : ModuleObj O A where
  homModule T := letI := hM.homModule T; Module.compHom (T ⟶ A) g
  comp_smul a c x := hM.comp_smul a (g c) x

/-- **Polarized `g`-semilinear Galois automorphism on the complex fibre `A_ℂ`:**
Upgrades `MarkedPeriodSymmetries.exists_galois_endomorphism` to return:
1. a positive polarization exponent `m_pol ≠ 0`,
2. an algebraic isomorphism `e : A_ℂ ≅ A_ℂ` (`IsLinear (R := 𝓞 (P.E s))` from `S.action` to
   `twistedModuleObj S.action gO`), and
3. `Pic.pull e.hom.left (m_pol • L_ℂ.picClass) = m_pol • L_ℂ.picClass`! -/
theorem exists_polarized_galois_aut_complex
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (g : Gal(P.E s / P.F)) :
    let A_ℂ := (Over.pullback (complexBase TM.K.val.toRingHom)).obj S.principal.group
    let π := ((Over.mapPullbackAdj (complexBase TM.K.val.toRingHom)).counit.app S.principal.group).left
    let L_ℂ := S.principal.line.pull π
    let gO : 𝓞 (P.E s) →+* 𝓞 (P.E s) := New.Arakelov.ringOfIntegersMap g.toRingHom
    let hM : ModuleObj (𝓞 (P.E s)) A_ℂ :=
      letI := S.action
      inferInstanceAs (ModuleObj (𝓞 (P.E s)) ((Over.pullback (complexBase TM.K.val.toRingHom)).obj S.principal.group))
    ∃ (m_pol : ℕ) (e : A_ℂ ≅ A_ℂ),
      m_pol ≠ 0 ∧
      @IsLinear _ A_ℂ A_ℂ _ _ (𝓞 (P.E s)) _ hM (twistedModuleObj hM gO) e.hom ∧
      Pic.pull e.hom.left (m_pol • L_ℂ.picClass) = m_pol • L_ℂ.picClass := by
  intro A_ℂ π L_ℂ gO hM
  obtain ⟨_, d, J, _, N, hN, emb, upper⟩ := powers
  have fibrePar : Pic.ParallelogramLaw (A := A_ℂ) L_ℂ.picClass := by
    let _ := S.action
    let _ := hM
    let base := New.Variety.isGroupBaseChange_counit (complexBase TM.K.val.toRingHom)
      (A := S.principal.group) (O := 𝓞 (P.E s))
    intro T x y
    have hpoint (z : T ⟶ A_ℂ) :
        Pic.atPoint (A := A_ℂ) (T := T) L_ℂ.picClass z =
          Pic.atPoint (A := S.principal.group)
            (T := (Over.map (complexBase TM.K.val.toRingHom)).obj T)
            S.principal.line.picClass (base.pointEquiv z) := base.atPoint_picClass_pull z
    simp only [hpoint, map_add, map_sub, map_zero]
    exact S.parallelogram (base.pointEquiv x) (base.pointEquiv y)
  have parN : Pic.ParallelogramLaw (A := A_ℂ) N.picClass := by
    intro T x y
    rw [hN]
    simpa only [Pic.atPoint, map_nsmul, nsmul_add, smul_comm (2 : ℕ) d] using
      congrArg (d • ·) (fibrePar x y)
  obtain ⟨B, χ, θ, H, pos⟩ := S.uniformisation.appell_humbert emb parN
  let _ : IsPosRiemann B := pos
  obtain ⟨_, L_up, _, T_up, _, hL_up, ⟨HL⟩, hRT⟩ := upper
  have comp : (N.pow (d + 1)).picClass = (L_up.pow d).picClass := by
    rw [LineBundle.picClass_pow, LineBundle.picClass_pow, hN, hL_up, smul_smul, smul_smul, Nat.mul_comm]
  have Hlat : HasThetaCoords (realLattice (P.E s) Unit) (atGeneric (O := ℂ) S.uniformisation.expMap) N B χ θ :=
    S.lattice ▸ H
  have periods := S.uniformisation.atGeneric_add_of_mem
  rw [S.lattice] at periods
  have forms := ((Hlat.pow (d + 1)).riemannForm_eq_of_isFrame (HL.pow d)
    (LineBundle.picClass_eq_iff.mp comp).choose_spec S.uniformisation.holomorphicAt periods).1
  have polarized : B.riemannForm = d • (fockForm (P.Φ s × Unit)).riemannForm := by
    have hm : (d + 1) • B.riemannForm = (d + 1) • (d • (fockForm (P.Φ s × Unit)).riemannForm) := by
      simpa only [map_nsmul, hRT, smul_smul, Nat.mul_comm d (d + 1)] using forms
    apply LinearMap.ext₂
    intro x y
    have he := congrArg (fun R : LinearMap.BilinForm ℝ (P.Φ s × Unit → ℂ) ↦ R x y) hm
    simp only [LinearMap.smul_apply, nsmul_eq_mul] at he ⊢
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)) he
  have hd_ne : d ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at polarized
    obtain ⟨τ₀⟩ : Nonempty (P.Φ s) := inferInstance
    have hpos := pos.riemannForm_pos (Pi.single (τ₀, ()) (1 : ℂ)) (by
      intro hz; simpa using congrFun hz (τ₀, ()))
    rw [polarized] at hpos
    simp at hpos
  -- Helper constructing the polarized endomorphism for any `h : Gal(P.E s / P.F)` together with
  -- `Pic.pull φ.left ((2 * d) • L_ℂ.picClass) = (2 * d) • L_ℂ.picClass`!
  have build (h : Gal(P.E s / P.F)) :
      let a := (P.galOfSubgroup s).symm h
      let perm : Equiv.Perm (P.Φ s × Unit) := (MulAction.toPerm a).prodCongr (Equiv.refl Unit)
      let Q : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
        (LinearMap.pi (fun i ↦ LinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s × Unit ↦ ℂ) (perm i))).toContinuousLinearMap
      ∃ φ : A_ℂ ⟶ A_ℂ, IsAdditive φ ∧
        (∀ z, S.uniformisation.expMap z ≫ φ = S.uniformisation.expMap (Q z)) ∧
        Pic.pull φ.left ((2 * d) • L_ℂ.picClass) = (2 * d) • L_ℂ.picClass := by
    intro a perm Q
    have ha : P.galOfSubgroup s a = h := (P.galOfSubgroup s).apply_symm_apply h
    have image (r : Unit → P.E s) : Q (realImage r) = realImage (fun i ↦ h (r i)) := by
      funext i
      change realImage r (a • i.1, i.2) = realImage (fun i ↦ h (r i)) _
      simp only [realImage_apply, WeilData.val_scaleIdele_fst, P.phi_smul, ha,
        Parameters.weilData_j_eq, h.commutes]
    have lattice (l) (hl : l ∈ S.uniformisation.lattice) : Q l ∈ S.uniformisation.lattice := by
      rw [S.lattice] at hl ⊢
      obtain ⟨r, hr, rfl⟩ := mem_realLattice.mp hl
      refine mem_realLattice.mpr ⟨_, ?_, (image r).symm⟩
      intro i
      exact ha ▸ P.finiteImage_galOfSubgroup_mem (s := s) a (hr i)
    have iso (x y : P.Φ s × Unit → ℂ) : fockForm _ (Q x) (Q y) = fockForm _ x y :=
      Equiv.sum_comp perm (fun i ↦ star (x i) * y i)
    have form (x y) : B.riemannForm (Q x) (Q y) = B.riemannForm x y := by
      rw [polarized]
      simp only [LinearMap.smul_apply, riemannForm_def, iso]
    -- Apply `exists_hom_of_hasThetaCoords` on `N.pow 2` (retaining its 4th component `hcls`!)
    let S2 := N.pow 2
    have emb' := emb.pow (by decide : 2 ≠ 0)
    have par' : S2.picClass.ParallelogramLaw := by
      intro T x y
      simpa only [S2, LineBundle.picClass_pow, Pic.atPoint, map_nsmul, nsmul_add] using
        congrArg ((2 : ℕ) • ·) (parN x y)
    have H' := H.pow 2
    let B' : RealComplexForm (P.Φ s × Unit → ℂ) := (2 : ℕ) • B
    let ξ := χ ^ 2
    let t := S.uniformisation.expMap.comp Q.toAddMonoidHom
    have base_t (z : P.Φ s × Unit → ℂ) : atGeneric S.uniformisation.expMap (Q z) = atGeneric t z ≫ (𝟙 A_ℂ.left) := by
      change (S.uniformisation.expMap (Q z)).left = (S.uniformisation.expMap (Q z)).left ≫ 𝟙 A_ℂ.left
      exact (Category.comp_id _).symm
    have pulled := H'.pull Q base_t lattice
    have form' : RealComplexForm.riemannForm (B'.pullForm Q) = B'.riemannForm := by
      apply LinearMap.ext₂
      intro x y
      simp [B', riemannForm_pullForm, form]
    have hsq_char (l : P.Φ s × Unit → ℂ) (hl : l ∈ S.uniformisation.lattice) : χ l ^ 2 = 1 := by
      let minus := -ContinuousLinearMap.id ℂ (P.Φ s × Unit → ℂ)
      have bneg (z) : atGeneric S.uniformisation.expMap (minus z) =
          atGeneric S.uniformisation.expMap z ≫ (-𝟙 A_ℂ).left := by
        change (S.uniformisation.expMap (-z)).left = (S.uniformisation.expMap z).left ≫ (-𝟙 A_ℂ).left
        rw [map_neg, ← Over.comp_left, AddGrpObj.comp_neg, Category.comp_id]
      have eq : (N.pull (-𝟙 A_ℂ).left).picClass = N.picClass := by
        have h1 := parN.isSymmetric (𝟙 A_ℂ)
        rw [← Pic.pull_picClass]
        simpa only [Pic.atPoint, Over.id_left, Pic.pull_id] using h1
      have G := H.pull minus bneg (fun l h ↦ S.uniformisation.lattice.neg_mem h)
      have he := (G.riemannForm_eq_of_isFrame H (LineBundle.picClass_eq_iff.mp eq).choose_spec
        S.uniformisation.holomorphicAt S.uniformisation.atGeneric_add_of_mem).2.1 l hl
      change χ (-l) = χ l at he
      have h0 := H.isAppellHumbert.semicharacter 0 S.uniformisation.lattice.zero_mem 0
        S.uniformisation.lattice.zero_mem
      have hz : χ 0 = 1 := by
        simp at h0
        exact mul_left_cancel₀ (H.isAppellHumbert.ne_zero S.uniformisation.lattice.zero_mem)
          (h0.symm.trans (mul_one _).symm)
      have hi := H.isAppellHumbert.semicharacter l hl (-l) (S.uniformisation.lattice.neg_mem hl)
      simpa [hz, he, sq] using hi.symm
    have hchar (l : P.Φ s × Unit → ℂ) (hl : l ∈ S.uniformisation.lattice) : (ξ ∘ Q) l = ξ l := by
      simp only [ξ, Function.comp_apply, Pi.pow_apply, hsq_char l hl, hsq_char (Q l) (lattice l hl)]
    obtain ⟨θ', data⟩ : ∃ θ', HasThetaCoords S.uniformisation.lattice (atGeneric t) S2 (1 • B') (ξ ^ 1) θ' := by
      rw [one_smul, pow_one]
      exact ⟨_, pulled.isLinearSystem, H'.isAppellHumbert,
        fun i ↦ pulled.isAppellHumbert.exp_mul_mem_thetaSpace H'.isAppellHumbert form' hchar
          (pulled.mem_thetaSpace i),
        fun z ↦ (H'.hasFieldCoords (Q z)).smul (by simp)⟩
    let _ : IsPosRiemann B' := (inferInstance : IsPosRiemann B).nsmul (by decide : 2 ≠ 0)
    obtain ⟨n, hn, kill⟩ := H'.isAppellHumbert.exists_nsmul_mem_of_mem_dualLattice
    obtain ⟨φ, hφ, read, hcls⟩ := exists_hom_of_hasThetaCoords (s' := t) S.uniformisation H'
      (fun l hl ↦ (S.uniformisation.eq_zero_iff (Q l)).mp (lattice l hl))
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn) : IsUnit (n : ℂ))
      (fun v hv ↦ ⟨kill v hv, exists_translationLift_of_thetaCoords S.uniformisation H' par' v hv⟩)
      emb' emb' par' par' data
    have hpol : Pic.pull φ.left ((2 * d) • L_ℂ.picClass) = (2 * d) • L_ℂ.picClass := by
      have hS2 : S2.picClass = (2 * d) • L_ℂ.picClass := by
        rw [LineBundle.picClass_pow, hN, smul_smul]
      rw [one_smul, hS2] at hcls
      exact hcls
    exact ⟨φ, hφ, read, hpol⟩
  -- Build `φ` for `g` and `ψ` for `g⁻¹`, verify `φ ≫ ψ = 𝟙`, `ψ ≫ φ = 𝟙`, and `g`-linearity on `ComplexPoint A_ℂ`!
  obtain ⟨φ, hφ_add, hφ_exp, hφ_pol⟩ := build g
  obtain ⟨ψ, hψ_add, hψ_exp, _⟩ := build g.symm
  let _ := hφ_add
  let _ := hψ_add
  have hpts := isSeparatingFamily_atGeneric_of_surjective (A := A_ℂ)
    (Function.surjective_id (α := ComplexPoint A_ℂ))
  rw [atGeneric_eq] at hpts
  have hgg' : g * g.symm = 1 := AlgEquiv.ext fun x ↦ g.apply_symm_apply x
  have hg'g : g.symm * g = 1 := AlgEquiv.ext fun x ↦ g.symm_apply_apply x
  have hφψ : φ ≫ ψ = 𝟙 A_ℂ := hpts.hom_ext fun x ↦ by
    obtain ⟨z, rfl⟩ := S.uniformisation.surjective x
    dsimp only [id]
    rw [← Category.assoc, hφ_exp z, hψ_exp, Category.comp_id]
    congr 1
    funext ⟨τ, u⟩
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply, LinearMap.proj_apply,
      Equiv.prodCongr_apply, MulAction.toPerm_apply, Equiv.refl_apply, Prod.map_apply,
      smul_smul, ← map_mul, hgg', map_one, one_smul]
  have hψφ : ψ ≫ φ = 𝟙 A_ℂ := hpts.hom_ext fun x ↦ by
    obtain ⟨z, rfl⟩ := S.uniformisation.surjective x
    dsimp only [id]
    rw [← Category.assoc, hψ_exp z, hφ_exp, Category.comp_id]
    congr 1
    funext ⟨τ, u⟩
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply, LinearMap.proj_apply,
      Equiv.prodCongr_apply, MulAction.toPerm_apply, Equiv.refl_apply, Prod.map_apply,
      smul_smul, ← map_mul, hg'g, map_one, one_smul]
  -- Prove `g`-semilinearity on `A_ℂ`: `(a • 𝟙 A_ℂ) ≫ φ = φ ≫ (gO a • 𝟙 A_ℂ)`!
  have hlin : @IsLinear _ A_ℂ A_ℂ _ _ (𝓞 (P.E s)) _ hM (twistedModuleObj hM gO) φ := by
    refine @IsLinear.mk _ A_ℂ A_ℂ _ _ (𝓞 (P.E s)) _ hM (twistedModuleObj hM gO) φ hφ_add fun a ↦ ?_
    refine hpts.hom_ext fun x ↦ ?_
    obtain ⟨z, rfl⟩ := S.uniformisation.surjective x
    dsimp only [id]
    let _ := hM
    have hsmul_exp (b : 𝓞 (P.E s)) (v : P.Φ s × Unit → ℂ) :
        S.uniformisation.expMap (cmActionFock (P.E s) Unit b v) =
          b • S.uniformisation.expMap v := by
      let _ := S.action
      let bc := New.Variety.isGroupBaseChange_counit (complexBase TM.K.val.toRingHom)
        (A := S.principal.group) (O := 𝓞 (P.E s))
      apply bc.pointEquiv.injective
      change markedExpMap (M := S.principal.model S.parallelogram) S.uniformisation
          (cmActionFock (P.E s) Unit b v) = bc.pointEquiv (b • S.uniformisation.expMap v)
      have h1 := S.cm_marked b v
      have h2 := bc.pointEquiv.map_smul b (S.uniformisation.expMap v)
      exact h1.trans h2.symm
    have hQ_cm : (fun i : P.Φ s × Unit ↦ cmActionFock (P.E s) Unit a z
        (((P.galOfSubgroup s).symm g) • i.1, i.2)) =
        cmActionFock (P.E s) Unit (gO a)
          (fun i : P.Φ s × Unit ↦ z (((P.galOfSubgroup s).symm g) • i.1, i.2)) := by
      funext i
      change Φ (((P.galOfSubgroup s).symm g) • i.1) (a : P.E s) *
          z (((P.galOfSubgroup s).symm g) • i.1, i.2) =
        Φ i.1 (g (a : P.E s)) * z (((P.galOfSubgroup s).symm g) • i.1, i.2)
      rw [P.phi_smul, (P.galOfSubgroup s).apply_symm_apply]
    have hL : S.uniformisation.expMap z ≫ ((a • 𝟙 A_ℂ) ≫ φ) =
        S.uniformisation.expMap (cmActionFock (P.E s) Unit (gO a)
          (fun i : P.Φ s × Unit ↦ z (((P.galOfSubgroup s).symm g) • i.1, i.2))) := by
      rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id, ← hsmul_exp a z, hφ_exp, ← hQ_cm]
      rfl
    have hR : S.uniformisation.expMap z ≫ (gO a • φ) =
        S.uniformisation.expMap (cmActionFock (P.E s) Unit (gO a)
          (fun i : P.Φ s × Unit ↦ z (((P.galOfSubgroup s).symm g) • i.1, i.2))) := by
      rw [ModuleObj.comp_smul, hφ_exp z, ← hsmul_exp (gO a)]
      rfl
    exact hL.trans hR.symm
  exact ⟨2 * d, ⟨φ, ψ, hφψ, hψφ⟩, mul_ne_zero two_ne_zero hd_ne, hlin, hφ_pol⟩

end ComplexGaloisAut

/-! ## §4. Descent of the Polarized `g`-Semilinear Automorphism to a Number Field `L ≥ TM.K` -/

section NumberFieldDescent

/-- Every line bundle on a compact scheme is isomorphic in `Pic` to a finite-cover subbundle. -/
private lemma exists_fintype_lineBundle_picClass_eq {X : Scheme.{0}} [CompactSpace X]
    {ι : Type} (L : LineBundle X ι) :
    ∃ (s : Finset ι) (L' : LineBundle X s), L'.picClass = L.picClass := by
  have hcov : (Set.univ : Set X) ⊆ ⋃ i : ι, (L.opens i : Set X) := by
    intro x _
    have hx : x ∈ (⨆ i : ι, L.opens i : X.Opens) := by rw [L.cover]; trivial
    exact Set.mem_iUnion.2 (TopologicalSpace.Opens.mem_iSup.1 hx)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ (L.opens i : Set X))
    (fun i ↦ (L.opens i).isOpen) hcov
  let L' : LineBundle X s :=
    { opens := fun i ↦ L.opens i.1
      transition := fun i j ↦ L.transition i.1 j.1
      cover := by
        apply le_antisymm le_top
        intro x _
        obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨i, hi⟩, hxi⟩
      regular := fun i j ↦ L.regular i.1 j.1
      transition_self := fun i ↦ L.transition_self i.1
      transition_trans := fun i j k ↦ L.transition_trans i.1 j.1 k.1 }
  exact ⟨s, L', (LineBundle.picClass_eq_of_le Subtype.val (fun _ ↦ le_rfl) (by intros; rfl)).symm⟩

/-- Canonical `O`-linear isomorphism between any two `IsGroupBaseChange`s of the same `O`-module
object `A` along the same base morphism `b`. -/
private def isoOfIsGroupBaseChange {S T : Scheme.{0}} {b : S ⟶ T} {O : Type} [Ring O]
    {A : Over T} [AddObj A] [ModuleObj O A]
    {X Y : Over S} [AddObj X] [ModuleObj O X] [AddObj Y] [ModuleObj O Y]
    {p : (Over.map b).obj X ⟶ A} {q : (Over.map b).obj Y ⟶ A}
    (hp : IsGroupBaseChange (R := O) b p) (hq : IsGroupBaseChange (R := O) b q) :
    X ≅ Y where
  hom := Over.homMk (hq.isPullback.lift p.left X.hom p.w) (hq.isPullback.lift_snd _ _ _)
  inv := Over.homMk (hp.isPullback.lift q.left Y.hom q.w) (hp.isPullback.lift_snd _ _ _)
  hom_inv_id := Over.OverMorphism.ext (hp.isPullback.hom_ext
    (by simp [Category.assoc, hq.isPullback.lift_fst, hp.isPullback.lift_fst])
    (by simp [Category.assoc, hq.isPullback.lift_snd, hp.isPullback.lift_snd]))
  inv_hom_id := Over.OverMorphism.ext (hq.isPullback.hom_ext
    (by simp [Category.assoc, hp.isPullback.lift_fst, hq.isPullback.lift_fst])
    (by simp [Category.assoc, hp.isPullback.lift_snd, hq.isPullback.lift_snd]))

private lemma isoOfIsGroupBaseChange_hom_comp {S T : Scheme.{0}} {b : S ⟶ T} {O : Type} [Ring O]
    {A : Over T} [AddObj A] [ModuleObj O A]
    {X Y : Over S} [AddObj X] [ModuleObj O X] [AddObj Y] [ModuleObj O Y]
    {p : (Over.map b).obj X ⟶ A} {q : (Over.map b).obj Y ⟶ A}
    (hp : IsGroupBaseChange (R := O) b p) (hq : IsGroupBaseChange (R := O) b q) :
    (isoOfIsGroupBaseChange hp hq).hom.left ≫ q.left = p.left :=
  hq.isPullback.lift_fst _ _ _

private lemma isoOfIsGroupBaseChange_inv_comp {S T : Scheme.{0}} {b : S ⟶ T} {O : Type} [Ring O]
    {A : Over T} [AddObj A] [ModuleObj O A]
    {X Y : Over S} [AddObj X] [ModuleObj O X] [AddObj Y] [ModuleObj O Y]
    {p : (Over.map b).obj X ⟶ A} {q : (Over.map b).obj Y ⟶ A}
    (hp : IsGroupBaseChange (R := O) b p) (hq : IsGroupBaseChange (R := O) b q) :
    (isoOfIsGroupBaseChange hp hq).inv.left ≫ p.left = q.left :=
  hp.isPullback.lift_fst _ _ _

private lemma isLinear_isoOfIsGroupBaseChange_hom {S T : Scheme.{0}} {b : S ⟶ T} {O : Type} [Ring O]
    {A : Over T} [AddObj A] [ModuleObj O A]
    {X Y : Over S} [AddObj X] [ModuleObj O X] [AddObj Y] [ModuleObj O Y]
    {p : (Over.map b).obj X ⟶ A} {q : (Over.map b).obj Y ⟶ A}
    (hp : IsGroupBaseChange (R := O) b p) (hq : IsGroupBaseChange (R := O) b q) :
    IsLinear (R := O) (isoOfIsGroupBaseChange hp hq).hom := by
  let e := isoOfIsGroupBaseChange hp hq
  have hcomp {U : Over S} (x : U ⟶ X) : hq.pointEquiv (x ≫ e.hom) = hp.pointEquiv x := by
    ext1
    change (x.left ≫ e.hom.left) ≫ q.left = x.left ≫ p.left
    rw [Category.assoc, isoOfIsGroupBaseChange_hom_comp hp hq]
  have hadd : IsAdditive e.hom := by
    apply isAdditive_of_universal
    apply hq.pointEquiv.injective
    rw [hcomp, hp.pointEquiv.map_add, hq.pointEquiv.map_add, hcomp, hcomp]
  refine @IsLinear.mk _ X Y _ _ O _ _ _ e.hom hadd fun c ↦ ?_
  apply hq.pointEquiv.injective
  rw [hcomp, hp.pointEquiv.map_smul, hq.pointEquiv.map_smul, ← Category.id_comp e.hom, hcomp]

/-- **Zariski specialization of a finitely generated `K`-subalgebra of `ℂ` to a number field
`L : IntermediateField ℚ ℂ` containing `K`:**
Uses a maximal ideal `𝔪` of `R` (so `R ⧸ 𝔪` is finite over `K`, hence a number field) and
`IsAlgClosed.lift` to embed `R ⧸ 𝔪` into `ℂ` fixing `K`. -/
private lemma exists_intermediateField_hom_of_fg {K : IntermediateField ℚ ℂ} [NumberField K]
    {R : Type} [CommRing R] [Nontrivial R] [Algebra K R] [Algebra.FiniteType K R] :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (inc : K ≤ L) (q : R →+* L),
      q.comp (algebraMap K R) = (IntermediateField.inclusion inc).toRingHom := by
  let _ : Algebra ℚ R := (algebraMap K R).comp (algebraMap ℚ K) |>.toAlgebra
  have : IsScalarTower ℚ K R :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hK_ft : Algebra.FiniteType ℚ K := inferInstance
  have hR_ft_Q : Algebra.FiniteType ℚ R := hK_ft.trans inferInstance
  obtain ⟨𝔪, _⟩ := Ideal.exists_maximal R
  let L₀ := R ⧸ 𝔪
  let _ : Field L₀ := Ideal.Quotient.field 𝔪
  have hL₀_ft_Q : Algebra.FiniteType ℚ L₀ :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ 𝔪) (Ideal.Quotient.mkₐ_surjective ℚ 𝔪)
  have hL₀_fin : Module.Finite ℚ L₀ := finite_of_finite_type_of_isJacobsonRing ℚ L₀
  have hL₀_fin_K : FiniteDimensional K L₀ := Module.Finite.of_restrictScalars_finite ℚ K L₀
  have _ : Algebra.IsAlgebraic K L₀ := Algebra.IsAlgebraic.of_finite K L₀
  let ψ : L₀ →ₐ[K] ℂ := IsAlgClosed.lift
  let ψQ : L₀ →ₐ[ℚ] ℂ := ψ.restrictScalars ℚ
  let L : IntermediateField ℚ ℂ := ψQ.fieldRange
  let e : L₀ ≃ₐ[ℚ] L := AlgEquiv.ofInjectiveField ψQ
  have hL_nf : NumberField L :=
    { to_charZero := inferInstance
      to_finiteDimensional := e.toLinearEquiv.finiteDimensional }
  have inc : K ≤ L := fun x hx ↦ ⟨algebraMap K L₀ ⟨x, hx⟩, by
    change ψ (algebraMap K L₀ ⟨x, hx⟩) = x
    rw [ψ.commutes]
    rfl⟩
  let q : R →+* L := e.toRingHom.comp (Ideal.Quotient.mk 𝔪)
  refine ⟨L, hL_nf, inc, q, ?_⟩
  ext x
  change (ψ (algebraMap K L₀ x) : ℂ) = (x : ℂ)
  rw [ψ.commutes]
  rfl

/-- **Pullback of a `g`-semilinear isomorphism between abelian schemes preserves `IsLinear`.** -/
private lemma isLinear_pullback_map {S T : Scheme.{0}} (b : S ⟶ T) {O : Type} [Ring O]
    {A : Over T} [AddObj A] (hM : ModuleObj O A) (gO : O →+* O)
    (f : A ⟶ A) (hf : @IsLinear _ A A _ _ O _ hM (twistedModuleObj hM gO) f) :
    let A' := (Over.pullback b).obj A
    let hM' : ModuleObj O A' :=
      letI := hM
      inferInstanceAs (ModuleObj O ((Over.pullback b).obj A))
    @IsLinear _ A' A' _ _ O _ hM' (twistedModuleObj hM' gO) ((Over.pullback b).map f) := by
  intro A' hM'
  let _ := hM
  let _ := hM'
  let bc := New.Variety.isGroupBaseChange_counit (O := O) (A := A) b
  have hnat {U : Over S} (x : U ⟶ A') :
      bc.pointEquiv (x ≫ (Over.pullback b).map f) = bc.pointEquiv x ≫ f := by
    ext1
    change (x.left ≫ pullback.map _ _ _ _ f.left (𝟙 S) (𝟙 T) (by simp) (by simp)) ≫
      pullback.fst A.hom b = (x.left ≫ pullback.fst A.hom b) ≫ f.left
    rw [Category.assoc, pullback.lift_fst, Category.assoc]
  have hadd : IsAdditive ((Over.pullback b).map f) := by
    let _ : IsAdditive f := hf.toIsAddMonHom
    apply isAdditive_of_universal
    apply bc.pointEquiv.injective
    rw [hnat, bc.pointEquiv.map_add, add_comp, bc.pointEquiv.map_add, hnat, hnat]
  refine @IsLinear.mk _ A' A' _ _ O _ hM' (twistedModuleObj hM' gO) ((Over.pullback b).map f) hadd ?_
  intro a
  apply bc.pointEquiv.injective
  have h1 : bc.pointEquiv ((a • 𝟙 A') ≫ (Over.pullback b).map f) =
      (a • bc.pointEquiv (𝟙 A')) ≫ f := by
    rw [hnat, bc.pointEquiv.map_smul]
  have h2 : bc.pointEquiv (gO a • (Over.pullback b).map f) =
      gO a • (bc.pointEquiv (𝟙 A') ≫ f) := by
    rw [bc.pointEquiv.map_smul, ← Category.id_comp ((Over.pullback b).map f), hnat]
  change bc.pointEquiv ((a • 𝟙 A') ≫ (Over.pullback b).map f) =
    bc.pointEquiv (gO a • (Over.pullback b).map f)
  rw [h1, h2]
  have hsmul : (a • 𝟙 A) ≫ f = gO a • f := hf.smul_id_comp a
  calc (a • bc.pointEquiv (𝟙 A')) ≫ f
      = bc.pointEquiv (𝟙 A') ≫ (a • 𝟙 A) ≫ f := by simp [← Category.assoc]
    _ = bc.pointEquiv (𝟙 A') ≫ (gO a • f) := by rw [hsmul]
    _ = gO a • (bc.pointEquiv (𝟙 A') ≫ f) := by simp

/-- **Number-field descent of the polarized `g`-semilinear Galois automorphism:**
Spreads the complex automorphism `e_ℂ` and the trivialization frame of
`e_ℂ^*(m_pol • L_ℂ) ⊗ (m_pol • L_ℂ)⁻¹` to a finitely generated `TM.K`-subalgebra `R₂ ⊂ ℂ`
via `LinearModelCoefficients.exists_linear_comparison_coefficients` and
`FrameModelCoefficients.exists_frame_coefficients`, then specializes at a maximal ideal of `R₂`
(Zariski's lemma) and embeds the resulting number field into `ℂ` over `TM.K` via `IsAlgClosed.lift`! -/
theorem exists_numberField_polarized_galois_aut
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (g : Gal(P.E s / P.F)) :
    let gO : 𝓞 (P.E s) →+* 𝓞 (P.E s) := New.Arakelov.ringOfIntegersMap g.toRingHom
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (inc : TM.K ≤ L) (m_pol : ℕ),
      m_pol ≠ 0 ∧
      let bL := specMap (IntermediateField.inclusion inc).toRingHom ≫
        New.Arakelov.genericBase TM.K
      let A_L_gen := (Over.pullback bL).obj S.principal.group
      let π_L := ((Over.mapPullbackAdj bL).counit.app S.principal.group).left
      let L_gen := S.principal.line.pull π_L
      let hM : ModuleObj (𝓞 (P.E s)) A_L_gen :=
        letI := S.action
        inferInstanceAs (ModuleObj (𝓞 (P.E s)) ((Over.pullback bL).obj S.principal.group))
      ∃ e : A_L_gen ≅ A_L_gen,
        @IsLinear _ A_L_gen A_L_gen _ _ (𝓞 (P.E s)) _ hM (twistedModuleObj hM gO) e.hom ∧
        Pic.pull e.hom.left (m_pol • L_gen.picClass) = m_pol • L_gen.picClass := by
  classical
  intro gO
  let A := S.principal.group
  let _ : ModuleObj (𝓞 (P.E s)) A := S.action
  let bK := New.Arakelov.genericBase TM.K
  let A_K := (Over.pullback bK).obj A
  let π_K := pullback.fst A.hom bK
  let L_K := S.principal.line.pull π_K
  let hM_K : ModuleObj (𝓞 (P.E s)) A_K :=
    inferInstanceAs (ModuleObj (𝓞 (P.E s)) ((Over.pullback bK).obj A))
  let A_ℂ := (Over.pullback (complexBase TM.K.val.toRingHom)).obj A
  let π_ℂ := ((Over.mapPullbackAdj (complexBase TM.K.val.toRingHom)).counit.app A).left
  let hM_ℂ : ModuleObj (𝓞 (P.E s)) A_ℂ :=
    inferInstanceAs (ModuleObj (𝓞 (P.E s)) ((Over.pullback (complexBase TM.K.val.toRingHom)).obj A))
  -- Step 1: Complex polarized `g`-semilinear automorphism `e_ℂ` from §3.
  obtain ⟨m_pol, e_ℂ, hm_pol, he_ℂ_lin, hpol_ℂ⟩ := exists_polarized_galois_aut_complex S powers g
  -- Step 2: Factor `complexBase TM.K.val.toRingHom = specMap TM.K.val.toRingHom ≫ bK`
  -- and apply `exists_linear_comparison_coefficients` over `D = E = TM.K`, `Ω = ℂ`.
  have hcomp_ℂ : specMap TM.K.val.toRingHom ≫ bK = complexBase TM.K.val.toRingHom :=
    New.Arakelov.specMap_comp_genericBase TM.K.val.toRingHom
  have hbc_ℂ := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A)
    (complexBase TM.K.val.toRingHom)
  obtain ⟨p_ℂ, hp_ℂ, hp_ℂ_fac⟩ := factor_linear_base_change (O := 𝓞 (P.E s))
    (specMap TM.K.val.toRingHom) bK hcomp_ℂ hbc_ℂ
  -- Build the `g`-twisted base change `q_ℂ : A_ℂ → A_K` (from `hM_ℂ` to `twistedModuleObj hM_K gO`).
  have hq_ℂ : @IsGroupBaseChange _ _ (specMap TM.K.val.toRingHom) A_K _ (𝓞 (P.E s)) _
      (twistedModuleObj hM_K gO) A_ℂ _ hM_ℂ
      ((Over.map (specMap TM.K.val.toRingHom)).map e_ℂ.hom ≫ p_ℂ) :=
    @IsGroupBaseChange.mk _ _ (specMap TM.K.val.toRingHom) A_K _ (𝓞 (P.E s)) _
      (twistedModuleObj hM_K gO) A_ℂ _ hM_ℂ _
      (by
        have sq : IsPullback e_ℂ.hom.left A_ℂ.hom A_ℂ.hom (𝟙 _) :=
          IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Over.w]⟩
        simpa only [Over.comp_left, Over.map_map_left, Category.id_comp] using
          sq.paste_horiz hp_ℂ.isPullback)
      (fun {Y} ↦
        @IsLinearMap.mk (𝓞 (P.E s)) _ _ _ _ _ (hM_ℂ.homModule Y)
          ((twistedModuleObj hM_K gO).homModule ((Over.map (specMap TM.K.val.toRingHom)).obj Y)) _
          (fun x y ↦ by
            change (Over.map _).map (x + y) ≫ (Over.map _).map e_ℂ.hom ≫ p_ℂ =
              (Over.map _).map x ≫ (Over.map _).map e_ℂ.hom ≫ p_ℂ +
              (Over.map _).map y ≫ (Over.map _).map e_ℂ.hom ≫ p_ℂ
            let _ : IsAdditive e_ℂ.hom := he_ℂ_lin.toIsAddMonHom
            rw [← Category.assoc, ← Functor.map_comp, add_comp, hp_ℂ.linear.map_add]
            simp only [Functor.map_comp, Category.assoc])
          (fun a x ↦ by
            change (Over.map _).map (a • x) ≫ (Over.map _).map e_ℂ.hom ≫ p_ℂ =
              gO a • ((Over.map _).map x ≫ (Over.map _).map e_ℂ.hom ≫ p_ℂ)
            have hsmul_id : (a • 𝟙 A_ℂ) ≫ e_ℂ.hom = gO a • e_ℂ.hom := he_ℂ_lin.smul_id_comp a
            have hsmul : (a • x) ≫ e_ℂ.hom = gO a • (x ≫ e_ℂ.hom) := by
              calc (a • x) ≫ e_ℂ.hom = x ≫ (a • 𝟙 A_ℂ) ≫ e_ℂ.hom := by
                    rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id]
                _ = x ≫ (gO a • e_ℂ.hom) := by rw [hsmul_id]
                _ = gO a • (x ≫ e_ℂ.hom) := by rw [ModuleObj.comp_smul]
            rw [← Category.assoc, ← Functor.map_comp, hsmul, hp_ℂ.linear.map_smul,
              Functor.map_comp, Category.assoc]))
  obtain ⟨s₁, hs₁⟩ := @exists_linear_comparison_coefficients TM.K TM.K ℂ (𝓞 (P.E s)) _ _ _ _
    TM.K.val.toRingHom TM.K.val.toRingHom A_K A_K inferInstance hM_K inferInstance
    (twistedModuleObj hM_K gO) A_ℂ _ hM_ℂ p_ℂ
    ((Over.map (specMap TM.K.val.toRingHom)).map e_ℂ.hom ≫ p_ℂ) hp_ℂ hq_ℂ
  -- Step 3: Adjoin `s₁` to `TM.K` to form a finitely generated `TM.K`-subalgebra `R₁ ⊂ ℂ`.
  let R₁ := Algebra.adjoin TM.K (s₁ : Set ℂ)
  have hR₁_fg : R₁.FG := Subalgebra.fg_adjoin_finset s₁
  have hR₁_ft : Algebra.FiniteType TM.K R₁ := (Subalgebra.fg_iff_finiteType R₁).1 hR₁_fg
  have hR₁_noeth : IsNoetherianRing R₁ := Algebra.FiniteType.isNoetherianRing TM.K R₁
  obtain ⟨e₁, he₁_lin_raw, u₁, hu₁, hu₁_p, hu₁_q⟩ := hs₁ R₁ R₁.val.toRingHom
    (algebraMap TM.K R₁) (algebraMap TM.K R₁) Subtype.val_injective
    R₁.val.comp_algebraMap R₁.val.comp_algebraMap
    (fun x hx ↦ ⟨⟨x, Algebra.subset_adjoin hx⟩, rfl⟩)
  let b₁ := specMap (algebraMap TM.K R₁)
  let H₁ := (Over.pullback b₁).obj A_K
  let π₁ := pullback.fst A_K.hom b₁
  let hM_H₁ : ModuleObj (𝓞 (P.E s)) H₁ := inferInstance
  have he₁_lin : @IsLinear _ H₁ H₁ _ _ (𝓞 (P.E s)) _ hM_H₁ (twistedModuleObj hM_H₁ gO) e₁.hom := by
    refine @IsLinear.mk _ H₁ H₁ _ _ (𝓞 (P.E s)) _ hM_H₁ (twistedModuleObj hM_H₁ gO)
      e₁.hom he₁_lin_raw.toIsAddMonHom fun a ↦ ?_
    have hraw := he₁_lin_raw.smul_id_comp a
    have hbc₁ := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A_K) b₁
    apply hbc₁.pointEquiv.injective
    have h1 := congrArg (fun f : H₁ ⟶ H₁ ↦ hbc₁.pointEquiv f) hraw
    simpa only [hbc₁.pointEquiv.map_smul] using h1
  -- Step 4: Replace `L_K` by a finite-cover representative `L_K_fin` on compact `A_K.left`,
  -- form `N₁ = ((L₁^m_pol).pull e₁) ⊗ (L₁^m_pol)⁻¹`, and spread its frame over `R₂ ≥ R₁`.
  have : CompactSpace A_K.left := QuasiCompact.compactSpace_of_compactSpace A_K.hom
  obtain ⟨ι_fin, L_K_fin, hL_K_fin⟩ := exists_fintype_lineBundle_picClass_eq L_K
  let L₁ := L_K_fin.pull π₁
  let N₁ := ((L₁.pow m_pol).pull e₁.hom.left).mul (L₁.pow m_pol).inv
  have hN₁_pull_zero : (N₁.pull u₁.left).picClass = 0 := by
    have hL₁_pull : ((L₁.pull u₁.left)).picClass = (S.principal.line.pull π_ℂ).picClass := by
      change Pic.pull u₁.left (Pic.pull π₁ L_K_fin.picClass) = _
      rw [hL_K_fin, ← Pic.pull_comp, hu₁_p, ← Pic.pull_picClass, ← Pic.pull_comp, hp_ℂ_fac,
        Pic.pull_picClass]
    have he₁_pull : ((L₁.pull e₁.hom.left).pull u₁.left).picClass =
        Pic.pull e_ℂ.hom.left (S.principal.line.pull π_ℂ).picClass := by
      rw [← LineBundle.pull_comp, ← LineBundle.pull_comp, Category.assoc, hu₁_q]
      change Pic.pull (e_ℂ.hom.left ≫ p_ℂ.left) L_K_fin.picClass = _
      rw [hL_K_fin, ← Pic.pull_picClass, Pic.pull_comp, ← Pic.pull_comp π_K p_ℂ.left, hp_ℂ_fac,
        Pic.pull_picClass]
    have h1 : (((L₁.pow m_pol).pull e₁.hom.left).pull u₁.left).picClass =
        m_pol • Pic.pull e_ℂ.hom.left (S.principal.line.pull π_ℂ).picClass := by
      rw [← Pic.pull_picClass, ← Pic.pull_picClass, LineBundle.picClass_pow, map_nsmul, map_nsmul,
        Pic.pull_picClass, Pic.pull_picClass, he₁_pull]
    have h2 : (((L₁.pow m_pol).inv).pull u₁.left).picClass =
        -(m_pol • (S.principal.line.pull π_ℂ).picClass) := by
      rw [← Pic.pull_picClass, show ((L₁.pow m_pol).inv).picClass = -((L₁.pow m_pol).picClass) from rfl,
        map_neg, LineBundle.picClass_pow, map_nsmul, Pic.pull_picClass, hL₁_pull]
    change (((L₁.pow m_pol).pull e₁.hom.left).pull u₁.left).picClass +
      (((L₁.pow m_pol).inv).pull u₁.left).picClass = 0
    rw [h1, h2, ← map_nsmul, hpol_ℂ, add_neg_cancel]
  obtain ⟨f_frame, hf_frame⟩ := LineBundle.exists_isFrame_of_picClass_eq_zero hN₁_pull_zero
  have : LocallyOfFiniteType H₁.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd A_K.hom b₁))
  have : IsLocallyNoetherian H₁.left := LocallyOfFiniteType.isLocallyNoetherian H₁.hom
  have : CompactSpace H₁.left := QuasiCompact.compactSpace_of_compactSpace H₁.hom
  have : IsNoetherian H₁.left := {}
  have : Flat H₁.hom := inferInstanceAs (Flat (pullback.snd A_K.hom b₁))
  have : IsSeparated H₁.hom := inferInstanceAs (IsSeparated (pullback.snd A_K.hom b₁))
  let _ : Algebra R₁ ℂ := R₁.val.toRingHom.toAlgebra
  have hcomp_R₁ : specMap (algebraMap R₁ ℂ) = specMap R₁.val.toRingHom := rfl
  obtain ⟨R₂, hR₂_fg, g_frame, hg_frame, _⟩ :=
    exists_frame_coefficients H₁.hom N₁ A_ℂ.hom u₁.left hu₁.isPullback f_frame hf_frame
  -- Step 5: Zariski specialization of the finitely generated `TM.K`-algebra `R₂` to a number field
  -- `L : IntermediateField ℚ ℂ` with `TM.K ≤ L`!
  let _ : Algebra TM.K R₂ := ((algebraMap R₁ R₂).comp (algebraMap TM.K R₁)).toAlgebra
  have : IsScalarTower TM.K R₁ R₂ := IsScalarTower.of_algebraMap_eq' rfl
  have hR₂_ft_K : Algebra.FiniteType TM.K R₂ :=
    hR₁_ft.trans ((Subalgebra.fg_iff_finiteType R₂).1 hR₂_fg)
  obtain ⟨L, hL_nf, inc, q_L, hq_L_K⟩ :=
    exists_intermediateField_hom_of_fg (K := TM.K) (R := R₂)
  -- Step 6: Pull back `(e₁, g_frame)` along `R₁ → R₂ → L` and transport to `A_L_gen`.
  let b₂ := specMap (algebraMap R₁ R₂)
  let H₂ := (Over.pullback b₂).obj H₁
  let e₂ : H₂ ≅ H₂ := (Over.pullback b₂).mapIso e₁
  have he₂_lin := isLinear_pullback_map b₂ hM_H₁ gO e₁.hom he₁_lin
  let π₂ := pullback.fst H₁.hom b₂
  have hpol_H₂ : Pic.pull e₂.hom.left (m_pol • (L₁.pull π₂).picClass) =
      m_pol • (L₁.pull π₂).picClass := by
    have hiso_pow : (((L₁.pow m_pol).pull e₁.hom.left).pull π₂).picClass =
        ((L₁.pow m_pol).pull π₂).picClass :=
      LineBundle.picClass_eq_iff.2 ⟨g_frame, hg_frame⟩
    have hcomm : e₂.hom.left ≫ π₂ = π₂ ≫ e₁.hom.left := pullback.lift_fst _ _ _
    have h1 : (((L₁.pow m_pol).pull e₁.hom.left).pull π₂).picClass =
        Pic.pull e₂.hom.left (m_pol • (L₁.pull π₂).picClass) := by
      rw [← Pic.pull_picClass, ← Pic.pull_picClass, ← Pic.pull_comp, ← hcomm, Pic.pull_comp,
        LineBundle.picClass_pow, map_nsmul, map_nsmul, Pic.pull_picClass, ← map_nsmul]
    have h2 : ((L₁.pow m_pol).pull π₂).picClass = m_pol • (L₁.pull π₂).picClass := by
      rw [← Pic.pull_picClass, LineBundle.picClass_pow, map_nsmul, Pic.pull_picClass]
    rw [h1, h2] at hiso_pow
    exact hiso_pow
  let b_q := specMap q_L
  let H_L := (Over.pullback b_q).obj H₂
  let e_HL : H_L ≅ H_L := (Over.pullback b_q).mapIso e₂
  let hM_H₂ : ModuleObj (𝓞 (P.E s)) H₂ :=
    letI := hM_H₁
    inferInstanceAs (ModuleObj (𝓞 (P.E s)) ((Over.pullback b₂).obj H₁))
  have he_HL_lin : @IsLinear _ H_L H_L _ _ (𝓞 (P.E s)) _
      (letI := hM_H₂; inferInstanceAs (ModuleObj (𝓞 (P.E s)) ((Over.pullback b_q).obj H₂)))
      (twistedModuleObj (letI := hM_H₂; inferInstanceAs (ModuleObj (𝓞 (P.E s)) ((Over.pullback b_q).obj H₂))) gO)
      e_HL.hom :=
    isLinear_pullback_map b_q hM_H₂ gO ((Over.pullback b₂).map e₁.hom) he₂_lin
  let π_HL := pullback.fst H₂.hom b_q
  have hpol_HL : Pic.pull e_HL.hom.left (m_pol • ((L₁.pull π₂).pull π_HL).picClass) =
      m_pol • ((L₁.pull π₂).pull π_HL).picClass := by
    have hcomm : e_HL.hom.left ≫ π_HL = π_HL ≫ e₂.hom.left := pullback.lift_fst _ _ _
    rw [← Pic.pull_picClass, ← map_nsmul, ← Pic.pull_comp, hcomm, Pic.pull_comp, hpol_H₂]
  -- Identify `H_L` with `A_L_gen = (Over.pullback (specMap inc ≫ bK)).obj A` via `IsGroupBaseChange`!
  let bL := specMap (IntermediateField.inclusion inc).toRingHom ≫ bK
  let A_L_gen := (Over.pullback bL).obj A
  have hb_eq : b_q ≫ b₂ ≫ b₁ ≫ bK = bL := by
    have h1 : b_q ≫ b₂ ≫ b₁ = specMap (IntermediateField.inclusion inc).toRingHom := by
      simp only [b_q, b₂, b₁, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
    rw [← Category.assoc, ← Category.assoc, Category.assoc b_q, h1]
  have hbc_q := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := H₂) b_q
  have hbc_2 := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := H₁) b₂
  have hbc_1 := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A_K) b₁
  have hbc_K := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) bK
  obtain ⟨r₁, hr₁, hr₁_eq⟩ := compose_linear_base_changes (O := 𝓞 (P.E s)) rfl hbc_1 hbc_K
  obtain ⟨r₂, hr₂, hr₂_eq⟩ := compose_linear_base_changes (O := 𝓞 (P.E s)) rfl hbc_2 hr₁
  obtain ⟨r_L, hr_L, hr_L_eq⟩ := compose_linear_base_changes (O := 𝓞 (P.E s))
    (by simpa only [Category.assoc] using hb_eq) hbc_q hr₂
  have hbc_AL := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) bL
  let iso_L : H_L ≅ A_L_gen := isoOfIsGroupBaseChange hr_L hbc_AL
  have hiso_L_lin : IsLinear (R := 𝓞 (P.E s)) iso_L.hom :=
    isLinear_isoOfIsGroupBaseChange_hom hr_L hbc_AL
  have hiso_L_inv_lin : IsLinear (R := 𝓞 (P.E s)) iso_L.inv :=
    isLinear_isoOfIsGroupBaseChange_hom hbc_AL hr_L
  have hiso_fac : iso_L.inv.left ≫ r_L.left =
      ((Over.mapPullbackAdj bL).counit.app A).left :=
    isoOfIsGroupBaseChange_inv_comp hr_L hbc_AL
  let e_AL : A_L_gen ≅ A_L_gen := iso_L.symm ≪≫ e_HL ≪≫ iso_L
  have he_AL_lin :
      @IsLinear _ A_L_gen A_L_gen _ _ (𝓞 (P.E s)) _
        (inferInstance : ModuleObj (𝓞 (P.E s)) A_L_gen)
        (twistedModuleObj (inferInstance : ModuleObj (𝓞 (P.E s)) A_L_gen) gO) e_AL.hom := by
    let hM_AL : ModuleObj (𝓞 (P.E s)) A_L_gen := inferInstance
    have hadd_AL : IsAdditive e_AL.hom := by
      let _ : IsAdditive e_HL.hom := he_HL_lin.toIsAddMonHom
      let _ : IsAdditive iso_L.inv := hiso_L_inv_lin.toIsAddMonHom
      let _ : IsAdditive iso_L.hom := hiso_L_lin.toIsAddMonHom
      apply isAdditive_of_universal
      let p1 := CartesianMonoidalCategory.fst A_L_gen A_L_gen
      let p2 := CartesianMonoidalCategory.snd A_L_gen A_L_gen
      change (p1 + p2) ≫ (iso_L.inv ≫ e_HL.hom ≫ iso_L.hom) =
        p1 ≫ (iso_L.inv ≫ e_HL.hom ≫ iso_L.hom) + p2 ≫ (iso_L.inv ≫ e_HL.hom ≫ iso_L.hom)
      calc (p1 + p2) ≫ (iso_L.inv ≫ e_HL.hom ≫ iso_L.hom)
          = ((p1 + p2) ≫ iso_L.inv) ≫ (e_HL.hom ≫ iso_L.hom) := by simp only [Category.assoc]
        _ = (p1 ≫ iso_L.inv + p2 ≫ iso_L.inv) ≫ (e_HL.hom ≫ iso_L.hom) := by rw [add_comp]
        _ = ((p1 ≫ iso_L.inv + p2 ≫ iso_L.inv) ≫ e_HL.hom) ≫ iso_L.hom := by
              rw [Category.assoc]
        _ = ((p1 ≫ iso_L.inv) ≫ e_HL.hom + (p2 ≫ iso_L.inv) ≫ e_HL.hom) ≫ iso_L.hom := by
              rw [add_comp]
        _ = p1 ≫ (iso_L.inv ≫ e_HL.hom ≫ iso_L.hom) + p2 ≫ (iso_L.inv ≫ e_HL.hom ≫ iso_L.hom) := by
              rw [add_comp]; simp only [Category.assoc]
    refine @IsLinear.mk _ A_L_gen A_L_gen _ _ (𝓞 (P.E s)) _ hM_AL
      (twistedModuleObj hM_AL gO) e_AL.hom hadd_AL fun a ↦ ?_
    change (a • 𝟙 A_L_gen) ≫ iso_L.inv ≫ e_HL.hom ≫ iso_L.hom =
      gO a • (iso_L.inv ≫ e_HL.hom ≫ iso_L.hom)
    have hHL_id : (a • 𝟙 H_L) ≫ e_HL.hom = gO a • e_HL.hom := he_HL_lin.smul_id_comp a
    have hHL_comp : (a • iso_L.inv) ≫ e_HL.hom = gO a • (iso_L.inv ≫ e_HL.hom) := by
      calc (a • iso_L.inv) ≫ e_HL.hom = iso_L.inv ≫ (a • 𝟙 H_L) ≫ e_HL.hom := by
            simp [← Category.assoc]
        _ = iso_L.inv ≫ (gO a • e_HL.hom) := by rw [hHL_id]
        _ = gO a • (iso_L.inv ≫ e_HL.hom) := by simp
    calc (a • 𝟙 A_L_gen) ≫ iso_L.inv ≫ e_HL.hom ≫ iso_L.hom
        = ((a • 𝟙 A_L_gen) ≫ iso_L.inv) ≫ e_HL.hom ≫ iso_L.hom := by rw [← Category.assoc]
      _ = (a • iso_L.inv) ≫ e_HL.hom ≫ iso_L.hom := by rw [hiso_L_inv_lin.smul_id_comp]
      _ = ((a • iso_L.inv) ≫ e_HL.hom) ≫ iso_L.hom := by rw [Category.assoc]
      _ = (gO a • (iso_L.inv ≫ e_HL.hom)) ≫ iso_L.hom := by rw [hHL_comp]
      _ = gO a • (iso_L.inv ≫ e_HL.hom ≫ iso_L.hom) := by
            rw [hiso_L_lin.smul_comp, Category.assoc]
  have hL_eq : (S.principal.line.pull ((Over.mapPullbackAdj bL).counit.app A).left).picClass =
      Pic.pull iso_L.inv.left ((L₁.pull π₂).pull π_HL).picClass := by
    rw [← hiso_fac, ← Pic.pull_picClass, Pic.pull_comp]
    congr 1
    rw [hr_L_eq, hr₂_eq, hr₁_eq]
    change Pic.pull (π_HL ≫ π₂ ≫ π₁ ≫ π_K) S.principal.line.picClass =
      (((L_K_fin.pull π₁).pull π₂).pull π_HL).picClass
    simp only [← Pic.pull_picClass, Pic.pull_comp, hL_K_fin]
    rfl
  have hpol_AL : Pic.pull e_AL.hom.left
      (m_pol • (S.principal.line.pull ((Over.mapPullbackAdj bL).counit.app A).left).picClass) =
      m_pol • (S.principal.line.pull ((Over.mapPullbackAdj bL).counit.app A).left).picClass := by
    rw [hL_eq]
    change Pic.pull ((iso_L.inv.left ≫ e_HL.hom.left) ≫ iso_L.hom.left)
      (m_pol • Pic.pull iso_L.inv.left ((L₁.pull π₂).pull π_HL).picClass) = _
    rw [← map_nsmul, Pic.pull_comp, ← Pic.pull_comp iso_L.inv.left iso_L.hom.left,
      show iso_L.hom.left ≫ iso_L.inv.left = 𝟙 H_L.left from congrArg Over.Hom.left iso_L.hom_inv_id,
      Pic.pull_id, Pic.pull_comp, hpol_HL]
  exact ⟨L, hL_nf, inc, m_pol, hm_pol, e_AL, he_AL_lin, hpol_AL⟩

end NumberFieldDescent

/-! ## §5. Unconditional Within-Row `hμ_const` (All Totally Real `k`) & Full `hμ_const` (`k = ℚ`) -/

section UnconditionalWithinRow

/-- **Primitivity of coordinate eigenlines is preserved under arbitrary number-field base change:**
Immediate corollary of `New.Arakelov.single_mem_lieLattice_baseChange_iff`. -/
private lemma primitive_eigenline_baseChange_of_extension
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {A : Over (Spec (of (𝓞 K)))} [AddObj A] {A' : Over (Spec (of (𝓞 L)))} [AddObj A']
    {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O A']
    {p : (Over.map (New.Arakelov.intBase K L)).obj A' ⟶ A}
    (hp : IsGroupBaseChange (R := O) (New.Arakelov.intBase K L) p)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    {ι : Type} [Fintype ι] [DecidableEq ι] {U : A.left.Opens} {w : ι → Γ(A.left, U)}
    {m : O → Matrix ι ι (of K)} (hw : IsLieChart A (New.Arakelov.genericBase K) U w m)
    {i : ι} (hprim : ∀ c : K, c • Pi.single i (1 : K) ∈ New.Arakelov.lieLattice A w ↔ IsIntegral ℤ c)
    (c : L) :
    c • Pi.single i (1 : L) ∈ New.Arakelov.lieLattice A' (New.pullChart p w) ↔
      IsIntegral ℤ c := by
  have hsingle (R : Type) [Semiring R] (x : R) : x • (Pi.single i (1 : R) : ι → R) = Pi.single i x := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  rw [hsingle L c, New.Arakelov.single_mem_lieLattice_baseChange_iff hp hsm hw i c]
  have hset : {d : K | (Pi.single i d : ι → K) ∈ New.Arakelov.lieLattice A w} =
      {d : K | IsIntegral ℤ d} := by
    ext d
    change (Pi.single i d : ι → K) ∈ New.Arakelov.lieLattice A w ↔ IsIntegral ℤ d
    rw [← hsingle K d, hprim d]
  rw [hset]
  constructor
  · intro hc
    refine Submodule.span_induction ?_ isIntegral_zero (fun _ _ _ _ ha hb ↦ ha.add hb)
      (fun r _ _ hx ↦ (r.2 : IsIntegral ℤ (r : L)).mul hx) hc
    rintro _ ⟨d, hd, rfl⟩
    exact hd.map (algebraMap K L).toIntAlgHom
  · intro hc
    have h1 : (1 : L) ∈ algebraMap K L '' {d : K | IsIntegral ℤ d} :=
      ⟨(1 : K), isIntegral_one, map_one _⟩
    let r : 𝓞 L := ⟨c, hc⟩
    have hmem : r • (1 : L) ∈ Submodule.span (𝓞 L)
        (algebraMap K L '' {d : K | IsIntegral ℤ d}) :=
      Submodule.smul_mem _ r (Submodule.subset_span h1)
    have hrc : r • (1 : L) = c := mul_one c
    exact hrc ▸ hmem

/-- **Unconditional within-row `hμ_const` on `MarkedPrincipalCMStage` (ALL totally real `k`):**
For EVERY totally real number field `k`, EVERY `P : Parameters k`, EVERY stage `s`, and EVERY
`MarkedPrincipalCMStage P s TM.K` equipped with `(powers, hw, dual, hprim)` (ZERO extra isogeny
or Galois assumptions!), the actual CM-action scale table
`μ η τ = Real.log (‖(S.reciprocityWeil powers hw dual η.toRingHom).scale τ‖ ^ 2)` has EQUAL
embedding averages at any two CM embeddings `τ₁, τ₂ ∈ P.Φ s` in the same `k`-row
(`P.placeRow s τ₁ = P.placeRow s τ₂`). -/
theorem avg_log_scale_withinRow_eq
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (New.Arakelov.genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    (hprim : ∀ (τ : P.Φ s) (c : TM.K),
      c • Pi.single τ (1 : TM.K) ∈ New.Arakelov.lieLattice S.principal.group w ↔ IsIntegral ℤ c)
    {τ₁ τ₂ : P.Φ s} (hrow : P.placeRow s τ₁ = P.placeRow s τ₂) :
    let μ (η : TM.K →ₐ[ℚ] ℂ) (τ : P.Φ s) :=
      Real.log (‖(S.reciprocityWeil powers hw dual η.toRingHom).scale τ‖ ^ 2)
    avgOverComplexEmbs TM.K (fun η ↦ μ η τ₁) = avgOverComplexEmbs TM.K (fun η ↦ μ η τ₂) := by
  classical
  intro μ
  -- Step 1: Extract `u : P.galSubgroup s` with `u • τ₁ = τ₂` (§1).
  obtain ⟨u, rfl⟩ := (placeRow_eq_iff_exists_galSubgroup_smul P s τ₁ τ₂).1 hrow
  let g : Gal(P.E s / P.F) := P.galOfSubgroup s u
  let gO : 𝓞 (P.E s) →+* 𝓞 (P.E s) := New.Arakelov.ringOfIntegersMap g.toRingHom
  -- Step 2: Descend the polarized `g`-semilinear automorphism to a number field `L ≥ TM.K` (§4).
  obtain ⟨L, hL_nf, inc, m_pol, hm_pol, e_AL, he_AL_lin, hpol_AL⟩ :=
    exists_numberField_polarized_galois_aut S powers g
  let _ : NumberField L := hL_nf
  let _ : Algebra TM.K L := (IntermediateField.inclusion inc).toRingHom.toAlgebra
  have hinc_alg : algebraMap TM.K L = (IntermediateField.inclusion inc).toRingHom := rfl
  let A := S.principal.group
  let _ : ModuleObj (𝓞 (P.E s)) A := S.action
  let bL := specMap (IntermediateField.inclusion inc).toRingHom ≫ New.Arakelov.genericBase TM.K
  let A_L_gen := (Over.pullback bL).obj A
  let A_L := (Over.pullback (New.Arakelov.intBase TM.K L)).obj A
  let p_L : (Over.map (New.Arakelov.intBase TM.K L)).obj A_L ⟶ A :=
    (Over.mapPullbackAdj (New.Arakelov.intBase TM.K L)).counit.app A
  have hbc_L := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A)
    (New.Arakelov.intBase TM.K L)
  let hM_AL : ModuleObj (𝓞 (P.E s)) A_L := inferInstance
  let hM_gen : ModuleObj (𝓞 (P.E s)) A_L_gen := inferInstance
  -- Factor `bL = genericBase L ≫ intBase TM.K L` to get `p_gen : A_L_gen → A_L`
  -- and twisted `q_gen = e_AL.hom ≫ p_gen : A_L_gen → A_L^{(g)}`.
  have hbL_eq : New.Arakelov.genericBase L ≫ New.Arakelov.intBase TM.K L = bL := by
    simp only [bL, New.Arakelov.genericBase, New.Arakelov.intBase, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    rfl
  have hbc_bL := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) bL
  obtain ⟨p_gen, hp_gen, hp_gen_fac⟩ := factor_linear_base_change (O := 𝓞 (P.E s))
    (New.Arakelov.genericBase L) (New.Arakelov.intBase TM.K L) hbL_eq hbc_bL
  have hq_gen : @IsGroupBaseChange _ _ (New.Arakelov.genericBase L) A_L _ (𝓞 (P.E s)) _
      (twistedModuleObj hM_AL gO) A_L_gen _ hM_gen
      ((Over.map (New.Arakelov.genericBase L)).map e_AL.hom ≫ p_gen) :=
    @IsGroupBaseChange.mk _ _ (New.Arakelov.genericBase L) A_L _ (𝓞 (P.E s)) _
      (twistedModuleObj hM_AL gO) A_L_gen _ hM_gen _
      (by
        have sq : IsPullback e_AL.hom.left A_L_gen.hom A_L_gen.hom (𝟙 _) :=
          IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Over.w]⟩
        simpa only [Over.comp_left, Over.map_map_left, Category.id_comp] using
          sq.paste_horiz hp_gen.isPullback)
      (fun {Y} ↦
        @IsLinearMap.mk (𝓞 (P.E s)) _ _ _ _ _ (hM_gen.homModule Y)
          ((twistedModuleObj hM_AL gO).homModule ((Over.map (New.Arakelov.genericBase L)).obj Y)) _
          (fun x y ↦ by
            change (Over.map _).map (x + y) ≫ (Over.map _).map e_AL.hom ≫ p_gen =
              (Over.map _).map x ≫ (Over.map _).map e_AL.hom ≫ p_gen +
              (Over.map _).map y ≫ (Over.map _).map e_AL.hom ≫ p_gen
            let _ : IsAdditive e_AL.hom := he_AL_lin.toIsAddMonHom
            rw [← Category.assoc, ← Functor.map_comp, add_comp, hp_gen.linear.map_add]
            simp only [Functor.map_comp, Category.assoc])
          (fun a x ↦ by
            change (Over.map _).map (a • x) ≫ (Over.map _).map e_AL.hom ≫ p_gen =
              gO a • ((Over.map _).map x ≫ (Over.map _).map e_AL.hom ≫ p_gen)
            have hsmul_id : (a • 𝟙 A_L_gen) ≫ e_AL.hom = gO a • e_AL.hom := he_AL_lin.smul_id_comp a
            have hsmul : (a • x) ≫ e_AL.hom = gO a • (x ≫ e_AL.hom) := by
              calc (a • x) ≫ e_AL.hom = x ≫ (a • 𝟙 A_L_gen) ≫ e_AL.hom := by
                    rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id]
                _ = x ≫ (gO a • e_AL.hom) := by rw [hsmul_id]
                _ = gO a • (x ≫ e_AL.hom) := by rw [ModuleObj.comp_smul]
            rw [← Category.assoc, ← Functor.map_comp, hsmul, hp_gen.linear.map_smul,
              Functor.map_comp, Category.assoc]))
  -- Step 3: Pull back the dual Lie chart `w` to `w_L = pullChart p_L w` on `A_L` and extract
  -- the integral unit `u_unit : (𝓞 L)ˣ` via `exists_unit_genTangentEquiv_single_of_diagonal_primitive`.
  let w_L := New.pullChart p_L w
  have hw_L : IsLieChart A_L (New.Arakelov.genericBase L) (p_L.left ⁻¹ᵁ U) w_L
      (fun a ↦ (m a).map (ofHom (algebraMap TM.K L))) :=
    New.Arakelov.isLieChart_pullChart hbc_L hw
  have hw_L_tw : letI := twistedModuleObj hM_AL gO
      IsLieChart A_L (New.Arakelov.genericBase L) (p_L.left ⁻¹ᵁ U) w_L
        (fun a ↦ (m (gO a)).map (ofHom (algebraMap TM.K L))) :=
    ⟨hw_L.1, fun C φ t hBase ↦ ⟨(hw_L.2 hBase).1, fun D ψ _ y hy ↦
      ⟨fun a ↦ ((hw_L.2 hBase).2 hy).1 (gO a), ((hw_L.2 hBase).2 hy).2⟩⟩⟩
  have hsm_A : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A.hom := by
    simpa [Fintype.card_prod] using powers.relativeDimension
  have hsm_AL : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A_L.hom :=
    MorphismProperty.of_isPullback hbc_L.isPullback hsm_A
  let χA (a : 𝓞 (P.E s)) (τ : P.Φ s) : L :=
    algebraMap TM.K L (S.cmEmbedding hw dual τ (a : P.E s))
  let χB (a : 𝓞 (P.E s)) (τ : P.Φ s) : L :=
    algebraMap TM.K L (S.cmEmbedding hw dual τ (g (a : P.E s)))
  have hmA (a : 𝓞 (P.E s)) : (m a).map (ofHom (algebraMap TM.K L)) = Matrix.diagonal (χA a) := by
    rw [S.cmEmbedding_matrix_eq hw dual a]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [χA]
    · simp [hij]
  have hmB (a : 𝓞 (P.E s)) : (m (gO a)).map (ofHom (algebraMap TM.K L)) = Matrix.diagonal (χB a) := by
    rw [S.cmEmbedding_matrix_eq hw dual (gO a)]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [χB, gO]; rfl
    · simp [hij]
  have hχ_eq (a : 𝓞 (P.E s)) : χA a (u • τ₁) = χB a τ₁ := by
    apply congrArg (algebraMap TM.K L)
    apply Subtype.ext
    change Φ (u • τ₁) (a : P.E s) = Φ τ₁ (g (a : P.E s))
    exact P.phi_smul s u τ₁ (a : P.E s)
  have hχB_sep (j : P.Φ s) (hj : j ≠ τ₁) : ∃ a : 𝓞 (P.E s), χB a j ≠ χB a τ₁ := by
    by_contra hall
    push Not at hall
    have hO_eq (r : 𝓞 (P.E s)) : Φ j (r : P.E s) = Φ τ₁ (r : P.E s) := by
      let a : 𝓞 (P.E s) := New.Arakelov.ringOfIntegersMap g.symm.toRingHom r
      have hK := (algebraMap TM.K L).injective (hall a)
      have hC := congrArg (fun z : TM.K ↦ (z : ℂ)) hK
      change Φ j (g (g.symm (r : P.E s))) = Φ τ₁ (g (g.symm (r : P.E s))) at hC
      simpa only [AlgEquiv.apply_symm_apply] using hC
    have hΦ_eq : Φ j = Φ τ₁ := RingHom.ext fun x ↦ by
      obtain ⟨r, d, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 (P.E s)) x
      simp only [map_div₀]
      exact congrArg₂ (· / ·) (hO_eq r) (hO_eq d)
    exact hj (by rw [← New.mk_Φ j, ← New.mk_Φ τ₁, hΦ_eq])
  have hprim_L (τ : P.Φ s) (c : L) :
      c • Pi.single τ (1 : L) ∈ New.Arakelov.lieLattice A_L w_L ↔ IsIntegral ℤ c :=
    primitive_eigenline_baseChange_of_extension hbc_L hsm_A hw (hprim τ) c
  obtain ⟨u_unit, hu_eq⟩ :=
    @exists_unit_genTangentEquiv_single_of_diagonal_primitive L _ _ A_L A_L _ _ A_L_gen _
      (𝓞 (P.E s)) _ hM_AL (twistedModuleObj hM_AL gO) hM_gen p_gen
      ((Over.map (New.Arakelov.genericBase L)).map e_AL.hom ≫ p_gen)
      (P.Φ s) (P.Φ s) _ _ _ _ (p_L.left ⁻¹ᵁ U) w_L (p_L.left ⁻¹ᵁ U) w_L
      (fun a ↦ (m a).map (ofHom (algebraMap TM.K L)))
      (fun a ↦ (m (gO a)).map (ofHom (algebraMap TM.K L)))
      inferInstance inferInstance hp_gen hq_gen _ _ hsm_AL hsm_AL hw_L hw_L_tw
      χA χB hmA hmB (u • τ₁) τ₁ hχ_eq hχB_sep (hprim_L (u • τ₁)) (hprim_L τ₁)
  -- Step 4: For EVERY embedding `emb : L →ₐ[ℚ] ℂ`, push `e_AL` to `A_η` and apply
  -- `GenericFibreHeight.fderiv_chart_genPush_eq_mulVec` to compute `homTangent`, then apply §2!
  refine avg_log_scale_eq_of_unit_polarizedPowHom S powers hw dual inc hm_pol u_unit (u • τ₁) τ₁ ?_
  intro emb
  let η : TM.K →+* ℂ := (emb.comp (IntermediateField.inclusion inc)).toRingHom
  let A_η := (Over.pullback (complexBase η)).obj A
  have hcomp_η : specMap emb.toRingHom ≫ bL = complexBase η := by
    simp only [bL, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hbc_η := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) (complexBase η)
  obtain ⟨r_η, hr_η, hr_η_fac⟩ := factor_linear_base_change (O := 𝓞 (P.E s))
    (specMap emb.toRingHom) bL hcomp_η hbc_η
  have hbc_emb := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A_L_gen)
    (specMap emb.toRingHom)
  let iso_η : A_η ≅ (Over.pullback (specMap emb.toRingHom)).obj A_L_gen :=
    isoOfIsGroupBaseChange hr_η hbc_emb
  have hiso_η_lin : IsLinear (R := 𝓞 (P.E s)) iso_η.hom :=
    isLinear_isoOfIsGroupBaseChange_hom hr_η hbc_emb
  have hiso_η_inv_lin : IsLinear (R := 𝓞 (P.E s)) iso_η.inv :=
    isLinear_isoOfIsGroupBaseChange_hom hbc_emb hr_η
  let e_η : (Over.pullback (specMap emb.toRingHom)).obj A_L_gen ≅
      (Over.pullback (specMap emb.toRingHom)).obj A_L_gen :=
    (Over.pullback (specMap emb.toRingHom)).mapIso e_AL
  have he_η_lin := isLinear_pullback_map (specMap emb.toRingHom) hM_gen gO e_AL.hom he_AL_lin
  let f_emb : A_η ⟶ A_η := iso_η.hom ≫ e_η.hom ≫ iso_η.inv
  have hadd_f : IsAdditive f_emb := by
    let _ : IsAdditive e_η.hom := he_η_lin.toIsAddMonHom
    let _ : IsAdditive iso_η.hom := hiso_η_lin.toIsAddMonHom
    let _ : IsAdditive iso_η.inv := hiso_η_inv_lin.toIsAddMonHom
    apply isAdditive_of_universal
    let p1 := CartesianMonoidalCategory.fst A_η A_η
    let p2 := CartesianMonoidalCategory.snd A_η A_η
    change (p1 + p2) ≫ (iso_η.hom ≫ e_η.hom ≫ iso_η.inv) =
      p1 ≫ (iso_η.hom ≫ e_η.hom ≫ iso_η.inv) + p2 ≫ (iso_η.hom ≫ e_η.hom ≫ iso_η.inv)
    calc (p1 + p2) ≫ (iso_η.hom ≫ e_η.hom ≫ iso_η.inv)
        = ((p1 + p2) ≫ iso_η.hom) ≫ (e_η.hom ≫ iso_η.inv) := by simp only [Category.assoc]
      _ = (p1 ≫ iso_η.hom + p2 ≫ iso_η.hom) ≫ (e_η.hom ≫ iso_η.inv) := by rw [add_comp]
      _ = ((p1 ≫ iso_η.hom + p2 ≫ iso_η.hom) ≫ e_η.hom) ≫ iso_η.inv := by rw [Category.assoc]
      _ = ((p1 ≫ iso_η.hom) ≫ e_η.hom + (p2 ≫ iso_η.hom) ≫ e_η.hom) ≫ iso_η.inv := by
            rw [add_comp]
      _ = p1 ≫ (iso_η.hom ≫ e_η.hom ≫ iso_η.inv) + p2 ≫ (iso_η.hom ≫ e_η.hom ≫ iso_η.inv) := by
            rw [add_comp]; simp only [Category.assoc]
  -- Check polarization preservation `Pic.pull f_emb.left (m_pol • L_η) = m_pol • L_η`.
  have hrf_comm : f_emb.left ≫ r_η.left = r_η.left ≫ e_AL.hom.left := by
    have h1 : iso_η.hom.left ≫ pullback.fst A_L_gen.hom (specMap emb.toRingHom) = r_η.left :=
      isoOfIsGroupBaseChange_hom_comp hr_η hbc_emb
    have h2 : iso_η.inv.left ≫ r_η.left = pullback.fst A_L_gen.hom (specMap emb.toRingHom) :=
      isoOfIsGroupBaseChange_inv_comp hr_η hbc_emb
    have h3 : e_η.hom.left ≫ pullback.fst A_L_gen.hom (specMap emb.toRingHom) =
        pullback.fst A_L_gen.hom (specMap emb.toRingHom) ≫ e_AL.hom.left := pullback.lift_fst _ _ _
    change (iso_η.hom.left ≫ e_η.hom.left ≫ iso_η.inv.left) ≫ r_η.left = r_η.left ≫ e_AL.hom.left
    rw [Category.assoc, Category.assoc, h2, h3, ← Category.assoc, h1]
  have hpol_f : Pic.pull f_emb.left (m_pol • (S.principal.line.pull
      ((Over.mapPullbackAdj (complexBase η)).counit.app A).left).picClass) =
      m_pol • (S.principal.line.pull
        ((Over.mapPullbackAdj (complexBase η)).counit.app A).left).picClass := by
    rw [← hr_η_fac, ← Pic.pull_picClass, Pic.pull_comp, ← map_nsmul, ← Pic.pull_comp,
      hrf_comm, Pic.pull_comp, map_nsmul]
    have hpol_AL' : Pic.pull e_AL.hom.left
        (m_pol • (S.principal.line.pull (pullback.fst A.hom bL)).picClass) =
        m_pol • (S.principal.line.pull (pullback.fst A.hom bL)).picClass := hpol_AL
    rw [Pic.pull_picClass, ← map_nsmul, hpol_AL']
  -- Check tangent action via `GenericFibreHeight.fderiv_chart_genPush_eq_mulVec`!
  refine ⟨f_emb, hadd_f, hpol_f, ?_⟩
  let T := (S.reciprocityPeriods powers hw dual η).val
  have hcomp_L : complexBase emb.toRingHom ≫ New.Arakelov.intBase TM.K L = complexBase η := by
    simp only [complexBase, New.Arakelov.intBase, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  obtain ⟨r_Lη, hr_Lη, hr_Lη_fac⟩ := factor_linear_base_change (O := 𝓞 (P.E s))
    (complexBase emb.toRingHom) (New.Arakelov.intBase TM.K L) hcomp_L hbc_η
  have hr_comm_p : r_η.left ≫ p_gen.left = r_Lη.left := by
    apply hbc_L.isPullback.hom_ext
    · change (r_η.left ≫ p_gen.left) ≫ pullback.fst A.hom (New.Arakelov.intBase TM.K L) =
        r_Lη.left ≫ pullback.fst A.hom (New.Arakelov.intBase TM.K L)
      rw [Category.assoc, hp_gen_fac]
      exact hr_η_fac.trans hr_Lη_fac.symm
    · have hp_w : p_gen.left ≫ A_L.hom = A_L_gen.hom ≫ New.Arakelov.genericBase L := p_gen.w
      have hr_w : r_η.left ≫ A_L_gen.hom = A_η.hom ≫ specMap emb.toRingHom := r_η.w
      have hL_w : r_Lη.left ≫ A_L.hom = A_η.hom ≫ complexBase emb.toRingHom := r_Lη.w
      rw [Category.assoc, hp_w, ← Category.assoc, hr_w, Category.assoc,
        New.Arakelov.specMap_comp_genericBase emb.toRingHom, hL_w]
  let e_pts : (P.Φ s → ℂ) →+ (Over.mk (complexBase emb.toRingHom) ⟶ A_L) :=
    (hr_Lη.pointEquiv.toAddMonoidHom).comp T.uniformisation.expMap
  have he_pts_left (v : P.Φ s → ℂ) : (e_pts v).left = (T.uniformisation.expMap v).left ≫ r_Lη.left :=
    rfl
  have he_pts_hol : HolomorphicAt (fun v ↦ (e_pts v).left) 0 :=
    (T.uniformisation.holomorphicAt 0).comp_hom r_Lη.left
  have hpush_eq (v : P.Φ s → ℂ) :
      (@New.Arakelov.complexPush L _ _ A_L A_L _ _ A_L_gen _ (𝓞 (P.E s)) _ hM_AL
        (twistedModuleObj hM_AL gO) hM_gen _ _ hp_gen hq_gen emb.toRingHom (e_pts v)).left =
        (T.uniformisation.expMap v ≫ f_emb).left ≫ r_Lη.left := by
    let x_gen : Over.mk (specMap emb.toRingHom) ⟶ A_L_gen :=
      Over.homMk ((T.uniformisation.expMap v).left ≫ r_η.left) (by
        have hr_w : r_η.left ≫ A_L_gen.hom = A_η.hom ≫ specMap emb.toRingHom := r_η.w
        have hv_w : (T.uniformisation.expMap v).left ≫ A_η.hom = 𝟙 (Spec (of ℂ)) :=
          (T.uniformisation.expMap v).w
        rw [Category.assoc, hr_w, ← Category.assoc, hv_w]
        exact Category.id_comp (specMap emb.toRingHom))
    have hx_push : New.pushPoint p_gen (New.Arakelov.specMap_comp_genericBase emb.toRingHom)
        x_gen = e_pts v := by
      ext1
      change ((T.uniformisation.expMap v).left ≫ r_η.left) ≫ p_gen.left =
        (T.uniformisation.expMap v).left ≫ r_Lη.left
      rw [Category.assoc, hr_comm_p]
    have hlift : New.Arakelov.complexLift hp_gen emb.toRingHom (e_pts v) = x_gen := by
      rw [← hx_push]
      exact (hp_gen.pushAddEquiv (New.Arakelov.specMap_comp_genericBase emb.toRingHom)).symm_apply_apply x_gen
    change (New.Arakelov.complexLift hp_gen emb.toRingHom (e_pts v)).left ≫
        (e_AL.hom.left ≫ p_gen.left) =
      ((T.uniformisation.expMap v).left ≫ f_emb.left) ≫ r_Lη.left
    rw [hlift]
    change ((T.uniformisation.expMap v).left ≫ r_η.left) ≫ e_AL.hom.left ≫ p_gen.left =
      ((T.uniformisation.expMap v).left ≫ f_emb.left) ≫ r_Lη.left
    rw [Category.assoc, ← Category.assoc r_η.left, ← hrf_comm, Category.assoc f_emb.left,
      hr_comm_p, ← Category.assoc]
  have hchain := @New.Arakelov.fderiv_chart_genPush_eq_mulVec L _ _ A_L A_L _ _ A_L_gen _
    (𝓞 (P.E s)) _ hM_AL (twistedModuleObj hM_AL gO) hM_gen _ _ hp_gen hq_gen
    (P.Φ s) (P.Φ s) _ _ (p_L.left ⁻¹ᵁ U) w_L (p_L.left ⁻¹ᵁ U) w_L
    (fun a ↦ (m a).map (ofHom (algebraMap TM.K L)))
    (fun a ↦ (m (gO a)).map (ofHom (algebraMap TM.K L)))
    (P.Φ s → ℂ) _ _ hw_L hw_L_tw emb.toRingHom e_pts he_pts_hol (Pi.single (u • τ₁) 1)
  have hLHS : (fun j ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (w_L j) (of ℂ)
      (@New.Arakelov.complexPush L _ _ A_L A_L _ _ A_L_gen _ (𝓞 (P.E s)) _ hM_AL
        (twistedModuleObj hM_AL gO) hM_gen _ _ hp_gen hq_gen emb.toRingHom (e_pts v)).left) 0
      (Pi.single (u • τ₁) 1)) = T.homTangent η f_emb (Pi.single (u • τ₁) 1) := by
    funext j
    change fderiv ℂ (fun v ↦ PointFn.ofSection (w_L j) (of ℂ)
      (@New.Arakelov.complexPush L _ _ A_L A_L _ _ A_L_gen _ (𝓞 (P.E s)) _ hM_AL
        (twistedModuleObj hM_AL gO) hM_gen _ _ hp_gen hq_gen emb.toRingHom (e_pts v)).left) 0 _ =
      fderiv ℂ (fun v ↦ PointFn.ofSection (w j) (of ℂ)
        ((T.uniformisation.expMap v ≫ f_emb).left ≫
          ((Over.mapPullbackAdj (complexBase η)).counit.app A).left)) 0 _
    have hfn : (fun v ↦ PointFn.ofSection (w_L j) (of ℂ)
        (@New.Arakelov.complexPush L _ _ A_L A_L _ _ A_L_gen _ (𝓞 (P.E s)) _ hM_AL
          (twistedModuleObj hM_AL gO) hM_gen _ _ hp_gen hq_gen emb.toRingHom (e_pts v)).left) =
        fun v ↦ PointFn.ofSection (w j) (of ℂ)
          ((T.uniformisation.expMap v ≫ f_emb).left ≫
            ((Over.mapPullbackAdj (complexBase η)).counit.app A).left) := by
      funext v
      rw [New.ofSection_pull (p := p_L) (w j) (of ℂ), hpush_eq v, Category.assoc]
      change PointFn.ofSection (w j) (of ℂ)
        ((T.uniformisation.expMap v ≫ f_emb).left ≫
          (r_Lη.left ≫ pullback.fst A.hom (New.Arakelov.intBase TM.K L))) = _
      rw [hr_Lη_fac]
    rw [hfn]
  have hRHS_in : (fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (w_L i) (of ℂ) (e_pts v).left) 0
      (Pi.single (u • τ₁) 1)) = Pi.single (u • τ₁) 1 := by
    have h_eq (i : P.Φ s) : (fun v ↦ PointFn.ofSection (w_L i) (of ℂ) (e_pts v).left) =
        fun v ↦ PointFn.ofSection (w i) (of ℂ)
          ((markedExpMap (M := S.principal.model S.parallelogram) T.uniformisation v).left) := by
      funext v
      rw [New.ofSection_pull (p := p_L) (w i) (of ℂ), he_pts_left v, Category.assoc]
      change PointFn.ofSection (w i) (of ℂ)
        ((T.uniformisation.expMap v).left ≫
          (r_Lη.left ≫ pullback.fst A.hom (New.Arakelov.intBase TM.K L))) = _
      rw [hr_Lη_fac]
      rfl
    have hder := T.deriv (Pi.single (u • τ₁) 1)
    rw [Matrix.one_mulVec] at hder
    funext i
    rw [h_eq i]
    exact congrFun hder i
  rw [hLHS, hRHS_in] at hchain
  rw [hchain]
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, LinearMap.toMatrix'_apply]
  have h_j := congrArg (fun v : P.Φ s → L ↦ emb.toRingHom (v j)) hu_eq
  refine h_j.trans ?_
  by_cases hj : j = τ₁
  · subst hj; simp
  · simp [hj]

/-- **UNCONDITIONAL FULL `hμ_const` FOR `k = ℚ`:**
Over `k = ℚ`, every two CM embeddings `τ₁, τ₂ : P.Φ s` lie in the unique `ℚ`-row
(`Subsingleton (InfinitePlace ℚ)`), so `avg_log_scale_withinRow_eq` proves **FULL `hμ_const`**
(`∀ τ₁ τ₂ : P.Φ s`) unconditionally on `MarkedPrincipalCMStage` with ZERO isogeny assumptions! -/
theorem avg_log_scale_rat_const
    {P : Parameters ℚ} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (New.Arakelov.genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    (hprim : ∀ (τ : P.Φ s) (c : TM.K),
      c • Pi.single τ (1 : TM.K) ∈ New.Arakelov.lieLattice S.principal.group w ↔ IsIntegral ℤ c)
    (τ₁ τ₂ : P.Φ s) :
    let μ (η : TM.K →ₐ[ℚ] ℂ) (τ : P.Φ s) :=
      Real.log (‖(S.reciprocityWeil powers hw dual η.toRingHom).scale τ‖ ^ 2)
    avgOverComplexEmbs TM.K (fun η ↦ μ η τ₁) = avgOverComplexEmbs TM.K (fun η ↦ μ η τ₂) :=
  avg_log_scale_withinRow_eq S powers hw dual hprim (Subsingleton.elim _ _)

/-- **Upgraded end-to-end `HasOneSidedConjugateDatum` caller (ALL totally real `k`, ONLY `[k : ℚ]`
row representatives — `h_within` DELETED UNCONDITIONALLY!):**
Discharges ALL within-row equalities automatically via `avg_log_scale_withinRow_eq`, leaving ONLY
`[k : ℚ]` row representatives (`∀ ρ : InfinitePlace k`, independent of stage `s`), with
`ParallelogramLaw`, `(L2)` `h_idx`, stage Faltings height, and each isogeny's `|Nm a|^2 = q^[L:ℚ]`
all discharged automatically! -/
theorem eventually_hasOneSidedConjugateDatum_of_integralPolarizedIsogenies_onlyRowReps
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (New.Arakelov.genericBase T.K) U w m)
          (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
            (fun p ↦ T.s_upper p.1 * x p.1) = x),
          (∀ (τ : P.Φ s) (y : T.K),
            Pi.single τ y ∈ New.Arakelov.lieLattice M.group w ↔
              y ∈ (algebraMap (𝓞 T.K) T.K).range) ∧
          (∀ Q : Ideal (𝓞 T.K), Q.IsMaximal →
            ERH.MarkedCotangent.HasSeparatingRowsAt
              (S.cmEmbedding hw dual) (New.Arakelov.lieLattice M.group w)
              (S.lieLattice_stable hw dual) Q) ∧
          (∃ (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ) (m_pow : ℕ) (_ : 0 < m_pow)
            (e_prod :
              New.Arakelov.iterProd
                ((Over.pullback (New.Arakelov.complexBase T.K.val.toRingHom)).obj M.group)
                (m_pow - 1) ≅
              New.Arakelov.iterProd
                ((Over.pullback (New.Arakelov.complexBase σ_bot)).obj
                  (M_bot.A P.vacuumBottomCMType))
                (Module.finrank P.F (P.E s) * m_pow - 1)),
            IsAdditive e_prod.hom) ∧
          (∃ i₀ : P.Φ s, ∀ ρ : InfinitePlace k, ∃ j : P.Φ s, P.placeRow s j = ρ ∧
            ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (inc : T.K ≤ L)
              (r : Equiv.Perm (L →ₐ[ℚ] ℂ))
              (A_L B_L : Over (Spec (of (𝓞 L)))) (_ : AddObj A_L) (_ : AddObj B_L)
              (_ : ModuleObj (𝓞 (P.E s)) A_L) (_ : ModuleObj (𝓞 (P.E s)) B_L)
              (VA : A_L.left.Opens) (zA : P.Φ s → Γ(A_L.left, VA))
              (mA : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of L))
              (VB : B_L.left.Opens) (zB : P.Φ s → Γ(B_L.left, VB))
              (mB : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of L))
              (_ : IsLieChart A_L (New.Arakelov.genericBase L) VA zA mA)
              (_ : IsLieChart B_L (New.Arakelov.genericBase L) VB zB mB)
              (emb_i₀ : P.E s →+* L),
              (∀ (a : 𝓞 (P.E s)) (τ : P.Φ s),
                (mA a τ i₀ : L) = if τ = i₀ then emb_i₀ (a : P.E s) else 0) ∧
              (∀ (a : 𝓞 (P.E s)) (τ : P.Φ s),
                (mB a τ j : L) = if τ = j then emb_i₀ (a : P.E s) else 0) ∧
              (∀ x : L, (Pi.single i₀ x : P.Φ s → L) ∈ New.Arakelov.lieLattice A_L zA ↔
                x ∈ integralClosure ℤ L) ∧
              (∀ x : L, (Pi.single j x : P.Φ s → L) ∈ New.Arakelov.lieLattice B_L zB ↔
                x ∈ integralClosure ℤ L) ∧
              ∃ (φ : A_L ⟶ B_L) (_ : IsAdditive φ) (c_φ : L) (_ : c_φ ≠ 0)
                (q : ℕ) (_ : q ≠ 0) (𝔨 : Ideal (𝓞 (P.E s))) (_ : 𝔨 ≠ ⊥),
                Ideal.span {(q : 𝓞 (P.E s))} =
                  𝔨 * Ideal.map (ERH.MarkedCMScaleConstancy.starRingEquivO (P.E s)).toRingHom 𝔨 ∧
                (∀ y : Over.mk (New.Arakelov.intDualBase L) ⟶ A_L,
                  New.Arakelov.IsIntegralTangent A_L y →
                  New.Arakelov.lieCoords A_L zA y = Pi.single i₀ 1 →
                  New.Arakelov.lieCoords B_L zB (y ≫ φ) = Pi.single j c_φ) ∧
                (∀ p : ℕ, p.Prime →
                  ∃ (𝔮 : Ideal (𝓞 (P.E s))) (α : 𝓞 (P.E s))
                    (ψ : B_L ⟶ A_L) (_ : IsAdditive ψ)
                    (ψ' : A_L ⟶ B_L) (_ : IsAdditive ψ') (c_ψ c_ψ' : L),
                    p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} ∧
                    φ ≫ ψ = α • 𝟙 A_L ∧ ψ ≫ ψ' = (𝔮.absNorm : 𝓞 (P.E s)) • 𝟙 B_L ∧
                    (∀ (y : Over.mk (New.Arakelov.intDualBase L) ⟶ B_L) (x : L),
                      New.Arakelov.IsIntegralTangent B_L y →
                      New.Arakelov.lieCoords B_L zB y = Pi.single j x →
                      New.Arakelov.lieCoords A_L zA (y ≫ ψ) = Pi.single i₀ (c_ψ * x)) ∧
                    (∀ (y : Over.mk (New.Arakelov.intDualBase L) ⟶ A_L) (x : L),
                      New.Arakelov.IsIntegralTangent A_L y →
                      New.Arakelov.lieCoords A_L zA y = Pi.single i₀ x →
                      New.Arakelov.lieCoords B_L zB (y ≫ ψ') = Pi.single j (c_ψ' * x))) ∧
                (∀ emb : L →ₐ[ℚ] ℂ,
                  let η := (emb.comp (IntermediateField.inclusion inc)).toRingHom
                  let η' := ((r emb).comp (IntermediateField.inclusion inc)).toRingHom
                  ∃ f : (Over.pullback (complexBase η)).obj M.group ⟶
                      (Over.pullback (complexBase η')).obj M.group,
                    IsAdditive f ∧
                    Pic.pull f.left ((D₀ s).line.pull
                      ((Over.mapPullbackAdj (complexBase η')).counit.app M.group).left).picClass =
                      q • ((D₀ s).line.pull
                        ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left).picClass ∧
                    (S.reciprocityPeriods (powers s) hw dual η).val.homTangent η' f (Pi.single i₀ 1) =
                      Pi.single j (emb c_φ)))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  refine eventually_hasOneSidedConjugateDatum_of_integralPolarizedIsogenies_rowReps
    TM D₀ u lat powers hvac M_bot hAvg (s₁ := s₁) fun s hs ↦ ?_
  obtain ⟨action, cm, U, w, m, hw, dual, h_eig, h_rows, h_prod, h_rowReps⟩ := h_geom s hs
  let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
  let S : MarkedPrincipalCMStage P s (TM s).K :=
    ⟨D₀ s, action, law, u s, lat s, cm, (powers s).signedDivisor (lat s) law⟩
  have hprim : ∀ (τ : P.Φ s) (c : (TM s).K),
      c • Pi.single τ (1 : (TM s).K) ∈ New.Arakelov.lieLattice (D₀ s).group w ↔ IsIntegral ℤ c := by
    intro τ c
    have hsingle : c • (Pi.single τ (1 : (TM s).K) : P.Φ s → (TM s).K) = Pi.single τ c := by
      ext j
      by_cases hj : j = τ
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [hsingle]
    exact (h_eig τ c).trans ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hc ↦ ⟨⟨c, hc⟩, rfl⟩⟩
  exact ⟨action, cm, U, w, m, hw, dual, h_eig, h_rows, h_prod,
    fun τ₁ τ₂ hrow ↦ avg_log_scale_withinRow_eq S (powers s) hw dual hprim hrow, h_rowReps⟩

/-- **UNCONDITIONAL `k = ℚ` END-TO-END `HasOneSidedConjugateDatum` CALLER (ZERO ISOGENIES!!):**
For `k = ℚ`, produces `∃ s₀, ∀ s ≥ s₀, ERH.HasOneSidedConjugateDatum P s (TM s).s_upper` directly
from `(D₀, u, lat, powers, hvac, M_bot, hAvg, hw, dual, h_eig, h_rows, e_prod)` with **ZERO
isogeny or `hμ_const` hypotheses at all**! -/
theorem eventually_hasOneSidedConjugateDatum_rat_unconditional
    {P : Parameters ℚ}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (New.Arakelov.genericBase T.K) U w m)
          (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
            (fun p ↦ T.s_upper p.1 * x p.1) = x),
          (∀ (τ : P.Φ s) (y : T.K),
            Pi.single τ y ∈ New.Arakelov.lieLattice M.group w ↔
              y ∈ (algebraMap (𝓞 T.K) T.K).range) ∧
          (∀ Q : Ideal (𝓞 T.K), Q.IsMaximal →
            ERH.MarkedCotangent.HasSeparatingRowsAt
              (S.cmEmbedding hw dual) (New.Arakelov.lieLattice M.group w)
              (S.lieLattice_stable hw dual) Q) ∧
          (∃ (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ) (m_pow : ℕ) (_ : 0 < m_pow)
            (e_prod :
              New.Arakelov.iterProd
                ((Over.pullback (New.Arakelov.complexBase T.K.val.toRingHom)).obj M.group)
                (m_pow - 1) ≅
              New.Arakelov.iterProd
                ((Over.pullback (New.Arakelov.complexBase σ_bot)).obj
                  (M_bot.A P.vacuumBottomCMType))
                (Module.finrank P.F (P.E s) * m_pow - 1)),
            IsAdditive e_prod.hom)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  let law : ∀ s : ℕ, (D₀ s).line.picClass.ParallelogramLaw := fun s ↦
    (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
  have atStage (s : ℕ) : ∃ μ : ((TM s).K →ₐ[ℚ] ℂ) → P.Φ s → ℝ, s₁ ≤ s →
      (∀ i, avgOverComplexEmbs (TM s).K (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (TM s).K μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨action, cm, U, w, m, hw, dual, h_eig, h_rows,
        ⟨σ_bot, m_pow, hm_pow, e_prod, he_prod⟩⟩ := h_geom s hs
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨D₀ s, action, law s, u s, lat s, cm, (powers s).signedDivisor (lat s) (law s)⟩
      let μ (η : (TM s).K →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ :=
        Real.log (‖(S.reciprocityWeil (powers s) hw dual η.toRingHom).scale τ‖ ^ 2)
      have h_fg : (New.Arakelov.lieLattice (D₀ s).group w).FG := by
        let _ : ModuleObj (𝓞 (P.E s)) (D₀ s).group := action
        exact New.Arakelov.lieLattice_fg (powers s).relativeDimension hw
      have h_integ : ∀ i : P.Φ s,
          (Pi.single i 1 : P.Φ s → (TM s).K) ∈ New.Arakelov.lieLattice (D₀ s).group w :=
        fun i ↦ (h_eig i 1).2 ⟨1, map_one _⟩
      have h_idx : 2 * Real.log ((Submodule.span (𝓞 (TM s).K) (Set.range fun i : P.Φ s ↦
          (Pi.single i 1 : P.Φ s → (TM s).K))).toAddSubgroup.relIndex
            (New.Arakelov.lieLattice (D₀ s).group w).toAddSubgroup : ℝ) /
            Module.finrank ℚ (TM s).K =
          ERH.MarkedCotangent.stageDiscrCorrection P s :=
        ERH.MarkedCotangent.h_idx_of_separatingRows P s (S.cmEmbedding hw dual) (fun _ _ ↦ rfl)
          (New.Arakelov.lieLattice (D₀ s).group w) h_fg (S.lieLattice_stable hw dual) h_rows h_eig
      have h_stage : New.Arakelov.faltingsHeight (D₀ s).group =
          (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType :=
        S.faltingsHeight_eq_of_complex_stableProductIso (powers s) M_bot hw dual σ_bot hm_pow
          e_prod he_prod
      obtain ⟨_, raw, det⟩ := S.raw_and_detHeight (powers s) (hvac s) M_bot
        hw dual h_integ h_idx h_stage
      have hprim : ∀ (τ : P.Φ s) (c : (TM s).K),
          c • Pi.single τ (1 : (TM s).K) ∈ New.Arakelov.lieLattice (D₀ s).group w ↔
            IsIntegral ℤ c := by
        intro τ c
        have hsingle : c • (Pi.single τ (1 : (TM s).K) : P.Φ s → (TM s).K) = Pi.single τ c := by
          ext j
          by_cases hj : j = τ
          · subst hj; simp
          · simp [Pi.single_eq_of_ne hj]
        rw [hsingle]
        exact (h_eig τ c).trans ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hc ↦ ⟨⟨c, hc⟩, rfl⟩⟩
      have hμ_const : ∀ τ₁ τ₂ : P.Φ s,
          avgOverComplexEmbs (TM s).K (fun η ↦ μ η τ₁) =
            avgOverComplexEmbs (TM s).K (fun η ↦ μ η τ₂) :=
        fun τ₁ τ₂ ↦ avg_log_scale_rat_const S (powers s) hw dual hprim τ₁ τ₂
      exact ⟨μ, fun _ ↦ ⟨fun i ↦
        ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
          P s M_bot hAvg μ hμ_const det i, raw⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose μ hμ using atStage
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM)
    (fun s ↦ (TM s).K) μ (fun s hs ↦ (hμ s hs).1) (fun s hs ↦ (hμ s hs).2)

end UnconditionalWithinRow

end ERH.MarkedWithinRowConstancy

end
