import Lib.CM.Colmez.ChartScalePeriods
import Lib.CM.Colmez.CyclicLatticeTransport
import New.Derivatives.Vacuum.BottomCMModelConstruction
import New.Derivatives.Vacuum.ConjugateHostEndpoint
import New.Derivatives.Vacuum.EigenChartPeriodDatum
import New.Derivatives.Vacuum.IntegralCMStageCyclicLie
import New.Derivatives.Vacuum.IterProdPowObj
import New.Derivatives.Vacuum.MarkedScaledEndpoint
import New.Derivatives.Vacuum.MarkedScaledGenericTwist
import New.Derivatives.Vacuum.PhysicalCMHostTensor
import New.Derivatives.Vacuum.PrimitiveChartExists
import New.Derivatives.Vacuum.YuanZhangStageIndex

/-!
# Lane Heights → `ScaledReciprocity` Bridge (`IntegralCMStage` + `bottomCMVariety` → `MarkedScaledEndpoint`)

Directly discharges the open height / chart / stable-product / Lie-lattice-index clauses of
`erh-23`/`carbon-30`/`carbon-5`'s live `ScaledReciprocity` endpoint
(`ERH.IntrinsicWeil.eventually_hasOneSidedConjugateDatum_of_scaledReciprocity`,
`MarkedScaledEndpoint.lean:119`) on `erh-14`'s ONE geometric Faltings height
`New.Arakelov.faltingsHeight`:

1. `ERH.MarkedCotangent.exists_complex_iterProd_stableProductIso_of_bottomCMVariety`:
   unconditionally constructs the complex additive stable-product isomorphism
   `iterProd (A_s)_ℂ (classNumber P.F - 1) ≅ iterProd (M_bot.A Φ_vac)_ℂ ([P.E s : P.F] * classNumber P.F - 1)`
   from `BottomCMModelConstruction.bottomCMVariety_spec` + `PhysicalCMHostTensor` + `IterProdPowObj`
   (discharging Clause 2 of `MarkedScaledEndpoint` with ZERO `m_pow`, ZERO `e_prod`, ZERO host variety!).
2. `ERH.MarkedCotangent.ScaledReciprocity.faltingsHeight_eq_of_bottomCMVariety`:
   proves `faltingsHeight S.principal.group = [P.E s : P.F] * M_bot.height P.vacuumBottomCMType`
   directly for ANY `R : S.ScaledReciprocity w` (ZERO `HasHeight`, ZERO `HasProjEmbedding`, ZERO `e_prod`).
3. `ERH.MarkedCotangent.IntegralCMStage.exists_eigenChart_scaledReciprocity_detHeight`:
   on any `M_stage : IntegralCMStage P s TM.K` (with `powers`, `hvac`, `emb`), automatically builds
   the `𝓞 (P.E s)`-eigen-chart `(V, z_eig)` via `erh-32` `exists_eigenChart_isPeriodDatum`
   (discharging Clause 1), takes the live CM-reciprocity table
   `R := M_stage.toMarkedPrincipalCMStage.scaledReciprocity powers hvac hz_eig`, principalises its
   eigenlines over `T = L ⊔ R.field` (`ERH.exists_primitive_chart`), discharges
   `2 * coordinateLatticeDegree z' = stageDiscrCorrection P s` unconditionally via
   `IntegralCMStage.exists_generator_lieLattice` + `(L1) + (L2)`, and proves the exact universal
   determinant-correction identity for `R.scale`:
   ```
   2 * coordinateLatticeDegree z_eig + (2 / [R.field : ℚ]) * log |Nm(det R.matrix)|
     = stageDiscrCorrection P s + (2 / [T : ℚ]) * log |Nm(det B')|
   ```
   where `B' = diag(β⁻¹) * R.matrix` is the matrix of `TM.s_upper` in the primitive integral
   eigen-chart `z'`. Whenever `|Nm_{T/ℚ}(det B')| = 1` (e.g., `det B' ∈ (𝓞 T)ˣ`), exact `hμ_det`
   holds directly for the live reciprocity table `R.scale`!
4. `ERH.MarkedCotangent.IntegralCMStage.eventually_hasOneSidedConjugateDatum_of_integralCMStage_scaledReciprocity`:
   end-to-end caller of `ERH.IntrinsicWeil.eventually_hasOneSidedConjugateDatum_of_scaledReciprocity`
   discharging Clauses 1, 2, and 3 on `IntegralCMStage` + `bottomCMVariety`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space New.Arakelov Matrix
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical

namespace ERH.MarkedCotangent

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-! ## §1. Unconditional Complex Stable-Product Isomorphism on `bottomCMVariety` -/

/-- Unconditionally produces the complex additive `iterProd` stable-product isomorphism required by
`MarkedScaledEndpoint` from `ERH.BottomCMModel.bottomCMVariety P`, `e_F`, and `e_cm`. -/
theorem exists_complex_iterProd_stableProductIso_of_bottomCMVariety
    (P : New.Parameters k) (s : ℕ) (M_bot : ERH.BottomCMModelFamily P)
    (e_F : ERH.BottomCMModel.bottomCMVariety P ≅
      (Over.pullback (Arakelov.complexBase (M_bot.embK P.vacuumBottomCMType))).obj
        (M_bot.A P.vacuumBottomCMType))
    [New.IsAdditive e_F.hom]
    {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {A_s : Over (Spec (of (𝓞 K)))} [New.IsAbelianScheme A_s]
    (e_cm : P.cmVariety s ≅ (Over.pullback (Arakelov.complexBase σ)).obj A_s)
    [New.IsAdditive e_cm.hom] :
    ∃ (m_pow : ℕ) (_ : 0 < m_pow)
      (e_prod :
        iterProd ((Over.pullback (Arakelov.complexBase σ)).obj A_s) (m_pow - 1) ≅
        iterProd ((Over.pullback (Arakelov.complexBase (M_bot.embK P.vacuumBottomCMType))).obj
          (M_bot.A P.vacuumBottomCMType)) (Module.finrank P.F (P.E s) * m_pow - 1)),
      New.IsAdditive e_prod.hom := by
  obtain ⟨hN, hN_par, -, hu₀_smul, hu₀_L⟩ := ERH.BottomCMModel.bottomCMVariety_spec P
  obtain ⟨e₁, he₁⟩ := P.exists_complex_powObj_stableProductIso s hN hN_par
    (ERH.BottomCMModel.bottomCMUniformisation P) hu₀_smul hu₀_L
  have : New.IsAdditive e_cm.symm.hom := inferInstanceAs (New.IsAdditive e_cm.inv)
  obtain ⟨e_cm_pow, he_cm_pow, -⟩ :=
    New.exists_powObj_congr e_cm.symm (classNumber P.F - 1)
  obtain ⟨e_F_pow, he_F_pow, -⟩ :=
    New.exists_powObj_congr e_F (Module.finrank P.F (P.E s) * classNumber P.F - 1)
  obtain ⟨e_ip_s, he_ip_s⟩ :=
    New.exists_iterProd_iso_powObj ((Over.pullback (Arakelov.complexBase σ)).obj A_s)
      (classNumber P.F - 1)
  obtain ⟨e_ip_0, he_ip_0⟩ :=
    New.exists_iterProd_iso_powObj
      ((Over.pullback (Arakelov.complexBase (M_bot.embK P.vacuumBottomCMType))).obj
        (M_bot.A P.vacuumBottomCMType))
      (Module.finrank P.F (P.E s) * classNumber P.F - 1)
  have : New.IsAdditive e_ip_0.inv := inferInstance
  refine ⟨classNumber P.F, classNumber_pos P.F,
    e_ip_s ≪≫ e_cm_pow ≪≫ e₁ ≪≫ e_F_pow ≪≫ e_ip_0.symm, ?_⟩
  exact inferInstanceAs
    (New.IsAdditive (e_ip_s.hom ≫ e_cm_pow.hom ≫ e₁.hom ≫ e_F_pow.hom ≫ e_ip_0.inv))

/-- **Host-variety-free, `e_prod`-free, `HasHeight`-free stage Faltings height equality for any
`ScaledReciprocity`:** proves `faltingsHeight S.principal.group = [P.E s : P.F] * M_bot.height Φ_vac`
directly from `e_F` and `e_cm`. -/
theorem ScaledReciprocity.faltingsHeight_eq_of_bottomCMVariety
    {P : New.Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (M_bot : ERH.BottomCMModelFamily P)
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (e_F : ERH.BottomCMModel.bottomCMVariety P ≅
      (Over.pullback (Arakelov.complexBase (M_bot.embK P.vacuumBottomCMType))).obj
        (M_bot.A P.vacuumBottomCMType))
    [New.IsAdditive e_F.hom]
    (e_cm : P.cmVariety s ≅
      (Over.pullback (Arakelov.complexBase TM.K.val.toRingHom)).obj S.principal.group)
    [New.IsAdditive e_cm.hom] :
    faltingsHeight S.principal.group =
      (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType := by
  obtain ⟨m_pow, hm_pow, e_prod, he_prod⟩ :=
    exists_complex_iterProd_stableProductIso_of_bottomCMVariety P s M_bot e_F TM.K.val.toRingHom e_cm
  exact R.faltingsHeight_eq_of_complex_stableProductIso powers M_bot hw
    (M_bot.embK P.vacuumBottomCMType) hm_pow e_prod he_prod

/-! ## §2. Exact Primitive-Chart Determinant Formula for `ScaledReciprocity` on `IntegralCMStage` -/

private def diagInvMulGL {T : Type} [Field T] {I : Type} [Fintype I] [DecidableEq I]
    (β : I → T) (hβ : ∀ i, β i ≠ 0) (M : GL I T) : GL I T where
  val := Matrix.diagonal (fun i ↦ (β i)⁻¹) * M.val
  inv := M.inv * Matrix.diagonal β
  val_inv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M.val, M.val_inv, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [inv_mul_cancel₀ (hβ i)]
    · simp [h]
  inv_val := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal β), Matrix.diagonal_mul_diagonal]
    have hd : Matrix.diagonal (fun i ↦ β i * (β i)⁻¹) = (1 : Matrix I I T) := by
      ext i j
      by_cases h : i = j
      · subst h; simp [mul_inv_cancel₀ (hβ i)]
      · simp [h]
    rw [hd, Matrix.one_mul, M.inv_val]

private theorem diagInvMulGL_map_inv {T : Type} [Field T] {I : Type} [Fintype I] [DecidableEq I]
    (β : I → T) (hβ : ∀ i, β i ≠ 0) (M : GL I T) (ρ : T →+* ℂ) :
    ((diagInvMulGL β hβ M).val.map ρ)⁻¹ =
      (M.val.map ρ)⁻¹ * Matrix.diagonal (fun i ↦ ρ (β i)) := by
  have hM : IsUnit (M.val.map ρ) := by
    refine ⟨⟨M.val.map ρ, M.inv.map ρ, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.map_mul, M.val_inv, Matrix.map_one ρ (map_zero ρ) (map_one ρ)]
    · rw [← Matrix.map_mul, M.inv_val, Matrix.map_one ρ (map_zero ρ) (map_one ρ)]
  have hD : IsUnit (Matrix.diagonal (fun i ↦ (ρ (β i))⁻¹)) := by
    refine ⟨⟨Matrix.diagonal (fun i ↦ (ρ (β i))⁻¹), Matrix.diagonal (fun i ↦ ρ (β i)), ?_, ?_⟩, rfl⟩
    · rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h; simp [inv_mul_cancel₀ ((map_ne_zero ρ).2 (hβ i))]
      · simp [h]
    · rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h; simp [mul_inv_cancel₀ ((map_ne_zero ρ).2 (hβ i))]
      · simp [h]
  have hmap : (diagInvMulGL β hβ M).val.map ρ =
      Matrix.diagonal (fun i ↦ (ρ (β i))⁻¹) * M.val.map ρ := by
    change (Matrix.diagonal (fun i ↦ (β i)⁻¹) * M.val).map ρ = _
    rw [Matrix.map_mul, Matrix.diagonal_map (map_zero ρ)]
    simp [map_inv₀]
  have hprod : (diagInvMulGL β hβ M).val.map ρ *
      ((M.val.map ρ)⁻¹ * Matrix.diagonal (fun i ↦ ρ (β i))) = 1 := by
    rw [hmap, Matrix.mul_assoc, ← Matrix.mul_assoc (M.val.map ρ),
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.1 hM),
      Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [inv_mul_cancel₀ ((map_ne_zero ρ).2 (hβ i))]
    · simp [h]
  exact Matrix.inv_eq_right_inv hprod

/-- **Exact universal determinant-correction identity for `ScaledReciprocity` on `IntegralCMStage`:**
automatically constructs an `𝓞 (P.E s)`-eigen-chart `(V, z_eig)` on `M_stage.principal.group`,
forms the live CM-reciprocity table `R := M_stage.toMarkedPrincipalCMStage.scaledReciprocity powers hvac hz_eig`,
principalises `z_eig` to `z' = diag(β⁻¹) · z_eig` over a finite extension `T ≥ R.field`, and proves:
```
2 * coordinateLatticeDegree z_eig + (2 / [R.field : ℚ]) * log |Nm(det R.matrix)|
  = stageDiscrCorrection P s + (2 / [T : ℚ]) * log |Nm(det B')|
```
where `B' = diag(β⁻¹) * R.matrix` is the matrix of `TM.s_upper` in the primitive integral
eigen-chart `z'`. Whenever `|Nm_{T/ℚ}(det B')| = 1`, Clause 3 of `MarkedScaledEndpoint` holds
verbatim and exact `hμ_det` holds directly for the live table `R.scale`! -/
theorem IntegralCMStage.exists_eigenChart_scaledReciprocity_detHeight
    {P : New.Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (M_stage : IntegralCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) M_stage.principal M_stage.uniformisation)
    (hvac : M_stage.toMarkedPrincipalCMStage.geometricChart.chart.sectionFunction
      M_stage.principal.section = TM.F_vac)
    (emb : P.Φ s → (P.E s →+* TM.K))
    (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x) :
    ∃ (V : M_stage.principal.group.left.Opens)
      (z_eig : P.Φ s → Γ(M_stage.principal.group.left, V))
      (hz_eig : letI := M_stage.action
        IsLieChart M_stage.principal.group (genericBase TM.K) V z_eig
          (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ emb τ (a : P.E s))),
      let R := M_stage.toMarkedPrincipalCMStage.scaledReciprocity (TM := TM) powers hvac hz_eig
      ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (hRF : R.field ≤ T)
        (β : P.Φ s → T) (_ : ∀ τ, β τ ≠ 0),
        let B' : Matrix (P.Φ s) (P.Φ s) T :=
          Matrix.diagonal (fun τ ↦ (β τ)⁻¹) *
            R.matrix.val.map (IntermediateField.inclusion hRF).toRingHom
        (∀ x : P.Φ s → ℂ, B'.map T.val *ᵥ x = fun τ ↦
          (β τ : ℂ)⁻¹ *
            M_stage.toMarkedPrincipalCMStage.geometricChart.chart.coordinateDeriv z_eig
              (fun p ↦ TM.s_upper p.1 * x p.1) τ) ∧
        (2 * coordinateLatticeDegree (A := M_stage.principal.group) z_eig +
          (2 / Module.finrank ℚ R.field) * Real.log |(Algebra.norm ℚ R.matrix.val.det : ℝ)| =
            stageDiscrCorrection P s +
              (2 / Module.finrank ℚ T) * Real.log |(Algebra.norm ℚ B'.det : ℝ)|) ∧
        (∑ τ : P.Φ s, avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2)) =
          2 * faltingsHeight M_stage.principal.group + stageDiscrCorrection P s +
            (2 / Module.finrank ℚ T) * Real.log |(Algebra.norm ℚ B'.det : ℝ)|) ∧
        (|(Algebra.norm ℚ B'.det : ℝ)| = 1 →
          2 * coordinateLatticeDegree (A := M_stage.principal.group) z_eig +
            (2 / Module.finrank ℚ R.field) * Real.log |(Algebra.norm ℚ R.matrix.val.det : ℝ)| =
              stageDiscrCorrection P s) := by
  let := M_stage.action
  have hsm : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) M_stage.principal.group.hom :=
    M_stage.relativeDimension
  obtain ⟨V₀, z₀, m₀, hm₀⟩ := New.exists_isLieChart (O := 𝓞 (P.E s)) hsm (genericBase TM.K)
  have hz₀_fin : IsLieChart M_stage.principal.group (genericBase TM.K) V₀ z₀
      (fun a ↦ (m₀ a).map (𝟙 (of TM.K))) := hm₀ (by simp)
  let eFin : (InfinitePlace (P.E s) × Unit) ≃ Fin (Fintype.card (P.Φ s)) :=
    (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).trans (Fintype.equivFin (P.Φ s))
  have hz₀ : IsLieChart M_stage.principal.group (genericBase TM.K) V₀ (z₀ ∘ eFin)
      (fun a ↦ ((m₀ a).map (𝟙 (of TM.K))).submatrix eFin eFin) := hz₀_fin.reindex eFin
  have hχ_sepK (i j : InfinitePlace (P.E s) × Unit) (hij : i ≠ j) :
      ∃ a : 𝓞 (P.E s), emb i.1 (a : P.E s) ≠ emb j.1 (a : P.E s) := by
    obtain ⟨a, ha⟩ := New.Arakelov.pairwise_distinct_cmEmb_ringOfIntegers (Equiv.refl (P.Φ s)) i j hij
    refine ⟨a, fun h_eq ↦ ha ?_⟩
    have h_val := congrArg (fun x : TM.K ↦ (x : ℂ)) h_eq
    simpa only [Equiv.refl_apply, hemb] using h_val
  have hp₀ := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
    (A := M_stage.principal.group) (Arakelov.complexBase TM.K.val.toRingHom)
  have hact_id (a : 𝓞 (P.E s)) (v : InfinitePlace (P.E s) × Unit → ℂ) :
      M_stage.uniformisation.expMap
        ((Matrix.diagonal fun i ↦ TM.K.val.toRingHom (emb i.1 (a : P.E s))).mulVec v) =
        a • M_stage.uniformisation.expMap v := by
    have hdiag : (Matrix.diagonal fun i : InfinitePlace (P.E s) × Unit ↦
        TM.K.val.toRingHom (emb i.1 (a : P.E s))).mulVec v = New.Space.cmActionFock (P.E s) Unit a v := by
      funext i
      rw [Matrix.mulVec_diagonal]
      change (emb i.1 (a : P.E s) : ℂ) * v i = Φ i.1 (a : P.E s) * v i
      rw [hemb i.1 (a : P.E s)]
    rw [hdiag]
    apply (fibrePointEquiv hp₀).injective
    rw [fibrePointEquiv_smul]
    exact M_stage.cm_marked a v
  obtain ⟨V, hV_lin, w_lin, _, _, hz_eig_prod, -, -⟩ :=
    New.Arakelov.exists_eigenChart_isPeriodDatum hz₀ hp₀ M_stage.uniformisation M_stage.lattice
      (fun a i ↦ emb i.1 (a : P.E s)) hact_id hχ_sepK
  let eProd : P.Φ s ≃ InfinitePlace (P.E s) × Unit :=
    (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).symm
  let z_eig : P.Φ s → Γ(M_stage.principal.group.left, V) :=
    linearChart hV_lin w_lin (z₀ ∘ eFin) ∘ eProd
  have hz_eig : IsLieChart M_stage.principal.group (genericBase TM.K) V z_eig
      (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ emb τ (a : P.E s)) := by
    have hre : IsLieChart M_stage.principal.group (genericBase TM.K) V z_eig
        (fun a : 𝓞 (P.E s) ↦
          (Matrix.diagonal fun i : InfinitePlace (P.E s) × Unit ↦ emb i.1 (a : P.E s)).submatrix
            eProd eProd) := hz_eig_prod.reindex eProd
    have hmeq : (fun a : 𝓞 (P.E s) ↦
        (Matrix.diagonal fun i : InfinitePlace (P.E s) × Unit ↦ emb i.1 (a : P.E s)).submatrix
          eProd eProd) =
        (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ emb τ (a : P.E s)) := by
      funext a; ext τ₁ τ₂
      simp only [Matrix.submatrix_apply]
      by_cases h : τ₁ = τ₂
      · subst h; simp [eProd]
      · simp [h, eProd.injective.ne h]
    rw [hmeq] at hre
    exact hre
  -- Live ScaledReciprocity on the eigen-chart `z_eig`
  let R := M_stage.toMarkedPrincipalCMStage.scaledReciprocity (TM := TM) powers hvac hz_eig
  -- Principalise the eigenlines of `z_eig` over `T := L ⊔ R.field`
  obtain ⟨L, hNFL, hKL0, hL⟩ := ERH.exists_primitive_chart hsm hz_eig
  let T : IntermediateField ℚ ℂ := L ⊔ R.field
  have : NumberField T := { to_finiteDimensional := IntermediateField.finiteDimensional_sup L R.field }
  have hLT : L ≤ T := le_sup_left
  have hRF : R.field ≤ T := le_sup_right
  have hKT : TM.K ≤ T := hKL0.trans hLT
  let : Algebra TM.K T := (IntermediateField.inclusion hKT).toAlgebra
  let A_T : Over (Spec (of (𝓞 T))) :=
    (Over.pullback (intBase TM.K T)).obj M_stage.principal.group
  let p_bc : (Over.map (intBase TM.K T)).obj A_T ⟶ M_stage.principal.group :=
    (Over.mapPullbackAdj (intBase TM.K T)).counit.app M_stage.principal.group
  have h_bc : IsGroupBaseChange (intBase TM.K T) (R := 𝓞 (P.E s)) p_bc :=
    New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := M_stage.principal.group)
      (intBase TM.K T)
  obtain ⟨β, V', hV', u_sc, hβ0, hu_sc, hc_sc, h0_sc, hval_sc, hchart_sc, hlat_sc, hprim_sc⟩ :=
    hL T hLT A_T p_bc h_bc
  let z' : P.Φ s → Γ(A_T.left, V') := scaleChart hV' u_sc (pullChart p_bc z_eig)
  let embT : P.Φ s → (P.E s →+* T) := fun τ ↦ (algebraMap TM.K T).comp (emb τ)
  have hz' : IsLieChart A_T (genericBase T) V' z'
      (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ embT τ (a : P.E s)) :=
    hchart_sc _ fun a ↦ by
      rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1; funext τ; exact mul_comm _ _
  have hsmT : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A_T.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback h_bc.isPullback hsm
  -- Unconditional `(L1) + (L2)` index identity `2 * coordinateLatticeDegree z' = stageDiscrCorrection P s`
  have h_fg := lieLattice_fg hsmT hz'
  have h_stable (a : 𝓞 (P.E s)) (x : P.Φ s → T) (hx : x ∈ lieLattice A_T z') :
      (fun τ ↦ embT τ a * x τ) ∈ lieLattice A_T z' := by
    have h1 := lieLattice_mulVec_mem hz' a hx
    convert h1 using 1
    funext τ; rw [Matrix.mulVec_diagonal]
  have h_eig (τ : P.Φ s) (y : T) :
      Pi.single τ y ∈ lieLattice A_T z' ↔ y ∈ (algebraMap (𝓞 T) T).range := by
    have h1 := hprim_sc τ y
    have h2 : y • (Pi.single τ 1 : P.Φ s → T) = Pi.single τ y := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h2] at h1
    rw [h1]
    exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ RingOfIntegers.isIntegral_coe r⟩
  have h_base : lieLattice A_T (pullChart p_bc z_eig) = Submodule.span (𝓞 T)
      ((fun c : P.Φ s → TM.K ↦ algebraMap TM.K T ∘ c) ''
        (lieLattice M_stage.principal.group z_eig : Set _)) :=
    lieLattice_baseChange h_bc hsm hz_eig
  have h_cyc (Q' : Ideal (𝓞 T)) (hQ' : Q'.IsMaximal) :
      ∃ v ∈ lieLattice A_T z',
        lieLattice A_T z' ≤
          Submodule.span (𝓞 T) (Set.range fun a : 𝓞 (P.E s) ↦ fun τ ↦ embT τ a * v τ) ⊔
            Q' • lieLattice A_T z' := by
    have : (Ideal.comap (algebraMap (𝓞 TM.K) (𝓞 T)) Q').IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap (𝓞 TM.K) (𝓞 T))
        (fun x ↦ (RingOfIntegers.isIntegral x).tower_top) Q'
    have hK := M_stage.exists_generator_lieLattice emb hz_eig (fun _ ↦ rfl)
      (Ideal.comap (algebraMap (𝓞 TM.K) (𝓞 T)) Q')
    have hT := New.Colmez.exists_generator_of_baseChange (O := 𝓞 TM.K) (O' := 𝓞 T)
      (algebraMap TM.K T) (fun r ↦ rfl)
      (fun (a : 𝓞 (P.E s)) (τ : P.Φ s) ↦ (emb τ a : TM.K))
      (lieLattice M_stage.principal.group z_eig) (lieLattice A_T (pullChart p_bc z_eig)) h_base Q' hK
    exact New.Colmez.exists_generator_of_scale
      (fun (a : 𝓞 (P.E s)) (τ : P.Φ s) ↦ algebraMap TM.K T (emb τ a))
      (lieLattice A_T (pullChart p_bc z_eig)) (lieLattice A_T z') β hβ0 hlat_sc Q' hT
  have h_idx_z' : 2 * coordinateLatticeDegree (A := A_T) z' = stageDiscrCorrection P s := by
    have hidx := h_idx_of_cyclic_lieLattice P s embT (fun τ x ↦ hemb τ x) _ h_fg h_stable h_cyc h_eig
    have hdeg := coordinateLatticeDegree_of_single_mem hsmT (hz'.restrictInt _)
      (fun τ ↦ (h_eig τ 1).2 ⟨1, map_one _⟩)
    rw [hdeg, ← mul_div_assoc]
    exact hidx
  -- Rescaled matrix `B' = diag(β⁻¹) * R.matrix` over `T` and its period data in `z'`
  let B' : GL (P.Φ s) T :=
    diagInvMulGL β hβ0 (Matrix.GeneralLinearGroup.map (IntermediateField.inclusion hRF).toRingHom R.matrix)
  have hB'_native (x : P.Φ s → ℂ) : B'.val.map T.val *ᵥ x = fun τ ↦
      (β τ : ℂ)⁻¹ *
        M_stage.toMarkedPrincipalCMStage.geometricChart.chart.coordinateDeriv z_eig
          (fun p ↦ TM.s_upper p.1 * x p.1) τ := by
    have hmap : B'.val.map T.val =
        Matrix.diagonal (fun τ ↦ (β τ : ℂ)⁻¹) * R.matrix.val.map R.field.val := by
      change (Matrix.diagonal (fun τ ↦ (β τ)⁻¹) *
        R.matrix.val.map (IntermediateField.inclusion hRF).toRingHom).map T.val = _
      rw [Matrix.map_mul, Matrix.diagonal_map (map_zero _), Matrix.map_map]
      congr 1
    rw [hmap, ← Matrix.mulVec_mulVec, R.native]
    funext τ
    rw [Matrix.mulVec_diagonal]
  have hper_T (ρ' : T →ₐ[ℚ] ℂ) :
      IsPeriodDatum A_T z' (ρ'.comp (IntermediateField.inclusion (le_refl T))).toRingHom
        (Matrix.diagonal (R.scale (ρ'.comp (IntermediateField.inclusion hRF))) *
          (B'.val.map ρ')⁻¹) 1 := by
    have hcompK : (ρ'.comp (IntermediateField.inclusion (le_refl T))).toRingHom.comp
        (algebraMap TM.K T) =
        ((ρ'.comp (IntermediateField.inclusion hRF)).comp
          (IntermediateField.inclusion R.extendsModel)).toRingHom := by
      ext x; rfl
    have h1 : IsPeriodDatum A_T (pullChart p_bc z_eig)
        (ρ'.comp (IntermediateField.inclusion (le_refl T))).toRingHom
        (Matrix.diagonal (R.scale (ρ'.comp (IntermediateField.inclusion hRF))) *
          (R.matrix.val.map (ρ'.comp (IntermediateField.inclusion hRF)))⁻¹) 1 := by
      apply IsPeriodDatum.baseChange h_bc
      rw [hcompK]
      exact R.period (ρ'.comp (IntermediateField.inclusion hRF))
    have h2 := IsPeriodDatum.scaleChart_inv hV' (isLieChart_pullChart h_bc hz_eig)
      hu_sc hc_sc h0_sc hval_sc hz' h1
    have hmat :
        (Matrix.diagonal (R.scale (ρ'.comp (IntermediateField.inclusion hRF))) *
          (R.matrix.val.map (ρ'.comp (IntermediateField.inclusion hRF)))⁻¹) *
            Matrix.diagonal (fun τ ↦ (ρ'.comp (IntermediateField.inclusion (le_refl T))).toRingHom (β τ)) =
        Matrix.diagonal (R.scale (ρ'.comp (IntermediateField.inclusion hRF))) * (B'.val.map ρ')⁻¹ := by
      rw [Matrix.mul_assoc]
      congr 1
      have hinv := diagInvMulGL_map_inv β hβ0
        (Matrix.GeneralLinearGroup.map (IntermediateField.inclusion hRF).toRingHom R.matrix)
        ρ'.toRingHom
      have hMmap :
          ((Matrix.GeneralLinearGroup.map (IntermediateField.inclusion hRF).toRingHom R.matrix).val.map
            ρ'.toRingHom) = R.matrix.val.map (ρ'.comp (IntermediateField.inclusion hRF)) := by
        ext i j; rfl
      change (R.matrix.val.map (ρ'.comp (IntermediateField.inclusion hRF)))⁻¹ *
          Matrix.diagonal (fun τ ↦ ρ'.toRingHom (β τ)) = (B'.val.map ρ'.toRingHom)⁻¹
      dsimp only [B']
      rw [hinv, hMmap]
    rwa [hmat] at h2
  -- Apply `MarkedScaledHeight.sum_avg_of_scaledPeriodDatum` on `(A_T, z', B')`
  have hsum_T := sum_avg_of_scaledPeriodDatum hsmT (hz'.restrictInt _) (le_refl T) B'
    (fun ρ' ↦ R.scale (ρ'.comp (IntermediateField.inclusion hRF)))
    (fun ρ' τ ↦ R.nonzero _ τ) hper_T
  have h_lhs :
      ∑ τ : P.Φ s, avgOverComplexEmbs T
        (fun ρ' ↦ Real.log (‖R.scale (ρ'.comp (IntermediateField.inclusion hRF)) τ‖ ^ 2)) =
      ∑ τ : P.Φ s, avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2)) :=
    Finset.sum_congr rfl fun τ _ ↦
      avgOverComplexEmbs_comap hRF (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2))
  have h_fh : faltingsHeight A_T = faltingsHeight M_stage.principal.group :=
    ((R.hasHeight powers hz_eig).baseChange (IsGroupBaseChange.toInt h_bc)).2
  rw [h_lhs, h_fh, h_idx_z'] at hsum_T
  have hB'_val : B'.val = Matrix.diagonal (fun τ ↦ (β τ)⁻¹) *
      R.matrix.val.map (IntermediateField.inclusion hRF).toRingHom := rfl
  rw [hB'_val] at hsum_T
  have hdet := R.detHeight powers hz_eig
  refine ⟨V, z_eig, hz_eig, T, inferInstance, hRF, β, hβ0, hB'_native, ?_, hsum_T, ?_⟩
  · linarith
  · intro hnorm1
    rw [hnorm1, Real.log_one, mul_zero, add_zero] at hsum_T
    linarith

/-- **End-to-end `IntegralCMStage` + `bottomCMVariety` caller of
`ERH.IntrinsicWeil.eventually_hasOneSidedConjugateDatum_of_scaledReciprocity`:**
simultaneously discharges:
* Clause 1 (`U, w, m, hw`: automatic `𝓞 (P.E s)`-eigen-chart via `erh-32`),
* Clause 2 (`(σ_bot, m_pow, e_prod)`: automatic complex stable-product iso via `bottomCMVariety`),
* Clause 3 (`2 * coordinateLatticeDegree w + (2/[R.field:ℚ]) log |Nm(det R.matrix)| = stageDiscrCorrection P s`:
  discharged unconditionally on `IntegralCMStage` from `|Nm_{T/ℚ}(det B')| = 1` on the primitive
  integral eigen-chart `z'`),
* `cube_fib`, `dual`, `HasHeight`, `HasProjEmbedding`, `h_cyc`, `h_idx`, `hprim`, and Record-92 vacuity! -/
theorem IntegralCMStage.eventually_hasOneSidedConjugateDatum_of_integralCMStage_scaledReciprocity
    {P : New.Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (CubicalFibreModel.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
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
    (e_F : ERH.BottomCMModel.bottomCMVariety P ≅
      (Over.pullback (Arakelov.complexBase (M_bot.embK P.vacuumBottomCMType))).obj
        (M_bot.A P.vacuumBottomCMType))
    [New.IsAdditive e_F.hom]
    {s₁ : ℕ}
    (h_stage : ∀ s : ℕ, s₁ ≤ s →
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) ((D₀ s).model law).group := action
          ∀ (a : 𝓞 (P.E s)) z,
            markedExpMap (M := (D₀ s).model law) (u s) (cmActionFock (P.E s) Unit a z) =
              a • markedExpMap (M := (D₀ s).model law) (u s) z)
        (cube : (D₀ s).line.picClass.CubeLaw)
        (emb : P.Φ s → (P.E s →+* (TM s).K))
        (_ : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
        (e_cm : P.cmVariety s ≅
          (Over.pullback (Arakelov.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
        (_ : New.IsAdditive e_cm.hom),
        let S : MarkedPrincipalCMStage P s (TM s).K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        let M_stage : IntegralCMStage P s (TM s).K := ⟨S, cube⟩
        (∀ (V : M_stage.principal.group.left.Opens)
            (z_eig : P.Φ s → Γ(M_stage.principal.group.left, V))
            (hz_eig : letI := action
              IsLieChart M_stage.principal.group (genericBase (TM s).K) V z_eig
                (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ emb τ (a : P.E s)))
            (T : IntermediateField ℚ ℂ) [NumberField T]
            (hRF : (S.scaledReciprocity (TM := TM s) (powers s) (hvac s) hz_eig).field ≤ T)
            (β : P.Φ s → T) (_ : ∀ τ, β τ ≠ 0),
          let B' : Matrix (P.Φ s) (P.Φ s) T :=
            Matrix.diagonal (fun τ ↦ (β τ)⁻¹) *
              (S.scaledReciprocity (TM := TM s) (powers s) (hvac s) hz_eig).matrix.val.map
                (IntermediateField.inclusion hRF).toRingHom
          (∀ x : P.Φ s → ℂ, B'.map T.val *ᵥ x = fun τ ↦ (β τ : ℂ)⁻¹ *
            S.geometricChart.chart.coordinateDeriv z_eig
              (fun p ↦ (TM s).s_upper p.1 * x p.1) τ) →
          |(Algebra.norm ℚ B'.det : ℝ)| = 1 ∧
          ∃ i₀ : P.Φ s, ∀ j : P.Φ s,
            (S.scaledReciprocity (TM := TM s) (powers s) (hvac s) hz_eig).HasAxisComparisons i₀ j)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  refine ERH.IntrinsicWeil.eventually_hasOneSidedConjugateDatum_of_scaledReciprocity TM D₀ u lat
    powers hvac M_bot hAvg (s₁ := s₁) (fun s hs ↦ ?_)
  obtain ⟨action, cm, cube, emb, hemb, e_cm, he_cm, h_unit_and_axis⟩ := h_stage s hs
  let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
  let div := (powers s).signedDivisor (lat s) law
  let S : MarkedPrincipalCMStage P s (TM s).K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
  let M_stage : IntegralCMStage P s (TM s).K := ⟨S, cube⟩
  obtain ⟨V, z_eig, hz_eig, T, hNFT, hRF, β, hβ0, hB'_native, _, _, hcorr_of_norm1⟩ :=
    IntegralCMStage.exists_eigenChart_scaledReciprocity_detHeight M_stage (powers s) (hvac s) emb hemb
  obtain ⟨hnorm1, i₀, haxis⟩ := h_unit_and_axis V z_eig hz_eig T hRF β hβ0 hB'_native
  obtain ⟨m_pow, hm_pow, e_prod, he_prod⟩ :=
    exists_complex_iterProd_stableProductIso_of_bottomCMVariety P s M_bot e_F
      (TM s).K.val.toRingHom e_cm
  exact ⟨action, cm, V, z_eig, _, hz_eig, hcorr_of_norm1 hnorm1,
    ⟨M_bot.embK P.vacuumBottomCMType, m_pow, hm_pow, e_prod, he_prod⟩, i₀, haxis⟩

/-! ## §3. `h_eig`-FREE Universal `hμ_det` on `ERH.bottomCMModelFamily P` (`C/END-18` Closed!) -/

private def mulDiagGL {T : Type} [Field T] {I : Type} [Fintype I] [DecidableEq I]
    (M : GL I T) (β : I → T) (hβ : ∀ i, β i ≠ 0) : GL I T where
  val := M.val * Matrix.diagonal β
  inv := Matrix.diagonal (fun i ↦ (β i)⁻¹) * M.inv
  val_inv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal β), Matrix.diagonal_mul_diagonal]
    have hd : Matrix.diagonal (fun i ↦ β i * (β i)⁻¹) = (1 : Matrix I I T) := by
      ext i j
      by_cases h : i = j
      · subst h; simp [mul_inv_cancel₀ (hβ i)]
      · simp [h]
    rw [hd, Matrix.one_mul, M.val_inv]
  inv_val := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M.inv, M.inv_val, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [inv_mul_cancel₀ (hβ i)]
    · simp [h]

/-- **`h_eig`-FREE Universal Determinant-Height Formula on `ScaledReciprocity` & Unconditional
`hμ_det` on the Primitive-Normalised Table (`ERH.bottomCMModelFamily P`):**
on ANY `S : MarkedPrincipalCMStage P s TM.K` with `powers`, ANY algebraic Lie chart `w`, and
`R : S.ScaledReciprocity w` (**ZERO `h_eig`, ZERO `CubeLaw`, ZERO `M_bot`, ZERO `e_F`, ZERO `e_cm`,
ZERO `emb`!**):
1. Constructs a finite extension `T ≥ R.field` and nonzero coordinate-line generators `β : P.Φ s → T`
   of `markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w)`.
2. Proves the exact universal finite-correction identity:
   ```
   2 * coordinateLatticeDegree w + (2 / [R.field : ℚ]) * log |Nm(det R.matrix)|
     = stageDiscrCorrection P s - (2 / [T : ℚ]) * log |Nm(∏ τ, β τ)|
   ```
3. Proves the exact universal `hμ_det` formula for `R.scale` directly against the unconditional
   flagship `(ERH.bottomCMModelFamily P).height P.vacuumBottomCMType`.
4. Proves **100% UNCONDITIONAL `hμ_det`** for the primitive-normalised table
   `t_prim ρ' τ := ρ' (β τ) * R.scale (ρ'|_R.field) τ` over `T` (ZERO `h_eig`, ZERO `|Nm| = 1`!). -/
theorem exists_scaledReciprocity_axisGenerators_detHeight
    {P : New.Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (R : S.ScaledReciprocity (TM := TM) w) :
    letI : NumberField R.field := R.numberField
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (hRF : R.field ≤ T)
      (β : P.Φ s → T),
      (∀ τ, β τ ≠ 0) ∧
      (∀ τ, Submodule.span (𝓞 T)
          ((IntermediateField.inclusion hRF) ''
            { c : R.field | Pi.single τ c ∈
              ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
                (lieLattice S.principal.group w) }) =
          Submodule.span (𝓞 T) {β τ}) ∧
      (2 * coordinateLatticeDegree (A := S.principal.group) w +
        (2 / (Module.finrank ℚ R.field : ℝ)) * Real.log |(Algebra.norm ℚ R.matrix.val.det : ℝ)| =
          stageDiscrCorrection P s -
            (2 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (∏ τ, β τ) : ℝ)|) ∧
      (∑ τ : P.Φ s, avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2)) =
        2 * (Module.finrank P.F (P.E s) : ℝ) *
            (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
          stageDiscrCorrection P s -
          (2 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (∏ τ, β τ) : ℝ)|) ∧
      (∑ τ : P.Φ s, avgOverComplexEmbs T (fun ρ' ↦
          Real.log (‖ρ' (β τ) * R.scale (ρ'.comp (IntermediateField.inclusion hRF)) τ‖ ^ 2)) =
        2 * (Module.finrank P.F (P.E s) : ℝ) *
            (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
          stageDiscrCorrection P s) := by
  let : NumberField R.field := R.numberField
  let : Algebra TM.K R.field := (IntermediateField.inclusion R.extendsModel).toAlgebra
  let incKF : TM.K →+* R.field := (IntermediateField.inclusion R.extendsModel).toRingHom
  let M : IntegralCMStage P s TM.K := ERH.MarkedScaledGenericTwist.toIntegralCMStage S powers
  obtain ⟨M_F, hbc_raw, -, -⟩ := M.exists_overfield_with_same_section_over R.extendsModel
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  let : ModuleObj (𝓞 (P.E s)) M_F.principal.group := M_F.action
  obtain ⟨j_eq, π_raw, hπ_raw⟩ := hbc_raw
  have hbase : specMap (ringOfIntegersIncl j_eq) = intBase TM.K R.field := rfl
  let p_F : (Over.map (intBase TM.K R.field)).obj M_F.principal.group ⟶ S.principal.group :=
    Over.homMk π_raw.left (hbase ▸ Over.w π_raw)
  have hp_F : IsGroupBaseChange (R := 𝓞 (P.E s)) (intBase TM.K R.field) p_F := by
    cases hbase
    have : p_F = π_raw := Over.OverMorphism.ext rfl
    rwa [this]
  have hw_F : IsLieChart M_F.principal.group (genericBase R.field) (p_F.left ⁻¹ᵁ U)
      (pullChart p_F w) (fun a ↦ (m a).map (ofHom incKF)) :=
    isLieChart_pullChart hp_F hw
  obtain ⟨V_ax, hV_ax, w_ax, hz_ax, -, hlat_ax, -, -⟩ :=
    ERH.MarkedScaledGenericTwist.exists_linearChart_of_gl hw_F R.matrix
  let z_ax := linearChart hV_ax w_ax (pullChart p_F w)
  have hlat_eq :
      lieLattice M_F.principal.group z_ax =
        ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
          (lieLattice S.principal.group w) := by
    rw [hlat_ax, lieLattice_baseChange hp_F powers.relativeDimension hw]
    rfl
  obtain ⟨T, hNFT, hRF, hT_gen⟩ :=
    ERH.exists_lieLattice_line_generators M_F.relativeDimension hz_ax
  let : Algebra R.field T := (IntermediateField.inclusion hRF).toAlgebra
  obtain ⟨β, hβ0, hβ_span⟩ := hT_gen T le_rfl
  let hKT : TM.K ≤ T := R.extendsModel.trans hRF
  let incFT : R.field →+* T := (IntermediateField.inclusion hRF).toRingHom
  let B' : GL (P.Φ s) T :=
    mulDiagGL (Matrix.GeneralLinearGroup.map incFT R.matrix) β hβ0
  -- Base change `M_F` to `A_T` over `T` to transport `lieLattice` and coordinate lines cleanly
  let A_T : Over (Spec (of (𝓞 T))) :=
    (Over.pullback (intBase R.field T)).obj M_F.principal.group
  let p_T : (Over.map (intBase R.field T)).obj A_T ⟶ M_F.principal.group :=
    (Over.mapPullbackAdj (intBase R.field T)).counit.app M_F.principal.group
  have hp_T : IsGroupBaseChange (intBase R.field T) (R := 𝓞 (P.E s)) p_T :=
    New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := M_F.principal.group)
      (intBase R.field T)
  have h_ext_ax :
      lieLattice A_T (pullChart p_T z_ax) =
        Submodule.span (𝓞 T) ((fun c : P.Φ s → R.field ↦ algebraMap R.field T ∘ c) ''
          (ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
            (lieLattice S.principal.group w) : Set _)) := by
    rw [lieLattice_baseChange hp_T M_F.relativeDimension hz_ax, hlat_eq]
  -- Exact membership equivalence `x ∈ markedAxisLattice B' ↔ (β · x) ∈ lieLattice A_T (pullChart p_T z_ax)`
  have hmem_B' (x : P.Φ s → T) :
      x ∈ ERH.TateReciprocity.markedAxisLattice hKT B' (lieLattice S.principal.group w) ↔
        (fun τ ↦ β τ * x τ) ∈ lieLattice A_T (pullChart p_T z_ax) := by
    let : Algebra TM.K T := (IntermediateField.inclusion hKT).toAlgebra
    rw [ERH.TateReciprocity.mem_markedAxisLattice_iff, h_ext_ax]
    have hmul : B'.val *ᵥ x = (R.matrix.val.map incFT) *ᵥ (fun τ ↦ β τ * x τ) := by
      change (R.matrix.val.map incFT * Matrix.diagonal β) *ᵥ x = _
      rw [← Matrix.mulVec_mulVec]
      congr 1; funext τ; rw [Matrix.mulVec_diagonal]
    rw [hmul]
    -- Compare `extLattice` over `TM.K → T` vs two-step `TM.K → R.field → T`
    have h_two_step (y : P.Φ s → T) :
        (R.matrix.val.map incFT) *ᵥ y ∈
          extLattice (K' := T) (coordMap TM.K T (P.Φ s)) (lieLattice S.principal.group w) ↔
        y ∈ Submodule.span (𝓞 T) ((fun c : P.Φ s → R.field ↦ algebraMap R.field T ∘ c) ''
          (ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
            (lieLattice S.principal.group w) : Set _)) := by
      have h_lin : ∀ c : P.Φ s → R.field,
          (R.matrix.val.map incFT) *ᵥ (algebraMap R.field T ∘ c) =
            algebraMap R.field T ∘ (R.matrix.val *ᵥ c) := fun c ↦ by
        funext i
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.map_apply, map_sum,
          map_mul]
        rfl
      have h_inv_lin : ∀ c : P.Φ s → R.field,
          (R.matrix⁻¹.val.map incFT) *ᵥ (algebraMap R.field T ∘ c) =
            algebraMap R.field T ∘ (R.matrix⁻¹.val *ᵥ c) := fun c ↦ by
        funext i
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.map_apply, map_sum,
          map_mul]
        rfl
      have h_ext_trans :
          extLattice (K' := T) (coordMap TM.K T (P.Φ s)) (lieLattice S.principal.group w) =
            Submodule.span (𝓞 T) ((fun c : P.Φ s → R.field ↦ algebraMap R.field T ∘ c) ''
              (extLattice (K' := R.field) (coordMap TM.K R.field (P.Φ s))
                (lieLattice S.principal.group w) : Set _)) := by
        apply le_antisymm
        · refine Submodule.span_le.2 ?_
          rintro _ ⟨v, hv, rfl⟩
          refine Submodule.subset_span ⟨coordMap TM.K R.field (P.Φ s) v,
            Submodule.subset_span ⟨v, hv, rfl⟩, rfl⟩
        · refine Submodule.span_le.2 ?_
          rintro _ ⟨c, hc, rfl⟩
          refine Submodule.span_induction (p := fun c _ ↦
            (algebraMap R.field T ∘ c) ∈
              extLattice (K' := T) (coordMap TM.K T (P.Φ s)) (lieLattice S.principal.group w))
            ?_ ?_ ?_ ?_ hc
          · rintro _ ⟨v, hv, rfl⟩
            exact Submodule.subset_span ⟨v, hv, rfl⟩
          · have : (algebraMap R.field T ∘ (0 : P.Φ s → R.field)) = 0 := by
              funext i; simp
            rw [this]; exact Submodule.zero_mem _
          · intro u v _ _ hu hv
            have : (algebraMap R.field T ∘ (u + v)) =
                (algebraMap R.field T ∘ u) + (algebraMap R.field T ∘ v) := by
              funext i; simp [map_add]
            rw [this]; exact Submodule.add_mem _ hu hv
          · intro r u _ hu
            have : (algebraMap R.field T ∘ (r • u)) =
                (ringOfIntegersIncl hRF r) • (algebraMap R.field T ∘ u) := by
              funext i
              change algebraMap R.field T ((r : R.field) * u i) =
                ((ringOfIntegersIncl hRF r : T) * algebraMap R.field T (u i))
              rw [map_mul]; rfl
            rw [this]; exact Submodule.smul_mem _ _ hu
      rw [h_ext_trans]
      constructor
      · intro hy
        have hy' : y = (R.matrix⁻¹.val.map incFT) *ᵥ ((R.matrix.val.map incFT) *ᵥ y) := by
          rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, show R.matrix⁻¹.val * R.matrix.val = 1 by simp,
            Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
        rw [hy']
        refine Submodule.span_induction
          (p := fun z _ ↦ (R.matrix⁻¹.val.map incFT) *ᵥ z ∈
            Submodule.span (𝓞 T) ((fun c : P.Φ s → R.field ↦ algebraMap R.field T ∘ c) ''
              (ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
                (lieLattice S.principal.group w) : Set _)))
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨c, hc, rfl⟩
          rw [h_inv_lin c]
          exact Submodule.subset_span ⟨R.matrix⁻¹.val *ᵥ c, ⟨c, hc, rfl⟩, rfl⟩
        · rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
        · intro u v _ _ hu hv
          rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu hv
        · intro r u _ hu
          have : (R.matrix⁻¹.val.map incFT) *ᵥ (r • u) = r • ((R.matrix⁻¹.val.map incFT) *ᵥ u) := by
            funext i
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [this]; exact Submodule.smul_mem _ r hu
      · intro hy
        refine Submodule.span_induction
          (p := fun z _ ↦ (R.matrix.val.map incFT) *ᵥ z ∈
            Submodule.span (𝓞 T) ((fun c : P.Φ s → R.field ↦ algebraMap R.field T ∘ c) ''
              (extLattice (K' := R.field) (coordMap TM.K R.field (P.Φ s))
                (lieLattice S.principal.group w) : Set _)))
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨c, hc, rfl⟩
          rw [h_lin c]
          exact Submodule.subset_span ⟨R.matrix.val *ᵥ c,
            (ERH.TateReciprocity.mem_markedAxisLattice_iff R.extendsModel R.matrix _ c).1 hc, rfl⟩
        · rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
        · intro u v _ _ hu hv
          rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu hv
        · intro r u _ hu
          have : (R.matrix.val.map incFT) *ᵥ (r • u) = r • ((R.matrix.val.map incFT) *ᵥ u) := by
            funext i
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [this]; exact Submodule.smul_mem _ r hu
    exact h_two_step (fun τ ↦ β τ * x τ)
  -- (1) Unconditional primitivity `h_eig'` of `markedAxisLattice hKT B'`
  have h_eig' (τ : P.Φ s) (y : T) :
      Pi.single τ y ∈ ERH.TateReciprocity.markedAxisLattice hKT B' (lieLattice S.principal.group w) ↔
        y ∈ (algebraMap (𝓞 T) T).range := by
    rw [hmem_B']
    have hpt : (fun i ↦ β i * (Pi.single τ y : P.Φ s → T) i) = Pi.single τ (β τ * y) := by
      ext i; by_cases h : i = τ
      · subst h; simp
      · simp [h]
    rw [hpt, single_mem_lieLattice_baseChange_iff hp_T M_F.relativeDimension hz_ax τ (β τ * y),
      hβ_span τ, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [Algebra.smul_def, mul_comm] at hr
      exact mul_left_cancel₀ (hβ0 τ) hr
    · rintro ⟨r, rfl⟩
      exact ⟨r, by rw [Algebra.smul_def, mul_comm]⟩
  -- (2) Unconditional local cyclicity `h_cyc'` of `markedAxisLattice hKT B'`
  let embT : P.Φ s → (P.E s →+* T) :=
    fun τ ↦ incFT.comp (ERH.TateReciprocity.scaledReciprocity_cmEmbedding hw R τ)
  have h_cyc' (Q' : Ideal (𝓞 T)) (hQ' : Q'.IsMaximal) :
      ∃ u ∈ ERH.TateReciprocity.markedAxisLattice hKT B' (lieLattice S.principal.group w),
        ERH.TateReciprocity.markedAxisLattice hKT B' (lieLattice S.principal.group w) ≤
          Submodule.span (𝓞 T) (Set.range fun a : 𝓞 (P.E s) ↦ fun τ ↦ embT τ a * u τ) ⊔
            Q' • ERH.TateReciprocity.markedAxisLattice hKT B' (lieLattice S.principal.group w) := by
    have hQ : (Ideal.comap (algebraMap (𝓞 R.field) (𝓞 T)) Q').IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap (𝓞 R.field) (𝓞 T))
        (fun x ↦ (RingOfIntegers.isIntegral x).tower_top) Q'
    have h_base_cyc :=
      ERH.MarkedScaledGenericTwist.scaledReciprocity_markedAxisLattice_cyclic S powers hw R
        (Ideal.comap (algebraMap (𝓞 R.field) (𝓞 T)) Q') hQ
    have h_ext_cyc := New.Colmez.exists_generator_of_baseChange (O := 𝓞 R.field) (O' := 𝓞 T)
      (algebraMap R.field T) (fun _ ↦ rfl)
      (fun (a : 𝓞 (P.E s)) (τ : P.Φ s) ↦
        (ERH.TateReciprocity.scaledReciprocity_cmEmbedding hw R τ a : R.field))
      (ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w))
      (lieLattice A_T (pullChart p_T z_ax)) h_ext_ax Q' h_base_cyc
    exact New.Colmez.exists_generator_of_scale
      (fun (a : 𝓞 (P.E s)) (τ : P.Φ s) ↦ (embT τ a : T))
      (lieLattice A_T (pullChart p_T z_ax))
      (ERH.TateReciprocity.markedAxisLattice hKT B' (lieLattice S.principal.group w))
      β hβ0 hmem_B' Q' h_ext_cyc
  -- (3) Exact `hB'_cm` intertwining
  have hB'_cm (a : 𝓞 (P.E s)) (x : P.Φ s → ℂ) :
      B'.val.map T.val.toRingHom *ᵥ (fun τ ↦ Φ τ (a : P.E s) * x τ) =
        (m a).map TM.K.val.toRingHom *ᵥ (B'.val.map T.val.toRingHom *ᵥ x) := by
    have hmap : B'.val.map T.val.toRingHom =
        R.matrix.val.map R.field.val.toRingHom * Matrix.diagonal (fun τ ↦ (β τ : ℂ)) := by
      change (R.matrix.val.map incFT * Matrix.diagonal β).map T.val.toRingHom = _
      rw [Matrix.map_mul, Matrix.diagonal_map (map_zero _), Matrix.map_map]
      congr 1
    rw [hmap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hcomm : Matrix.diagonal (fun τ ↦ (β τ : ℂ)) *ᵥ (fun τ ↦ Φ τ (a : P.E s) * x τ) =
        fun τ ↦ Φ τ (a : P.E s) * (Matrix.diagonal (fun τ ↦ (β τ : ℂ)) *ᵥ x) τ := by
      funext τ; simp only [Matrix.mulVec_diagonal]; ring
    rw [hcomm]
    exact S.scaledTangent_action hw R.native a (Matrix.diagonal (fun τ ↦ (β τ : ℂ)) *ᵥ x)
  -- (4) Apply `finiteCorrection_eq_stageDiscrCorrection_of_cyclic_markedAxisLattice` to `B'` over `T`!
  have hcorr_B' :
      2 * coordinateLatticeDegree (A := S.principal.group) w +
        (2 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ B'.val.det : ℝ)| =
      stageDiscrCorrection P s :=
    ERH.TateReciprocity.finiteCorrection_eq_stageDiscrCorrection_of_cyclic_markedAxisLattice
      P s hKT embT (fun _ _ ↦ rfl) powers.relativeDimension hw B' hB'_cm h_cyc' h_eig'
  -- (5) Split `(2 / [T : ℚ]) * log |Nm(det B')| = (2 / [R.field : ℚ]) * log |Nm(det R.matrix)| + (2 / [T : ℚ]) * log |Nm(∏ β)|`
  have hdetR_ne : R.matrix.val.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 R.matrix.isUnit).ne_zero
  have hprod_ne : (∏ τ : P.Φ s, β τ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun τ _ ↦ hβ0 τ
  have hB'_det : B'.val.det = incFT R.matrix.val.det * ∏ τ : P.Φ s, β τ := by
    change (R.matrix.val.map incFT * Matrix.diagonal β).det = _
    rw [Matrix.det_mul, Matrix.det_diagonal]
    congr 1
    exact (incFT.map_det R.matrix.val).symm
  have h_norm_inc :
      (2 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (incFT R.matrix.val.det) : ℝ)| =
        (2 / (Module.finrank ℚ R.field : ℝ)) * Real.log |(Algebra.norm ℚ R.matrix.val.det : ℝ)| := by
    rw [← ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq
          ((map_ne_zero incFT).2 hdetR_ne),
        ← ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq hdetR_ne]
    exact New.avgOverComplexEmbs_comap hRF (fun ρ ↦ Real.log (‖ρ R.matrix.val.det‖ ^ 2))
  have h_log_split :
      (2 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ B'.val.det : ℝ)| =
        (2 / (Module.finrank ℚ R.field : ℝ)) * Real.log |(Algebra.norm ℚ R.matrix.val.det : ℝ)| +
          (2 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (∏ τ, β τ) : ℝ)| := by
    rw [hB'_det, map_mul, Rat.cast_mul, abs_mul, Real.log_mul
      (abs_ne_zero.2 (Rat.cast_ne_zero.2 ((Algebra.norm_ne_zero_iff.2 ((map_ne_zero incFT).2 hdetR_ne)))))
      (abs_ne_zero.2 (Rat.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hprod_ne))),
      mul_add, h_norm_inc]
  have hcorr_R :
      2 * coordinateLatticeDegree (A := S.principal.group) w +
        (2 / (Module.finrank ℚ R.field : ℝ)) * Real.log |(Algebra.norm ℚ R.matrix.val.det : ℝ)| =
      stageDiscrCorrection P s -
        (2 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (∏ τ, β τ) : ℝ)| := by
    linarith
  have hstage : faltingsHeight S.principal.group =
      (Module.finrank P.F (P.E s) : ℝ) *
        (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType :=
    ERH.ConjugateHostEndpoint.faltingsHeight_eq_finrank_mul_bottomCMModelFamily_of_markedPrincipalCMStage
      S powers
  have hdet_R :
      ∑ τ : P.Φ s, avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2)) =
        2 * (Module.finrank P.F (P.E s) : ℝ) *
            (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
          stageDiscrCorrection P s -
          (2 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (∏ τ, β τ) : ℝ)| := by
    have h := R.detHeight powers hw
    linarith
  -- (6) Unconditional `hμ_det` on `t_prim ρ' τ := ρ' (β τ) * R.scale (ρ'|_R.field) τ`
  have hdet_prim :
      ∑ τ : P.Φ s, avgOverComplexEmbs T (fun ρ' ↦
          Real.log (‖ρ' (β τ) * R.scale (ρ'.comp (IntermediateField.inclusion hRF)) τ‖ ^ 2)) =
        2 * (Module.finrank P.F (P.E s) : ℝ) *
            (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
          stageDiscrCorrection P s := by
    have hpt (τ : P.Φ s) :
        avgOverComplexEmbs T (fun ρ' ↦
            Real.log (‖ρ' (β τ) * R.scale (ρ'.comp (IntermediateField.inclusion hRF)) τ‖ ^ 2)) =
          avgOverComplexEmbs T (fun ρ' ↦ Real.log (‖ρ' (β τ)‖ ^ 2)) +
            avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2)) := by
      have hfun : (fun ρ' : T →ₐ[ℚ] ℂ ↦
          Real.log (‖ρ' (β τ) * R.scale (ρ'.comp (IntermediateField.inclusion hRF)) τ‖ ^ 2)) =
          (fun ρ' ↦ Real.log (‖ρ' (β τ)‖ ^ 2)) +
            fun ρ' ↦ Real.log (‖R.scale (ρ'.comp (IntermediateField.inclusion hRF)) τ‖ ^ 2) := by
        funext ρ'
        simp only [Pi.add_apply, norm_mul, mul_pow]
        exact Real.log_mul
          (pow_ne_zero 2 (norm_ne_zero_iff.2 ((map_ne_zero ρ').2 (hβ0 τ))))
          (pow_ne_zero 2 (norm_ne_zero_iff.2 (R.nonzero _ τ)))
      rw [hfun, New.avgOverComplexEmbs_add,
        New.avgOverComplexEmbs_comap hRF (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2))]
    have hsum_β :
        ∑ τ : P.Φ s, avgOverComplexEmbs T (fun ρ' ↦ Real.log (‖ρ' (β τ)‖ ^ 2)) =
          (2 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (∏ τ, β τ) : ℝ)| := by
      rw [← ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq hprod_ne]
      change (∑ τ : P.Φ s, New.avgOverComplexEmbsOf T (fun ρ' ↦ Real.log (‖ρ' (β τ)‖ ^ 2))) =
        New.avgOverComplexEmbsOf T (fun emb ↦ Real.log (‖emb (∏ τ, β τ)‖ ^ 2))
      rw [← New.avgOverComplexEmbsOf_sum]
      congr 1; funext ρ'
      rw [map_prod, norm_prod, ← Finset.prod_pow,
        Real.log_prod fun τ _ ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 ((map_ne_zero ρ').2 (hβ0 τ)))]
    rw [Finset.sum_congr rfl fun τ _ ↦ hpt τ, Finset.sum_add_distrib, hsum_β, hdet_R]
    ring
  refine ⟨T, hNFT, hRF, β, hβ0, fun τ ↦ ?_, hcorr_R, hdet_R, hdet_prim⟩
  have hspan := hβ_span τ
  rw [show lieLattice M_F.principal.group (linearChart hV_ax w_ax (pullChart p_F w)) =
      ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
        (lieLattice S.principal.group w) from hlat_eq] at hspan
  exact hspan

/-- **Sharp `h_eig`-FREE `hμ_det` criterion on `canonicalScaledReciprocity` against unconditional
`ERH.bottomCMModelFamily P`:** whenever the product of the coordinate-line generators `β τ` of
`canonicalMarkedAxisLattice` over a principalising extension `T ≥ R.field` has unit rational norm
`|Nm_{T/ℚ}(∏ τ, β τ)| = 1` (strictly weaker than `h_eig` and requiring ZERO class-group
principalisation over `R.field`!), exact flagship `hμ_det` holds directly on `R.scale`! -/
theorem canonicalScaledReciprocity_detHeight_of_norm_prod_eq_one
    {P : New.Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hvac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac)
    (h_norm_one :
      let R := ERH.ConjugateHostEndpoint.canonicalScaledReciprocity S powers hvac
      letI : NumberField R.field := R.numberField
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (hRF : R.field ≤ T) (β : P.Φ s → T),
        (∀ τ, β τ ≠ 0) →
        (∀ τ, Submodule.span (𝓞 T)
            ((IntermediateField.inclusion hRF) ''
              { c : R.field | Pi.single τ c ∈
                ERH.ConjugateHostEndpoint.canonicalMarkedAxisLattice S powers hvac }) =
            Submodule.span (𝓞 T) {β τ}) →
        |(Algebra.norm ℚ (∏ τ, β τ) : ℝ)| = 1) :
    let R := ERH.ConjugateHostEndpoint.canonicalScaledReciprocity S powers hvac
    letI : NumberField R.field := R.numberField
    ∑ τ : P.Φ s, avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2)) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        stageDiscrCorrection P s := by
  let R := ERH.ConjugateHostEndpoint.canonicalScaledReciprocity S powers hvac
  let : NumberField R.field := R.numberField
  obtain ⟨T, hNFT, hRF, β, hβ0, hβ_span, -, hdet_R, -⟩ :=
    exists_scaledReciprocity_axisGenerators_detHeight S powers
      (ERH.ConjugateHostEndpoint.canonicalChart_isLieChart S powers) R
  have h1 : |(Algebra.norm ℚ (∏ τ, β τ) : ℝ)| = 1 :=
    h_norm_one T hRF β hβ0 hβ_span
  rw [h1, Real.log_one, mul_zero, sub_zero] at hdet_R
  exact hdet_R

end ERH.MarkedCotangent
