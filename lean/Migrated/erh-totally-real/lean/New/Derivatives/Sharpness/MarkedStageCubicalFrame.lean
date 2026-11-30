import New.Derivatives.Divisibility.CMCartierMarkedStage
import New.Derivatives.Sharpness.BoundAttained
import New.Derivatives.Sharpness.FiveCopyFromTate
import New.Derivatives.Sharpness.OffLevelPrincipalChart
import New.Derivatives.Vacuum.JointStageRealization

/-!
# General-`k` Cubical Frame & Integral CM Endomorphisms from `PrincipalOffLevelLocalChart`

**Next consumer:** `New.Derivatives.Sharpness.All` (LIVE on `Main.lean`), `FiveCopyFromCube`,
`H1CubicalCharacterBridge`, `FiveCopyFromTate`, and `ERH.main_of_thetaModel_cubicalSections`
(`EndpointInputs.lean`).

## Main Results

1. **§1. Pure Power-Series Cubical & Symmetry Transport (`valRingCp p`):**
   - `ERH.GeometricSuppliers.hasCubicalFrameAt_of_extendField_of_v_eq_one`: field-extension
     invariance of `HasCubicalFrameAt` under `ERH.ThetaModel.extendField_of_v_eq_one`.
   - `ERH.GeometricSuppliers.hasIntegralCube_of_mul_integralUnit`: multiplying a frame by any
     integral formal unit `w(x)` preserves `CubicalMultiplication.HasIntegralCube` whenever
     `HasIntegralAddition Z` holds.
   - `ERH.GeometricSuppliers.integral_symm_of_mul_integralUnit`: multiplying a frame by `w(x)`
     preserves the integral symmetry quotient whenever `[-1]` is an integral formal endomorphism.
2. **§2. General-`k` `HasCubicalFrameAt` & All `𝓞 (P.E s)`-Endomorphisms from `C/END-26`'s
   `PrincipalOffLevelLocalChart` (`hasCubicalFrameAt_and_endomorphisms_of_principalOffLevelLocalChart`):**
   for **EVERY** totally real number field `k`, **EVERY** `P : New.Parameters k`, **EVERY**
   `D : New.Data P`, **EVERY** `TM : ERH.ThetaModel P D.towerExp` with `TM.v = 1`, **EVERY**
   `G : MarkedPrincipalCMStage P D.towerExp F` (`F ≥ TM.K`) with `[HasProjEmbedding G.principal.group.hom]`,
   and **EVERY** prime `p` (INCLUDING `p = 2`, `p = P.d`, split, inert, ramified, and wild —
   using the unsquared integral `Pic.CubeLaw` from `PrincipalThetaModel.integralCubeLaw_of_markedThetaPowers`,
   with ZERO `3 ≤ p` hypothesis and ZERO unramifiedness hypothesis!), a single
   `PrincipalOffLevelLocalChart` (the **exact** local chart already supplied for `C/END-26`
   off-level `hFJ`!) unconditionally produces:
   - `HasCubicalFrameAt (D := D) TM p` (all three clauses `group`, `cube`, `symm`), AND
   - for EVERY `a : 𝓞 (P.E D.towerExp)`, an integral formal endomorphism
     `Sa : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)` with `constantCoeff (Sa τ) = 0` and
     `((Sa τ).map (New.valRingCp p).subtype).subst X₁ = rescale (fun σ ↦ ιₚ (Φ σ a)) (X₁ τ)`
     (in particular multiplication-by-`p` `Sp` for `FiveCopyFromTate` and `UnramifiedTateFirstExitData`,
     and every CM endomorphism `Sb` / `Sb'`!).
3. **§3. Unified `ERH.LowerWitness` Endpoint Assembly (`allDataH1LocalFormalModuleBound_of_markedStage_localCharts`,
   `lowerWitness_of_markedStage_localCharts_and_cubicalH1`):** shares ONE `PrincipalOffLevelLocalChart`
   family on `MarkedPrincipalCMStage` (matching `ERH.canonicalCMStage` + `hvac` + `hN₀` on
   `ERH.main_of_thetaModel_cubicalSections` verbatim!) across BOTH `C/END-26` and `C/END-28`, with
   ZERO `HasCubicalFrameAt` hypothesis at ANY prime (including `p = 2`!).
-/

noncomputable section

open New New.MarkedFrame New.Variety New.Raynaud NumberField MvPowerSeries AlgebraicGeometry
  CategoryTheory PointFn ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical MonoidalCategory Topology

namespace ERH.GeometricSuppliers

/-! ## §1. Pure Power-Series Cubical & Symmetry Transport -/

section PureTransport

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase}

/-- Field-extension invariance of `HasCubicalFrameAt` under `extendField_of_v_eq_one`. -/
theorem hasCubicalFrameAt_of_extendField_of_v_eq_one {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) (hv : TM.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : TM.K ≤ F)
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (H : HasCubicalFrameAt (D := D) (TM.extendField_of_v_eq_one hv F hKF) p) :
    HasCubicalFrameAt (D := D) TM p := by
  have hU : (TM.extendField_of_v_eq_one hv F hKF).U.map
      (New.ιₚ.comp (TM.extendField_of_v_eq_one hv F hKF).K.val.toRingHom) =
      TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) := by
    change (TM.U.map (IntermediateField.inclusion hKF).toRingHom).map (New.ιₚ.comp F.val.toRingHom) = _
    rw [MvPowerSeries.map_map]; rfl
  have hX : (fun τ ↦ ((TM.extendField_of_v_eq_one hv F hKF).X τ).map
      (New.ιₚ.comp (TM.extendField_of_v_eq_one hv F hKF).K.val.toRingHom)) =
      fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom) := by
    funext τ
    change ((TM.X τ).map (IntermediateField.inclusion hKF).toRingHom).map (New.ιₚ.comp F.val.toRingHom) = _
    rw [MvPowerSeries.map_map]; rfl
  simpa only [HasCubicalFrameAt, hU, hX] using H

variable {σ : Type} [Fintype σ] {p : ℕ} [Fact p.Prime]

private lemma exists_integral_blockLog_lift {I : Type} [Fintype I] [DecidableEq I]
    {Z : σ → MvPowerSeries σ ℂ_[p]} (hZ₀ : ∀ i, constantCoeff (Z i) = 0)
    (hadd : ERH.CubicalMultiplication.HasIntegralAddition (p := p) Z) (S : Finset I) :
    ∃ F : σ → MvPowerSeries (I × σ) (New.valRingCp p),
      (∀ i, constantCoeff (F i) = 0) ∧
      ∀ i, ERH.CubicalMultiplication.blockLog Z S i = (Z i).subst (fun j ↦ New.seriesToCp (F j)) := by
  obtain ⟨A, hA₀, hA⟩ := hadd
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, fun _ ↦ map_zero _, fun i ↦ ?_⟩
    have h0 : (fun j : σ ↦ New.seriesToCp ((0 : σ → MvPowerSeries (I × σ) (New.valRingCp p)) j)) = 0 := by
      funext j; exact map_zero _
    rw [ERH.CubicalMultiplication.blockLog, Finset.sum_empty, h0]
    exact (MvPowerSeries.subst_zero_of_constantCoeff_zero (hZ₀ i)).symm
  | insert a S ha ih =>
    obtain ⟨F, hF₀, hF⟩ := ih
    let g : Fin 2 × σ → MvPowerSeries (I × σ) (New.valRingCp p) := fun v ↦
      if v.1 = 0 then MvPowerSeries.X (a, v.2) else F v.2
    have hg₀ (v : Fin 2 × σ) : constantCoeff (g v) = 0 := by
      dsimp only [g]; split_ifs
      · exact MvPowerSeries.constantCoeff_X _
      · exact hF₀ v.2
    refine ⟨fun i ↦ (A i).subst g,
      fun i ↦ constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hg₀) hg₀ (hA₀ i),
      fun i ↦ ?_⟩
    have hA_sub : HasSubst (fun j : σ ↦ New.seriesToCp (A j)) :=
      hasSubst_of_constantCoeff_zero fun j ↦ by rw [New.seriesToCp, constantCoeff_map, hA₀ j]; rfl
    have hg_cp_sub : HasSubst (fun v : Fin 2 × σ ↦ New.seriesToCp (g v)) :=
      hasSubst_of_constantCoeff_zero fun v ↦ by rw [New.seriesToCp, constantCoeff_map, hg₀ v]; rfl
    have h1 := congrArg (fun f : MvPowerSeries (Fin 2 × σ) ℂ_[p] ↦
      f.subst (fun v ↦ New.seriesToCp (g v))) (hA i)
    rw [subst_comp_subst_apply hA_sub hg_cp_sub] at h1
    have hlhs : (fun j : σ ↦ (New.seriesToCp (A j)).subst (fun v ↦ New.seriesToCp (g v))) =
        fun j ↦ New.seriesToCp ((A j).subst g) := funext fun j ↦ by
      rw [New.seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hg₀)]
    rw [hlhs] at h1
    dsimp only
    rw [h1]
    rw [ERH.CubicalMultiplication.blockLog, Finset.sum_insert ha,
      ERH.CubicalMultiplication.blockLog, Fin.sum_univ_two,
      ← coe_substAlgHom hg_cp_sub, map_add, coe_substAlgHom hg_cp_sub]
    congr 1
    · rw [rename_eq_subst (Prod.mk (0 : Fin 2)),
        subst_comp_subst_apply (HasSubst.X_comp (Prod.mk (0 : Fin 2))) hg_cp_sub,
        rename_eq_subst (Prod.mk a)]
      congr 1; funext j
      simp only [Function.comp_apply, subst_X hg_cp_sub, g, ↓reduceIte, New.seriesToCp, map_X]
    · rw [rename_eq_subst (Prod.mk (1 : Fin 2)),
        subst_comp_subst_apply (HasSubst.X_comp (Prod.mk (1 : Fin 2))) hg_cp_sub,
        ← ERH.CubicalMultiplication.blockLog, hF i]
      congr 1; funext j
      simp only [Function.comp_apply, subst_X hg_cp_sub, g, one_ne_zero, ↓reduceIte]

private lemma div_mul_div_ternary {G : Type*} [CommGroup G]
    (a₁ b₁ c₁ d₁ e₁ f₁ g₁ a₂ b₂ c₂ d₂ e₂ f₂ g₂ : G) :
    (a₁ * a₂) * (b₁ * b₂) * (c₁ * c₂) * (d₁ * d₂) / ((e₁ * e₂) * (f₁ * f₂) * (g₁ * g₂)) =
      (a₁ * b₁ * c₁ * d₁ / (e₁ * f₁ * g₁)) * (a₂ * b₂ * c₂ * d₂ / (e₂ * f₂ * g₂)) := by
  rw [div_mul_div_comm]; congr 1 <;> ac_rfl

/-- Multiplying a frame by an integral formal unit `w(x)` (`u₂.val.subst Z = seriesToCp w.val`)
preserves `CubicalMultiplication.HasIntegralCube` whenever `HasIntegralAddition Z` holds. -/
theorem hasIntegralCube_of_mul_integralUnit
    {Z : σ → MvPowerSeries σ ℂ_[p]} (hZ₀ : ∀ i, constantCoeff (Z i) = 0)
    (hadd : ERH.CubicalMultiplication.HasIntegralAddition (p := p) Z)
    {u₁ u₂ : (MvPowerSeries σ ℂ_[p])ˣ}
    {w : (MvPowerSeries σ (New.valRingCp p))ˣ}
    (hu₂ : u₂.val.subst Z = New.seriesToCp w.val)
    (hc : ERH.CubicalMultiplication.HasIntegralCube Z hZ₀ (u₁ * u₂)) :
    ERH.CubicalMultiplication.HasIntegralCube Z hZ₀ u₁ := by
  have hblk_u₂ (S : Finset (Fin 3)) :
      ∃ W : (MvPowerSeries (Fin 3 × σ) (New.valRingCp p))ˣ,
        Units.map (New.seriesToCp (p := p) (σ := Fin 3 × σ)).toMonoidHom W =
          ERH.CubicalMultiplication.blockFrame Z hZ₀ u₂ S := by
    obtain ⟨F, hF₀, hF⟩ := exists_integral_blockLog_lift (I := Fin 3) hZ₀ hadd S
    have hF_sub : HasSubst F := hasSubst_of_constantCoeff_zero hF₀
    refine ⟨Units.map (substAlgHom hF_sub).toMonoidHom w, Units.ext ?_⟩
    rw [ERH.CubicalMultiplication.blockFrame_val]
    have hl : (Units.map (New.seriesToCp (p := p) (σ := Fin 3 × σ)).toMonoidHom
        (Units.map (substAlgHom hF_sub).toMonoidHom w)).val = New.seriesToCp (w.val.subst F) := by
      dsimp only [Units.map]; exact congrArg New.seriesToCp (substAlgHom_apply hF_sub w.val)
    rw [hl]
    rw [show ERH.CubicalMultiplication.blockLog Z S =
        fun j ↦ (Z j).subst (fun k ↦ New.seriesToCp (F k)) from funext hF,
      ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hZ₀)
        (hasSubst_of_constantCoeff_zero fun k ↦ by rw [New.seriesToCp, constantCoeff_map, hF₀ k]; rfl),
      hu₂, New.seriesToCp, ← map_subst hF_sub]
  choose W hW using hblk_u₂
  let W_quot : (MvPowerSeries (Fin 3 × σ) (New.valRingCp p))ˣ :=
    (W Finset.univ * W {0} * W {1} * W {2}) / (W {0, 1} * W {0, 2} * W {1, 2})
  have hW_quot :
      Units.map (New.seriesToCp (p := p) (σ := Fin 3 × σ)).toMonoidHom W_quot =
        ERH.CubicalMultiplication.ternaryQuotient (ERH.CubicalMultiplication.blockFrame Z hZ₀ u₂) := by
    simp only [W_quot, ERH.CubicalMultiplication.ternaryQuotient, map_div, map_mul, hW]
  have hblk_mul (S : Finset (Fin 3)) :
      ERH.CubicalMultiplication.blockFrame Z hZ₀ (u₁ * u₂) S =
        ERH.CubicalMultiplication.blockFrame Z hZ₀ u₁ S *
        ERH.CubicalMultiplication.blockFrame Z hZ₀ u₂ S := by
    apply Units.ext
    simp only [ERH.CubicalMultiplication.blockFrame_val, Units.val_mul]
    have hsub : HasSubst (ERH.CubicalMultiplication.blockLog Z S) :=
      hasSubst_of_constantCoeff_zero fun i ↦ by
        simp [ERH.CubicalMultiplication.blockLog, constantCoeff_rename, hZ₀]
    rw [← coe_substAlgHom hsub, map_mul]
  have hquot_mul :
      ERH.CubicalMultiplication.ternaryQuotient (ERH.CubicalMultiplication.blockFrame Z hZ₀ (u₁ * u₂)) =
        ERH.CubicalMultiplication.ternaryQuotient (ERH.CubicalMultiplication.blockFrame Z hZ₀ u₁) *
        ERH.CubicalMultiplication.ternaryQuotient (ERH.CubicalMultiplication.blockFrame Z hZ₀ u₂) := by
    simp only [ERH.CubicalMultiplication.ternaryQuotient, hblk_mul]
    exact div_mul_div_ternary _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨U, hU⟩ := hc
  refine ⟨U / W_quot, ?_⟩
  rw [map_div, hU, hW_quot, hquot_mul, mul_div_cancel_right]

/-- Multiplying a frame by an integral formal unit `w(x)` preserves the integral symmetry quotient
whenever `[-1]` is an integral formal endomorphism in `x`. -/
theorem integral_symm_of_mul_integralUnit
    {Z x : σ → MvPowerSeries σ ℂ_[p]}
    (hZ₀ : ∀ i, constantCoeff (Z i) = 0) (hx₀ : ∀ i, constantCoeff (x i) = 0)
    (hxZ : ∀ i, (x i).subst Z = MvPowerSeries.X i)
    {G_neg : σ → MvPowerSeries σ (New.valRingCp p)}
    (hG_neg₀ : ∀ i, constantCoeff (G_neg i) = 0)
    (hG_neg : ∀ i, rescale (fun _ : σ ↦ (-1 : ℂ_[p])) (x i) = (New.seriesToCp (G_neg i)).subst x)
    {u₁ u₂ : (MvPowerSeries σ ℂ_[p])ˣ}
    {w : (MvPowerSeries σ (New.valRingCp p))ˣ}
    (hu₂ : u₂.val = (New.seriesToCp w.val).subst x)
    (hsym : (ERH.CubicalMultiplication.scalarFrame Z hZ₀ (u₁ * u₂) (-1) /
        ERH.CubicalMultiplication.multipleFrame Z hZ₀ (u₁ * u₂) 1).val ∈
      (New.seriesToCp (p := p) (σ := σ)).range) :
    (ERH.CubicalMultiplication.scalarFrame Z hZ₀ u₁ (-1) /
        ERH.CubicalMultiplication.multipleFrame Z hZ₀ u₁ 1).val ∈
      (New.seriesToCp (p := p) (σ := σ)).range := by
  have hZ_sub : HasSubst Z := hasSubst_of_constantCoeff_zero hZ₀
  have hx_sub : HasSubst x := hasSubst_of_constantCoeff_zero hx₀
  have hnegZ_sub : HasSubst (fun i : σ ↦ (-1 : ℂ_[p]) • Z i) :=
    hasSubst_of_constantCoeff_zero fun i ↦ by rw [smul_eq_C_mul, map_mul, hZ₀ i, mul_zero]
  have hG_sub : HasSubst G_neg := hasSubst_of_constantCoeff_zero hG_neg₀
  have hx_negZ (i : σ) : (x i).subst (fun j ↦ (-1 : ℂ_[p]) • Z j) = New.seriesToCp (G_neg i) := by
    have h1 : rescale (fun _ : σ ↦ (-1 : ℂ_[p])) (x i) =
        (x i).subst ((fun _ : σ ↦ (-1 : ℂ_[p])) • MvPowerSeries.X) := rescale_eq_subst _ _
    have h2 := congrArg (fun f : MvPowerSeries σ ℂ_[p] ↦ f.subst Z) (hG_neg i)
    rw [h1, subst_comp_subst_apply (.smul_X _) hZ_sub, subst_comp_subst_apply hx_sub hZ_sub,
      show (fun j : σ ↦ (x j).subst Z) = MvPowerSeries.X from funext hxZ,
      MvPowerSeries.subst_self, id_eq] at h2
    refine Eq.trans ?_ h2
    congr 1; funext j
    change (-1 : ℂ_[p]) • Z j = ((-1 : ℂ_[p]) • (MvPowerSeries.X j : MvPowerSeries σ ℂ_[p])).subst Z
    rw [subst_smul hZ_sub, subst_X hZ_sub]
  have h_u₂_neg : (ERH.CubicalMultiplication.scalarFrame Z hZ₀ u₂ (-1)).val =
      New.seriesToCp (w.val.subst G_neg) := by
    rw [ERH.CubicalMultiplication.scalarFrame_val, hu₂, subst_comp_subst_apply hx_sub hnegZ_sub,
      show (fun i ↦ (x i).subst (fun j ↦ (-1 : ℂ_[p]) • Z j)) = fun i ↦ New.seriesToCp (G_neg i) from
        funext hx_negZ,
      New.seriesToCp, ← map_subst hG_sub]
  have h_u₂_one : (ERH.CubicalMultiplication.multipleFrame Z hZ₀ u₂ 1).val = New.seriesToCp w.val := by
    rw [ERH.CubicalMultiplication.multipleFrame_val]
    simp only [one_smul]
    rw [hu₂, subst_comp_subst_apply hx_sub hZ_sub,
      show (fun i ↦ (x i).subst Z) = MvPowerSeries.X from funext hxZ,
      MvPowerSeries.subst_self, id_eq]
  let w_neg : (MvPowerSeries σ (New.valRingCp p))ˣ := Units.map (substAlgHom hG_sub).toMonoidHom w
  let q_u₂ : (MvPowerSeries σ (New.valRingCp p))ˣ := w_neg / w
  have hq_u₂ : Units.map (New.seriesToCp (p := p) (σ := σ)).toMonoidHom q_u₂ =
      ERH.CubicalMultiplication.scalarFrame Z hZ₀ u₂ (-1) /
        ERH.CubicalMultiplication.multipleFrame Z hZ₀ u₂ 1 := by
    simp only [q_u₂, map_div]
    congr 1
    · apply Units.ext
      have hl : (Units.map (New.seriesToCp (p := p) (σ := σ)).toMonoidHom w_neg).val =
          New.seriesToCp (w.val.subst G_neg) := by
        dsimp only [w_neg, Units.map]; exact congrArg New.seriesToCp (substAlgHom_apply hG_sub w.val)
      rw [hl]
      exact h_u₂_neg.symm
    · exact Units.ext h_u₂_one.symm
  have hmul_s : ERH.CubicalMultiplication.scalarFrame Z hZ₀ (u₁ * u₂) (-1) =
      ERH.CubicalMultiplication.scalarFrame Z hZ₀ u₁ (-1) *
      ERH.CubicalMultiplication.scalarFrame Z hZ₀ u₂ (-1) := by
    apply Units.ext
    rw [Units.val_mul, ERH.CubicalMultiplication.scalarFrame_val, ERH.CubicalMultiplication.scalarFrame_val,
      ERH.CubicalMultiplication.scalarFrame_val, Units.val_mul, ← coe_substAlgHom hnegZ_sub, map_mul]
  have hmul_m : ERH.CubicalMultiplication.multipleFrame Z hZ₀ (u₁ * u₂) 1 =
      ERH.CubicalMultiplication.multipleFrame Z hZ₀ u₁ 1 *
      ERH.CubicalMultiplication.multipleFrame Z hZ₀ u₂ 1 := by
    apply Units.ext
    rw [Units.val_mul, ERH.CubicalMultiplication.multipleFrame_val, ERH.CubicalMultiplication.multipleFrame_val,
      ERH.CubicalMultiplication.multipleFrame_val, Units.val_mul]
    simp only [one_smul]
    rw [← coe_substAlgHom hZ_sub, map_mul]
  obtain ⟨S_tot, hS_tot⟩ := hsym
  refine ⟨S_tot * q_u₂⁻¹.val, ?_⟩
  rw [map_mul, hS_tot]
  have hdiv :
      (ERH.CubicalMultiplication.scalarFrame Z hZ₀ (u₁ * u₂) (-1) /
          ERH.CubicalMultiplication.multipleFrame Z hZ₀ (u₁ * u₂) 1) *
        (ERH.CubicalMultiplication.scalarFrame Z hZ₀ u₂ (-1) /
          ERH.CubicalMultiplication.multipleFrame Z hZ₀ u₂ 1)⁻¹ =
      ERH.CubicalMultiplication.scalarFrame Z hZ₀ u₁ (-1) /
        ERH.CubicalMultiplication.multipleFrame Z hZ₀ u₁ 1 := by
    rw [hmul_s, hmul_m, inv_div, div_mul_div_comm]
    refine (div_eq_div_iff_mul_eq_mul).2 ?_
    apply Units.ext; simp only [Units.val_mul]; ring
  have hinv : New.seriesToCp q_u₂⁻¹.val =
      ((ERH.CubicalMultiplication.scalarFrame Z hZ₀ u₂ (-1) /
        ERH.CubicalMultiplication.multipleFrame Z hZ₀ u₂ 1)⁻¹).val := by
    have := congrArg (fun u : (MvPowerSeries σ ℂ_[p])ˣ ↦ u⁻¹.val) hq_u₂
    rw [← map_inv, Units.coe_map] at this
    exact this
  rw [hinv, ← Units.val_mul, hdiv]

/-- Converts `CMCartierMarkedStage.exists_sym_and_rosati_of_markedStage`'s exponential-log
symmetry unit `(expSubst (L_of 1 - L_of (-1))).subst Z = seriesToCp h` (`h(0) = 1`) into
`CubicalFrameOfChart`'s symmetry quotient `scalarFrame Z u (-1) / multipleFrame Z u 1 ∈ seriesToCp.range`. -/
theorem integral_symm_of_expSubst_log
    {Z : σ → MvPowerSeries σ ℂ_[p]} (hZ₀ : ∀ i, constantCoeff (Z i) = 0)
    {u : (MvPowerSeries σ ℂ_[p])ˣ} (hu₀ : constantCoeff u.val = 1)
    {h : MvPowerSeries σ (New.valRingCp p)} (hh₀ : constantCoeff h = 1)
    (hsym : (New.expSubst (New.mvLogOf u.val -
        rescale (fun _ : σ ↦ (-1 : ℂ_[p])) (New.mvLogOf u.val))).subst Z =
      New.seriesToCp h) :
    (ERH.CubicalMultiplication.scalarFrame Z hZ₀ u (-1) /
        ERH.CubicalMultiplication.multipleFrame Z hZ₀ u 1).val ∈
      (New.seriesToCp (p := p) (σ := σ)).range := by
  have hZ_sub : HasSubst Z := hasSubst_of_constantCoeff_zero hZ₀
  have hL₀ : constantCoeff (New.mvLogOf u.val) = 0 := New.constantCoeff_mvLogOf hu₀
  have hLneg₀ : constantCoeff (rescale (fun _ : σ ↦ (-1 : ℂ_[p])) (New.mvLogOf u.val)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
      coeff_zero_eq_constantCoeff_apply, hL₀]
  have hexp_L : New.expSubst (New.mvLogOf u.val) = u.val := New.expSubst_mvLogOf hu₀
  have hexp_Lneg : New.expSubst (rescale (fun _ : σ ↦ (-1 : ℂ_[p])) (New.mvLogOf u.val)) =
      rescale (fun _ : σ ↦ (-1 : ℂ_[p])) u.val := by
    conv_rhs => rw [← hexp_L]
    rw [New.expSubst, New.expSubst, PowerSeries.subst_def, PowerSeries.subst_def]
    conv_rhs => rw [rescale_eq_subst]
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun _ ↦ hL₀) (.smul_X _)]
    congr 1; funext _; rw [rescale_eq_subst]
  have hprod : New.expSubst (New.mvLogOf u.val -
      rescale (fun _ : σ ↦ (-1 : ℂ_[p])) (New.mvLogOf u.val)) *
      rescale (fun _ : σ ↦ (-1 : ℂ_[p])) u.val = u.val := by
    rw [← hexp_Lneg, ← New.expSubst_add _ (by rw [map_sub, hL₀, hLneg₀, sub_self]) hLneg₀,
      sub_add_cancel, hexp_L]
  have hprodZ := congrArg (fun f : MvPowerSeries σ ℂ_[p] ↦ f.subst Z) hprod
  rw [← coe_substAlgHom hZ_sub, map_mul, coe_substAlgHom hZ_sub, hsym] at hprodZ
  have h_resc_Z : (rescale (fun _ : σ ↦ (-1 : ℂ_[p])) u.val).subst Z =
      (ERH.CubicalMultiplication.scalarFrame Z hZ₀ u (-1)).val := by
    rw [ERH.CubicalMultiplication.scalarFrame_val, rescale_eq_subst, subst_comp_subst_apply (.smul_X _) hZ_sub]
    congr 1; funext i
    change ((-1 : ℂ_[p]) • (MvPowerSeries.X i : MvPowerSeries σ ℂ_[p])).subst Z = (-1 : ℂ_[p]) • Z i
    rw [subst_smul hZ_sub, subst_X hZ_sub]
  have h_one_Z : u.val.subst Z = (ERH.CubicalMultiplication.multipleFrame Z hZ₀ u 1).val := by
    rw [ERH.CubicalMultiplication.multipleFrame_val]; simp only [one_smul]
  rw [h_resc_Z, h_one_Z] at hprodZ
  have hu_h : IsUnit h := MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [hh₀]; exact isUnit_one)
  refine ⟨hu_h.unit⁻¹.val, ?_⟩
  have h_eq : Units.map (New.seriesToCp (p := p) (σ := σ)).toMonoidHom hu_h.unit *
      ERH.CubicalMultiplication.scalarFrame Z hZ₀ u (-1) =
      ERH.CubicalMultiplication.multipleFrame Z hZ₀ u 1 := by
    apply Units.ext
    rw [Units.val_mul, Units.coe_map]
    change New.seriesToCp hu_h.unit.val * _ = _
    simpa only [IsUnit.unit_spec] using hprodZ
  have h_div : ERH.CubicalMultiplication.scalarFrame Z hZ₀ u (-1) /
      ERH.CubicalMultiplication.multipleFrame Z hZ₀ u 1 =
      (Units.map (New.seriesToCp (p := p) (σ := σ)).toMonoidHom hu_h.unit)⁻¹ := by
    rw [div_eq_iff_eq_mul, ← h_eq, mul_comm (Units.map _ _), ← mul_assoc, mul_comm _ (ERH.CubicalMultiplication.scalarFrame _ _ _ _),
      mul_assoc, inv_mul_cancel, mul_one]
  rw [h_div, ← map_inv]
  rfl

end PureTransport

/-! ## §1b. Unsquared Integral Cube Frame for ALL Primes (including `p = 2`!) from `Pic.CubeLaw` -/

section UnsquaredCubeAllPrimes

open CategoryTheory.MonoidalCategory New.Space Filter

private structure UnsqAnalyticBasis {X : Scheme.{0}} {I V : Type} [FinComplexSpace V]
    (L : New.LineBundle X I) (e : V → (Spec (CommRingCat.of ℂ) ⟶ X)) where
  basis : V → I → ℂ
  nonzero : ∀ z i, LandsIn (e z) (L.opens i) → basis z i ≠ 0
  analytic : ∀ z i, LandsIn (e z) (L.opens i) → AnalyticAt ℂ (basis · i) z
  transition : ∀ z i j, LandsIn (e z) (L.opens i) → LandsIn (e z) (L.opens j) →
    basis z i * L.transition i j _ (e z) = basis z j

namespace UnsqAnalyticBasis

variable {X Y : Scheme.{0}} {I J V W : Type} [FinComplexSpace V] [FinComplexSpace W]
variable {L : New.LineBundle X I} {N : New.LineBundle X J} {e : V → (Spec (CommRingCat.of ℂ) ⟶ X)}

private def pull (b : UnsqAnalyticBasis L e) (q : Y ⟶ X) (e' : W → (Spec (CommRingCat.of ℂ) ⟶ Y))
    (f : W → V) (hf : ∀ z, AnalyticAt ℂ f z) (he : ∀ z, e' z ≫ q = e (f z)) :
    UnsqAnalyticBasis (L.pull q) e' where
  basis z i := b.basis (f z) i
  nonzero z i hi := b.nonzero _ _ (he z ▸ landsIn_preimage.mp hi)
  analytic z i hi := (b.analytic _ _ (he z ▸ landsIn_preimage.mp hi)).comp (hf z)
  transition z i j hi hj := by
    change _ * L.transition i j _ (e' z ≫ q) = _
    rw [he]
    exact b.transition _ _ _ (he z ▸ landsIn_preimage.mp hi) (he z ▸ landsIn_preimage.mp hj)

private def mul (b : UnsqAnalyticBasis L e) (b' : UnsqAnalyticBasis N e) :
    UnsqAnalyticBasis (L.mul N) e where
  basis z ij := b.basis z ij.1 * b'.basis z ij.2
  nonzero z ij hi := mul_ne_zero (b.nonzero _ _ (landsIn_inf.mp hi).1) (b'.nonzero _ _ (landsIn_inf.mp hi).2)
  analytic z ij hi := (b.analytic _ _ (landsIn_inf.mp hi).1).mul (b'.analytic _ _ (landsIn_inf.mp hi).2)
  transition z ij kl hi hj := by
    obtain ⟨hi₁, hi₂⟩ := landsIn_inf.mp hi
    obtain ⟨hj₁, hj₂⟩ := landsIn_inf.mp hj
    simp only [New.LineBundle.mul_transition, Pi.mul_apply]
    rw [mul_mul_mul_comm (b.basis z ij.1) _ _ _, b.transition _ _ _ hi₁ hj₁, b'.transition _ _ _ hi₂ hj₂]

private def inv (b : UnsqAnalyticBasis L e) : UnsqAnalyticBasis L.inv e where
  basis z i := (b.basis z i)⁻¹
  nonzero z i h := inv_ne_zero (b.nonzero _ _ h)
  analytic z i h := (b.analytic _ _ h).inv (b.nonzero _ _ h)
  transition z i j hi hj := by
    change (b.basis z i)⁻¹ * L.transition j i _ (e z) = (b.basis z j)⁻¹
    have he := b.transition z j i hj hi
    field_simp [b.nonzero z i hi, b.nonzero z j hj]
    exact (mul_comm ..).trans he

private def value (b : UnsqAnalyticBasis L e) (s : I → PointFn X) (z : V) :=
  let j := (L.exists_landsIn (e z)).choose
  b.basis z j * s j _ (e z)

private theorem value_eq (b : UnsqAnalyticBasis L e) {s : I → PointFn X} (hs : L.IsSection s)
    (z : V) (i : I) (hi : LandsIn (e z) (L.opens i)) : b.value s z = b.basis z i * s i _ (e z) := by
  let j := (L.exists_landsIn (e z)).choose
  have hj := (L.exists_landsIn (e z)).choose_spec
  change b.basis z j * s j _ (e z) = _
  rw [hs.2 j i _ _ hj hi, ← mul_assoc, b.transition _ j i hj hi]

private theorem analytic_value (b : UnsqAnalyticBasis L e) {s : I → PointFn X} (hs : L.IsSection s)
    (he : ∀ z, HolomorphicAt e z) (z : V) : AnalyticAt ℂ (b.value s) z := by
  obtain ⟨i, hi⟩ := L.exists_landsIn (e z)
  obtain ⟨hnear, ha⟩ := he z (hs.1 i) hi
  exact ((b.analytic z i hi).mul ha).congr (hnear.mono fun w hw ↦ (b.value_eq hs w i hw).symm)

end UnsqAnalyticBasis

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E] {σ : K →+* ℂ}
variable {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

private def unsquaredCubeNum (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    {T : Over (Spec (CommRingCat.of (𝓞 K)))} (x y z : T ⟶ M.group) :=
  (((M.line.pull (x + y + z).left).mul (M.line.pull x.left)).mul (M.line.pull y.left)).mul (M.line.pull z.left)

private def unsquaredCubeDen (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    {T : Over (Spec (CommRingCat.of (𝓞 K)))} (x y z : T ⟶ M.group) :=
  (((M.line.pull (x + y).left).mul (M.line.pull (x + z).left)).mul (M.line.pull (y + z).left)).mul
    (M.line.pull (0 : T ⟶ M.group).left)

/-- The unsquared cube line `((x+y)*L ⊗ (x+z)*L ⊗ (y+z)*L ⊗ 0*L) ⊗ ((x+y+z)*L ⊗ x*L ⊗ y*L ⊗ z*L)⁻¹`
on the universal triple of points `M.group^(⊗3)`. -/
private def unsquaredTripleLine (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) :=
  (unsquaredCubeDen M (proj₃ M 0) (proj₃ M 1) (proj₃ M 2)).mul
    (unsquaredCubeNum M (proj₃ M 0) (proj₃ M 1) (proj₃ M 2)).inv

private def unsquaredDiagIndex {I : Type} (i : I) :=
  ((((i, i), i), i), (((i, i), i), i))

private theorem exists_unsquaredCubeFrame (hcube : M.line.picClass.CubeLaw) :
    ∃ f, (unsquaredTripleLine M).IsFrame f := by
  change (unsquaredCubeDen M (proj₃ M 0) (proj₃ M 1) (proj₃ M 2)).IsIsomorphic
    (unsquaredCubeNum M (proj₃ M 0) (proj₃ M 1) (proj₃ M 2))
  apply New.LineBundle.picClass_eq_iff.mp
  have he := hcube (proj₃ M 0) (proj₃ M 1) (proj₃ M 2)
  simpa only [unsquaredCubeNum, unsquaredCubeDen, New.LineBundle.picClass_mul,
    Pic.atPoint, Pic.pull_picClass] using he.symm

private lemma landsIn_unsquaredDiag_of_tripleLine {Y : Scheme.{0}}
    {q : Y ⟶ (M.group ⊗ (M.group ⊗ M.group)).left} {i : M.chart}
    (hq : LandsIn q ((tripleLine M).opens (diagonalCubeIndex i))) :
    LandsIn q ((unsquaredTripleLine M).opens (unsquaredDiagIndex i)) := by
  simp only [tripleLine, CubicalFibreModel.squaredCubeLine, diagonalCubeIndex,
    New.LineBundle.mul_opens, New.LineBundle.inv_opens, New.LineBundle.pow, New.LineBundle.pi_opens,
    landsIn_inf, landsIn_iInf] at hq
  simp only [unsquaredTripleLine, unsquaredDiagIndex,
    New.LineBundle.mul_opens, New.LineBundle.inv_opens, landsIn_inf]
  exact ⟨hq.1 0, hq.2 0⟩

private def unsquaredCubeScalar {V : Type} [AddCommMonoid V] (b : V → ℂ) (x y z : V) : ℂ :=
  (b (x + y) * b (x + z) * b (y + z) * b 0) / (b (x + y + z) * b x * b y * b z)

private structure Face' (Ch : SignedCharts σ M E) where
  mor : (M.group ⊗ (M.group ⊗ M.group)) ⟶ M.group
  coord : (Fin 3 → InfinitePlace E × Unit → ℂ) → (InfinitePlace E × Unit → ℂ)
  analytic : ∀ z, AnalyticAt ℂ coord z
  reads : ∀ z, Ch.lift₃ z ≫ mor = Ch.expMap (coord z)

private def Face'.single (Ch : SignedCharts σ M E) (i : Fin 3) : Face' Ch :=
  ⟨proj₃ M i, (· i),
    fun _ ↦ (ContinuousLinearMap.proj i : (Fin 3 → InfinitePlace E × Unit → ℂ) →L[ℂ] _).analyticAt _,
    fun z ↦ by fin_cases i <;> simp [SignedCharts.lift₃, proj₃]⟩

private def Face'.zero (Ch : SignedCharts σ M E) : Face' Ch :=
  ⟨0, fun _ ↦ 0, fun _ ↦ analyticAt_const, fun _ ↦ by simp⟩

private def Face'.add {Ch : SignedCharts σ M E} (a b : Face' Ch) : Face' Ch :=
  ⟨a.mor + b.mor, fun z ↦ a.coord z + b.coord z, fun z ↦ (a.analytic z).add (b.analytic z),
    fun z ↦ by rw [comp_add, a.reads, b.reads, map_add]⟩

private def Face'.basis {Ch : SignedCharts σ M E} (a : Face' Ch) :
    UnsqAnalyticBasis (M.line.pull a.mor.left) (fun w ↦ (Ch.lift₃ w).left) :=
  (⟨Ch.basis, Ch.nonzero, Ch.analytic, Ch.transition⟩ : UnsqAnalyticBasis M.line Ch.point).pull
    a.mor.left _ a.coord a.analytic fun z ↦ congrArg Over.Hom.left (a.reads z)

set_option backward.isDefEq.respectTransparency false in
private def unsquaredBasis (Ch : SignedCharts σ M E) :
    UnsqAnalyticBasis (unsquaredTripleLine M) (fun w ↦ (Ch.lift₃ w).left) :=
  let x := Face'.single Ch 0
  let y := Face'.single Ch 1
  let z := Face'.single Ch 2
  let num := (((((x.add y).add z).basis).mul x.basis).mul y.basis).mul z.basis
  let den := ((((x.add y).basis.mul (x.add z).basis).mul (y.add z).basis)).mul (Face'.zero Ch).basis
  den.mul num.inv

private theorem unsquaredCubeFrame_ratio (Ch : SignedCharts σ M E)
    {f} (hf : (unsquaredTripleLine M).IsFrame f) (i : M.chart)
    (hi : LandsIn (Ch.point 0) (M.line.opens i))
    (w : Fin 3 → InfinitePlace E × Unit → ℂ)
    (hw : LandsIn (Ch.lift₃ w).left ((unsquaredTripleLine M).opens (unsquaredDiagIndex i))) :
    f (unsquaredDiagIndex i) _ (Ch.lift₃ w).left / f (unsquaredDiagIndex i) _ (Ch.lift₃ 0).left =
      (Ch.basis (w 0 + w 1 + w 2) i * Ch.basis (w 0) i * Ch.basis (w 1) i * Ch.basis (w 2) i) /
        (Ch.basis (w 0 + w 1) i * Ch.basis (w 0 + w 2) i * Ch.basis (w 1 + w 2) i * Ch.basis 0 i) := by
  let V₁ := InfinitePlace E × Unit → ℂ
  let B := unsquaredBasis Ch
  let chartAt' (q : Spec (CommRingCat.of ℂ) ⟶ M.X) : M.chart := (M.line.exists_landsIn q).choose
  have hlands_ch (q : Spec (CommRingCat.of ℂ) ⟶ M.X) : LandsIn q (M.line.opens (chartAt' q)) :=
    (M.line.exists_landsIn q).choose_spec
  let β' (v : V₁) : ℂ := Ch.basis v (chartAt' (Ch.point v))
  have hβ_per (l : Unit → E) (hl : l ∈ idealLattice E Unit) (v : V₁) :
      β' (v + realImage l) = ahMultiplier l v * β' v := by
    have he : Ch.point (v + realImage l) = Ch.point v := by simp [SignedCharts.point, Ch.period l hl]
    dsimp only [β']
    rw [he, Ch.automorphy l hl _ _ (hlands_ch _)]
  let cubeIdx' (q : Over.mk (complexBase σ) ⟶ M.group ⊗ (M.group ⊗ M.group)) :=
    let x := proj₃ M 0; let y := proj₃ M 1; let z := proj₃ M 2
    let J (a : (M.group ⊗ (M.group ⊗ M.group)) ⟶ M.group) := chartAt' (q ≫ a).left
    ((((J (x + y), J (x + z)), J (y + z)), J 0), (((J (x + y + z), J x), J y), J z))
  have hlands_cidx (q : Over.mk (complexBase σ) ⟶ M.group ⊗ (M.group ⊗ M.group)) :
      LandsIn q.left ((unsquaredTripleLine M).opens (cubeIdx' q)) := by
    simp only [unsquaredTripleLine, unsquaredCubeDen, unsquaredCubeNum, cubeIdx',
      New.LineBundle.mul_opens, New.LineBundle.inv_opens, New.LineBundle.pull_opens,
      landsIn_inf, landsIn_preimage, ← Over.comp_left, hlands_ch, and_self]
  have hB_cidx (v : Fin 3 → V₁) :
      B.basis v (cubeIdx' (Ch.lift₃ v)) = unsquaredCubeScalar β' (v 0) (v 1) (v 2) := by
    have hproj (k : Fin 3) : Ch.lift₃ v ≫ proj₃ M k = Ch.expMap (v k) := by
      fin_cases k <;> simp [SignedCharts.lift₃, proj₃]
    simp only [B, unsquaredBasis, Face'.basis, UnsqAnalyticBasis.mul, UnsqAnalyticBasis.inv,
      Face'.add, Face'.single, Face'.zero, UnsqAnalyticBasis.pull, unsquaredCubeScalar, β', cubeIdx',
      comp_add, comp_zero, hproj, ← map_add, ← map_zero Ch.expMap, SignedCharts.point,
      div_eq_mul_inv]
  have hB_diag (v : Fin 3 → V₁) :
      B.basis v (unsquaredDiagIndex i) = unsquaredCubeScalar (Ch.basis · i) (v 0) (v 1) (v 2) := by
    simp only [B, unsquaredBasis, Face'.basis, UnsqAnalyticBasis.mul, UnsqAnalyticBasis.inv,
      Face'.add, Face'.single, Face'.zero, UnsqAnalyticBasis.pull, unsquaredCubeScalar,
      unsquaredDiagIndex, div_eq_mul_inv]
  have hper_scalar (l : Unit → E) (hl : l ∈ idealLattice E Unit) (x y z : V₁) :
      unsquaredCubeScalar β' (x + realImage l) y z = unsquaredCubeScalar β' x y z := by
    have hah : ahMultiplier l (x + y) * ahMultiplier l (x + z) =
        ahMultiplier l (x + y + z) * ahMultiplier l x := by
      simp only [ahMultiplier, map_add, mul_mul_mul_comm (_⁻¹) _ (_⁻¹) _, ← Complex.exp_add]
      congr 2; abel
    have hne : ahMultiplier l (x + y + z) * ahMultiplier l x ≠ 0 :=
      mul_ne_zero (mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _))
        (mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _))
    dsimp only [unsquaredCubeScalar]
    rw [show x + realImage l + y + z = x + y + z + realImage l by ac_rfl,
      add_right_comm x (realImage l) y, add_right_comm x (realImage l) z,
      hβ_per l hl (x + y + z), hβ_per l hl (x + y), hβ_per l hl (x + z), hβ_per l hl x]
    rw [show ahMultiplier l (x + y) * β' (x + y) * (ahMultiplier l (x + z) * β' (x + z)) * β' (y + z) * β' 0 =
        (ahMultiplier l (x + y) * ahMultiplier l (x + z)) * (β' (x + y) * β' (x + z) * β' (y + z) * β' 0) by ring,
      show ahMultiplier l (x + y + z) * β' (x + y + z) * (ahMultiplier l x * β' x) * β' y * β' z =
        (ahMultiplier l (x + y + z) * ahMultiplier l x) * (β' (x + y + z) * β' x * β' y * β' z) by ring,
      hah, mul_div_mul_left _ _ hne]
  have hconst_cover {g : V₁ → ℂ} (hd : Differentiable ℂ g)
      (hper : ∀ l ∈ idealLattice E Unit, ∀ v, g (v + realImage l) = g v) (v : V₁) : g v = g 0 := by
    have hmem : g ∈ RealComplexForm.thetaSpace (L := realLattice E Unit) 1 0 := by
      refine ⟨hd, fun l hl z ↦ ?_⟩
      obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp hl
      simpa using hper γ hγ z
    have hdata : IsAppellHumbert (L := realLattice E Unit) 0 1 := by simp [isAppellHumbert_iff]
    simpa using hdata.apply_smul_of_nonpos hmem v (by simp) 1
  have hval_const : B.value f w = B.value f 0 := by
    let Gv := B.value f
    have hG (v : Fin 3 → V₁) : Gv v = unsquaredCubeScalar β' (v 0) (v 1) (v 2) *
        f (cubeIdx' (Ch.lift₃ v)) _ (Ch.lift₃ v).left := by
      rw [show Gv v = _ from B.value_eq hf.1 v _ (hlands_cidx (Ch.lift₃ v)), hB_cidx]
    let q (x y z : V₁) := CartesianMonoidalCategory.lift (Ch.expMap x)
      (CartesianMonoidalCategory.lift (Ch.expMap y) (Ch.expMap z))
    have hG₃ (x y z : V₁) : Gv ![x, y, z] = unsquaredCubeScalar β' x y z * f (cubeIdx' (q x y z)) _ (q x y z).left :=
      hG ![x, y, z]
    have slice (φ : V₁ → Fin 3 → V₁) (hφ : ∀ v, AnalyticAt ℂ φ v)
        (hper : ∀ l ∈ idealLattice E Unit, ∀ v, Gv (φ (v + realImage l)) = Gv (φ v)) (v : V₁) :
        Gv (φ v) = Gv (φ 0) :=
      hconst_cover (fun v ↦ ((B.analytic_value hf.1 Ch.holomorphic_lift₃ _).comp (hφ v)).differentiableAt) hper v
    have hswap (x y z : V₁) : unsquaredCubeScalar β' x y z = unsquaredCubeScalar β' y x z := by
      dsimp only [unsquaredCubeScalar]
      rw [show y + x + z = x + y + z by abel, show y + x = x + y by abel]
      ring
    have hcyc (x y z : V₁) : unsquaredCubeScalar β' x y z = unsquaredCubeScalar β' z x y := by
      dsimp only [unsquaredCubeScalar]
      rw [show z + x + y = x + y + z by abel, show z + x = x + z by abel, show z + y = y + z by abel]
      ring
    have hw_eq : w = ![w 0, w 1, w 2] := by ext k; fin_cases k <;> rfl
    change Gv w = Gv 0
    rw [hw_eq]
    calc Gv ![w 0, w 1, w 2]
        = Gv ![0, w 1, w 2] := by
          apply slice (fun v ↦ ![v, w 1, w 2])
            (fun v ↦ AnalyticAt.pi fun k ↦ by fin_cases k <;> first | exact analyticAt_id | exact analyticAt_const)
            (fun l hl v ↦ by rw [hG₃, hG₃, hper_scalar l hl]; simp only [q, map_add, Ch.period l hl, add_zero])
      _ = Gv ![0, 0, w 2] := by
          apply slice (fun v ↦ ![0, v, w 2])
            (fun v ↦ AnalyticAt.pi fun k ↦ by fin_cases k <;> first | exact analyticAt_id | exact analyticAt_const)
            (fun l hl v ↦ by
              rw [hG₃, hG₃]; simp only [q, map_add, Ch.period l hl, add_zero]
              rw [hswap 0 (v + _), hper_scalar l hl, hswap v 0])
      _ = Gv ![0, 0, 0] := by
          apply slice (fun v ↦ ![0, 0, v])
            (fun v ↦ AnalyticAt.pi fun k ↦ by fin_cases k <;> first | exact analyticAt_id | exact analyticAt_const)
            (fun l hl v ↦ by
              rw [hG₃, hG₃]; simp only [q, map_add, Ch.period l hl, add_zero]
              rw [hcyc 0 0 (v + _), hper_scalar l hl, ← hcyc 0 0 v])
      _ = Gv 0 := by congr 1; ext k; fin_cases k <;> rfl
  have hz : LandsIn (Ch.lift₃ 0).left ((unsquaredTripleLine M).opens (unsquaredDiagIndex i)) :=
    landsIn_unsquaredDiag_of_tripleLine (Ch.lands_diagonal_zero i hi)
  rw [B.value_eq hf.1 w (unsquaredDiagIndex i) hw, B.value_eq hf.1 0 (unsquaredDiagIndex i) hz,
    hB_diag, hB_diag] at hval_const
  have hn := B.nonzero w (unsquaredDiagIndex i) hw
  rw [hB_diag] at hn
  have hb : unsquaredCubeScalar (Ch.basis · i) 0 0 0 = 1 := by
    simp [unsquaredCubeScalar, Ch.nonzero 0 i hi]
  simp only [Pi.zero_apply, hb, one_mul] at hval_const
  apply (div_eq_iff (hf.2 (unsquaredDiagIndex i) _ _ hz).ne_zero).mpr
  rw [← hval_const]
  change _ = _ * (unsquaredCubeScalar (Ch.basis · i) (w 0) (w 1) (w 2) * _)
  have hinv_eq :
      (Ch.basis (w 0 + w 1 + w 2) i * Ch.basis (w 0) i * Ch.basis (w 1) i * Ch.basis (w 2) i) /
        (Ch.basis (w 0 + w 1) i * Ch.basis (w 0 + w 2) i * Ch.basis (w 1 + w 2) i * Ch.basis 0 i) =
      (unsquaredCubeScalar (Ch.basis · i) (w 0) (w 1) (w 2))⁻¹ :=
    (inv_div _ _).symm
  rw [hinv_eq]
  exact (inv_mul_cancel_left₀ hn _).symm

/-- **ALL-PRIME (INCLUDING `p = 2`!) `HasIntegralCube` from integral `Pic.CubeLaw` on `M.line`:**
replaces the odd-prime square-root argument in `SignedCharts.hasIntegralCube_of_markedPoints` by the
direct unsquared global integral frame of `unsquaredTripleLine M`, working for EVERY prime `p`
including `p = 2`! -/
private theorem hasIntegralCube_of_cubeLaw_markedPoints
    {X : Type} [Fintype X] {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (Ch : SignedCharts σ M E)
    (Z : X → MvPowerSeries X ℂ_[p]) (hZ : ∀ i, constantCoeff (Z i) = 0)
    (hcube : M.line.picClass.CubeLaw)
    (i : M.chart) (hi : LandsIn (Ch.point 0) (M.line.opens i))
    (A : (X → ℂ) →ₗ[ℂ] (InfinitePlace E × Unit → ℂ)) (u : (MvPowerSeries X ℂ)ˣ)
    (hu : ∀ v, alongLine v u.val = New.taylorAtZero (fun c : ℂ ↦ Ch.basis (c • A v) i / Ch.basis 0 i))
    (q : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × X) ℂ)) ⟶ (M.group ⊗ (M.group ⊗ M.group)).left)
    (hq : ReadsMarkedGerms (Ch.cubePoint A) 1 q)
    (hqj : LandsIn q ((tripleLine M).opens (diagonalCubeIndex i)))
    (t : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × X) (New.valRingCp p))) ⟶ (M.group ⊗ (M.group ⊗ M.group)).left)
    (ht : LandsIn t ((tripleLine M).opens (diagonalCubeIndex i)))
    (hmatch : specMap (cubeLogPullback Z hZ) ≫ q = specMap New.seriesToCp ≫ t) :
    ERH.CubicalMultiplication.HasIntegralCube Z hZ (Units.map (MvPowerSeries.map New.ιₚ).toMonoidHom u) := by
  let j := unsquaredDiagIndex i
  have hqj' : LandsIn q ((unsquaredTripleLine M).opens j) := landsIn_unsquaredDiag_of_tripleLine hqj
  have ht' : LandsIn t ((unsquaredTripleLine M).opens j) := landsIn_unsquaredDiag_of_tripleLine ht
  obtain ⟨f, hf⟩ := exists_unsquaredCubeFrame (M := M) hcube
  -- Define the unsquared `lieCube'` unit in `MvPowerSeries (Fin 3 × X) ℂ`.
  let faceVars' (S : Finset (Fin 3)) (x : X) : MvPowerSeries (Fin 3 × X) ℂ := ∑ k ∈ S, MvPowerSeries.X (k, x)
  have hfv (S : Finset (Fin 3)) : HasSubst (faceVars' S) := hasSubst_of_constantCoeff_zero (by simp [faceVars'])
  let faceU (S : Finset (Fin 3)) : (MvPowerSeries (Fin 3 × X) ℂ)ˣ :=
    Units.map (substAlgHom (hfv S)).toMonoidHom u
  let lc : (MvPowerSeries (Fin 3 × X) ℂ)ˣ := ERH.CubicalMultiplication.ternaryQuotient faceU
  -- Taylor comparison `f j _ q = C d * lc.val` (UNSQUARED!).
  let d := f j _ (Ch.lift₃ 0).left
  have hj0 : LandsIn (Ch.lift₃ 0).left ((unsquaredTripleLine M).opens j) :=
    landsIn_unsquaredDiag_of_tripleLine (Ch.lands_diagonal_zero i hi)
  have hd : d ≠ 0 := (hf.2 j _ _ hj0).ne_zero
  have htay : f j _ q = C d * lc.val := by
    have he : Ch.cubePoint A 0 = (Ch.lift₃ 0).left := by
      change (Ch.lift₃ (fun _ : Fin 3 ↦ A (0 : X → ℂ))).left = _; rw [map_zero]; rfl
    apply mvPowerSeries_eq_of_forall_line
    intro v
    change alongLine v (f j _ q) = alongLine v (C d * lc.val)
    rw [hq _ (hf.1.1 j) (he ▸ hj0) hqj', map_mul]
    have hdc : alongLine v (C d) = PowerSeries.C d := by
      simp [alongLine, rescale_eq_subst, subst_C]; rfl
    let faceSum' (S : Finset (Fin 3)) : X → ℂ := ∑ k ∈ S, fun x ↦ v (k, x)
    let Bf (S : Finset (Fin 3)) (c : ℂ) : ℂ := Ch.basis (c • A (faceSum' S)) i / Ch.basis 0 i
    have hBf_an (S : Finset (Fin 3)) : AnalyticAt ℂ (Bf S) 0 :=
      ((Ch.analytic 0 i hi).comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp)).div_const
    have hBf_nz (S : Finset (Fin 3)) : Bf S 0 ≠ 0 := by simp [Bf, Ch.nonzero 0 i hi]
    have halong_face (S : Finset (Fin 3)) : alongLine v (faceU S).val = New.taylorAtZero (Bf S) := by
      have hv_sub : HasSubst (fun x : Fin 3 × X ↦ New.linearSeries fun _ : Unit ↦ v x) :=
        hasSubst_of_constantCoeff_zero (by simp [New.linearSeries])
      have hfu : (faceU S).val = u.val.subst (faceVars' S) := substAlgHom_apply _ _
      have hal : alongLine v (faceU S).val = alongLine (faceSum' S) u.val := by
        rw [alongLine_eq_subst, alongLine_eq_subst, hfu, subst_comp_subst_apply (hfv S) hv_sub]
        congr 1; funext x
        simp only [faceVars', ← coe_substAlgHom hv_sub, map_sum, substAlgHom_apply, subst_X hv_sub]
        simp [New.linearSeries, faceSum', Finset.sum_apply, Finset.sum_smul]
      exact hal.trans (hu (faceSum' S))
    let q_fn (c : ℂ) : ℂ :=
      (Bf Finset.univ c * Bf {0} c * Bf {1} c * Bf {2} c) /
        (Bf {0, 1} c * Bf {0, 2} c * Bf {1, 2} c)
    have hq_an : AnalyticAt ℂ q_fn 0 :=
      ((((hBf_an _).mul (hBf_an _)).mul (hBf_an _)).mul (hBf_an _)).div
        (((hBf_an _).mul (hBf_an _)).mul (hBf_an _))
        (mul_ne_zero (mul_ne_zero (hBf_nz _) (hBf_nz _)) (hBf_nz _))
    have hlc_along : alongLine v lc.val = New.taylorAtZero q_fn := by
      let L := Units.map (alongLine v).toMonoidHom
      have hnum : (L (faceU Finset.univ * faceU {0} * faceU {1} * faceU {2})).val =
          New.taylorAtZero (fun c ↦ Bf Finset.univ c * Bf {0} c * Bf {1} c * Bf {2} c) := by
        simp only [L, map_mul, Units.val_mul]
        change alongLine v (faceU Finset.univ).val * alongLine v (faceU {0}).val *
            alongLine v (faceU {1}).val * alongLine v (faceU {2}).val = _
        have h12 := New.taylorAtZero_mul (hBf_an Finset.univ) (hBf_an {0})
        have h123 := New.taylorAtZero_mul (f := fun c ↦ Bf Finset.univ c * Bf {0} c)
          ((hBf_an Finset.univ).mul (hBf_an {0})) (hBf_an {1})
        have h1234 := New.taylorAtZero_mul (f := fun c ↦ Bf Finset.univ c * Bf {0} c * Bf {1} c)
          (((hBf_an Finset.univ).mul (hBf_an {0})).mul (hBf_an {1})) (hBf_an {2})
        rw [halong_face, halong_face, halong_face, halong_face, ← h12, ← h123, ← h1234]
      have hden : (L (faceU {0, 1} * faceU {0, 2} * faceU {1, 2})).val =
          New.taylorAtZero (fun c ↦ Bf {0, 1} c * Bf {0, 2} c * Bf {1, 2} c) := by
        simp only [L, map_mul, Units.val_mul]
        change alongLine v (faceU {0, 1}).val * alongLine v (faceU {0, 2}).val *
            alongLine v (faceU {1, 2}).val = _
        have h12 := New.taylorAtZero_mul (hBf_an {0, 1}) (hBf_an {0, 2})
        have h123 := New.taylorAtZero_mul (f := fun c ↦ Bf {0, 1} c * Bf {0, 2} c)
          ((hBf_an {0, 1}).mul (hBf_an {0, 2})) (hBf_an {1, 2})
        rw [halong_face, halong_face, halong_face, ← h12, ← h123]
      have hden_an : AnalyticAt ℂ (fun c ↦ Bf {0, 1} c * Bf {0, 2} c * Bf {1, 2} c) 0 :=
        ((hBf_an _).mul (hBf_an _)).mul (hBf_an _)
      have hden_nz : Bf {0, 1} 0 * Bf {0, 2} 0 * Bf {1, 2} 0 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hBf_nz _) (hBf_nz _)) (hBf_nz _)
      have hunit_den : IsUnit (L (faceU {0, 1} * faceU {0, 2} * faceU {1, 2})).val := Units.isUnit _
      refine hunit_den.mul_right_cancel ?_
      change (L lc).val * (L (faceU {0, 1} * faceU {0, 2} * faceU {1, 2})).val = _
      rw [← Units.val_mul, ← map_mul, show lc * (faceU {0, 1} * faceU {0, 2} * faceU {1, 2}) =
        faceU Finset.univ * faceU {0} * faceU {1} * faceU {2} from div_mul_cancel _ _, hnum, hden,
        ← New.taylorAtZero_mul hq_an hden_an]
      exact taylorAtZero_eq_of_germ
        ((hden_an.continuousAt.eventually_ne hden_nz).mono fun c hc ↦ (div_mul_cancel₀ _ hc).symm)
    rw [hdc, ← New.taylorAtZero_const, hlc_along, ← New.taylorAtZero_mul analyticAt_const hq_an]
    let W (c : ℂ) (k : Fin 3) : InfinitePlace E × Unit → ℂ := c • A (fun x ↦ v (k, x))
    have hW : AnalyticAt ℂ W 0 := AnalyticAt.pi fun _ ↦ analyticAt_id.smul analyticAt_const
    have hW0 : W 0 = 0 := funext fun _ ↦ zero_smul ℂ _
    have hpath (c : ℂ) : Ch.cubePoint A (c • (1 * v)) = (Ch.lift₃ (W c)).left := by
      rw [one_mul]; unfold SignedCharts.cubePoint; congr 2; funext k; exact map_smul A c _
    have hjW : LandsIn (Ch.lift₃ (W 0)).left ((unsquaredTripleLine M).opens j) := hW0 ▸ hj0
    have near := (((Ch.holomorphic_lift₃ (W 0)).comp hW) (hf.1.1 j) hjW).1
    apply taylorAtZero_eq_of_germ
    filter_upwards [near] with c hc
    rw [hpath]
    have hr := unsquaredCubeFrame_ratio Ch hf i hi (W c) hc
    have hr' := (div_eq_iff hd).mp hr
    rw [hr', mul_comm _ d]
    congr 1
    have hnorm {a : ℂ} (ha : a ≠ 0) (b₁ b₂ b₃ b₄ g₁ g₂ g₃ : ℂ) :
        (b₁ / a * (b₂ / a) * (b₃ / a) * (b₄ / a)) / (g₁ / a * (g₂ / a) * (g₃ / a)) =
          (b₁ * b₂ * b₃ * b₄) / (g₁ * g₂ * g₃ * a) := by
      field_simp
    dsimp only [q_fn, Bf]
    simp only [faceSum', Fin.sum_univ_three, Finset.sum_insert, Finset.sum_singleton, Fin.isValue,
      Fin.reduceEq, Finset.mem_singleton, not_false_eq_true, map_add, smul_add, W]
    exact (hnorm (Ch.nonzero 0 i hi) _ _ _ _ _ _ _).symm
  -- Pull back `f j _ q = C d * lc.val` via `cubeLogPullback Z hZ` and `hmatch`!
  let b := Units.map (MvPowerSeries.map New.ιₚ).toMonoidHom u
  let F := ERH.CubicalMultiplication.ternaryQuotient (ERH.CubicalMultiplication.blockFrame Z hZ b)
  have hc0 : constantCoeff u.val = 1 := by
    have he := congrArg PowerSeries.constantCoeff (hu 0)
    simp [alongLine, Ch.nonzero 0 i hi] at he
    exact (constantCoeff_C _).symm.trans he
  have hb0 : constantCoeff b.val = 1 := by
    change constantCoeff ((MvPowerSeries.map New.ιₚ) u.val) = 1
    rw [constantCoeff_map, hc0, map_one]
  have hpull_face (S : Finset (Fin 3)) :
      Units.map (cubeLogPullback Z hZ).toMonoidHom (faceU S) =
        ERH.CubicalMultiplication.blockFrame Z hZ b S := by
    apply Units.ext
    have hl : (Units.map (cubeLogPullback Z hZ).toMonoidHom (faceU S)).val =
        cubeLogPullback Z hZ (u.val.subst (faceVars' S)) := by
      dsimp only [faceU, Units.map]; exact congrArg (cubeLogPullback Z hZ) (substAlgHom_apply _ _)
    rw [hl, ERH.CubicalMultiplication.blockFrame_val, cubeLogPullback, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply]
    have hbv : HasSubst (fun a : Fin 3 × X ↦ rename (Prod.mk a.1) (Z a.2)) :=
      hasSubst_of_constantCoeff_zero (by simp [constantCoeff_rename, hZ])
    change ((u.val.subst (faceVars' S)).map New.ιₚ).subst (fun a : Fin 3 × X ↦ rename (Prod.mk a.1) (Z a.2)) =
      (u.val.map New.ιₚ).subst (ERH.CubicalMultiplication.blockLog Z S)
    rw [MvPowerSeries.map_subst (hfv S)]
    have hf_map : (fun x : X ↦ (faceVars' S x).map New.ιₚ) =
        fun x : X ↦ ∑ k ∈ S, (MvPowerSeries.X (k, x) : MvPowerSeries (Fin 3 × X) ℂ_[p]) := by
      funext x; simp [faceVars']
    rw [hf_map, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun x ↦ by simp) hbv]
    congr 1; funext x
    simp only [← coe_substAlgHom hbv, map_sum, substAlgHom_apply, subst_X hbv,
      ERH.CubicalMultiplication.blockLog]
  have hpull_lc : Units.map (cubeLogPullback Z hZ).toMonoidHom lc = F := by
    simp only [lc, F, ERH.CubicalMultiplication.ternaryQuotient, map_div, map_mul, hpull_face]
  let W := (hf.2 j _ t ht').unit
  have hW : New.seriesToCp W.val = C (New.ιₚ d) * F.val := by
    have hreg := hf.1.1 j
    calc New.seriesToCp W.val
        = f j _ (specMap New.seriesToCp ≫ t) := (hreg (CommRingCat.ofHom New.seriesToCp) t ht').symm
      _ = f j _ (specMap (cubeLogPullback Z hZ) ≫ q) := congrArg (f j _) hmatch.symm
      _ = cubeLogPullback Z hZ (f j _ q) := hreg (CommRingCat.ofHom _) q hqj'
      _ = cubeLogPullback Z hZ (C d * lc.val) := congrArg (cubeLogPullback Z hZ) htay
      _ = C (New.ιₚ d) * F.val := by
          rw [map_mul]
          congr 1
          · simp [cubeLogPullback]
          · exact congrArg Units.val hpull_lc
  let e := Units.map constantCoeff.toMonoidHom W
  let a := Units.map (New.valRingCp p).subtype.toMonoidHom e
  have ha : a.val = New.ιₚ d := by
    have hF0 : constantCoeff F.val = 1 := ERH.CubicalMultiplication.ternaryQuotient_origin Z hZ b hb0
    simpa [a, e, New.seriesToCp, constantCoeff_map, hF0] using congrArg constantCoeff hW
  refine ⟨W / Units.map C.toMonoidHom e, Units.ext ?_⟩
  have hl : (Units.map (New.seriesToCp (p := p) (σ := Fin 3 × X)).toMonoidHom
      (W / Units.map C.toMonoidHom e)).val =
      New.seriesToCp W.val * C (a⁻¹).val := by
    have h1 : (W / Units.map C.toMonoidHom e).val = W.val * C (e⁻¹).val := by
      rw [div_eq_mul_inv, Units.val_mul, ← map_inv]; rfl
    change New.seriesToCp (W / Units.map C.toMonoidHom e).val = _
    rw [h1, map_mul]
    congr 1
    change (C (e⁻¹).val).map (New.valRingCp p).subtype = C ((New.valRingCp p).subtype (e⁻¹).val)
    rw [map_C]
  rw [hl, hW, ← ha, mul_right_comm, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    map_one, one_mul]

end UnsquaredCubeAllPrimes

/-! ## §2. General-`k` `HasCubicalFrameAt` & All `𝓞 (P.E s)`-Endomorphisms from `PrincipalOffLevelLocalChart` -/

section MarkedStageCubical

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase}

private lemma isTaylorPoint_rescale' {X : Type} [Fintype X] {S : Scheme.{0}}
    {e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S)} {x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ S}
    (hx : IsTaylorPoint e x) (a : X → ℂ) :
    IsTaylorPoint (fun w ↦ e (a * w)) (specMap (MvPowerSeries.rescale a) ≫ x) := by
  intro U h0
  have h0' : LandsIn (e 0) U := by simpa using h0
  refine ⟨(hx h0').1.comp _, fun g hg v ↦ ?_⟩
  rw [hg (CommRingCat.ofHom (MvPowerSeries.rescale a)) x (hx h0').1]
  change alongLine v ((MvPowerSeries.rescale a) (g _ x)) = _
  have halong : alongLine v (MvPowerSeries.rescale a (g _ x)) = alongLine (a * v) (g _ x) := by
    have ha : HasSubst (a • (MvPowerSeries.X : X → MvPowerSeries X ℂ)) :=
      hasSubst_of_constantCoeff_zero (by simp)
    have hv : HasSubst (fun i : X ↦ linearSeries fun _ : Unit ↦ v i) :=
      hasSubst_of_constantCoeff_zero (by simp [linearSeries])
    rw [alongLine_eq_subst, alongLine_eq_subst, rescale_eq_subst, subst_comp_subst_apply ha hv]
    congr 1; funext i
    change (a i • (MvPowerSeries.X i : MvPowerSeries X ℂ)).subst (fun _ ↦ linearSeries fun _ : Unit ↦ v _) = _
    rw [← coe_substAlgHom hv, map_smul, substAlgHom_apply, subst_X hv]
    ext n
    simp only [linearSeries, Pi.mul_apply, map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [halong, (hx h0').2 g hg (a * v)]
  congr 1; funext c; congr 1; congr 1; funext i
  change c * (a i * v i) = a i * (c * v i); ring

private lemma chartParam_resLE' {O : Type} [CommRing O] [Algebra O ℂ]
    {A : Over (Spec (CommRingCat.of O))} [IsAbelianScheme A]
    {X Y : Type} {V' V : A.left.Opens} (hle : V' ≤ V) (z : Y → Γ(A.left, V))
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p] (β : O →+* New.valRingCp p)
    (h₀' : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A).left V')
    {x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ A.left} (hx' : LandsIn x V') (y : Y) :
    chartParam (fun i ↦ A.left.presheaf.map (homOfLE hle).op (z i)) β x y = chartParam z β x y := by
  dsimp only [chartParam]
  have h0β : LandsIn (integralZero (A := A) β) V' := h₀'.comp _
  rw [PointFn.ofSection_map (s := z y) (homOfLE hle).op hx',
    PointFn.ofSection_map (s := z y) (homOfLE hle).op h0β]

/-- Helper: extract `HasIntegralAddition` for ANY formal inverse `Z₀` of `chartParam z β x`
on an affine étale chart `(V, z)` at `0` on `A = S.principal.group_{𝒪_p}`, WITHOUT any `htan`
hypothesis on the first derivatives of `chartParam` (by rescaling `t` by a large power of `p`
to invoke `exists_matchedFormalPoint`, then rescaling back by `p⁻ᴺ`). -/
private theorem hasIntegralAddition_of_etaleChart_anyTangent
    {s p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (t : P.Φ s → ℂ)
    {V : ((Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group).left.Opens}
    {z : P.Φ s → Γ(((Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group).left, V)}
    (hV : IsAffineOpen V)
    (hz : IsEtaleChart ((Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group).hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶
      (Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group).left V)
    (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶
      ((Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group).left)
    (hx : IsTaylorPoint (fun w ↦ atGeneric
      (ERH.ThetaModel.principalCartierUniformisation S.principal S.uniformisation p).expMap (t * w)) x)
    (Z₀ : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
    (hZ₀ : ∀ τ, constantCoeff (Z₀ τ) = 0)
    (hTZ : ∀ τ, (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x τ).subst Z₀ =
      MvPowerSeries.X τ)
    (hZT : ∀ τ, (Z₀ τ).subst (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x) =
      MvPowerSeries.X τ) :
    ERH.CubicalMultiplication.HasIntegralAddition (p := p) Z₀ := by
  let U := ERH.ThetaModel.principalCartierUniformisation S.principal S.uniformisation p
  let β := New.Parameters.embValRingToValRingCp (p := p)
  have hβ := New.Parameters.embValRingToValRingCp_spec (p := p)
  let T₀ := chartParam z β x
  have hT₀_zero : ∀ τ, constantCoeff (T₀ τ) = 0 := by
    have base0 : integralZero (A := (Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group) β ≫
        ((Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group).hom =
        Spec.map (CommRingCat.ofHom β) := by
      rw [integralZero, Category.assoc, Over.w]; exact Category.comp_id _
    obtain ⟨J, ⟨hJb, hJV, hJz, hJ₀⟩, -⟩ := existsUnique_formalPoint (ι := P.Φ s) hV hz base0 (h₀.comp _)
    exact (exists_compare_chartParam (U := U) (t := t) hV hz h₀ hβ hx hJb hJV hJz hJ₀).1
  have hN_ex : ∃ N : ℕ, ∀ (i τ : P.Φ s),
      ‖(p : ℂ_[p]) ^ N * coeff (Finsupp.single i 1) (T₀ τ)‖ ≤ 1 := by
    let M : ℝ := 1 + ∑ i : P.Φ s, ∑ τ : P.Φ s, ‖coeff (Finsupp.single i 1) (T₀ τ)‖
    have hM_pos : 0 < M := by
      have hnn : 0 ≤ ∑ i : P.Φ s, ∑ τ : P.Φ s, ‖coeff (Finsupp.single i 1) (T₀ τ)‖ :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    have hlim : Filter.Tendsto (fun N : ℕ ↦ ‖(p : ℂ_[p])‖ ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) New.norm_p_lt_one
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim) (M⁻¹) (inv_pos.2 hM_pos)
    refine ⟨N, fun i τ ↦ ?_⟩
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg _) N)] at hlt
    have hleM : ‖coeff (Finsupp.single i 1) (T₀ τ)‖ ≤ M := by
      have h1 : ‖coeff (Finsupp.single i 1) (T₀ τ)‖ ≤
          ∑ τ' : P.Φ s, ‖coeff (Finsupp.single i 1) (T₀ τ')‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ τ)
      have h2 : ∑ τ' : P.Φ s, ‖coeff (Finsupp.single i 1) (T₀ τ')‖ ≤
          ∑ i' : P.Φ s, ∑ τ' : P.Φ s, ‖coeff (Finsupp.single i' 1) (T₀ τ')‖ :=
        Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      linarith
    rw [norm_mul, norm_pow]
    calc ‖(p : ℂ_[p])‖ ^ N * ‖coeff (Finsupp.single i 1) (T₀ τ)‖
        ≤ M⁻¹ * M := mul_le_mul hlt.le hleM (norm_nonneg _) (inv_nonneg.2 hM_pos.le)
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  obtain ⟨N, hN⟩ := hN_ex
  let cC : ℂ := (p : ℂ) ^ N
  let cP : ℂ_[p] := (p : ℂ_[p]) ^ N
  have hcP_eq : New.ιₚ cC = cP := by simp [cC, cP]
  have hcP_ne : cP ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.2 hp.out.ne_zero)
  let t' : P.Φ s → ℂ := fun τ ↦ cC * t τ
  let x' : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶
      ((Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group).left :=
    specMap (MvPowerSeries.rescale (fun _ : P.Φ s ↦ cC)) ≫ x
  have hx' : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t' * w)) x' := by
    have hmul : (fun w : P.Φ s → ℂ ↦ atGeneric U.expMap (t' * w)) =
        fun w ↦ atGeneric U.expMap (t * ((fun _ ↦ cC) * w)) := by
      funext w; congr 1; funext τ; simp [t']; ring
    rw [hmul]
    exact isTaylorPoint_rescale' hx (fun _ ↦ cC)
  have hT'_eq (τ : P.Φ s) : chartParam z β x' τ = rescale (fun _ : P.Φ s ↦ cP) (T₀ τ) := by
    dsimp only [chartParam, T₀]
    have hx_V : LandsIn x V := by
      have h0 : LandsIn ((fun w : P.Φ s → ℂ ↦ atGeneric U.expMap (t * w)) 0) V := by
        have hz0 : (fun w : P.Φ s → ℂ ↦ atGeneric U.expMap (t * w)) 0 = atGeneric U.expMap 0 := by simp
        rw [hz0, atGeneric_expMap_zero]; exact h₀.comp _
      exact (hx h0).1
    rw [isRegularOn_ofSection (z τ) (CommRingCat.ofHom (MvPowerSeries.rescale (fun _ : P.Φ s ↦ cC))) x hx_V]
    change MvPowerSeries.map New.ιₚ (MvPowerSeries.rescale (fun _ : P.Φ s ↦ cC) _) - C _ = _
    rw [map_sub, show rescale (fun _ : P.Φ s ↦ cP) (C _) = C _ by
      ext d; rw [coeff_rescale, coeff_C]; split_ifs with h <;> simp [h]]
    congr 1
    ext d
    simp only [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, map_mul, Finsupp.prod,
      map_prod, map_pow, hcP_eq]
  have htan' (y : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶
      ((Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group).left)
      (hy : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t' * w)) y) (i τ : P.Φ s) :
      ‖constantCoeff (pderiv i (chartParam z β y τ))‖ ≤ 1 := by
    rw [IsTaylorPoint.unique hy hx', hT'_eq τ, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv,
      zero_add, MvPowerSeries.coeff_rescale]
    have hprod : (Finsupp.single i 1).prod (fun (_ : P.Φ s) (m : ℕ) ↦ cP ^ m) = cP := by
      simp [Finsupp.prod_single_index]
    rw [hprod]
    simpa only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_add, mul_one, cP] using hN i τ
  obtain ⟨pt, hpt_taylor, hpt_param⟩ := exists_matchedFormalPoint U t' hV hz h₀ hβ htan'
  have hpt_eq : pt.complexPoint = x' := IsTaylorPoint.unique hpt_taylor hx'
  have hpt_param_eq (τ : P.Φ s) : pt.param τ = rescale (fun _ : P.Φ s ↦ cP) (T₀ τ) := by
    rw [hpt_param, hpt_eq, hT'_eq τ]
  have hblock_eq_rename (F : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p]) (v : Fin 2 × P.Φ s) :
      MarkedFrame.block F v = rename (Prod.mk v.1) (F v.2) := by
    dsimp only [MarkedFrame.block, MarkedFrame.pull]
    rw [substAlgHom_apply, rename_eq_subst]
    congr 1; funext j
    rw [Finset.sum_eq_single v.1 (fun a _ hne ↦ by rw [ite_eq_right hne, zero_smul])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot), ite_eq_left rfl, one_smul]; rfl
  have hblock_resc (v : Fin 2 × P.Φ s) :
      MarkedFrame.block pt.param v = rescale (fun _ : Fin 2 × P.Φ s ↦ cP) (MarkedFrame.block T₀ v) := by
    rw [hblock_eq_rename pt.param, hblock_eq_rename T₀, hpt_param_eq v.2,
      rename_eq_subst, rename_eq_subst, rescale_eq_subst, rescale_eq_subst,
      subst_comp_subst_apply (.smul_X _) (.X_comp _),
      subst_comp_subst_apply (.X_comp _) (.smul_X _)]
    congr 1; funext j
    change (cP • (MvPowerSeries.X j : MvPowerSeries (P.Φ s) ℂ_[p])).subst (MvPowerSeries.X ∘ Prod.mk v.1) =
      (MvPowerSeries.X (v.1, j) : MvPowerSeries (Fin 2 × P.Φ s) ℂ_[p]).subst
        ((fun _ : Fin 2 × P.Φ s ↦ cP) • MvPowerSeries.X)
    rw [subst_smul (.X_comp _), subst_X (.X_comp _), subst_X (.smul_X _)]
    rfl
  have hresc_inv_cancel (F : MvPowerSeries (Fin 2 × P.Φ s) ℂ_[p]) :
      rescale (fun _ : Fin 2 × P.Φ s ↦ cP⁻¹) (rescale (fun _ : Fin 2 × P.Φ s ↦ cP) F) = F := by
    ext d
    rw [coeff_rescale, coeff_rescale, ← mul_assoc, ← Finsupp.prod_mul]
    have h1 : (d.prod fun (_ : Fin 2 × P.Φ s) (m : ℕ) ↦ cP⁻¹ ^ m * cP ^ m) = 1 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_one fun _ _ ↦ by rw [← mul_pow, inv_mul_cancel₀ hcP_ne, one_pow]
    rw [h1, one_mul]
  have hTblock₀ (v : Fin 2 × P.Φ s) : constantCoeff (MarkedFrame.block T₀ v) = 0 := by
    rw [hblock_eq_rename, constantCoeff_rename, hT₀_zero]
  have hTblock_sub : HasSubst (MarkedFrame.block T₀) := hasSubst_of_constantCoeff_zero hTblock₀
  have hptblock_sub : HasSubst (MarkedFrame.block pt.param) :=
    hasSubst_of_constantCoeff_zero fun v ↦ by rw [hblock_eq_rename, constantCoeff_rename, pt.centered]
  have hadd_T₀ (τ : P.Φ s) :
      MarkedFrame.pull (fun (_ : Fin 2) (_ : P.Φ s) ↦ (1 : ℂ_[p])) (T₀ τ) =
        (New.seriesToCp (pt.law τ)).subst (MarkedFrame.block T₀) := by
    have h1 := congrArg (MvPowerSeries.rescale (fun _ : Fin 2 × P.Φ s ↦ cP⁻¹)) (pt.addition τ)
    have hlhs : rescale (fun _ : Fin 2 × P.Φ s ↦ cP⁻¹)
        (MarkedFrame.pull (fun (_ : Fin 2) (_ : P.Φ s) ↦ (1 : ℂ_[p])) (pt.param τ)) =
        MarkedFrame.pull (fun (_ : Fin 2) (_ : P.Φ s) ↦ (1 : ℂ_[p])) (T₀ τ) := by
      have hp1 : HasSubst (fun j : P.Φ s ↦ ∑ a : Fin 2, (1 : ℂ_[p]) •
          (MvPowerSeries.X (a, j) : MvPowerSeries (Fin 2 × P.Φ s) ℂ_[p])) :=
        hasSubst_of_constantCoeff_zero fun j ↦ by rw [map_sum]; exact Finset.sum_eq_zero fun a _ ↦ by simp
      dsimp only [MarkedFrame.pull]
      rw [hpt_param_eq τ, substAlgHom_apply, substAlgHom_apply,
        rescale_eq_subst, rescale_eq_subst,
        subst_comp_subst_apply (.smul_X _) hp1,
        subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun j ↦ by
          change constantCoeff ((cP • (MvPowerSeries.X j : MvPowerSeries (P.Φ s) ℂ_[p])).subst _) = 0
          rw [subst_smul hp1, subst_X hp1, smul_eq_C_mul, map_mul, map_sum]
          simp) (.smul_X _)]
      congr 1; funext j
      change ((cP • (MvPowerSeries.X j : MvPowerSeries (P.Φ s) ℂ_[p])).subst _).subst
          ((fun _ : Fin 2 × P.Φ s ↦ cP⁻¹) • MvPowerSeries.X) = _
      rw [subst_smul hp1, subst_X hp1, subst_smul (.smul_X _), ← coe_substAlgHom (.smul_X _), map_sum]
      simp only [Finset.smul_sum, one_smul, coe_substAlgHom (.smul_X _), subst_X (.smul_X _)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change cP • (cP⁻¹ • (MvPowerSeries.X (a, j) : MvPowerSeries (Fin 2 × P.Φ s) ℂ_[p])) =
        MvPowerSeries.X (a, j)
      rw [smul_smul, mul_inv_cancel₀ hcP_ne, one_smul]
    have hrhs : rescale (fun _ : Fin 2 × P.Φ s ↦ cP⁻¹)
        ((New.seriesToCp (pt.law τ)).subst (MarkedFrame.block pt.param)) =
        (New.seriesToCp (pt.law τ)).subst (MarkedFrame.block T₀) := by
      rw [rescale_eq_subst, subst_comp_subst_apply hptblock_sub (.smul_X _)]
      congr 1; funext v
      rw [← rescale_eq_subst, hblock_resc v]
      exact hresc_inv_cancel (MarkedFrame.block T₀ v)
    rw [hlhs, hrhs] at h1
    exact h1
  -- Derive `HasIntegralAddition Z₀` from `hadd_T₀`.
  have hlaw₀ (i : P.Φ s) : constantCoeff (pt.law i) = 0 := by
    apply Subtype.ext
    change constantCoeff (New.seriesToCp (pt.law i)) = 0
    have h1 := congrArg constantCoeff (hadd_T₀ i)
    have hlhs : constantCoeff (MarkedFrame.pull (fun (_ : Fin 2) (_ : P.Φ s) ↦ (1 : ℂ_[p])) (T₀ i)) = 0 := by
      rw [MarkedFrame.pull, substAlgHom_apply]
      exact constantCoeff_subst_eq_zero
        (hasSubst_of_constantCoeff_zero fun j ↦ by rw [map_sum]; exact Finset.sum_eq_zero fun a _ ↦ by simp)
        (fun j ↦ by rw [map_sum]; exact Finset.sum_eq_zero fun a _ ↦ by simp)
        (hT₀_zero i)
    rw [hlhs] at h1
    have hrhs : constantCoeff ((New.seriesToCp (pt.law i)).subst (MarkedFrame.block T₀)) =
        constantCoeff (New.seriesToCp (pt.law i)) := by
      have h0 := constantCoeff_subst_eq_zero hTblock_sub hTblock₀ (by
        rw [map_sub, constantCoeff_C, sub_self] :
          constantCoeff (New.seriesToCp (pt.law i) - C (constantCoeff (New.seriesToCp (pt.law i)))) = 0)
      rw [← coe_substAlgHom hTblock_sub, map_sub, coe_substAlgHom hTblock_sub, subst_C,
        map_sub, constantCoeff_C, sub_eq_zero] at h0
      exact h0
    exact hrhs.symm.trans h1.symm
  refine ⟨pt.law, hlaw₀, fun i ↦ ?_⟩
  have hZblock₀ (v : Fin 2 × P.Φ s) : constantCoeff (MarkedFrame.block Z₀ v) = 0 := by
    rw [hblock_eq_rename, constantCoeff_rename, hZ₀]
  have hZblock_sub : HasSubst (MarkedFrame.block Z₀) := hasSubst_of_constantCoeff_zero hZblock₀
  have hblock_TZ (v : Fin 2 × P.Φ s) :
      (MarkedFrame.block T₀ v).subst (MarkedFrame.block Z₀) = MvPowerSeries.X v := by
    rw [hblock_eq_rename, rename_eq_subst, subst_comp_subst_apply (.X_comp (Prod.mk v.1)) hZblock_sub]
    have hfun : (fun j : P.Φ s ↦ ((MvPowerSeries.X ∘ Prod.mk v.1) j : MvPowerSeries (Fin 2 × P.Φ s) ℂ_[p]).subst
        (MarkedFrame.block Z₀)) = fun j ↦ rename (Prod.mk v.1) (Z₀ j) := by
      funext j; change (MvPowerSeries.X (v.1, j)).subst (MarkedFrame.block Z₀) = _
      rw [subst_X hZblock_sub, hblock_eq_rename]
    rw [hfun]
    have hren : (T₀ v.2).subst (fun j ↦ rename (Prod.mk v.1) (Z₀ j)) =
        rename (Prod.mk v.1) ((T₀ v.2).subst Z₀) := by
      rw [rename_eq_subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hZ₀) (.X_comp (Prod.mk v.1))]
      congr 1; funext j; exact rename_eq_subst (Prod.mk v.1) (Z₀ j)
    rw [hren, hTZ v.2, rename_X]
  have hlaw_eq (y : P.Φ s) :
      New.seriesToCp (pt.law y) = (T₀ y).subst (ERH.CubicalMultiplication.blockLog Z₀ Finset.univ) := by
    have hsub := congrArg (fun f : MvPowerSeries (Fin 2 × P.Φ s) ℂ_[p] ↦ f.subst (MarkedFrame.block Z₀)) (hadd_T₀ y)
    rw [subst_comp_subst_apply hTblock_sub hZblock_sub,
      show (fun v ↦ (MarkedFrame.block T₀ v).subst (MarkedFrame.block Z₀)) = MvPowerSeries.X from
        funext hblock_TZ,
      MvPowerSeries.subst_self, id_eq] at hsub
    have hpull_sub : HasSubst (fun j : P.Φ s ↦ ∑ a : Fin 2, (1 : ℂ_[p]) •
        (MvPowerSeries.X (a, j) : MvPowerSeries (Fin 2 × P.Φ s) ℂ_[p])) :=
      hasSubst_of_constantCoeff_zero fun j ↦ by rw [map_sum]; exact Finset.sum_eq_zero fun a _ ↦ by simp
    rw [← hsub, MarkedFrame.pull, substAlgHom_apply, subst_comp_subst_apply hpull_sub hZblock_sub]
    congr 1; funext j
    rw [← coe_substAlgHom hZblock_sub, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [one_smul, coe_substAlgHom hZblock_sub, subst_X hZblock_sub, hblock_eq_rename]
  have hblog₀ (j : P.Φ s) : constantCoeff (ERH.CubicalMultiplication.blockLog Z₀ (Finset.univ : Finset (Fin 2)) j) = 0 := by
    simp [ERH.CubicalMultiplication.blockLog, constantCoeff_rename, hZ₀]
  rw [show (fun j ↦ New.seriesToCp (pt.law j)) =
      fun j ↦ (T₀ j).subst (ERH.CubicalMultiplication.blockLog Z₀ Finset.univ) from funext hlaw_eq,
    ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT₀_zero)
      (hasSubst_of_constantCoeff_zero hblog₀),
    hZT i, subst_X (hasSubst_of_constantCoeff_zero hblog₀)]

/-- **MAIN GEOMETRIC THEOREM: General-`k` `HasCubicalFrameAt` + All Integral `𝓞 (P.E s)`-Endomorphisms
from `C/END-26`'s `PrincipalOffLevelLocalChart` alone (EVERY prime `p` INCLUDING `p = 2`!, ZERO
unramifiedness hypothesis, ZERO `3 ≤ p` hypothesis, ZERO extra geometric data beyond `C/END-26` +
`HasProjEmbedding`!).**

Given `TM : ERH.ThetaModel P D.towerExp` with `TM.v = 1`, `G : MarkedPrincipalCMStage P D.towerExp F`
(`F ≥ TM.K`) with `[HasProjEmbedding G.principal.group.hom]`, ANY prime `p` (including `p = 2`!),
and a `PrincipalOffLevelLocalChart` at `p`, unconditionally produces:
1. `HasCubicalFrameAt (D := D) TM p`, AND
2. for EVERY `a : 𝓞 (P.E D.towerExp)`, an integral formal endomorphism `Sa` over `New.valRingCp p`
   with `constantCoeff (Sa τ) = 0` and
   `((Sa τ).map (New.valRingCp p).subtype).subst X₁ = rescale (fun σ ↦ ιₚ (Φ σ a)) (X₁ τ)`
   (in particular multiplication-by-`p` `Sp` for `FiveCopyFromTate` / `UnramifiedTateFirstExitData`,
   and every CM endomorphism `Sb` / `Sb'`!). -/
theorem hasCubicalFrameAt_and_endomorphisms_of_principalOffLevelLocalChart
    {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) (hv : TM.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : TM.K ≤ F)
    (G : MarkedPrincipalCMStage P D.towerExp F)
    (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p]
    (ch : PrincipalOffLevelLocalChart (TM.extendField_of_v_eq_one hv F hKF)
      G.principal G.parallelogram G.uniformisation G.lattice (G.hasMarkedThetaPowers P D.towerExp) p) :
    HasCubicalFrameAt (D := D) TM p ∧
    ∀ a : 𝓞 (P.E D.towerExp),
      ∃ Sa : D.Φ → MvPowerSeries D.Φ (New.valRingCp p),
        (∀ τ, constantCoeff (Sa τ) = 0) ∧
        ∀ τ, ((Sa τ).map (New.valRingCp p).subtype).subst
            (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) =
          rescale (fun σ ↦ New.ιₚ (New.Φ σ (a : P.E D.towerExp)))
            ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)) := by
  let s := D.towerExp
  let TM_ext := TM.extendField_of_v_eq_one hv F hKF
  let D₀ := G.principal
  let par := G.parallelogram
  let powers := G.hasMarkedThetaPowers P s
  let host := D₀.model par
  let : ModuleObj (𝓞 (P.E s)) D₀.group := G.action
  let A := (Over.pullback (integralBase F.val.toRingHom p)).obj D₀.group
  let : ModuleObj ℤ A := New.instModuleObjInt
  let : ModuleObj (𝓞 (P.E s)) A := New.instModuleObjObjOverSchemePullback
    (R := 𝓞 (P.E s)) (A := D₀.group) (integralBase F.val.toRingHom p)
  let U := ERH.ThetaModel.principalCartierUniformisation D₀ G.uniformisation p
  let β := New.Parameters.embValRingToValRingCp (p := p)
  have hβ := New.Parameters.embValRingToValRingCp_spec (p := p)
  let X₁ : D.Φ → MvPowerSeries D.Φ ℂ_[p] := fun τ ↦ (TM_ext.X τ).map (New.ιₚ.comp F.val.toRingHom)
  let U₁ : MvPowerSeries D.Φ ℂ_[p] := TM_ext.U.map (New.ιₚ.comp F.val.toRingHom)
  have hX₁_eq (τ : D.Φ) : X₁ τ = (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom) := by
    change ((TM.X τ).map (IntermediateField.inclusion hKF).toRingHom).map (New.ιₚ.comp F.val.toRingHom) = _
    rw [MvPowerSeries.map_map]; rfl
  -- Step 1: Shrink `(ch.V₀, ch.z₀)` to an affine étale chart `(V', z')` containing `0` on `A`.
  have h₀_V : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of ↥(embValRing (p := p))))) ⟶ A).left ch.V₀ :=
    landsIn_of_specialFibre_origin F.val.toRingHom host p ch.V₀ ch.atV₀
  obtain ⟨V', hle, hV', h₀_V', hz'⟩ := exists_isAffineOpen_isEtaleChart_le ch.chart₀ h₀_V
  let z' : D.Φ → Γ(A.left, V') := fun i ↦ A.left.presheaf.map (homOfLE hle).op (ch.z₀ i)
  -- Step 2: Construct the complex Taylor point `x` at `t := TM_ext.s_upper` and match `U` with `placeModelUniformisation`.
  have hU_match (v : D.Φ → ℂ) :
      atGeneric U.expMap v =
        atGeneric (placeModelUniformisation (E := P.E s) F.val.toRingHom host p G.uniformisation).expMap
          (fun y : D.Φ × (Unit × Unit) ↦ v y.1) := by
    have hpm := placeModelUniformisation_atGeneric (E := P.E s) F.val.toRingHom host p G.uniformisation
      (fun y : D.Φ × (Unit × Unit) ↦ v y.1)
    let j_cp := complexToPlaceOver F.val.toRingHom host p
    have hj_fst : j_cp.left ≫ ((Over.mapPullbackAdj (integralBase F.val.toRingHom p)).counit.app D₀.group).left =
        ((Over.mapPullbackAdj (complexBase F.val.toRingHom)).counit.app D₀.group).left :=
      Limits.pullback.lift_fst _ _ _
    exact (ERH.ThetaModel.principalCartierUniformisation_generic D₀ G.uniformisation (j := j_cp) hj_fst v).trans hpm.symm
  have hhol_x : HolomorphicAt (fun w : D.Φ → ℂ ↦ atGeneric U.expMap (TM_ext.s_upper * w)) 0 := by
    have hlin : AnalyticAt ℂ (fun w : D.Φ → ℂ ↦ TM_ext.s_upper * w) 0 :=
      ((ContinuousLinearMap.pi fun i : D.Φ ↦ TM_ext.s_upper i •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : D.Φ ↦ ℂ) i).analyticAt 0).congr
        (.of_forall fun w ↦ funext fun i ↦ by simp)
    have h0 : TM_ext.s_upper * (0 : D.Φ → ℂ) = 0 := by simp
    exact (U.holomorphicAt (TM_ext.s_upper * (0 : D.Φ → ℂ))).comp (g := fun w : D.Φ → ℂ ↦ TM_ext.s_upper * w)
      (v₀ := 0) hlin
  obtain ⟨x, hx⟩ := exists_isTaylorPoint (fun w : D.Φ → ℂ ↦ atGeneric U.expMap (TM_ext.s_upper * w)) hhol_x
  have hV'_at0 : LandsIn ((fun w : D.Φ → ℂ ↦ atGeneric U.expMap (TM_ext.s_upper * w)) 0) V' := by
    have h0 : (fun w : D.Φ → ℂ ↦ atGeneric U.expMap (TM_ext.s_upper * w)) 0 = atGeneric U.expMap 0 := by simp
    rw [h0, atGeneric_expMap_zero]; exact h₀_V'.comp _
  have hx_V' : LandsIn x V' := (hx hV'_at0).1
  -- Step 3: Show `chartParam z' β x τ = (seriesToCp (H_ch_Cp τ)).subst X₁`.
  let embToCp : ↥(embValRing (p := p)) →+* New.valRingCp p := β
  let H_ch_Cp : D.Φ → MvPowerSeries D.Φ (New.valRingCp p) := fun τ ↦ (ch.H_ch τ).map embToCp
  have hH_ch_Cp0 (τ : D.Φ) : constantCoeff (H_ch_Cp τ) = 0 := by
    rw [constantCoeff_map, ch.hH_ch0 τ, map_zero]
  have hH_ch_Cp_det : IsUnit (jacobianMatrix H_ch_Cp).det := by
    have hmat : jacobianMatrix H_ch_Cp = embToCp.mapMatrix (jacobianMatrix ch.H_ch) := by
      ext i j; simp [jacobianMatrix, H_ch_Cp, coeff_map]
    rw [hmat, ← RingHom.map_det]
    exact ch.hH_ch_det.map embToCp
  let T₀ : D.Φ → MvPowerSeries D.Φ ℂ_[p] := chartParam z' β x
  have hT₀_eq_H (τ : D.Φ) : T₀ τ = (New.seriesToCp (H_ch_Cp τ)).subst X₁ := by
    have hres : T₀ τ = chartParam ch.z₀ β x τ := chartParam_resLE' hle ch.z₀ β h₀_V' hx_V' τ
    rw [hres]
    dsimp only [chartParam]
    let S_τ : MvPowerSeries D.Φ ℂ := PointFn.ofSection (ch.z₀ τ) (CommRingCat.of (MvPowerSeries D.Φ ℂ)) x
    have hS_line (w : D.Φ → ℂ) : alongLine w S_τ = New.taylorAtZero (fun t : ℂ ↦
        PointFn.ofSection (ch.z₀ τ) (CommRingCat.of ℂ)
          (atGeneric (placeModelUniformisation (E := P.E s) F.val.toRingHom host p G.uniformisation).expMap
            (fun y : D.Φ × (Unit × Unit) ↦ t * (TM_ext.s_upper y.1 * w y.1)))) := by
      have h1 := (hx (hV'_at0.mono hle)).2 (PointFn.ofSection (ch.z₀ τ))
        (PointFn.isRegularOn_ofSection (ch.z₀ τ)) w
      refine h1.trans (congrArg New.taylorAtZero (funext fun c ↦ ?_))
      dsimp only
      rw [hU_match]
      exact congrArg (fun z ↦ PointFn.ofSection (ch.z₀ τ) (CommRingCat.of ℂ)
        (atGeneric (placeModelUniformisation (E := P.E s) F.val.toRingHom host p G.uniformisation).expMap z))
        (funext fun y ↦ by change TM_ext.s_upper y.1 * (c * w y.1) = c * (TM_ext.s_upper y.1 * w y.1); ring)
    have hcoord : S_τ.map New.ιₚ =
        C (New.ιₚ (PointFn.ofSection (ch.z₀ τ) (CommRingCat.of ℂ)
          (atGeneric (placeModelUniformisation (E := P.E s) F.val.toRingHom host p G.uniformisation).expMap 0))) +
          ((ch.H_ch τ).map (New.ιₚ.comp embValRing.subtype)).subst X₁ :=
      ch.hcoords₀ τ S_τ hS_line
    have hconst_eq : ((PointFn.ofSection (ch.z₀ τ) (CommRingCat.of (New.valRingCp p))
        (integralZero (A := A) β) : New.valRingCp p) : ℂ_[p]) =
        New.ιₚ (PointFn.ofSection (ch.z₀ τ) (CommRingCat.of ℂ)
          (atGeneric (placeModelUniformisation (E := P.E s) F.val.toRingHom host p G.uniformisation).expMap 0)) := by
      have h0_eq : atGeneric (placeModelUniformisation (E := P.E s) F.val.toRingHom host p G.uniformisation).expMap 0 =
          atGeneric U.expMap 0 := (hU_match 0).symm
      erw [h0_eq]
      have hspec : specMap (New.ιₚ (p := p)) ≫ atGeneric U.expMap 0 =
          specMap (New.valRingCp p).subtype ≫ integralZero (A := A) β :=
        specMap_comp_atGeneric_zero U hβ
      have hreg := PointFn.isRegularOn_ofSection (ch.z₀ τ)
      have h1 := hreg (CommRingCat.ofHom (New.valRingCp p).subtype) (integralZero (A := A) β)
        (h₀_V.comp _)
      have h2 := hreg (CommRingCat.ofHom (New.ιₚ (p := p))) (atGeneric U.expMap 0)
        (by have h := hV'_at0.mono hle; simp only [mul_zero] at h; exact h)
      exact h1.symm.trans ((congrArg (PointFn.ofSection (ch.z₀ τ) _) hspec.symm).trans h2)
    have hmap_H : (ch.H_ch τ).map (New.ιₚ.comp embValRing.subtype) = New.seriesToCp (H_ch_Cp τ) := by
      rw [New.seriesToCp, MvPowerSeries.map_map]
      congr 1
    change S_τ.map New.ιₚ - C ((PointFn.ofSection (ch.z₀ τ) (CommRingCat.of (New.valRingCp p))
        (integralZero (A := A) β) : New.valRingCp p) : ℂ_[p]) = _
    rw [hcoord, hconst_eq, hmap_H, add_sub_cancel_left]
  -- Step 4: Formal inverses `H_inv` (over `valRingCp p`), `Z_X` (over `ℂ_[p]`), and `Z₀ := Z_X.subst H_inv`.
  obtain ⟨H_inv, hH_inv0, hHH_inv, hH_invH⟩ :=
    exists_formalInverse_of_isUnit_det_jacobian hH_ch_Cp0 hH_ch_Cp_det
  have hX₁_0 (τ : D.Φ) : constantCoeff (X₁ τ) = 0 := constantCoeff_coord_map TM_ext τ
  have hX₁_det : IsUnit (jacobianMatrix X₁).det := by
    have hmat : jacobianMatrix X₁ =
        (New.ιₚ.comp F.val.toRingHom).mapMatrix
          (Matrix.of fun τ τ' : D.Φ ↦ coeff (Finsupp.single τ' 1) (TM_ext.X τ)) := by
      ext i j
      exact MvPowerSeries.coeff_map (New.ιₚ.comp F.val.toRingHom) (Finsupp.single j 1) (TM_ext.X i)
    rw [hmat, ← RingHom.map_det]
    exact TM_ext.hX_lin.map _
  obtain ⟨Z_X, hZ_X0, hXZ_X, hZ_XX⟩ :=
    exists_formalInverse_of_isUnit_det_jacobian hX₁_0 hX₁_det
  let Z₀ : D.Φ → MvPowerSeries D.Φ ℂ_[p] := fun τ ↦ (Z_X τ).subst (fun σ ↦ New.seriesToCp (H_inv σ))
  have hH_inv_cp0 (σ : D.Φ) : constantCoeff (New.seriesToCp (H_inv σ)) = 0 := by
    rw [New.seriesToCp, constantCoeff_map, hH_inv0 σ]; rfl
  have hH_ch_cp0 (σ : D.Φ) : constantCoeff (New.seriesToCp (H_ch_Cp σ)) = 0 := by
    rw [New.seriesToCp, constantCoeff_map, hH_ch_Cp0 σ]; rfl
  have hZ₀_zero (τ : D.Φ) : constantCoeff (Z₀ τ) = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hH_inv_cp0) hH_inv_cp0 (hZ_X0 τ)
  have hT₀_zero (τ : D.Φ) : constantCoeff (T₀ τ) = 0 := by
    rw [hT₀_eq_H τ]
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hX₁_0) hX₁_0 (hH_ch_cp0 τ)
  have hX₁_eq_Hinv (τ : D.Φ) : X₁ τ = (New.seriesToCp (H_inv τ)).subst T₀ := by
    rw [show T₀ = fun σ ↦ (New.seriesToCp (H_ch_Cp σ)).subst X₁ from funext hT₀_eq_H,
      ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hH_ch_cp0)
        (hasSubst_of_constantCoeff_zero hX₁_0),
      New.seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hH_ch_Cp0), hH_invH τ, map_X,
      subst_X (hasSubst_of_constantCoeff_zero hX₁_0)]
  have hZ_X_from_Z₀ (τ : D.Φ) : Z_X τ = (Z₀ τ).subst (fun σ ↦ New.seriesToCp (H_ch_Cp σ)) := by
    dsimp only [Z₀]
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hH_inv_cp0)
        (hasSubst_of_constantCoeff_zero hH_ch_cp0),
      show (fun σ ↦ (New.seriesToCp (H_inv σ)).subst (fun j ↦ New.seriesToCp (H_ch_Cp j))) =
        MvPowerSeries.X from funext fun σ ↦ by
          rw [New.seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hH_ch_Cp0), hH_invH σ, map_X],
      MvPowerSeries.subst_self, id_eq]
  have hT₀Z₀ (τ : D.Φ) : (T₀ τ).subst Z₀ = MvPowerSeries.X τ := by
    rw [hT₀_eq_H τ, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hX₁_0)
      (hasSubst_of_constantCoeff_zero hZ₀_zero)]
    have hsub : (fun σ ↦ (X₁ σ).subst Z₀) = fun σ ↦ New.seriesToCp (H_inv σ) := funext fun σ ↦ by
      dsimp only [Z₀]
      rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hZ_X0)
        (hasSubst_of_constantCoeff_zero hH_inv_cp0),
        hXZ_X σ, subst_X (hasSubst_of_constantCoeff_zero hH_inv_cp0)]
    rw [hsub, New.seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hH_inv0), hHH_inv τ, map_X]
  have hZ₀T₀ (τ : D.Φ) : (Z₀ τ).subst T₀ = MvPowerSeries.X τ := by
    dsimp only [Z₀]
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hH_inv_cp0)
        (hasSubst_of_constantCoeff_zero hT₀_zero),
      show (fun σ ↦ (New.seriesToCp (H_inv σ)).subst T₀) = X₁ from funext fun σ ↦ (hX₁_eq_Hinv σ).symm,
      hZ_XX τ]
  -- Step 5: Integral addition law on `Z₀` → `Z_X`, plus all `𝓞 (P.E s)`-endomorphisms on `T₀` → `X₁`, plus `hread`.
  have hadd₀ : ERH.CubicalMultiplication.HasIntegralAddition (p := p) Z₀ :=
    hasIntegralAddition_of_etaleChart_anyTangent G TM_ext.s_upper hV' hz' h₀_V' x hx Z₀ hZ₀_zero hT₀Z₀ hZ₀T₀
  have hadd_X : ERH.CubicalMultiplication.HasIntegralAddition (p := p) Z_X :=
    ERH.hasIntegralAddition_of_integralEquiv Z₀ Z_X H_ch_Cp H_inv hH_ch_Cp0 hH_inv0 hHH_inv hZ_X_from_Z₀ hadd₀
  have base0 : integralZero (A := A) β ≫ A.hom = Spec.map (CommRingCat.ofHom β) := by
    rw [integralZero, Category.assoc, Over.w]; exact Category.comp_id _
  obtain ⟨J_pt, ⟨hJb, hJV, hJz, hJ₀⟩, -⟩ := existsUnique_formalPoint (ι := D.Φ) hV' hz' base0 (h₀_V'.comp _)
  obtain ⟨_, hcmp⟩ := exists_compare_chartParam (U := U) (t := TM_ext.s_upper) hV' hz' h₀_V' hβ hx hJb hJV hJz hJ₀
  have hread (W : A.left.Opens) (hW : LandsIn (integralZero (A := A) β) W)
      (g : PointFn A.left) (hg : g.IsRegularOn W) :
      ∃ h : MvPowerSeries D.Φ (New.valRingCp p),
        ((g _ x).map New.ιₚ).subst Z₀ = New.seriesToCp h ∧
        constantCoeff h = g _ (integralZero (A := A) β) := by
    have hJW : LandsIn J_pt W := landsIn_of_constantCoeff (hJ₀.symm ▸ hW)
    have hxW : LandsIn x W := by
      have hspec : specMap (New.ιₚ (p := p)) ≫ atGeneric U.expMap 0 =
          specMap (New.valRingCp p).subtype ≫ integralZero (A := A) β :=
        specMap_comp_atGeneric_zero U hβ
      have hcp : LandsIn (specMap (New.ιₚ (p := p)) ≫ atGeneric U.expMap 0) W := hspec ▸ hW.comp _
      have h0W : LandsIn ((fun w : D.Φ → ℂ ↦ atGeneric U.expMap (TM_ext.s_upper * w)) 0) W := by
        have hz0 : (fun w : D.Φ → ℂ ↦ atGeneric U.expMap (TM_ext.s_upper * w)) 0 = atGeneric U.expMap 0 := by simp
        rw [hz0]
        rw [landsIn_iff_mem] at hcp ⊢
        have hpt : (specMap (New.ιₚ (p := p))) (IsLocalRing.closedPoint ℂ_[p]) = IsLocalRing.closedPoint ℂ :=
          Subsingleton.elim _ _
        change (atGeneric U.expMap 0) ((specMap (New.ιₚ (p := p))) (IsLocalRing.closedPoint ℂ_[p])) ∈ W at hcp
        rwa [hpt] at hcp
      exact (hx h0W).1
    refine ⟨g _ J_pt, ?_, ?_⟩
    · have h1 := hg (CommRingCat.ofHom (MvPowerSeries.map (New.ιₚ (p := p)))) x hxW
      have h2 : g _ (specMap (coordinatePullback T₀ hT₀_zero) ≫ J_pt) = (New.seriesToCp (g _ J_pt)).subst T₀ :=
        (hg (CommRingCat.ofHom (coordinatePullback T₀ hT₀_zero)) J_pt hJW).trans
          (substAlgHom_apply (hasSubst_of_constantCoeff_zero hT₀_zero) _)
      have h3 : (g _ x).map New.ιₚ = (New.seriesToCp (g _ J_pt)).subst T₀ := by
        calc (g _ x).map New.ιₚ
            = g _ (specMap (MvPowerSeries.map (New.ιₚ (p := p))) ≫ x) := h1.symm
          _ = g _ (specMap (coordinatePullback T₀ hT₀_zero) ≫ J_pt) := congrArg (g _) hcmp
          _ = (New.seriesToCp (g _ J_pt)).subst T₀ := h2
      rw [h3, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT₀_zero)
        (hasSubst_of_constantCoeff_zero hZ₀_zero),
        show (fun τ ↦ (T₀ τ).subst Z₀) = MvPowerSeries.X from funext hT₀Z₀,
        MvPowerSeries.subst_self, id_eq]
    · have h1 := hg (CommRingCat.ofHom (constantCoeff (σ := D.Φ) (R := New.valRingCp p))) J_pt hJW
      exact h1.symm.trans (congrArg (g _) hJ₀)
  -- All `𝓞 (P.E s)`-endomorphisms on `T₀` → conjugated to `X₁`.
  have hend_X (a : 𝓞 (P.E s)) :
      ∃ Sa : D.Φ → MvPowerSeries D.Φ (New.valRingCp p),
        (∀ τ, constantCoeff (Sa τ) = 0) ∧
        ∀ τ, (New.seriesToCp (Sa τ)).subst X₁ =
          rescale (fun σ ↦ New.ιₚ (New.Φ σ (a : P.E s))) (X₁ τ) := by
    have H_cpx := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (complexBase F.val.toRingHom) (A := D₀.group)
    obtain ⟨j, hj, hproj⟩ := IsGroupBaseChange.exists_factorThrough
      (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (integralBase F.val.toRingHom p) (A := D₀.group)) H_cpx
      ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := p)) ≫
        integralBase F.val.toRingHom p = complexBase F.val.toRingHom)
    have cm (v : D.Φ × Unit → ℂ) :
        G.uniformisation.expMap (fun i ↦ New.Φ i.1 (a : P.E s) * v i) = a • G.uniformisation.expMap v := by
      apply H_cpx.pointEquiv.injective
      apply (cancel_epi (complexBaseIso F.val.toRingHom).hom).mp
      rw [map_smul, ModuleObj.comp_smul]
      exact G.cm_marked a v
    have hact (v : D.Φ → ℂ) :
        atGeneric U.expMap (TM_ext.s_upper * ((fun i ↦ New.Φ i (a : P.E s)) * v)) =
          atGeneric U.expMap (TM_ext.s_upper * v) ≫ (a • 𝟙 A).left := by
      rw [ERH.ThetaModel.principalCartierUniformisation_generic D₀ G.uniformisation hproj,
        ERH.ThetaModel.principalCartierUniformisation_generic D₀ G.uniformisation hproj]
      have hcoords : (fun i : D.Φ × Unit ↦ (TM_ext.s_upper * ((fun i ↦ New.Φ i (a : P.E s)) * v)) i.1) =
          fun i ↦ New.Φ i.1 (a : P.E s) * (TM_ext.s_upper * v) i.1 := by
        ext i; simp [mul_left_comm]
      rw [hcoords, cm]
      simpa only [IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left, Category.assoc] using
        congrArg CommaMorphism.left ((hj.pointEquiv.map_smul a (G.uniformisation.expMap (fun i ↦ (TM_ext.s_upper * v) i.1))).trans
          (by rw [ModuleObj.comp_smul, Category.comp_id] : a • hj.pointEquiv (G.uniformisation.expMap (fun i ↦ (TM_ext.s_upper * v) i.1)) =
            hj.pointEquiv (G.uniformisation.expMap (fun i ↦ (TM_ext.s_upper * v) i.1)) ≫ (a • 𝟙 A)))
    have hend₀ (τ : D.Φ) :
        ∃ G₀ : MvPowerSeries D.Φ (New.valRingCp p),
          rescale (fun σ ↦ New.ιₚ (New.Φ σ (a : P.E s))) (T₀ τ) = (New.seriesToCp G₀).subst T₀ :=
      ⟨_, ERH.CMCartierParameters.chartParam_rescale_of_endomorphism U TM_ext.s_upper β hV' hz' h₀_V' hβ hx
        hJb hJV hJz hJ₀ (a • 𝟙 A).left _ (by
          rw [integralZero, Category.assoc, ← Over.comp_left, ModuleObj.comp_smul, Category.comp_id, smul_zero])
        hact τ⟩
    choose Ga₀ hGa₀ using hend₀
    have hGa₀_zero (τ : D.Φ) : constantCoeff (Ga₀ τ) = 0 := by
      apply Subtype.ext; change constantCoeff (New.seriesToCp (Ga₀ τ)) = 0
      have h1 := congrArg constantCoeff (hGa₀ τ)
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
        coeff_zero_eq_constantCoeff_apply, hT₀_zero τ] at h1
      have h2 : constantCoeff ((New.seriesToCp (Ga₀ τ)).subst T₀) = constantCoeff (New.seriesToCp (Ga₀ τ)) := by
        have hs := hasSubst_of_constantCoeff_zero hT₀_zero
        have h0 := constantCoeff_subst_eq_zero hs hT₀_zero (by
          rw [map_sub, constantCoeff_C, sub_self] :
            constantCoeff (New.seriesToCp (Ga₀ τ) - C (constantCoeff (New.seriesToCp (Ga₀ τ)))) = 0)
        rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom hs, subst_C,
          map_sub, constantCoeff_C, sub_eq_zero] at h0
        exact h0
      exact h2.symm.trans h1.symm
    let Sa : D.Φ → MvPowerSeries D.Φ (New.valRingCp p) :=
      fun τ ↦ (H_inv τ).subst (fun σ ↦ (Ga₀ σ).subst H_ch_Cp)
    have hGa_H₀ (σ : D.Φ) : constantCoeff ((Ga₀ σ).subst H_ch_Cp) = 0 :=
      constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hH_ch_Cp0) hH_ch_Cp0 (hGa₀_zero σ)
    refine ⟨Sa, fun τ ↦ constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hGa_H₀) hGa_H₀ (hH_inv0 τ),
      fun τ ↦ ?_⟩
    have hresc_sub (c : D.Φ → ℂ_[p]) (F_s : MvPowerSeries D.Φ ℂ_[p]) (g_s : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (hg : ∀ i, constantCoeff (g_s i) = 0) :
        rescale c (F_s.subst g_s) = F_s.subst (fun i ↦ rescale c (g_s i)) := by
      rw [rescale_eq_subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hg) (.smul_X _)]
      congr 1; funext i; rw [rescale_eq_subst]
    have hSa_eq : (New.seriesToCp (Sa τ)).subst X₁ =
        (New.seriesToCp (H_inv τ)).subst (fun σ ↦ ((New.seriesToCp (Ga₀ σ)).subst T₀)) := by
      dsimp only [Sa]
      rw [New.seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hGa_H₀),
        subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun σ ↦ by
          rw [constantCoeff_map, hGa_H₀ σ]; rfl) (hasSubst_of_constantCoeff_zero hX₁_0)]
      congr 1; funext σ
      rw [map_subst (hasSubst_of_constantCoeff_zero hH_ch_Cp0),
        subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun j ↦ by
          rw [constantCoeff_map, hH_ch_Cp0 j]; rfl) (hasSubst_of_constantCoeff_zero hX₁_0)]
      congr 1; funext j; exact (hT₀_eq_H j).symm
    rw [hSa_eq, show (fun σ ↦ (New.seriesToCp (Ga₀ σ)).subst T₀) =
        fun σ ↦ rescale (fun i ↦ New.ιₚ (New.Φ i (a : P.E s))) (T₀ σ) from funext fun σ ↦ (hGa₀ σ).symm,
      ← hresc_sub _ _ T₀ hT₀_zero, ← hX₁_eq_Hinv τ]
  -- Step 6: Build `B₀` (Taylor series of `chart.basis ... ch.j₀`), normalize to `bC`, get `HasIntegralCube` + `hsym`!
  let π_int : A.left ⟶ host.group.left :=
    ((Over.mapPullbackAdj (integralBase F.val.toRingHom p)).counit.app D₀.group).left
  have h0A_j : LandsIn ((0 : 𝟙_ _ ⟶ A).left ≫ π_int) (host.line.opens ch.j₀) := by
    have h_open : (host.line.pull (fibreMap F.val.toRingHom host p)).opens ch.j₀ =
        fibreToPlace F.val.toRingHom host p ⁻¹ᵁ (π_int ⁻¹ᵁ host.line.opens ch.j₀) := by
      change (fibreMap F.val.toRingHom host p) ⁻¹ᵁ host.line.opens ch.j₀ = _
      have hf : fibreMap F.val.toRingHom host p = fibreToPlace F.val.toRingHom host p ≫ π_int :=
        (Limits.pullback.lift_fst _ _ _).symm
      rw [hf]
      rfl
    exact landsIn_of_specialFibre_origin F.val.toRingHom host p (π_int ⁻¹ᵁ host.line.opens ch.j₀)
      (h_open ▸ ch.atJ₀)
  have hi₀_int : LandsIn (integralZero (A := A) β ≫ π_int) (host.line.opens ch.j₀) := by
    rw [integralZero, Category.assoc]; exact h0A_j.comp _
  obtain ⟨hi₀, q, t₃, hq, hqj, ht₃, hmatch⟩ :=
    ERH.ThetaModel.exists_matchedTriplePoint_of_etaleChart G par powers TM_ext.s_upper
      hV' hz' h₀_V' x hx ch.j₀ hi₀_int
  let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := F.val.toRingHom)
    (M := host) G.uniformisation G.lattice D₀.isSection (powers.signedDivisor G.lattice par)
  let mulS : (D.Φ → ℂ) →L[ℂ] (D.Φ × Unit → ℂ) :=
    ContinuousLinearMap.pi fun x ↦
      TM_ext.s_upper x.1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : D.Φ ↦ ℂ) x.1
  have han_B₀ : AnalyticAt ℂ (fun v : D.Φ → ℂ ↦ C_sc.basis (mulS v) ch.j₀) 0 :=
    (C_sc.analytic 0 ch.j₀ hi₀).comp_of_eq (mulS.analyticAt 0) (map_zero mulS)
  obtain ⟨B₀, hB₀_line_raw⟩ := exists_lineTaylor han_B₀
  have hB₀_line (w : D.Φ → ℂ) : alongLine w B₀ = New.taylorAtZero (fun t : ℂ ↦
      C_sc.basis (fun y : D.Φ × Unit ↦ t * (TM_ext.s_upper y.1 * w y.1)) ch.j₀) :=
    (hB₀_line_raw w).trans (congrArg New.taylorAtZero (funext fun c ↦
      congrArg (fun z ↦ C_sc.basis z ch.j₀) (funext fun y ↦ by
        change TM_ext.s_upper y.1 * (c * w y.1) = c * (TM_ext.s_upper y.1 * w y.1); ring)))
  have hB₀_const : constantCoeff B₀ = C_sc.basis 0 ch.j₀ := by
    have h1 := congrArg PowerSeries.constantCoeff (hB₀_line 0)
    have h2 : PowerSeries.constantCoeff (alongLine (0 : D.Φ → ℂ) B₀) = constantCoeff B₀ := by
      simp [alongLine, PowerSeries.constantCoeff]
    rw [h2] at h1
    refine h1.trans ?_
    have hzero : (fun t : ℂ ↦ C_sc.basis (fun y : D.Φ × Unit ↦ t * (TM_ext.s_upper y.1 * (0 : D.Φ → ℂ) y.1)) ch.j₀) =
        fun _ ↦ C_sc.basis 0 ch.j₀ := funext fun _ ↦ congrArg (fun z ↦ C_sc.basis z ch.j₀) (by ext; simp)
    rw [hzero, New.taylorAtZero_const, PowerSeries.constantCoeff_C]
  have hB₀_ne : constantCoeff B₀ ≠ 0 := hB₀_const ▸ C_sc.nonzero 0 ch.j₀ hi₀
  let uB_C : (MvPowerSeries D.Φ ℂ)ˣ :=
    (MvPowerSeries.isUnit_iff_constantCoeff.2 (by
      rw [map_mul, constantCoeff_C, inv_mul_cancel₀ hB₀_ne]; exact isUnit_one) :
      IsUnit (C (constantCoeff B₀)⁻¹ * B₀)).unit
  have huB_C_val : uB_C.val = C (constantCoeff B₀)⁻¹ * B₀ := IsUnit.unit_spec _
  have huB_line (v : D.Φ → ℂ) : alongLine v uB_C.val = New.taylorAtZero (fun c : ℂ ↦
      C_sc.basis (fun j : D.Φ × Unit ↦ c * (TM_ext.s_upper j.1 * v j.1)) ch.j₀ / C_sc.basis 0 ch.j₀) := by
    have han_v : AnalyticAt ℂ (fun c : ℂ ↦
        C_sc.basis (fun j : D.Φ × Unit ↦ c * (TM_ext.s_upper j.1 * v j.1)) ch.j₀) 0 := by
      have hlin_c : AnalyticAt ℂ (fun c : ℂ ↦ (fun j : D.Φ × Unit ↦ c * (TM_ext.s_upper j.1 * v j.1))) 0 :=
        ((analyticAt_id.smul (analyticAt_const (v := fun j : D.Φ × Unit ↦ TM_ext.s_upper j.1 * v j.1)))).congr
          (.of_forall fun c ↦ by ext j; simp)
      exact (C_sc.analytic 0 ch.j₀ hi₀).comp_of_eq hlin_c (by ext j; simp)
    rw [huB_C_val, map_mul, hB₀_line v,
      show alongLine v (C (constantCoeff B₀)⁻¹) = PowerSeries.C (constantCoeff B₀)⁻¹ by
        simp [alongLine, rescale_eq_subst, subst_C]; rfl,
      ← New.taylorAtZero_const, ← New.taylorAtZero_mul analyticAt_const han_v]
    congr 1; funext c; rw [hB₀_const, div_eq_inv_mul]
  let uB : (MvPowerSeries D.Φ ℂ_[p])ˣ := Units.map (MvPowerSeries.map New.ιₚ).toMonoidHom uB_C
  -- Cube for `uB` on `Z₀` → `Z_X`!
  let A_lin : (D.Φ → ℂ) →ₗ[ℂ] (InfinitePlace (P.E s) × Unit → ℂ) :=
    { toFun := fun v j ↦ TM_ext.s_upper j.1 * v j.1
      map_add' := fun v w ↦ by ext j; simp [mul_add]
      map_smul' := fun c v ↦ by ext j; simp [mul_left_comm] }
  have hcube_law : host.line.picClass.CubeLaw :=
    D₀.integralCubeLaw_of_markedThetaPowers P s G.uniformisation G.lattice powers
  have hcube_uB₀ : ERH.CubicalMultiplication.HasIntegralCube Z₀ hZ₀_zero uB :=
    hasIntegralCube_of_cubeLaw_markedPoints C_sc Z₀ hZ₀_zero hcube_law ch.j₀ hi₀ A_lin uB_C
      (fun v ↦ (huB_line v).trans (congrArg New.taylorAtZero (funext fun c ↦ rfl)))
      q hq hqj t₃ ht₃ (hmatch Z₀ hZ₀_zero hT₀Z₀)
  have hcube_uB_X : ERH.CubicalMultiplication.HasIntegralCube Z_X hZ_X0 uB :=
    ERH.hasIntegralCube_of_integralEquiv Z₀ Z_X hZ₀_zero hZ_X0 H_ch_Cp hH_ch_Cp0 hZ_X_from_Z₀ uB hcube_uB₀
  -- Symmetry for `uB` on `Z₀` → `Z_X`!
  obtain ⟨huB0, ⟨h_sym₀, hh_sym₀, hsym_eq₀⟩, -⟩ :=
    ERH.ThetaModel.exists_sym_and_rosati_of_markedStage G par powers TM_ext.s_upper x hx ch.j₀
      hi₀_int uB_C huB_line Z₀ hZ₀_zero hread
  have hsym_uB₀ :
      (ERH.CubicalMultiplication.scalarFrame Z₀ hZ₀_zero uB (-1) /
          ERH.CubicalMultiplication.multipleFrame Z₀ hZ₀_zero uB 1).val ∈
        (New.seriesToCp (p := p) (σ := D.Φ)).range := by
    dsimp only at hsym_eq₀
    have hL1 : rescale (fun τ : D.Φ ↦ New.ιₚ (New.Φ τ ((1 : 𝓞 (P.E s)) : P.E s))) (New.mvLogOf uB.val) =
        New.mvLogOf uB.val := by
      have h1 : (fun τ : D.Φ ↦ New.ιₚ (New.Φ τ ((1 : 𝓞 (P.E s)) : P.E s))) = 1 := by ext; simp
      rw [h1, rescale_one]; rfl
    have hLm1 : rescale (fun τ : D.Φ ↦ New.ιₚ (New.Φ τ ((-1 : 𝓞 (P.E s)) : P.E s))) (New.mvLogOf uB.val) =
        rescale (fun _ : D.Φ ↦ (-1 : ℂ_[p])) (New.mvLogOf uB.val) := by
      congr 1; ext; simp
    change (New.expSubst (rescale (fun τ : D.Φ ↦ New.ιₚ (New.Φ τ ((1 : 𝓞 (P.E s)) : P.E s))) (New.mvLogOf uB.val) -
      rescale (fun τ : D.Φ ↦ New.ιₚ (New.Φ τ ((-1 : 𝓞 (P.E s)) : P.E s))) (New.mvLogOf uB.val))).subst Z₀ =
      New.seriesToCp h_sym₀ at hsym_eq₀
    rw [hL1, hLm1] at hsym_eq₀
    exact integral_symm_of_expSubst_log hZ₀_zero huB0 hh_sym₀ hsym_eq₀
  have hsym_uB_X :
      (ERH.CubicalMultiplication.scalarFrame Z_X hZ_X0 uB (-1) /
          ERH.CubicalMultiplication.multipleFrame Z_X hZ_X0 uB 1).val ∈
        (New.seriesToCp (p := p) (σ := D.Φ)).range := by
    obtain ⟨S₀, hS₀⟩ := hsym_uB₀
    refine ⟨S₀.subst H_ch_Cp, ?_⟩
    have hH_sub : HasSubst H_ch_Cp := hasSubst_of_constantCoeff_zero hH_ch_Cp0
    have hH_cp_sub : HasSubst (fun σ ↦ New.seriesToCp (H_ch_Cp σ)) :=
      hasSubst_of_constantCoeff_zero hH_ch_cp0
    have h1 : New.seriesToCp (S₀.subst H_ch_Cp) =
        ((ERH.CubicalMultiplication.scalarFrame Z₀ hZ₀_zero uB (-1) /
            ERH.CubicalMultiplication.multipleFrame Z₀ hZ₀_zero uB 1).val).subst
          (fun σ ↦ New.seriesToCp (H_ch_Cp σ)) := by
      rw [New.seriesToCp, map_subst hH_sub]
      exact congrArg (fun f : MvPowerSeries D.Φ ℂ_[p] ↦ f.subst (fun σ ↦ New.seriesToCp (H_ch_Cp σ))) hS₀
    rw [h1]
    have hq_sub (c : ℂ_[p]) :
        (uB.val.subst (fun i ↦ c • Z₀ i)).subst (fun σ ↦ New.seriesToCp (H_ch_Cp σ)) =
          uB.val.subst (fun i ↦ c • Z_X i) := by
      rw [subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero fun i ↦ by rw [smul_eq_C_mul, map_mul, hZ₀_zero i, mul_zero]) hH_cp_sub]
      congr 1; funext i
      rw [subst_smul hH_cp_sub, hZ_X_from_Z₀ i]
    have hdiv_eq :
        (ERH.CubicalMultiplication.scalarFrame Z_X hZ_X0 uB (-1) /
            ERH.CubicalMultiplication.multipleFrame Z_X hZ_X0 uB 1).val =
          ((ERH.CubicalMultiplication.scalarFrame Z₀ hZ₀_zero uB (-1) /
            ERH.CubicalMultiplication.multipleFrame Z₀ hZ₀_zero uB 1).val).subst
            (fun σ ↦ New.seriesToCp (H_ch_Cp σ)) := by
      have hm1 : (ERH.CubicalMultiplication.multipleFrame Z_X hZ_X0 uB 1).val =
          (ERH.CubicalMultiplication.multipleFrame Z₀ hZ₀_zero uB 1).val.subst
            (fun σ ↦ New.seriesToCp (H_ch_Cp σ)) := by
        rw [ERH.CubicalMultiplication.multipleFrame_val, ERH.CubicalMultiplication.multipleFrame_val]
        simpa only [one_smul] using (hq_sub 1).symm
      have hs1 : (ERH.CubicalMultiplication.scalarFrame Z_X hZ_X0 uB (-1)).val =
          (ERH.CubicalMultiplication.scalarFrame Z₀ hZ₀_zero uB (-1)).val.subst
            (fun σ ↦ New.seriesToCp (H_ch_Cp σ)) := by
        rw [ERH.CubicalMultiplication.scalarFrame_val, ERH.CubicalMultiplication.scalarFrame_val]
        exact (hq_sub (-1)).symm
      have hu_m : IsUnit (ERH.CubicalMultiplication.multipleFrame Z_X hZ_X0 uB 1).val := Units.isUnit _
      refine hu_m.mul_right_cancel ?_
      rw [← Units.val_mul, div_mul_cancel, hm1, ← coe_substAlgHom hH_cp_sub, ← map_mul,
        coe_substAlgHom hH_cp_sub, ← Units.val_mul, div_mul_cancel, hs1]
    exact hdiv_eq.symm
  -- Step 7: Relate `uB` to `u_TM := C (constantCoeff U₁)⁻¹ * U₁` via `ch.hframe₀`, and divide out `ch.u₀`!
  have hU₁_ne : constantCoeff U₁ ≠ 0 := by
    have h1 : constantCoeff U₁ = (New.ιₚ.comp F.val.toRingHom) (constantCoeff TM_ext.U) :=
      MvPowerSeries.constantCoeff_map (New.ιₚ.comp F.val.toRingHom) TM_ext.U
    rw [h1]; exact (map_ne_zero _).2 TM_ext.hU₀
  let u_TM : (MvPowerSeries D.Φ ℂ_[p])ˣ :=
    (MvPowerSeries.isUnit_iff_constantCoeff.2 (by
      rw [map_mul, constantCoeff_C, inv_mul_cancel₀ hU₁_ne]; exact isUnit_one) :
      IsUnit (C (constantCoeff U₁)⁻¹ * U₁)).unit
  have hu_TM_val : u_TM.val = C (constantCoeff U₁)⁻¹ * U₁ := IsUnit.unit_spec _
  have hframe : B₀.map New.ιₚ = U₁ * (New.seriesToCp ch.u₀.val).subst X₁ := ch.hframe₀ B₀ hB₀_line
  let w₀ : (MvPowerSeries D.Φ (New.valRingCp p))ˣ :=
    Units.map (C (σ := D.Φ) (R := New.valRingCp p)).toMonoidHom
      (Units.map constantCoeff.toMonoidHom ch.u₀)⁻¹ * ch.u₀
  have hw₀_val : New.seriesToCp w₀.val =
      C (constantCoeff (New.seriesToCp ch.u₀.val))⁻¹ * New.seriesToCp ch.u₀.val := by
    have hc : constantCoeff (New.seriesToCp ch.u₀.val) = ((constantCoeff ch.u₀.val : New.valRingCp p) : ℂ_[p]) := rfl
    have hinv : ((Units.map constantCoeff.toMonoidHom ch.u₀)⁻¹.val : ℂ_[p]) =
        (constantCoeff (New.seriesToCp ch.u₀.val))⁻¹ := by
      have h1 : (Units.map constantCoeff.toMonoidHom ch.u₀).val *
          (Units.map constantCoeff.toMonoidHom ch.u₀)⁻¹.val = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h2 := congrArg Subtype.val h1
      simp only [Subring.coe_mul, OneMemClass.coe_one] at h2
      exact eq_inv_of_mul_eq_one_right (hc ▸ h2)
    change New.seriesToCp (C (Units.map constantCoeff.toMonoidHom ch.u₀)⁻¹.val * ch.u₀.val) = _
    rw [map_mul]
    congr 1
    rw [New.seriesToCp, map_C]
    exact congrArg C hinv
  let u₂ : (MvPowerSeries D.Φ ℂ_[p])ˣ :=
    Units.map ((substAlgHom (hasSubst_of_constantCoeff_zero hX₁_0)).toMonoidHom.comp
      (New.seriesToCp (p := p) (σ := D.Φ)).toMonoidHom) w₀
  have hu₂_val : u₂.val = (New.seriesToCp w₀.val).subst X₁ := by
    dsimp only [u₂, Units.map]
    exact substAlgHom_apply (hasSubst_of_constantCoeff_zero hX₁_0) (New.seriesToCp w₀.val)
  have huB_eq_mul : uB = u_TM * u₂ := by
    apply Units.ext
    have hB_const_eq : New.ιₚ (constantCoeff B₀) =
        constantCoeff U₁ * constantCoeff (New.seriesToCp ch.u₀.val) := by
      have h1 := congrArg constantCoeff hframe
      rw [constantCoeff_map, map_mul] at h1
      have h2 : constantCoeff ((New.seriesToCp ch.u₀.val).subst X₁) =
          constantCoeff (New.seriesToCp ch.u₀.val) := by
        have hs := hasSubst_of_constantCoeff_zero hX₁_0
        have h0 := constantCoeff_subst_eq_zero hs hX₁_0 (by
          rw [map_sub, constantCoeff_C, sub_self] :
            constantCoeff (New.seriesToCp ch.u₀.val - C (constantCoeff (New.seriesToCp ch.u₀.val))) = 0)
        rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom hs, subst_C,
          map_sub, constantCoeff_C, sub_eq_zero] at h0
        exact h0
      exact h1.trans (congrArg (constantCoeff U₁ * ·) h2)
    change (C (constantCoeff B₀)⁻¹ * B₀).map New.ιₚ = u_TM.val * u₂.val
    rw [map_mul, map_C, map_inv₀, hB_const_eq, mul_inv, hframe, hu_TM_val, hu₂_val, hw₀_val]
    have hsub_u₂ : (C (constantCoeff (New.seriesToCp ch.u₀.val))⁻¹ * New.seriesToCp ch.u₀.val).subst X₁ =
        C (constantCoeff (New.seriesToCp ch.u₀.val))⁻¹ * (New.seriesToCp ch.u₀.val).subst X₁ := by
      rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero hX₁_0), map_mul,
        substAlgHom_apply, substAlgHom_apply, subst_C]
    rw [hsub_u₂, map_mul]
    ring
  have hu₂_subst_Z : u₂.val.subst Z_X = New.seriesToCp w₀.val := by
    rw [hu₂_val, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hX₁_0)
      (hasSubst_of_constantCoeff_zero hZ_X0),
      show (fun τ ↦ (X₁ τ).subst Z_X) = MvPowerSeries.X from funext hXZ_X,
      MvPowerSeries.subst_self, id_eq]
  have hcube_TM : ERH.CubicalMultiplication.HasIntegralCube Z_X hZ_X0 u_TM :=
    hasIntegralCube_of_mul_integralUnit hZ_X0 hadd_X hu₂_subst_Z (huB_eq_mul ▸ hcube_uB_X)
  obtain ⟨G_neg, hG_neg0, hG_neg_eq⟩ := hend_X (-1 : 𝓞 (P.E s))
  have hG_neg : ∀ τ, rescale (fun _ : D.Φ ↦ (-1 : ℂ_[p])) (X₁ τ) = (New.seriesToCp (G_neg τ)).subst X₁ :=
    fun τ ↦ by simpa using (hG_neg_eq τ).symm
  have hsym_TM :
      (ERH.CubicalMultiplication.scalarFrame Z_X hZ_X0 u_TM (-1) /
          ERH.CubicalMultiplication.multipleFrame Z_X hZ_X0 u_TM 1).val ∈
        (New.seriesToCp (p := p) (σ := D.Φ)).range :=
    integral_symm_of_mul_integralUnit hZ_X0 hX₁_0 hXZ_X hG_neg0 hG_neg hu₂_val
      (huB_eq_mul ▸ hsym_uB_X)
  have hFrame_ext : HasCubicalFrameAt (D := D) TM_ext p :=
    hasCubicalFrameAt_of_chart TM_ext Z_X hZ_X0 hZ_XX hXZ_X hadd_X u_TM hu_TM_val hcube_TM hsym_TM
  refine ⟨hasCubicalFrameAt_of_extendField_of_v_eq_one TM hv F hKF hFrame_ext, fun a ↦ ?_⟩
  obtain ⟨Sa, hSa0, hSa⟩ := hend_X a
  refine ⟨Sa, hSa0, fun τ ↦ ?_⟩
  have hX_fn : (fun σ : D.Φ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) = X₁ :=
    funext fun σ ↦ (hX₁_eq σ).symm
  rw [hX_fn, ← hX₁_eq τ]
  exact hSa τ

/-- **Direct projection (`HasCubicalFrameAt` for EVERY prime `p` INCLUDING `p = 2` and EVERY totally real `k`)**
from `C/END-26`'s `PrincipalOffLevelLocalChart` on any `MarkedPrincipalCMStage` with `[HasProjEmbedding]`. -/
theorem hasCubicalFrameAt_of_principalOffLevelLocalChart
    {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) (hv : TM.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : TM.K ≤ F)
    (G : MarkedPrincipalCMStage P D.towerExp F)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (ch : PrincipalOffLevelLocalChart (TM.extendField_of_v_eq_one hv F hKF)
      G.principal G.parallelogram G.uniformisation G.lattice (G.hasMarkedThetaPowers P D.towerExp) p) :
    HasCubicalFrameAt (D := D) TM p :=
  (hasCubicalFrameAt_and_endomorphisms_of_principalOffLevelLocalChart TM hv F hKF G p ch).1

/-- **Direct multiplication-by-`p` formal series `Sp` linearized by `TM.X` (`hSp`, `hSp0`, `hXp`)**
for EVERY prime `p` INCLUDING `p = 2` and EVERY totally real `k`, from `C/END-26`'s `PrincipalOffLevelLocalChart`. -/
theorem exists_mulByP_of_principalOffLevelLocalChart
    {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) (hv : TM.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : TM.K ≤ F)
    (G : MarkedPrincipalCMStage P D.towerExp F)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (ch : PrincipalOffLevelLocalChart (TM.extendField_of_v_eq_one hv F hKF)
      G.principal G.parallelogram G.uniformisation G.lattice (G.hasMarkedThetaPowers P D.towerExp) p) :
    ∃ Sp : D.Φ → MvPowerSeries D.Φ ℂ_[p],
      (∀ i a, ‖coeff a (Sp i)‖ ≤ 1) ∧
      (∀ i, constantCoeff (Sp i) = 0) ∧
      ∀ i, (Sp i).subst (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) =
        rescale (fun _ : D.Φ ↦ (p : ℂ_[p])) ((TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom)) := by
  obtain ⟨Sp_int, hSp0, hSp⟩ :=
    (hasCubicalFrameAt_and_endomorphisms_of_principalOffLevelLocalChart TM hv F hKF G p ch).2
      (p : 𝓞 (P.E D.towerExp))
  refine ⟨fun i ↦ (Sp_int i).map (New.valRingCp p).subtype,
    fun i a ↦ by rw [coeff_map]; exact (coeff a (Sp_int i)).2,
    fun i ↦ by rw [constantCoeff_map, hSp0 i, map_zero],
    fun i ↦ ?_⟩
  simpa only [map_natCast] using hSp i

/-! ## §3. Unified `MarkedPrincipalCMStage` Lower-Witness Assembly (`C/END-26` + `C/END-28`) -/

/-- **All-data `AllDataH1LocalFormalModuleBound TM` on `MarkedPrincipalCMStage` using `C/END-26`'s
`PrincipalOffLevelLocalChart` to discharge `HasCubicalFrameAt` at EVERY prime `p` INCLUDING `p = 2`**
(ZERO `HasCubicalFrameAt` hypothesis at ANY prime!). -/
theorem allDataH1LocalFormalModuleBound_of_markedStage_localCharts
    (TM : ∀ s : ℕ, ERH.ThetaModel P s) (hv : ∀ s : ℕ, (TM s).v = 1)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)] (hKF : ∀ s, (TM s).K ≤ F s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (F s))
    (localCharts : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      Nonempty (PrincipalOffLevelLocalChart
        ((TM s).extendField_of_v_eq_one (hv s) (F s) (hKF s))
        (G s).principal (G s).parallelogram (G s).uniformisation (G s).lattice
        ((G s).hasMarkedThetaPowers P s) p))
    (hU0_all : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ‖(New.ιₚ ((TM s).K.val (MvPowerSeries.constantCoeff (TM s).U)) : ℂ_[p])‖ = 1)
    (hX_all : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p.Coprime (P.q₁ s) → p ≠ P.d →
      (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((TM s).X τ).map (New.ιₚ.comp (TM s).K.val.toRingHom))‖ ≤ 1) ∧
      ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((TM s).X τ).map (New.ιₚ.comp (TM s).K.val.toRingHom))).det‖ = 1)
    (h_bad_d : ∀ (D : New.Data P) (iso : ℂ ≃+* PadicAlgCl P.d),
      letI : New.PadicPlace P.d := ⟨New.complexToCp iso⟩
      ∃ (G_c : MvPowerSeries D.Φ (New.valRingCp P.d)) (a : D.Φ → ℂ_[P.d]),
        (∀ τ : D.Φ, ‖a τ‖ = (P.d : ℝ) ^
          (-(1 / ((P.d : ℝ) - 1) - (ERH.AuxPrimeMarked.numer P D.towerExp τ : ℝ) /
            ERH.AuxPrimeMarked.denom P D.towerExp))) ∧
        ∀ l₂ : D.Φ →₀ ℕ,
          MvPowerSeries.coeff l₂ (integralCoordPullback (D := D) (p := P.d) (TM D.towerExp) G_c) =
            (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[P.d]))
    (h_bad_q0 : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ ι : New.PrimePadicIso,
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∈ P.q₀.primeFactors → (ι.prime : ℕ) ≠ P.d →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        ∃ (G_c : MvPowerSeries D.Φ (New.valRingCp ι.prime))
          (w : D.Φ → ℕ → ℝ) (pr : ℕ → D.Φ → D.Φ) (a : D.Φ → ℂ_[ι.prime]),
          (∀ τ, w τ 0 = 0) ∧ (∀ τ n, 0 ≤ w τ n) ∧ (∀ τ n, w τ n ≤ 1) ∧
          (∀ τ ∈ D.bPlaces, ∀ n, w τ n ≠ 0 → pr n τ ∉ D.bPlaces) ∧
          (∀ τ : D.Φ, ‖a τ‖ = ((ι.prime : ℕ) : ℝ) ^ (-∑' n : ℕ, w τ n * (((ι.prime : ℕ) : ℝ)⁻¹) ^ n)) ∧
          (∀ l₂ : D.Φ →₀ ℕ,
            MvPowerSeries.coeff l₂ (integralCoordPullback (D := D) (TM D.towerExp) G_c) =
              (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[ι.prime])) ∧
          (∑ τ : D.Φ, ∑' n : ℕ, w τ n *
            ((D.weight τ : ℝ) / ((ι.prime : ℕ) : ℝ) ^ n - (D.weight (pr n τ) : ℝ))⁺) ≤
            D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)))
    (h_good_char : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ 2 * D.natB →
      ∃ (G_c : MvPowerSeries D.Φ (New.valRingCp p)) (a : D.Φ → ℂ_[p]),
        (∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^
          (-(1 / ((p : ℝ) - 1) -
            (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm τ)))) ∧
        ∀ l₂ : D.Φ →₀ ℕ,
          MvPowerSeries.coeff l₂ (integralCoordPullback (D := D) (TM D.towerExp) G_c) =
            (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]))
    (h_small_dlog : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (TM D.towerExp).U.map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom) =
          MvPowerSeries.pderiv j ((TM D.towerExp).U.map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_dlog : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (TM D.towerExp).U.map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom) =
          MvPowerSeries.pderiv j ((TM D.towerExp).U.map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        ∀ τ ∈ D.bPlaces,
          IsLeastDegUnitModMax (N (P.partner D.towerExp p 1 τ)) (Finsupp.single τ p)) :
    AllDataH1LocalFormalModuleBound TM := by
  refine allDataH1LocalFormalModuleBound_of_cubicalFrame TM hU0_all hX_all ?_
    h_bad_d h_bad_q0 h_good_char h_small_dlog h_large_dlog
  intro D p _ _ _ _ _
  obtain ⟨ch⟩ := localCharts D.towerExp p
  exact hasCubicalFrameAt_of_principalOffLevelLocalChart (TM D.towerExp) (hv D.towerExp)
    (F D.towerExp) (hKF D.towerExp) (G D.towerExp) p ch

/-- **UNIFIED ENDPOINT `ERH.LowerWitness` CALLER ON `MarkedPrincipalCMStage` (`C/END-26` + `C/END-28`):**
one single `PrincipalOffLevelLocalChart` family on `G P s` (instantiating directly to
`ERH.canonicalCMStage P s (TM P s).K` on `ERH.main_of_thetaModel_cubicalSections`, sharing `hvac` and
`hN₀` with `h_div_stage`!) SIMULTANEOUSLY discharges:
1. **`FixedMarginalFiniteJetImageOffLevel (TM P)`** (`C/END-26`, ZERO `hsurj`, ZERO `hFJ_RR`, ZERO `OneCopyOffLevelCMTameData`), AND
2. **`HasCubicalFrameAt (TM P D.towerExp) p` for EVERY prime `p` INCLUDING `p = 2`!** (`C/END-28`, ZERO cyclic charts, ZERO `C/END-27`, ZERO level primes, ZERO `HasCubicalFrameAt` hypothesis at ANY prime!). -/
theorem lowerWitness_of_markedStage_localCharts_and_cubicalH1
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (TM : ∀ (P : New.Parameters k) (s : ℕ), ERH.ThetaModel P s)
    (hv : ∀ (P : New.Parameters k) (s : ℕ), (TM P s).v = 1)
    (h_vac_unit : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ‖(New.ιₚ (P.vacuumScale s / (TM P s).a) : ℂ_[p])‖ = 1)
    (F : New.Parameters k → ℕ → IntermediateField ℚ ℂ)
    [∀ P s, NumberField (F P s)]
    (hKF : ∀ (P : New.Parameters k) (s : ℕ), (TM P s).K ≤ F P s)
    (G : ∀ (P : New.Parameters k) (s : ℕ), MarkedPrincipalCMStage P s (F P s))
    (hvac : ∀ (P : New.Parameters k) (s : ℕ),
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (F P s).val.toRingHom)
        (M := (G P s).principal.model (G P s).parallelogram) (G P s).uniformisation (G P s).lattice
        (G P s).principal.isSection (G P s).divisor).sectionFunction (G P s).principal.section =
        (TM P s).F_vac)
    (hN₀ : ∀ (P : New.Parameters k) (s : ℕ),
      ∃ (J₀ : Type) (_ : Finite J₀) (d₀ : ℕ) (N₀ : LineBundle (G P s).principal.group.left J₀),
        N₀.IsProjEmbedding (G P s).principal.group.hom ∧
        N₀.picClass = d₀ • (G P s).principal.line.picClass)
    (localCharts : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      Nonempty (PrincipalOffLevelLocalChart
        ((TM P s).extendField_of_v_eq_one (hv P s) (F P s) (hKF P s))
        (G P s).principal (G P s).parallelogram (G P s).uniformisation (G P s).lattice
        ((G P s).hasMarkedThetaPowers P s) p))
    (hU0_all : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ‖(New.ιₚ ((TM P s).K.val (MvPowerSeries.constantCoeff (TM P s).U)) : ℂ_[p])‖ = 1)
    (hX_all : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p.Coprime (P.q₁ s) → p ≠ P.d →
      (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((TM P s).X τ).map (New.ιₚ.comp (TM P s).K.val.toRingHom))‖ ≤ 1) ∧
      ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((TM P s).X τ).map (New.ιₚ.comp (TM P s).K.val.toRingHom))).det‖ = 1)
    (h_bad_d : ∀ (P : New.Parameters k) (D : New.Data P) (iso : ℂ ≃+* PadicAlgCl P.d),
      letI : New.PadicPlace P.d := ⟨New.complexToCp iso⟩
      ∃ (G_c : MvPowerSeries D.Φ (New.valRingCp P.d)) (a : D.Φ → ℂ_[P.d]),
        (∀ τ : D.Φ, ‖a τ‖ = (P.d : ℝ) ^
          (-(1 / ((P.d : ℝ) - 1) - (ERH.AuxPrimeMarked.numer P D.towerExp τ : ℝ) /
            ERH.AuxPrimeMarked.denom P D.towerExp))) ∧
        ∀ l₂ : D.Φ →₀ ℕ,
          MvPowerSeries.coeff l₂ (integralCoordPullback (D := D) (p := P.d) (TM P D.towerExp) G_c) =
            (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[P.d]))
    (h_bad_q0 : ∀ (P : New.Parameters k) (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ ι : New.PrimePadicIso,
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∈ P.q₀.primeFactors → (ι.prime : ℕ) ≠ P.d →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        ∃ (G_c : MvPowerSeries D.Φ (New.valRingCp ι.prime))
          (w : D.Φ → ℕ → ℝ) (pr : ℕ → D.Φ → D.Φ) (a : D.Φ → ℂ_[ι.prime]),
          (∀ τ, w τ 0 = 0) ∧ (∀ τ n, 0 ≤ w τ n) ∧ (∀ τ n, w τ n ≤ 1) ∧
          (∀ τ ∈ D.bPlaces, ∀ n, w τ n ≠ 0 → pr n τ ∉ D.bPlaces) ∧
          (∀ τ : D.Φ, ‖a τ‖ = ((ι.prime : ℕ) : ℝ) ^ (-∑' n : ℕ, w τ n * (((ι.prime : ℕ) : ℝ)⁻¹) ^ n)) ∧
          (∀ l₂ : D.Φ →₀ ℕ,
            MvPowerSeries.coeff l₂ (integralCoordPullback (D := D) (TM P D.towerExp) G_c) =
              (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[ι.prime])) ∧
          (∑ τ : D.Φ, ∑' n : ℕ, w τ n *
            ((D.weight τ : ℝ) / ((ι.prime : ℕ) : ℝ) ^ n - (D.weight (pr n τ) : ℝ))⁺) ≤
            D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)))
    (h_good_char : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ 2 * D.natB →
      ∃ (G_c : MvPowerSeries D.Φ (New.valRingCp p)) (a : D.Φ → ℂ_[p]),
        (∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^
          (-(1 / ((p : ℝ) - 1) -
            (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm τ)))) ∧
        ∀ l₂ : D.Φ →₀ ℕ,
          MvPowerSeries.coeff l₂ (integralCoordPullback (D := D) (TM P D.towerExp) G_c) =
            (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]))
    (h_small_dlog : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (TM P D.towerExp).U.map (New.ιₚ.comp (TM P D.towerExp).K.val.toRingHom) =
          MvPowerSeries.pderiv j ((TM P D.towerExp).U.map (New.ιₚ.comp (TM P D.towerExp).K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_dlog : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (TM P D.towerExp).U.map (New.ιₚ.comp (TM P D.towerExp).K.val.toRingHom) =
          MvPowerSeries.pderiv j ((TM P D.towerExp).U.map (New.ιₚ.comp (TM P D.towerExp).K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        ∀ τ ∈ D.bPlaces,
          IsLeastDegUnitModMax (N (P.partner D.towerExp p 1 τ)) (Finsupp.single τ p)) :
    ERH.LowerWitness (fun P : New.Parameters k ↦ ERH.ThetaModel.sourceProfile (TM P)) :=
  ERH.lowerWitness_of_fiveRegime_thetaModel k TM h_vac_unit
    (fun P s ↦ isPrimitiveSection_of_v_eq_one (hv P s))
    (fun P ↦ fixedMarginalFiniteJetImage_of_offLevel
      (fixedMarginalFiniteJetImageOffLevel_of_markedStage_localCharts_of_globalProjectivePower
        (TM P) (hv P) (F P) (hKF P) (G P) (hvac P) (hN₀ P) (localCharts P)))
    (fun P ↦ allDataH1LocalFormalModuleBound_of_markedStage_localCharts
      (TM P) (hv P) (F P) (hKF P) (G P) (localCharts P)
      (hU0_all P) (hX_all P) (h_bad_d P) (h_bad_q0 P)
      (h_good_char P) (h_small_dlog P) (h_large_dlog P))

end MarkedStageCubical

/-! ## §4. Direct `EF-PLAN-002 M1` (`ERH.JointStageRealization`) All-Prime Cubical Frame & CM Endomorphisms -/

section JointStageRealizationLowerWitness

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable {P : New.Parameters k}

/-- Core ALL-PRIME (including `p = 2`, `p = P.d`, wild ramified!) cubical-frame + all integral
`𝓞 (P.E s)`-endomorphisms constructor from ANY global étale origin chart `(i₀, V₀, z₀)` on ANY
`MarkedPrincipalCMStage P D.towerExp F` (NO `IsAffineOpen V₀` needed — shrinks locally at `0` via
`exists_isAffineOpen_isEtaleChart_le`!). -/
private theorem hasCubicalFrameAt_and_endomorphisms_of_markedStage_globalEtaleChart
    {s : ℕ} {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F)
    (M : ERH.ThetaModel P s) (hU₀ : constantCoeff M.U = 1)
    (i₀ : G.principal.chart) (V₀ : G.principal.group.left.Opens)
    (hV₀_le : V₀ ≤ G.principal.line.opens i₀)
    (z₀ : (P.Φ s) → Γ(G.principal.group.left, V₀))
    (hz₀ : IsEtaleChart G.principal.group.hom V₀ z₀)
    (h0_V₀ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 F)))) ⟶ G.principal.group).left V₀)
    (hU_reads : ∀ v : (P.Φ s) → ℂ,
      rename (fun _ : (P.Φ s) ↦ ()) (rescale v (M.U.map M.K.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦
          G.chart.basis (fun y ↦ M.s_upper y.1 * (c * v y.1)) i₀ / G.chart.basis 0 i₀))
    (hX_reads : ∀ (j : (P.Φ s)) (v : (P.Φ s) → ℂ),
      rename (fun _ : (P.Φ s) ↦ ()) (rescale v ((M.X j).map M.K.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (z₀ j) _ (G.chart.point (fun y ↦ M.s_upper y.1 * (c * v y.1))) -
          PointFn.ofSection (z₀ j) _ (G.chart.point 0)))
    (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p] :
    Cubical.CubicalFrame (New.valRingCp p)
      (C (constantCoeff (M.U.map (New.ιₚ.comp M.K.val.toRingHom)))⁻¹ *
        M.U.map (New.ιₚ.comp M.K.val.toRingHom))
      (fun i ↦ (M.X i).map (New.ιₚ.comp M.K.val.toRingHom)) ∧
    ∀ a : 𝓞 (P.E s),
      ∃ Sa : (P.Φ s) → MvPowerSeries (P.Φ s) (New.valRingCp p),
        (∀ τ, constantCoeff (Sa τ) = 0) ∧
        ∀ τ, ((Sa τ).map (New.valRingCp p).subtype).subst
            (fun σ ↦ (M.X σ).map (New.ιₚ.comp M.K.val.toRingHom)) =
          rescale (fun σ ↦ New.ιₚ (New.Φ σ (a : P.E s)))
            ((M.X τ).map (New.ιₚ.comp M.K.val.toRingHom)) := by
  let D₀ := G.principal
  let par := G.parallelogram
  let powers := G.hasMarkedThetaPowers P s
  let host := D₀.model par
  let _ : ModuleObj ℤ D₀.group := New.instModuleObjInt
  let A := (Over.pullback (integralBase F.val.toRingHom p)).obj D₀.group
  let U := ERH.ThetaModel.principalCartierUniformisation D₀ G.uniformisation p
  let β := New.Parameters.embValRingToValRingCp (p := p)
  have hβ := New.Parameters.embValRingToValRingCp_spec (p := p)
  let X₁ : (P.Φ s) → MvPowerSeries (P.Φ s) ℂ_[p] := fun τ ↦ (M.X τ).map (New.ιₚ.comp M.K.val.toRingHom)
  let U₁ : MvPowerSeries (P.Φ s) ℂ_[p] := M.U.map (New.ιₚ.comp M.K.val.toRingHom)
  -- Step 1: Pull back `(V₀, z₀)` along `π_counit : A ⟶ D₀.group`, then shrink locally around `0` to an affine open `V`.
  let π_counit := (Over.mapPullbackAdj (integralBase F.val.toRingHom p)).counit.app D₀.group
  let π_int : A.left ⟶ D₀.group.left := π_counit.left
  let V₁ : A.left.Opens := π_int ⁻¹ᵁ V₀
  let z₁ : (P.Φ s) → Γ(A.left, V₁) := pullChart π_counit z₀
  have hH_c := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase F.val.toRingHom) (A := D₀.group)
  have hH_i := Variety.isGroupBaseChange_counit (O := ℤ) (integralBase F.val.toRingHom p) (A := D₀.group)
  have hz₁ : IsEtaleChart A.hom V₁ z₁ := hz₀.baseChange hH_i
  have hzero_pi :
      (0 : 𝟙_ (Over (Spec (CommRingCat.of ↥(embValRing (p := p))))) ⟶ A).left ≫ π_int =
        integralBase F.val.toRingHom p ≫
          (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 F)))) ⟶ D₀.group).left := by
    have h := hH_i.pullSection_comp (0 : 𝟙_ _ ⟶ D₀.group)
    rw [map_zero] at h
    exact h
  have h₀_V₁ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of ↥(embValRing (p := p))))) ⟶ A).left V₁ :=
    landsIn_preimage.mpr (hzero_pi ▸ h0_V₀.comp _)
  obtain ⟨V, hV_le₁, hV, h₀_V, hz⟩ := exists_isAffineOpen_isEtaleChart_le hz₁ h₀_V₁
  let z : (P.Φ s) → Γ(A.left, V) := fun τ ↦ A.left.presheaf.map (homOfLE hV_le₁).op (z₁ τ)
  have hi₀_int : LandsIn (integralZero (A := A) β ≫ π_int) (host.line.opens i₀) :=
    (landsIn_preimage.mp ((h₀_V₁).comp _)).mono hV₀_le
  -- Step 2: Construct the complex Taylor point `x` at `M.s_upper` and prove `chartParam z β x = X₁`.
  let lin_s : ((P.Φ s) → ℂ) →L[ℂ] ((P.Φ s) → ℂ) :=
    ContinuousLinearMap.pi fun τ ↦ M.s_upper τ • ContinuousLinearMap.proj (R := ℂ) τ
  have hhol_x : HolomorphicAt (fun w : (P.Φ s) → ℂ ↦ atGeneric U.expMap (M.s_upper * w)) 0 := by
    have hfun : (fun w : (P.Φ s) → ℂ ↦ atGeneric U.expMap (M.s_upper * w)) =
        fun w ↦ atGeneric U.expMap (lin_s w) := funext fun _ ↦ rfl
    rw [hfun]
    have h0 : lin_s 0 = 0 := map_zero lin_s
    have hU0 : HolomorphicAt (fun w ↦ atGeneric U.expMap w) (lin_s 0) := by
      rw [h0]; exact U.holomorphicAt 0
    exact hU0.comp (lin_s.analyticAt 0)
  obtain ⟨x, hx⟩ := exists_isTaylorPoint (fun w : (P.Φ s) → ℂ ↦ atGeneric U.expMap (M.s_upper * w)) hhol_x
  let c₀ (τ : (P.Φ s)) : embValRing (p := p) :=
    PointFn.ofSection (z τ) (CommRingCat.of ↥(embValRing (p := p)))
      (0 : 𝟙_ (Over (Spec (CommRingCat.of ↥(embValRing (p := p))))) ⟶ A).left
  have hle_top : V ≤ A.hom ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
  let s_const (τ : (P.Φ s)) : Γ(A.left, V) :=
    A.hom.appLE ⊤ V hle_top
      ((Scheme.ΓSpecIso (CommRingCat.of ↥(embValRing (p := p)))).inv (c₀ τ))
  let z_c (τ : (P.Φ s)) : Γ(A.left, V) := z τ - s_const τ
  let gX (τ : (P.Φ s)) : PointFn A.left := PointFn.ofSection (z_c τ)
  have hgX_reg (τ : (P.Φ s)) : (gX τ).IsRegularOn V := PointFn.isRegularOn_ofSection (z_c τ)
  have hofSec_sub {R' : CommRingCat} (s₁ s₂ : Γ(A.left, V)) {q : Spec R' ⟶ A.left} (hq : LandsIn q V) :
      PointFn.ofSection (s₁ - s₂) R' q = PointFn.ofSection s₁ R' q - PointFn.ofSection s₂ R' q := by
    have _ := hq; simp [PointFn.ofSection]
  obtain ⟨j_fc, _, hj_fc⟩ := IsGroupBaseChange.exists_factorThrough hH_i hH_c
    ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := p)) ≫
      integralBase F.val.toRingHom p = complexBase F.val.toRingHom)
  let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := F.val.toRingHom)
    (M := host) G.uniformisation G.lattice D₀.isSection (powers.signedDivisor G.lattice par)
  have hchart_eq : C_sc = G.chart := G.chart_eq_signedCharts_of_hasMarkedThetaPowers P s
  have hpt_eq (w : (P.Φ s) → ℂ) : atGeneric U.expMap w ≫ π_int = C_sc.point (fun y ↦ w y.1) := by
    rw [ERH.ThetaModel.principalCartierUniformisation_generic D₀ G.uniformisation hj_fc, Category.assoc]
    change (G.uniformisation.expMap fun i ↦ w i.1).left ≫
      (j_fc.left ≫ ((Over.mapPullbackAdj (integralBase F.val.toRingHom p)).counit.app D₀.group).left) = _
    rw [hj_fc]; rfl
  have h0V_at0 : LandsIn (atGeneric U.expMap 0) V := by
    rw [atGeneric_expMap_zero]; exact h₀_V.comp _
  have hconst_eval (τ : (P.Φ s)) {R' : CommRingCat} (q : Spec R' ⟶ A.left) (hq : LandsIn q V)
      (φ : embValRing (p := p) →+* R') (hφ : q ≫ A.hom = Spec.map (CommRingCat.ofHom φ)) :
      PointFn.ofSection (s_const τ) R' q = φ (c₀ τ) := by
    dsimp only [s_const]
    have h1 := PointFn.ofSection_appLE A.hom hle_top
      ((Scheme.ΓSpecIso (CommRingCat.of ↥(embValRing (p := p)))).inv (c₀ τ)) hq
    rw [h1, hφ]
    simp only [PointFn.ofSection, landsIn_top, ↓reduceDIte]
    exact congrArg (fun f : CommRingCat.of ↥(embValRing (p := p)) ⟶ R' ↦ f (c₀ τ))
      (by simp :
        (Scheme.ΓSpecIso (CommRingCat.of ↥(embValRing (p := p)))).inv ≫
          (Spec.map (CommRingCat.ofHom φ)).appTop ≫ (Scheme.ΓSpecIso R').hom = CommRingCat.ofHom φ)
  have hz_eval (τ : (P.Φ s)) (w : (P.Φ s) → ℂ) (hw : LandsIn (atGeneric U.expMap w) V) :
      PointFn.ofSection (z τ) (CommRingCat.of ℂ) (atGeneric U.expMap w) =
        PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ) (C_sc.point (fun y ↦ w y.1)) := by
    dsimp only [z]
    rw [PointFn.ofSection_map (s := z₁ τ) (homOfLE hV_le₁).op hw]
    dsimp only [z₁]
    rw [ofSection_pull (p := π_counit) (z₀ τ) _ (atGeneric U.expMap w), hpt_eq w]
  have hsec_at0 (τ : (P.Φ s)) :
      algebraMap (embValRing (p := p)) ℂ (c₀ τ) =
        PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ) (C_sc.point 0) := by
    have h1 := PointFn.isRegularOn_ofSection (z τ)
      (CommRingCat.ofHom (algebraMap (embValRing (p := p)) ℂ))
      (0 : 𝟙_ (Over (Spec (CommRingCat.of ↥(embValRing (p := p))))) ⟶ A).left h₀_V
    have h0_eq : Spec.map (CommRingCat.ofHom (algebraMap (embValRing (p := p)) ℂ)) ≫
        (0 : 𝟙_ (Over (Spec (CommRingCat.of ↥(embValRing (p := p))))) ⟶ A).left =
        atGeneric U.expMap 0 := (atGeneric_expMap_zero U).symm
    rw [h0_eq] at h1
    rw [show algebraMap (embValRing (p := p)) ℂ (c₀ τ) =
        PointFn.ofSection (z τ) (CommRingCat.of ℂ) (atGeneric U.expMap 0) from h1.symm,
      hz_eval τ 0 h0V_at0]
    rfl
  have hgX_eval (τ : (P.Φ s)) (w : (P.Φ s) → ℂ) (hw : LandsIn (atGeneric U.expMap w) V) :
      gX τ (CommRingCat.of ℂ) (atGeneric U.expMap w) =
        PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ) (C_sc.point (fun y ↦ w y.1)) -
          PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ) (C_sc.point 0) := by
    change PointFn.ofSection (z τ - s_const τ) (CommRingCat.of ℂ) (atGeneric U.expMap w) = _
    rw [hofSec_sub (z τ) (s_const τ) hw]
    have hbase_w : atGeneric U.expMap w ≫ A.hom =
        Spec.map (CommRingCat.ofHom (algebraMap (embValRing (p := p)) ℂ)) :=
      Over.w (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫ U.expMap w)
    rw [hz_eval τ w hw, hconst_eval τ (atGeneric U.expMap w) hw (algebraMap (embValRing (p := p)) ℂ) hbase_w, hsec_at0]
  have h0V' : LandsIn (atGeneric U.expMap (M.s_upper * 0)) V := by rw [mul_zero]; exact h0V_at0
  have hgX_eq (τ : (P.Φ s)) : (M.X τ).map M.K.val.toRingHom = gX τ _ x := by
    apply mvPowerSeries_eq_of_forall_line
    intro v
    change alongLine v ((M.X τ).map M.K.val.toRingHom) = alongLine v (gX τ _ x)
    have hX_line : alongLine v ((M.X τ).map M.K.val.toRingHom) =
        New.taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ)
              (C_sc.point (fun y ↦ c * (M.s_upper y.1 * v y.1))) -
            PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ) (C_sc.point 0)) := by
      rw [hchart_eq]; simpa [alongLine, mul_left_comm] using hX_reads τ v
    rw [hX_line, (hx h0V').2 (gX τ) (hgX_reg τ) v]
    apply taylorAtZero_eq_of_germ
    have hnear := (hhol_x (hgX_reg τ) h0V').1
    have hcont : Continuous (fun c : ℂ ↦ c • v) := continuous_id.smul continuous_const
    have ht : Filter.Tendsto (fun c : ℂ ↦ c • v) (𝓝 0) (𝓝 0) := by simpa using hcont.tendsto 0
    filter_upwards [ht.eventually hnear] with c hc
    rw [hgX_eval τ _ hc]
    congr 1
    exact congrArg (PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ))
      (congrArg C_sc.point (funext fun ⟨y, ⟨⟩⟩ ↦ by simp [mul_left_comm]))
  have hx_hom : x ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := (P.Φ s)) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ)) := by
    have hx_comp := hx.comp_hom A.hom
    have hconst (w : (P.Φ s) → ℂ) :
        atGeneric U.expMap (M.s_upper * w) ≫ A.hom = ValuativeArc.genericPt (O := embValRing (p := p)) :=
      Over.w (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫ U.expMap (M.s_upper * w))
    have htriv : IsTaylorPoint (fun w : (P.Φ s) → ℂ ↦ atGeneric U.expMap (M.s_upper * w) ≫ A.hom)
        (specMap ((MvPowerSeries.C (σ := (P.Φ s)) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ))) := by
      intro U' hU'
      refine ⟨?_, fun g hg v ↦ ?_⟩
      · apply New.MarkedFrame.landsIn_of_constantCoeff
        have hc : specMap (MvPowerSeries.constantCoeff (σ := (P.Φ s)) (R := ℂ)) ≫
            specMap ((MvPowerSeries.C (σ := (P.Φ s)) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ)) =
            ValuativeArc.genericPt (O := embValRing (p := p)) := by
          change Spec.map _ ≫ Spec.map _ = Spec.map _
          rw [← Spec.map_comp]
          exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp))
        rw [hc]; exact (hconst 0) ▸ hU'
      · have h1 := hg (CommRingCat.ofHom (MvPowerSeries.C (σ := (P.Φ s)) (R := ℂ)))
          (ValuativeArc.genericPt (O := embValRing (p := p))) ((hconst 0) ▸ hU')
        have heq_m : specMap ((MvPowerSeries.C (σ := (P.Φ s)) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ)) =
            specMap (MvPowerSeries.C (σ := (P.Φ s)) (R := ℂ)) ≫ ValuativeArc.genericPt (O := embValRing (p := p)) := by
          change Spec.map _ = Spec.map _ ≫ Spec.map _; rw [← Spec.map_comp]; rfl
        rw [heq_m, h1]
        simp_rw [hconst]
        change alongLine v (MvPowerSeries.C _) = New.taylorAtZero (fun _ ↦ _)
        rw [New.taylorAtZero_const]
        simp [alongLine, rescale_eq_subst, subst_C]
        rfl
    exact hx_comp.unique htriv
  have hchart_eq_X (τ : (P.Φ s)) : chartParam z β x τ = X₁ τ := by
    have hxV : LandsIn x V := (hx h0V').1
    have hgX_x : gX τ _ x = PointFn.ofSection (z τ) _ x -
        MvPowerSeries.C (algebraMap (embValRing (p := p)) ℂ (c₀ τ)) := by
      change PointFn.ofSection (z τ - s_const τ) _ x = _
      rw [hofSec_sub (z τ) (s_const τ) hxV,
        hconst_eval τ x hxV ((MvPowerSeries.C (σ := (P.Φ s)) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ)) hx_hom]
      rfl
    have hc_beta : PointFn.ofSection (z τ) _ (integralZero (A := A) β) = β (c₀ τ) :=
      PointFn.isRegularOn_ofSection (z τ) (CommRingCat.ofHom β) _ h₀_V
    change (PointFn.ofSection (z τ) _ x).map New.ιₚ - C (PointFn.ofSection (z τ) _ (integralZero (A := A) β) : ℂ_[p]) = _
    rw [hc_beta, hβ (c₀ τ)]
    dsimp only [X₁]
    rw [← MvPowerSeries.map_map, hgX_eq τ, hgX_x, map_sub, map_C]
  -- Step 3: Formal inverse `Z_X` of `X₁ = chartParam z β x` over `ℂ_[p]` (ZERO `hX_int`/`hX_det`!).
  have hX₁_0 (τ : (P.Φ s)) : constantCoeff (X₁ τ) = 0 := by simp [X₁,M.hX₀]
  have hX₁_det : IsUnit (jacobianMatrix X₁).det := by
    have hmat : jacobianMatrix X₁ =
        (New.ιₚ.comp M.K.val.toRingHom).mapMatrix
          (Matrix.of fun τ τ' : (P.Φ s) ↦ coeff (Finsupp.single τ' 1) (M.X τ)) := by
      ext i j
      exact MvPowerSeries.coeff_map (New.ιₚ.comp M.K.val.toRingHom) (Finsupp.single j 1) (M.X i)
    rw [hmat, ← RingHom.map_det]
    exact M.hX_lin.map _
  obtain ⟨Z_X, hZ_X0, hXZ_X, hZ_XX⟩ := exists_formalInverse_of_isUnit_det_jacobian hX₁_0 hX₁_det
  have hT₀Z₀ (τ : (P.Φ s)) : (chartParam z β x τ).subst Z_X = MvPowerSeries.X τ := by
    rw [hchart_eq_X τ]; exact hXZ_X τ
  have hZ₀T₀ (τ : (P.Φ s)) : (Z_X τ).subst (chartParam z β x) = MvPowerSeries.X τ := by
    rw [show chartParam z β x = X₁ from funext hchart_eq_X]; exact hZ_XX τ
  -- Step 4: Integral addition law on `Z_X`, formal-point pullback `hread`, and all `𝓞 (P.E s)`-endomorphisms!
  have hadd_X : ERH.CubicalMultiplication.HasIntegralAddition (p := p) Z_X :=
    hasIntegralAddition_of_etaleChart_anyTangent G M.s_upper hV hz h₀_V x hx Z_X hZ_X0 hT₀Z₀ hZ₀T₀
  have base0 : integralZero (A := A) β ≫ A.hom = Spec.map (CommRingCat.ofHom β) := by
    rw [integralZero, Category.assoc, Over.w]; exact Category.comp_id _
  obtain ⟨J_pt, ⟨hJb, hJV, hJz, hJ₀⟩, -⟩ := existsUnique_formalPoint (ι := (P.Φ s)) hV hz base0 (h₀_V.comp _)
  obtain ⟨_, hcmp⟩ := exists_compare_chartParam (U := U) (t := M.s_upper) hV hz h₀_V hβ hx hJb hJV hJz hJ₀
  have hT₀_zero (τ : (P.Φ s)) : constantCoeff (chartParam z β x τ) = 0 := by
    rw [hchart_eq_X τ]; exact hX₁_0 τ
  have hread (W : A.left.Opens) (hW : LandsIn (integralZero (A := A) β) W)
      (g : PointFn A.left) (hg : g.IsRegularOn W) :
      ∃ h : MvPowerSeries (P.Φ s) (New.valRingCp p),
        ((g _ x).map New.ιₚ).subst Z_X = New.seriesToCp h ∧
        constantCoeff h = g _ (integralZero (A := A) β) := by
    have hJW : LandsIn J_pt W := landsIn_of_constantCoeff (hJ₀.symm ▸ hW)
    have hxW : LandsIn x W := by
      have hspec : specMap (New.ιₚ (p := p)) ≫ atGeneric U.expMap 0 =
          specMap (New.valRingCp p).subtype ≫ integralZero (A := A) β :=
        specMap_comp_atGeneric_zero U hβ
      have hcp : LandsIn (specMap (New.ιₚ (p := p)) ≫ atGeneric U.expMap 0) W := hspec ▸ hW.comp _
      have h0W : LandsIn ((fun w : (P.Φ s) → ℂ ↦ atGeneric U.expMap (M.s_upper * w)) 0) W := by
        have hz0 : (fun w : (P.Φ s) → ℂ ↦ atGeneric U.expMap (M.s_upper * w)) 0 = atGeneric U.expMap 0 := by simp
        rw [hz0]
        rw [landsIn_iff_mem] at hcp ⊢
        have hpt : (specMap (New.ιₚ (p := p))) (IsLocalRing.closedPoint ℂ_[p]) = IsLocalRing.closedPoint ℂ :=
          Subsingleton.elim _ _
        change (atGeneric U.expMap 0) ((specMap (New.ιₚ (p := p))) (IsLocalRing.closedPoint ℂ_[p])) ∈ W at hcp
        rwa [hpt] at hcp
      exact (hx h0W).1
    refine ⟨g _ J_pt, ?_, ?_⟩
    · have h1 := hg (CommRingCat.ofHom (MvPowerSeries.map (New.ιₚ (p := p)))) x hxW
      have h2 : g _ (specMap (coordinatePullback (chartParam z β x) hT₀_zero) ≫ J_pt) =
          (New.seriesToCp (g _ J_pt)).subst (chartParam z β x) :=
        (hg (CommRingCat.ofHom (coordinatePullback (chartParam z β x) hT₀_zero)) J_pt hJW).trans
          (substAlgHom_apply (hasSubst_of_constantCoeff_zero hT₀_zero) _)
      have h3 : (g _ x).map New.ιₚ = (New.seriesToCp (g _ J_pt)).subst (chartParam z β x) := by
        calc (g _ x).map New.ιₚ
            = g _ (specMap (MvPowerSeries.map (New.ιₚ (p := p))) ≫ x) := h1.symm
          _ = g _ (specMap (coordinatePullback (chartParam z β x) hT₀_zero) ≫ J_pt) := congrArg (g _) hcmp
          _ = (New.seriesToCp (g _ J_pt)).subst (chartParam z β x) := h2
      rw [h3, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT₀_zero)
        (hasSubst_of_constantCoeff_zero hZ_X0),
        show (fun τ ↦ (chartParam z β x τ).subst Z_X) = MvPowerSeries.X from funext hT₀Z₀,
        MvPowerSeries.subst_self, id_eq]
    · have h1 := hg (CommRingCat.ofHom (constantCoeff (σ := (P.Φ s)) (R := New.valRingCp p))) J_pt hJW
      exact h1.symm.trans (congrArg (g _) hJ₀)
  have hend_X (a : 𝓞 (P.E s)) :
      ∃ Sa : (P.Φ s) → MvPowerSeries (P.Φ s) (New.valRingCp p),
        (∀ τ, constantCoeff (Sa τ) = 0) ∧
        ∀ τ, ((Sa τ).map (New.valRingCp p).subtype).subst X₁ =
          rescale (fun σ ↦ New.ιₚ (New.Φ σ (a : P.E s))) (X₁ τ) := by
    let _ : ModuleObj (𝓞 (P.E s)) D₀.group := G.action
    let _ : ModuleObj (𝓞 (P.E s)) A := New.instModuleObjObjOverSchemePullback
      (R := 𝓞 (P.E s)) (A := D₀.group) (integralBase F.val.toRingHom p)
    have H_cpx := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (complexBase F.val.toRingHom) (A := D₀.group)
    obtain ⟨j, hj, hproj⟩ := IsGroupBaseChange.exists_factorThrough
      (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (integralBase F.val.toRingHom p) (A := D₀.group)) H_cpx
      ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := p)) ≫
        integralBase F.val.toRingHom p = complexBase F.val.toRingHom)
    have cm (v : (P.Φ s) × Unit → ℂ) :
        G.uniformisation.expMap (fun i ↦ New.Φ i.1 (a : P.E s) * v i) = a • G.uniformisation.expMap v := by
      apply H_cpx.pointEquiv.injective
      apply (cancel_epi (complexBaseIso F.val.toRingHom).hom).mp
      rw [map_smul, ModuleObj.comp_smul]
      exact G.cm_marked a v
    have hact (v : (P.Φ s) → ℂ) :
        atGeneric U.expMap (M.s_upper * ((fun i ↦ New.Φ i (a : P.E s)) * v)) =
          atGeneric U.expMap (M.s_upper * v) ≫ (a • 𝟙 A).left := by
      rw [ERH.ThetaModel.principalCartierUniformisation_generic D₀ G.uniformisation hproj,
        ERH.ThetaModel.principalCartierUniformisation_generic D₀ G.uniformisation hproj]
      have hcoords : (fun i : (P.Φ s) × Unit ↦ (M.s_upper * ((fun i ↦ New.Φ i (a : P.E s)) * v)) i.1) =
          fun i ↦ New.Φ i.1 (a : P.E s) * (M.s_upper * v) i.1 := by
        ext i; simp [mul_left_comm]
      rw [hcoords, cm]
      simpa only [IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left, Category.assoc] using
        congrArg CommaMorphism.left ((hj.pointEquiv.map_smul a (G.uniformisation.expMap (fun i ↦ (M.s_upper * v) i.1))).trans
          (by rw [ModuleObj.comp_smul, Category.comp_id] : a • hj.pointEquiv (G.uniformisation.expMap (fun i ↦ (M.s_upper * v) i.1)) =
            hj.pointEquiv (G.uniformisation.expMap (fun i ↦ (M.s_upper * v) i.1)) ≫ (a • 𝟙 A)))
    have hend₀ (τ : (P.Φ s)) :
        ∃ G₀ : MvPowerSeries (P.Φ s) (New.valRingCp p),
          rescale (fun σ ↦ New.ιₚ (New.Φ σ (a : P.E s))) (X₁ τ) =
            ((G₀).map (New.valRingCp p).subtype).subst X₁ := by
      have h := ERH.CMCartierParameters.chartParam_rescale_of_endomorphism U M.s_upper β hV hz h₀_V hβ hx
        hJb hJV hJz hJ₀ (a • 𝟙 A).left _ (by
          rw [integralZero, Category.assoc, ← Over.comp_left, ModuleObj.comp_smul, Category.comp_id, smul_zero])
        hact τ
      exact ⟨_, by
        rw [show X₁ = chartParam z β x from funext fun σ ↦ (hchart_eq_X σ).symm]
        exact h⟩
    choose Sa hSa using hend₀
    refine ⟨Sa, fun τ ↦ ?_, fun τ ↦ (hSa τ).symm⟩
    apply Subtype.ext
    change constantCoeff ((Sa τ).map (New.valRingCp p).subtype) = 0
    have h1 := congrArg constantCoeff (hSa τ)
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
      coeff_zero_eq_constantCoeff_apply, hX₁_0 τ] at h1
    have h2 : constantCoeff (((Sa τ).map (New.valRingCp p).subtype).subst X₁) =
        constantCoeff ((Sa τ).map (New.valRingCp p).subtype) := by
      have hs := hasSubst_of_constantCoeff_zero hX₁_0
      have h0 := constantCoeff_subst_eq_zero hs hX₁_0 (by
        rw [map_sub, constantCoeff_C, sub_self] :
          constantCoeff (((Sa τ).map (New.valRingCp p).subtype) -
            C (constantCoeff ((Sa τ).map (New.valRingCp p).subtype))) = 0)
      rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom hs, subst_C,
        map_sub, constantCoeff_C, sub_eq_zero] at h0
      exact h0
    exact h2.symm.trans h1.symm
  -- Step 5: Unsquared ALL-PRIME (incl. `p = 2`!) `HasIntegralCube` & integral symmetry directly on `U₁`!
  obtain ⟨hi₀, q, t₃, hq, hqj, ht₃, hmatch⟩ :=
    ERH.ThetaModel.exists_matchedTriplePoint_of_etaleChart G par powers M.s_upper
      hV hz h₀_V x hx i₀ hi₀_int
  let uC : (MvPowerSeries (P.Φ s) ℂ)ˣ :=
    (MvPowerSeries.isUnit_iff_constantCoeff.2 (by
      rw [constantCoeff_map, hU₀, map_one]; exact isUnit_one) :
      IsUnit (M.U.map M.K.val.toRingHom)).unit
  have huC_val : uC.val = M.U.map M.K.val.toRingHom := IsUnit.unit_spec _
  let u : (MvPowerSeries (P.Φ s) ℂ_[p])ˣ := Units.map (MvPowerSeries.map New.ιₚ).toMonoidHom uC
  have hu_val : u.val = U₁ := by
    change uC.val.map New.ιₚ = M.U.map (New.ιₚ.comp M.K.val.toRingHom)
    rw [huC_val, MvPowerSeries.map_map]
  have hu_norm : u.val = C (constantCoeff U₁)⁻¹ * U₁ := by
    rw [hu_val, show constantCoeff U₁ = 1 by rw [MvPowerSeries.constantCoeff_map, hU₀, map_one],
      inv_one, map_one, one_mul]
  let A_lin : ((P.Φ s) → ℂ) →ₗ[ℂ] (InfinitePlace (P.E s) × Unit → ℂ) :=
    { toFun := fun v j ↦ M.s_upper j.1 * v j.1
      map_add' := fun v w ↦ by ext j; simp [mul_add]
      map_smul' := fun c v ↦ by ext j; simp [mul_left_comm] }
  have hU_line : ∀ v, alongLine v uC.val =
      New.taylorAtZero (fun c : ℂ ↦ C_sc.basis (c • A_lin v) i₀ /
        C_sc.basis 0 i₀) := fun v ↦ by
    rw [huC_val, hchart_eq]
    have hsm : ∀ c : ℂ, c • A_lin v = fun y : (P.Φ s) × Unit ↦ M.s_upper y.1 * (c * v y.1) := fun c ↦ by
      ext y; simp [A_lin, mul_left_comm]
    simp_rw [hsm]
    exact hU_reads v
  have hcube_int : host.line.picClass.CubeLaw :=
    D₀.integralCubeLaw_of_markedThetaPowers P s G.uniformisation G.lattice powers
  have hcube_X : ERH.CubicalMultiplication.HasIntegralCube Z_X hZ_X0 u :=
    hasIntegralCube_of_cubeLaw_markedPoints C_sc Z_X hZ_X0 hcube_int i₀ hi₀ A_lin uC
      hU_line q hq hqj t₃ ht₃ (hmatch Z_X hZ_X0 hT₀Z₀)
  obtain ⟨hu₀, ⟨h_sym, hh_sym0, hh_sym⟩, -⟩ :=
    ERH.ThetaModel.exists_sym_and_rosati_of_markedStage G par powers M.s_upper x hx
      i₀ hi₀_int uC hU_line Z_X hZ_X0 hread
  have hsym_X :
      (ERH.CubicalMultiplication.scalarFrame Z_X hZ_X0 u (-1) /
          ERH.CubicalMultiplication.multipleFrame Z_X hZ_X0 u 1).val ∈
        (New.seriesToCp (p := p) (σ := (P.Φ s))).range :=
    integral_symm_of_expSubst_log hZ_X0 hu₀ hh_sym0 (by
      have h1 : (fun τ : (P.Φ s) ↦ (New.ιₚ (New.Φ τ ((1 : 𝓞 (P.E s)) : P.E s)) : ℂ_[p])) = 1 := by
        ext τ; simp
      have hneg : (fun τ : (P.Φ s) ↦ (New.ιₚ (New.Φ τ ((-1 : 𝓞 (P.E s)) : P.E s)) : ℂ_[p])) =
          fun _ ↦ (-1 : ℂ_[p]) := by
        ext τ; simp
      have hL1 : rescale (1 : (P.Φ s) → ℂ_[p]) (New.mvLogOf u.val) = New.mvLogOf u.val := by
        ext a; rw [coeff_rescale]; simp
      dsimp only at hh_sym
      change (New.expSubst (rescale (fun τ : (P.Φ s) ↦ (New.ιₚ (New.Φ τ ((1 : 𝓞 (P.E s)) : P.E s)) : ℂ_[p]))
          (New.mvLogOf u.val) -
        rescale (fun τ : (P.Φ s) ↦ (New.ιₚ (New.Φ τ ((-1 : 𝓞 (P.E s)) : P.E s)) : ℂ_[p]))
          (New.mvLogOf u.val))).subst Z_X = New.seriesToCp h_sym at hh_sym
      rw [h1, hneg, hL1] at hh_sym
      exact hh_sym)
  refine ⟨?_, hend_X⟩
  change Cubical.CubicalFrame _ (C (constantCoeff U₁)⁻¹ * U₁) X₁
  rw [← hu_norm]
  exact ERH.CubicalMultiplication.cubicalFrame_of_chart Z_X X₁ hZ_X0 hX₁_0 hZ_XX hXZ_X u hu₀
    hadd_X hcube_X hsym_X

/-- Every joint stage has a cubical frame in the actual model coordinates at every finite
place. This includes stages used before choosing an admissible window. -/
theorem cubicalFrame_of_jointStage {s : ℕ} (J : ERH.JointStageRealization P s)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    let M := J.model
    Cubical.CubicalFrame (New.valRingCp p)
      (C (constantCoeff (M.U.map (New.ιₚ.comp M.K.val.toRingHom)))⁻¹ *
        M.U.map (New.ιₚ.comp M.K.val.toRingHom))
      (fun i ↦ (M.X i).map (New.ιₚ.comp M.K.val.toRingHom)) :=
  (hasCubicalFrameAt_and_endomorphisms_of_markedStage_globalEtaleChart
    J.chartStage J.model (JointStageRealization.constantCoeff_U_eq_one J)
    J.originChartIdx J.originOpen J.originOpen_le_line J.originCoords J.originCoords_isEtale
    J.origin_landsIn J.U_reads J.X_reads p).1

/-- **UNCONDITIONAL ALL-PRIME (INCLUDING `p = 2`, `p ∣ discr k`, `p ∣ P.q₀`, `p = P.d`)
`HasCubicalFrameAt` + All Integral `𝓞 (P.E s)`-Endomorphisms directly on the frozen `M1` contract
`ERH.JointStageRealization`:**
consumes ONLY `R : ERH.JointStageRealization P D.towerExp` — **ZERO `[HasProjEmbedding]`,
ZERO `PrincipalOffLevelLocalChart`, ZERO `sepTan₃`, ZERO `hu` unramifiedness, ZERO `hp3 : 3 ≤ p`,
ZERO `hX_int`, ZERO `hX_det`, ZERO `hU0`!** -/
theorem hasCubicalFrameAt_and_endomorphisms_of_jointStageRealization
    {D : New.Data P} (R : ERH.JointStageRealization P D.towerExp)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    HasCubicalFrameAt (D := D) R.model p ∧
    ∀ a : 𝓞 (P.E D.towerExp),
      ∃ Sa : D.Φ → MvPowerSeries D.Φ (New.valRingCp p),
        (∀ τ, constantCoeff (Sa τ) = 0) ∧
        ∀ τ, ((Sa τ).map (New.valRingCp p).subtype).subst
            (fun σ ↦ (R.model.X σ).map (New.ιₚ.comp R.model.K.val.toRingHom)) =
          rescale (fun σ ↦ New.ιₚ (New.Φ σ (a : P.E D.towerExp)))
            ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom)) :=
  hasCubicalFrameAt_and_endomorphisms_of_markedStage_globalEtaleChart
    R.chartStage R.model (JointStageRealization.constantCoeff_U_eq_one R)
    R.originChartIdx R.originOpen R.originOpen_le_line R.originCoords R.originCoords_isEtale
    R.origin_landsIn R.U_reads R.X_reads p

/-- **UNCONDITIONAL ALL-PRIME (INCLUDING `p = 2`!) `HasCubicalFrameAt R.model p` directly on
`ERH.JointStageRealization`:** drops ALL of `[HasProjEmbedding]`, `hu`, `hp3 : 3 ≤ p`, `hX_int`,
`hX_det`, `PrincipalOffLevelLocalChart`, `sepTan₃`! -/
theorem hasCubicalFrameAt_of_jointStageRealization
    {D : New.Data P} (R : ERH.JointStageRealization P D.towerExp)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    HasCubicalFrameAt (D := D) R.model p :=
  (hasCubicalFrameAt_and_endomorphisms_of_jointStageRealization R p).1

/-- **UNCONDITIONAL ALL-PRIME (INCLUDING `p = 2`!) integral multiplication-by-`p` formal series `Sp`
linearized by `R.model.X` directly on `ERH.JointStageRealization` (ZERO `[HasProjEmbedding]`!).** -/
theorem exists_mulByP_of_jointStageRealization
    {D : New.Data P} (R : ERH.JointStageRealization P D.towerExp)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    ∃ Sp : D.Φ → MvPowerSeries D.Φ (New.valRingCp p),
      (∀ i, constantCoeff (Sp i) = 0) ∧
      ∀ i, ((Sp i).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
          (fun σ ↦ (R.model.X σ).map (New.ιₚ.comp R.model.K.val.toRingHom)) =
        rescale (fun _ : D.Φ ↦ (p : ℂ_[p]))
          ((R.model.X i).map (New.ιₚ.comp R.model.K.val.toRingHom)) := by
  obtain ⟨Sp, hSp0, hSp⟩ :=
    (hasCubicalFrameAt_and_endomorphisms_of_jointStageRealization R p).2 (p : 𝓞 (P.E D.towerExp))
  refine ⟨Sp, hSp0, fun i ↦ ?_⟩
  change ((Sp i).map (New.valRingCp p).subtype).subst _ = _
  simpa only [map_natCast] using hSp i

/-- **Uniqueness of the integral multiplication-by-`p` formal endomorphism `Sp` linearized by `TM.X`:**
any two integral formal endomorphisms satisfying `(Sp.map coe).subst X₁ = X₁.rescale p` are equal. -/
theorem eq_of_mulByP_subst_X {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp)
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    {Sp₁ Sp₂ : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)}
    (h1 : ∀ i, ((Sp₁ i).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
        (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) =
      rescale (fun _ : D.Φ ↦ (p : ℂ_[p])) ((TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom)))
    (h2 : ∀ i, ((Sp₂ i).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
        (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) =
      rescale (fun _ : D.Φ ↦ (p : ℂ_[p])) ((TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom))) :
    Sp₁ = Sp₂ := by
  let X₁ : D.Φ → MvPowerSeries D.Φ ℂ_[p] := fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)
  have hX₁_0 (σ : D.Φ) : constantCoeff (X₁ σ) = 0 := constantCoeff_coord_map TM σ
  have hX₁_det : IsUnit (jacobianMatrix X₁).det := by
    have hmat : jacobianMatrix X₁ =
        (New.ιₚ.comp TM.K.val.toRingHom).mapMatrix
          (Matrix.of fun τ τ' : D.Φ ↦ coeff (Finsupp.single τ' 1) (TM.X τ)) := by
      ext i j
      exact MvPowerSeries.coeff_map (New.ιₚ.comp TM.K.val.toRingHom) (Finsupp.single j 1) (TM.X i)
    rw [hmat, ← RingHom.map_det]
    exact TM.hX_lin.map _
  obtain ⟨Z_X, hZ_X0, hXZ_X, _⟩ := exists_formalInverse_of_isUnit_det_jacobian hX₁_0 hX₁_det
  funext i
  have heq : (Sp₁ i).map (algebraMap (New.valRingCp p) ℂ_[p]) =
      (Sp₂ i).map (algebraMap (New.valRingCp p) ℂ_[p]) := by
    have hsub := congrArg (fun f : MvPowerSeries D.Φ ℂ_[p] ↦ f.subst Z_X) ((h1 i).trans (h2 i).symm)
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hX₁_0)
        (hasSubst_of_constantCoeff_zero hZ_X0),
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hX₁_0)
        (hasSubst_of_constantCoeff_zero hZ_X0),
      show (fun σ ↦ (X₁ σ).subst Z_X) = MvPowerSeries.X from funext hXZ_X,
      MvPowerSeries.subst_self, id_eq, id_eq] at hsub
    exact hsub
  ext a
  have ha := congrArg (MvPowerSeries.coeff a) heq
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at ha
  exact ha

end JointStageRealizationLowerWitness

end ERH.GeometricSuppliers

end
