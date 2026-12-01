import New.Derivatives.Vacuum.ComplexStableProduct
import New.Derivatives.Vacuum.FirstMapVacuumBound
import New.Derivatives.Vacuum.MarkedScaledReciprocity
import New.Derivatives.Vacuum.MarkedThetaPowersCube

/-!
# Dual-Chart-Free, Embedding-Free Scaled-Reciprocity Endpoint & CM-Polarized Tangent Scale Formula

Unifies `erh-23`'s `MarkedScaledReciprocity` (eliminating the dual-chart hypothesis
`dual : ∀ x, coordinateDeriv w (s_upper * x) = x`), `carbon-22`'s `MarkedThetaPowersCube`
(eliminating `cube_fib` / `ParallelogramLaw`), `carbon-4`'s Wave 6 `HeightWithoutEmbedding` &
`ComplexStableProduct` (eliminating `HasHeight`, `HasProjEmbedding`, and `faltingsHeight` equality),
and `carbon-5`'s `FirstMapVacuumBound`:

* `ScaledReciprocity.{hasHeight, faltingsHeight_eq_of_complex_stableProductIso}` &
  `ERH.IntrinsicWeil.eventually_hasOneSidedConjugateDatum_of_scaledReciprocity`: dual-chart-free
  eventual-stage `HasOneSidedConjugateDatum` caller.
* `MarkedPrincipalCMStage.exists_isLieChart`: unconditional existence of an algebraic Lie chart
  `(U, w, m, hw)` indexed by `P.Φ s` over `TM.K` from `powers.relativeDimension` alone.
* `ScaledReciprocity.{intertwine_cm, phi_mem_field, cmEmbedding, cmEmbedding_coe, reading_lift_phi_eq}`:
  automatic CM intertwining, canonical `P.E s →+* R.field` embeddings, and reading-lift
  identification with ZERO `dual` and ZERO extra field extension.
* `PolarizedReading.scaleRatio_of_cmPolarized` &
  `ScaledReciprocity.avg_log_scale_sub_of_cmPolarizedHom`: general CM-polarized
  (`m • f^* L_Y = ∑_{c ∈ S} (b c • 𝟙)^* L_X`) tangent scale-ratio identity — ZERO `q ∈ ℕ`
  rational-polarization restriction.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space Matrix
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

/-- **Unconditional, dual-chart-free `New.Arakelov.HasHeight S.principal.group`:**
Extracts `IsPeriodDatum S.principal.group w η (J η) 1` with `(J η).det ≠ 0` at every embedding
`η : TM.K →+* ℂ` directly from `R.period`, discharging `HasHeight` via
`HeightWithoutEmbedding.hasHeight_of_isPeriodDatum` (ZERO `dual`, ZERO `HasProjEmbedding`). -/
theorem ScaledReciprocity.hasHeight
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m) :
    Arakelov.HasHeight S.principal.group := by
  let inc := IntermediateField.inclusion R.extendsModel
  let lift (η : TM.K →+* ℂ) : R.field →ₐ[ℚ] ℂ :=
    ((liftToEmbedding TM.K.val.toRingHom η).toRingHom.comp R.field.val.toRingHom).toRatAlgHom
  have res (η : TM.K →+* ℂ) : ((lift η).comp inc).toRingHom = η :=
    liftToEmbedding_comp TM.K.val.toRingHom η
  let J (η : TM.K →+* ℂ) : Matrix (P.Φ s) (P.Φ s) ℂ :=
    diagonal (R.scale (lift η)) * (R.matrix.val.map (lift η))⁻¹
  have detJ (η : TM.K →+* ℂ) : (J η).det ≠ 0 := by
    dsimp only [J]
    rw [det_mul, det_diagonal, det_nonsing_inv,
      show (R.matrix.val.map (lift η)).det = lift η R.matrix.val.det from
        ((lift η).toRingHom.map_det R.matrix.val).symm,
      Ring.inverse_eq_inv]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ R.nonzero (lift η) i)
      (inv_ne_zero ((map_ne_zero (lift η)).2
        (((isUnit_iff_isUnit_det _).1 R.matrix.isUnit).ne_zero)))
  have actual (η : TM.K →+* ℂ) : Arakelov.IsPeriodDatum S.principal.group w η (J η) 1 := by
    have h := R.period (lift η)
    rwa [res] at h
  let : ModuleObj ℤ S.principal.group := New.instModuleObjInt
  have hw_int : IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w
      (fun n : ℤ ↦ m (n : 𝓞 (P.E s))) := hw.restrictInt S.action
  exact Arakelov.hasHeight_of_isPeriodDatum powers.relativeDimension hw_int detJ
    (fun _ ↦ one_pos) actual

/-- **Dual-chart-free, embedding-free stage Faltings height equality from ONE complex additive
stable-product isomorphism:** -/
theorem ScaledReciprocity.faltingsHeight_eq_of_complex_stableProductIso
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (M_bot : ERH.BottomCMModelFamily P)
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m)
    (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ)
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    (e_prod :
      Arakelov.iterProd ((Over.pullback (Arakelov.complexBase TM.K.val.toRingHom)).obj S.principal.group)
        (m_pow - 1) ≅
      Arakelov.iterProd ((Over.pullback (Arakelov.complexBase σ_bot)).obj (M_bot.A P.vacuumBottomCMType))
        (Module.finrank P.F (P.E s) * m_pow - 1))
    (he_prod : IsAdditive e_prod.hom) :
    Arakelov.faltingsHeight S.principal.group =
      (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType := by
  let : IsAdditive e_prod.hom := he_prod
  exact M_bot.faltingsHeight_eq_finrank_mul_of_complex_stableProductIso s
    TM.K.val.toRingHom σ_bot (R.hasHeight powers hw)
    (New.IsGroupBaseChange.toInt
      (New.Variety.isGroupBaseChange_counit (O := ℤ) (A := S.principal.group)
        (Arakelov.complexBase TM.K.val.toRingHom)))
    (New.IsGroupBaseChange.toInt
      (New.Variety.isGroupBaseChange_counit (O := ℤ) (A := M_bot.A P.vacuumBottomCMType)
        (Arakelov.complexBase σ_bot)))
    hm_pow e_prod

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

namespace ERH.IntrinsicWeil

/-- **Dual-chart-free, `cube_fib`-free, `HasHeight`-free eventual-stage `HasOneSidedConjugateDatum`
caller:**
Simultaneously eliminates:
* `cube_fib` & `law : ParallelogramLaw` (`carbon-22` `MarkedThetaPowersCube`),
* the dual-chart hypothesis `dual : ∀ x, coordinateDeriv w (s_upper * x) = x` (`erh-23`
  `MarkedScaledReciprocity`),
* `F`, `μ_emb`, `hμ_const`, `hμ_det`, `RawOneSidedCMThetaConjugation`, conjugate `WeilData`,
  conjugate `GeometricFibreChart`, `hq`, & `HasMarkedConjugateCharts`, AND
* `HasHeight`, `HasProjEmbedding`, & `faltingsHeight` equality (`ScaledReciprocity.hasHeight` +
  `carbon-4` Wave 6 `ComplexStableProduct`)! -/
theorem eventually_hasOneSidedConjugateDatum_of_scaledReciprocity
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
          (hw : letI := action; IsLieChart (D₀ s).group (Arakelov.genericBase T.K) U w m),
          let R := S.scaledReciprocity (powers s) (hvac s) hw
          (2 * ERH.MarkedCotangent.coordinateLatticeDegree (A := M.group) w +
            (2 / Module.finrank ℚ R.field) * Real.log |(Algebra.norm ℚ R.matrix.val.det : ℝ)| =
              ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
          (∃ (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ) (m_pow : ℕ) (_ : 0 < m_pow)
            (e_prod :
              Arakelov.iterProd ((Over.pullback (Arakelov.complexBase T.K.val.toRingHom)).obj M.group)
                (m_pow - 1) ≅
              Arakelov.iterProd ((Over.pullback (Arakelov.complexBase σ_bot)).obj (M_bot.A P.vacuumBottomCMType))
                (Module.finrank P.F (P.E s) * m_pow - 1)),
            IsAdditive e_prod.hom) ∧
          ∃ i₀ : P.Φ s, ∀ j : P.Φ s, R.HasAxisComparisons i₀ j) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  let law : ∀ s : ℕ, (D₀ s).line.picClass.ParallelogramLaw := fun s ↦
    (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
  have atStage (s : ℕ) : ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F)
      (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ), s₁ ≤ s →
      (∀ i, avgOverComplexEmbs F (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
      RawOneSidedCMThetaConjugation P s (TM s).s_upper F μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨action, cm, U, w, m, hw, correction, ⟨σ_bot, m_pow, hm_pow, e_prod, he_prod⟩,
        i₀, rows⟩ := h_geom s hs
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨D₀ s, action, law s, u s, lat s, cm, (powers s).signedDivisor (lat s) (law s)⟩
      let R := S.scaledReciprocity (powers s) (hvac s) hw
      let : NumberField R.field := R.numberField
      let μ (η : R.field →ₐ[ℚ] ℂ) i := Real.log (‖R.scale η i‖ ^ 2)
      have stage : Arakelov.faltingsHeight (D₀ s).group =
          (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType :=
        R.faltingsHeight_eq_of_complex_stableProductIso (powers s) M_bot hw σ_bot hm_pow
          e_prod he_prod
      have det := R.detHeight (powers s) hw
      have combined : ∑ i, avgOverComplexEmbs R.field (fun η ↦ μ η i) =
          2 * (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s := by
        refine det.trans ((add_assoc _ _ _).trans ?_)
        exact (congrArg₂ (· + ·) (congrArg (2 * ·) stage) correction).trans (by ring)
      refine ⟨R.field, R.numberField, μ, fun _ ↦ ⟨fun i ↦ ?_, R.raw⟩⟩
      exact ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
        P s M_bot hAvg μ
        (fun a b ↦ (R.equal_average (powers s) (rows a)).trans
          (R.equal_average (powers s) (rows b)).symm)
        combined i
    · exact ⟨(TM s).K, inferInstance, 0, fun h ↦ (hs h).elim⟩
  choose F hNF μ hμ using atStage
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM) F μ (fun s hs ↦ (hμ s hs).1) (fun s hs ↦ (hμ s hs).2)

end ERH.IntrinsicWeil

/-! ## Wave 5: Chart-Free, `h_eig`-Free, `q`-Free Unified Scaled-Reciprocity Endpoint -/

namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

/-- **Unconditional existence of an algebraic `P.Φ s`-indexed Lie chart on any
`MarkedPrincipalCMStage` with `HasMarkedThetaPowers`:**
combines `New.exists_isLieChart` with `New.IsLieChart.reindex` along `Fintype.equivFin (P.Φ s)`. -/
theorem exists_isLieChart
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation) :
    letI := S.action
    ∃ (U : S.principal.group.left.Opens) (w : P.Φ s → Γ(S.principal.group.left, U))
      (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of K)),
      IsLieChart S.principal.group (Arakelov.genericBase K) U w m := by
  let := S.action
  obtain ⟨U, z, m₀, hm₀⟩ :=
    New.exists_isLieChart (O := 𝓞 (P.E s)) powers.relativeDimension (Arakelov.genericBase K)
  have hz : IsLieChart S.principal.group (Arakelov.genericBase K) U z
      (fun a ↦ (m₀ a).map (𝟙 (of K))) := hm₀ (φ := 𝟙 (of K)) (by simp)
  let e : P.Φ s ≃ Fin (Fintype.card (P.Φ s)) := Fintype.equivFin (P.Φ s)
  exact ⟨U, z ∘ e, fun a ↦ ((m₀ a).map (𝟙 (of K))).submatrix e e, hz.reindex e⟩

/-- **Automatic complex CM intertwining for `ScaledReciprocity.matrix`:**
immediate from `S.scaledTangent_action hw R.native` (ZERO `dual`). -/
theorem ScaledReciprocity.intertwine_cm
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m)
    (a : 𝓞 (P.E s)) (x : P.Φ s → ℂ) :
    R.matrix.val.map R.field.val.toRingHom *ᵥ (fun τ ↦ Φ τ (a : P.E s) * x τ) =
      (m a).map TM.K.val.toRingHom *ᵥ (R.matrix.val.map R.field.val.toRingHom *ᵥ x) :=
  S.scaledTangent_action hw R.native a x

/-- Every CM embedding value `Φ τ x` lies automatically in `R.field` (from `R.intertwine_cm`,
ZERO `dual` and ZERO extra field extension). -/
theorem ScaledReciprocity.phi_mem_field
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m)
    (τ : P.Φ s) (x : P.E s) :
    Φ τ x ∈ R.field := by
  have hInt (a : 𝓞 (P.E s)) : Φ τ (a : P.E s) ∈ R.field := by
    let inc := IntermediateField.inclusion R.extendsModel
    let M : Matrix (P.Φ s) (P.Φ s) R.field :=
      R.matrix⁻¹.val * (m a).map inc.toRingHom * R.matrix.val
    have hM_mulVec : M.map R.field.val.toRingHom *ᵥ (Pi.single τ 1 : P.Φ s → ℂ) =
        Pi.single τ (Φ τ (a : P.E s)) := by
      have hmap : M.map R.field.val.toRingHom =
          R.matrix⁻¹.val.map R.field.val.toRingHom * (m a).map TM.K.val.toRingHom *
            R.matrix.val.map R.field.val.toRingHom := by
        simp only [M, Matrix.map_mul, Matrix.map_map]
        rfl
      have hinv : R.matrix⁻¹.val.map R.field.val.toRingHom *
          R.matrix.val.map R.field.val.toRingHom = 1 := by
        rw [← Matrix.map_mul, show R.matrix⁻¹.val * R.matrix.val = 1 by simp,
          Matrix.map_one _ (map_zero _) (map_one _)]
      rw [hmap, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← R.intertwine_cm hw a (Pi.single τ 1), Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      funext j
      by_cases hj : j = τ <;> simp [hj]
    have hentry : (M τ τ : ℂ) = Φ τ (a : P.E s) := by
      have h := congrFun hM_mulVec τ
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      exact h
    exact hentry ▸ (M τ τ).property
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 (P.E s)) x
  rw [map_div₀]
  exact R.field.div_mem (hInt a) (hInt b)

/-- Canonical `P.E s →+* R.field` CM embeddings extracted automatically from `R : ScaledReciprocity`
and ANY `IsLieChart w` (ZERO `dual`). -/
def ScaledReciprocity.cmEmbedding
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m)
    (τ : P.Φ s) : P.E s →+* R.field where
  toFun x := ⟨Φ τ x, R.phi_mem_field hw τ x⟩
  map_one' := Subtype.ext (map_one (Φ τ))
  map_mul' x y := Subtype.ext (map_mul (Φ τ) x y)
  map_zero' := Subtype.ext (map_zero (Φ τ))
  map_add' x y := Subtype.ext (map_add (Φ τ) x y)

@[simp]
theorem ScaledReciprocity.cmEmbedding_coe
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m)
    (τ : P.Φ s) (x : P.E s) :
    (R.cmEmbedding hw τ x : ℂ) = Φ τ x := rfl

/-- The complex lift inside `R.reading ρ` agrees automatically with `ρ ∘ R.cmEmbedding hw` on
every `a : 𝓞 (P.E s)`. -/
theorem ScaledReciprocity.reading_lift_phi_eq
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m)
    (ρ : R.field →ₐ[ℚ] ℂ) (a : 𝓞 (P.E s)) (τ : P.Φ s) :
    (R.reading ρ).lift (Φ τ (a : P.E s)) = ρ (R.cmEmbedding hw τ (a : P.E s)) := by
  let := S.action
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
  let T := (R.reading ρ).periods
  let M := S.principal.model S.parallelogram
  let D_a : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) :=
    ContinuousLinearMap.pi fun j ↦
      (R.reading ρ).lift (Φ j (a : P.E s)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s ↦ ℂ) j
  have hhol : HolomorphicAt (fun z ↦ (markedExpMap (M := M) T.uniformisation z).left) 0 := by
    let : ModuleObj ℤ S.principal.group := New.instModuleObjInt
    exact (markedExpMapOfBaseChange_spec (M := M)
      (New.Variety.isGroupBaseChange_counit (A := S.principal.group) (O := ℤ) (complexBase η))
      T.uniformisation).1 0
  have h1 := Arakelov.fderiv_chart_of_equivariant hw η (markedExpMap (M := M) T.uniformisation)
    hhol a D_a (T.cm a) (Pi.single τ 1)
  change Arakelov.chartDeriv w η (markedExpMap (M := M) T.uniformisation) (D_a (Pi.single τ 1)) =
    (m a).map η *ᵥ Arakelov.chartDeriv w η (markedExpMap (M := M) T.uniformisation) (Pi.single τ 1) at h1
  rw [T.deriv, T.deriv] at h1
  have hF : R.matrix.val *ᵥ (fun j ↦ R.cmEmbedding hw j (a : P.E s) *
        Pi.single (M := fun _ ↦ R.field) τ 1 j) =
      (m a).map (IntermediateField.inclusion R.extendsModel).toRingHom *ᵥ
        (R.matrix.val *ᵥ Pi.single (M := fun _ ↦ R.field) τ 1) := by
    funext i
    apply Subtype.ext
    have hC := congrFun (R.intertwine_cm hw a (Pi.single τ 1)) i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hC ⊢
    change R.field.val _ = R.field.val _
    rw [map_sum, map_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (hC.trans (Finset.sum_congr rfl fun j _ ↦ ?_))
    · rw [map_mul, map_mul]
      by_cases hj : j = τ <;> simp [hj]
    · rw [map_mul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul]
      by_cases hl : l = τ <;> simp [hl]
  have h2 : R.matrix.val.map ρ *ᵥ (fun j ↦ ρ (R.cmEmbedding hw j (a : P.E s)) *
      (Pi.single τ 1 : P.Φ s → ℂ) j) =
      (m a).map η *ᵥ (R.matrix.val.map ρ *ᵥ (Pi.single τ 1 : P.Φ s → ℂ)) := by
    have hmap := congrArg (fun v : P.Φ s → R.field ↦ fun i ↦ ρ (v i)) hF
    funext i
    have hi := congrFun hmap i
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply] at hi ⊢
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans (hi.trans (Finset.sum_congr rfl fun j _ ↦ ?_))
    · by_cases hj : j = τ <;> simp [hj]
    · simp only [η, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl : l = τ <;> simp [hl]
  have hunit : IsUnit (R.matrix.val.map ρ.toRingHom) := R.matrix.isUnit.map ρ.toRingHom.mapMatrix
  have heq := (Matrix.mulVec_injective_iff_isUnit.2 hunit) (h1.trans h2.symm)
  simpa [D_a] using congrFun heq τ

/-! ### General CM-Polarized Tangent Scale Ratio (ZERO `q ∈ ℕ` restriction!) -/

private theorem cmEndo_pull_thetaCoords
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {η : TM.K →+* ℂ} {Z : Matrix (P.Φ s) (P.Φ s) ℂ} {t : P.Φ s → ℂ}
    (R : S.PolarizedReading (TM := TM) w η Z t)
    {J : Type} {N : LineBundle ((Over.pullback (complexBase η)).obj S.principal.group).left J}
    {d : ℕ} {χ : (P.Φ s → ℂ) → ℂ} {θ : (P.Φ s → ℂ) → J → ℂ}
    (C : HasThetaCoords R.periods.uniformisation.lattice
      (atGeneric (O := ℂ) R.periods.uniformisation.expMap) N ((d + 1) • R.weil.lieForm) χ θ)
    (b : 𝓞 (P.E s)) :
    letI := S.action
    let X := (Over.pullback (complexBase η)).obj S.principal.group
    let D_b : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) :=
      ContinuousLinearMap.pi fun j ↦
        R.lift (Φ j (b : P.E s)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s ↦ ℂ) j
    ∃ χ' θ', Nonempty (HasThetaCoords R.periods.uniformisation.lattice
      (atGeneric (O := ℂ) R.periods.uniformisation.expMap)
      (N.pull (b • 𝟙 X).left) (((d + 1) • R.weil.lieForm).pullForm D_b) χ' θ') := by
  let := S.action
  let X := (Over.pullback (complexBase η)).obj S.principal.group
  let D_b : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) :=
    ContinuousLinearMap.pi fun j ↦
      R.lift (Φ j (b : P.E s)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s ↦ ℂ) j
  let baseCM := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group)
    (complexBase η)
  have hexp (z : P.Φ s → ℂ) :
      R.periods.uniformisation.expMap (D_b z) = R.periods.uniformisation.expMap z ≫ (b • 𝟙 X) := by
    have h1 : R.periods.uniformisation.expMap (D_b z) = b • R.periods.uniformisation.expMap z := by
      apply baseCM.pointEquiv.injective
      rw [map_smul]
      exact R.periods.cm b z
    rw [h1, ModuleObj.comp_smul, Category.comp_id]
  have hlat (l : P.Φ s → ℂ) (hl : l ∈ R.periods.uniformisation.lattice) :
      D_b l ∈ R.periods.uniformisation.lattice := by
    rw [R.periods.uniformisation.eq_zero_iff, hexp, (R.periods.uniformisation.eq_zero_iff _).1 hl,
      AddMonObj.zero_comp]
  exact ⟨_, _, ⟨C.pull D_b (fun z ↦ congrArg Over.Hom.left (hexp z)) hlat⟩⟩

private theorem cmEndo_finset_thetaCoords
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {η : TM.K →+* ℂ} {Z : Matrix (P.Φ s) (P.Φ s) ℂ} {t : P.Φ s → ℂ}
    (R : S.PolarizedReading (TM := TM) w η Z t)
    {J : Type} {N : LineBundle ((Over.pullback (complexBase η)).obj S.principal.group).left J}
    {d : ℕ} {χ : (P.Φ s → ℂ) → ℂ} {θ : (P.Φ s → ℂ) → J → ℂ}
    (C : HasThetaCoords R.periods.uniformisation.lattice
      (atGeneric (O := ℂ) R.periods.uniformisation.expMap) N ((d + 1) • R.weil.lieForm) χ θ)
    {κ : Type*} (S_fin : Finset κ) (hS : S_fin.Nonempty) (b : κ → 𝓞 (P.E s)) :
    letI := S.action
    let X := (Over.pullback (complexBase η)).obj S.principal.group
    let D : κ → (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) := fun c ↦
      ContinuousLinearMap.pi fun j ↦
        R.lift (Φ j (b c : P.E s)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s ↦ ℂ) j
    ∃ (I' : Type) (M : LineBundle X.left I') (χ' : (P.Φ s → ℂ) → ℂ) (θ' : (P.Φ s → ℂ) → I' → ℂ),
      M.picClass = ∑ c ∈ S_fin, Pic.pull (b c • 𝟙 X).left N.picClass ∧
      Nonempty (HasThetaCoords R.periods.uniformisation.lattice
        (atGeneric (O := ℂ) R.periods.uniformisation.expMap) M
        (∑ c ∈ S_fin, ((d + 1) • R.weil.lieForm).pullForm (D c)) χ' θ') := by
  let := S.action
  let X := (Over.pullback (complexBase η)).obj S.principal.group
  induction hS using Finset.Nonempty.cons_induction with
  | singleton c =>
    obtain ⟨χ', θ', ⟨C'⟩⟩ := cmEndo_pull_thetaCoords R C (b c)
    refine ⟨J, N.pull (b c • 𝟙 X).left, χ', θ', ?_, ?_⟩
    · simp only [Finset.sum_singleton, Pic.pull_picClass]; rfl
    · simpa only [Finset.sum_singleton] using (⟨C'⟩ : Nonempty _)
  | cons c s' hc hs' ih =>
    obtain ⟨I', M, χ₁, θ₁, hcls₁, ⟨C₁⟩⟩ := ih
    obtain ⟨χ₀, θ₀, ⟨C₀⟩⟩ := cmEndo_pull_thetaCoords R C (b c)
    refine ⟨J × I', (N.pull (b c • 𝟙 X).left).mul M, χ₀ * χ₁,
      fun z p ↦ θ₀ z p.1 * θ₁ z p.2, ?_, ?_⟩
    · rw [LineBundle.picClass_mul, ← Pic.pull_picClass, hcls₁, Finset.sum_cons]
    · simpa only [Finset.sum_cons] using (⟨C₀.mul C₁⟩ : Nonempty _)

private theorem riemannForm_nsmul_apply {V : Type*} [FinComplexSpace V]
    (n : ℕ) (B : RealComplexForm V) (x y : V) :
    riemannForm (n • B) x y = (n : ℝ) * riemannForm B x y := by
  simp only [riemannForm_def, FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul,
    ← mul_sub, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
    mul_div_assoc]

private theorem riemannForm_add_apply {V : Type*} [FinComplexSpace V]
    (B₁ B₂ : RealComplexForm V) (x y : V) :
    riemannForm (B₁ + B₂) x y = riemannForm B₁ x y + riemannForm B₂ x y := by
  simp only [riemannForm_def, _root_.add_apply, ← add_div]
  congr 1
  rw [show (B₁ x y + B₂ x y) - (B₁ y x + B₂ y x) = (B₁ x y - B₁ y x) + (B₂ x y - B₂ y x) by ring,
    Complex.add_im]

private theorem riemannForm_sum_apply {V κ : Type*} [FinComplexSpace V]
    (S_fin : Finset κ) (f : κ → RealComplexForm V) (x y : V) :
    riemannForm (∑ c ∈ S_fin, f c) x y = ∑ c ∈ S_fin, riemannForm (f c) x y := by
  induction S_fin using Finset.cons_induction with
  | empty => simp [riemannForm_def]
  | cons c s' hc ih =>
    rw [Finset.sum_cons, Finset.sum_cons, riemannForm_add_apply, ih]

private theorem riemannForm_pullForm_apply {V W : Type*} [FinComplexSpace V] [FinComplexSpace W]
    (B : RealComplexForm W) (L : V →L[ℂ] W) (x y : V) :
    riemannForm (B.pullForm L) x y = riemannForm B (L x) (L y) := by
  simp only [riemannForm_def, pullForm_apply_apply]

private theorem lift_phi_star {E : Type} [Field E] [CMType E] (σ : ℂ ≃+* ℂ)
    (i : InfinitePlace E) (z : E) :
    σ (Φ i (star z)) = star (σ (Φ i z)) :=
  map_star_complex (σ.toRingHom.comp (Φ i)) z

/-- **General CM-polarized scale ratio on `PolarizedReading` (ZERO `q ∈ ℕ` restriction!):**
For ANY additive morphism `f : X_η ⟶ Y_{η'}` between conjugate fibres whose polarization pullback
satisfies `m • f^* L_{η'} = ∑ c ∈ S_fin, (b c • 𝟙)^* L_η` (where `m ≠ 0` and
`r := ∑ c ∈ S_fin, b c * star (b c) ≠ 0` is any totally positive CM integer written as a finite
sum of norms) and sends axis `i ↦ j` with tangent eigenvalue `a`,
`m * ‖a‖ ^ 2 * ‖t' j‖ ^ 2 = ‖R.lift (Φ i r)‖ * ‖t i‖ ^ 2`! -/
theorem PolarizedReading.scaleRatio_of_cmPolarized
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {η η' : TM.K →+* ℂ} {Z Z' : Matrix (P.Φ s) (P.Φ s) ℂ} {t t' : P.Φ s → ℂ}
    (R : S.PolarizedReading (TM := TM) w η Z t) (R' : S.PolarizedReading (TM := TM) w η' Z' t')
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (f : (Over.pullback (complexBase η)).obj S.principal.group ⟶
      (Over.pullback (complexBase η')).obj S.principal.group) [IsAdditive f]
    (m : ℕ) {κ : Type*} (S_fin : Finset κ) (hS : S_fin.Nonempty)
    (b : κ → 𝓞 (P.E s))
    (polar : letI := S.action
      let X := (Over.pullback (complexBase η)).obj S.principal.group
      let Lη := S.principal.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left
      let Lη' := S.principal.line.pull ((Over.mapPullbackAdj (complexBase η')).counit.app S.principal.group).left
      m • Pic.pull f.left Lη'.picClass = ∑ c ∈ S_fin, Pic.pull (b c • 𝟙 X).left Lη.picClass)
    (i j : P.Φ s) (a : ℂ) (axis : R.tangentMap R' f (Pi.single i 1) = Pi.single j a) :
    (m : ℝ) * ‖a‖ ^ 2 * ‖t' j‖ ^ 2 =
      ‖R.lift (Φ i (∑ c ∈ S_fin, (b c : P.E s) * star (b c : P.E s)))‖ * ‖t i‖ ^ 2 := by
  let := S.action
  let u := R.periods.uniformisation
  let v := R'.periods.uniformisation
  let Q := R.tangentMap R' f
  have lat (l : P.Φ s → ℂ) (hl : l ∈ u.lattice) : Q l ∈ v.lattice := by
    apply (v.eq_zero_iff _).2
    rw [R.exp_tangentMap R' f, (u.eq_zero_iff _).1 hl, AddMonObj.zero_comp]
  obtain ⟨d, J, N', cls', gen'⟩ := powers.conjugateGeneratedPower S.parallelogram η'
  obtain ⟨χ', θ', ⟨C'⟩⟩ := R'.weil.thetaCoords_lieForm R'.calibrated gen' cls'
  obtain ⟨d₀, J₀, N₀, cls₀, gen₀⟩ := powers.conjugateGeneratedPower S.parallelogram η
  obtain ⟨χ₀, θ₀, ⟨C₀⟩⟩ := R.weil.thetaCoords_lieForm R.calibrated gen₀ cls₀
  let C_lhs := ((C'.pull Q (fun z ↦ congrArg Over.Hom.left (R.exp_tangentMap R' f z)) lat).pow
    ((d₀ + 1) * m))
  obtain ⟨I_rhs, M_rhs, χ_rhs, θ_rhs, hcls_rhs, ⟨C_rhs_base⟩⟩ :=
    cmEndo_finset_thetaCoords R C₀ S_fin hS b
  let C_rhs := C_rhs_base.pow (d + 1)
  have hcls_eq : ((N'.pull f.left).pow ((d₀ + 1) * m)).picClass = (M_rhs.pow (d + 1)).picClass := by
    rw [LineBundle.picClass_pow, LineBundle.picClass_pow, ← Pic.pull_picClass, cls',
      map_nsmul, hcls_rhs, Finset.smul_sum]
    simp_rw [cls₀, map_nsmul, smul_comm (d + 1) (d₀ + 1)]
    rw [← Finset.smul_sum, ← Finset.smul_sum, ← polar, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  have hframe := (LineBundle.picClass_eq_iff.1 hcls_eq).choose_spec
  have forms := (C_lhs.riemannForm_eq_of_isFrame C_rhs hframe
    u.holomorphicAt u.atGeneric_add_of_mem).1
  let x : P.Φ s → ℂ := Pi.single i 1
  have eqn := congrArg (fun B : LinearMap.BilinForm ℝ (P.Φ s → ℂ) ↦ Real.pi * B x (Complex.I • x)) forms
  have hL : Real.pi * riemannForm (((d₀ + 1) * m) • (((d + 1) • R'.weil.lieForm).pullForm Q))
      x (Complex.I • x) =
      ((d₀ + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * ((m : ℝ) * ‖a‖ ^ 2 * ‖t' j‖ ^ 2) := by
    rw [riemannForm_nsmul_apply, riemannForm_pullForm_apply, riemannForm_nsmul_apply, map_smul,
      show Q x = Pi.single j a from axis]
    have hax := R'.weil.lieForm_axis j a
    rw [R'.scale_eq j] at hax
    push_cast
    linear_combination ((d₀ : ℝ) + 1) * (m : ℝ) * ((d : ℝ) + 1) * hax
  let D : κ → (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) := fun c ↦
    ContinuousLinearMap.pi fun l ↦ R.lift (Φ l (b c : P.E s)) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s ↦ ℂ) l
  have hR : Real.pi * riemannForm ((d + 1) • ∑ c ∈ S_fin,
        ((d₀ + 1) • R.weil.lieForm).pullForm (D c)) x (Complex.I • x) =
      ((d₀ + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) *
        ((∑ c ∈ S_fin, ‖R.lift (Φ i (b c : P.E s))‖ ^ 2) * ‖t i‖ ^ 2) := by
    rw [riemannForm_nsmul_apply, riemannForm_sum_apply, mul_left_comm, Finset.mul_sum]
    have hterm (c : κ) : Real.pi * riemannForm (((d₀ + 1) • R.weil.lieForm).pullForm (D c))
        x (Complex.I • x) =
        ((d₀ + 1 : ℕ) : ℝ) * (‖R.lift (Φ i (b c : P.E s))‖ ^ 2 * ‖t i‖ ^ 2) := by
      have hDx : D c x = Pi.single i (R.lift (Φ i (b c : P.E s))) := by
        funext l
        by_cases hl : l = i <;> simp [D, x, hl]
      rw [riemannForm_pullForm_apply, (D c).map_smul, hDx, riemannForm_nsmul_apply, mul_left_comm]
      have hax := R.weil.lieForm_axis i (R.lift (Φ i (b c : P.E s)))
      rw [R.scale_eq i] at hax
      rw [hax]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  change Real.pi * riemannForm (((d₀ + 1) * m) • (((d + 1) • R'.weil.lieForm).pullForm Q))
      x (Complex.I • x) =
    Real.pi * riemannForm ((d + 1) • ∑ c ∈ S_fin,
        ((d₀ + 1) • R.weil.lieForm).pullForm (D c)) x (Complex.I • x) at eqn
  rw [hL, hR] at eqn
  have hpos : ((d₀ + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcancel : (m : ℝ) * ‖a‖ ^ 2 * ‖t' j‖ ^ 2 =
      (∑ c ∈ S_fin, ‖R.lift (Φ i (b c : P.E s))‖ ^ 2) * ‖t i‖ ^ 2 :=
    mul_left_cancel₀ hpos eqn
  have hsum_norm : ‖R.lift (Φ i (∑ c ∈ S_fin, (b c : P.E s) * star (b c : P.E s)))‖ =
      ∑ c ∈ S_fin, ‖R.lift (Φ i (b c : P.E s))‖ ^ 2 := by
    have hval : R.lift (Φ i (∑ c ∈ S_fin, (b c : P.E s) * star (b c : P.E s))) =
        ((∑ c ∈ S_fin, ‖R.lift (Φ i (b c : P.E s))‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_sum, map_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_mul, map_mul, lift_phi_star R.lift i, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun c _ ↦ sq_nonneg _)]
  rw [hsum_norm]
  exact hcancel

private theorem avgOverComplexEmbs_log_norm_emb_eq
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    (e : E →+* L) {r : E} (hr : r ≠ 0) :
    avgOverComplexEmbsOf L (fun emb : L →ₐ[ℚ] ℂ ↦ Real.log ‖emb (e r)‖) =
      (1 / (Module.finrank ℚ E : ℝ)) * Real.log |(Algebra.norm ℚ r : ℝ)| := by
  have hcomap := avgOverComplexEmbsOf_comap_hom e.toRatAlgHom
    (fun ρ : E →ₐ[ℚ] ℂ ↦ Real.log ‖ρ r‖)
  change avgOverComplexEmbsOf L (fun emb : L →ₐ[ℚ] ℂ ↦ Real.log ‖emb (e r)‖) =
    avgOverComplexEmbsOf E (fun ρ : E →ₐ[ℚ] ℂ ↦ Real.log ‖ρ r‖) at hcomap
  rw [hcomap]
  have hprod : ∏ ρ : E →ₐ[ℚ] ℂ, ‖ρ r‖ = |(Algebra.norm ℚ r : ℝ)| := by
    have h1 := congrArg (‖·‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ r)
    rw [norm_prod] at h1
    simpa [Complex.norm_ratCast] using h1.symm
  have hlog : ∑ ρ : E →ₐ[ℚ] ℂ, Real.log ‖ρ r‖ = Real.log |(Algebra.norm ℚ r : ℝ)| := by
    rw [← Real.log_prod (fun ρ _ ↦ norm_ne_zero_iff.2 ((map_ne_zero ρ).2 hr)), hprod]
  unfold avgOverComplexEmbsOf
  rw [hlog]
  ring

/-- **Exact average-log-scale difference under a general CM-polarized comparison (ZERO `q ∈ ℕ`!):** -/
theorem ScaledReciprocity.avg_log_scale_sub_of_cmPolarizedHom
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {m_act : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m_act)
    {L : IntermediateField ℚ ℂ} [NumberField L] (le : R.field ≤ L)
    (perm : Equiv.Perm (L →ₐ[ℚ] ℂ))
    (m : ℕ) (hm : m ≠ 0) {κ : Type*} (S_fin : Finset κ) (hS : S_fin.Nonempty)
    (b : κ → 𝓞 (P.E s))
    (hr : ∑ c ∈ S_fin, (b c : P.E s) * star (b c : P.E s) ≠ 0)
    (a : L) (ha : a ≠ 0) (i j : P.Φ s)
    (geom : ∀ emb : L →ₐ[ℚ] ℂ,
      let ρ := emb.comp (IntermediateField.inclusion le)
      let ρ' := (perm emb).comp (IntermediateField.inclusion le)
      let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
      let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
      ∃ f : (Over.pullback (complexBase η)).obj S.principal.group ⟶
          (Over.pullback (complexBase η')).obj S.principal.group,
        ∃ _ : IsAdditive f,
          (letI := S.action
           let X := (Over.pullback (complexBase η)).obj S.principal.group
           let Lη := S.principal.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left
           let Lη' := S.principal.line.pull ((Over.mapPullbackAdj (complexBase η')).counit.app S.principal.group).left
           m • Pic.pull f.left Lη'.picClass = ∑ c ∈ S_fin, Pic.pull (b c • 𝟙 X).left Lη.picClass) ∧
          (R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i 1) = Pi.single j (emb a)) :
    avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ j‖ ^ 2)) -
        avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ i‖ ^ 2)) =
      (1 / (Module.finrank ℚ (P.E s) : ℝ)) *
          Real.log |(Algebra.norm ℚ (∑ c ∈ S_fin, (b c : P.E s) * star (b c : P.E s)) : ℝ)| -
        Real.log (m : ℝ) -
        (2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ a : ℝ)| := by
  let inc := IntermediateField.inclusion le
  let r : P.E s := ∑ c ∈ S_fin, (b c : P.E s) * star (b c : P.E s)
  let embE : P.E s →+* L := inc.toRingHom.comp (R.cmEmbedding hw i)
  let μ (v : P.Φ s) (ρ : R.field →ₐ[ℚ] ℂ) := Real.log (‖R.scale ρ v‖ ^ 2)
  have pt (emb : L →ₐ[ℚ] ℂ) :
      Real.log (m : ℝ) + Real.log (‖emb a‖ ^ 2) + μ j ((perm emb).comp inc) =
        Real.log ‖emb (embE r)‖ + μ i (emb.comp inc) := by
    obtain ⟨f, hadd, hpol, haxis⟩ := geom emb
    have hsr := (R.reading (emb.comp inc)).scaleRatio_of_cmPolarized
      (R.reading ((perm emb).comp inc)) powers f m S_fin hS b hpol i j (emb a) haxis
    have hlift_r : (R.reading (emb.comp inc)).lift (Φ i r) = emb (embE r) := by
      have hstar_emb (z : P.E s) : emb (embE (star z)) = star (emb (embE z)) := by
        let σ := liftToEmbedding L.val.toRingHom emb.toRingHom
        have hσ (x : P.E s) : emb (embE x) = σ (Φ i x) :=
          (RingHom.congr_fun (liftToEmbedding_comp L.val.toRingHom emb.toRingHom)
            (inc (R.cmEmbedding hw i x))).symm
        rw [hσ (star z), hσ z]
        exact lift_phi_star σ i z
      simp only [r, map_sum, map_mul, lift_phi_star, hstar_emb]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [R.reading_lift_phi_eq hw (emb.comp inc) (b c) i]
      rfl
    rw [hlift_r] at hsr
    have hlog := congrArg Real.log hsr
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
    have ha_ne : ‖emb a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 ((map_ne_zero emb).2 ha))
    have ht'_ne : ‖R.scale ((perm emb).comp inc) j‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.2 (R.nonzero _ _))
    have ht_ne : ‖R.scale (emb.comp inc) i‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.2 (R.nonzero _ _))
    have hr_ne : ‖emb (embE r)‖ ≠ 0 :=
      norm_ne_zero_iff.2 ((map_ne_zero emb).2 ((map_ne_zero embE).2 hr))
    rw [Real.log_mul (mul_ne_zero hm_ne ha_ne) ht'_ne, Real.log_mul hm_ne ha_ne,
      Real.log_mul hr_ne ht_ne] at hlog
    exact hlog
  have havg := congrArg (avgOverComplexEmbs L) (funext pt)
  change avgOverComplexEmbs L
      (((fun _ ↦ Real.log (m : ℝ)) + fun emb ↦ Real.log (‖emb a‖ ^ 2)) +
        fun emb ↦ μ j ((perm emb).comp inc)) =
    avgOverComplexEmbs L
      ((fun emb ↦ Real.log ‖emb (embE r)‖) + fun emb ↦ μ i (emb.comp inc)) at havg
  have hreindex : avgOverComplexEmbs L (fun e ↦ μ j ((perm e).comp inc)) =
      avgOverComplexEmbs L (fun e ↦ μ j (e.comp inc)) :=
    congrArg (· / (Module.finrank ℚ L : ℝ)) (Equiv.sum_comp perm (fun e ↦ μ j (e.comp inc)))
  rw [avgOverComplexEmbs_add, avgOverComplexEmbs_add, avgOverComplexEmbs_add,
    avgOverComplexEmbs_const, hreindex,
    ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq ha,
    avgOverComplexEmbs_comap le (μ j), avgOverComplexEmbs_comap le (μ i)] at havg
  have hr_avg : avgOverComplexEmbs L (fun emb ↦ Real.log ‖emb (embE r)‖) =
      (1 / (Module.finrank ℚ (P.E s) : ℝ)) * Real.log |(Algebra.norm ℚ r : ℝ)| :=
    avgOverComplexEmbs_log_norm_emb_eq embE hr
  rw [hr_avg] at havg
  linarith

/-- **CM-polarized comparison between marked axes (strictly generalizing `HasAxisComparisons` from
rational polarization `q • L` to arbitrary CM polarization `m • f^* L' = ∑ c, (b c • 𝟙)^* L`):**
packages the field `L ≥ R.field`, embedding permutation `perm`, CM polarization `(m, S_fin, b)`,
algebraic tangent multiplier `a : L`, balanced norm identity
`(|Nm_{L/ℚ}(a)|^2 * m^[L:ℚ])^[E_s:ℚ] = |Nm_{E_s/ℚ}(∑ b_c b_c^*)|^[L:ℚ]`, and the actual complex
comparison morphisms `f` at every `emb : L →ₐ[ℚ] ℂ`. -/
def ScaledReciprocity.HasCMPolarizedAxisComparisons
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w) (i j : P.Φ s) : Prop :=
  ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (le : R.field ≤ L)
      (perm : Equiv.Perm (L →ₐ[ℚ] ℂ)) (m : ℕ) (n : ℕ) (b : Fin (n + 1) → 𝓞 (P.E s)) (a : L),
    m ≠ 0 ∧ a ≠ 0 ∧
    (∑ c : Fin (n + 1), (b c : P.E s) * star (b c : P.E s)) ≠ 0 ∧
    (|(Algebra.norm ℚ a : ℝ)| ^ 2 * (m : ℝ) ^ Module.finrank ℚ L) ^ Module.finrank ℚ (P.E s) =
      |(Algebra.norm ℚ (∑ c : Fin (n + 1), (b c : P.E s) * star (b c : P.E s)) : ℝ)| ^
        Module.finrank ℚ L ∧
    ∀ emb : L →ₐ[ℚ] ℂ,
      let ρ := emb.comp (IntermediateField.inclusion le)
      let ρ' := (perm emb).comp (IntermediateField.inclusion le)
      let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
      let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
      ∃ f : (Over.pullback (complexBase η)).obj S.principal.group ⟶
          (Over.pullback (complexBase η')).obj S.principal.group,
        ∃ _ : IsAdditive f,
          (letI := S.action
           let X := (Over.pullback (complexBase η)).obj S.principal.group
           let Lη := S.principal.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left
           let Lη' := S.principal.line.pull ((Over.mapPullbackAdj (complexBase η')).counit.app S.principal.group).left
           m • Pic.pull f.left Lη'.picClass =
             ∑ c : Fin (n + 1), Pic.pull (b c • 𝟙 X).left Lη.picClass) ∧
          (R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i 1) = Pi.single j (emb a)

/-- Every rationally `q`-polarized `ScaledReciprocity.HasAxisComparisons` is a special case of
`HasCMPolarizedAxisComparisons` (`m = 1`, `b = fun _ : Fin q ↦ 1`). -/
theorem ScaledReciprocity.HasAxisComparisons.toCMPolarized
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {R : S.ScaledReciprocity (TM := TM) w} {i j : P.Φ s}
    (h : R.HasAxisComparisons i j) :
    R.HasCMPolarizedAxisComparisons i j := by
  obtain ⟨L, _, le, perm, q, a, hq, ha, hnorm, geom⟩ := h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  refine ⟨L, inferInstance, le, perm, 1, n, fun _ ↦ 1, a, one_ne_zero, ha, ?_, ?_, fun emb ↦ ?_⟩
  · simp only [map_one, star_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  · simp only [map_one, star_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_one, one_pow, mul_one]
    have hnormE : Algebra.norm ℚ (((n + 1 : ℕ) : P.E s)) =
        ((n + 1 : ℕ) : ℚ) ^ Module.finrank ℚ (P.E s) := by
      rw [← map_natCast (algebraMap ℚ (P.E s)), Algebra.norm_algebraMap]
    rw [hnormE, Rat.cast_pow, Rat.cast_natCast, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1)), hnorm, ← pow_mul, mul_comm, pow_mul]
  · obtain ⟨f, hadd, hpol, htan⟩ := geom emb
    refine ⟨f, hadd, ?_, htan⟩
    let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
    simp only [one_smul, Over.id_left, Pic.pull_id, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    exact hpol

/-- A CM-polarized axis comparison identifies the two component averages in `R.scale`. -/
theorem ScaledReciprocity.HasCMPolarizedAxisComparisons.equal_average
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {R : S.ScaledReciprocity (TM := TM) w}
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {m_act : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m_act)
    {i j : P.Φ s} (h : R.HasCMPolarizedAxisComparisons i j) :
    avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ j‖ ^ 2)) =
      avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ i‖ ^ 2)) := by
  obtain ⟨L, _, le, perm, m, n, b, a, hm, ha, hr, hnorm, geom⟩ := h
  have hsub := R.avg_log_scale_sub_of_cmPolarizedHom powers hw le perm m hm
    (Finset.univ : Finset (Fin (n + 1))) Finset.univ_nonempty b hr a ha i j geom
  set r : P.E s := ∑ c : Fin (n + 1), (b c : P.E s) * star (b c : P.E s)
  have hpos_a : 0 < |(Algebra.norm ℚ a : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2
    ((Algebra.norm_ne_zero_iff (R := ℚ)).2 ha))
  have hpos_m : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have hpos_r : 0 < |(Algebra.norm ℚ r : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2
    ((Algebra.norm_ne_zero_iff (R := ℚ)).2 hr))
  have hdL : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hdE : (Module.finrank ℚ (P.E s) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hlog := congrArg Real.log hnorm
  rw [Real.log_pow, Real.log_pow, Real.log_mul (pow_ne_zero 2 hpos_a.ne')
    (pow_ne_zero _ hpos_m.ne'), Real.log_pow, Real.log_pow] at hlog
  have hzero :
      (1 / (Module.finrank ℚ (P.E s) : ℝ)) * Real.log |(Algebra.norm ℚ r : ℝ)| -
        Real.log (m : ℝ) -
        (2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ a : ℝ)| = 0 := by
    field_simp [hdE, hdL]
    push_cast at hlog
    linarith
  rw [hzero] at hsub
  exact sub_eq_zero.1 hsub

/-- **Automatic balanced-norm deduction for a permutation family of CM-polarized comparisons
(eliminating the explicit norm identity completely):**
strictly generalizes `ConjugateHostEndpoint.scaledReciprocity_hasAxisComparisons_of_perm` from
rational `q • L` polarizations to arbitrary CM polarizations `m • f^* L' = ∑ c, (b c • 𝟙)^* L`! -/
theorem ScaledReciprocity.hasCMPolarizedAxisComparisons_of_perm
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {m_act : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m_act)
    {L : IntermediateField ℚ ℂ} [NumberField L] (le : R.field ≤ L)
    (perm : Equiv.Perm (L →ₐ[ℚ] ℂ)) (π : Equiv.Perm (P.Φ s))
    (m : ℕ) (hm : m ≠ 0) (n : ℕ) (b : Fin (n + 1) → 𝓞 (P.E s))
    (hr : ∑ c : Fin (n + 1), (b c : P.E s) * star (b c : P.E s) ≠ 0)
    (a : P.Φ s → L) (ha : ∀ i, a i ≠ 0)
    (hnorm_orb : ∀ i, |(Algebra.norm ℚ (a (π i)) : ℝ)| = |(Algebra.norm ℚ (a i) : ℝ)|)
    (geom : ∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
      let ρ := emb.comp (IntermediateField.inclusion le)
      let ρ' := (perm emb).comp (IntermediateField.inclusion le)
      let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
      let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
      ∃ f : (Over.pullback (complexBase η)).obj S.principal.group ⟶
          (Over.pullback (complexBase η')).obj S.principal.group,
        ∃ _ : IsAdditive f,
          (letI := S.action
           let X := (Over.pullback (complexBase η)).obj S.principal.group
           let Lη := S.principal.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left
           let Lη' := S.principal.line.pull ((Over.mapPullbackAdj (complexBase η')).counit.app S.principal.group).left
           m • Pic.pull f.left Lη'.picClass =
             ∑ c : Fin (n + 1), Pic.pull (b c • 𝟙 X).left Lη.picClass) ∧
          (R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i 1) = Pi.single (π i) (emb (a i)))
    (i : P.Φ s) :
    R.HasCMPolarizedAxisComparisons i (π i) := by
  set r : P.E s := ∑ c : Fin (n + 1), (b c : P.E s) * star (b c : P.E s)
  let μ (v : P.Φ s) : ℝ := avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ v‖ ^ 2))
  let C (v : P.Φ s) : ℝ :=
    (1 / (Module.finrank ℚ (P.E s) : ℝ)) * Real.log |(Algebra.norm ℚ r : ℝ)| -
      Real.log (m : ℝ) -
      (2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ (a v) : ℝ)|
  have hstep (v : P.Φ s) : μ (π v) - μ v = C v :=
    R.avg_log_scale_sub_of_cmPolarizedHom powers hw le perm m hm
      (Finset.univ : Finset (Fin (n + 1))) Finset.univ_nonempty b hr (a v) (ha v) v (π v) (geom v)
  have hC_inv (t : ℕ) : C ((π ^ t) i) = C i := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hpow : (π ^ (t + 1)) i = π ((π ^ t) i) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hpow]
      dsimp only [C]
      rw [hnorm_orb ((π ^ t) i)]
      exact ih
  let N : ℕ := orderOf π
  have hN_pos : 0 < N := orderOf_pos π
  have htele : ∀ t : ℕ, μ ((π ^ t) i) - μ i = (t : ℝ) * C i := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hpow : (π ^ (t + 1)) i = π ((π ^ t) i) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hpow, Nat.cast_add, Nat.cast_one]
      have hs := hstep ((π ^ t) i)
      rw [hC_inv t] at hs
      linarith
  have h0 : (N : ℝ) * C i = 0 := by
    have h := htele N
    rw [show (π ^ N) i = i by simp [N, pow_orderOf_eq_one], sub_self] at h
    exact h.symm
  have hCi : C i = 0 := (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 hN_pos.ne')
  have hpos_a : 0 < |(Algebra.norm ℚ (a i) : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2
    ((Algebra.norm_ne_zero_iff (R := ℚ)).2 (ha i)))
  have hpos_m : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have hpos_r : 0 < |(Algebra.norm ℚ r : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2
    ((Algebra.norm_ne_zero_iff (R := ℚ)).2 hr))
  have hdL : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hdE : (Module.finrank ℚ (P.E s) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hnorm_eq :
      (|(Algebra.norm ℚ (a i) : ℝ)| ^ 2 * (m : ℝ) ^ Module.finrank ℚ L) ^ Module.finrank ℚ (P.E s) =
        |(Algebra.norm ℚ r : ℝ)| ^ Module.finrank ℚ L := by
    apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
    rw [Real.log_pow, Real.log_pow, Real.log_mul (pow_ne_zero 2 hpos_a.ne')
      (pow_ne_zero _ hpos_m.ne'), Real.log_pow, Real.log_pow]
    dsimp only [C] at hCi
    have hmul : (Module.finrank ℚ (P.E s) : ℝ) * (Module.finrank ℚ L : ℝ) *
        ((1 / (Module.finrank ℚ (P.E s) : ℝ)) * Real.log |(Algebra.norm ℚ r : ℝ)| -
          Real.log (m : ℝ) -
          (2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ (a i) : ℝ)|) = 0 := by
      rw [hCi, mul_zero]
    have hsimp : (Module.finrank ℚ L : ℝ) * Real.log |(Algebra.norm ℚ r : ℝ)| -
        (Module.finrank ℚ (P.E s) : ℝ) * (Module.finrank ℚ L : ℝ) * Real.log (m : ℝ) -
        2 * (Module.finrank ℚ (P.E s) : ℝ) * Real.log |(Algebra.norm ℚ (a i) : ℝ)| = 0 := by
      have h1 : (Module.finrank ℚ (P.E s) : ℝ) * (Module.finrank ℚ L : ℝ) *
          ((1 / (Module.finrank ℚ (P.E s) : ℝ)) * Real.log |(Algebra.norm ℚ r : ℝ)|) =
          (Module.finrank ℚ L : ℝ) * Real.log |(Algebra.norm ℚ r : ℝ)| := by
        field_simp [hdE]
      have h2 : (Module.finrank ℚ (P.E s) : ℝ) * (Module.finrank ℚ L : ℝ) *
          ((2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ (a i) : ℝ)|) =
          2 * (Module.finrank ℚ (P.E s) : ℝ) * Real.log |(Algebra.norm ℚ (a i) : ℝ)| := by
        field_simp [hdL]
      linarith
    push_cast
    linarith
  exact ⟨L, inferInstance, le, perm, m, n, b, a i, hm, ha i, hr, hnorm_eq, geom i⟩

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

end
