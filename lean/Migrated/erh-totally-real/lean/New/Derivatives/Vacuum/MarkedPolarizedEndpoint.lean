import New.Derivatives.Vacuum.ComplexStableProduct
import New.Derivatives.Vacuum.FirstMapVacuumBound
import New.Derivatives.Vacuum.MarkedPolarizedAverage
import New.Derivatives.Vacuum.MarkedScaleEquivariance
import New.Derivatives.Vacuum.MarkedStageConjugation
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Derivatives.Vacuum.YuanZhangStageCyclicIndex
import New.Derivatives.Vacuum.YuanZhangStageIndex

/-!
# End-to-End Polarized-Reciprocity Endpoint Callers for `HasOneSidedConjugateDatum`

Packages `MarkedStageConjugation` (`MarkedPrincipalCMStage.raw_and_detHeight`),
`MarkedPolarizedAverage` (`avg_log_scale_sub_of_polarizedHom`),
`MarkedCoefficientEmbeddings` (`markedCMValues_mem`),
`YuanZhangStageIndex` (`(L2)` `h_idx_of_relIndex_sq_eq_absNorm_prod_diffIdeal`), and
`FirstMapVacuumBound` (`eventually_hasOneSidedConjugateDatum_of_rawShimura`) into clean
eventual-stage `ERH.HasOneSidedConjugateDatum` callers for `carbon-5` and flagship
`ERH.main_of_thetaModel_cubicalSections` (`carbon-7`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

/-- Canonical CM embeddings `P.E s →+* TM.K` extracted from a dual Lie chart via
`MarkedCoefficientEmbeddings.markedCMValues_mem`. -/
def _root_.ERH.IntrinsicWeil.MarkedPrincipalCMStage.cmEmbedding
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x) (τ : P.Φ s) : P.E s →+* TM.K :=
  letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  RingHom.codRestrict (Φ τ) TM.K.toSubring
    (S.geometricChart.markedCMValues_mem S.cm_marked TM.s_upper hw dual τ)

/-- Dot-notation alias for `ERH.IntrinsicWeil.MarkedPrincipalCMStage.cmEmbedding`. -/
abbrev MarkedPrincipalCMStage.cmEmbedding
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x) (τ : P.Φ s) : P.E s →+* TM.K :=
  ERH.IntrinsicWeil.MarkedPrincipalCMStage.cmEmbedding S hw dual τ

/-- **Automatic diagonalization of the CM Lie action matrices from a dual Lie chart:**
`m a = Matrix.diagonal (fun τ ↦ S.cmEmbedding hw dual τ a)` follows unconditionally from
`MarkedCoefficientEmbeddings.markedCMColumn` and injectivity of `TM.K.val`. -/
theorem MarkedPrincipalCMStage.cmEmbedding_matrix_eq
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    (a : 𝓞 (P.E s)) :
    m a = Matrix.diagonal (fun τ ↦ S.cmEmbedding hw dual τ (a : P.E s)) := by
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  ext j i
  have hcol := S.geometricChart.markedCMColumn S.cm_marked TM.s_upper hw dual a i j
  by_cases hij : j = i
  · subst hij
    simpa [Matrix.diagonal_apply_eq, ERH.IntrinsicWeil.MarkedPrincipalCMStage.cmEmbedding] using hcol
  · simpa [Matrix.diagonal_apply_ne _ hij, hij] using hcol

/-- **Automatic `𝓞 (P.E s)`-stability of `lieLattice S.principal.group w` from a dual Lie chart**
(combining `cmEmbedding_matrix_eq` with `MarkedScaleEquivariance.lieLattice_stable_of_diagonal_isLieChart`). -/
theorem MarkedPrincipalCMStage.lieLattice_stable
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    (a : 𝓞 (P.E s)) (x : P.Φ s → TM.K) (hx : x ∈ Arakelov.lieLattice S.principal.group w) :
    (fun τ ↦ S.cmEmbedding hw dual τ (a : P.E s) * x τ) ∈
      Arakelov.lieLattice S.principal.group w := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  exact ERH.MarkedScaleEquivariance.lieLattice_stable_of_diagonal_isLieChart hw
    (fun b τ ↦ S.cmEmbedding hw dual τ (b : P.E s)) (S.cmEmbedding_matrix_eq hw dual) a x hx

private theorem signedCharts_point_zero_mpe {L F : Type} [Field L] [Field F] [CMType F] [WeilData F]
    {σ : L →+* ℂ} {N : CubicalFibreModel (Spec (of (𝓞 L)))}
    (C : SignedCharts σ N F) : C.point 0 = complexBase σ ≫ N.origin := by
  let π : Over.mk (complexBase σ) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase σ)
  have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ N.group) = 0 := by simp
  change (C.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ N.group)).left
  rw [map_zero, h]

/-- **Unconditional `New.Arakelov.HasHeight S.principal.group` from `(S, powers, hw, dual)`:**
Constructs diagonal period data `IsPeriodDatum S.principal.group w η (Matrix.diagonal (t η)) 1`
at every embedding `η : TM.K →+* ℂ` via `markedConjugateSections_of_embeddingCharts` +
`HasMarkedConjugateSections.exists_periodTable`, discharging `HasHeight` via
`HeightWithoutEmbedding.hasHeight_of_isPeriodDatum` with ZERO projectivity assumption on `D₀`! -/
theorem MarkedPrincipalCMStage.hasHeight
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x) :
    Arakelov.HasHeight S.principal.group := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  let Q (η : TM.K →ₐ[ℚ] ℂ) := (S.reciprocityWeil powers hw dual η.toRingHom).signed
    (S.reciprocityWeil_signedDivisor powers hw dual η.toRingHom)
  let B (η : TM.K →ₐ[ℚ] ℂ) := (Q η).embeddingChart
  have hB (η : TM.K →ₐ[ℚ] ℂ) : letI := (B η).weil; (B η).fibre.IsCMMarked := (Q η).cm
  obtain ⟨_, marked⟩ := ERH.IntrinsicWeil.markedConjugateSections_of_embeddingCharts (TM := TM)
    S.geometricChart S.cm_marked powers.relativeDimension hw dual B hB
  have hU : LandsIn (S.geometricChart.chart.point 0) U := by
    rw [signedCharts_point_zero_mpe S.geometricChart.chart]
    exact hw.zero_landsIn (Arakelov.specMap_comp_genericBase TM.K.val.toRingHom)
  obtain ⟨t, ht, -, hp⟩ := marked.exists_periodTable w hU dual
  let : ModuleObj ℤ S.principal.group := New.instModuleObjInt
  have hw_int : IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w
      (fun n : ℤ ↦ m (n : 𝓞 (P.E s))) := hw.restrictInt S.action
  refine Arakelov.hasHeight_of_isPeriodDatum powers.relativeDimension hw_int
    (P := fun η ↦ Matrix.diagonal (t (RingHom.equivRatAlgHom TM.K ℂ η)))
    (fun η ↦ by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ ↦ ht _ i)
    (κ := fun _ ↦ 1) (fun _ ↦ one_pos) hp

/-- **Automatic stage Faltings height equality from ONE complex additive stable-product
isomorphism (ZERO `HasHeight`, ZERO `HasProjEmbedding` on `D₀`):**
Combines our unconditional `MarkedPrincipalCMStage.hasHeight` with `carbon-4`'s Wave 6
`ERH.BottomCMModelFamily.faltingsHeight_eq_finrank_mul_of_complex_stableProductIso`. -/
theorem MarkedPrincipalCMStage.faltingsHeight_eq_of_complex_stableProductIso
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (M_bot : ERH.BottomCMModelFamily P)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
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
    TM.K.val.toRingHom σ_bot (S.hasHeight powers hw dual)
    (New.IsGroupBaseChange.toInt
      (New.Variety.isGroupBaseChange_counit (O := ℤ) (A := S.principal.group)
        (Arakelov.complexBase TM.K.val.toRingHom)))
    (New.IsGroupBaseChange.toInt
      (New.Variety.isGroupBaseChange_counit (O := ℤ) (A := M_bot.A P.vacuumBottomCMType)
        (Arakelov.complexBase σ_bot)))
    hm_pow e_prod

end ERH.VacuumDescent.CubicalFibreModel

namespace ERH.IntrinsicWeil

/-- **End-to-end polarized-reciprocity eventual-stage `HasOneSidedConjugateDatum` caller:**
Eliminates `F`, `μ_emb`, `hμ_const`, `hμ_det`, `RawOneSidedCMThetaConjugation`, conjugate `WeilData`,
conjugate `GeometricFibreChart`, and quadratic origin basis `hq` in ONE theorem, producing
`∃ s₀, ∀ s ≥ s₀, ERH.HasOneSidedConjugateDatum P s (TM s).s_upper` directly for `carbon-5` and
flagship `ERH.main_of_thetaModel_cubicalSections` (`carbon-7`). -/
theorem eventually_hasOneSidedConjugateDatum_of_polarizedReciprocity
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (law : ∀ s : ℕ, (D₀ s).line.picClass.ParallelogramLaw)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model (law s)) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) (law s))).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let M := (D₀ s).model (law s)
      let div := (powers s).signedDivisor (lat s) (law s)
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law s, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (Arakelov.genericBase T.K) U w m)
          (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
            (fun p ↦ T.s_upper p.1 * x p.1) = x),
          (∀ i : P.Φ s, (Pi.single i 1 : P.Φ s → T.K) ∈ Arakelov.lieLattice M.group w) ∧
          (2 * Real.log ((Submodule.span (𝓞 T.K) (Set.range fun i : P.Φ s ↦
            (Pi.single i 1 : P.Φ s → T.K))).toAddSubgroup.relIndex
              (Arakelov.lieLattice M.group w).toAddSubgroup : ℝ) / Module.finrank ℚ T.K =
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
          (Arakelov.faltingsHeight M.group =
            (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType) ∧
          ∃ i₀ : P.Φ s, ∀ j : P.Φ s,
            ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (inc : T.K ≤ L)
              (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (q : ℕ) (a : L),
              q ≠ 0 ∧ a ≠ 0 ∧ |(Algebra.norm ℚ a : ℝ)| ^ 2 = (q : ℝ) ^ Module.finrank ℚ L ∧
              ∀ emb : L →ₐ[ℚ] ℂ,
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
                    Pi.single j (emb a)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  have atStage (s : ℕ) : ∃ μ : ((TM s).K →ₐ[ℚ] ℂ) → P.Φ s → ℝ, s₁ ≤ s →
      (∀ i, avgOverComplexEmbs (TM s).K (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
      RawOneSidedCMThetaConjugation P s (TM s).s_upper (TM s).K μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨action, cm, U, w, m, hw, dual, integ, index_eq, stage, i₀, rows⟩ := h_geom s hs
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨D₀ s, action, law s, u s, lat s, cm, (powers s).signedDivisor (lat s) (law s)⟩
      let t (η : (TM s).K →ₐ[ℚ] ℂ) := (S.reciprocityWeil (powers s) hw dual η.toRingHom).scale
      let μ η i := Real.log (‖t η i‖ ^ 2)
      obtain ⟨_, raw, det⟩ := S.raw_and_detHeight (powers s) (hvac s) M_bot
        hw dual integ index_eq stage
      have same (j : P.Φ s) : avgOverComplexEmbs (TM s).K (fun η ↦ μ η j) =
          avgOverComplexEmbs (TM s).K (fun η ↦ μ η i₀) := by
        obtain ⟨L, _, inc, r, q, a, hq, ha, norm, geom⟩ := rows j
        have h := S.avg_log_scale_sub_of_polarizedHom (powers s) hw dual inc r q hq a ha i₀ j geom
        have arith := congrArg Real.log norm
        rw [Real.log_pow, Real.log_pow] at arith
        have normlog : 2 / (Module.finrank ℚ L : ℝ) * Real.log |(Algebra.norm ℚ a : ℝ)| = Real.log q := by
          have pos : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
          field_simp [pos]
          simpa only [Nat.cast_ofNat, mul_comm] using arith
        rw [normlog, sub_self] at h
        exact sub_eq_zero.mp h
      exact ⟨μ, fun _ ↦ ⟨fun i ↦
        ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
          P s M_bot hAvg μ (fun i j ↦ (same i).trans (same j).symm) det i, raw⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose μ hμ using atStage
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM)
    (fun s ↦ (TM s).K) μ (fun s hs ↦ (hμ s hs).1) (fun s hs ↦ (hμ s hs).2)

/-- **Combined `(L1) + (L2)` + polarized-reciprocity eventual-stage `HasOneSidedConjugateDatum`
caller:**
In addition to eliminating `F, μ_emb, hμ_const, hμ_det, RawOneSidedCMThetaConjugation`, conjugate
`WeilData`/`GeometricFibreChart`, and `hq`, this theorem ALSO eliminates `stageDiscrCorrection` via
`ERH.MarkedCotangent.h_idx_of_relIndex_sq_eq_absNorm_prod_diffIdeal` using the canonical CM
embeddings `MarkedPrincipalCMStage.cmEmbedding` extracted automatically from `markedCMValues_mem`. -/
theorem eventually_hasOneSidedConjugateDatum_of_polarizedReciprocity_L1
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (law : ∀ s : ℕ, (D₀ s).line.picClass.ParallelogramLaw)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model (law s)) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) (law s))).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let M := (D₀ s).model (law s)
      let div := (powers s).signedDivisor (lat s) (law s)
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law s, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (Arakelov.genericBase T.K) U w m)
          (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
            (fun p ↦ T.s_upper p.1 * x p.1) = x),
          (∀ i : P.Φ s, (Pi.single i 1 : P.Φ s → T.K) ∈ Arakelov.lieLattice M.group w) ∧
          (((Submodule.span (𝓞 T.K) (Set.range fun i : P.Φ s ↦
            (Pi.single i 1 : P.Φ s → T.K))).toAddSubgroup.relIndex
              (Arakelov.lieLattice M.group w).toAddSubgroup) ^ 2 =
            Ideal.absNorm (∏ τ₁ : P.Φ s, ∏ τ₂ ∈ Finset.univ.erase τ₁,
              ERH.MarkedCotangent.diffIdeal
                (MarkedPrincipalCMStage.cmEmbedding S hw dual τ₁)
                (MarkedPrincipalCMStage.cmEmbedding S hw dual τ₂))) ∧
          (Arakelov.faltingsHeight M.group =
            (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType) ∧
          ∃ i₀ : P.Φ s, ∀ j : P.Φ s,
            ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (inc : T.K ≤ L)
              (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (q : ℕ) (a : L),
              q ≠ 0 ∧ a ≠ 0 ∧ |(Algebra.norm ℚ a : ℝ)| ^ 2 = (q : ℝ) ^ Module.finrank ℚ L ∧
              ∀ emb : L →ₐ[ℚ] ℂ,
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
                    Pi.single j (emb a)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  refine eventually_hasOneSidedConjugateDatum_of_polarizedReciprocity TM D₀ law u lat powers hvac
    M_bot hAvg (s₁ := s₁) fun s hs ↦ ?_
  obtain ⟨action, cm, U, w, m, hw, dual, integ, hL1, stage, i₀, rows⟩ := h_geom s hs
  let S : MarkedPrincipalCMStage P s (TM s).K :=
    ⟨D₀ s, action, law s, u s, lat s, cm, (powers s).signedDivisor (lat s) (law s)⟩
  refine ⟨action, cm, U, w, m, hw, dual, integ, ?_, stage, i₀, rows⟩
  exact ERH.MarkedCotangent.h_idx_of_relIndex_sq_eq_absNorm_prod_diffIdeal P s
    (MarkedPrincipalCMStage.cmEmbedding S hw dual) (fun _ _ ↦ rfl) _ hL1

/-- **Unified T10 + T7 + T4 eventual-stage `HasOneSidedConjugateDatum` caller:**
Simultaneously eliminates ALL of:
* `cube_fib` & `law : ParallelogramLaw` (via `carbon-22` `MarkedThetaPowersCube`),
* `F`, `μ_emb`, `hμ_const`, `hμ_det`, `RawOneSidedCMThetaConjugation`, conjugate `WeilData`,
  conjugate `GeometricFibreChart`, `hq`, and `HasMarkedConjugateCharts` (via `erh-23`
  `MarkedStageConjugation` + `MarkedPolarizedAverage`),
* `embE`, `hm`, `h_stable`, `stageDiscrCorrection`, and manual `(L1)` index arithmetic (via
  `cmEmbedding` + `lieLattice_stable` + `carbon-4` Wave 7 `h_idx_of_separatingRows`), AND
* `HasHeight`, `HasProjEmbedding`, and `faltingsHeight` equality (via unconditional
  `MarkedPrincipalCMStage.hasHeight` + `faltingsHeight_eq_of_complex_stableProductIso`)! -/
theorem eventually_hasOneSidedConjugateDatum_of_polarizedReciprocity_separatingRows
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
          (hw : letI := action; IsLieChart (D₀ s).group (Arakelov.genericBase T.K) U w m)
          (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
            (fun p ↦ T.s_upper p.1 * x p.1) = x),
          (∀ (τ : P.Φ s) (y : T.K),
            Pi.single τ y ∈ Arakelov.lieLattice M.group w ↔
              y ∈ (algebraMap (𝓞 T.K) T.K).range) ∧
          (∀ Q : Ideal (𝓞 T.K), Q.IsMaximal →
            ERH.MarkedCotangent.HasSeparatingRowsAt
              (S.cmEmbedding hw dual) (Arakelov.lieLattice M.group w)
              (S.lieLattice_stable hw dual) Q) ∧
          (∃ (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ) (m_pow : ℕ) (_ : 0 < m_pow)
            (e_prod :
              Arakelov.iterProd ((Over.pullback (Arakelov.complexBase T.K.val.toRingHom)).obj M.group)
                (m_pow - 1) ≅
              Arakelov.iterProd ((Over.pullback (Arakelov.complexBase σ_bot)).obj (M_bot.A P.vacuumBottomCMType))
                (Module.finrank P.F (P.E s) * m_pow - 1)),
            IsAdditive e_prod.hom) ∧
          ∃ i₀ : P.Φ s, ∀ j : P.Φ s,
            ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (inc : T.K ≤ L)
              (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (q : ℕ) (a : L),
              q ≠ 0 ∧ a ≠ 0 ∧ |(Algebra.norm ℚ a : ℝ)| ^ 2 = (q : ℝ) ^ Module.finrank ℚ L ∧
              ∀ emb : L →ₐ[ℚ] ℂ,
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
                    Pi.single j (emb a)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  let law : ∀ s : ℕ, (D₀ s).line.picClass.ParallelogramLaw := fun s ↦
    (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
  refine eventually_hasOneSidedConjugateDatum_of_polarizedReciprocity TM D₀ law u lat powers hvac
    M_bot hAvg (s₁ := s₁) fun s hs ↦ ?_
  obtain ⟨action, cm, U, w, m, hw, dual, h_eig, h_rows, ⟨σ_bot, m_pow, hm_pow, e_prod, he_prod⟩,
    i₀, rows⟩ := h_geom s hs
  let S : MarkedPrincipalCMStage P s (TM s).K :=
    ⟨D₀ s, action, law s, u s, lat s, cm, (powers s).signedDivisor (lat s) (law s)⟩
  have h_fg : (Arakelov.lieLattice (D₀ s).group w).FG := by
    let : ModuleObj (𝓞 (P.E s)) (D₀ s).group := action
    exact Arakelov.lieLattice_fg (powers s).relativeDimension hw
  have h_integ : ∀ i : P.Φ s, (Pi.single i 1 : P.Φ s → (TM s).K) ∈ Arakelov.lieLattice (D₀ s).group w :=
    fun i ↦ (h_eig i 1).2 ⟨1, map_one _⟩
  have h_idx : 2 * Real.log ((Submodule.span (𝓞 (TM s).K) (Set.range fun i : P.Φ s ↦
      (Pi.single i 1 : P.Φ s → (TM s).K))).toAddSubgroup.relIndex
        (Arakelov.lieLattice (D₀ s).group w).toAddSubgroup : ℝ) / Module.finrank ℚ (TM s).K =
      ERH.MarkedCotangent.stageDiscrCorrection P s :=
    ERH.MarkedCotangent.h_idx_of_separatingRows P s (S.cmEmbedding hw dual) (fun _ _ ↦ rfl)
      (Arakelov.lieLattice (D₀ s).group w) h_fg (S.lieLattice_stable hw dual) h_rows h_eig
  have h_stage : Arakelov.faltingsHeight (D₀ s).group =
      (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType :=
    S.faltingsHeight_eq_of_complex_stableProductIso (powers s) M_bot hw dual σ_bot hm_pow e_prod
      he_prod
  exact ⟨action, cm, U, w, m, hw, dual, h_integ, h_idx, h_stage, i₀, rows⟩

end ERH.IntrinsicWeil

end
