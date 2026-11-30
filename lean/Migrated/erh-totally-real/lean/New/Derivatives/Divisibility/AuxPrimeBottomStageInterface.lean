import New.Derivatives.Divisibility.AuxPrimeCanonicalBlocks
import New.Derivatives.Divisibility.AuxPrimeOriginDisk
import New.Derivatives.Divisibility.MarkedStageExitChart
import New.Derivatives.Vacuum.CanonicalStageHeightSum
import New.Reduction.PhysicalArithmeticOriginAtlas

/-!
# Primitive Marked-Coordinate & Bottom-Stage Signed-Disk Interface at `p = P.d`

Standalone production helper on `origin/erh-params` for `erh-20` and `carbon-23` on the exact
physical realization `R := (ERH.JointStageRealization.exists_physical P s).choose` and canonical
bottom stage `ERH.canonicalCMStage P s` (zero edits to any existing file, reusing
`AuxPrimeOriginDisk.norm_splitWildExitScale_at_d`):

1. **Primitive Marked Jacobian & Unit Determinant at `p = P.d`
   (`physical_aux_primitive_jacobian_and_unit_det_at_d`):**
   combines `ERH.canonicalCMStage_physicalMarkedAxes`, `StageMarkedTangentDescent.lean`, and
   `CanonicalStageHeightSum.all_properties_of_chartStage_hasPrimitiveMarkedAxes` to supply
   `ERH.HasPrimitiveMarkedAxes` on both `R.chartStage` and `R.modelStage`, all-prime entry
   integrality, all-prime 1D column primitivity, AND **`‖det (jac X)‖ = 1` at the ramified
   auxiliary prime `p = P.d`** (strengthening `PhysicalArithmeticOriginAtlas.physicalJacobian`
   from unramified primes to `p = P.d`).
2. **All-Place `p = P.d` Signed Étale Chart on `R.modelStage`
   (`exists_modelStage_signedEtaleChart_at_d`):**
   standalone extraction of the affine étale origin chart `(V, z, hV, hz, hzero, x, hx, i₀)` over
   `Spec (embValRing (p := P.d))` reading `chartParam z β x j = (R.model.X j).map α`, integral CM
   endomorphisms, normalized `U` reading, AND `(bounds, units, unit_det)` at `p = P.d` (without
   modifying `CMCartierMarkedStage.lean`).
3. **Canonical Bottom-Stage Signed Exit Chart & Arbitrary-Radius Signed Disk
   (`bottomStage_hasSignedExitChart`, `exists_bottomStage_auxSignedDisk`,
   `exists_bottomStage_auxSignedDisk_of_originIdx`):**
   establishes `HasSignedExitChart` directly on `(physicalIntegralModel P s).stage` at EVERY prime
   `p` (including `p = P.d`), and for EVERY complex tuple `r : P.Φ s → ℂ` dominated by the
   auxiliary Cartier radii `P.d ^ (-numer / denom)`, supplies the exact bottom-stage signed disk
   `(i₀, B, D)` on `(ERH.canonicalCMStage P s).chart` (`‖ιₚ (G₀.chart.basis 0 i₀)‖ = 1`, `LandsIn`,
   and `ReadsTaylor`), specializing to `i₀ = ERH.canonicalCMStage_originIdx P s` and
   `B = rename (fun j ↦ (j, ())) (R.model.U.map R.model.K.val.toRingHom)` (`constantCoeff B = 1`)
   on the origin chart retained by the physical factory.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat NumberField MvPowerSeries
open New New.Space New.Variety New.MarkedFrame New.Arakelov
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical MonoidalCategory

namespace ERH.AuxPrimeBottom

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

/-! ## §1. Primitive Marked Jacobian & Unit Determinant at `p = P.d` -/

/-- On `R := (ERH.JointStageRealization.exists_physical P s).choose`, the physical marked axes
satisfy `ERH.HasPrimitiveMarkedAxes` on both `R.chartStage` and `R.modelStage`, with all-prime
entry integrality, all-prime 1D column primitivity, AND **`‖det (jac X)‖ = 1` at `p = P.d`**
(even though `P.d` ramifies in `P.E s`). -/
theorem physical_aux_primitive_jacobian_and_unit_det_at_d
    (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let R := (ERH.JointStageRealization.exists_physical P s).choose
    ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper ∧
    ERH.HasPrimitiveMarkedAxes R.modelStage R.model.s_upper ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i j : P.Φ s),
      ‖ιₚ (R.model.K.val (coeff (Finsupp.single j 1) (R.model.X i)))‖ ≤ 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (j : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ (R.model.K.val (coeff (Finsupp.single j 1) (R.model.X i)))‖ = 1) ∧
    ‖(ιₚ.comp R.model.K.val.toRingHom)
      (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (R.model.X i)).det‖ = 1 := by
  intro R
  have haxes : R.model.s_upper = (physicalPrimitiveCoordinates P s).scale :=
    (ERH.JointStageRealization.exists_physical P s).choose_spec.axes
  have hprim_chart : ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper := by
    rw [haxes]
    exact ERH.canonicalCMStageOver_physicalMarkedAxes P s R.chartField R.le_chartField
  have hprim_model : ERH.HasPrimitiveMarkedAxes R.modelStage R.model.s_upper :=
    hprim_chart.of_canonicalCMStageOver_le R.le_chartField R.chartField_le_modelK
  obtain ⟨-, hint, hprim, -, -, -, -, hdet_q1⟩ :=
    ERH.CanonicalHeightSum.all_properties_of_chartStage_hasPrimitiveMarkedAxes R hprim_chart
  have hdet_d := hdet_q1 P.d (P.d_prime.coprime_iff_not_dvd.1 (P.coprime_q₁_d s).symm)
  refine ⟨hprim_chart, hprim_model, hint, hprim, ?_⟩
  exact hdet_d

/-- **Standalone all-place signed étale origin chart on `R.modelStage` at `p = P.d`:**
extracts `(V, z, hV, hz, hzero, x, hx, i₀)` over `Spec (embValRing (p := P.d))` reading
`chartParam z β x j = (R.model.X j).map α`, integral CM endomorphisms, normalized `U` reading,
entry integrality (`≤ 1`), 1D column primitivity (`∃ i, = 1`), AND **`‖det (jac)‖ = 1` at `p = P.d`**
without modifying `CMCartierMarkedStage.lean`. -/
theorem exists_modelStage_signedEtaleChart_at_d
    (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let R := (ERH.JointStageRealization.exists_physical P s).choose
    let S := R.modelStage
    let par := S.parallelogram
    let powers := R.modelStage_powers
    let A := (Over.pullback (integralBase R.model.K.val.toRingHom P.d)).obj S.principal.group
    let U := ERH.ThetaModel.principalCartierUniformisation S.principal S.uniformisation P.d
    let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.model.K.val.toRingHom)
      (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
      (powers.signedDivisor S.lattice par)
    let β := New.Parameters.embValRingToValRingCp (p := P.d)
    ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left, V))
      (_ : IsAffineOpen V) (_ : IsEtaleChart A.hom V z)
      (_ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := P.d))))) ⟶ A).left V)
      (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left)
      (_ : IsTaylorPoint (fun w ↦ atGeneric U.expMap (R.model.s_upper * w)) x)
      (_ : ∀ j, chartParam z β x j = (R.model.X j).map (ιₚ.comp R.model.K.val.toRingHom))
      (_ : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s),
        ∃ g : MvPowerSeries (P.Φ s) (valRingCp P.d),
          rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (chartParam z β x τ) =
            (seriesToCp g).subst (chartParam z β x))
      (_ : ∀ i j : P.Φ s, ‖coeff (Finsupp.single j 1) (chartParam z β x i)‖ ≤ 1)
      (_ : ∀ j : P.Φ s, ∃ i : P.Φ s, ‖coeff (Finsupp.single j 1) (chartParam z β x i)‖ = 1)
      (_ : ‖(Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (chartParam z β x i)).det‖ = 1)
      (i₀ : (S.principal.model par).chart)
      (_ : LandsIn (integralZero (A := A) β ≫
          ((Over.mapPullbackAdj (integralBase R.model.K.val.toRingHom P.d)).counit.app S.principal.group).left)
        ((S.principal.model par).line.opens i₀)),
      ∀ v, alongLine v (R.model.U.map R.model.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (R.model.s_upper j.1 * v j.1)) i₀ /
          C_sc.basis 0 i₀) := by
  intro R S par powers A U C_sc β
  obtain ⟨V, z, hV, hz, hzero, x, hx, hchart_eq, hend, i₀, hi₀, hU, _⟩ :=
    ERH.ThetaModel.exists_modelStage_signedChart_of_jointStageRealization (p := P.d) R
  -- Primitivity & unit Jacobian determinant at `p = P.d` from Theorem 1.
  obtain ⟨-, -, hint, hprim, hdet_d⟩ := physical_aux_primitive_jacobian_and_unit_det_at_d P s
  have hbounds (i j : P.Φ s) : ‖coeff (Finsupp.single j 1) (chartParam z β x i)‖ ≤ 1 := by
    rw [hchart_eq i, coeff_map]; exact hint P.d i j
  have hunits (j : P.Φ s) : ∃ i : P.Φ s, ‖coeff (Finsupp.single j 1) (chartParam z β x i)‖ = 1 := by
    obtain ⟨i, hi⟩ := hprim P.d j
    exact ⟨i, by rw [hchart_eq i, coeff_map]; exact hi⟩
  have hdet_cp : ‖(Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (chartParam z β x i)).det‖ = 1 := by
    have hmat : (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (chartParam z β x i)) =
        (ιₚ.comp R.model.K.val.toRingHom).mapMatrix
          (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (R.model.X i)) := by
      ext i j
      change coeff (Finsupp.single j 1) (chartParam z β x i) =
        (ιₚ.comp R.model.K.val.toRingHom) (coeff (Finsupp.single j 1) (R.model.X i))
      rw [hchart_eq i, coeff_map]
    rw [hmat, ← RingHom.map_det]
    exact hdet_d
  exact ⟨V, z, hV, hz, hzero, x, hx, hchart_eq, hend, hbounds, hunits, hdet_cp, i₀, hi₀, hU⟩

/-! ## §2. Canonical Bottom-Stage Signed Exit Chart & Arbitrary-Radius Signed Disk -/

/-- The canonical bottom stage `(physicalIntegralModel P s).stage` carries `HasSignedExitChart`
at EVERY prime `p` (in particular at `p = P.d`) along the physical scale `R.model.s_upper`. -/
theorem bottomStage_hasSignedExitChart
    (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let R := (ERH.JointStageRealization.exists_physical P s).choose
    (physicalIntegralModel P s).stage.HasSignedExitChart p R.model.s_upper := by
  intro R
  let G₀ := (physicalIntegralModel P s).stage
  let := G₀.action
  have haxes : R.model.s_upper = (physicalPrimitiveCoordinates P s).scale :=
    (ERH.JointStageRealization.exists_physical P s).choose_spec.axes
  have hLie (j : P.Φ s × Unit) :
      IsIntegralLieVector (G₀.overPlace p).choose (Pi.single j (R.model.s_upper j.1)) := by
    rcases j with ⟨τ, ⟨⟩⟩
    rw [haxes]
    exact physicalIntegralModel_localLieVectors P s p τ
  exact G₀.exists_signedExitDisk_of_integralLieVectors p R.model.s_upper R.model.hs_upper_ne hLie
    ((smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback G₀.principal.group.hom
        (integralBase (physicalIntegralModel P s).F.val.toRingHom p))
      (ERH.canonicalCMStage_powers P s).relativeDimension)

/-- The distinguished arithmetic frame has normalized constant term and reads the
signed disk at every tuple dominated by the auxiliary Cartier radii. -/
theorem exists_bottomStage_auxSignedDisk_of_originIdx
    (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (r : P.Φ s → ℂ)
    (hr : ∀ τ : P.Φ s, ‖ιₚ (r τ)‖ ≤
      (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s))) :
    let R := (ERH.JointStageRealization.exists_physical P s).choose
    let G₀ := ERH.canonicalCMStage P s
    let i₀ := ERH.canonicalCMStage_originIdx P s
    let B : MvPowerSeries (P.Φ s × Unit) ℂ :=
      rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map R.model.K.val.toRingHom)
    constantCoeff B = 1 ∧
    B.map ιₚ = rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)) ∧
    ∃ D : IntegralMarkedDisk P.d (fun z : P.Φ s × Unit → ℂ ↦
        (G₀.chart.integralChartPoint (p := P.d) (fun q ↦ (r q.1 * R.model.s_upper q.1) * z q)).left),
      LandsIn (D.point ≫ (chartProjection (σ := (ERH.canonicalCMStageField P s).val.toRingHom)
        (M := G₀.principal.model G₀.parallelogram) (p := P.d)).left) (G₀.principal.line.opens i₀) ∧
      ReadsTaylor (B.rescale (fun q ↦ r q.1))
        (fun z ↦ G₀.chart.basis (fun q ↦ (r q.1 * R.model.s_upper q.1) * z q) i₀) := by
  intro R G₀ i₀ B
  obtain ⟨D, inside, reads, _⟩ := ERH.JointStageRealization.physicalSignedExitDisk P s P.d r
    (fun j ↦ (hr j).trans_eq (AuxPrimeOriginDisk.norm_splitWildExitScale_at_d P s j).symm)
  refine ⟨?_, ?_, D, inside, reads⟩
  · have value := congrArg PowerSeries.constantCoeff ((ERH.JointStageRealization.physicalFrame_reading P s).2 0)
    change PowerSeries.constantCoeff (alongLine 0 (R.model.U.map R.model.K.val.toRingHom)) = _ at value
    rw [constantCoeff_alongLine, constantCoeff_taylorAtZero] at value
    rw [show B = _ from rfl, constantCoeff_rename, value]
    simpa only [Pi.zero_apply, mul_zero, Pi.zero_def] using (ERH.JointStageRealization.physicalFrame_reading P s).1
  · dsimp only [B]
    rw [← rename_map, MvPowerSeries.map_map]

/-- **Canonical bottom-stage signed disk (`ERH.canonicalCMStage P s`) at `p = P.d`:**
for EVERY complex tuple `r : P.Φ s → ℂ` dominated by the auxiliary Cartier radii, directly supplies
the exact `(i₀, B, D)` triple required by `SignedCharts.HasCanonicalAuxBasis` on
`(ERH.canonicalCMStage P s).chart`, with `B` equal to the unit-norm constant `G₀.chart.basis 0 i₀`
times `rename (fun j ↦ (j, ())) (R.model.U.map R.model.K.val.toRingHom)`! -/
theorem exists_bottomStage_auxSignedDisk
    (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (r : P.Φ s → ℂ)
    (hr : ∀ τ : P.Φ s, ‖ιₚ (r τ)‖ ≤
      (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s))) :
    let R := (ERH.JointStageRealization.exists_physical P s).choose
    let G₀ := ERH.canonicalCMStage P s
    ∃ (i₀ : G₀.principal.chart)
      (B : MvPowerSeries (P.Φ s × Unit) ℂ)
      (D : IntegralMarkedDisk P.d (fun z : P.Φ s × Unit → ℂ ↦
        (G₀.chart.integralChartPoint (p := P.d) (fun q ↦ (r q.1 * R.model.s_upper q.1) * z q)).left)),
      ‖ιₚ (G₀.chart.basis 0 i₀)‖ = 1 ∧
      B = C (G₀.chart.basis 0 i₀) *
        rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map R.model.K.val.toRingHom) ∧
      B.map ιₚ = C (ιₚ (G₀.chart.basis 0 i₀)) *
        rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)) ∧
      LandsIn (D.point ≫ (chartProjection (σ := (ERH.canonicalCMStageField P s).val.toRingHom)
        (M := G₀.principal.model G₀.parallelogram) (p := P.d)).left) (G₀.principal.line.opens i₀) ∧
      ReadsTaylor (B.rescale (fun q ↦ r q.1))
        (fun z ↦ G₀.chart.basis (fun q ↦ (r q.1 * R.model.s_upper q.1) * z q) i₀) := by
  intro R G₀
  let i := ERH.canonicalCMStage_originIdx P s
  let B := rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map R.model.K.val.toRingHom)
  obtain ⟨_, mapped, D, inside, reads⟩ := exists_bottomStage_auxSignedDisk_of_originIdx P s r hr
  have basis : G₀.chart.basis 0 i = 1 := ERH.canonicalCMStage_originIdx_basis P s
  refine ⟨i, B, D, ?_, ?_, ?_, inside, reads⟩
  · rw [basis, map_one, norm_one]
  · rw [basis, map_one, one_mul]
  · rw [basis, map_one, map_one, one_mul]
    exact mapped

end ERH.AuxPrimeBottom

end
