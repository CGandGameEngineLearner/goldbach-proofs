import New.Derivatives.Divisibility.AuxPrimeCanonicalBlocks
import New.Derivatives.Divisibility.CMCartierMarkedStage
import New.Derivatives.Divisibility.MarkedStageExitChart
import New.Derivatives.Divisibility.SplitWildCubicalDisk
import New.Derivatives.Vacuum.CanonicalStageHeightSum
import New.Derivatives.Vacuum.ConjugateAssembly
import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.MarkedLieReading
import New.Derivatives.Vacuum.MarkedStageEtalePresentation
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Derivatives.Vacuum.PhysicalHalfIdealSignedStage
import New.Derivatives.Vacuum.PhysicalIntegralCube
import New.Derivatives.Vacuum.VacuumFromOneStage

/-!
# Lane D Master Divisibility Assembly (`h_div`) on the Canonical `MarkedPrincipalCMStage`

Assembles ALL FOUR live divisibility fields (`markedSections`, `cmField_bounds`, `rankOneForm_at_d`,
`splitWild_rows`) on the canonical physical `MarkedPrincipalCMStage` family carried by the flagship
endpoint `ERH.main_of_thetaModel_cubicalSections` (`EndpointInputs.lean`), consuming each Lane D
producer in live proof terms while preserving:

1. **Corrected discriminant denominator `P.markedDiscrClearer`** (`C/END-11`, `markedSections`):
   consumes `MarkedLieReading.integralLieReadings_of_globalProjectivePower_and_integralTangents` +
   `MarkedStageEtalePresentation.markedEndpointSections_of_integralLieReadings` →
   `ERH.ThetaModel.norm_jet_rescale_markedDiscrClearer` (`PhysicalEndpointJets.lean`);
2. **Good-prime CM Cartier bounds** (`C/END-12..15`, `cmField_bounds`, all residue degrees
   `f_w ≥ 1`): consumes `carbon-2`'s
   `CMCartierMarkedStage.HasCMCartierBounds.of_markedStage_integralTangents` (`0f30d657d15`,
   ZERO `hcomp`, ZERO triple point, ZERO `h₁`, ZERO `htan`, ZERO fixed-`V` pole obstruction)
   → `ERH.ThetaModel.HasCMCartierBounds.cmField_inputs` (`CubicalOrigin.lean`);
3. **Auxiliary norm-prime rank-one form at `p = P.d`** (`C/END-17`, `rankOneForm_at_d`):
   consumes `carbon-23`'s `SignedCharts.HasCanonicalAuxBasis.rankOneForm`
   (`AuxPrimeCanonicalBlocks.lean`) → `AuxPrimeRankOneForm.weightedSchur_at_d`
   (`AuxPrimePhysicalFrame.lean`);
4. **Reading-dependent & JR-002 G6 asymmetric fixed-support `p ∣ P.q₁ s` bound** (`C/END-16`,
   `splitWild_rows`): the integral marked tangents give the signed origin disk in
   `G.HasSplitWildOriginDisk` at each reading. The stage's
   `norm_schurJet_le_of_splitWildOriginDisk` uses it at ordinary and nonordinary readings.

Exposes the **SINGLE** canonical-stage divisibility assembly
`CanonicalStageDivisibilityInputs` / `hasStandardDataDivisibility_of_canonicalStage_ext`
(parameterized directly by `G : ∀ s, MarkedPrincipalCMStage P s (F s)`), called live by
`ERH.main_of_thetaModel_cubicalSections` (`EndpointInputs.lean`). All superseded principal-model
and marked-stage assemblies have been deleted.
-/

noncomputable section

open New NumberField InfinitePlace Fintype Space MvPowerSeries CategoryTheory AlgebraicGeometry
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped MonoidalCategory

namespace ERH.DivisibilityAssembly

/-- Packaged geometric `CMCartierMarkedStage` data at a good odd non-split prime
(`p ∤ P.q₁ s`, `p ≠ P.d`) on the flagship `MarkedPrincipalCMStage`, feeding `carbon-2`'s
`ERH.ThetaModel.HasCMCartierBounds.of_markedStage_integralTangents` (`CMCartierMarkedStage.lean`).
ZERO `hcomp` (100% resolving the fixed-`V` pole obstruction!), ZERO triple point `(q, t₃)`,
ZERO `A_lin`, ZERO `h₁`, ZERO `htan`, ZERO raw formal-group/finrank/`h₀`/`HasIntegralCube`! -/
def HasGoodPrimeMarkedStageData
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M : ERH.ThetaModel P s)
    (S : MarkedPrincipalCMStage P s M.K)
    (par : S.principal.line.picClass.ParallelogramLaw)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation) : Prop :=
  open New.MarkedFrame New.PointFn in
  let A := (Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group
  let U := ERH.ThetaModel.principalCartierUniformisation S.principal S.uniformisation p
  let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
    (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
    (powers.signedDivisor S.lattice par)
  ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left, V))
    (_ : IsAffineOpen V) (_ : IsEtaleChart A.hom V z)
    (_ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V)
    (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left)
    (_ : IsTaylorPoint (fun w ↦ atGeneric U.expMap (M.s_upper * w)) x)
    (_ : ‖(Matrix.of fun i j : P.Φ s ↦
      coeff (Finsupp.single j 1) (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i)).det‖ = 1)
    (i₀ : (S.principal.model par).chart)
    (_ : LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p)) ≫
        ((Over.mapPullbackAdj (integralBase M.K.val.toRingHom p)).counit.app S.principal.group).left)
      ((S.principal.model par).line.opens i₀))
    (_ : ∀ v, alongLine v (M.U.map M.K.val.toRingHom) =
      taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (M.s_upper j.1 * v j.1)) i₀ /
        C_sc.basis 0 i₀))
    (W_X : P.Φ s → A.left.Opens)
    (_ : ∀ τ, LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p))) (W_X τ))
    (gX : P.Φ s → PointFn A.left)
    (_ : ∀ τ, (gX τ).IsRegularOn (W_X τ)),
    ∀ τ, (M.X τ).map M.K.val.toRingHom = gX τ _ x

/-- Consumes `carbon-2`'s `CMCartierMarkedStage.HasCMCartierBounds.of_markedStage_integralTangents`
to discharge all four clauses of `M.HasCMCartierBounds hu` (`C/END-12..15`) on the flagship
`MarkedPrincipalCMStage` (ZERO `hcomp`, ZERO triple point, ZERO `h₁`, ZERO `htan`, ZERO fixed-`V`
obstruction). -/
theorem HasGoodPrimeMarkedStageData.hasCMCartierBounds
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {M : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s M.K}
    {par : S.principal.line.picClass.ParallelogramLaw}
    {powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation}
    {hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1}
    (hp3 : 3 ≤ p)
    (hinteg : S.HasIntegralMarkedTangents (T := M))
    (h : HasGoodPrimeMarkedStageData M S par powers) :
    M.HasCMCartierBounds hu := by
  obtain ⟨V, z, hV, hz, hzero, x, hx, hdet, i₀, hi₀_int, hU, W_X, hW_X, gX, hgX_reg, hgX_eq⟩ := h
  exact ERH.ThetaModel.HasCMCartierBounds.of_markedStage_integralTangents (hu := hu) M hp3 S par
    powers hinteg hV hz hzero x hx hdet i₀ hi₀_int hU W_X hW_X gX hgX_reg hgX_eq

/-- **Actual good-prime data constructor (`EF-PLAN-002 · C-DIV-GOOD`, `carbon-2` `e6fc1eae9dc`):**
constructs `HasGoodPrimeMarkedStageData M S par powers` (actual origin affine étale chart
`(V, z, x)` via `powers.relativeDimension` + `exists_isAffineOpen_isEtaleChart_zero` +
`exists_isTaylorPoint` AND unit Jacobian `‖det J‖ = 1` via `norm_det_eq_one_of_primitive_eigenvectors`)
from ONLY `D2` (`S.HasIntegralMarkedTangents`), `M-TANGENT` (`IsPrimitiveMarkedTangentAt`,
assigned to `carbon-8`), and `M-JOINT` chart-free `U`/`X` readings! -/
theorem HasGoodPrimeMarkedStageData.of_primitiveAxes
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {M : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s M.K}
    {par : S.principal.line.picClass.ParallelogramLaw}
    {powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation}
    (hp3 : 3 ≤ p)
    (hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (hinteg : S.HasIntegralMarkedTangents (T := M))
    (hprim_axis : ERH.ThetaModel.IsPrimitiveMarkedTangentAt S M.s_upper p)
    (i₀ : (S.principal.model par).chart)
    (hi₀_int : LandsIn (New.MarkedFrame.integralZero
        (A := (Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group)
        (New.Parameters.embValRingToValRingCp (p := p)) ≫
        ((Over.mapPullbackAdj (integralBase M.K.val.toRingHom p)).counit.app S.principal.group).left)
      ((S.principal.model par).line.opens i₀))
    (hU : ∀ v, New.MarkedFrame.alongLine v (M.U.map M.K.val.toRingHom) =
      New.taylorAtZero (fun c : ℂ ↦
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis (fun j ↦ c * (M.s_upper j.1 * v j.1)) i₀ /
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis 0 i₀))
    (W_X : P.Φ s → ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left.Opens)
    (hW_X : ∀ τ, LandsIn (New.MarkedFrame.integralZero
      (A := (Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group)
      (New.Parameters.embValRingToValRingCp (p := p))) (W_X τ))
    (gX : P.Φ s → New.PointFn ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left)
    (hgX_reg : ∀ τ, (gX τ).IsRegularOn (W_X τ))
    (hgX_line : ∀ (τ : P.Φ s) (v : P.Φ s → ℂ),
      New.MarkedFrame.alongLine v ((M.X τ).map M.K.val.toRingHom) =
        New.taylorAtZero (fun c : ℂ ↦ gX τ (CommRingCat.of ℂ)
          (New.atGeneric
            (ERH.ThetaModel.principalCartierUniformisation S.principal S.uniformisation p).expMap
            (M.s_upper * (c • v))))) :
    HasGoodPrimeMarkedStageData M S par powers :=
  ERH.ThetaModel.exists_goodPrimeData_of_primitiveAxes M hp3 hu S par powers hinteg hprim_axis
    i₀ hi₀_int hU W_X hW_X gX hgX_reg hgX_line

/-- **`M0` `ERH.canonicalCMStageOver` specialization of `HasGoodPrimeMarkedStageData.of_primitiveAxes`:**
directly supplies the good-prime field of `CanonicalStageDivisibilityInputs` on the flagship
`ERH.canonicalCMStageOver P s F hF_st` and `TM.extendField_of_v_eq_one hv F hF_TM` for every
good unramified odd prime `p` (`¬ p ∣ P.q₁ s`, `p ≠ P.d`). -/
theorem HasGoodPrimeMarkedStageData.of_canonicalCMStageOver_primitiveAxes
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (TM : ERH.ThetaModel P s) (hv : TM.v = 1)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    (hF_st : ERH.canonicalCMStageField P s ≤ F) (hF_TM : TM.K ≤ F)
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d) :
    let G := ERH.canonicalCMStageOver P s F hF_st
    let M := TM.extendField_of_v_eq_one hv F hF_TM
    let par := G.parallelogram
    let powers := G.hasMarkedThetaPowers P s
    let A := (Over.pullback (integralBase F.val.toRingHom p)).obj G.principal.group
    let U := ERH.ThetaModel.principalCartierUniformisation G.principal G.uniformisation p
    let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := F.val.toRingHom)
      (M := G.principal.model par) G.uniformisation G.lattice G.principal.isSection
      (powers.signedDivisor G.lattice par)
    G.HasIntegralMarkedTangents (T := M) →
    ERH.ThetaModel.IsPrimitiveMarkedTangentAt G M.s_upper p →
    ∀ (i₀ : (G.principal.model par).chart),
      LandsIn (New.MarkedFrame.integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p)) ≫
          ((Over.mapPullbackAdj (integralBase F.val.toRingHom p)).counit.app G.principal.group).left)
        ((G.principal.model par).line.opens i₀) →
      (∀ v, New.MarkedFrame.alongLine v (M.U.map M.K.val.toRingHom) =
        New.taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (M.s_upper j.1 * v j.1)) i₀ /
          C_sc.basis 0 i₀)) →
      ∀ (W_X : P.Φ s → A.left.Opens),
        (∀ τ, LandsIn (New.MarkedFrame.integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p))) (W_X τ)) →
        ∀ (gX : P.Φ s → New.PointFn A.left),
          (∀ τ, (gX τ).IsRegularOn (W_X τ)) →
          (∀ (τ : P.Φ s) (v : P.Φ s → ℂ),
            New.MarkedFrame.alongLine v ((M.X τ).map M.K.val.toRingHom) =
              New.taylorAtZero (fun c : ℂ ↦ gX τ (CommRingCat.of ℂ)
                (New.atGeneric U.expMap (M.s_upper * (c • v))))) →
          HasGoodPrimeMarkedStageData M G par powers := by
  intro G M par powers A U C_sc hinteg hprim_axis i₀ hi₀_int hU W_X hW_X gX hgX_reg hgX_line
  exact HasGoodPrimeMarkedStageData.of_primitiveAxes
    (ERH.three_le_of_not_dvd_q₁ P hp_q1)
    (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)
    hinteg hprim_axis i₀ hi₀_int hU W_X hW_X gX hgX_reg hgX_line

/-! ### Single Canonical `MarkedPrincipalCMStage`-Indexed Lane D Assembly -/

/-- Unconditional `HasMarkedThetaPowers` on any `MarkedPrincipalCMStage P s K` (delegates directly
to `MarkedThetaPowersCube.lean` §9 `MarkedPrincipalCMStage.hasMarkedThetaPowers`). -/
theorem hasMarkedThetaPowers_of_stage
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K) :
    HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation :=
  G.hasMarkedThetaPowers P s

open New.Variety New.MarkedFrame in
/-- The global marked tangents give the signed disk at the upper scale of the
canonical stage, over the valuation ring of the specified reading. -/
theorem hasSplitWildOriginDisk_of_integralMarkedTangents
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [PadicPlace p] (T : ERH.ThetaModel P s)
    (G : MarkedPrincipalCMStage P s T.K) (integral : G.HasIntegralMarkedTangents (T := T)) :
    G.HasSplitWildOriginDisk T.s_upper p := by
  let := G.action
  let H := G.toIntegralCMStage P s
  let η := T.K.val.toRingHom
  let π := ((Over.mapPullbackAdj (integralBase η p)).counit.app G.principal.group).left
  have tangents (j : P.Φ s × Unit) :
      IsIntegralLieVector (H.overPlace p).choose (Pi.single j (T.s_upper j.1)) := by
    obtain ⟨x, hx, jet⟩ := integral j
    apply integralLieVector_of_integral_tangent η (H.overPlace p).choose _ x hx
    have proj (v) : atGeneric (H.overPlace p).choose.expMap v ≫ π =
        ((G.geometricChart (TM := T)).chart.expMap v).left := (H.overPlace p).choose_spec.2.1 v
    change IsJet (fun v ↦ atGeneric (H.overPlace p).choose.expMap v ≫ π) 0 _ _
    simp_rw [proj]
    exact jet
  apply IntegralCMStage.HasSignedExitChart.splitWildOriginDisk H
  exact H.exists_signedExitDisk_of_integralLieVectors p T.s_upper T.hs_upper_ne tangents
    ((smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback G.principal.group.hom (integralBase η p))
      (G.hasMarkedThetaPowers P s).relativeDimension)

private theorem exists_unit_ratShift_of_canonicalStage
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (M : ERH.ThetaModel P s)
    (G : MarkedPrincipalCMStage P s M.K)
    (hvac :
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
        (M := G.principal.model G.parallelogram) G.uniformisation G.lattice
        G.principal.isSection G.divisor).sectionFunction G.principal.section = M.F_vac)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1 :=
  G.exists_unit_ratShift_of_eq P s hvac p

/-- **Canonical-stage Lane D divisibility inputs directly on a `MarkedPrincipalCMStage` family `G`**
(such as `carbon-27`'s unconditional `exists_markedPrincipalCMStage` on `P.cmVariety s`):
ZERO `D`, ZERO `u`, ZERO `lat`, ZERO `powers`, ZERO `par`, ZERO `cube_fib`, ZERO `hM`, ZERO `cm`,
ZERO `SmoothOfRelativeDimension`, ZERO `HasComplexRosati`, ZERO two-coprime-embeddings, and
ZERO raw formal-group/finrank/`h₀`/`HasIntegralCube`! -/
structure CanonicalStageDivisibilityInputs
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (M : ∀ s : ℕ, ERH.ThetaModel P s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (M s).K) : Prop where
  /-- Fields 1 & 2 (`C/END-11` + `C/END-12..15`) on the canonical `MarkedPrincipalCMStage`:
  ONE global projective embedding `N₀` of ANY multiple `d₀ • (G s).principal.line` +
  global integral marked tangents `(G s).HasIntegralMarkedTangents` (discharging `markedSections`
  at `P.markedDiscrClearer`), coupled with `HasGoodPrimeMarkedStageData` on `G s` (discharging
  `cmField_bounds` via `carbon-2`'s `CMCartierMarkedStage.of_markedStage_signedCharts`). -/
  stageData :
    ∀ s : ℕ,
      ∃ (J₀ : Type) (_ : Finite J₀) (d₀ : ℕ)
        (N₀ : LineBundle (G s).principal.group.left J₀)
        (_ : N₀.IsProjEmbedding (G s).principal.group.hom)
        (_ : N₀.picClass = d₀ • (G s).principal.line.picClass),
        (G s).HasIntegralMarkedTangents (T := M s) ∧
        (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
          ¬SplitsCompletely P.F p → ¬p ∣ P.q₁ s → p ≠ P.d →
            HasGoodPrimeMarkedStageData (M s) (G s) (G s).parallelogram
              (hasMarkedThetaPowers_of_stage (G s)))
  /-- Field 3 (`C/END-17`, `rankOneForm_at_d`): canonical auxiliary-prime basis on `(G s)`'s
  signed charts at `p = P.d`. -/
  auxCanonicalBasis :
    ∀ (s : ℕ) [PadicPlace P.d],
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (M := (G s).principal.model (G s).parallelogram)
        (σ := (M s).K.val.toRingHom) (G s).uniformisation (G s).lattice (G s).principal.isSection
        (G s).divisor).HasCanonicalAuxBasis (M s).s_upper

/-- Clean accessor for `(G s).HasIntegralMarkedTangents` (decoupling downstream consumers such as
`LowerWitnessAssembly` from the tuple layout of `stageData`). -/
theorem CanonicalStageDivisibilityInputs.hasIntegralMarkedTangents
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {M : ∀ s : ℕ, ERH.ThetaModel P s}
    {G : ∀ s : ℕ, MarkedPrincipalCMStage P s (M s).K}
    (h_in : CanonicalStageDivisibilityInputs P M G) (s : ℕ) :
    (G s).HasIntegralMarkedTangents (T := M s) := by
  obtain ⟨_, _, _, _, _, _, hinteg, _⟩ := h_in.stageData s
  exact hinteg

private theorem markedEndpointSections_of_canonicalStage
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M : ERH.ThetaModel P s) (G : MarkedPrincipalCMStage P s M.K)
    (h_vac : P.HasIntegralVacuum)
    (hinteg : G.HasIntegralMarkedTangents (T := M))
    {δ : 𝓞 P.F} (hδ : δ ≠ 0) :
    M.HasMarkedEndpointSections (p := p) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) :=
  G.markedEndpointSections_of_integralMarkedTangents h_vac hinteg hδ

private theorem auxPrimeRankOneForm_of_canonicalStage
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (M : ERH.ThetaModel P s)
    (G : MarkedPrincipalCMStage P s M.K)
    (hvac :
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
        (M := G.principal.model G.parallelogram) G.uniformisation G.lattice
        G.principal.isSection G.divisor).sectionFunction G.principal.section = M.F_vac)
    [PadicPlace P.d]
    (h_prim : ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1)
    (h_aux :
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
        (M := G.principal.model G.parallelogram) G.uniformisation G.lattice
        G.principal.isSection G.divisor).HasCanonicalAuxBasis M.s_upper) :
    AuxPrimeRankOneForm M M.s_upper :=
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
    (M := G.principal.model G.parallelogram) G.uniformisation G.lattice
    G.principal.isSection G.divisor
  SignedCharts.HasCanonicalAuxBasis.rankOneForm chart h_aux M G.principal.section
    G.principal.isSection (hvac.symm ▸ h_prim)

private theorem cmField_inputs_of_canonicalStage
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M : ERH.ThetaModel P s) (G : MarkedPrincipalCMStage P s M.K)
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (hinteg : G.HasIntegralMarkedTangents (T := M))
    (hcm : HasGoodPrimeMarkedStageData M G G.parallelogram (hasMarkedThetaPowers_of_stage G)) :
    ‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1 ∧
      ∃ G_pat : ERH.CMFieldPatternInputs (P.E s) p
          (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)
          (ERH.three_le_of_not_dvd_q₁ P hp_q1)
          (MvPowerSeries.rename (Equiv.prodPUnit (P.Φ s)).symm
            ((ERH.thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom))),
        ∀ τ : P.Φ s,
          ((M.X τ).map (ιₚ.comp M.K.val.toRingHom)).rescale
            (fun τ' : P.Φ s ↦ (G_pat.t τ' : ℂ_[p])) ∈ New.seriesToCp.range := by
  let hu := ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d
  have hp3 : 3 ≤ p := ERH.three_le_of_not_dvd_q₁ P hp_q1
  exact (hcm.hasCMCartierBounds (hu := hu) hp3 hinteg).cmField_inputs hp3

private theorem hasStandardDataDivisibility_of_canonicalStage
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} (M : ∀ s : ℕ, ERH.ThetaModel P s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (M s).K)
    (hvac : ∀ s : ℕ,
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (M s).K.val.toRingHom)
        (M := (G s).principal.model (G s).parallelogram) (G s).uniformisation (G s).lattice
        (G s).principal.isSection (G s).divisor).sectionFunction (G s).principal.section =
        (M s).F_vac)
    (h_in : CanonicalStageDivisibilityInputs P M G) :
    P.HasStandardDataDivisibility (ERH.ThetaModel.sourceProfile M) := by
  have h_vac : P.HasIntegralVacuum := (M 0).hasIntegralVacuum
  have h_prim (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M s).F_vac 0)‖ = 1 :=
    exists_unit_ratShift_of_canonicalStage (M s) (G s) (hvac s) p
  have h_marked (s p : ℕ) [Fact p.Prime] [PadicPlace p] (δ : 𝓞 P.F) (hδ : δ ≠ 0) :
      (M s).HasMarkedEndpointSections (p := p) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) :=
    markedEndpointSections_of_canonicalStage (M s) (G s) h_vac (h_in.hasIntegralMarkedTangents s) hδ
  have h_int : P.HasStandardDataIntegrality (ERH.ThetaModel.sourceProfile M) :=
    ⟨ERH.ThetaModel.norm_jet_rescale_markedDiscrClearer M h_vac h_prim h_marked⟩
  refine New.Parameters.hasStandardDataDivisibility_of_thetaModel M h_vac h_prim h_int
    (fun s p _ _ hns hp_q1 hp_d ↦ ?_)
    (fun {s} _ _ _ _ _ _ _ _ _ hu ↦
      (auxPrimeRankOneForm_of_canonicalStage (M s) (G s) (hvac s) (h_prim s P.d)
        (h_in.auxCanonicalBasis s)).weightedSchur_at_d h_vac (h_prim s P.d) hu)
    (fun {s} {_ _} _ _ _ _ {p} _ _ {_ _ _} _ hp_q1 ↦
      (G s).norm_schurJet_le_of_splitWildOriginDisk hp_q1 (M s) (hvac s) h_vac
        (hasSplitWildOriginDisk_of_integralMarkedTangents (M s) (G s)
          (h_in.hasIntegralMarkedTangents s)))
  obtain ⟨_, _, _, _, _, _, hinteg, hcm⟩ := h_in.stageData s
  exact cmField_inputs_of_canonicalStage (M s) (G s) hp_q1 hp_d hinteg (hcm p hns hp_q1 hp_d)

/-- **Field-extension canonical-stage Lane D assembly (`carbon-7` Waves 26–29 ready!):**
pairs any unit-content `TM : ∀ s, ERH.ThetaModel P s` (`hv : ∀ s, (TM s).v = 1`) with an
unconditional canonical `G : ∀ s, MarkedPrincipalCMStage P s (F s)` over ANY finite extension
`F s ≥ (TM s).K` via `ERH.ThetaModel.extendField_of_v_eq_one` (preserving `sourceProfile TM` by
`rfl`), delivering `P.HasStandardDataDivisibility (ERH.ThetaModel.sourceProfile TM)` directly! -/
theorem hasStandardDataDivisibility_of_canonicalStage_ext
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (hKF : ∀ s : ℕ, (TM s).K ≤ F s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (F s))
    (hvac : ∀ s : ℕ,
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (F s).val.toRingHom)
        (M := (G s).principal.model (G s).parallelogram) (G s).uniformisation (G s).lattice
        (G s).principal.isSection (G s).divisor).sectionFunction (G s).principal.section =
        (TM s).F_vac)
    (h_in : CanonicalStageDivisibilityInputs P
      (fun s ↦ (TM s).extendField_of_v_eq_one (hv s) (F s) (hKF s)) G) :
    P.HasStandardDataDivisibility (ERH.ThetaModel.sourceProfile TM) := by
  let TM_ext : ∀ s : ℕ, ERH.ThetaModel P s :=
    fun s ↦ (TM s).extendField_of_v_eq_one (hv s) (F s) (hKF s)
  rw [← ERH.ThetaModel.sourceProfile_extendField_of_v_eq_one TM hv F hKF]
  exact hasStandardDataDivisibility_of_canonicalStage TM_ext G
    (fun s ↦ (hvac s).trans (ERH.ThetaModel.extendField_of_v_eq_one_F_vac (TM s) (hv s) (F s) (hKF s)).symm)
    h_in

/-- **M0 Canonical-Stage Transport of `HasIntegralMarkedTangents` (`EF-PLAN-002 · D2`):**
any integral marked tangents at `TM.s_upper` proved on the `TM`-independent canonical stage
`ERH.canonicalCMStage P s` transport unconditionally to `ERH.canonicalCMStageOver P s M hM`
for every join overfield `M ≥ ERH.canonicalCMStageField P s ⊔ TM.K` (matching
`ERH.main_of_thetaModel_cubicalSections` verbatim). -/
theorem hasIntegralMarkedTangents_canonicalCMStageOver
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s) (hv : TM.v = 1)
    (M : IntermediateField ℚ ℂ) [NumberField M]
    (hFM : ERH.canonicalCMStageField P s ≤ M) (hKM : TM.K ≤ M)
    (htan : ∀ j : P.Φ s × Unit,
      let v := (Pi.single j (TM.s_upper j.1) : P.Φ s × Unit → ℂ)
      ∃ x : Over.mk (New.Arakelov.intDualBase (ERH.canonicalCMStageField P s)) ⟶
          (ERH.canonicalCMStage P s).principal.group,
        New.Arakelov.IsIntegralTangent (ERH.canonicalCMStage P s).principal.group x ∧
        New.IsJet (fun a ↦ ((ERH.canonicalCMStage P s).chart.expMap a).left) 0
          (LinearMap.applyₗ v)
          (specMap (New.Arakelov.dualMap
            ((ERH.canonicalCMStageField P s).val.toRingHom.comp
              (algebraMap (𝓞 (ERH.canonicalCMStageField P s)) (ERH.canonicalCMStageField P s)))) ≫
            x.left)) :
    (ERH.canonicalCMStageOver P s M hFM).HasIntegralMarkedTangents
      (T := TM.extendField_of_v_eq_one hv M hKM) :=
  MarkedPrincipalCMStage.hasIntegralMarkedTangents_of_isBaseChangeOf
    (TM := TM.extendField_of_v_eq_one hv M hKM)
    (ERH.canonicalCMStage P s)
    (ERH.canonicalCMStageOver P s M hFM)
    (ERH.canonicalCMStageOver_isBaseChangeOf P s M hFM)
    htan

/-- **M0 Canonical-Stage Pullback of a Global Projective Power (`EF-PLAN-002 · D2`):**
pulls back ANY projective embedding `N₀` of `d₀ • (ERH.canonicalCMStage P s).principal.line`
over `Spec (𝓞 (ERH.canonicalCMStageField P s))` to `ERH.canonicalCMStageOver P s M hFM`
via `ERH.canonicalCMStageOver_signedPullback` (preserving `IsProjEmbedding` and `d₀ • line.picClass`). -/
theorem exists_projEmbedding_canonicalCMStageOver
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ}
    (M : IntermediateField ℚ ℂ) [NumberField M] (hFM : ERH.canonicalCMStageField P s ≤ M)
    {J₀ : Type} [Finite J₀] {d₀ : ℕ}
    {N₀ : LineBundle (ERH.canonicalCMStage P s).principal.group.left J₀}
    (hN₀_emb : N₀.IsProjEmbedding (ERH.canonicalCMStage P s).principal.group.hom)
    (hN₀_cls : N₀.picClass = d₀ • (ERH.canonicalCMStage P s).principal.line.picClass) :
    ∃ N : LineBundle (ERH.canonicalCMStageOver P s M hFM).principal.group.left J₀,
      N.IsProjEmbedding (ERH.canonicalCMStageOver P s M hFM).principal.group.hom ∧
      N.picClass = d₀ • (ERH.canonicalCMStageOver P s M hFM).principal.line.picClass := by
  let _ : ModuleObj (𝓞 (P.E s)) ((ERH.canonicalCMStage P s).toIntegralCMStage P s).principal.group :=
    (ERH.canonicalCMStage P s).action
  let _ : ModuleObj (𝓞 (P.E s))
      ((ERH.canonicalCMStageOver P s M hFM).toIntegralCMStage P s).principal.group :=
    (ERH.canonicalCMStageOver P s M hFM).action
  obtain ⟨π, hπ, hpic, -⟩ := ERH.canonicalCMStageOver_signedPullback P s M hFM
  refine ⟨N₀.pull π.left, hN₀_emb.of_isPullback hπ.isPullback, ?_⟩
  change New.Pic.pull π.left N₀.picClass = d₀ • _
  rw [hN₀_cls]
  exact (map_nsmul (New.Pic.pull π.left) d₀ _).trans (congrArg (d₀ • ·) hpic.symm)

private theorem exists_canonicalCMStageOver_embValIso
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M : IntermediateField ℚ ℂ) [NumberField M] (hFM : ERH.canonicalCMStageField P s ≤ M) :
    let G := ERH.canonicalCMStage P s
    let B := ERH.canonicalCMStageOver P s M hFM
    let A_G := (Over.pullback (integralBase (ERH.canonicalCMStageField P s).val.toRingHom p)).obj G.principal.group
    let A_B := (Over.pullback (integralBase M.val.toRingHom p)).obj B.principal.group
    let U_G := ERH.ThetaModel.principalCartierUniformisation G.principal G.uniformisation p
    let U_B := ERH.ThetaModel.principalCartierUniformisation B.principal B.uniformisation p
    ∃ (e_p : A_B ≅ A_G) (e_ch : B.principal.chart ≃ G.principal.chart)
      (π : B.principal.group.left ⟶ G.principal.group.left),
      (e_p.hom.left ≫ ((Over.mapPullbackAdj (integralBase (ERH.canonicalCMStageField P s).val.toRingHom p)).counit.app
          G.principal.group).left =
        ((Over.mapPullbackAdj (integralBase M.val.toRingHom p)).counit.app B.principal.group).left ≫ π) ∧
      (∀ i, B.principal.line.opens i = π ⁻¹ᵁ G.principal.line.opens (e_ch i)) ∧
      (∀ z i, LandsIn (B.chart.point z) (B.principal.line.opens i) →
        B.chart.basis z i = G.chart.basis z (e_ch i)) ∧
      (New.MarkedFrame.integralZero (A := A_B) (New.Parameters.embValRingToValRingCp (p := p)) ≫ e_p.hom.left =
        New.MarkedFrame.integralZero (A := A_G) (New.Parameters.embValRingToValRingCp (p := p))) ∧
      (∀ w : P.Φ s → ℂ, New.atGeneric U_B.expMap w ≫ e_p.hom.left = New.atGeneric U_G.expMap w) ∧
      (∀ z : P.Φ s × Unit → ℂ,
        (B.chart.integralChartPoint (p := p) z).left ≫ e_p.hom.left =
          (G.chart.integralChartPoint (p := p) z).left) := by
  intro G B A_G A_B U_G U_B
  let _ : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let _ : ModuleObj (𝓞 (P.E s)) B.principal.group := B.action
  let _ : ModuleObj (𝓞 (P.E s)) (G.toIntegralCMStage P s).principal.group := G.action
  let _ : ModuleObj (𝓞 (P.E s)) (B.toIntegralCMStage P s).principal.group := B.action
  have hnonzero : G.chart.sectionFunction G.principal.section ≠ 0 := by
    obtain ⟨γ, hγ⟩ := G.exists_unit_ratShift P s p
    intro hz
    rw [hz, map_zero] at hγ
    exact zero_ne_one (by simpa only [Pi.zero_apply, map_zero, norm_zero] using hγ)
  obtain ⟨π, e_ch, cart_π, opens, mark, basis⟩ := IntegralCMStage.IsSignedPullback.chartBases _
    (ERH.canonicalCMStageOver_signedPullback P s M hFM)
    (ERH.canonicalCMStageOver_sectionFunction_eq P s M hFM) hnonzero
  change ∀ z, B.chart.point z ≫ π.left = G.chart.point z at mark
  change ∀ i, B.principal.line.opens i = π.left ⁻¹ᵁ G.principal.line.opens (e_ch i) at opens
  change ∀ z i, LandsIn (B.chart.point z) (B.principal.line.opens i) →
    B.chart.basis z i = G.chart.basis z (e_ch i) at basis
  have hb_eq : integralBase M.val.toRingHom p ≫ specMap (ringOfIntegersIncl hFM) =
      integralBase (ERH.canonicalCMStageField P s).val.toRingHom p := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  have hAG := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
    (integralBase (ERH.canonicalCMStageField P s).val.toRingHom p) (A := G.principal.group)
  have hAB := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
    (integralBase M.val.toRingHom p) (A := B.principal.group)
  obtain ⟨p_comp, hp_comp, hp_comp_left⟩ :=
    New.ModelDescent.compose_linear_base_changes hb_eq hAB cart_π
  obtain ⟨e_p, he_lin, he_eq⟩ := New.ModelDescent.exists_linearIso_over_model hp_comp hAG
  have he_left : e_p.hom.left ≫ ((Over.mapPullbackAdj
      (integralBase (ERH.canonicalCMStageField P s).val.toRingHom p)).counit.app G.principal.group).left =
      ((Over.mapPullbackAdj (integralBase M.val.toRingHom p)).counit.app B.principal.group).left ≫ π.left := by
    have h1 := congrArg Over.Hom.left he_eq
    change e_p.hom.left ≫ _ = p_comp.left at h1
    exact h1.trans hp_comp_left
  have he_zero : New.MarkedFrame.integralZero (A := A_B) (New.Parameters.embValRingToValRingCp (p := p)) ≫
      e_p.hom.left =
      New.MarkedFrame.integralZero (A := A_G) (New.Parameters.embValRingToValRingCp (p := p)) := by
    have h0 : (0 : 𝟙_ _ ⟶ A_B).left ≫ e_p.hom.left = (0 : 𝟙_ _ ⟶ A_G).left := by
      let _ := he_lin
      exact congrArg Over.Hom.left (IsAddMonHom.addMonoidHom e_p.hom _).map_zero
    calc New.MarkedFrame.integralZero (A := A_B) (New.Parameters.embValRingToValRingCp (p := p)) ≫ e_p.hom.left
        = specMap (New.Parameters.embValRingToValRingCp (p := p)) ≫ (0 : 𝟙_ _ ⟶ A_B).left ≫ e_p.hom.left :=
          Category.assoc ..
      _ = specMap (New.Parameters.embValRingToValRingCp (p := p)) ≫ (0 : 𝟙_ _ ⟶ A_G).left :=
          congrArg _ h0
  have h_pt_U (w : P.Φ s → ℂ) : New.atGeneric U_B.expMap w ≫ e_p.hom.left = New.atGeneric U_G.expMap w := by
    apply Limits.pullback.hom_ext
    · have h1 : New.atGeneric U_B.expMap w ≫ ((Over.mapPullbackAdj (integralBase M.val.toRingHom p)).counit.app
          B.principal.group).left = B.chart.point (fun y ↦ w y.1) := by
        let _ : ModuleObj ℤ B.principal.group := New.instModuleObjInt
        have hHc := New.Variety.isGroupBaseChange_counit (O := ℤ) (complexBase M.val.toRingHom) (A := B.principal.group)
        have hHi := New.Variety.isGroupBaseChange_counit (O := ℤ) (integralBase M.val.toRingHom p) (A := B.principal.group)
        obtain ⟨j_fc, _, hj_fc⟩ := New.IsGroupBaseChange.exists_factorThrough hHi hHc
          ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := p)) ≫
            integralBase M.val.toRingHom p = complexBase M.val.toRingHom)
        rw [ERH.ThetaModel.principalCartierUniformisation_generic B.principal B.uniformisation hj_fc, Category.assoc]
        change (B.uniformisation.expMap fun i ↦ w i.1).left ≫ (j_fc.left ≫ _) = _
        rw [hj_fc]; rfl
      have h2 : New.atGeneric U_G.expMap w ≫
          ((Over.mapPullbackAdj (integralBase (ERH.canonicalCMStageField P s).val.toRingHom p)).counit.app
            G.principal.group).left = G.chart.point (fun y ↦ w y.1) := by
        let _ : ModuleObj ℤ G.principal.group := New.instModuleObjInt
        have hHc := New.Variety.isGroupBaseChange_counit (O := ℤ)
          (complexBase (ERH.canonicalCMStageField P s).val.toRingHom) (A := G.principal.group)
        have hHi := New.Variety.isGroupBaseChange_counit (O := ℤ)
          (integralBase (ERH.canonicalCMStageField P s).val.toRingHom p) (A := G.principal.group)
        obtain ⟨j_fc, _, hj_fc⟩ := New.IsGroupBaseChange.exists_factorThrough hHi hHc
          ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := p)) ≫
            integralBase (ERH.canonicalCMStageField P s).val.toRingHom p =
            complexBase (ERH.canonicalCMStageField P s).val.toRingHom)
        rw [ERH.ThetaModel.principalCartierUniformisation_generic G.principal G.uniformisation hj_fc, Category.assoc]
        change (G.uniformisation.expMap fun i ↦ w i.1).left ≫ (j_fc.left ≫ _) = _
        rw [hj_fc]; rfl
      have hstep1 : (New.atGeneric U_B.expMap w ≫ e_p.hom.left) ≫
            Limits.pullback.fst G.principal.group.hom (integralBase (ERH.canonicalCMStageField P s).val.toRingHom p) =
          B.chart.point (fun y ↦ w y.1) ≫ π.left :=
        (Category.assoc _ _ _).trans <|
          (congrArg (New.atGeneric U_B.expMap w ≫ ·) he_left).trans <|
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫ π.left) h1)
      exact hstep1.trans ((mark _).trans h2.symm)
    · have hbB : New.atGeneric U_B.expMap w ≫ A_B.hom = ValuativeArc.genericPt (O := embValRing (p := p)) :=
        Over.w (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫ U_B.expMap w)
      have hbG : New.atGeneric U_G.expMap w ≫ A_G.hom = ValuativeArc.genericPt (O := embValRing (p := p)) :=
        Over.w (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫ U_G.expMap w)
      change (New.atGeneric U_B.expMap w ≫ e_p.hom.left) ≫ A_G.hom = New.atGeneric U_G.expMap w ≫ A_G.hom
      rw [Category.assoc, Over.w e_p.hom, hbB, hbG]
  have h_pt_ic (z : P.Φ s × Unit → ℂ) :
      (B.chart.integralChartPoint (p := p) z).left ≫ e_p.hom.left =
        (G.chart.integralChartPoint (p := p) z).left := by
    apply Limits.pullback.hom_ext
    · have hB_fst : (B.chart.integralChartPoint (p := p) z).left ≫
          ((Over.mapPullbackAdj (integralBase M.val.toRingHom p)).counit.app B.principal.group).left =
          B.chart.point z := Limits.pullback.lift_fst _ _ _
      have hG_fst : (G.chart.integralChartPoint (p := p) z).left ≫
          ((Over.mapPullbackAdj (integralBase (ERH.canonicalCMStageField P s).val.toRingHom p)).counit.app
            G.principal.group).left = G.chart.point z := Limits.pullback.lift_fst _ _ _
      have hstep1 : ((B.chart.integralChartPoint (p := p) z).left ≫ e_p.hom.left) ≫
            Limits.pullback.fst G.principal.group.hom (integralBase (ERH.canonicalCMStageField P s).val.toRingHom p) =
          B.chart.point z ≫ π.left :=
        (Category.assoc _ _ _).trans <|
          (congrArg ((B.chart.integralChartPoint (p := p) z).left ≫ ·) he_left).trans <|
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫ π.left) hB_fst)
      exact hstep1.trans ((mark z).trans hG_fst.symm)
    · have hB_snd : (B.chart.integralChartPoint (p := p) z).left ≫ A_B.hom = specMap embValRing.subtype :=
        Limits.pullback.lift_snd _ _ _
      have hG_snd : (G.chart.integralChartPoint (p := p) z).left ≫ A_G.hom = specMap embValRing.subtype :=
        Limits.pullback.lift_snd _ _ _
      calc ((B.chart.integralChartPoint (p := p) z).left ≫ e_p.hom.left) ≫ A_G.hom
          = (B.chart.integralChartPoint (p := p) z).left ≫ (e_p.hom.left ≫ A_G.hom) := Category.assoc ..
        _ = (B.chart.integralChartPoint (p := p) z).left ≫ A_B.hom := congrArg _ (Over.w e_p.hom)
        _ = specMap embValRing.subtype := hB_snd
        _ = (G.chart.integralChartPoint (p := p) z).left ≫ A_G.hom := hG_snd.symm
  exact ⟨e_p, e_ch, π.left, he_left, opens, basis, he_zero, h_pt_U, h_pt_ic⟩

/-- **M0 Canonical-Stage Transport of `IsPrimitiveMarkedTangentAt` (`EF-PLAN-002 · M-TANGENT`):**
chart-free primitive-axis condition at `t : P.Φ s → ℂ` and prime `p` on `TM`-independent
`ERH.canonicalCMStage P s` transports unconditionally to `ERH.canonicalCMStageOver P s M hFM`. -/
theorem isPrimitiveMarkedTangentAt_canonicalCMStageOver
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M : IntermediateField ℚ ℂ) [NumberField M] (hFM : ERH.canonicalCMStageField P s ≤ M)
    {t : P.Φ s → ℂ}
    (hprim : ERH.ThetaModel.IsPrimitiveMarkedTangentAt (ERH.canonicalCMStage P s) t p) :
    ERH.ThetaModel.IsPrimitiveMarkedTangentAt (ERH.canonicalCMStageOver P s M hFM) t p := by
  obtain ⟨e_p, _, _, _, _, _, he_zero, h_pt_U, _⟩ :=
    exists_canonicalCMStageOver_embValIso (P := P) (s := s) (p := p) M hFM
  intro τ
  obtain ⟨W, f, hW0, hf_reg, hderiv⟩ := hprim τ
  refine ⟨e_p.hom.left ⁻¹ᵁ W, f.pull e_p.hom.left, landsIn_preimage.mpr (he_zero.symm ▸ hW0),
    hf_reg.pull e_p.hom.left, ?_⟩
  simpa only [New.PointFn.pull, h_pt_U] using hderiv

/-- **M0 Canonical-Stage Transport of `HasCanonicalAuxBasis` (`EF-PLAN-002 · D3`):**
canonical two-block auxiliary basis at `p = P.d` on `TM`-independent `ERH.canonicalCMStage P s`
transports unconditionally to `ERH.canonicalCMStageOver P s M hFM`. -/
theorem hasCanonicalAuxBasis_canonicalCMStageOver
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} [PadicPlace P.d]
    (M : IntermediateField ℚ ℂ) [NumberField M] (hFM : ERH.canonicalCMStageField P s ≤ M)
    {t : P.Φ s → ℂ}
    (haux : (ERH.canonicalCMStage P s).chart.HasCanonicalAuxBasis t) :
    (ERH.canonicalCMStageOver P s M hFM).chart.HasCanonicalAuxBasis t := by
  obtain ⟨e_p, e_ch, π, he_left, opens, basis, _, _, h_pt_ic⟩ :=
    exists_canonicalCMStageOver_embValIso (P := P) (s := s) (p := P.d) M hFM
  obtain ⟨r, B_ser, D, i, hr, hi, hB, rest⟩ := haux
  have h_pt_inv (z : P.Φ s × Unit → ℂ) :
      ((ERH.canonicalCMStage P s).chart.integralChartPoint (p := P.d) z).left ≫ e_p.inv.left =
        ((ERH.canonicalCMStageOver P s M hFM).chart.integralChartPoint (p := P.d) z).left := by
    have hid : e_p.hom.left ≫ e_p.inv.left = 𝟙 _ := congrArg Over.Hom.left e_p.hom_inv_id
    exact (congrArg (· ≫ e_p.inv.left) (h_pt_ic z).symm).trans <|
      (Category.assoc _ _ _).trans <|
        (congrArg (((ERH.canonicalCMStageOver P s M hFM).chart.integralChartPoint (p := P.d) z).left ≫ ·) hid).trans
          (Category.comp_id _)
  let D_B : IntegralMarkedDisk P.d (fun z : P.Φ s × Unit → ℂ ↦
      ((ERH.canonicalCMStageOver P s M hFM).chart.integralChartPoint (p := P.d)
        (fun q ↦ (r q.1 * t q.1) * z q)).left) :=
    D.mapOfEq e_p.inv.left (fun z ↦ h_pt_inv _)
  let i_B := e_ch.symm i
  have hi_B : LandsIn (D_B.point ≫ (chartProjection (σ := M.val.toRingHom)
      (M := (ERH.canonicalCMStageOver P s M hFM).principal.model
        (ERH.canonicalCMStageOver P s M hFM).parallelogram) (p := P.d)).left)
      ((ERH.canonicalCMStageOver P s M hFM).principal.line.opens i_B) := by
    rw [opens i_B]
    have he_i : e_ch i_B = i := Equiv.apply_symm_apply e_ch i
    rw [he_i]
    apply landsIn_preimage.mpr
    have hid' : e_p.inv.left ≫ e_p.hom.left = 𝟙 _ := congrArg Over.Hom.left e_p.inv_hom_id
    have hcomp : (D_B.point ≫ (chartProjection (σ := M.val.toRingHom)
        (M := (ERH.canonicalCMStageOver P s M hFM).principal.model
          (ERH.canonicalCMStageOver P s M hFM).parallelogram) (p := P.d)).left) ≫ π =
        D.point ≫ (chartProjection (σ := (ERH.canonicalCMStageField P s).val.toRingHom)
          (M := (ERH.canonicalCMStage P s).principal.model
            (ERH.canonicalCMStage P s).parallelogram) (p := P.d)).left :=
      (Category.assoc _ _ _).trans <|
        (congrArg ((D.point ≫ e_p.inv.left) ≫ ·) he_left.symm).trans <|
          (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ _) ((Category.assoc _ _ _).trans <|
              (congrArg (D.point ≫ ·) hid').trans (Category.comp_id _)))
    rw [hcomp]
    exact hi
  have hB_B : ReadsTaylor (B_ser.rescale (fun q ↦ r q.1))
      (fun z ↦ (ERH.canonicalCMStageOver P s M hFM).chart.basis (fun q ↦ (r q.1 * t q.1) * z q) i_B) := by
    have h0_B : LandsIn ((ERH.canonicalCMStageOver P s M hFM).chart.point 0)
        ((ERH.canonicalCMStageOver P s M hFM).principal.line.opens i_B) := by
      have hc := ((ERH.canonicalCMStageOver P s M hFM).chart.originDisk
        (fun z q ↦ (r q.1 * t q.1) * z q) D_B).lands_center hi_B
      have h0f : (fun q : P.Φ s × Unit ↦ (r q.1 * t q.1) * (0 : P.Φ s × Unit → ℂ) q) = 0 := by
        ext q; simp
      rwa [h0f] at hc
    have hnear := ((ERH.canonicalCMStageOver P s M hFM).chart.holomorphic 0
      ((ERH.canonicalCMStageOver P s M hFM).principal.isSection.1 i_B) h0_B).1
    intro v
    obtain ⟨hA, hT⟩ := hB v
    have hcont : Continuous (fun c : ℂ ↦ fun q : P.Φ s × Unit ↦ (r q.1 * t q.1) * (c * v q)) := by
      fun_prop
    have htend : Filter.Tendsto (fun c : ℂ ↦ fun q : P.Φ s × Unit ↦ (r q.1 * t q.1) * (c * v q))
        (nhds 0) (nhds 0) := by
      have h0 : (fun q : P.Φ s × Unit ↦ (r q.1 * t q.1) * ((0 : ℂ) * v q)) = 0 := by
        ext q; simp
      simpa only [h0] using hcont.tendsto 0
    have hev : (fun c : ℂ ↦ (ERH.canonicalCMStageOver P s M hFM).chart.basis
        (fun q ↦ (r q.1 * t q.1) * (c • v) q) i_B) =ᶠ[nhds 0]
        (fun c : ℂ ↦ (ERH.canonicalCMStage P s).chart.basis
          (fun q ↦ (r q.1 * t q.1) * (c • v) q) i) := by
      filter_upwards [htend.eventually hnear] with c hc
      have hb := basis (fun q ↦ (r q.1 * t q.1) * (c * v q)) i_B hc
      have he_i : e_ch i_B = i := Equiv.apply_symm_apply e_ch i
      rw [he_i] at hb
      simpa only [Pi.smul_apply, smul_eq_mul] using hb
    exact ⟨hA.congr hev.symm, hT.trans (New.MarkedFrame.taylorAtZero_eq_of_germ hev.symm)⟩
  exact ⟨r, B_ser, D_B, i_B, hr, hi_B, hB_B, rest⟩

private theorem exists_jointStage_chartProjection
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s) :
    ∃ q_mc : R.modelStage.principal.group.left ⟶ R.chartStage.principal.group.left,
      (∀ z : P.Φ s × Unit → ℂ, R.modelStage.chart.point z ≫ q_mc = R.chartStage.chart.point z) ∧
      (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶ R.modelStage.principal.group).left ≫ q_mc =
        specMap (ringOfIntegersIncl R.chartField_le_modelK) ≫
          (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶ R.chartStage.principal.group).left := by
  let _ : ModuleObj (𝓞 (P.E s)) (ERH.canonicalCMStage P s).principal.group :=
    (ERH.canonicalCMStage P s).action
  let _ : ModuleObj (𝓞 (P.E s))
      (ERH.canonicalCMStageOver P s R.chartField R.le_chartField).principal.group :=
    R.chartStage.action
  let _ : ModuleObj (𝓞 (P.E s))
      (ERH.canonicalCMStageOver P s R.model.K R.le_modelK).principal.group :=
    R.modelStage.action
  obtain ⟨πC, _, cartC, _, markC, _⟩ :=
    ERH.canonicalCMStageOver_chartFrame P s R.chartField R.le_chartField
  obtain ⟨πM, _, cartM, _, markM, _⟩ :=
    ERH.canonicalCMStageOver_chartFrame P s R.model.K R.le_modelK
  have h_inc : specMap (ringOfIntegersIncl R.chartField_le_modelK) ≫
      specMap (ringOfIntegersIncl R.le_chartField) =
      specMap (ringOfIntegersIncl R.le_modelK) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  obtain ⟨q_mc, hq_mc_bc, hq_mc_comp⟩ :=
    New.IsGroupBaseChange.exists_factorThrough cartC cartM h_inc
  refine ⟨q_mc.left, fun z ↦ ?_, ?_⟩
  · apply cartC.isPullback.hom_ext
    · calc (R.modelStage.chart.point z ≫ q_mc.left) ≫ πC.left
          = R.modelStage.chart.point z ≫ (q_mc.left ≫ πC.left) := Category.assoc ..
        _ = R.modelStage.chart.point z ≫ πM.left :=
            congrArg (R.modelStage.chart.point z ≫ ·) hq_mc_comp
        _ = R.chartStage.chart.point z ≫ πC.left := (markM z).trans (markC z).symm
    · have h1 : (R.modelStage.chart.point z ≫ q_mc.left) ≫ R.chartStage.principal.group.hom =
          complexBase R.chartField.val.toRingHom := by
        calc (R.modelStage.chart.point z ≫ q_mc.left) ≫ R.chartStage.principal.group.hom
            = R.modelStage.chart.point z ≫ (q_mc.left ≫ R.chartStage.principal.group.hom) :=
              Category.assoc ..
          _ = R.modelStage.chart.point z ≫
                (R.modelStage.principal.group.hom ≫ specMap (ringOfIntegersIncl R.chartField_le_modelK)) :=
              congrArg (R.modelStage.chart.point z ≫ ·) (Over.w q_mc)
          _ = (R.modelStage.chart.point z ≫ R.modelStage.principal.group.hom) ≫
                specMap (ringOfIntegersIncl R.chartField_le_modelK) := (Category.assoc ..).symm
          _ = complexBase R.model.K.val.toRingHom ≫
                specMap (ringOfIntegersIncl R.chartField_le_modelK) :=
              congrArg (· ≫ specMap (ringOfIntegersIncl R.chartField_le_modelK))
                (Over.w (R.modelStage.chart.expMap z))
          _ = complexBase R.chartField.val.toRingHom := by
              change Spec.map _ ≫ Spec.map _ = Spec.map _
              rw [← Spec.map_comp]
              rfl
      exact h1.trans (Over.w (R.chartStage.chart.expMap z)).symm
  · have h1 : (Over.map (specMap (ringOfIntegersIncl R.chartField_le_modelK))).map
        (0 : Over.mk (𝟙 _) ⟶ R.modelStage.principal.group) ≫ q_mc =
        (0 : (Over.map (specMap (ringOfIntegersIncl R.chartField_le_modelK))).obj
          (Over.mk (𝟙 _)) ⟶ R.chartStage.principal.group) :=
      (hq_mc_bc.linear (U := Over.mk (𝟙 _))).map_zero
    have h2 : (Over.homMk (specMap (ringOfIntegersIncl R.chartField_le_modelK)) (by simp) :
        (Over.map (specMap (ringOfIntegersIncl R.chartField_le_modelK))).obj (Over.mk (𝟙 _)) ⟶
          Over.mk (𝟙 _)) ≫ (0 : Over.mk (𝟙 _) ⟶ R.chartStage.principal.group) = 0 :=
      AddMonObj.comp_zero _
    exact congrArg CommaMorphism.left (h1.trans h2.symm)

/-- **M1 Wave-32 `JointStageRealization` Good-Prime Data Constructor (`EF-PLAN-002 · D1`):**
for ANY `R : ERH.JointStageRealization P s` and ANY good unramified odd prime `p`
(`¬ p ∣ P.q₁ s`, `p ≠ P.d`) of ANY residue degree `f_w ≥ 1`, constructs the complete
`HasGoodPrimeMarkedStageData R.model R.modelStage ...` directly on `R.modelStage` from ONLY:
- `D2`: `R.modelStage.HasIntegralMarkedTangents (T := R.model)`, and
- `M-TANGENT`: `ERH.ThetaModel.IsPrimitiveMarkedTangentAt R.modelStage R.model.s_upper p`
(pulling back `R.originChartIdx`, `R.originOpen`, `R.originCoords`, `R.U_reads`, and `R.X_reads`
from `R.chartStage` to `R.modelStage` via `ERH.canonicalCMStageOver_chartFrame_between_zero` +
`ERH.canonicalCMStageOver_chartFrame` and calling `HasGoodPrimeMarkedStageData.of_primitiveAxes`!). -/
theorem hasGoodPrimeMarkedStageData_of_jointStageRealization
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (R : ERH.JointStageRealization P s)
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (hinteg : R.modelStage.HasIntegralMarkedTangents (T := R.model))
    (hprim_axis : ERH.ThetaModel.IsPrimitiveMarkedTangentAt R.modelStage R.model.s_upper p) :
    HasGoodPrimeMarkedStageData R.model R.modelStage R.modelStage.parallelogram
      (hasMarkedThetaPowers_of_stage R.modelStage) := by
  open New.MarkedFrame New.PointFn in
  let S := R.modelStage
  let D₀ := S.principal
  let A := (Over.pullback (integralBase R.model.K.val.toRingHom p)).obj D₀.group
  let U := ERH.ThetaModel.principalCartierUniformisation D₀ S.uniformisation p
  let β := New.Parameters.embValRingToValRingCp (p := p)
  let π_int : A.left ⟶ D₀.group.left :=
    Limits.pullback.fst D₀.group.hom (integralBase R.model.K.val.toRingHom p)
  -- Step 1: Transport `originChartIdx` and `U_reads` from `R.chartStage` to `R.modelStage`.
  obtain ⟨e_ch, he_zero, he_taylor⟩ :=
    ERH.canonicalCMStageOver_chartFrame_between_zero P s R.chartField R.model.K
      R.le_chartField R.le_modelK
  let i₀ := e_ch R.originChartIdx
  have h0_chart_line : LandsIn
      (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶ R.chartStage.principal.group).left
      (R.chartStage.principal.line.opens R.originChartIdx) :=
    R.origin_landsIn.mono R.originOpen_le_line
  have h0_model_line : LandsIn
      (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶ D₀.group).left
      (D₀.line.opens i₀) :=
    he_zero R.originChartIdx h0_chart_line
  have h0_chart_pt : LandsIn (R.chartStage.chart.point 0)
      (R.chartStage.principal.line.opens R.originChartIdx) := by
    have hpt0 : R.chartStage.chart.point 0 =
        complexBase R.chartField.val.toRingHom ≫
          (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶ R.chartStage.principal.group).left := by
      let q : Over.mk (complexBase R.chartField.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
        Over.homMk (complexBase R.chartField.val.toRingHom)
      change (R.chartStage.chart.expMap 0).left =
        (q ≫ (0 : Over.mk (𝟙 _) ⟶ R.chartStage.principal.group)).left
      rw [map_zero, AddMonObj.comp_zero]
      rfl
    rw [hpt0]
    exact h0_chart_line.comp _
  have hU : ∀ v, alongLine v (R.model.U.map R.model.K.val.toRingHom) =
      taylorAtZero (fun c : ℂ ↦
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.model.K.val.toRingHom)
          (M := D₀.model S.parallelogram) S.uniformisation S.lattice D₀.isSection
          ((hasMarkedThetaPowers_of_stage S).signedDivisor S.lattice S.parallelogram)).basis
            (fun j ↦ c * (R.model.s_upper j.1 * v j.1)) i₀ /
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.model.K.val.toRingHom)
          (M := D₀.model S.parallelogram) S.uniformisation S.lattice D₀.isSection
          ((hasMarkedThetaPowers_of_stage S).signedDivisor S.lattice S.parallelogram)).basis 0 i₀) := by
    intro v
    have h1 := R.U_reads v
    have hmul (c : ℂ) : (fun y : P.Φ s × Unit ↦ R.model.s_upper y.1 * (c * v y.1)) =
        (fun j : P.Φ s × Unit ↦ c * (R.model.s_upper j.1 * v j.1)) :=
      funext fun y ↦ mul_left_comm _ _ _
    simp_rw [hmul] at h1
    exact h1.trans ((he_taylor R.originChartIdx h0_chart_pt).2 R.model.s_upper v)
  let : ModuleObj ℤ D₀.group := New.instModuleObjInt
  have hH_i := New.Variety.isGroupBaseChange_counit (O := ℤ)
    (integralBase R.model.K.val.toRingHom p) (A := D₀.group)
  have hzero_pi : (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left ≫ π_int =
      integralBase R.model.K.val.toRingHom p ≫
        (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶ D₀.group).left := by
    have h := hH_i.pullSection_comp (0 : 𝟙_ _ ⟶ D₀.group)
    rw [map_zero] at h
    exact h
  have hi₀_int : LandsIn (integralZero (A := A) β ≫
      ((Over.mapPullbackAdj (integralBase R.model.K.val.toRingHom p)).counit.app D₀.group).left)
      ((D₀.model S.parallelogram).line.opens i₀) := by
    change LandsIn ((specMap β ≫ (0 : 𝟙_ _ ⟶ A).left) ≫ π_int) (D₀.line.opens i₀)
    rw [Category.assoc, hzero_pi, ← Category.assoc]
    exact h0_model_line.comp _
  -- Step 2: Obtain the canonical projection `q_mc : R.modelStage ⟶ R.chartStage`.
  obtain ⟨q_mc, hq_mark, h0_q⟩ := exists_jointStage_chartProjection R
  -- Step 3: Pull back `R.originOpen` and `R.originCoords` along `π_int ≫ q_mc` onto `A`.
  let φ_int : A.left ⟶ R.chartStage.principal.group.left := π_int ≫ q_mc
  let V : A.left.Opens := φ_int ⁻¹ᵁ R.originOpen
  have hzero : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V := by
    apply landsIn_preimage.mpr
    change LandsIn ((0 : 𝟙_ _ ⟶ A).left ≫ π_int ≫ q_mc) R.originOpen
    rw [← Category.assoc, hzero_pi, Category.assoc, h0_q, ← Category.assoc]
    exact R.origin_landsIn.comp _
  let z : P.Φ s → Γ(A.left, V) := fun j ↦ φ_int.appLE R.originOpen V le_rfl (R.originCoords j)
  let c₀ (τ : P.Φ s) : embValRing (p := p) :=
    PointFn.ofSection (z τ) (CommRingCat.of (embValRing (p := p)))
      (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left
  have hle_top : V ≤ A.hom ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
  let s_const (τ : P.Φ s) : Γ(A.left, V) :=
    A.hom.appLE ⊤ V hle_top
      ((Scheme.ΓSpecIso (CommRingCat.of (embValRing (p := p)))).inv (c₀ τ))
  let gX (τ : P.Φ s) : PointFn A.left := PointFn.ofSection (z τ - s_const τ)
  have hH_c := New.Variety.isGroupBaseChange_counit (O := ℤ)
    (complexBase R.model.K.val.toRingHom) (A := D₀.group)
  obtain ⟨j_fc, _, hj_fc⟩ := New.IsGroupBaseChange.exists_factorThrough hH_i hH_c
    ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := p)) ≫
      integralBase R.model.K.val.toRingHom p = complexBase R.model.K.val.toRingHom)
  have hpt_eq (w : P.Φ s → ℂ) : atGeneric U.expMap w ≫ φ_int = R.chartStage.chart.point (fun y ↦ w y.1) := by
    dsimp only [φ_int]
    rw [← Category.assoc]
    have h1 : atGeneric U.expMap w ≫ π_int = S.chart.point (fun y ↦ w y.1) := by
      rw [ERH.ThetaModel.principalCartierUniformisation_generic D₀ S.uniformisation hj_fc, Category.assoc]
      change (S.uniformisation.expMap fun i ↦ w i.1).left ≫
        (j_fc.left ≫ ((Over.mapPullbackAdj (integralBase R.model.K.val.toRingHom p)).counit.app D₀.group).left) = _
      rw [hj_fc]
      rfl
    rw [h1]
    exact hq_mark _
  have h0V_at0 : LandsIn (atGeneric U.expMap 0) V := by
    rw [atGeneric_expMap_zero]
    exact hzero.comp _
  have hconst_eval (τ : P.Φ s) {R' : CommRingCat} (q : Spec R' ⟶ A.left) (hq : LandsIn q V)
      (φ : embValRing (p := p) →+* R') (hφ : q ≫ A.hom = Spec.map (CommRingCat.ofHom φ)) :
      PointFn.ofSection (s_const τ) R' q = φ (c₀ τ) := by
    dsimp only [s_const]
    rw [PointFn.ofSection_appLE A.hom hle_top _ hq, hφ]
    simp only [PointFn.ofSection, landsIn_top, ↓reduceDIte]
    exact congrArg (fun f : CommRingCat.of (embValRing (p := p)) ⟶ R' ↦ f (c₀ τ))
      (by simp :
        (Scheme.ΓSpecIso (CommRingCat.of (embValRing (p := p)))).inv ≫
          (Spec.map (CommRingCat.ofHom φ)).appTop ≫ (Scheme.ΓSpecIso R').hom = CommRingCat.ofHom φ)
  have hsec_at0 (τ : P.Φ s) :
      algebraMap (embValRing (p := p)) ℂ (c₀ τ) =
        PointFn.ofSection (R.originCoords τ) (CommRingCat.of ℂ) (R.chartStage.chart.point 0) := by
    have h1 := PointFn.isRegularOn_ofSection (z τ)
      (CommRingCat.ofHom (algebraMap (embValRing (p := p)) ℂ))
      (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left hzero
    have h0_eq : Spec.map (CommRingCat.ofHom (algebraMap (embValRing (p := p)) ℂ)) ≫
        (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left =
        atGeneric U.expMap 0 := (atGeneric_expMap_zero U).symm
    rw [h0_eq] at h1
    rw [show algebraMap (embValRing (p := p)) ℂ (c₀ τ) =
      PointFn.ofSection (z τ) (CommRingCat.of ℂ) (atGeneric U.expMap 0) from h1.symm]
    change PointFn.ofSection (φ_int.appLE R.originOpen V le_rfl (R.originCoords τ)) (CommRingCat.of ℂ)
        (atGeneric U.expMap 0) = _
    rw [PointFn.ofSection_appLE φ_int le_rfl (R.originCoords τ) h0V_at0, hpt_eq 0]
    rfl
  have hgX_eval (τ : P.Φ s) (w : P.Φ s → ℂ) (hw : LandsIn (atGeneric U.expMap w) V) :
      gX τ (CommRingCat.of ℂ) (atGeneric U.expMap w) =
        PointFn.ofSection (R.originCoords τ) (CommRingCat.of ℂ) (R.chartStage.chart.point (fun y ↦ w y.1)) -
          PointFn.ofSection (R.originCoords τ) (CommRingCat.of ℂ) (R.chartStage.chart.point 0) := by
    change PointFn.ofSection (z τ - s_const τ) (CommRingCat.of ℂ) (atGeneric U.expMap w) = _
    have hsub : PointFn.ofSection (z τ - s_const τ) (CommRingCat.of ℂ) (atGeneric U.expMap w) =
        PointFn.ofSection (z τ) (CommRingCat.of ℂ) (atGeneric U.expMap w) -
          PointFn.ofSection (s_const τ) (CommRingCat.of ℂ) (atGeneric U.expMap w) := by
      simp [PointFn.ofSection]
    rw [hsub]
    have hz_w : PointFn.ofSection (z τ) (CommRingCat.of ℂ) (atGeneric U.expMap w) =
        PointFn.ofSection (R.originCoords τ) (CommRingCat.of ℂ) (R.chartStage.chart.point (fun y ↦ w y.1)) := by
      change PointFn.ofSection (φ_int.appLE R.originOpen V le_rfl (R.originCoords τ)) (CommRingCat.of ℂ)
          (atGeneric U.expMap w) = _
      rw [PointFn.ofSection_appLE φ_int le_rfl (R.originCoords τ) hw, hpt_eq w]
      rfl
    have hbase_w : atGeneric U.expMap w ≫ A.hom =
        Spec.map (CommRingCat.ofHom (algebraMap (embValRing (p := p)) ℂ)) :=
      Over.w (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫ U.expMap w)
    rw [hz_w, hconst_eval τ (atGeneric U.expMap w) hw (algebraMap (embValRing (p := p)) ℂ) hbase_w, hsec_at0]
  have hgX_line (τ : P.Φ s) (v : P.Φ s → ℂ) :
      alongLine v ((R.model.X τ).map R.model.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦ gX τ (CommRingCat.of ℂ)
          (atGeneric U.expMap (R.model.s_upper * (c • v)))) := by
    have h1 := R.X_reads τ v
    refine h1.trans (taylorAtZero_eq_of_germ ?_)
    have hnear := (U.holomorphicAt 0 (PointFn.isRegularOn_ofSection (z τ - s_const τ)) h0V_at0).1
    have hcont : Continuous (fun c : ℂ ↦ R.model.s_upper * (c • v)) :=
      continuous_const.mul (continuous_id.smul continuous_const)
    have ht : Filter.Tendsto (fun c : ℂ ↦ R.model.s_upper * (c • v)) (nhds 0) (nhds 0) := by
      simpa using hcont.tendsto 0
    filter_upwards [ht.eventually hnear] with c hc
    rw [hgX_eval τ _ hc]
    rfl
  exact HasGoodPrimeMarkedStageData.of_primitiveAxes
    (ERH.three_le_of_not_dvd_q₁ P hp_q1)
    (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)
    hinteg hprim_axis i₀ hi₀_int hU
    (fun _ ↦ V) (fun _ ↦ hzero.comp _) gX (fun τ ↦ PointFn.isRegularOn_ofSection (z τ - s_const τ)) hgX_line

/-- **Master M1 `JointStageRealization` Constructor (`EF-PLAN-002 · C-DIV-ASSEMBLE` / `D5`):**
constructs the EXACT live flagship divisibility structure
`CanonicalStageDivisibilityInputs P (fun s ↦ (R s).model) (fun s ↦ (R s).modelStage)`
consumed by `ERH.main_of_thetaModel_cubicalSections` (`EndpointInputs.lean:328–330, 396`, with
`C/END-16` `splitWildAsymmetric` already eliminated via `hasSplitWildOriginDisk_of_integralMarkedTangents`!)
from:
1. **`D2`:** ONE global projective power `N₀` of `d₀ • (ERH.canonicalCMStage P s).principal.line`
   (transported to `(R s).modelStage` via `exists_projEmbedding_canonicalCMStageOver`) +
   integral marked tangents `(R s).modelStage.HasIntegralMarkedTangents (T := (R s).model)` directly
   on `(R s).modelStage` (resolving `erh-31` Record 129 by avoiding bare-base splitting/principalization
   obstructions, and discharging BOTH `C/END-11` `markedSections` AND `C/END-16` `splitWild_rows`!);
2. **`M-TANGENT` (`carbon-8`):**
   `ERH.ThetaModel.IsPrimitiveMarkedTangentAt (R s).modelStage (R s).model.s_upper p`
   at every good unramified odd non-split prime `p` (discharging ALL of `D1`
   `HasGoodPrimeMarkedStageData` via `hasGoodPrimeMarkedStageData_of_jointStageRealization`!);
3. **`D3` (`carbon-23`):** `(ERH.canonicalCMStage P s).chart.HasCanonicalAuxBasis (R s).model.s_upper`
   at `p = P.d` (automatically transported to `(R s).modelStage` via
   `hasCanonicalAuxBasis_canonicalCMStageOver`!). -/
theorem canonicalStageDivisibilityInputs_of_jointStageRealization
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (h_proj : ∀ s : ℕ,
      ∃ (J₀ : Type) (_ : Finite J₀) (d₀ : ℕ)
        (N₀ : LineBundle (ERH.canonicalCMStage P s).principal.group.left J₀),
        N₀.IsProjEmbedding (ERH.canonicalCMStage P s).principal.group.hom ∧
        N₀.picClass = d₀ • (ERH.canonicalCMStage P s).principal.line.picClass)
    (h_tan : ∀ s : ℕ, (R s).modelStage.HasIntegralMarkedTangents (T := (R s).model))
    (h_prim_axis : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬SplitsCompletely P.F p → ¬p ∣ P.q₁ s → p ≠ P.d →
      ERH.ThetaModel.IsPrimitiveMarkedTangentAt (R s).modelStage (R s).model.s_upper p)
    (h_aux : ∀ (s : ℕ) [PadicPlace P.d],
      (ERH.canonicalCMStage P s).chart.HasCanonicalAuxBasis (R s).model.s_upper) :
    CanonicalStageDivisibilityInputs P (fun s ↦ (R s).model) (fun s ↦ (R s).modelStage) where
  stageData s := by
    obtain ⟨J₀, _, d₀, N₀, hN₀_emb, hN₀_cls⟩ := h_proj s
    obtain ⟨N, hN_emb, hN_cls⟩ :=
      exists_projEmbedding_canonicalCMStageOver (R s).model.K (R s).le_modelK hN₀_emb hN₀_cls
    exact ⟨J₀, inferInstance, d₀, N, hN_emb, hN_cls, h_tan s,
      fun p _ _ hns hp_q1 hp_d ↦
        hasGoodPrimeMarkedStageData_of_jointStageRealization (R s) hp_q1 hp_d (h_tan s)
          (h_prim_axis s p hns hp_q1 hp_d)⟩
  auxCanonicalBasis s _ :=
    hasCanonicalAuxBasis_canonicalCMStageOver (R s).model.K (R s).le_modelK (h_aux s)

/-! ### Unification of Lane D (`h_div_stage`) with Wave-33 `h_conj_axes` & `hFJ_proj` -/

/-- **Tower Pullback of a Global Projective Power (`ERH.canonicalCMStageOver`):**
for any tower `ERH.canonicalCMStageField P s ≤ F₁ ≤ F₂`, pulls back any projective power `N_q`
of `q_emb • (ERH.canonicalCMStageOver P s F₁ hF₁).principal.line` directly onto
`ERH.canonicalCMStageOver P s F₂ hF₂`. -/
theorem exists_projEmbedding_canonicalCMStageOver_of_le
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ}
    {F₁ F₂ : IntermediateField ℚ ℂ} [NumberField F₁] [NumberField F₂]
    (hF₁ : ERH.canonicalCMStageField P s ≤ F₁) (hF₂ : ERH.canonicalCMStageField P s ≤ F₂)
    (h₁₂ : F₁ ≤ F₂)
    {q_emb : ℕ} {I_q : Type} [Finite I_q]
    {N_q : LineBundle (ERH.canonicalCMStageOver P s F₁ hF₁).principal.group.left I_q}
    (hN_cls : N_q.picClass = q_emb • (ERH.canonicalCMStageOver P s F₁ hF₁).principal.line.picClass)
    (hN_emb : N_q.IsProjEmbedding (ERH.canonicalCMStageOver P s F₁ hF₁).principal.group.hom) :
    ∃ N : LineBundle (ERH.canonicalCMStageOver P s F₂ hF₂).principal.group.left I_q,
      N.IsProjEmbedding (ERH.canonicalCMStageOver P s F₂ hF₂).principal.group.hom ∧
      N.picClass = q_emb • (ERH.canonicalCMStageOver P s F₂ hF₂).principal.line.picClass := by
  let _ : ModuleObj (𝓞 (P.E s)) ((ERH.canonicalCMStage P s).toIntegralCMStage P s).principal.group :=
    (ERH.canonicalCMStage P s).action
  let _ : ModuleObj (𝓞 (P.E s))
      ((ERH.canonicalCMStageOver P s F₁ hF₁).toIntegralCMStage P s).principal.group :=
    (ERH.canonicalCMStageOver P s F₁ hF₁).action
  let _ : ModuleObj (𝓞 (P.E s))
      ((ERH.canonicalCMStageOver P s F₂ hF₂).toIntegralCMStage P s).principal.group :=
    (ERH.canonicalCMStageOver P s F₂ hF₂).action
  obtain ⟨π₁, cart₁, pic₁, -⟩ := ERH.canonicalCMStageOver_signedPullback P s F₁ hF₁
  obtain ⟨π₂, cart₂, pic₂, -⟩ := ERH.canonicalCMStageOver_signedPullback P s F₂ hF₂
  have h_inc : specMap (ringOfIntegersIncl h₁₂) ≫ specMap (ringOfIntegersIncl hF₁) =
      specMap (ringOfIntegersIncl hF₂) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  obtain ⟨q₁₂, hq₁₂_bc, hq₁₂_comp⟩ := New.IsGroupBaseChange.exists_factorThrough cart₁ cart₂ h_inc
  refine ⟨N_q.pull q₁₂.left, hN_emb.of_isPullback hq₁₂_bc.isPullback, ?_⟩
  have hpic₁₂ : New.Pic.pull q₁₂.left (ERH.canonicalCMStageOver P s F₁ hF₁).principal.line.picClass =
      (ERH.canonicalCMStageOver P s F₂ hF₂).principal.line.picClass :=
    (congrArg (New.Pic.pull q₁₂.left) pic₁).trans <|
      (New.Pic.pull_comp π₁.left q₁₂.left _).symm.trans <|
        (congrArg (fun f ↦ New.Pic.pull f (ERH.canonicalCMStage P s).principal.line.picClass) hq₁₂_comp).trans
          pic₂.symm
  change New.Pic.pull q₁₂.left N_q.picClass = q_emb • _
  rw [hN_cls]
  exact (map_nsmul (New.Pic.pull q₁₂.left) q_emb _).trans (congrArg (q_emb • ·) hpic₁₂)

/-- **Wave-33 `hFJ_proj` Pullback (`R.chartStage` → `R.modelStage`):**
pulls back ANY projective power `N_q` of `q_emb • R.chartStage.principal.line` (matching
`EndpointInputs.lean:335–340`'s `hFJ_proj`) directly onto `R.modelStage`! -/
theorem exists_projEmbedding_modelStage_of_chartStage
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    {q_emb : ℕ} {I_q : Type} [Finite I_q]
    {N_q : LineBundle R.chartStage.principal.group.left I_q}
    (hN_cls : N_q.picClass = q_emb • R.chartStage.principal.line.picClass)
    (hN_emb : N_q.IsProjEmbedding R.chartStage.principal.group.hom) :
    ∃ N : LineBundle R.modelStage.principal.group.left I_q,
      N.IsProjEmbedding R.modelStage.principal.group.hom ∧
      N.picClass = q_emb • R.modelStage.principal.line.picClass :=
  exists_projEmbedding_canonicalCMStageOver_of_le R.le_chartField R.le_modelK R.chartField_le_modelK
    hN_cls hN_emb

/-- **Wave-33 `h_conj_axes` → `D1` Good-Prime Data (`C/END-12..15`):**
for ANY `JR : ERH.JointStageRealization P s` satisfying `ERH.ConjugateAssembly.HasPrimitiveJointAxesAt JR`
(the EXACT predicate of `h_conj_axes` at `EndpointInputs.lean:332–333`!) and ANY good unramified odd prime `p`
(`¬ p ∣ P.q₁ s`, `p ≠ P.d`), constructs `HasGoodPrimeMarkedStageData JR.model JR.modelStage ...` with
ZERO extra hypotheses via `CanonicalStageHeightSum.mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix`
+ `CMCartierMarkedStage.exists_modelStage_goodPrimeData_of_jointStageRealization_of_integralEigenlines`! -/
theorem hasGoodPrimeMarkedStageData_of_primitiveJointAxesAt
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (JR : ERH.JointStageRealization P s)
    (h_prim : ERH.ConjugateAssembly.HasPrimitiveJointAxesAt JR)
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d) :
    HasGoodPrimeMarkedStageData JR.model JR.modelStage JR.modelStage.parallelogram
      (hasMarkedThetaPowers_of_stage JR.modelStage) := by
  let R := ERH.CanonicalHeightSum.modelStageReciprocity JR
  let _ : NumberField R.field := R.numberField
  obtain ⟨_, hmem_iff⟩ :=
    ERH.CanonicalHeightSum.mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix JR
  have h_eig : ∀ (τ : P.Φ s) (y : R.field),
      (∀ i : P.Φ s,
        y * IntermediateField.inclusion R.extendsModel (coeff (Finsupp.single τ 1) (JR.model.X i)) ∈
          (algebraMap (𝓞 R.field) R.field).range) ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range := by
    intro τ y
    rw [← h_prim τ y, hmem_iff (Pi.single τ y)]
    refine forall_congr' fun i ↦ ?_
    have hmul :
        Matrix.mulVec
          ((ERH.CanonicalHeightSum.xLinearMatrix JR).map (IntermediateField.inclusion R.extendsModel).toRingHom)
          (Pi.single τ y) i =
        y * IntermediateField.inclusion R.extendsModel (coeff (Finsupp.single τ 1) (JR.model.X i)) := by
      simp [Matrix.mulVec, dotProduct, ERH.CanonicalHeightSum.xLinearMatrix, Pi.single_apply, mul_comm]
    rw [hmul]
  exact ERH.ThetaModel.exists_modelStage_goodPrimeData_of_jointStageRealization_of_integralEigenlines
    JR R.field R.extendsModel h_eig hp_q1 hp_d

/-- **Wave-33 `h_conj_axes` → `D2` Integral Marked Tangents (`C/END-11` & `C/END-16`):**
for ANY `JR : ERH.JointStageRealization P s` satisfying `ERH.ConjugateAssembly.HasPrimitiveJointAxesAt JR`
(the EXACT predicate of `h_conj_axes` at `EndpointInputs.lean:332–333`!), proves
`JR.modelStage.HasIntegralMarkedTangents (T := JR.model)` (discharging BOTH `C/END-11` `markedSections`
AND `C/END-16` `splitWild_rows`!) with ZERO extra hypotheses! -/
theorem hasIntegralMarkedTangents_of_primitiveJointAxesAt
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_prim : ERH.ConjugateAssembly.HasPrimitiveJointAxesAt JR) :
    JR.modelStage.HasIntegralMarkedTangents (T := JR.model) := by
  let R := ERH.CanonicalHeightSum.modelStageReciprocity JR
  let _ : NumberField R.field := R.numberField
  obtain ⟨_, hmem_iff⟩ :=
    ERH.CanonicalHeightSum.mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix JR
  have hint_coeff (i τ : P.Φ s) :
      coeff (Finsupp.single τ 1) (JR.model.X i) ∈
        (algebraMap (𝓞 JR.model.K) JR.model.K).range := by
    have h1 := (hmem_iff (Pi.single τ 1)).mp ((h_prim τ 1).mpr ⟨1, map_one _⟩) i
    have hmul :
        Matrix.mulVec
          ((ERH.CanonicalHeightSum.xLinearMatrix JR).map (IntermediateField.inclusion R.extendsModel).toRingHom)
          (Pi.single τ 1) i =
        IntermediateField.inclusion R.extendsModel (coeff (Finsupp.single τ 1) (JR.model.X i)) := by
      simp [Matrix.mulVec, dotProduct, ERH.CanonicalHeightSum.xLinearMatrix, Pi.single_apply]
    rw [hmul] at h1
    obtain ⟨a, ha⟩ := h1
    have hint_inc : IsIntegral ℤ
        (IntermediateField.inclusion R.extendsModel (coeff (Finsupp.single τ 1) (JR.model.X i))) := by
      rw [← ha]; exact a.2
    have hint_K : IsIntegral ℤ (coeff (Finsupp.single τ 1) (JR.model.X i)) :=
      (isIntegral_algHom_iff ((IntermediateField.inclusion R.extendsModel).restrictScalars ℤ)
        (IntermediateField.inclusion R.extendsModel).injective).mp hint_inc
    exact ⟨⟨coeff (Finsupp.single τ 1) (JR.model.X i), hint_K⟩, rfl⟩
  -- Pull back `JR.originOpen` / `JR.originCoords` onto `JR.modelStage` as an `𝓞 (P.E s)`-Lie chart.
  let _ : ModuleObj (𝓞 (P.E s)) (ERH.canonicalCMStage P s).principal.group :=
    (ERH.canonicalCMStage P s).action
  let _ : ModuleObj (𝓞 (P.E s))
      (ERH.canonicalCMStageOver P s JR.chartField JR.le_chartField).principal.group :=
    JR.chartStage.action
  let _ : ModuleObj (𝓞 (P.E s))
      (ERH.canonicalCMStageOver P s JR.model.K JR.le_modelK).principal.group :=
    JR.modelStage.action
  obtain ⟨πC, _, cartC, _, markC, _⟩ :=
    ERH.canonicalCMStageOver_chartFrame P s JR.chartField JR.le_chartField
  obtain ⟨πM, _, cartM, _, markM, _⟩ :=
    ERH.canonicalCMStageOver_chartFrame P s JR.model.K JR.le_modelK
  have h_inc : specMap (ringOfIntegersIncl JR.chartField_le_modelK) ≫
      specMap (ringOfIntegersIncl JR.le_chartField) =
      specMap (ringOfIntegersIncl JR.le_modelK) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  obtain ⟨p_mc, hp_mc, hp_comp⟩ := New.IsGroupBaseChange.exists_factorThrough cartC cartM h_inc
  have hmark (z : P.Φ s × Unit → ℂ) :
      JR.modelStage.chart.point z ≫ p_mc.left = JR.chartStage.chart.point z := by
    apply cartC.isPullback.hom_ext
    · calc (JR.modelStage.chart.point z ≫ p_mc.left) ≫ πC.left
          = JR.modelStage.chart.point z ≫ (p_mc.left ≫ πC.left) := Category.assoc ..
        _ = JR.modelStage.chart.point z ≫ πM.left :=
            congrArg (JR.modelStage.chart.point z ≫ ·) hp_comp
        _ = JR.chartStage.chart.point z ≫ πC.left := (markM z).trans (markC z).symm
    · have h1 : (JR.modelStage.chart.point z ≫ p_mc.left) ≫ JR.chartStage.principal.group.hom =
          complexBase JR.chartField.val.toRingHom := by
        calc (JR.modelStage.chart.point z ≫ p_mc.left) ≫ JR.chartStage.principal.group.hom
            = JR.modelStage.chart.point z ≫ (p_mc.left ≫ JR.chartStage.principal.group.hom) :=
              Category.assoc ..
          _ = JR.modelStage.chart.point z ≫
                (JR.modelStage.principal.group.hom ≫ specMap (ringOfIntegersIncl JR.chartField_le_modelK)) :=
              congrArg (JR.modelStage.chart.point z ≫ ·) (Over.w p_mc)
          _ = (JR.modelStage.chart.point z ≫ JR.modelStage.principal.group.hom) ≫
                specMap (ringOfIntegersIncl JR.chartField_le_modelK) := (Category.assoc ..).symm
          _ = complexBase JR.model.K.val.toRingHom ≫
                specMap (ringOfIntegersIncl JR.chartField_le_modelK) :=
              congrArg (· ≫ specMap (ringOfIntegersIncl JR.chartField_le_modelK))
                (Over.w (JR.modelStage.chart.expMap z))
          _ = complexBase JR.chartField.val.toRingHom := by
              change Spec.map _ ≫ Spec.map _ = Spec.map _
              rw [← Spec.map_comp]
              rfl
      exact h1.trans (Over.w (JR.chartStage.chart.expMap z)).symm
  let V_M : JR.modelStage.principal.group.left.Opens := p_mc.left ⁻¹ᵁ JR.originOpen
  let z_M : P.Φ s → Γ(JR.modelStage.principal.group.left, V_M) := New.pullChart p_mc JR.originCoords
  have hz_M_etale : New.IsEtaleChart JR.modelStage.principal.group.hom V_M z_M :=
    JR.originCoords_isEtale.baseChange hp_mc
  have h0_M : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 JR.model.K)))) ⟶
      JR.modelStage.principal.group).left V_M := by
    let b01 := specMap (ringOfIntegersIncl JR.chartField_le_modelK)
    have h1 : (Over.map b01).map (0 : Over.mk (𝟙 _) ⟶ JR.modelStage.principal.group) ≫ p_mc =
        (0 : (Over.map b01).obj (Over.mk (𝟙 _)) ⟶ JR.chartStage.principal.group) :=
      (hp_mc.linear (U := Over.mk (𝟙 _))).map_zero
    have h2 : (Over.homMk b01 (by simp) :
        (Over.map b01).obj (Over.mk (𝟙 _)) ⟶ Over.mk (𝟙 _)) ≫
        (0 : Over.mk (𝟙 _) ⟶ JR.chartStage.principal.group) = 0 := AddMonObj.comp_zero _
    have h0_comp : (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 JR.model.K)))) ⟶
        JR.modelStage.principal.group).left ≫ p_mc.left =
        b01 ≫ (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 JR.chartField)))) ⟶
          JR.chartStage.principal.group).left :=
      congrArg CommaMorphism.left (h1.trans h2.symm)
    exact landsIn_preimage.2 (h0_comp ▸ JR.origin_landsIn.comp _)
  let _ : ModuleObj (𝓞 (P.E s)) JR.modelStage.principal.group := JR.modelStage.action
  let eFin : P.Φ s ≃ Fin (Fintype.card (P.Φ s)) := Fintype.equivFin (P.Φ s)
  have hz_fin : New.IsEtaleChart JR.modelStage.principal.group.hom V_M (z_M ∘ eFin.symm) :=
    hz_M_etale.reindex eFin.symm
  obtain ⟨m_fin, hm_fin⟩ := hz_fin.exists_isLieChart_on_base (O := 𝓞 (P.E s))
    (𝟙 (Spec (CommRingCat.of (𝓞 JR.model.K)))) h0_M
  have hz_fin_gen : New.IsLieChart JR.modelStage.principal.group (New.Arakelov.genericBase JR.model.K)
      V_M (z_M ∘ eFin.symm)
      (fun a ↦ (m_fin a).map (CommRingCat.ofHom (algebraMap (𝓞 JR.model.K) JR.model.K))) :=
    hm_fin (Category.comp_id _)
  have hz_M_lie : New.IsLieChart JR.modelStage.principal.group (New.Arakelov.genericBase JR.model.K)
      V_M z_M (fun a ↦ ((m_fin a).map
        (CommRingCat.ofHom (algebraMap (𝓞 JR.model.K) JR.model.K))).submatrix eFin eFin) := by
    have hre := hz_fin_gen.reindex eFin
    have hcomp_eq : (z_M ∘ eFin.symm) ∘ eFin = z_M := by ext i; simp
    simpa only [hcomp_eq] using hre
  -- Apply `exists_integral_tangent_of_jet_coords` at each marked direction `j = (τ, ())`!
  rintro ⟨τ, ⟨⟩⟩
  let c : P.Φ s → JR.model.K := fun i ↦ coeff (Finsupp.single τ 1) (JR.model.X i)
  have hc_lat : c ∈ New.Arakelov.lieLattice JR.modelStage.principal.group z_M :=
    (ERH.CanonicalHeightSum.mem_lieLattice_iff_range_of_isEtaleChart_zero hz_M_lie h0_M c).2
      (fun i ↦ hint_coeff i τ)
  have hcoords (i : P.Φ s) :
      fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
          New.PointFn.ofSection (z_M i) (CommRingCat.of ℂ)
            ((JR.modelStage.geometricChart (TM := JR.model)).chart.expMap v).left) 0
        (Pi.single (τ, ()) (JR.model.s_upper τ)) = JR.model.K.val (c i) := by
    have hread := congrArg (PowerSeries.coeff 1) (JR.X_reads i (Pi.single τ 1))
    have hLHS :
        PowerSeries.coeff 1
          (rename (fun _ : P.Φ s ↦ ()) (rescale (Pi.single τ 1) ((JR.model.X i).map JR.model.K.val.toRingHom))) =
        JR.model.K.val (c i) := by
      change coeff (Finsupp.single () 1)
          (rename (fun _ : P.Φ s ↦ ()) (rescale (Pi.single τ 1) ((JR.model.X i).map JR.model.K.val.toRingHom))) = _
      rw [MvPowerSeries.coeff_rename]
      have hset : (fun d : P.Φ s →₀ ℕ ↦ Finsupp.mapDomain (fun _ : P.Φ s ↦ ()) d) ⁻¹' {Finsupp.single () 1} =
          Set.range (fun σ : P.Φ s ↦ Finsupp.single σ 1) := by
        ext d
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range]
        constructor
        · intro hd
          have hsum : ∑ σ : P.Φ s, d σ = 1 := by
            have h1 := congrArg (fun f : Unit →₀ ℕ ↦ f ()) hd
            have hmap : (Finsupp.mapDomain (fun _ : P.Φ s ↦ ()) d) () = ∑ σ : P.Φ s, d σ := by
              rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
              simp
            simpa [hmap, Finsupp.single_eq_same] using h1
          have hne0 : ∃ σ : P.Φ s, d σ ≠ 0 := by
            by_contra! hall; simp [hall] at hsum
          obtain ⟨σ, hσ⟩ := hne0
          refine ⟨σ, ?_⟩
          ext ρ
          by_cases hρσ : ρ = σ
          · subst hρσ
            have hle : d ρ ≤ ∑ σ' : P.Φ s, d σ' :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ρ)
            simp only [Finsupp.single_eq_same]; omega
          · have hle : d ρ + d σ ≤ ∑ σ' : P.Φ s, d σ' := by
              have h2 : ∑ σ' ∈ ({ρ, σ} : Finset (P.Φ s)), d σ' ≤ ∑ σ' : P.Φ s, d σ' :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
              rwa [Finset.sum_pair hρσ] at h2
            simp only [Finsupp.single_eq_of_ne hρσ]; omega
        · rintro ⟨σ, rfl⟩; rw [Finsupp.mapDomain_single]
      rw [show (∑ x ∈ _, _) = ∑ x ∈ Finset.univ.image (fun σ : P.Φ s ↦ Finsupp.single σ 1),
          coeff x (rescale (Pi.single τ 1) ((JR.model.X i).map JR.model.K.val.toRingHom)) from
        Finset.sum_congr (by
          ext d
          simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
            Finset.mem_image, Finset.mem_univ, true_and]
          simpa [eq_comm] using Set.ext_iff.1 hset d) (fun _ _ ↦ rfl)]
      rw [Finset.sum_image (fun a _ b _ h ↦ by
        by_contra hne
        have h1 := congrArg (fun f : P.Φ s →₀ ℕ ↦ f a) h
        simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h1)]
      rw [Finset.sum_eq_single τ]
      · simp [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_map, c]
      · intro σ _ hστ; simp [MvPowerSeries.coeff_rescale, Pi.single_eq_of_ne hστ]
      · intro h; exact absurd (Finset.mem_univ τ) h
    have hRHS :
        PowerSeries.coeff 1
          (New.taylorAtZero (fun c₀ : ℂ ↦
            New.PointFn.ofSection (JR.originCoords i) (CommRingCat.of ℂ)
              (JR.chartStage.chart.point (fun y ↦ JR.model.s_upper y.1 * (c₀ * (Pi.single τ 1 : P.Φ s → ℂ) y.1))) -
            New.PointFn.ofSection (JR.originCoords i) (CommRingCat.of ℂ)
              (JR.chartStage.chart.point 0))) =
        fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
            New.PointFn.ofSection (z_M i) (CommRingCat.of ℂ)
              ((JR.modelStage.geometricChart (TM := JR.model)).chart.expMap v).left) 0
          (Pi.single (τ, ()) (JR.model.s_upper τ)) := by
      have hfn :
          (fun c₀ : ℂ ↦
            New.PointFn.ofSection (JR.originCoords i) (CommRingCat.of ℂ)
              (JR.chartStage.chart.point (fun y ↦ JR.model.s_upper y.1 * (c₀ * (Pi.single τ 1 : P.Φ s → ℂ) y.1))) -
            New.PointFn.ofSection (JR.originCoords i) (CommRingCat.of ℂ)
              (JR.chartStage.chart.point 0)) =
          (fun c₀ : ℂ ↦
            New.PointFn.ofSection (z_M i) (CommRingCat.of ℂ)
              (JR.modelStage.chart.point (c₀ • (Pi.single (τ, ()) (JR.model.s_upper τ) : P.Φ s × Unit → ℂ))) -
            New.PointFn.ofSection (z_M i) (CommRingCat.of ℂ)
              (JR.modelStage.chart.point 0)) := by
        funext c₀
        have harg : (fun y : P.Φ s × Unit ↦ JR.model.s_upper y.1 * (c₀ * (Pi.single τ 1 : P.Φ s → ℂ) y.1)) =
            c₀ • (Pi.single (τ, ()) (JR.model.s_upper τ) : P.Φ s × Unit → ℂ) := by
          ext ⟨σ, ⟨⟩⟩
          by_cases hστ : σ = τ <;> simp [hστ, mul_comm]
        rw [harg, ← hmark _, ← hmark 0]
        exact congrArg₂ (· - ·)
          (New.ofSection_pull (p := p_mc) (JR.originCoords i) (CommRingCat.of ℂ) _).symm
          (New.ofSection_pull (p := p_mc) (JR.originCoords i) (CommRingCat.of ℂ) _).symm
      rw [hfn, New.coeff_taylorAtZero, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one,
        deriv_sub_const]
      have h0V : LandsIn (JR.modelStage.chart.point 0) V_M := by
        have hpt0 : JR.modelStage.chart.point 0 =
            complexBase JR.model.K.val.toRingHom ≫
              (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 JR.model.K)))) ⟶ JR.modelStage.principal.group).left := by
          let q : Over.mk (complexBase JR.model.K.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
            Over.homMk (complexBase JR.model.K.val.toRingHom)
          change (JR.modelStage.chart.expMap 0).left =
            (q ≫ (0 : Over.mk (𝟙 _) ⟶ JR.modelStage.principal.group)).left
          rw [map_zero, AddMonObj.comp_zero]
          rfl
        rw [hpt0]
        exact h0_M.comp _
      have hdiff : DifferentiableAt ℂ (fun v : P.Φ s × Unit → ℂ ↦
          New.PointFn.ofSection (z_M i) (CommRingCat.of ℂ) (JR.modelStage.chart.point v)) 0 :=
        ((JR.modelStage.chart.holomorphic 0 (New.PointFn.isRegularOn_ofSection (z_M i)) h0V).2).differentiableAt
      have hdiff' : HasFDerivAt (fun v : P.Φ s × Unit → ℂ ↦
          New.PointFn.ofSection (z_M i) (CommRingCat.of ℂ) (JR.modelStage.chart.point v))
          (fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
            New.PointFn.ofSection (z_M i) (CommRingCat.of ℂ) (JR.modelStage.chart.point v)) 0)
          ((0 : ℂ) • (Pi.single (τ, ()) (JR.model.s_upper τ) : P.Φ s × Unit → ℂ)) := by
        simpa only [zero_smul] using hdiff.hasFDerivAt
      have hline : HasDerivAt (fun c₀ : ℂ ↦ c₀ • (Pi.single (τ, ()) (JR.model.s_upper τ) : P.Φ s × Unit → ℂ))
          (Pi.single (τ, ()) (JR.model.s_upper τ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const
          (Pi.single (τ, ()) (JR.model.s_upper τ) : P.Φ s × Unit → ℂ)
      exact (hdiff'.comp_hasDerivAt (0 : ℂ) hline).deriv
    exact hRHS.symm.trans (hread.symm.trans hLHS)
  exact New.Arakelov.exists_integral_tangent_of_jet_coords hz_M_lie JR.model.K.val.toRingHom
    (JR.modelStage.geometricChart (TM := JR.model)).chart.expMap
    ((JR.modelStage.geometricChart (TM := JR.model)).chart.holomorphic 0)
    (Pi.single (τ, ()) (JR.model.s_upper τ)) c hc_lat hcoords

/-- **Wave-33 Unified Endpoint Constructor (`EF-PLAN-002 · C-DIV-ASSEMBLE`):**
constructs the ENTIRE live flagship divisibility structure
`CanonicalStageDivisibilityInputs P (fun s ↦ (R s).model) (fun s ↦ (R s).modelStage)`
(`EndpointInputs.lean:328–330`) directly from the EXACT SAME TWO BINDERS already carried by
`ERH.main_of_thetaModel_cubicalSections` (`h_conj_axes` `HasPrimitiveJointAxesAt` + `hFJ_proj`
`N_q` on `(R s).chartStage`) plus ONLY `h_aux` (`D3` / `C/END-17` at `p = P.d`)!
Discharges `C/END-11` (`markedSections`), `C/END-12..15` (`cmField_bounds`), AND `C/END-16`
(`splitWild_rows`) simultaneously with ZERO extra divisibility hypotheses! -/
theorem canonicalStageDivisibilityInputs_of_primitiveJointAxes_and_proj
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (h_prim_axes : ∀ s : ℕ, ERH.ConjugateAssembly.HasPrimitiveJointAxesAt (R s))
    (h_proj : ∀ s : ℕ,
      ∃ (q_emb : ℕ) (I_q : Type) (_ : Finite I_q)
        (N_q : LineBundle (R s).chartStage.principal.group.left I_q),
        N_q.picClass = q_emb • (R s).chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding (R s).chartStage.principal.group.hom)
    (h_aux : ∀ (s : ℕ) [PadicPlace P.d],
      (ERH.canonicalCMStage P s).chart.HasCanonicalAuxBasis (R s).model.s_upper) :
    CanonicalStageDivisibilityInputs P (fun s ↦ (R s).model) (fun s ↦ (R s).modelStage) where
  stageData s := by
    obtain ⟨q_emb, I_q, _, N_q, hN_cls, hN_emb⟩ := h_proj s
    obtain ⟨N, hN_emb', hN_cls'⟩ :=
      exists_projEmbedding_modelStage_of_chartStage (R s) hN_cls hN_emb
    exact ⟨I_q, inferInstance, q_emb, N, hN_emb', hN_cls',
      hasIntegralMarkedTangents_of_primitiveJointAxesAt (R s) (h_prim_axes s),
      fun p _ _ _ hp_q1 hp_d ↦
        hasGoodPrimeMarkedStageData_of_primitiveJointAxesAt (R s) (h_prim_axes s) hp_q1 hp_d⟩
  auxCanonicalBasis s _ :=
    hasCanonicalAuxBasis_canonicalCMStageOver (R s).model.K (R s).le_modelK (h_aux s)

/-- **Unconditional Axis-Primitive Normalization (`carbon-1` `exists_primitiveAxes_jointStageRealization`):**
replaces any `JR : ERH.JointStageRealization P s` by a rescaled `ERH.JointStageRealization P s`
carrying the exact same `chartField` (`chartStage`), `F_vac`, and `JR.model.K ≤ K'`, with
`ERH.ConjugateAssembly.HasPrimitiveJointAxesAt` holding **unconditionally** (ZERO `h_conj_axes`)! -/
noncomputable def primitiveJointStageRealization
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    ERH.JointStageRealization P s :=
  (ERH.ConjugateHostEndpoint.exists_primitiveAxes_jointStageRealization JR).choose

lemma primitiveJointStageRealization_chartField
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    (primitiveJointStageRealization JR).chartField = JR.chartField :=
  (ERH.ConjugateHostEndpoint.exists_primitiveAxes_jointStageRealization JR).choose_spec.1

lemma primitiveJointStageRealization_le_modelK
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    JR.model.K ≤ (primitiveJointStageRealization JR).model.K :=
  (ERH.ConjugateHostEndpoint.exists_primitiveAxes_jointStageRealization JR).choose_spec.2.1

lemma primitiveJointStageRealization_F_vac
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    (primitiveJointStageRealization JR).model.F_vac = JR.model.F_vac :=
  (ERH.ConjugateHostEndpoint.exists_primitiveAxes_jointStageRealization JR).choose_spec.2.2.1

theorem primitiveJointStageRealization_hasPrimitiveJointAxesAt
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    ERH.ConjugateAssembly.HasPrimitiveJointAxesAt (primitiveJointStageRealization JR) :=
  (ERH.ConjugateHostEndpoint.exists_primitiveAxes_jointStageRealization JR).choose_spec.2.2.2

/-- **ZERO-`h_conj_axes` Unified Endpoint Constructor (`EF-PLAN-002 · C-DIV-ASSEMBLE`):**
for **ANY** `R : ∀ s, ERH.JointStageRealization P s` (**ZERO `h_conj_axes`**, ZERO `h_tan`, ZERO
`h_prim_axis`!), constructs the ENTIRE live flagship divisibility structure
`CanonicalStageDivisibilityInputs` on `R' s := primitiveJointStageRealization (R s)` directly from
ONLY:
1. `h_proj`: a finite projective power `N_q` on `(R s).chartStage` (matching `hFJ_proj`), and
2. `h_aux`: `(ERH.canonicalCMStage P s).chart.HasCanonicalAuxBasis (R' s).model.s_upper` at `p = P.d`!
Discharges `h_conj_axes`, `C/END-11` (`markedSections`), `C/END-12..15` (`cmField_bounds`), AND
`C/END-16` (`splitWild_rows`) **UNCONDITIONALLY** on `R'` simultaneously! -/
theorem canonicalStageDivisibilityInputs_of_primitiveJointStageRealization
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (h_proj : ∀ s : ℕ,
      ∃ (q_emb : ℕ) (I_q : Type) (_ : Finite I_q)
        (N_q : LineBundle (R s).chartStage.principal.group.left I_q),
        N_q.picClass = q_emb • (R s).chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding (R s).chartStage.principal.group.hom)
    (h_aux : ∀ (s : ℕ) [PadicPlace P.d],
      (ERH.canonicalCMStage P s).chart.HasCanonicalAuxBasis
        (primitiveJointStageRealization (R s)).model.s_upper) :
    CanonicalStageDivisibilityInputs P
      (fun s ↦ (primitiveJointStageRealization (R s)).model)
      (fun s ↦ (primitiveJointStageRealization (R s)).modelStage) where
  stageData s := by
    obtain ⟨q_emb, I_q, _, N_q, hN_cls, hN_emb⟩ := h_proj s
    obtain ⟨N, hN_emb', hN_cls'⟩ :=
      exists_projEmbedding_canonicalCMStageOver_of_le (R s).le_chartField
        (primitiveJointStageRealization (R s)).le_modelK
        (le_trans (R s).chartField_le_modelK (primitiveJointStageRealization_le_modelK (R s)))
        hN_cls hN_emb
    exact ⟨I_q, inferInstance, q_emb, N, hN_emb', hN_cls',
      hasIntegralMarkedTangents_of_primitiveJointAxesAt (primitiveJointStageRealization (R s))
        (primitiveJointStageRealization_hasPrimitiveJointAxesAt (R s)),
      fun p _ _ _ hp_q1 hp_d ↦
        hasGoodPrimeMarkedStageData_of_primitiveJointAxesAt (primitiveJointStageRealization (R s))
          (primitiveJointStageRealization_hasPrimitiveJointAxesAt (R s)) hp_q1 hp_d⟩
  auxCanonicalBasis s _ :=
    hasCanonicalAuxBasis_canonicalCMStageOver (primitiveJointStageRealization (R s)).model.K
      (primitiveJointStageRealization (R s)).le_modelK (h_aux s)

end ERH.DivisibilityAssembly
