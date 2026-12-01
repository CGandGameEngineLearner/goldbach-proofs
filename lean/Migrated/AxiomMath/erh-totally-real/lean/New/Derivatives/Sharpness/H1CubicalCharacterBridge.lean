import New.Derivatives.Sharpness.H1Allocation
import New.Derivatives.Sharpness.FirstExitFromPoincare
import New.Derivatives.Sharpness.FirstExitRows
import New.Derivatives.Sharpness.FirstExitScaledExponential
import New.Derivatives.Sharpness.LeastDegUnitOfNorms
import New.Derivatives.Sharpness.TamePrincipalOffLevel
import New.Derivatives.Divisibility.CMCartierMarkedStage
import New.Derivatives.Divisibility.CubicalFrameOfChart
import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Sharpness.JointStageOrderAdjoint
import New.Derivatives.Sharpness.JointStageDivisionPair
import New.Derivatives.Sharpness.ConjugateRaynaudRows
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.MarkedFormalDivisionTower
import New.Derivatives.Vacuum.MarkedKernelSectionTower
import New.Derivatives.Vacuum.StageMarkedTangentDescent
import New.Derivatives.Vacuum.StageTorsionPairing
import Lib.GroupScheme.Tate.MultiplicativeSeries
import Lib.GroupScheme.Tate.LogDerivativeUnitOfCube
import Lib.GroupScheme.Tate.AdjointComparison
import Lib.GroupScheme.Tate.ExponentialLimit
import Lib.GroupScheme.Tate.DiagonalisingChart
import Lib.GroupScheme.Tate.MulSeriesJacobian

/-!
# T8 Cubical-Frame & Cartier-Character Bridge into `H1Allocation`

Connects the landed T8 Raynaud–Tate–Cubical supplier stack (`FiveCopyFromCube`,
`PoincareDerivative`, `FirstExitFromPoincare`, `Tate.MultiplicativeSeries`)
directly into the three live five-copy H.1 allocation engines of `H1Allocation.lean`
(`DirectBadSupportData`, `DirectSmallPrimeData`, `DirectLargePrimeData`, and
`allDataH1LocalFormalModuleBound_of_fiveCopyEngines`).

## Main results

* `ERH.GeometricSuppliers.exists_fiveCopy_of_integral_dividedPower` and
  `ERH.GeometricSuppliers.exists_fiveCopy_of_integral_multiplicative`: produce `(Ψ₂, b)` with
  `IsFiveCopyFormalElem TM Ψ₂`, `∀ r, ‖b r‖ ≤ 1`, and the exact divided-power coefficient formula
  `coeff l₂ (Ψ₂.subst diagSubst) = (∏ τ, a τ ^ l₂ τ) / ∏ (l₂ τ)!` from `HasCubicalFrameAt TM p`
  and an integral series `G : MvPowerSeries D.Φ (valRingCp p)`.
* `ERH.GeometricSuppliers.DirectBadSupportData.of_cubicalFrame_auxPrimeCartier`,
  `DirectBadSupportData.of_cubicalFrame_emptyExitSet`, and
  `DirectBadSupportData.of_cubicalFrame_weighted`: discharge `DirectBadSupportData` from
  `HasCubicalFrameAt TM p` + an integral Cartier character `G` (zero `Ψ₂`, `b`, `w`, `pr`,
  `h_no_hh`, `h_exit_le` at `p = P.d`).
* `ERH.GeometricSuppliers.DirectSmallPrimeData.of_cubicalFrame_noNearPairs` and
  `DirectSmallPrimeData.of_cubicalFrame`: discharge `DirectSmallPrimeData` from
  `HasCubicalFrameAt TM p` + an integral Cartier character `G` + (when near pairs occur) integral
  scaled logarithmic derivatives `N j` of `TM.U` with `IsLeastDegUnitModMax` at the canonical scales
  `actualVarpi`, `W.radius`, `actualKappa` (zero `Ψ₁`, `Ψ₂`, `c₁`, `c₂`, `b`, `A`, `hP0`, `hderiv`,
  `t`, `ρ`, `κ₀`, `hGρ`).
* `ERH.GeometricSuppliers.DirectLargePrimeData.of_cubicalFrame`: discharges `DirectLargePrimeData`
  from `HasCubicalFrameAt TM p` + (for `p ≤ 2 * D.natB`) an integral Cartier character `G` (no
  first exit) and integral scaled logarithmic derivatives `N j` (first exit) at the canonical
  scales `actualVarpi`, `W.radius`, `actualKappa`.
* `ERH.GeometricSuppliers.allDataH1LocalFormalModuleBound_of_cubicalFrame`: end-to-end assembly
  into `AllDataH1LocalFormalModuleBound TM` (zero `IsFiveCopyFormalElem`, zero `Ψ₁/Ψ₂/b/c₁/c₂/A`,
  zero `hP0/hderiv`, zero cyclic charts, zero `C/END-27`, zero level primes).
* `ERH.GeometricSuppliers.canonicalLogDeriv`, `scaledLogDeriv`,
  `norm_coeff_scaledLogDeriv_eq_of_norm_eq`, `norm_coeff_scaledLogDeriv_sub_lt_one_of_unit_frame_change`,
  `isLeastDegUnitModMax_of_norm_sub_lt_one`, and `isLeastDegUnitModMax_maskDiag_of_purePowerModMax`:
  canonical logarithmic derivative `U⁻¹ * ∂_j U`, invariance of integrality and
  `IsLeastDegUnitModMax` under same-norm rescaling `(t, κ₀)` and integral unit frame changes
  `U ↦ U * W`, and masked near-pair least-degree unit from pure-power mod-`𝔪` expansion via
  `NearPairs.IsNearPair.eq_and_eq_of_partner_eq`.
* `ERH.GeometricSuppliers.exists_linearPart_single_unit_of_diagonalising_unramified`,
  `isLeastDegUnit_logDerivative_of_unramified_eigenbases`,
  `exists_scaledLogDeriv_isLeastDegUnit_of_unramified_eigenbases`, and
  `DirectLargePrimeData.of_cubicalFrame_tate`: automatic unramified `hlinM` & `hm` from
  `Tate.DiagonalisingChart` (`M * N = 1`) and full composition of all five Wave D/E Tate modules
  (`LogDerivativeUnitOfCube`, `DiagonalisingChart`, `AdjointComparison`, `ExponentialLimit`,
  `MulSeriesJacobian`) directly into `DirectLargePrimeData`.
* `ERH.GeometricSuppliers.IntegralCMStage.exists_tateDivisionTower_at_mark`: live caller of
  `MarkedFormalDivisionTower.IntegralCMStage.divisionTowerAtMark` extracting Tate's division-tower
  input `(T)` and primitive Cartier root on any `IntegralCMStage`.
* `ERH.GeometricSuppliers.card_reducedCMEmbedding_eq_dbar`,
  `card_reducedCMEmbedding_partner_eq_d`, `cmFieldWord_radius_eq_carryWeight_rowCost_dbar`,
  `cmFieldWord_radius_partner_eq_carryWeight_rowCost_d`, `UnramifiedTateIntegralData`,
  `SignedCharts.exists_kernel_point_hN_of_singlePoint`, &
  `IntegralCMStage.exists_tateDivisionRadii_at_mark`: live callers of `FirstExitRows`,
  `StageTorsionPairing`, `LeastDegUnitOfNorms`, and `MarkedKernelSectionTower`, discharging the
  occupation/radius dictionary (`d, dbar, hdual, hrad_eq`), pairing non-triviality (`hN`), and
  arbitrary-nonzero-section division-tower radii at unramified primes.
* `ERH.GeometricSuppliers.cubicalFrame_of_integralCoordChange`,
  `cubicalFrame_mul_integralUnit`, `hasCubicalFrameAt_of_localChart_coordAndFrameChange`,
  `integralCoordPullback_of_coordChange`, `hasCubicalFrameAt_extendField_of_v_eq_one_iff`,
  `allDataH1LocalFormalModuleBound_of_extendField_of_v_eq_one`, and
  `canonicalCMStage_exists_tateDivisionTower_at_mark` /
  `canonicalCMStage_exists_unramified_tateDivisionRadii_at_mark` /
  `canonicalCMStageOver_exists_unramified_tateDivisionRadii_at_mark`:
  shared coordinate-change & frame-change transport (using `TamePrincipalOffLevel.exists_formalInverse_of_isUnit_det_jacobian`
  with ZERO duplicate inverse!), field-extension invariance under `extendField_of_v_eq_one`, and
  direct Wave-31 `ERH.canonicalCMStage` / `ERH.canonicalCMStageOver` callers.
* `ERH.GeometricSuppliers.JointStageRealization.{constantCoeff_U_eq_one, norm_constantCoeff_U_eq_one,
  hasCMCartierBounds_of_unramified_odd, hasCubicalFrameAt_of_unramified_odd}`:
  direct `EF-PLAN-002 M1` (`ERH.JointStageRealization`) discharge of `hU0_all` (every prime `p`),
  `HasCMCartierBounds`, and `HasCubicalFrameAt R.model p` (every odd unramified prime `p` with
  unit Jacobian `(hX_int, hX_det)` and `[HasProjEmbedding R.chartStage.principal.group.hom]`),
  combining `CMCartierMarkedStage` + `CubicalFrameOfChart` + `cubicalFrame_of_integralCoordChange`.
-/

noncomputable section

open MvPowerSeries

namespace ERH.GeometricSuppliers

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase}

/-! ### 1. Five-copy character elements from a cubical frame and an integral series -/

section FiveCopyCharacter

variable {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp) {p : ℕ}
  [hp : Fact p.Prime] [New.PadicPlace p]

/-- Pullback of an integral formal series `G` along the `p`-adic theta-model coordinates `TM.X`. -/
def integralCoordPullback (G : MvPowerSeries D.Φ (New.valRingCp p)) :
    MvPowerSeries D.Φ ℂ_[p] :=
  (G.map (algebraMap (New.valRingCp p) ℂ_[p])).subst
    (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))

/-- **Cubical frame of a theta model at `p` from Team C's integral chart predicates**
(`HasIntegralAddition`, `HasIntegralCube`, and integral symmetry quotient, consuming
`ERH.CubicalMultiplication.cubicalFrame_of_chart`). -/
theorem hasCubicalFrameAt_of_chart
    (Z : D.Φ → MvPowerSeries D.Φ ℂ_[p]) (hZ : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (hZx : ∀ i, (Z i).subst (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)) =
      MvPowerSeries.X i)
    (hxZ : ∀ i, ((TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom)).subst Z = MvPowerSeries.X i)
    (hadd : ERH.CubicalMultiplication.HasIntegralAddition (p := p) Z)
    (u : (MvPowerSeries D.Φ ℂ_[p])ˣ)
    (hu : u.val = MvPowerSeries.C (MvPowerSeries.constantCoeff
        (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
      TM.U.map (New.ιₚ.comp TM.K.val.toRingHom))
    (hc : ERH.CubicalMultiplication.HasIntegralCube Z hZ u)
    (hs : (ERH.CubicalMultiplication.scalarFrame Z hZ u (-1) /
        ERH.CubicalMultiplication.multipleFrame Z hZ u 1).val ∈
      (New.seriesToCp (p := p) (σ := D.Φ)).range) :
    HasCubicalFrameAt TM p := by
  have hU0 : MvPowerSeries.constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) :
      MvPowerSeries D.Φ ℂ_[p]) ≠ 0 := by
    rw [MvPowerSeries.constantCoeff_map]
    exact (map_ne_zero _).2 TM.hU₀
  have h₀ : MvPowerSeries.constantCoeff u.val = 1 := by
    rw [hu, map_mul, MvPowerSeries.constantCoeff_C, inv_mul_cancel₀ hU0]
  have hframe := ERH.CubicalMultiplication.cubicalFrame_of_chart Z
    (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)) hZ
    (constantCoeff_coord_map TM) hZx hxZ u h₀ hadd hc hs
  simpa only [HasCubicalFrameAt, ← hu] using hframe

/-- From `HasCubicalFrameAt TM p` and an integral series `G` whose `TM.X`-pullback has divided-power
coefficients `coeff l₂ F = (∏ τ, a τ ^ l₂ τ) / ∏ (l₂ τ)!`, construct a five-copy formal element
`Ψ₂` and `b : Fin 5 → ℂ_[p]` with `‖b r‖ ≤ 1` realizing the exact same divided-power coefficients
on the diagonal line `y ↦ b y.2 • X y.1`. -/
theorem exists_fiveCopy_of_integral_dividedPower
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p) (G : MvPowerSeries D.Φ (New.valRingCp p))
    {a : D.Φ → ℂ_[p]}
    (hdiv : ∀ l₂ : D.Φ →₀ ℕ,
      MvPowerSeries.coeff l₂ (integralCoordPullback TM G) =
        (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p])) :
    ∃ (Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]) (b : Fin 5 → ℂ_[p]),
      IsFiveCopyFormalElem (D := D) TM Ψ₂ ∧ (∀ r : Fin 5, ‖b r‖ ≤ 1) ∧
      ∀ l₂ : D.Φ →₀ ℕ,
        MvPowerSeries.coeff l₂ (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
            b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[p])) =
          (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]) := by
  obtain ⟨Ψ₂, b, hΨ₂, hb, hsubst⟩ := exists_fiveCopy_of_integral TM hU0 H G
  refine ⟨Ψ₂, b, hΨ₂, hb, fun l₂ ↦ ?_⟩
  rw [hsubst]
  exact hdiv l₂

/-- From `HasCubicalFrameAt TM p` and an integral series `G` whose `TM.X`-pullback `F` is
multiplicative (`F(0) = 1`, `F(z + z') = F(z) * F(z')`), construct a five-copy formal element `Ψ₂`
and `b : Fin 5 → ℂ_[p]` with `‖b r‖ ≤ 1` realizing the divided-power coefficients of `F` with
linear coefficients `a τ = coeff (single τ 1) F` (via `Tate.MultiplicativeSeries`). -/
theorem exists_fiveCopy_of_integral_multiplicative
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p) (G : MvPowerSeries D.Φ (New.valRingCp p))
    (hF0 : MvPowerSeries.constantCoeff (integralCoordPullback TM G) = 1)
    (hFmul : (integralCoordPullback TM G).subst
        (fun x : D.Φ ↦ (MvPowerSeries.X (Sum.inl x) + MvPowerSeries.X (Sum.inr x) :
          MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p])) =
      (integralCoordPullback TM G).subst
        (fun x ↦ (MvPowerSeries.X (Sum.inl x) : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p])) *
      (integralCoordPullback TM G).subst
        (fun x ↦ (MvPowerSeries.X (Sum.inr x) : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p]))) :
    ∃ (Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]) (b : Fin 5 → ℂ_[p]),
      IsFiveCopyFormalElem (D := D) TM Ψ₂ ∧ (∀ r : Fin 5, ‖b r‖ ≤ 1) ∧
      ∀ l₂ : D.Φ →₀ ℕ,
        MvPowerSeries.coeff l₂ (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
            b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[p])) =
          (∏ τ : D.Φ, MvPowerSeries.coeff (Finsupp.single τ 1) (integralCoordPullback TM G) ^ l₂ τ) /
            ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]) :=
  exists_fiveCopy_of_integral_dividedPower TM hU0 H G
    (Tate.MultiplicativeSeries.coeff_eq_prod_pow_div_factorial hF0 hFmul)

/-- Canonical `cmFieldWord` exit-set sum equals `1 / (p - 1) - radius` for every prime `p`
coprime to `P.q₁ D.towerExp` and distinct from `P.d`. -/
lemma tsum_frobExitSet_eq_one_div_sub_cmFieldWord_radius
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d) (τ : D.Φ) :
    (∑' n : ℕ, (P.frobExitSet D.towerExp p τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) =
      1 / ((p : ℝ) - 1) -
        (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm τ) := by
  have hp_q1 : ¬p ∣ P.q₁ D.towerExp := hp.out.coprime_iff_not_dvd.1 hcop
  have hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase :=
    ERH.not_dvd_discr_of_not_dvd_q₁ P hp_q1
  have hS_eq := ERH.cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d τ
  rw [(ERH.cmFieldWord D.E p).one_div_sub_radius_eq_tsum_exitTimes (p := p)
    ((ERH.cmFieldWord_markEquiv D.E p).symm τ)]
  refine tsum_congr fun n ↦ ?_
  rw [hS_eq]
  by_cases hn : n ∈ P.frobExitSet D.towerExp p τ
  · have hn_pos : 0 < n := by rw [← hS_eq] at hn; exact hn.1
    rw [Set.indicator_of_mem hn, ite_eq_left ⟨hn, hn_pos⟩]
  · rw [Set.indicator_of_notMem hn, ite_eq_right fun h ↦ hn h.1]

end FiveCopyCharacter

/-! ### 2. Bad-support regime (`p ∈ insert P.d P.q₀.primeFactors`) from a cubical frame -/

section BadSupportFromCubical

/-- **Auxiliary-prime (`p = P.d`) `DirectBadSupportData` from a cubical frame and an integral
Cartier character series `G`** (ZERO `Ψ₂`, `b`, `w`, `pr`, `h_no_hh`, `h_exit_le`). -/
theorem DirectBadSupportData.of_cubicalFrame_auxPrimeCartier {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ} [New.PadicPlace P.d]
    (iso : ℂ ≃+* PadicAlgCl P.d)
    (hι : (New.ιₚ : ℂ →+* ℂ_[P.d]) = New.complexToCp iso)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[P.d])‖ = 1)
    (H : @HasCubicalFrameAt kBase _ _ _ P D TM P.d ⟨P.d_prime⟩ _)
    (G : MvPowerSeries D.Φ (New.valRingCp P.d))
    {a : D.Φ → ℂ_[P.d]}
    (ha : ∀ τ : D.Φ, ‖a τ‖ = (P.d : ℝ) ^
      (-(1 / ((P.d : ℝ) - 1) - (ERH.AuxPrimeMarked.numer P D.towerExp τ : ℝ) /
        ERH.AuxPrimeMarked.denom P D.towerExp)))
    (hdiv : ∀ l₂ : D.Φ →₀ ℕ,
      MvPowerSeries.coeff l₂ (integralCoordPullback (p := P.d) TM G) =
        (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[P.d])) :
    let ι : New.PrimePadicIso := ⟨⟨P.d, P.d_prime⟩, iso⟩
    DirectBadSupportData D TM l P.d
      (D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F))) := by
  have : Fact P.d.Prime := ⟨P.d_prime⟩
  obtain ⟨Ψ₂, b, hΨ₂, hb, hchar⟩ := exists_fiveCopy_of_integral_dividedPower TM hU0 H G hdiv
  exact DirectBadSupportData.of_auxPrimeCartier iso hι hU0 hΨ₂ hb ha
    (hchar (Finsupp.equivFunOnFinite.symm l))

/-- **Empty-exit-set `DirectBadSupportData` from a cubical frame and an integral series `G`**
with `∀ τ, ‖a τ‖ = 1` (e.g. `F`-ordinary readings above `p ∈ P.q₀.primeFactors`). -/
theorem DirectBadSupportData.of_cubicalFrame_emptyExitSet {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ} {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    {h_exit : ℝ} (h_exit_nn : 0 ≤ h_exit)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p) (G : MvPowerSeries D.Φ (New.valRingCp p))
    {a : D.Φ → ℂ_[p]} (ha : ∀ τ : D.Φ, ‖a τ‖ = 1)
    (hdiv : ∀ l₂ : D.Φ →₀ ℕ,
      MvPowerSeries.coeff l₂ (integralCoordPullback TM G) =
        (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p])) :
    DirectBadSupportData D TM l p h_exit := by
  obtain ⟨Ψ₂, b, hΨ₂, hb, hchar⟩ := exists_fiveCopy_of_integral_dividedPower TM hU0 H G hdiv
  have ha0 : ∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^ (-(0 : ℝ)) := fun τ ↦ by
    rw [ha τ, neg_zero, Real.rpow_zero]
  have hnorm := norm_factorial_mul_coeff_eq_of_character (p := p) ha0
    (hchar (Finsupp.equivFunOnFinite.symm l))
  simp only [zero_mul, Finset.sum_const_zero, neg_zero, Real.rpow_zero] at hnorm
  exact DirectBadSupportData.of_emptyExitSet h_exit_nn hU0 Ψ₂ b hΨ₂ hb hnorm.ge

/-- **General weighted `DirectBadSupportData` from a cubical frame and an integral Cartier
character series `G`** (covers all bad primes `p ∈ insert P.d P.q₀.primeFactors`, including
ramified `p ∣ discr k` with rational `[0, 1]`-valued exit weights `w`). -/
theorem DirectBadSupportData.of_cubicalFrame_weighted {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    {h_exit : ℝ}
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p) (G : MvPowerSeries D.Φ (New.valRingCp p))
    (w : D.Φ → ℕ → ℝ) (pr : ℕ → D.Φ → D.Φ)
    (hw0 : ∀ τ, w τ 0 = 0) (hw_nn : ∀ τ n, 0 ≤ w τ n) (hw_le : ∀ τ n, w τ n ≤ 1)
    (h_no_hh : ∀ τ ∈ D.bPlaces, ∀ n, w τ n ≠ 0 → pr n τ ∉ D.bPlaces)
    {a : D.Φ → ℂ_[p]}
    (ha : ∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^ (-∑' n : ℕ, w τ n * ((p : ℝ)⁻¹) ^ n))
    (hdiv : ∀ l₂ : D.Φ →₀ ℕ,
      MvPowerSeries.coeff l₂ (integralCoordPullback TM G) =
        (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]))
    (h_exit_le :
      (∑ τ : D.Φ, ∑' n : ℕ, w τ n *
        ((D.weight τ : ℝ) / (p : ℝ) ^ n - (D.weight (pr n τ) : ℝ))⁺) ≤ h_exit) :
    DirectBadSupportData D TM l p h_exit := by
  obtain ⟨Ψ₂, b, hΨ₂, hb, hchar⟩ := exists_fiveCopy_of_integral_dividedPower TM hU0 H G hdiv
  have hnorm := norm_factorial_mul_coeff_eq_of_character (p := p) ha
    (hchar (Finsupp.equivFunOnFinite.symm l))
  exact ⟨hU0, w, pr, Ψ₂, b, hw0, hw_nn, hw_le, h_no_hh, hΨ₂, hb, hnorm.ge, h_exit_le⟩

end BadSupportFromCubical

/-! ### 3. Small-prime regime (`3 ≤ p ≤ D.k`, `p ∉ insert P.d P.q₀.primeFactors`) from a cubical frame -/

section SmallPrimeFromCubical

/-- **Zero-coupling `DirectSmallPrimeData` from a cubical frame and an integral Cartier character
series `G`** when `p` has no near pairs (ZERO `Ψ₁/Ψ₂/c₁/c₂/b/A/hP0/hderiv/t/ρ/κ₀/hGρ`). -/
theorem DirectSmallPrimeData.of_cubicalFrame_noNearPairs {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ} {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p)
    (h_no_np : ∀ τ e', ¬D.IsNearPair p (P.frobExitSet D.towerExp p) τ e')
    (G : MvPowerSeries D.Φ (New.valRingCp p))
    {a : D.Φ → ℂ_[p]}
    (ha : ∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^
      (-(1 / ((p : ℝ) - 1) -
        (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm τ))))
    (hdiv : ∀ l₂ : D.Φ →₀ ℕ,
      MvPowerSeries.coeff l₂ (integralCoordPullback TM G) =
        (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p])) :
    DirectSmallPrimeData D TM l p := by
  obtain ⟨Ψ₂, b, hΨ₂, hb, hchar⟩ := exists_fiveCopy_of_integral_dividedPower TM hU0 H G hdiv
  have ha' : ∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^
      (-(∑' n : ℕ, (P.frobExitSet D.towerExp p τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n)) :=
    fun τ ↦ by rw [ha τ, tsum_frobExitSet_eq_one_div_sub_cmFieldWord_radius hcop hp_d τ]
  exact DirectSmallPrimeData.of_noNearPairs hcop hp_d hU0 h_no_np fun l₂ ↦
    ⟨Ψ₂, b, hΨ₂, hb, (norm_factorial_mul_coeff_eq_of_character (p := p) ha' (hchar l₂)).ge⟩

/-- **Full `DirectSmallPrimeData` from a cubical frame, an integral Cartier character series `G`,
and integral scaled logarithmic derivatives `N j` of `TM.U`** at the canonical scales
`t := actualVarpi`, `ρ := W.radius`, `κ₀ := actualKappa` (discharging `Ψ₁`, `Ψ₂`, `c₁`, `c₂`, `b`,
`t`, `ρ`, `κ₀`, `A`, `hP0`, `hderiv`, `hGρ`, and `h_base` via `FiveCopyFromCube` +
`PoincareDerivative`!). -/
theorem DirectSmallPrimeData.of_cubicalFrame {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ} {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p)
    (G : MvPowerSeries D.Φ (New.valRingCp p))
    {a : D.Φ → ℂ_[p]}
    (ha : ∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^
      (-(1 / ((p : ℝ) - 1) -
        (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm τ))))
    (hdiv : ∀ l₂ : D.Φ →₀ ℕ,
      MvPowerSeries.coeff l₂ (integralCoordPullback TM G) =
        (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]))
    {Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p]}
    (hLg : ∀ j, Lg j * TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) =
      MvPowerSeries.pderiv j (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))
    {N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)}
    (hN : ∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
      MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
        MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
          (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j))))
    (hunit :
      let S_ex := P.frobExitSet D.towerExp p
      let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
        (Classical.decPred _) Finset.univ
      ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
        (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
        (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ))) :
    DirectSmallPrimeData D TM l p := by
  obtain ⟨Ψ₂, b, hΨ₂, hb, hchar⟩ := exists_fiveCopy_of_integral_dividedPower TM hU0 H G hdiv
  obtain ⟨Ψ₁, c₁, c₂, hΨ₁, hc₁, hc₂, hK, -⟩ := exists_fiveCopy_poincare TM hU0 H
  have hU : MvPowerSeries.constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) :
      MvPowerSeries D.Φ ℂ_[p]) ≠ 0 := by
    rw [MvPowerSeries.constantCoeff_map]
    exact norm_pos_iff.1 (by
      change 0 < ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖
      rw [hU0]; exact zero_lt_one)
  have hκ0 : actualKappa p ≠ 0 :=
    norm_pos_iff.1 (by
      rw [norm_actualKappa p]
      exact Real.rpow_pos_of_pos (Nat.cast_pos.2 hp.out.pos) _)
  obtain ⟨A, hP0, hderiv, hA⟩ :=
    exists_derivative_of_poincare hU hK hLg (actualVarpi D p hcop hp_d) hκ0 hN
  have ha' : ∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^
      (-(∑' n : ℕ, (P.frobExitSet D.towerExp p τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n)) :=
    fun τ ↦ by rw [ha τ, tsum_frobExitSet_eq_one_div_sub_cmFieldWord_radius hcop hp_d τ]
  refine DirectSmallPrimeData.of_character hU0 Ψ₁ Ψ₂ c₁ c₂ b
    (actualVarpi D p hcop hp_d)
    (fun τ ↦ (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm τ))
    (actualKappa p) A a hΨ₁ hΨ₂ hc₁ hc₂ hb
    (norm_actualVarpi D p hcop hp_d) (norm_actualKappa p) hP0 hderiv ha'
    (tsum_frobExitSet_eq_one_div_sub_cmFieldWord_radius hcop hp_d) hchar ?_
  dsimp only
  intro τ hτ
  rw [hA]
  exact hunit τ hτ

end SmallPrimeFromCubical

/-! ### 4. Large-prime regime (`p > D.k`, `p ∉ insert P.d P.q₀.primeFactors`) from a cubical frame -/

section LargePrimeFromCubical

/-- **Full `DirectLargePrimeData` from a cubical frame, an integral Cartier character series `G`
(for `p ≤ 2 * D.natB`, no first exit), and integral scaled logarithmic derivatives `N j` (for
`p ≤ 2 * D.natB`, first exit)** at the canonical scales `actualVarpi`, `W.radius`, `actualKappa`
(consuming BOTH `FiveCopyFromCube.exists_fiveCopy_of_integral` and
`FirstExitFromPoincare.firstExit_of_cubicalFrame`!). -/
theorem DirectLargePrimeData.of_cubicalFrame {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ} {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))).det‖ = 1)
    (h_mid_cubical : p ≤ 2 * D.natB → HasCubicalFrameAt TM p)
    (h_noFirstExit_char : p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∉ P.frobExitSet D.towerExp p τ) →
      ∃ (G : MvPowerSeries D.Φ (New.valRingCp p)) (a : D.Φ → ℂ_[p]),
        (∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^
          (-(1 / ((p : ℝ) - 1) -
            (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm τ)))) ∧
        ∀ l₂ : D.Φ →₀ ℕ,
          MvPowerSeries.coeff l₂ (integralCoordPullback TM G) =
            (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]))
    (h_firstExit_dlog : p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) =
          MvPowerSeries.pderiv j (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        ∀ τ ∈ D.bPlaces,
          IsLeastDegUnitModMax (N (P.partner D.towerExp p 1 τ)) (Finsupp.single τ p)) :
    DirectLargePrimeData D TM l p := by
  refine ⟨hcop, hp_d, hU0, hX_int, hX_det, fun hle hno1 ↦ ?_, fun hle h1 ↦ ?_⟩
  · obtain ⟨G, a, ha, hdiv⟩ := h_noFirstExit_char hle hno1
    obtain ⟨Ψ₂, b, hΨ₂, hb, hchar⟩ :=
      exists_fiveCopy_of_integral_dividedPower TM hU0 (h_mid_cubical hle) G hdiv
    have ha' : ∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^
        (-(∑' n : ℕ, (P.frobExitSet D.towerExp p τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n)) :=
      fun τ ↦ by rw [ha τ, tsum_frobExitSet_eq_one_div_sub_cmFieldWord_radius hcop hp_d τ]
    have hnorm := norm_factorial_mul_coeff_eq_of_character (p := p) ha'
      (hchar (Finsupp.equivFunOnFinite.symm l))
    exact ⟨Ψ₂, b, hΨ₂, hb, hnorm.ge⟩
  · obtain ⟨Lg, N, hLg, hN, hunit⟩ := h_firstExit_dlog hle h1
    exact firstExit_of_cubicalFrame TM hU0 (h_mid_cubical hle)
      (norm_actualVarpi D p hcop hp_d)
      (fun i ↦ (ERH.cmFieldWord D.E p).radius_nonneg p ((ERH.cmFieldWord_markEquiv D.E p).symm i))
      (norm_actualKappa p) hLg hN hunit

end LargePrimeFromCubical

/-! ### 5. End-to-end all-data H.1 assembly from cubical frames & Cartier characters -/

section AllDataCubicalAssembly

/-- **All-data `AllDataH1LocalFormalModuleBound TM` from cubical frames, integral Cartier
characters, and integral scaled logarithmic derivatives (ZERO `IsFiveCopyFormalElem`, ZERO
`Ψ₁/Ψ₂/b/c₁/c₂/A`, ZERO `hP0/hderiv`, ZERO `t/ρ/κ₀/hGρ`, ZERO cyclic charts, ZERO `C/END-27`,
ZERO level primes!).** -/
theorem allDataH1LocalFormalModuleBound_of_cubicalFrame
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hU0_all : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ‖(New.ιₚ ((TM s).K.val (MvPowerSeries.constantCoeff (TM s).U)) : ℂ_[p])‖ = 1)
    (hX_all : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p.Coprime (P.q₁ s) → p ≠ P.d →
      (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((TM s).X τ).map (New.ιₚ.comp (TM s).K.val.toRingHom))‖ ≤ 1) ∧
      ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((TM s).X τ).map (New.ιₚ.comp (TM s).K.val.toRingHom))).det‖ = 1)
    (h_cubical : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      (p ∈ insert P.d P.q₀.primeFactors ∨ p ≤ 2 * D.natB) →
      HasCubicalFrameAt (D := D) (TM D.towerExp) p)
    (h_bad_d : ∀ (D : New.Data P) (iso : ℂ ≃+* PadicAlgCl P.d),
      letI : New.PadicPlace P.d := ⟨New.complexToCp iso⟩
      ∃ (G : MvPowerSeries D.Φ (New.valRingCp P.d)) (a : D.Φ → ℂ_[P.d]),
        (∀ τ : D.Φ, ‖a τ‖ = (P.d : ℝ) ^
          (-(1 / ((P.d : ℝ) - 1) - (ERH.AuxPrimeMarked.numer P D.towerExp τ : ℝ) /
            ERH.AuxPrimeMarked.denom P D.towerExp))) ∧
        ∀ l₂ : D.Φ →₀ ℕ,
          MvPowerSeries.coeff l₂ (integralCoordPullback (D := D) (p := P.d) (TM D.towerExp) G) =
            (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[P.d]))
    (h_bad_q0 : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ ι : New.PrimePadicIso,
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∈ P.q₀.primeFactors → (ι.prime : ℕ) ≠ P.d →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        ∃ (G : MvPowerSeries D.Φ (New.valRingCp ι.prime))
          (w : D.Φ → ℕ → ℝ) (pr : ℕ → D.Φ → D.Φ) (a : D.Φ → ℂ_[ι.prime]),
          (∀ τ, w τ 0 = 0) ∧ (∀ τ n, 0 ≤ w τ n) ∧ (∀ τ n, w τ n ≤ 1) ∧
          (∀ τ ∈ D.bPlaces, ∀ n, w τ n ≠ 0 → pr n τ ∉ D.bPlaces) ∧
          (∀ τ : D.Φ, ‖a τ‖ = ((ι.prime : ℕ) : ℝ) ^ (-∑' n : ℕ, w τ n * (((ι.prime : ℕ) : ℝ)⁻¹) ^ n)) ∧
          (∀ l₂ : D.Φ →₀ ℕ,
            MvPowerSeries.coeff l₂ (integralCoordPullback (D := D) (TM D.towerExp) G) =
              (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[ι.prime])) ∧
          (∑ τ : D.Φ, ∑' n : ℕ, w τ n *
            ((D.weight τ : ℝ) / ((ι.prime : ℕ) : ℝ) ^ n - (D.weight (pr n τ) : ℝ))⁺) ≤
            D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)))
    (h_good_char : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ 2 * D.natB →
      ∃ (G : MvPowerSeries D.Φ (New.valRingCp p)) (a : D.Φ → ℂ_[p]),
        (∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^
          (-(1 / ((p : ℝ) - 1) -
            (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm τ)))) ∧
        ∀ l₂ : D.Φ →₀ ℕ,
          MvPowerSeries.coeff l₂ (integralCoordPullback (D := D) (TM D.towerExp) G) =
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
  refine allDataH1LocalFormalModuleBound_of_fiveCopyEngines TM fun D l hl ↦ ⟨?_, ?_, ?_⟩
  · intro ι h0 h1 hmem
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    by_cases hpd : (ι.prime : ℕ) = P.d
    · rcases ι with ⟨⟨p, hp⟩, iso⟩
      dsimp only at hpd h0 h1 hmem ⊢
      subst hpd
      let : New.PadicPlace P.d := ⟨New.complexToCp iso⟩
      obtain ⟨G, a, ha, hdiv⟩ := h_bad_d D iso
      exact DirectBadSupportData.of_cubicalFrame_auxPrimeCartier iso rfl
        (hU0_all D.towerExp P.d) (h_cubical D P.d h0 h1 (Or.inl hmem)) G ha hdiv
    · have hq0 : (ι.prime : ℕ) ∈ P.q₀.primeFactors := by
        rcases Finset.mem_insert.1 hmem with h | h
        · exact absurd h hpd
        · exact h
      obtain ⟨G, w, pr, a, hw0, hw_nn, hw_le, h_no_hh, ha, hdiv, h_exit_le⟩ :=
        h_bad_q0 D l hl ι h0 h1 hq0 hpd
      exact DirectBadSupportData.of_cubicalFrame_weighted (hU0_all D.towerExp ι.prime)
        (h_cubical D ι.prime h0 h1 (Or.inl hmem)) G w pr hw0 hw_nn hw_le h_no_hh ha hdiv h_exit_le
  · intro ι h0 h1 hnotS hpk
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    have hp_d : (ι.prime : ℕ) ≠ P.d := fun h ↦ hnotS (Finset.mem_insert.2 (Or.inl h))
    have hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp) :=
      P.coprime_q₁_of_notMem_q₀_primeFactors ι.prime.prop
        (fun h ↦ hnotS (Finset.mem_insert.2 (Or.inr h)))
    have hle2B : (ι.prime : ℕ) ≤ 2 * D.natB := by
      have h1 : (D.k : ℝ) ≤ D.b := D.le_of_hasLogBound
      have h2 : ((ι.prime : ℕ) : ℝ) ≤ 2 * (D.natB : ℝ) := by
        rw [D.cast_natB]
        linarith [show ((ι.prime : ℕ) : ℝ) ≤ D.k by exact_mod_cast hpk, Real.exp_pos D.logB]
      exact_mod_cast h2
    obtain ⟨G, a, ha, hdiv⟩ := h_good_char D ι.prime h0 h1 hnotS hle2B
    have hcub := h_cubical D ι.prime h0 h1 (Or.inr hle2B)
    by_cases hnp : ∃ τ e', D.IsNearPair ι.prime (P.frobExitSet D.towerExp ι.prime) τ e'
    · obtain ⟨Lg, N, hLg, hN, hunit⟩ := h_small_dlog D ι.prime hcop hp_d h0 h1 hnotS hpk hnp
      exact DirectSmallPrimeData.of_cubicalFrame hcop hp_d (hU0_all D.towerExp ι.prime)
        hcub G ha hdiv hLg hN hunit
    · push Not at hnp
      exact DirectSmallPrimeData.of_cubicalFrame_noNearPairs hcop hp_d (hU0_all D.towerExp ι.prime)
        hcub hnp G ha hdiv
  · intro ι h0 h1 hnotS hkp
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    have hp_d : (ι.prime : ℕ) ≠ P.d := fun h ↦ hnotS (Finset.mem_insert.2 (Or.inl h))
    have hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp) :=
      P.coprime_q₁_of_notMem_q₀_primeFactors ι.prime.prop
        (fun h ↦ hnotS (Finset.mem_insert.2 (Or.inr h)))
    obtain ⟨hX_int, hX_det⟩ := hX_all D.towerExp ι.prime hcop hp_d
    exact DirectLargePrimeData.of_cubicalFrame hcop hp_d (hU0_all D.towerExp ι.prime)
      hX_int hX_det
      (fun hle ↦ h_cubical D ι.prime h0 h1 (Or.inr hle))
      (fun hle _ ↦ h_good_char D ι.prime h0 h1 hnotS hle)
      (fun hle h1ex ↦ h_large_dlog D ι.prime hcop hp_d h0 h1 hnotS hkp hle h1ex)

end AllDataCubicalAssembly

/-! ### 6. Canonical logarithmic derivative, unit-scale / frame-change invariance, and masked near-pair unit -/

section CanonicalLogDerivInvariance

variable {D : New.Data P} {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]

private lemma constantCoeff_U_map_ne_zero (TM : ERH.ThetaModel P D.towerExp)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1) :
    MvPowerSeries.constantCoeff
      (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) : MvPowerSeries D.Φ ℂ_[p]) ≠ 0 := by
  rw [MvPowerSeries.constantCoeff_map]
  intro h0
  rw [show (New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p]) = 0 from h0,
    norm_zero] at hU0
  exact zero_ne_one hU0

/-- Canonical logarithmic derivative `Lg j := U⁻¹ * ∂_j U` of `TM.U` over `ℂ_[p]` (eliminating `Lg`
as an existential hypothesis whenever `‖U(0)‖ = 1`). -/
def canonicalLogDeriv (TM : ERH.ThetaModel P D.towerExp)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (j : D.Φ) : MvPowerSeries D.Φ ℂ_[p] :=
  let U := TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)
  (MvPowerSeries.isUnit_iff_constantCoeff.2
    (constantCoeff_U_map_ne_zero TM hU0).isUnit).unit⁻¹.val * MvPowerSeries.pderiv j U

theorem canonicalLogDeriv_mul (TM : ERH.ThetaModel P D.towerExp)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1) (j : D.Φ) :
    canonicalLogDeriv TM hU0 j * TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) =
      MvPowerSeries.pderiv j (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)) := by
  unfold canonicalLogDeriv
  set u := (MvPowerSeries.isUnit_iff_constantCoeff.2
    (constantCoeff_U_map_ne_zero TM hU0).isUnit).unit
  have hu : u.val = TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) := IsUnit.unit_spec _
  rw [mul_right_comm, ← hu, Units.inv_mul, one_mul]

theorem canonicalLogDeriv_mul_normalized (TM : ERH.ThetaModel P D.towerExp)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1) (j : D.Φ) :
    let U := TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)
    let θ := MvPowerSeries.C (MvPowerSeries.constantCoeff U)⁻¹ * U
    canonicalLogDeriv TM hU0 j * θ = MvPowerSeries.pderiv j θ := by
  intro U θ
  have h1 := canonicalLogDeriv_mul TM hU0 j
  have hpd : MvPowerSeries.pderiv j θ =
      MvPowerSeries.C (MvPowerSeries.constantCoeff U)⁻¹ * MvPowerSeries.pderiv j U := by
    change MvPowerSeries.pderiv j (MvPowerSeries.C (MvPowerSeries.constantCoeff U)⁻¹ * U) = _
    simp [Derivation.leibniz, MvPowerSeries.pderiv_C]
  rw [hpd, ← h1]
  dsimp only [θ]
  ring

/-- Canonical scaled centred logarithmic derivative `C (κ₀⁻¹ * t j) * rescale t (Lg j - C (Lg j)(0))`. -/
def scaledLogDeriv (TM : ERH.ThetaModel P D.towerExp)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (t : D.Φ → ℂ_[p]) (κ₀ : ℂ_[p]) (j : D.Φ) : MvPowerSeries D.Φ ℂ_[p] :=
  MvPowerSeries.C (κ₀⁻¹ * t j) *
    MvPowerSeries.rescale t
      (canonicalLogDeriv TM hU0 j - MvPowerSeries.C (MvPowerSeries.constantCoeff (canonicalLogDeriv TM hU0 j)))

/-- Lift an integral `ℂ_[p]`-power series to `MvPowerSeries Φ (New.valRingCp p)`. -/
def toValRingCpSeries {Φ : Type*} (S : MvPowerSeries Φ ℂ_[p]) (hS : ∀ a, ‖MvPowerSeries.coeff a S‖ ≤ 1) :
    MvPowerSeries Φ (New.valRingCp p) :=
  fun a ↦ ⟨MvPowerSeries.coeff a S, hS a⟩

omit [New.PadicPlace p] in
@[simp]
lemma map_toValRingCpSeries {Φ : Type*} (S : MvPowerSeries Φ ℂ_[p])
    (hS : ∀ a, ‖MvPowerSeries.coeff a S‖ ≤ 1) :
    (toValRingCpSeries S hS).map (algebraMap (New.valRingCp p) ℂ_[p]) = S := by
  ext a
  rw [MvPowerSeries.coeff_map]
  rfl

omit [New.PadicPlace p] in
lemma isLeastDegUnitModMax_toValRingCpSeries_iff {Φ : Type} [Fintype Φ]
    {S : MvPowerSeries Φ ℂ_[p]} (hS : ∀ a, ‖MvPowerSeries.coeff a S‖ ≤ 1) (α : Φ →₀ ℕ) :
    IsLeastDegUnitModMax (toValRingCpSeries S hS) α ↔
      ‖MvPowerSeries.coeff α S‖ = 1 ∧
        ∀ β : Φ →₀ ℕ, β.degree ≤ α.degree → β ≠ α → ‖MvPowerSeries.coeff β S‖ < 1 :=
  Iff.rfl

/-- **Same-norm scale invariance of `scaledLogDeriv`:** replacing `(t, κ₀)` by any `(t', κ₀')` with
`∀ i, ‖t' i‖ = ‖t i‖` and `‖κ₀'‖ = ‖κ₀‖` preserves the norm of EVERY coefficient of `scaledLogDeriv`
(hence preserves integrality AND `IsLeastDegUnitModMax`, both unmasked and masked!). -/
theorem norm_coeff_scaledLogDeriv_eq_of_norm_eq (TM : ERH.ThetaModel P D.towerExp)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    {t t' : D.Φ → ℂ_[p]} {κ₀ κ₀' : ℂ_[p]}
    (ht : ∀ i, ‖t' i‖ = ‖t i‖) (hκ : ‖κ₀'‖ = ‖κ₀‖) (j : D.Φ) (a : D.Φ →₀ ℕ) :
    ‖MvPowerSeries.coeff a (scaledLogDeriv TM hU0 t' κ₀' j)‖ =
      ‖MvPowerSeries.coeff a (scaledLogDeriv TM hU0 t κ₀ j)‖ := by
  unfold scaledLogDeriv
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_rescale,
    MvPowerSeries.coeff_rescale, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_inv, norm_inv, hκ, ht j]
  congr 2
  rw [Finsupp.prod, Finsupp.prod, norm_prod, norm_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [norm_pow, norm_pow, ht i]

/-- **Logarithmic derivative of a product:** `Lg₂ = Lg₁ + B` whenever `U₂ = U₁ * W` with
`constantCoeff U₁ ≠ 0`, `constantCoeff W ≠ 0`. -/
theorem logDeriv_mul_eq_add {Φ : Type*} {K : Type*} [Field K]
    {U₁ U₂ W Lg₁ Lg₂ B : MvPowerSeries Φ K}
    (hU₁ : MvPowerSeries.constantCoeff U₁ ≠ 0) (hW : MvPowerSeries.constantCoeff W ≠ 0)
    (hmul : U₂ = U₁ * W) {j : Φ}
    (h1 : Lg₁ * U₁ = MvPowerSeries.pderiv j U₁) (h2 : Lg₂ * U₂ = MvPowerSeries.pderiv j U₂)
    (hB : B * W = MvPowerSeries.pderiv j W) : Lg₂ = Lg₁ + B := by
  have hu : IsUnit U₂ := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hmul, map_mul]
    exact (mul_ne_zero hU₁ hW).isUnit
  refine hu.mul_right_cancel ?_
  rw [h2, hmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← h1, ← hB]
  ring

omit [New.PadicPlace p] in
/-- **Integral unit frame-change invariance (`U₂ = U₁ * W`):** if `‖κ₀⁻¹ * t j‖ < 1` and
`rescale t (W⁻¹ * ∂_j W)` is integral, then changing the local frame `U₁ ↦ U₁ * W` perturbs EVERY
coefficient of `C (κ₀⁻¹ * t j) * rescale t (Lg j - C (Lg j)(0))` by strictly less than `1`! -/
theorem norm_coeff_scaledLogDeriv_sub_lt_one_of_unit_frame_change {Φ : Type*}
    {U₁ U₂ W Lg₁ Lg₂ B : MvPowerSeries Φ ℂ_[p]}
    (hU₁ : MvPowerSeries.constantCoeff U₁ ≠ 0) (hW : MvPowerSeries.constantCoeff W ≠ 0)
    (hmul : U₂ = U₁ * W) {j : Φ}
    (h1 : Lg₁ * U₁ = MvPowerSeries.pderiv j U₁) (h2 : Lg₂ * U₂ = MvPowerSeries.pderiv j U₂)
    (hB : B * W = MvPowerSeries.pderiv j W)
    {t : Φ → ℂ_[p]} {κ₀ : ℂ_[p]}
    (hpref : ‖κ₀⁻¹ * t j‖ < 1) (hB_int : ∀ a, ‖MvPowerSeries.coeff a (MvPowerSeries.rescale t B)‖ ≤ 1)
    (a : Φ →₀ ℕ) :
    ‖MvPowerSeries.coeff a
        (MvPowerSeries.C (κ₀⁻¹ * t j) * MvPowerSeries.rescale t (Lg₂ - MvPowerSeries.C (MvPowerSeries.constantCoeff Lg₂)) -
         MvPowerSeries.C (κ₀⁻¹ * t j) * MvPowerSeries.rescale t (Lg₁ - MvPowerSeries.C (MvPowerSeries.constantCoeff Lg₁)))‖ < 1 := by
  classical
  have hadd : Lg₂ = Lg₁ + B := logDeriv_mul_eq_add hU₁ hW hmul h1 h2 hB
  have hdiff : MvPowerSeries.C (κ₀⁻¹ * t j) *
        MvPowerSeries.rescale t (Lg₂ - MvPowerSeries.C (MvPowerSeries.constantCoeff Lg₂)) -
      MvPowerSeries.C (κ₀⁻¹ * t j) *
        MvPowerSeries.rescale t (Lg₁ - MvPowerSeries.C (MvPowerSeries.constantCoeff Lg₁)) =
      MvPowerSeries.C (κ₀⁻¹ * t j) *
        MvPowerSeries.rescale t (B - MvPowerSeries.C (MvPowerSeries.constantCoeff B)) := by
    rw [hadd, map_add, map_add]
    have hsub : (Lg₁ + B - (MvPowerSeries.C (MvPowerSeries.constantCoeff Lg₁) +
          MvPowerSeries.C (MvPowerSeries.constantCoeff B))) -
        (Lg₁ - MvPowerSeries.C (MvPowerSeries.constantCoeff Lg₁)) =
        B - MvPowerSeries.C (MvPowerSeries.constantCoeff B) := by ring
    rw [← mul_sub, ← map_sub, hsub]
  rw [hdiff, MvPowerSeries.coeff_C_mul, norm_mul, map_sub, map_sub]
  by_cases ha : a = 0
  · subst ha
    have h0 : MvPowerSeries.coeff 0 (MvPowerSeries.rescale t B) = MvPowerSeries.constantCoeff B := by
      rw [MvPowerSeries.coeff_rescale]
      simp
    have hC0 : MvPowerSeries.coeff 0
        (MvPowerSeries.rescale t (MvPowerSeries.C (MvPowerSeries.constantCoeff B))) =
        MvPowerSeries.constantCoeff B := by
      rw [MvPowerSeries.coeff_rescale]
      simp
    rw [h0, hC0, sub_self, norm_zero, mul_zero]
    exact zero_lt_one
  · have hC0 : MvPowerSeries.coeff a
        (MvPowerSeries.rescale t (MvPowerSeries.C (MvPowerSeries.constantCoeff B))) = 0 := by
      rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C, ite_eq_right ha, mul_zero]
    rw [hC0, sub_zero]
    calc ‖κ₀⁻¹ * t j‖ * ‖MvPowerSeries.coeff a (MvPowerSeries.rescale t B)‖
        ≤ ‖κ₀⁻¹ * t j‖ * 1 := mul_le_mul_of_nonneg_left (hB_int a) (norm_nonneg _)
      _ = ‖κ₀⁻¹ * t j‖ := mul_one _
      _ < 1 := hpref

omit [New.PadicPlace p] in
/-- Any perturbation of a `ℂ_[p]`-power series whose every coefficient has norm `< 1` preserves
BOTH integrality (`∀ a, ‖coeff a ·‖ ≤ 1`) AND `IsLeastDegUnitModMax`! -/
theorem isLeastDegUnitModMax_of_norm_sub_lt_one {Φ : Type} [Fintype Φ]
    {S₁ S₂ : MvPowerSeries Φ ℂ_[p]}
    (hS₁ : ∀ a, ‖MvPowerSeries.coeff a S₁‖ ≤ 1)
    (hsub : ∀ a, ‖MvPowerSeries.coeff a (S₂ - S₁)‖ < 1) :
    (∀ a, ‖MvPowerSeries.coeff a S₂‖ ≤ 1) ∧
    ∀ α : Φ →₀ ℕ,
      (IsLeastDegUnitModMax (toValRingCpSeries S₂ (fun a ↦ by
          have := IsUltrametricDist.norm_add_le_max (MvPowerSeries.coeff a (S₂ - S₁)) (MvPowerSeries.coeff a S₁)
          rw [map_sub, sub_add_cancel] at this
          exact this.trans (max_le (hsub a).le (hS₁ a)))) α ↔
        IsLeastDegUnitModMax (toValRingCpSeries S₁ hS₁) α) := by
  have hS₂ : ∀ a, ‖MvPowerSeries.coeff a S₂‖ ≤ 1 := fun a ↦ by
    have h := IsUltrametricDist.norm_add_le_max (MvPowerSeries.coeff a (S₂ - S₁)) (MvPowerSeries.coeff a S₁)
    rw [map_sub, sub_add_cancel] at h
    exact h.trans (max_le (hsub a).le (hS₁ a))
  refine ⟨hS₂, fun α ↦ ?_⟩
  have h_eq_one : ∀ a, ‖MvPowerSeries.coeff a S₂‖ = 1 ↔ ‖MvPowerSeries.coeff a S₁‖ = 1 := by
    intro a
    have hd : ‖MvPowerSeries.coeff a S₂ - MvPowerSeries.coeff a S₁‖ < 1 := by
      rw [← map_sub]; exact hsub a
    constructor <;> intro h1
    · have hle := hS₁ a
      have hge : 1 ≤ max ‖MvPowerSeries.coeff a S₁‖ ‖MvPowerSeries.coeff a S₂ - MvPowerSeries.coeff a S₁‖ := by
        have h := IsUltrametricDist.norm_add_le_max (MvPowerSeries.coeff a S₁)
          (MvPowerSeries.coeff a S₂ - MvPowerSeries.coeff a S₁)
        rw [add_sub_cancel, h1] at h
        exact h
      rcases le_max_iff.1 hge with h | h
      · exact le_antisymm hle h
      · linarith
    · have hle := hS₂ a
      have hge : 1 ≤ max ‖MvPowerSeries.coeff a S₂‖ ‖MvPowerSeries.coeff a S₁ - MvPowerSeries.coeff a S₂‖ := by
        have h := IsUltrametricDist.norm_add_le_max (MvPowerSeries.coeff a S₂)
          (MvPowerSeries.coeff a S₁ - MvPowerSeries.coeff a S₂)
        rw [add_sub_cancel, h1] at h
        exact h
      rw [norm_sub_rev] at hge
      rcases le_max_iff.1 hge with h | h
      · exact le_antisymm hle h
      · linarith
  have h_lt_one : ∀ a, ‖MvPowerSeries.coeff a S₂‖ < 1 ↔ ‖MvPowerSeries.coeff a S₁‖ < 1 := fun a ↦ by
    constructor <;> intro hlt
    · exact lt_of_le_of_ne (hS₁ a) fun h ↦ hlt.ne ((h_eq_one a).2 h)
    · exact lt_of_le_of_ne (hS₂ a) fun h ↦ hlt.ne ((h_eq_one a).1 h)
  rw [isLeastDegUnitModMax_toValRingCpSeries_iff, isLeastDegUnitModMax_toValRingCpSeries_iff]
  exact and_congr (h_eq_one α) (forall_congr' fun β ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ h_lt_one β)

/-- For every odd prime `3 ≤ p` coprime to `P.q₁ D.towerExp` and `p ≠ P.d`, the canonical
logarithmic-derivative prefactor satisfies `‖(actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j‖ < 1`. -/
lemma norm_inv_actualKappa_mul_actualVarpi_lt_one (D : New.Data P) (p : ℕ) [hp : Fact p.Prime]
    [New.PadicPlace p] (hp3 : 3 ≤ p) (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (j : D.Φ) :
    ‖(actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j‖ < 1 := by
  rw [norm_mul, norm_inv, norm_actualKappa p, norm_actualVarpi D p hcop hp_d j,
    ← Real.rpow_neg (Nat.cast_nonneg p), ← Real.rpow_add (Nat.cast_pos.2 hp.out.pos)]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hpm1 : (2 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  have hinv_le : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := by
    rw [one_div, one_div]
    exact inv_anti₀ (by norm_num) hpm1
  have hrad_nn : 0 ≤ (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm j) :=
    (ERH.cmFieldWord D.E p).radius_nonneg p _
  have hexp_neg : -(1 - 1 / ((p : ℝ) - 1)) +
      -(ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm j) < 0 := by
    linarith
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 hexp_neg

/-- **Masked near-pair least-degree unit from pure-power mod-`𝔪` expansion (`NearPairs.IsNearPair.eq_and_eq_of_partner_eq`):**
for `p ≤ D.k` coprime to `P.q₁ D.towerExp`, `S_ex := P.frobExitSet D.towerExp p`,
`Φ₀ := {τ | ∃ e, D.IsNearPair p S_ex τ e}`, `τ ∈ Φ₀`, `e := D.nearPairExponent p S_ex τ`,
`j := P.partner D.towerExp p e τ`: if an integral series `N` has unit coefficient at
`X_τ ^ (p ^ e)` and every unit-norm monomial `β` of degree `≤ p ^ e` is a pure exit power
`X_{i'} ^ (p ^ a)` with `0 < a`, `a ∈ S_ex i'`, `P.partner D.towerExp p a i' = j`, then
**`IsLeastDegUnitModMax (maskDiag Φ₀ N) (Finsupp.single τ (p ^ e))`** holds unconditionally
(with ZERO assumption that `e` is the first exit or that non-heavy exits are absent!). -/
theorem isLeastDegUnitModMax_maskDiag_of_purePowerModMax
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hk : p ≤ D.k)
    {τ : D.Φ}
    (hτ_mem : τ ∈ @Finset.filter D.Φ (fun σ ↦ ∃ e, D.IsNearPair p (P.frobExitSet D.towerExp p) σ e)
      (Classical.decPred _) Finset.univ)
    {N : MvPowerSeries D.Φ (New.valRingCp p)}
    (hunit_main : ‖(MvPowerSeries.coeff
        (Finsupp.single τ (p ^ D.nearPairExponent p (P.frobExitSet D.towerExp p) τ)) N).1‖ = 1)
    (hpure : ∀ β : D.Φ →₀ ℕ,
      β.degree ≤ p ^ D.nearPairExponent p (P.frobExitSet D.towerExp p) τ →
      ‖(MvPowerSeries.coeff β N).1‖ = 1 →
      ∃ (i' : D.Φ) (a : ℕ), 0 < a ∧ a ∈ P.frobExitSet D.towerExp p i' ∧
        P.partner D.towerExp p a i' =
          P.partner D.towerExp p (D.nearPairExponent p (P.frobExitSet D.towerExp p) τ) τ ∧
        β = Finsupp.single i' (p ^ a)) :
    let S_ex := P.frobExitSet D.towerExp p
    let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun σ ↦ ∃ e, D.IsNearPair p S_ex σ e)
      (Classical.decPred _) Finset.univ
    IsLeastDegUnitModMax (maskDiag Φ₀ N)
      (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)) := by
  classical
  let S_ex := P.frobExitSet D.towerExp p
  let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun σ ↦ ∃ e, D.IsNearPair p S_ex σ e)
    (Classical.decPred _) Finset.univ
  let e := D.nearPairExponent p S_ex τ
  have hτ_ex : ∃ e', D.IsNearPair p S_ex τ e' := (Finset.mem_filter.1 hτ_mem).2
  have hτ : D.IsNearPair p S_ex τ e := D.isNearPair_nearPairExponent hτ_ex
  have hcoeff_mask (β : D.Φ →₀ ℕ) :
      MvPowerSeries.coeff β (maskDiag Φ₀ N) =
        if β.support ⊆ Φ₀ then MvPowerSeries.coeff β N else 0 := by
    rw [maskDiag, MvPowerSeries.coeff_rescale]
    by_cases hsub : β.support ⊆ Φ₀
    · rw [ite_eq_left hsub]
      have hprod : β.prod (fun i n ↦ (if i ∈ Φ₀ then (1 : New.valRingCp p) else 0) ^ n) = 1 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_one fun i hi ↦ ?_
        rw [ite_eq_left (hsub hi), one_pow]
      rw [hprod, one_mul]
    · rw [ite_eq_right hsub]
      obtain ⟨i, hi_supp, hi_not⟩ := Finset.not_subset.1 hsub
      have hi_ne : β i ≠ 0 := Finsupp.mem_support_iff.1 hi_supp
      have hprod : β.prod (fun j n ↦ (if j ∈ Φ₀ then (1 : New.valRingCp p) else 0) ^ n) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero hi_supp ?_
        rw [ite_eq_right hi_not, zero_pow hi_ne]
      rw [hprod, zero_mul]
  refine ⟨?_, ?_⟩
  · have hsupp : (Finsupp.single τ (p ^ e)).support ⊆ Φ₀ := by
      intro x hx
      have hx' : x = τ := by
        by_contra hne
        exact (Finsupp.mem_support_iff.1 hx) (Finsupp.single_eq_of_ne hne)
      exact hx' ▸ hτ_mem
    rw [hcoeff_mask, ite_eq_left hsupp]
    exact hunit_main
  · intro β hdeg hne
    rw [hcoeff_mask]
    by_cases hsub : β.support ⊆ Φ₀
    · rw [ite_eq_left hsub]
      refine lt_of_le_of_ne (MvPowerSeries.coeff β N).2 fun h1 ↦ ?_
      have hdeg' : β.degree ≤ p ^ e := by
        simpa [Finsupp.degree_single] using hdeg
      obtain ⟨i', a, ha_pos, ha_ex, hpart, rfl⟩ := hpure β hdeg' h1
      have hpa_ne : p ^ a ≠ 0 := pow_ne_zero a hp.out.ne_zero
      have hi'_mem : i' ∈ Φ₀ := hsub (Finsupp.mem_support_iff.2 (by simpa using hpa_ne))
      obtain ⟨e'', hi''⟩ := (Finset.mem_filter.1 hi'_mem).2
      have ha_le : a ≤ e := by
        have hpow : p ^ a ≤ p ^ e := by simpa [Finsupp.degree_single] using hdeg'
        exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hpow
      have h2lt : 2 * a < New.l₀ D.towerExp := by
        have := hτ.two_mul_lt
        omega
      have hnp' : D.IsNearPair p S_ex i' a :=
        ⟨ha_pos, ha_ex, h2lt, hi''.start_mem, hpart ▸ hτ.end_mem⟩
      obtain ⟨rfl, rfl⟩ := hτ.eq_and_eq_of_partner_eq hcop hk hnp' hpart.symm
      exact hne rfl
    · rw [ite_eq_right hsub]
      simp

end CanonicalLogDerivInvariance

/-! ### 7. Unramified `DiagonalisingChart` linear-part theorem & full composed Tate first-exit producer -/

section TateLogDerivativeAssembly

open Matrix Tate
open Tate.FormalInverse Tate.MarkedParameters Tate.DiagonalCommutant Tate.Evaluation
  Tate.LeadingCoefficient Tate.CarryWeightMinimum Tate.ScaledMulPi Tate.OccupiedRows
  Tate.MarkedCharacterValuation Tate.ParamsJacobian Tate.PartialEvaluation
  Tate.LogDerivativeUnitOfCube Tate.AdjointComparison Tate.ExponentialLimit
  Tate.DiagonalisingChart Tate.MulSeriesJacobian

private lemma norm_matrix_mul_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {α β γ : Type*} [Fintype β] {A : Matrix α β K} {B : Matrix β γ K}
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ j k, ‖B j k‖ ≤ 1) (i : α) (k : γ) :
    ‖(A * B) i k‖ ≤ 1 := by
  rw [Matrix.mul_apply]
  refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_)
  rw [norm_mul]
  exact (mul_le_mul (hA i j) (hB j k) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma norm_det_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι K}
    (hA : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, norm_mul]
  have hsign : ‖((Equiv.Perm.sign σ : ℤ) : K)‖ ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hprod : ‖∏ i : ι, A (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_induction (fun i ↦ ‖A (σ i) i‖) (fun x ↦ 0 ≤ x ∧ x ≤ 1)
      (fun a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦ ⟨mul_nonneg ha0 hb0,
        (mul_le_mul ha1 hb1 hb0 zero_le_one).trans_eq (mul_one 1)⟩)
      ⟨zero_le_one, le_rfl⟩ (fun i _ ↦ ⟨norm_nonneg _, hA _ _⟩) |>.2
  exact (mul_le_mul hsign hprod (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma norm_adjugate_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι K}
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (i j : ι) : ‖A.adjugate i j‖ ≤ 1 := by
  rw [Matrix.adjugate_apply]
  refine norm_det_le_one fun r c ↦ ?_
  by_cases hrc : r = j
  · subst hrc
    rw [Matrix.updateRow_self]
    by_cases hci : c = i <;> simp [hci]
  · rw [Matrix.updateRow_ne hrc]
    exact hA r c

/-- **Automatic unramified `hlinM` & `hm` for `Tate.DiagonalisingChart`:**
at an unramified prime (`∀ s < h, dbar s ≤ 1`), ANY integral diagonalising chart `(Φ, Ψ)` produced
by `Tate.DiagonalisingChart.exists_diagonalising_chart_of_eigenbasis` on an exponential `Xe` with
integral unit-determinant Jacobian (`hX_int`, `hX_det`) intertwined with `Sεy` (`hXε`)
**AUTOMATICALLY** satisfies `hlinM` and `hm` (with `m x := coeff (single (emb x) 1) ((Φ (inl x)).subst Xe)`
having `‖m x‖ = 1` by the 3-line `M * N = 1` identity)! -/
theorem exists_linearPart_single_unit_of_diagonalising_unramified
    {p h : ℕ} {dbar : ℕ → ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K] [hp : Fact p.Prime]
    (hh : 0 < h) (hdbar_le : ∀ s < h, dbar s ≤ 1)
    {ι τ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ'] [DecidableEq τ']
    {Xe Sεy : ι → MvPowerSeries ι K}
    (hXe0 : ∀ i, constantCoeff (Xe i) = 0) (hSεy0 : ∀ i, constantCoeff (Sεy i) = 0)
    (hX_int : ∀ i j, ‖jac Xe i j‖ ≤ 1) (hX_det : ‖(jac Xe).det‖ = 1)
    {ζy : K} (hζy : IsPrimitiveRoot ζy (p ^ h - 1))
    {Φ : Coord h dbar ⊕ τ' → MvPowerSeries ι K}
    {Ψ : ι → MvPowerSeries (Coord h dbar ⊕ τ') K}
    (hΦ : ∀ z a, ‖coeff a (Φ z)‖ ≤ 1) (hΦ0 : ∀ z, constantCoeff (Φ z) = 0)
    (hΨ : ∀ j a, ‖coeff a (Ψ j)‖ ≤ 1) (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hΨΦ : ∀ j, (Ψ j).subst Φ = X j) (hJ : jac Φ * jac Ψ = 1)
    (hE : conj Φ Ψ Sεy = diag (Sum.elim (fun x : Coord h dbar ↦ ζy ^ p ^ (x.1 : ℕ)) fun _ ↦ 0))
    {emb : Coord h dbar → ι} {ev : ι → K}
    (hev1 : ∀ x, ev (emb x) = ζy ^ p ^ (x.1 : ℕ))
    (hev0 : ∀ i, i ∉ Set.range emb → ev i = 0)
    (hXε : ∀ i, (Sεy i).subst Xe = rescale ev (Xe i)) :
    ∃ m : Coord h dbar → K, (∀ x, ‖m x‖ = 1) ∧
      ∀ (x : Coord h dbar) (i : ι),
        coeff (Finsupp.single i 1) ((Φ (Sum.inl x)).subst Xe) = if i = emb x then m x else 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpos : 1 ≤ p ^ h := Nat.one_le_pow h p hp.out.pos
  have hζ0 : ζy ≠ 0 := hζy.ne_zero (by
    have : 2 ≤ p ^ h := hp2.trans (Nat.le_self_pow hh.ne' p)
    omega)
  have hdist : ∀ s s' : Fin h, s ≠ s' → ζy ^ p ^ (s : ℕ) ≠ ζy ^ p ^ (s' : ℕ) := by
    intro s s' hne h1
    have hdvd := dvd_of_pow_eq hζy hζ0 h1
    push_cast [Nat.cast_sub hpos] at hdvd
    exact hne (Fin.ext (eq_of_dvd_pow_sub_pow hp2 s'.2 s.2 hdvd)).symm
  have hXes := hasSubst_of_constantCoeff_zero hXe0
  have hSεys := hasSubst_of_constantCoeff_zero hSεy0
  have hΦs := hasSubst_of_constantCoeff_zero hΦ0
  -- Step 1: `coeff (single i 1) ((Φ (inl x)).subst Xe) = 0` for all `i ≠ emb x`.
  have hzero : ∀ (x : Coord h dbar) (i : ι), i ≠ emb x →
      coeff (Finsupp.single i 1) ((Φ (Sum.inl x)).subst Xe) = 0 := by
    intro x i hi
    have hconj := conj_spec hΦ0 hΨ0 hΨΦ Sεy (Sum.inl x)
    rw [hE, Tate.DiagonalCommutant.diag, Sum.elim_inl, subst_mul hΦs, subst_C, subst_X hΦs] at hconj
    have hres : rescale ev ((Φ (Sum.inl x)).subst Xe) =
        C (ζy ^ p ^ (x.1 : ℕ)) * ((Φ (Sum.inl x)).subst Xe) := by
      calc rescale ev ((Φ (Sum.inl x)).subst Xe)
          = (Φ (Sum.inl x)).subst (fun j ↦ rescale ev (Xe j)) :=
            Tate.RescaleSubst.rescale_subst ev hXes _
        _ = (Φ (Sum.inl x)).subst (fun j ↦ (Sεy j).subst Xe) := by simp only [hXε]
        _ = ((Φ (Sum.inl x)).subst Sεy).subst Xe := (subst_comp_subst_apply hSεys hXes _).symm
        _ = (C (ζy ^ p ^ (x.1 : ℕ)) * Φ (Sum.inl x)).subst Xe := by rw [hconj]
        _ = C (ζy ^ p ^ (x.1 : ℕ)) * ((Φ (Sum.inl x)).subst Xe) := by
            rw [subst_mul hXes, subst_C]
    have hcoeff := congrArg (coeff (Finsupp.single i 1)) hres
    rw [coeff_rescale, Finsupp.prod_single_index (h := fun s m ↦ ev s ^ m) (pow_zero _), pow_one,
      coeff_C_mul] at hcoeff
    have hev_ne : ev i ≠ ζy ^ p ^ (x.1 : ℕ) := by
      by_cases hmem : i ∈ Set.range emb
      · obtain ⟨x', rfl⟩ := hmem
        rw [hev1 x']
        intro heq
        have hs_eq : x'.1 = x.1 := by
          by_contra hne
          exact hdist x'.1 x.1 hne heq
        have hx_eq : x' = x := by
          rcases x with ⟨s, ⟨k, hk⟩⟩
          rcases x' with ⟨s', ⟨k', hk'⟩⟩
          dsimp only at hs_eq
          subst hs_eq
          have hle := hdbar_le s'.1 s'.2
          have : k' = k := by omega
          subst this
          rfl
        exact hi (congrArg emb hx_eq)
      · rw [hev0 i hmem]
        exact (pow_ne_zero _ hζ0).symm
    have hsub : (ev i - ζy ^ p ^ (x.1 : ℕ)) *
        coeff (Finsupp.single i 1) ((Φ (Sum.inl x)).subst Xe) = 0 := by
      linear_combination hcoeff
    exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hev_ne)
  -- Step 2: `M := jac Φ * jac Xe` and `N := (det (jac Xe))⁻¹ • adjugate (jac Xe) * jac Ψ` satisfy `M * N = 1`.
  let m : Coord h dbar → K := fun x ↦ coeff (Finsupp.single (emb x) 1) ((Φ (Sum.inl x)).subst Xe)
  refine ⟨m, fun x ↦ ?_, fun x i ↦ ?_⟩
  · have hdet_ne : (jac Xe).det ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hX_det; exact zero_ne_one hX_det
    let M : Matrix (Coord h dbar ⊕ τ') ι K := jac Φ * jac Xe
    let Cmat : Matrix ι ι K := (jac Xe).det⁻¹ • (jac Xe).adjugate
    let N : Matrix ι (Coord h dbar ⊕ τ') K := Cmat * jac Ψ
    have hC_inv : jac Xe * Cmat = 1 := by
      dsimp only [Cmat]
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
    have hMN : M * N = 1 := by
      dsimp only [M, N]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (jac Xe), hC_inv, Matrix.one_mul, hJ]
    have hM_le : ∀ z i, ‖M z i‖ ≤ 1 :=
      norm_matrix_mul_le_one (fun z j ↦ hΦ z _) hX_int
    have hC_le : ∀ i j, ‖Cmat i j‖ ≤ 1 := fun i j ↦ by
      dsimp only [Cmat]
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, hX_det, inv_one, one_mul]
      exact norm_adjugate_le_one hX_int i j
    have hN_le : ∀ i z, ‖N i z‖ ≤ 1 :=
      norm_matrix_mul_le_one hC_le (fun j z ↦ hΨ j _)
    have hM_eq : ∀ i, M (Sum.inl x) i = coeff (Finsupp.single i 1) ((Φ (Sum.inl x)).subst Xe) := fun i ↦ by
      have := congrFun (congrFun (jac_subst hΦ0 hXe0) (Sum.inl x)) i
      exact this.symm
    have hentry := congrFun (congrFun hMN (Sum.inl x)) (Sum.inl x)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hentry
    rw [Finset.sum_eq_single (emb x)
      (fun i _ hi ↦ by rw [hM_eq i, hzero x i hi, zero_mul])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)] at hentry
    rw [hM_eq (emb x)] at hentry
    have hprod_norm : ‖m x‖ * ‖N (emb x) (Sum.inl x)‖ = 1 := by
      rw [← norm_mul, hentry, norm_one]
    have hm_le : ‖m x‖ ≤ 1 := by
      dsimp only [m]
      rw [← hM_eq (emb x)]
      exact hM_le (Sum.inl x) (emb x)
    have hNx_le : ‖N (emb x) (Sum.inl x)‖ ≤ 1 := hN_le (emb x) (Sum.inl x)
    nlinarith [norm_nonneg (m x), norm_nonneg (N (emb x) (Sum.inl x))]
  · by_cases hi : i = emb x
    · subst hi; simp [m]
    · rw [ite_eq_right hi]; exact hzero x i hi

/-- **Carry-weight norm identities at an unramified prime (`ram = 1`) with `d r + dbar r = 1`:**
for `s₀ : Occ h dbar`, `dd ≥ 1`, and `∀ n ∈ [1, dd], dbar ((s₀ + n) % h) = 0`:
1. `p ^ dd * radius dbar s₀ = radius dbar ((s₀ + dd) % h)`
2. `radius dbar ((s₀ + dd) % h) < 1` (for EVERY prime `p ≥ 2`, including `p = 2`!)
3. `radius d r + radius dbar r = 1 / (p - 1)` for every `r`. -/
lemma carryWeight_unramified_firstExit_identities {p h : ℕ} [hp : Fact p.Prime] (hh : 0 < h)
    {d dbar : ℕ → ℕ} (hdual : ∀ r < h, d r + dbar r = 1)
    (s₀ : Occ h dbar) {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → dbar (((s₀.1 : ℕ) + n) % h) = 0) :
    (p : ℝ) ^ dd * (New.CarryWeight.radius p h (rowCost dbar 1) (s₀.1 : ℕ) : ℝ) =
      (New.CarryWeight.radius p h (rowCost dbar 1) (((s₀.1 : ℕ) + dd) % h) : ℝ) ∧
    (New.CarryWeight.radius p h (rowCost dbar 1) (((s₀.1 : ℕ) + dd) % h) : ℝ) < 1 ∧
    (New.CarryWeight.radius p h (rowCost d 1) (((s₀.1 : ℕ) + dd) % h) : ℝ) +
      (New.CarryWeight.radius p h (rowCost dbar 1) (((s₀.1 : ℕ) + dd) % h) : ℝ) =
        1 / ((p : ℝ) - 1) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp1_q : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.one_lt
  have hden_pos_q : (0 : ℚ) < (p : ℚ) ^ h - 1 := by
    have : (1 : ℚ) < (p : ℚ) ^ h := one_lt_pow₀ hp1_q hh.ne'
    linarith
  have hpow_q : (p : ℚ) ^ dd * New.CarryWeight.radius p h (rowCost dbar 1) (s₀.1 : ℕ) =
      New.CarryWeight.radius p h (rowCost dbar 1) (((s₀.1 : ℕ) + dd) % h) := by
    have h_rad := New.CarryWeight.pow_mul_radius hp2 hh (rowCost dbar 1) (s₀.1 : ℕ) dd
    have hsum0 : ∑ e ∈ Finset.range dd,
        (p : ℚ) ^ (dd - 1 - e) * rowCost dbar 1 (((s₀.1 : ℕ) + e + 1) % h) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have he' : e < dd := Finset.mem_range.1 he
      have h0 := hfree (e + 1) (by omega) (by omega)
      simp [rowCost, add_assoc, h0]
    rw [hsum0, add_zero] at h_rad
    exact h_rad
  have hlt1_q : New.CarryWeight.radius p h (rowCost dbar 1) (((s₀.1 : ℕ) + dd) % h) < 1 := by
    unfold New.CarryWeight.radius
    rw [div_lt_one hden_pos_q]
    let i := ((s₀.1 : ℕ) + dd) % h
    have hterm_le : ∀ a ∈ Finset.range h,
        (p : ℚ) ^ (h - 1 - a) * rowCost dbar 1 ((i + a + 1) % h) ≤ (p : ℚ) ^ (h - 1 - a) := by
      intro a _
      have hle1 : dbar ((i + a + 1) % h) ≤ 1 := by
        have := hdual ((i + a + 1) % h) (Nat.mod_lt _ hh)
        omega
      have hr : rowCost dbar 1 ((i + a + 1) % h) ≤ 1 := by
        simp only [rowCost, Nat.cast_one, div_one]
        exact_mod_cast hle1
      exact mul_le_of_le_one_right (pow_nonneg (by positivity) _) hr
    have hlast_mem : h - 1 ∈ Finset.range h := Finset.mem_range.2 (by omega)
    have hlast_lt : (p : ℚ) ^ (h - 1 - (h - 1)) * rowCost dbar 1 ((i + (h - 1) + 1) % h) <
        (p : ℚ) ^ (h - 1 - (h - 1)) := by
      have hmod : (i + (h - 1) + 1) % h = i := by
        have h1 : i + (h - 1) + 1 = i + h := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hh)]
      have h0 : dbar i = 0 := hfree dd hdd le_rfl
      rw [hmod, rowCost, h0]
      simp
    have hsum_lt : ∑ a ∈ Finset.range h, (p : ℚ) ^ (h - 1 - a) * rowCost dbar 1 ((i + a + 1) % h) <
        ∑ a ∈ Finset.range h, (p : ℚ) ^ (h - 1 - a) :=
      Finset.sum_lt_sum hterm_le ⟨h - 1, hlast_mem, hlast_lt⟩
    have hgeom_q : ∑ a ∈ Finset.range h, (p : ℚ) ^ (h - 1 - a) = ((p : ℚ) ^ h - 1) / ((p : ℚ) - 1) := by
      have hrev : ∑ a ∈ Finset.range h, (p : ℚ) ^ (h - 1 - a) = ∑ a ∈ Finset.range h, (p : ℚ) ^ a :=
        Finset.sum_range_reflect (fun a ↦ (p : ℚ) ^ a) h
      rw [hrev, geom_sum_eq (ne_of_gt hp1_q)]
    have hgeom_le : ((p : ℚ) ^ h - 1) / ((p : ℚ) - 1) ≤ (p : ℚ) ^ h - 1 :=
      div_le_self hden_pos_q.le (by linarith [show (2 : ℚ) ≤ (p : ℚ) by exact_mod_cast hp2])
    exact (lt_of_lt_of_le hsum_lt hgeom_q.le).trans_le hgeom_le
  have hsum_q : New.CarryWeight.radius p h (rowCost d 1) (((s₀.1 : ℕ) + dd) % h) +
      New.CarryWeight.radius p h (rowCost dbar 1) (((s₀.1 : ℕ) + dd) % h) =
        1 / ((p : ℚ) - 1) := by
    unfold New.CarryWeight.radius
    rw [← add_div, ← Finset.sum_add_distrib]
    have hadd : ∀ a ∈ Finset.range h,
        (p : ℚ) ^ (h - 1 - a) * rowCost d 1 ((((s₀.1 : ℕ) + dd) % h + a + 1) % h) +
        (p : ℚ) ^ (h - 1 - a) * rowCost dbar 1 ((((s₀.1 : ℕ) + dd) % h + a + 1) % h) =
        (p : ℚ) ^ (h - 1 - a) := by
      intro a _
      rw [← mul_add]
      have hd := hdual ((((s₀.1 : ℕ) + dd) % h + a + 1) % h) (Nat.mod_lt _ hh)
      have h1 : rowCost d 1 ((((s₀.1 : ℕ) + dd) % h + a + 1) % h) +
          rowCost dbar 1 ((((s₀.1 : ℕ) + dd) % h + a + 1) % h) = 1 := by
        simp only [rowCost, Nat.cast_one, div_one]
        exact_mod_cast hd
      rw [h1, mul_one]
    rw [Finset.sum_congr rfl hadd]
    have hrev : ∑ a ∈ Finset.range h, (p : ℚ) ^ (h - 1 - a) = ∑ a ∈ Finset.range h, (p : ℚ) ^ a :=
      Finset.sum_range_reflect (fun a ↦ (p : ℚ) ^ a) h
    rw [hrev, geom_sum_eq (ne_of_gt hp1_q)]
    have hden_ne : (p : ℚ) ^ h - 1 ≠ 0 := ne_of_gt hden_pos_q
    have hp1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
    field_simp [hden_ne, hp1_ne]
  exact ⟨by exact_mod_cast hpow_q, by exact_mod_cast hlt1_q, by exact_mod_cast hsum_q⟩

/-- **Fully composed unramified Tate–Raynaud–Cubical least-degree unit theorem (LIVE caller of ALL
FIVE Wave D/E Tate modules: `LogDerivativeUnitOfCube`, `DiagonalisingChart`, `AdjointComparison`,
`ExponentialLimit`, and `MulSeriesJacobian`!):**
Eliminates ALL of `P, Vu, IsPoincare, hSplin, hXε, hg, Φ, Ψ, hΦ..hyzero, m, hm, hlinM, cj, hcj, hcjp`
at any unramified prime (`ram = 1`), directly yielding integrality and `IsLeastDegUnitModMax` for
`C c' * rescale tL (Lg j - C (constantCoeff (Lg j)))`! -/
theorem isLeastDegUnit_logDerivative_of_unramified_eigenbases {p h : ℕ} {d dbar : ℕ → ℕ}
    {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    [hp : Fact p.Prime] (hh : 0 < h) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    -- Cubical frame over the unit ball + unit-det Jacobian of `Xe`
    {R : Subring K} (hR : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    {θ : MvPowerSeries ι K} {Xe : ι → MvPowerSeries ι K} (H : Cubical.CubicalFrame R θ Xe)
    (hX_int : ∀ i j, ‖jac Xe i j‖ ≤ 1) (hX_det : ‖(jac Xe).det‖ = 1)
    -- Multiplication by `p` (no `hSplin` needed — derived by `MulSeriesJacobian`!)
    {Sp : ι → MvPowerSeries ι K}
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hXp : ∀ i, (Sp i).subst Xe = rescale (fun _ : ι ↦ (p : K)) (Xe i))
    -- (X) Eigenbasis package for the first prime
    {Sεx Sπx : ι → MvPowerSeries ι K}
    (hSεx : ∀ i a, ‖coeff a (Sεx i)‖ ≤ 1) (hSεx0 : ∀ i, constantCoeff (Sεx i) = 0)
    (hSπx : ∀ i a, ‖coeff a (Sπx i)‖ ≤ 1) (hSπx0 : ∀ i, constantCoeff (Sπx i) = 0)
    (hεqx : Tate.LimitEndomorphism.iter Sεx (p ^ h) = Sεx)
    (hπεx : ∀ i, (Sπx i).subst Sεx = (Sεx i).subst Sπx)
    (hpεx : ∀ i, (Sp i).subst Sεx = (Sεx i).subst Sp)
    (hpπx : ∀ i, (Sp i).subst Sπx = (Sπx i).subst Sp)
    {ζx : K} (hζx : IsPrimitiveRoot ζx (p ^ h - 1))
    {hgenx : Fin h → MvPowerSeries ι K} (hgenx1 : ∀ s a, ‖coeff a (hgenx s)‖ ≤ 1)
    (hgenx0 : ∀ s, constantCoeff (hgenx s) = 0)
    (hhomx : ∀ s : Fin h, (hgenx s).subst Sεx = C (ζx ^ p ^ (s : ℕ)) * hgenx s)
    {κx : Type*} [Fintype κx] [DecidableEq κx] {Vx : Matrix ι κx K} {Wx : Matrix κx ι K}
    (hVWx : Vx * Wx = 1) (hWVx : Wx * Vx = 1) {labx : κx → Option (Fin h)} {ϑx : κx → K}
    (hεVx : jac Sεx * Vx =
      Vx * Matrix.diagonal (EigenbasisFacts.eig ζx (fun s : Fin h ↦ p ^ (s : ℕ)) labx))
    (hπVx : jac Sπx * Vx = Vx * Matrix.diagonal ϑx)
    (hcardx : ∀ s : Fin h, (Finset.univ.filter fun k ↦ labx k = some s).card = d s)
    (hθx : ∀ k, labx k ≠ none → ‖ϑx k‖ = ‖(p : K)‖)
    {𝒩x : Set (Matrix ι ι K)}
    (hK1x : ∀ ℓ : ι → K, (∀ z, ‖ℓ z‖ ≤ 1) → ∃ c : Fin h → K, (∀ s, ‖c s‖ ≤ 1) ∧
      ∃ (m : ℕ) (n : Fin m → Matrix ι ι K) (ℓs : Fin m → ι → K), (∀ j, n j ∈ 𝒩x) ∧
        (∀ j z, ‖ℓs j z‖ ≤ 1) ∧ ℓ = ∑ s, c s • grad (hgenx s) + ∑ j, ℓs j ᵥ* n j)
    (hK2x : ∀ n ∈ 𝒩x, ∀ s : Fin h, ∃ B : Matrix ι ι K, (∀ i j, ‖B i j‖ ≤ 1) ∧
      n * CyclicBasis.proj (jac Sεx) ζx (p ^ h) (p ^ (s : ℕ)) =
        B * CyclicBasis.proj (jac Sεx) ζx (p ^ h) (p ^ (s : ℕ)) * jac Sπx)
    {ξx : ι → K} (hξx : ∀ z, ‖ξx z‖ < 1) (hξxπ : ∀ i, eval ξx (Sπx i) = 0)
    (hξxε : ∀ i, eval ξx (Tate.LimitEndomorphism.iter Sεx (p ^ h - 1) i) = ξx i)
    (hxs : ∀ s : Fin h, 0 < d s → ‖eval ξx (hgenx s)‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d 1) (s : ℕ) : ℚ) : ℝ)))
    (hξxp : ∀ i, eval ξx (Sp i) = 0)
    (k : κx) (s : Fin h) (hk : labx k = some s) (hVk : ∀ z, ‖Vx z k‖ ≤ 1)
    (hgk : ‖∑ z, coeff (Finsupp.single z 1) (hgenx s) * Vx z k‖ = 1)
    -- (T) Division tower
    {y : ℕ → ι → K} (hy : ∀ m z, ‖y m z‖ < 1) (hy0 : y 0 = 0)
    (hyS : ∀ m i, eval (y (m + 1)) (Sp i) = y m i)
    -- (N) Non-triviality of the pairing on `(ξx, y 1)`
    (hN : ∀ P Vu : MvPowerSeries (ι ⊕ ι) K, IsPoincare p θ Xe Sp P Vu →
      eval (Sum.elim ξx (y 1)) Vu ≠ eval (Sum.elim (y 1) ξx) Vu)
    -- (Y) Eigenbasis package for the conjugate prime (NO `Φ, Ψ, hlinM, hm` needed!)
    {Sεy Sπy : ι → MvPowerSeries ι K}
    (hSεy : ∀ i a, ‖coeff a (Sεy i)‖ ≤ 1) (hSεy0 : ∀ i, constantCoeff (Sεy i) = 0)
    (hSπy : ∀ i a, ‖coeff a (Sπy i)‖ ≤ 1) (hSπy0 : ∀ i, constantCoeff (Sπy i) = 0)
    (hεqy : Tate.LimitEndomorphism.iter Sεy (p ^ h) = Sεy)
    (hπεy : ∀ i, (Sπy i).subst Sεy = (Sεy i).subst Sπy)
    (hpεy : ∀ i, (Sp i).subst Sεy = (Sεy i).subst Sp)
    (hpπy : ∀ i, (Sp i).subst Sπy = (Sπy i).subst Sp)
    {ζy : K} (hζy : IsPrimitiveRoot ζy (p ^ h - 1))
    {hgeny : Fin h → MvPowerSeries ι K} (hgeny1 : ∀ s a, ‖coeff a (hgeny s)‖ ≤ 1)
    (hgeny0 : ∀ s, constantCoeff (hgeny s) = 0)
    (hhomy : ∀ s : Fin h, (hgeny s).subst Sεy = C (ζy ^ p ^ (s : ℕ)) * hgeny s)
    {κy : Type*} [Fintype κy] [DecidableEq κy] {Vy : Matrix ι κy K} {Wy : Matrix κy ι K}
    (hVWy : Vy * Wy = 1) (hWVy : Wy * Vy = 1) {laby : κy → Option (Fin h)} {ϑy : κy → K}
    (hεVy : jac Sεy * Vy =
      Vy * Matrix.diagonal (EigenbasisFacts.eig ζy (fun s : Fin h ↦ p ^ (s : ℕ)) laby))
    (hπVy : jac Sπy * Vy = Vy * Matrix.diagonal ϑy)
    (hcardy : ∀ s : Fin h, (Finset.univ.filter fun k ↦ laby k = some s).card = dbar s)
    (hθy : ∀ k, laby k ≠ none → ‖ϑy k‖ = ‖(p : K)‖)
    {𝒩y : Set (Matrix ι ι K)}
    (hK1y : ∀ ℓ : ι → K, (∀ z, ‖ℓ z‖ ≤ 1) → ∃ c : Fin h → K, (∀ s, ‖c s‖ ≤ 1) ∧
      ∃ (m : ℕ) (n : Fin m → Matrix ι ι K) (ℓs : Fin m → ι → K), (∀ j, n j ∈ 𝒩y) ∧
        (∀ j z, ‖ℓs j z‖ ≤ 1) ∧ ℓ = ∑ s, c s • grad (hgeny s) + ∑ j, ℓs j ᵥ* n j)
    (hK2y : ∀ n ∈ 𝒩y, ∀ s : Fin h, ∃ B : Matrix ι ι K, (∀ i j, ‖B i j‖ ≤ 1) ∧
      n * CyclicBasis.proj (jac Sεy) ζy (p ^ h) (p ^ (s : ℕ)) =
        B * CyclicBasis.proj (jac Sεy) ζy (p ^ h) (p ^ (s : ℕ)) * jac Sπy)
    (hyπ : ∀ i, eval (y 1) (Sπy i) = 0)
    (hyε : ∀ i, eval (y 1) (Tate.LimitEndomorphism.iter Sεy (p ^ h - 1) i) = y 1 i)
    (hys : ∀ s : Fin h, 0 < dbar s → ‖eval (y 1) (hgeny s)‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar 1) (s : ℕ) : ℚ) : ℝ)))
    -- Single endomorphism `Sb` & Rosati adjoint `Sb'` generating `Sεy` (NO `hXε`, NO `hg`!)
    {Sb Sb' : ι → MvPowerSeries ι K}
    (hSb_int : ∀ i a, ‖coeff a (Sb i)‖ ≤ 1) (hSb0 : ∀ i, constantCoeff (Sb i) = 0)
    (hSb'0 : ∀ i, constantCoeff (Sb' i) = 0)
    {c_lim : ℝ} (hc0 : 0 ≤ c_lim) (hc1 : c_lim < 1) (q_lim : ℕ)
    (hlim_Sb : ∀ N m, ∃ n₀, ∀ n ≥ n₀, ∀ i,
      Tate.LimitEndomorphism.CongrBelow (c_lim ^ N) m (Sεy i)
        (Tate.LimitEndomorphism.iter Sb (q_lim ^ n) i))
    {w₀ : ι → K} (hw₀ : ∀ x, ‖w₀ x‖ ≤ 1)
    (hXSb : ∀ i, (Sb i).subst Xe = rescale w₀ (Xe i))
    {emb : Coord h dbar → ι} (hemb : Function.Injective emb) {ev : ι → K}
    (hev1 : ∀ x, ev (emb x) = ζy ^ p ^ (x.1 : ℕ))
    (hev0 : ∀ i, i ∉ Set.range emb → ev i = 0)
    (hw_lim : ∀ N, ∃ n₀, ∀ n ≥ n₀, ∀ x, ‖ev x - w₀ x ^ q_lim ^ n‖ ≤ c_lim ^ N)
    {u₀ : K} (hu₀ : ‖u₀‖ ≤ 1) (hSb'_eig : Matrix.mulVec (jac Sb') (fun z ↦ Vx z k) = u₀ • (fun z ↦ Vx z k))
    {s₀ : Occ h dbar} {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → dbar (((s₀.1 : ℕ) + n) % h) = 0)
    (hu_lim : ∀ N, ∃ n₀, ∀ n ≥ n₀, ‖ζy ^ p ^ (((s₀.1 : ℕ) + dd) % h) - u₀ ^ q_lim ^ n‖ ≤ c_lim ^ N)
    (hAdjUnit : ∀ P Vu : MvPowerSeries (ι ⊕ ι) K, IsPoincare p θ Xe Sp P Vu →
      ∃ Wu : MvPowerSeries (ι ⊕ ι) K, (∀ e, ‖coeff e Wu‖ ≤ 1) ∧
        Wu * P.subst (Sum.elim (fun x ↦ rename Sum.inl (Sb' x)) fun y ↦ X (Sum.inr y)) =
          P.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sb y)))
    -- Duality, scales, and logarithmic derivatives
    (hdual : ∀ r < h, d r + dbar r = 1) (hrow : (s : ℕ) = ((s₀.1 : ℕ) + dd) % h)
    {t : ℕ → K} (ht : ∀ r < h, 0 < dbar r →
      ‖t r‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar 1) r : ℚ) : ℝ)))
    {tL : ι → K} (htlam : ∀ x, ‖tL (emb x)‖ = ‖lam t (p : K) x‖)
    (hXt : ∀ i a, ‖coeff a (rescale tL (Xe i))‖ ≤ 1)
    {c' : K} (hc' : ‖c'‖ =
      (p : ℝ) ^ (-(1 - 1 / ((p : ℝ) - 1)) -
        (New.CarryWeight.radius p h (rowCost d 1) (((s₀.1 : ℕ) + dd) % h) : ℝ)))
    {Lg : ι → MvPowerSeries ι K} (hLg : ∀ j, Lg j * θ = pderiv j θ)
    (j : ι) (hcol : ∀ i, Vx i k = jac Xe i j) :
    (∀ a, ‖coeff a (C c' * rescale tL (Lg j - C (constantCoeff (Lg j))))‖ ≤ 1) ∧
      ‖coeff (Finsupp.single (emb (top s₀)) (p ^ dd))
        (C c' * rescale tL (Lg j - C (constantCoeff (Lg j))))‖ = 1 ∧
      ∀ β : ι →₀ ℕ, β.degree ≤ (Finsupp.single (emb (top s₀)) (p ^ dd)).degree →
        β ≠ Finsupp.single (emb (top s₀)) (p ^ dd) →
        ‖coeff β (C c' * rescale tL (Lg j - C (constantCoeff (Lg j))))‖ < 1 := by
  -- 1. Unramified `π0 = p` and `hSplin` from `MulSeriesJacobian`
  have hπ : ‖(p : K)‖ = (p : ℝ) ^ (-(1 / ((1 : ℕ) : ℝ))) := by
    rw [hpK, Nat.cast_one, div_one, Real.rpow_neg_one]
  have hdet_u : IsUnit (jac Xe).det := by
    refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
    rw [h0, norm_zero] at hX_det
    exact zero_ne_one hX_det
  have hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) = if j = i then (p : K) else 0 :=
    coeff_single_of_subst_eq_rescale H.x_zero hSp0 hXp hdet_u
  -- 2. `hXε` from `ExponentialLimit`
  have hXε : ∀ i, (Sεy i).subst Xe = rescale ev (Xe i) :=
    subst_limit_iter_eq_rescale H.x_zero hc0 hc1 q_lim hSb0 hw₀ hXSb hlim_Sb hw_lim
  -- 3. `hg` from `AdjointComparison`
  have hg : ∀ P Vu : MvPowerSeries (ι ⊕ ι) K, IsPoincare p θ Xe Sp P Vu →
      ∀ a, ‖coeff a ((PoincareDefect.hy P fun z ↦ Vx z k).subst Sεy -
        C (ζy ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * PoincareDefect.hy P fun z ↦ Vx z k)‖ ≤ 1 := by
    intro P Vu hPoin a
    obtain ⟨Wu, hWu, hW⟩ := hAdjUnit P Vu hPoin
    have hPsym : swap P = P := by rw [swap_eq_rename, hPoin.2.1]
    exact norm_coeff_hy_subst_limit_sub_le hPsym hPoin.2.2.1 hSb0 hSb'0 hW hSb'_eig hWu hVk
      hSb_int hu₀ hc0 hc1 q_lim hSεy hSεy0 hlim_Sb hu_lim a
  -- 4. Diagonalising chart `(r, Φ, Ψ)` from `DiagonalisingChart` + automatic `hlinM`, `hm`
  obtain ⟨r, Φ, Ψ, hΦ, hΦ0, hΨ, hΨ0, hΦΨ, hΨΦ, hJ, hE, hshiftΦ, hjrow, hjrow0,
      hinr, hynorm, hyzero⟩ :=
    exists_diagonalising_chart_of_eigenbasis hh one_pos hpK hπ hSεy hSεy0 hSπy hSπy0 hεqy hπεy
      hζy hgeny1 hgeny0 hhomy hVWy hWVy hεVy hπVy hcardy hθy hK1y hK2y (hy 1) hyπ hyε hys
  have hdbar_le : ∀ r < h, dbar r ≤ 1 := fun r hr ↦ by have := hdual r hr; omega
  obtain ⟨m, hm, hlinM⟩ := exists_linearPart_single_unit_of_diagonalising_unramified hh hdbar_le
    H.x_zero hSεy0 hX_int hX_det hζy hΦ hΦ0 hΨ hΨ0 hΨΦ hJ hE hev1 hev0 hXε
  -- 5. Exact canonical `cj` norm identities via `carryWeight_unramified_firstExit_identities`
  obtain ⟨hpow_rad, hrad_lt1, hsum_rad⟩ :=
    carryWeight_unramified_firstExit_identities (p := p) hh hdual s₀ hdd hfree
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp.out.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlam_top : ‖lam t (p : K) (top s₀)‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar 1) (s₀.1 : ℕ) : ℚ) : ℝ)) := by
    simp only [lam, top, pow_zero, mul_one]
    exact ht s₀.1 s₀.1.2 s₀.2
  have hlam_ne : lam t (p : K) (top s₀) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlam_top
    exact (Real.rpow_pos_of_pos hp_pos _).ne hlam_top
  let cj : K := (lam t (p : K) (top s₀))⁻¹ ^ (p ^ dd)
  have hcj : ‖cj‖ * ‖lam t (p : K) (top s₀)‖ ^ p ^ dd = 1 := by
    dsimp only [cj]
    rw [norm_pow, norm_inv, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 hlam_ne))]
  have hnorm_cj : ‖cj‖ =
      (p : ℝ) ^ (New.CarryWeight.radius p h (rowCost dbar 1) (((s₀.1 : ℕ) + dd) % h) : ℝ) := by
    dsimp only [cj]
    rw [norm_pow, norm_inv, hlam_top, ← Real.rpow_neg hp_pos.le, neg_neg, ← Real.rpow_natCast,
      ← Real.rpow_mul hp_pos.le, mul_comm, Nat.cast_pow, hpow_rad]
  have hnorm_cjp : ‖cj * (p : K)‖ =
      (p : ℝ) ^ ((New.CarryWeight.radius p h (rowCost dbar 1) (((s₀.1 : ℕ) + dd) % h) : ℝ) - 1) := by
    rw [norm_mul, hnorm_cj, hpK, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos, sub_eq_add_neg]
  have hcjp : ‖cj * (p : K)‖ < 1 := by
    rw [hnorm_cjp]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hc'_eq : ‖c'‖ = ‖cj * (p : K)‖ := by
    rw [hc', hnorm_cjp]
    congr 1
    linarith
  exact isLeastDegUnit_logDerivative_of_cubicalFrame hh one_pos hpK hϖ hπ hR H hSp hSp0 hSplin
    hSεx hSεx0 hSπx hSπx0 hεqx hπεx hpεx hpπx hζx hgenx1 hgenx0 hhomx hVWx hWVx hεVx hπVx
    hcardx hθx hK1x hK2x hξx hξxπ hξxε hxs hξxp k s hk hVk hgk hy hy0 hyS hN hSεy0 hSπy hSπy0
    hπεy hpεy hpπy hζy hΦ hΦ0 hΨ hΨ0 hΦΨ hΨΦ hJ hE hshiftΦ hjrow hjrow0 hyπ hinr hynorm hyzero
    ht hdd hfree hcj hcjp hg hdual hrow hXp hemb hev1 hev0 hXε hm hlinM htlam hXt hc'_eq hLg j
    hcol

/-- Unramified Tate–Raynaud eigenbasis & Rosati-adjoint package at a first-exit place `τ`
(zero `P, Vu, IsPoincare, hSplin, hXε, hg, Φ, Ψ, hlinM, hm, cj, c', Lg, N`!). -/
structure UnramifiedTateFirstExitData {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d) (τ : D.Φ) where
  h : ℕ
  hh : 0 < h
  d : ℕ → ℕ
  dbar : ℕ → ℕ
  hdual : ∀ r < h, d r + dbar r = 1
  Sp : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1
  hSp0 : ∀ i, constantCoeff (Sp i) = 0
  hXp : ∀ i, (Sp i).subst (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) =
    rescale (fun _ : D.Φ ↦ (p : ℂ_[p])) ((TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom))
  -- (X) Eigenbasis package for the first prime
  Sεx : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  Sπx : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  hSεx : ∀ i a, ‖coeff a (Sεx i)‖ ≤ 1
  hSεx0 : ∀ i, constantCoeff (Sεx i) = 0
  hSπx : ∀ i a, ‖coeff a (Sπx i)‖ ≤ 1
  hSπx0 : ∀ i, constantCoeff (Sπx i) = 0
  hεqx : Tate.LimitEndomorphism.iter Sεx (p ^ h) = Sεx
  hπεx : ∀ i, (Sπx i).subst Sεx = (Sεx i).subst Sπx
  hpεx : ∀ i, (Sp i).subst Sεx = (Sεx i).subst Sp
  hpπx : ∀ i, (Sp i).subst Sπx = (Sπx i).subst Sp
  ζx : ℂ_[p]
  hζx : IsPrimitiveRoot ζx (p ^ h - 1)
  hgenx : Fin h → MvPowerSeries D.Φ ℂ_[p]
  hgenx1 : ∀ s' a, ‖coeff a (hgenx s')‖ ≤ 1
  hgenx0 : ∀ s', constantCoeff (hgenx s') = 0
  hhomx : ∀ s' : Fin h, (hgenx s').subst Sεx = C (ζx ^ p ^ (s' : ℕ)) * hgenx s'
  κx : Type
  [fintype_κx : Fintype κx]
  [decEq_κx : DecidableEq κx]
  Vx : Matrix D.Φ κx ℂ_[p]
  Wx : Matrix κx D.Φ ℂ_[p]
  hVWx : Vx * Wx = 1
  hWVx : Wx * Vx = 1
  labx : κx → Option (Fin h)
  ϑx : κx → ℂ_[p]
  hεVx : jac Sεx * Vx =
    Vx * Matrix.diagonal (EigenbasisFacts.eig ζx (fun s' : Fin h ↦ p ^ (s' : ℕ)) labx)
  hπVx : jac Sπx * Vx = Vx * Matrix.diagonal ϑx
  hcardx : ∀ s' : Fin h, (Finset.univ.filter fun k' ↦ labx k' = some s').card = d s'
  hθx : ∀ k', labx k' ≠ none → ‖ϑx k'‖ = ‖(p : ℂ_[p])‖
  𝒩x : Set (Matrix D.Φ D.Φ ℂ_[p])
  hK1x : ∀ ℓ : D.Φ → ℂ_[p], (∀ z, ‖ℓ z‖ ≤ 1) → ∃ c : Fin h → ℂ_[p], (∀ s', ‖c s'‖ ≤ 1) ∧
    ∃ (m : ℕ) (n : Fin m → Matrix D.Φ D.Φ ℂ_[p]) (ℓs : Fin m → D.Φ → ℂ_[p]),
      (∀ i', n i' ∈ 𝒩x) ∧ (∀ i' z, ‖ℓs i' z‖ ≤ 1) ∧
      ℓ = ∑ s', c s' • grad (hgenx s') + ∑ i', ℓs i' ᵥ* n i'
  hK2x : ∀ n ∈ 𝒩x, ∀ s' : Fin h, ∃ B : Matrix D.Φ D.Φ ℂ_[p], (∀ i' j', ‖B i' j'‖ ≤ 1) ∧
    n * CyclicBasis.proj (jac Sεx) ζx (p ^ h) (p ^ (s' : ℕ)) =
      B * CyclicBasis.proj (jac Sεx) ζx (p ^ h) (p ^ (s' : ℕ)) * jac Sπx
  ξx : D.Φ → ℂ_[p]
  hξx : ∀ z, ‖ξx z‖ < 1
  hξxπ : ∀ i, eval ξx (Sπx i) = 0
  hξxε : ∀ i, eval ξx (Tate.LimitEndomorphism.iter Sεx (p ^ h - 1) i) = ξx i
  hxs : ∀ s' : Fin h, 0 < d s' → ‖eval ξx (hgenx s')‖ =
    (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d 1) (s' : ℕ) : ℚ) : ℝ))
  hξxp : ∀ i, eval ξx (Sp i) = 0
  k : κx
  s : Fin h
  hk : labx k = some s
  hVk : ∀ z, ‖Vx z k‖ ≤ 1
  hgk : ‖∑ z, coeff (Finsupp.single z 1) (hgenx s) * Vx z k‖ = 1
  -- (T) Division tower
  y : ℕ → D.Φ → ℂ_[p]
  hy : ∀ m z, ‖y m z‖ < 1
  hy0 : y 0 = 0
  hyS : ∀ m i, eval (y (m + 1)) (Sp i) = y m i
  -- (N) Non-triviality of pairing on `(ξx, y 1)`
  hN : ∀ P' Vu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p],
    IsPoincare p
      (C (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
        TM.U.map (New.ιₚ.comp TM.K.val.toRingHom))
      (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) Sp P' Vu →
    eval (Sum.elim ξx (y 1)) Vu ≠ eval (Sum.elim (y 1) ξx) Vu
  -- (Y) Eigenbasis package for the conjugate prime
  Sεy : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  Sπy : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  hSεy : ∀ i a, ‖coeff a (Sεy i)‖ ≤ 1
  hSεy0 : ∀ i, constantCoeff (Sεy i) = 0
  hSπy : ∀ i a, ‖coeff a (Sπy i)‖ ≤ 1
  hSπy0 : ∀ i, constantCoeff (Sπy i) = 0
  hεqy : Tate.LimitEndomorphism.iter Sεy (p ^ h) = Sεy
  hπεy : ∀ i, (Sπy i).subst Sεy = (Sεy i).subst Sπy
  hpεy : ∀ i, (Sp i).subst Sεy = (Sεy i).subst Sp
  hpπy : ∀ i, (Sp i).subst Sπy = (Sπy i).subst Sp
  ζy : ℂ_[p]
  hζy : IsPrimitiveRoot ζy (p ^ h - 1)
  hgeny : Fin h → MvPowerSeries D.Φ ℂ_[p]
  hgeny1 : ∀ s' a, ‖coeff a (hgeny s')‖ ≤ 1
  hgeny0 : ∀ s', constantCoeff (hgeny s') = 0
  hhomy : ∀ s' : Fin h, (hgeny s').subst Sεy = C (ζy ^ p ^ (s' : ℕ)) * hgeny s'
  κy : Type
  [fintype_κy : Fintype κy]
  [decEq_κy : DecidableEq κy]
  Vy : Matrix D.Φ κy ℂ_[p]
  Wy : Matrix κy D.Φ ℂ_[p]
  hVWy : Vy * Wy = 1
  hWVy : Wy * Vy = 1
  laby : κy → Option (Fin h)
  ϑy : κy → ℂ_[p]
  hεVy : jac Sεy * Vy =
    Vy * Matrix.diagonal (EigenbasisFacts.eig ζy (fun s' : Fin h ↦ p ^ (s' : ℕ)) laby)
  hπVy : jac Sπy * Vy = Vy * Matrix.diagonal ϑy
  hcardy : ∀ s' : Fin h, (Finset.univ.filter fun k' ↦ laby k' = some s').card = dbar s'
  hθy : ∀ k', laby k' ≠ none → ‖ϑy k'‖ = ‖(p : ℂ_[p])‖
  𝒩y : Set (Matrix D.Φ D.Φ ℂ_[p])
  hK1y : ∀ ℓ : D.Φ → ℂ_[p], (∀ z, ‖ℓ z‖ ≤ 1) → ∃ c : Fin h → ℂ_[p], (∀ s', ‖c s'‖ ≤ 1) ∧
    ∃ (m : ℕ) (n : Fin m → Matrix D.Φ D.Φ ℂ_[p]) (ℓs : Fin m → D.Φ → ℂ_[p]),
      (∀ i', n i' ∈ 𝒩y) ∧ (∀ i' z, ‖ℓs i' z‖ ≤ 1) ∧
      ℓ = ∑ s', c s' • grad (hgeny s') + ∑ i', ℓs i' ᵥ* n i'
  hK2y : ∀ n ∈ 𝒩y, ∀ s' : Fin h, ∃ B : Matrix D.Φ D.Φ ℂ_[p], (∀ i' j', ‖B i' j'‖ ≤ 1) ∧
    n * CyclicBasis.proj (jac Sεy) ζy (p ^ h) (p ^ (s' : ℕ)) =
      B * CyclicBasis.proj (jac Sεy) ζy (p ^ h) (p ^ (s' : ℕ)) * jac Sπy
  hyπ : ∀ i, eval (y 1) (Sπy i) = 0
  hyε : ∀ i, eval (y 1) (Tate.LimitEndomorphism.iter Sεy (p ^ h - 1) i) = y 1 i
  hys : ∀ s' : Fin h, 0 < dbar s' → ‖eval (y 1) (hgeny s')‖ =
    (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar 1) (s' : ℕ) : ℚ) : ℝ))
  -- Single endomorphism `Sb` & Rosati adjoint `Sb'`
  Sb : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  Sb' : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  hSb_int : ∀ i a, ‖coeff a (Sb i)‖ ≤ 1
  hSb0 : ∀ i, constantCoeff (Sb i) = 0
  hSb'0 : ∀ i, constantCoeff (Sb' i) = 0
  c_lim : ℝ
  hc0 : 0 ≤ c_lim
  hc1 : c_lim < 1
  q_lim : ℕ
  hlim_Sb : ∀ N m, ∃ n₀, ∀ n ≥ n₀, ∀ i,
    Tate.LimitEndomorphism.CongrBelow (c_lim ^ N) m (Sεy i)
      (Tate.LimitEndomorphism.iter Sb (q_lim ^ n) i)
  w₀ : D.Φ → ℂ_[p]
  hw₀ : ∀ x, ‖w₀ x‖ ≤ 1
  hXSb : ∀ i, (Sb i).subst (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) =
    rescale w₀ ((TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom))
  emb : Coord h dbar → D.Φ
  hemb : Function.Injective emb
  s₀ : Occ h dbar
  hemb_top : emb (top s₀) = τ
  ev : D.Φ → ℂ_[p]
  hev1 : ∀ x, ev (emb x) = ζy ^ p ^ (x.1 : ℕ)
  hev0 : ∀ i, i ∉ Set.range emb → ev i = 0
  hw_lim : ∀ N, ∃ n₀, ∀ n ≥ n₀, ∀ x, ‖ev x - w₀ x ^ q_lim ^ n‖ ≤ c_lim ^ N
  u₀ : ℂ_[p]
  hu₀ : ‖u₀‖ ≤ 1
  hSb'_eig : Matrix.mulVec (jac Sb') (fun z ↦ Vx z k) = u₀ • (fun z ↦ Vx z k)
  hfree1 : dbar (((s₀.1 : ℕ) + 1) % h) = 0
  hu_lim : ∀ N, ∃ n₀, ∀ n ≥ n₀, ‖ζy ^ p ^ (((s₀.1 : ℕ) + 1) % h) - u₀ ^ q_lim ^ n‖ ≤ c_lim ^ N
  hAdjUnit : ∀ P' Vu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p],
    IsPoincare p
      (C (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
        TM.U.map (New.ιₚ.comp TM.K.val.toRingHom))
      (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) Sp P' Vu →
    ∃ Wu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p], (∀ e, ‖coeff e Wu‖ ≤ 1) ∧
      Wu * P'.subst (Sum.elim (fun x ↦ rename Sum.inl (Sb' x)) fun y ↦ X (Sum.inr y)) =
        P'.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sb y))
  hrow : (s : ℕ) = ((s₀.1 : ℕ) + 1) % h
  t : ℕ → ℂ_[p]
  ht : ∀ r < h, 0 < dbar r →
    ‖t r‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar 1) r : ℚ) : ℝ))
  htlam : ∀ x, ‖actualVarpi D p hcop hp_d (emb x)‖ = ‖lam t (p : ℂ_[p]) x‖
  hXt : ∀ i a, ‖coeff a (rescale (actualVarpi D p hcop hp_d)
    ((TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom)))‖ ≤ 1
  hrad_eq : (ERH.cmFieldWord D.E p).radius p
      ((ERH.cmFieldWord_markEquiv D.E p).symm (P.partner D.towerExp p 1 τ)) =
    (New.CarryWeight.radius p h (rowCost d 1) (((s₀.1 : ℕ) + 1) % h) : ℝ)
  hcol : ∀ i, Vx i k = jac (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) i
    (P.partner D.towerExp p 1 τ)

attribute [instance] UnramifiedTateFirstExitData.fintype_κx UnramifiedTateFirstExitData.decEq_κx
  UnramifiedTateFirstExitData.fintype_κy UnramifiedTateFirstExitData.decEq_κy

/-- The scaled derivative at the partner mark, evaluated from one first-exit record. -/
theorem UnramifiedTateFirstExitData.scaledLogDeriv_at_partner
    {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp} {p : ℕ}
    [hp : Fact p.Prime] [New.PadicPlace p]
    {hcop : p.Coprime (P.q₁ D.towerExp)} {hp_d : p ≠ P.d}
    {τ : D.Φ} (E : UnramifiedTateFirstExitData TM p hcop hp_d τ)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))).det‖ = 1) :
      let j := P.partner D.towerExp p 1 τ
      let S := scaledLogDeriv TM hU0 (actualVarpi D p hcop hp_d) (actualKappa p) j
      (∀ a, ‖coeff a S‖ ≤ 1) ∧
      ‖coeff (Finsupp.single τ p) S‖ = 1 ∧
      ∀ β : D.Φ →₀ ℕ, β.degree ≤ (Finsupp.single τ p).degree →
        β ≠ Finsupp.single τ p → ‖coeff β S‖ < 1 := by
  have hϖ_ex : ∃ ϖ : ℂ_[p], ϖ ^ (p - 1) = -(p : ℂ_[p]) := by
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
    exact IsAlgClosed.exists_pow_nat_eq (-(p : ℂ_[p])) hp1
  obtain ⟨ϖ, hϖ⟩ := hϖ_ex
  have hfree : ∀ n, 1 ≤ n → n ≤ 1 → E.dbar (((E.s₀.1 : ℕ) + n) % E.h) = 0 := by
    intro n hn1 hn2
    have : n = 1 := by omega
    subst this
    exact E.hfree1
  have hc' : ‖(actualKappa p)⁻¹ * actualVarpi D p hcop hp_d (P.partner D.towerExp p 1 τ)‖ =
      (p : ℝ) ^ (-(1 - 1 / ((p : ℝ) - 1)) -
        (New.CarryWeight.radius p E.h (rowCost E.d 1) (((E.s₀.1 : ℕ) + 1) % E.h) : ℝ)) := by
    rw [norm_mul, norm_inv, norm_actualKappa p, norm_actualVarpi D p hcop hp_d,
      ← Real.rpow_neg (Nat.cast_nonneg p), ← Real.rpow_add (Nat.cast_pos.2 hp.out.pos),
      E.hrad_eq, ← sub_eq_add_neg]
  have hres := isLeastDegUnit_logDerivative_of_unramified_eigenbases E.hh New.norm_p_eq_inv hϖ
    (fun _ ↦ Iff.rfl) H hX_int hX_det E.hSp E.hSp0 E.hXp E.hSεx E.hSεx0 E.hSπx E.hSπx0
    E.hεqx E.hπεx E.hpεx E.hpπx E.hζx E.hgenx1 E.hgenx0 E.hhomx E.hVWx E.hWVx E.hεVx E.hπVx
    E.hcardx E.hθx E.hK1x E.hK2x E.hξx E.hξxπ E.hξxε E.hxs E.hξxp E.k E.s E.hk E.hVk E.hgk
    E.hy E.hy0 E.hyS E.hN E.hSεy E.hSεy0 E.hSπy E.hSπy0 E.hεqy E.hπεy E.hpεy E.hpπy E.hζy
    E.hgeny1 E.hgeny0 E.hhomy E.hVWy E.hWVy E.hεVy E.hπVy E.hcardy E.hθy E.hK1y E.hK2y
    E.hyπ E.hyε E.hys E.hSb_int E.hSb0 E.hSb'0 E.hc0 E.hc1 E.q_lim E.hlim_Sb E.hw₀ E.hXSb E.hemb
    E.hev1 E.hev0 E.hw_lim E.hu₀ E.hSb'_eig le_rfl hfree E.hu_lim E.hAdjUnit E.hdual E.hrow
    E.ht E.htlam E.hXt hc' (canonicalLogDeriv_mul_normalized TM hU0)
    (P.partner D.towerExp p 1 τ) E.hcol
  simpa only [E.hemb_top, pow_one, scaledLogDeriv] using hres

/-- **Theta-model first-exit `N j` + `IsLeastDegUnitModMax` directly at `actualVarpi` & `actualKappa`**
from `HasCubicalFrameAt TM p` + `UnramifiedTateFirstExitData` (eliminating `Lg`, `N`, `hLg`, `hN`,
`P`, `Vu`, `hSplin`, `hXε`, `hg`, `Φ`, `Ψ`, `hlinM`, `hm`, `cj`, `c'`!). -/
theorem exists_scaledLogDeriv_isLeastDegUnit_of_unramified_eigenbases
    {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp) {p : ℕ}
    [hp : Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))).det‖ = 1)
    (h_dlog_tate : ∀ τ ∈ D.bPlaces, Nonempty (UnramifiedTateFirstExitData TM p hcop hp_d τ))
    (h_other_int : ∀ j : D.Φ, (∀ τ ∈ D.bPlaces, P.partner D.towerExp p 1 τ ≠ j) →
      ∀ a, ‖coeff a (scaledLogDeriv TM hU0 (actualVarpi D p hcop hp_d) (actualKappa p) j)‖ ≤ 1) :
    ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
      (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
      (∀ j, Lg j * TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) =
        MvPowerSeries.pderiv j (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom))) ∧
      (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
        MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
          MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
            (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
      ∀ τ ∈ D.bPlaces,
        IsLeastDegUnitModMax (N (P.partner D.towerExp p 1 τ)) (Finsupp.single τ p) := by
  have hunit_at : ∀ τ ∈ D.bPlaces,
      let j := P.partner D.towerExp p 1 τ
      let S := scaledLogDeriv TM hU0 (actualVarpi D p hcop hp_d) (actualKappa p) j
      (∀ a, ‖coeff a S‖ ≤ 1) ∧
      ‖coeff (Finsupp.single τ p) S‖ = 1 ∧
      ∀ β : D.Φ →₀ ℕ, β.degree ≤ (Finsupp.single τ p).degree →
        β ≠ Finsupp.single τ p → ‖coeff β S‖ < 1 := by
    intro τ hτ
    obtain ⟨E⟩ := h_dlog_tate τ hτ
    exact E.scaledLogDeriv_at_partner hU0 H hX_int hX_det
  have hint_all : ∀ j : D.Φ,
      ∀ a, ‖coeff a (scaledLogDeriv TM hU0 (actualVarpi D p hcop hp_d) (actualKappa p) j)‖ ≤ 1 := by
    intro j
    by_cases hj : ∃ τ ∈ D.bPlaces, P.partner D.towerExp p 1 τ = j
    · obtain ⟨τ, hτ, rfl⟩ := hj
      exact (hunit_at τ hτ).1
    · push Not at hj
      exact h_other_int j hj
  refine ⟨canonicalLogDeriv TM hU0,
    fun j ↦ toValRingCpSeries (scaledLogDeriv TM hU0 (actualVarpi D p hcop hp_d) (actualKappa p) j) (hint_all j),
    canonicalLogDeriv_mul TM hU0,
    fun j ↦ map_toValRingCpSeries _ (hint_all j),
    fun τ hτ ↦ (isLeastDegUnitModMax_toValRingCpSeries_iff (hint_all _) _).2 (hunit_at τ hτ).2⟩

/-- **End-to-end `DirectLargePrimeData` consuming ALL FIVE Wave D/E Tate modules (`LogDerivativeUnitOfCube`,
`DiagonalisingChart`, `AdjointComparison`, `ExponentialLimit`, `MulSeriesJacobian`):**
discharges `DirectLargePrimeData D TM l p` directly from `HasCubicalFrameAt TM p` + an integral
Cartier character `G` (when no first exit) and `UnramifiedTateFirstExitData` (when first exit)! -/
theorem DirectLargePrimeData.of_cubicalFrame_tate {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ} {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))).det‖ = 1)
    (h_mid_cubical : p ≤ 2 * D.natB → HasCubicalFrameAt TM p)
    (h_noFirstExit_char : p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∉ P.frobExitSet D.towerExp p τ) →
      ∃ (G : MvPowerSeries D.Φ (New.valRingCp p)) (a : D.Φ → ℂ_[p]),
        (∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^
          (-(1 / ((p : ℝ) - 1) -
            (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm τ)))) ∧
        ∀ l₂ : D.Φ →₀ ℕ,
          MvPowerSeries.coeff l₂ (integralCoordPullback TM G) =
            (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]))
    (h_firstExit_tate : p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      (∀ τ ∈ D.bPlaces, Nonempty (UnramifiedTateFirstExitData TM p hcop hp_d τ)) ∧
      (∀ j : D.Φ, (∀ τ ∈ D.bPlaces, P.partner D.towerExp p 1 τ ≠ j) →
        ∀ a, ‖coeff a (scaledLogDeriv TM hU0 (actualVarpi D p hcop hp_d) (actualKappa p) j)‖ ≤ 1)) :
    DirectLargePrimeData D TM l p :=
  DirectLargePrimeData.of_cubicalFrame hcop hp_d hU0 hX_int hX_det h_mid_cubical
    h_noFirstExit_char fun hle h1 ↦
      exists_scaledLogDeriv_isLeastDegUnit_of_unramified_eigenbases TM hcop hp_d hU0
        (h_mid_cubical hle) hX_int hX_det (h_firstExit_tate hle h1).1 (h_firstExit_tate hle h1).2

/-- General-distance (`dd ≥ 1`) unramified Tate integrality package at an arbitrary mark `j : D.Φ`
(supplying `h_other_int` of `exists_scaledLogDeriv_isLeastDegUnit_of_unramified_eigenbases` for
every non-étale cycle with distance `dd ≥ 1` from the last conjugate-prime mark `s₀`!). -/
structure UnramifiedTateIntegralData {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d) (j : D.Φ) where
  h : ℕ
  hh : 0 < h
  dd : ℕ
  hdd : 1 ≤ dd
  d : ℕ → ℕ
  dbar : ℕ → ℕ
  hdual : ∀ r < h, d r + dbar r = 1
  Sp : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1
  hSp0 : ∀ i, constantCoeff (Sp i) = 0
  hXp : ∀ i, (Sp i).subst (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) =
    rescale (fun _ : D.Φ ↦ (p : ℂ_[p])) ((TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom))
  Sεx : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  Sπx : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  hSεx : ∀ i a, ‖coeff a (Sεx i)‖ ≤ 1
  hSεx0 : ∀ i, constantCoeff (Sεx i) = 0
  hSπx : ∀ i a, ‖coeff a (Sπx i)‖ ≤ 1
  hSπx0 : ∀ i, constantCoeff (Sπx i) = 0
  hεqx : Tate.LimitEndomorphism.iter Sεx (p ^ h) = Sεx
  hπεx : ∀ i, (Sπx i).subst Sεx = (Sεx i).subst Sπx
  hpεx : ∀ i, (Sp i).subst Sεx = (Sεx i).subst Sp
  hpπx : ∀ i, (Sp i).subst Sπx = (Sπx i).subst Sp
  ζx : ℂ_[p]
  hζx : IsPrimitiveRoot ζx (p ^ h - 1)
  hgenx : Fin h → MvPowerSeries D.Φ ℂ_[p]
  hgenx1 : ∀ s' a, ‖coeff a (hgenx s')‖ ≤ 1
  hgenx0 : ∀ s', constantCoeff (hgenx s') = 0
  hhomx : ∀ s' : Fin h, (hgenx s').subst Sεx = C (ζx ^ p ^ (s' : ℕ)) * hgenx s'
  κx : Type
  [fintype_κx : Fintype κx]
  [decEq_κx : DecidableEq κx]
  Vx : Matrix D.Φ κx ℂ_[p]
  Wx : Matrix κx D.Φ ℂ_[p]
  hVWx : Vx * Wx = 1
  hWVx : Wx * Vx = 1
  labx : κx → Option (Fin h)
  ϑx : κx → ℂ_[p]
  hεVx : jac Sεx * Vx =
    Vx * Matrix.diagonal (EigenbasisFacts.eig ζx (fun s' : Fin h ↦ p ^ (s' : ℕ)) labx)
  hπVx : jac Sπx * Vx = Vx * Matrix.diagonal ϑx
  hcardx : ∀ s' : Fin h, (Finset.univ.filter fun k' ↦ labx k' = some s').card = d s'
  hθx : ∀ k', labx k' ≠ none → ‖ϑx k'‖ = ‖(p : ℂ_[p])‖
  𝒩x : Set (Matrix D.Φ D.Φ ℂ_[p])
  hK1x : ∀ ℓ : D.Φ → ℂ_[p], (∀ z, ‖ℓ z‖ ≤ 1) → ∃ c : Fin h → ℂ_[p], (∀ s', ‖c s'‖ ≤ 1) ∧
    ∃ (m : ℕ) (n : Fin m → Matrix D.Φ D.Φ ℂ_[p]) (ℓs : Fin m → D.Φ → ℂ_[p]),
      (∀ i', n i' ∈ 𝒩x) ∧ (∀ i' z, ‖ℓs i' z‖ ≤ 1) ∧
      ℓ = ∑ s', c s' • grad (hgenx s') + ∑ i', ℓs i' ᵥ* n i'
  hK2x : ∀ n ∈ 𝒩x, ∀ s' : Fin h, ∃ B : Matrix D.Φ D.Φ ℂ_[p], (∀ i' j', ‖B i' j'‖ ≤ 1) ∧
    n * CyclicBasis.proj (jac Sεx) ζx (p ^ h) (p ^ (s' : ℕ)) =
      B * CyclicBasis.proj (jac Sεx) ζx (p ^ h) (p ^ (s' : ℕ)) * jac Sπx
  ξx : D.Φ → ℂ_[p]
  hξx : ∀ z, ‖ξx z‖ < 1
  hξxπ : ∀ i, eval ξx (Sπx i) = 0
  hξxε : ∀ i, eval ξx (Tate.LimitEndomorphism.iter Sεx (p ^ h - 1) i) = ξx i
  hxs : ∀ s' : Fin h, 0 < d s' → ‖eval ξx (hgenx s')‖ =
    (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d 1) (s' : ℕ) : ℚ) : ℝ))
  hξxp : ∀ i, eval ξx (Sp i) = 0
  k : κx
  s : Fin h
  hk : labx k = some s
  hVk : ∀ z, ‖Vx z k‖ ≤ 1
  hgk : ‖∑ z, coeff (Finsupp.single z 1) (hgenx s) * Vx z k‖ = 1
  y : ℕ → D.Φ → ℂ_[p]
  hy : ∀ m z, ‖y m z‖ < 1
  hy0 : y 0 = 0
  hyS : ∀ m i, eval (y (m + 1)) (Sp i) = y m i
  hN : ∀ P' Vu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p],
    IsPoincare p
      (C (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
        TM.U.map (New.ιₚ.comp TM.K.val.toRingHom))
      (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) Sp P' Vu →
    eval (Sum.elim ξx (y 1)) Vu ≠ eval (Sum.elim (y 1) ξx) Vu
  Sεy : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  Sπy : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  hSεy : ∀ i a, ‖coeff a (Sεy i)‖ ≤ 1
  hSεy0 : ∀ i, constantCoeff (Sεy i) = 0
  hSπy : ∀ i a, ‖coeff a (Sπy i)‖ ≤ 1
  hSπy0 : ∀ i, constantCoeff (Sπy i) = 0
  hεqy : Tate.LimitEndomorphism.iter Sεy (p ^ h) = Sεy
  hπεy : ∀ i, (Sπy i).subst Sεy = (Sεy i).subst Sπy
  hpεy : ∀ i, (Sp i).subst Sεy = (Sεy i).subst Sp
  hpπy : ∀ i, (Sp i).subst Sπy = (Sπy i).subst Sp
  ζy : ℂ_[p]
  hζy : IsPrimitiveRoot ζy (p ^ h - 1)
  hgeny : Fin h → MvPowerSeries D.Φ ℂ_[p]
  hgeny1 : ∀ s' a, ‖coeff a (hgeny s')‖ ≤ 1
  hgeny0 : ∀ s', constantCoeff (hgeny s') = 0
  hhomy : ∀ s' : Fin h, (hgeny s').subst Sεy = C (ζy ^ p ^ (s' : ℕ)) * hgeny s'
  κy : Type
  [fintype_κy : Fintype κy]
  [decEq_κy : DecidableEq κy]
  Vy : Matrix D.Φ κy ℂ_[p]
  Wy : Matrix κy D.Φ ℂ_[p]
  hVWy : Vy * Wy = 1
  hWVy : Wy * Vy = 1
  laby : κy → Option (Fin h)
  ϑy : κy → ℂ_[p]
  hεVy : jac Sεy * Vy =
    Vy * Matrix.diagonal (EigenbasisFacts.eig ζy (fun s' : Fin h ↦ p ^ (s' : ℕ)) laby)
  hπVy : jac Sπy * Vy = Vy * Matrix.diagonal ϑy
  hcardy : ∀ s' : Fin h, (Finset.univ.filter fun k' ↦ laby k' = some s').card = dbar s'
  hθy : ∀ k', laby k' ≠ none → ‖ϑy k'‖ = ‖(p : ℂ_[p])‖
  𝒩y : Set (Matrix D.Φ D.Φ ℂ_[p])
  hK1y : ∀ ℓ : D.Φ → ℂ_[p], (∀ z, ‖ℓ z‖ ≤ 1) → ∃ c : Fin h → ℂ_[p], (∀ s', ‖c s'‖ ≤ 1) ∧
    ∃ (m : ℕ) (n : Fin m → Matrix D.Φ D.Φ ℂ_[p]) (ℓs : Fin m → D.Φ → ℂ_[p]),
      (∀ i', n i' ∈ 𝒩y) ∧ (∀ i' z, ‖ℓs i' z‖ ≤ 1) ∧
      ℓ = ∑ s', c s' • grad (hgeny s') + ∑ i', ℓs i' ᵥ* n i'
  hK2y : ∀ n ∈ 𝒩y, ∀ s' : Fin h, ∃ B : Matrix D.Φ D.Φ ℂ_[p], (∀ i' j', ‖B i' j'‖ ≤ 1) ∧
    n * CyclicBasis.proj (jac Sεy) ζy (p ^ h) (p ^ (s' : ℕ)) =
      B * CyclicBasis.proj (jac Sεy) ζy (p ^ h) (p ^ (s' : ℕ)) * jac Sπy
  hyπ : ∀ i, eval (y 1) (Sπy i) = 0
  hyε : ∀ i, eval (y 1) (Tate.LimitEndomorphism.iter Sεy (p ^ h - 1) i) = y 1 i
  hys : ∀ s' : Fin h, 0 < dbar s' → ‖eval (y 1) (hgeny s')‖ =
    (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar 1) (s' : ℕ) : ℚ) : ℝ))
  Sb : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  Sb' : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  hSb_int : ∀ i a, ‖coeff a (Sb i)‖ ≤ 1
  hSb0 : ∀ i, constantCoeff (Sb i) = 0
  hSb'0 : ∀ i, constantCoeff (Sb' i) = 0
  c_lim : ℝ
  hc0 : 0 ≤ c_lim
  hc1 : c_lim < 1
  q_lim : ℕ
  hlim_Sb : ∀ N m, ∃ n₀, ∀ n ≥ n₀, ∀ i,
    Tate.LimitEndomorphism.CongrBelow (c_lim ^ N) m (Sεy i)
      (Tate.LimitEndomorphism.iter Sb (q_lim ^ n) i)
  w₀ : D.Φ → ℂ_[p]
  hw₀ : ∀ x, ‖w₀ x‖ ≤ 1
  hXSb : ∀ i, (Sb i).subst (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) =
    rescale w₀ ((TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom))
  emb : Coord h dbar → D.Φ
  hemb : Function.Injective emb
  s₀ : Occ h dbar
  ev : D.Φ → ℂ_[p]
  hev1 : ∀ x, ev (emb x) = ζy ^ p ^ (x.1 : ℕ)
  hev0 : ∀ i, i ∉ Set.range emb → ev i = 0
  hw_lim : ∀ N, ∃ n₀, ∀ n ≥ n₀, ∀ x, ‖ev x - w₀ x ^ q_lim ^ n‖ ≤ c_lim ^ N
  u₀ : ℂ_[p]
  hu₀ : ‖u₀‖ ≤ 1
  hSb'_eig : Matrix.mulVec (jac Sb') (fun z ↦ Vx z k) = u₀ • (fun z ↦ Vx z k)
  hfree : ∀ n, 1 ≤ n → n ≤ dd → dbar (((s₀.1 : ℕ) + n) % h) = 0
  hu_lim : ∀ N, ∃ n₀, ∀ n ≥ n₀, ‖ζy ^ p ^ (((s₀.1 : ℕ) + dd) % h) - u₀ ^ q_lim ^ n‖ ≤ c_lim ^ N
  hAdjUnit : ∀ P' Vu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p],
    IsPoincare p
      (C (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
        TM.U.map (New.ιₚ.comp TM.K.val.toRingHom))
      (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) Sp P' Vu →
    ∃ Wu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p], (∀ e, ‖coeff e Wu‖ ≤ 1) ∧
      Wu * P'.subst (Sum.elim (fun x ↦ rename Sum.inl (Sb' x)) fun y ↦ X (Sum.inr y)) =
        P'.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sb y))
  hrow : (s : ℕ) = ((s₀.1 : ℕ) + dd) % h
  t : ℕ → ℂ_[p]
  ht : ∀ r < h, 0 < dbar r →
    ‖t r‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar 1) r : ℚ) : ℝ))
  htlam : ∀ x, ‖actualVarpi D p hcop hp_d (emb x)‖ = ‖lam t (p : ℂ_[p]) x‖
  hXt : ∀ i a, ‖coeff a (rescale (actualVarpi D p hcop hp_d)
    ((TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom)))‖ ≤ 1
  hrad_eq : (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm j) =
    (New.CarryWeight.radius p h (rowCost d 1) (((s₀.1 : ℕ) + dd) % h) : ℝ)
  hcol : ∀ i, Vx i k = jac (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) i j

attribute [instance] UnramifiedTateIntegralData.fintype_κx UnramifiedTateIntegralData.decEq_κx
  UnramifiedTateIntegralData.fintype_κy UnramifiedTateIntegralData.decEq_κy

/-- General-distance (`dd ≥ 1`) integrality at `j` from `UnramifiedTateIntegralData` (supplying
`h_other_int` for every non-étale cycle!). -/
theorem UnramifiedTateIntegralData.norm_coeff_scaledLogDeriv_le_one
    {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp} {p : ℕ} [hp : Fact p.Prime]
    [New.PadicPlace p] {hcop : p.Coprime (P.q₁ D.towerExp)} {hp_d : p ≠ P.d} {j : D.Φ}
    (E : UnramifiedTateIntegralData TM p hcop hp_d j)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))).det‖ = 1)
    (a : D.Φ →₀ ℕ) :
    ‖MvPowerSeries.coeff a (scaledLogDeriv TM hU0 (actualVarpi D p hcop hp_d) (actualKappa p) j)‖ ≤ 1 := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  obtain ⟨ϖ, hϖ⟩ := IsAlgClosed.exists_pow_nat_eq (-(p : ℂ_[p])) hp1
  have hc' : ‖(actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j‖ =
      (p : ℝ) ^ (-(1 - 1 / ((p : ℝ) - 1)) -
        (New.CarryWeight.radius p E.h (rowCost E.d 1) (((E.s₀.1 : ℕ) + E.dd) % E.h) : ℝ)) := by
    rw [norm_mul, norm_inv, norm_actualKappa p, norm_actualVarpi D p hcop hp_d,
      ← Real.rpow_neg (Nat.cast_nonneg p), ← Real.rpow_add (Nat.cast_pos.2 hp.out.pos),
      E.hrad_eq, ← sub_eq_add_neg]
  exact (isLeastDegUnit_logDerivative_of_unramified_eigenbases E.hh New.norm_p_eq_inv hϖ
    (fun _ ↦ Iff.rfl) H hX_int hX_det E.hSp E.hSp0 E.hXp E.hSεx E.hSεx0 E.hSπx E.hSπx0
    E.hεqx E.hπεx E.hpεx E.hpπx E.hζx E.hgenx1 E.hgenx0 E.hhomx E.hVWx E.hWVx E.hεVx E.hπVx
    E.hcardx E.hθx E.hK1x E.hK2x E.hξx E.hξxπ E.hξxε E.hxs E.hξxp E.k E.s E.hk E.hVk E.hgk
    E.hy E.hy0 E.hyS E.hN E.hSεy E.hSεy0 E.hSπy E.hSπy0 E.hεqy E.hπεy E.hpεy E.hpπy E.hζy
    E.hgeny1 E.hgeny0 E.hhomy E.hVWy E.hWVy E.hεVy E.hπVy E.hcardy E.hθy E.hK1y E.hK2y
    E.hyπ E.hyε E.hys E.hSb_int E.hSb0 E.hSb'0 E.hc0 E.hc1 E.q_lim E.hlim_Sb E.hw₀ E.hXSb E.hemb
    E.hev1 E.hev0 E.hw_lim E.hu₀ E.hSb'_eig E.hdd E.hfree E.hu_lim E.hAdjUnit E.hdual E.hrow
    E.ht E.htlam E.hXt hc' (canonicalLogDeriv_mul_normalized TM hU0) j E.hcol).1 a

end TateLogDerivativeAssembly

/-! ### 8. Live caller of `MarkedFormalDivisionTower` for Tate's division-tower input `(T)` -/

section MarkedDivisionTowerTateBridge

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space
  New.Raynaud New.Raynaud.CartierTorsionTower ERH.VacuumDescent.CubicalFibreModel

attribute [local instance] geometricChartAlgebra

/-- **Direct Tate division-tower producer on any `IntegralCMStage` (`MarkedFormalDivisionTower`):**
for every prime `p`, every CM mark `τ : InfinitePlace (P.E s)`, and every étale + formal scalar
chart `(U, z, Y, hY)` on `A_p`, extracts the convergent division tower `y : ℕ → ι → ℂ_[p]`
satisfying ALL THREE clauses of Tate's block `(T)` (`‖y m i‖ < 1`, `y 0 = 0`,
`Tate.Evaluation.eval (y (m + 1)) (Sp i) = y m i`) together with a primitive `p`-th root Cartier
value `Tate.Evaluation.eval (y 1) (F.map _) = ιₚ ζ`! -/
theorem IntegralCMStage.exists_tateDivisionTower_at_mark
    {s : ℕ} {L : IntermediateField ℚ ℂ} [NumberField L]
    (G : IntegralCMStage P s L) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (τ : InfinitePlace (P.E s)) :
    letI := G.action
    let R := embValRing (p := p)
    let A := (Over.pullback (integralBase L.val.toRingHom p)).obj G.principal.group
    ∀ (ι : Type) [Fintype ι] (U : A.left.Opens) (z : ι → Γ(A.left, U)),
      IsEtaleChart A.hom U z →
      ∀ (Y : specOver R (MvPowerSeries ι R) ⟶ A)
        (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
        let Sp := fun i ↦ ((formalOrderPullback hY (valRingCp p) (p : 𝓞 (P.E s)))
          (MvPowerSeries.X i)).map (valRingCp p).subtype
        ∃ (F : MvPowerSeries ι (valRingCp p)) (ζ : ℂ) (y : ℕ → ι → ℂ_[p]),
          IsPrimitiveRoot ζ p ∧
          Tate.Evaluation.eval (y 1) (F.map (valRingCp p).subtype) = ιₚ ζ ∧
          (∀ m i, ‖y m i‖ < 1) ∧ y 0 = 0 ∧
          ∀ m i, Tate.Evaluation.eval (y (m + 1)) (Sp i) = y m i := by
  let := G.action
  obtain ⟨B, j, grp, act, Ψ, T, t, f, -, -, -, hprim, hcov⟩ := G.divisionTowerAtMark p τ
  dsimp only
  intro ι _ U z et Y hY
  obtain ⟨g, first, F, v, -, -, -, hval, hsmall, hv0, -, hlaw⟩ := hcov ι U z et Y hY
  exact ⟨F, f (t (T.character 1)), v, hprim, hval, hsmall, hv0, hlaw⟩

end MarkedDivisionTowerTateBridge

/-! ### 9. `FirstExitRows` occupation/radius dictionary (`hrad_eq`), `StageTorsionPairing`, & `LeastDegUnitOfNorms` -/

section FirstExitRowsAndPairingBridge

open CategoryTheory NumberField New Tate.CarryWeightMinimum
open ERH.VacuumDescent.CubicalFibreModel (reducedCMEmbedding)
open scoped Classical

/-- At an unramified prime `p ∤ P.q₁ s`, `p ∤ discr k`, `p ≠ P.d`, the number of CM embeddings
reducing to `(reducedCMEmbedding p (Φ τ)) ^ (p ^ n)` equals `if n ∉ P.frobExitSet s p τ then 1 else 0`
(combining `ERH.row_occupied_iff_not_mem_frobExitSet` with `ERH.eq_of_reducedCMEmbedding_eq`). -/
theorem card_reducedCMEmbedding_eq_dbar {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr kBase) (hp_d : p ≠ P.d)
    (τ : P.Φ s) (n : ℕ) :
    (Finset.univ.filter fun l : P.Φ s ↦ ∀ a : 𝓞 (P.E s),
      reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p (Φ τ) a ^ p ^ n).card =
      if n ∉ P.frobExitSet s p τ then 1 else 0 := by
  by_cases hn : n ∉ P.frobExitSet s p τ
  · rw [ite_eq_left hn]
    obtain ⟨l₀, hl₀⟩ := (ERH.row_occupied_iff_not_mem_frobExitSet P hp_q1 hp_discr hp_d τ n).2 hn
    refine Finset.card_eq_one.2 ⟨l₀, Finset.ext fun l ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hl ↦ ?_, fun h ↦ h ▸ hl₀⟩
    have hΦ : Φ l = Φ l₀ := ERH.eq_of_reducedCMEmbedding_eq P hp_q1 hp_discr hp_d
      fun a ↦ (hl a).trans (hl₀ a).symm
    have hmk := congrArg InfinitePlace.mk hΦ
    rwa [PlaceEmbedding.mk_Φ, PlaceEmbedding.mk_Φ] at hmk
  · rw [ite_eq_right hn]
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun l _ hl ↦ ?_)
    exact hn ((ERH.row_occupied_iff_not_mem_frobExitSet P hp_q1 hp_discr hp_d τ n).1 ⟨l, hl⟩)

/-- At an unramified prime `p ∤ P.q₁ s`, `p ∤ discr k`, `p ≠ P.d` and an exit `e ∈ P.frobExitSet s p τ`,
the number of CM embeddings reducing to `(reducedCMEmbedding p (Φ (P.partner s p e τ))) ^ (p ^ n)`
equals `if e + n ∈ P.frobExitSet s p τ then 1 else 0`
(combining `ERH.row_partner_occupied_iff_mem_frobExitSet` with `ERH.eq_of_reducedCMEmbedding_eq`). -/
theorem card_reducedCMEmbedding_partner_eq_d {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr kBase) (hp_d : p ≠ P.d)
    (τ : P.Φ s) {e : ℕ} (he : e ∈ P.frobExitSet s p τ) (n : ℕ) :
    (Finset.univ.filter fun l : P.Φ s ↦ ∀ a : 𝓞 (P.E s),
      reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p (Φ (P.partner s p e τ)) a ^ p ^ n).card =
      if e + n ∈ P.frobExitSet s p τ then 1 else 0 := by
  by_cases hn : e + n ∈ P.frobExitSet s p τ
  · rw [ite_eq_left hn]
    obtain ⟨l₀, hl₀⟩ :=
      (ERH.row_partner_occupied_iff_mem_frobExitSet P hp_q1 hp_discr hp_d τ he n).2 hn
    refine Finset.card_eq_one.2 ⟨l₀, Finset.ext fun l ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hl ↦ ?_, fun h ↦ h ▸ hl₀⟩
    have hΦ : Φ l = Φ l₀ := ERH.eq_of_reducedCMEmbedding_eq P hp_q1 hp_discr hp_d
      fun a ↦ (hl a).trans (hl₀ a).symm
    have hmk := congrArg InfinitePlace.mk hΦ
    rwa [PlaceEmbedding.mk_Φ, PlaceEmbedding.mk_Φ] at hmk
  · rw [ite_eq_right hn]
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun l _ hl ↦ ?_)
    exact hn ((ERH.row_partner_occupied_iff_mem_frobExitSet P hp_q1 hp_discr hp_d τ he n).1 ⟨l, hl⟩)

private lemma word_radius_eq_carryWeight {E : Type} [Field E] [CMType E] {p h : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (hh : 0 < h)
    (σ : E →+* ℂ) (hper : (ERH.cmFieldWord E p).g^[h] σ = σ)
    (b : ℕ → ℚ) (hb : ∀ n, b (n % h) = if (ERH.cmFieldWord E p).mark ((ERH.cmFieldWord E p).g^[n] σ) then 1 else 0)
    (i : ℕ) :
    (∑' j : ℕ, if 0 < j ∧ (ERH.cmFieldWord E p).mark ((ERH.cmFieldWord E p).g^[j] ((ERH.cmFieldWord E p).g^[i] σ))
      then ((p : ℝ)⁻¹) ^ j else 0) =
      (New.CarryWeight.radius p h b i : ℝ) := by
  let W := ERH.cmFieldWord E p
  let rad : (E →+* ℂ) → ℝ := fun τ₀ ↦
    ∑' j : ℕ, if 0 < j ∧ W.mark (W.g^[j] τ₀) then ((p : ℝ)⁻¹) ^ j else 0
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hgeom : Summable fun j : ℕ ↦ ((p : ℝ)⁻¹) ^ j :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  have hsumm : ∀ τ₀, Summable fun j : ℕ ↦ if 0 < j ∧ W.mark (W.g^[j] τ₀) then ((p : ℝ)⁻¹) ^ j else 0 :=
    fun τ₀ ↦ hgeom.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
      (fun j ↦ by split_ifs; exact le_rfl; positivity)
  have hstep : ∀ τ₀ : E →+* ℂ,
      (p : ℝ) * rad τ₀ = rad (W.g τ₀) + (if W.mark (W.g τ₀) then 1 else 0) := by
    intro τ₀
    have hsplit : rad τ₀ =
        (if W.mark (W.g τ₀) then (p : ℝ)⁻¹ else 0) + (p : ℝ)⁻¹ * rad (W.g τ₀) := by
      unfold rad
      rw [(hsumm τ₀).tsum_eq_zero_add]
      simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_add]
      have hsucc : Summable fun b : ℕ ↦
          if 0 < b + 1 ∧ W.mark (W.g^[b + 1] τ₀) then ((p : ℝ)⁻¹) ^ (b + 1) else 0 :=
        (hsumm τ₀).comp_injective Nat.succ_injective
      rw [hsucc.tsum_eq_zero_add]
      simp only [Nat.succ_pos', true_and, zero_add, Function.iterate_one, pow_one]
      congr 1
      have hshift : (∑' j : ℕ, if 0 < j ∧ W.mark (W.g^[j] (W.g τ₀)) then ((p : ℝ)⁻¹) ^ j else 0) =
          ∑' j : ℕ, if W.mark (W.g^[j + 1] (W.g τ₀)) then ((p : ℝ)⁻¹) ^ (j + 1) else 0 := by
        rw [(hsumm (W.g τ₀)).tsum_eq_zero_add]
        simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_add]
        refine tsum_congr fun j ↦ ?_
        simp only [Nat.succ_pos', true_and]
      rw [hshift, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      have hiter : W.g^[j + 2] τ₀ = W.g^[j + 1] (W.g τ₀) := by
        rw [show j + 2 = (j + 1) + 1 by omega, Function.iterate_succ_apply]
      rw [hiter]
      by_cases hm : W.mark (W.g^[j + 1] (W.g τ₀))
      · rw [ite_eq_left hm, ite_eq_left hm, pow_succ']
      · rw [ite_eq_right hm, ite_eq_right hm, mul_zero]
    rw [hsplit, mul_add]
    have h1 : (p : ℝ) * (if W.mark (W.g τ₀) then (p : ℝ)⁻¹ else 0) =
        if W.mark (W.g τ₀) then 1 else 0 := by
      by_cases hm : W.mark (W.g τ₀)
      · rw [ite_eq_left hm, ite_eq_left hm, mul_inv_cancel₀ hp_pos.ne']
      · rw [ite_eq_right hm, ite_eq_right hm, mul_zero]
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul, add_comm]
  have hpow : ∀ (m : ℕ) (τ₀ : E →+* ℂ),
      (p : ℝ) ^ m * rad τ₀ =
        rad (W.g^[m] τ₀) +
          ∑ a ∈ Finset.range m, (p : ℝ) ^ (m - 1 - a) * (if W.mark (W.g^[a + 1] τ₀) then 1 else 0) := by
    intro m
    induction m with
    | zero => intro τ₀; simp
    | succ m ih =>
      intro τ₀
      calc (p : ℝ) ^ (m + 1) * rad τ₀
          = (p : ℝ) ^ m * ((p : ℝ) * rad τ₀) := by rw [pow_succ]; ring
        _ = (p : ℝ) ^ m * rad (W.g τ₀) + (p : ℝ) ^ m * (if W.mark (W.g τ₀) then 1 else 0) := by
            rw [hstep τ₀, mul_add]
        _ = rad (W.g^[m] (W.g τ₀)) +
              (∑ a ∈ Finset.range m, (p : ℝ) ^ (m - 1 - a) * (if W.mark (W.g^[a + 1] (W.g τ₀)) then 1 else 0)) +
              (p : ℝ) ^ m * (if W.mark (W.g τ₀) then 1 else 0) := by rw [ih (W.g τ₀)]
        _ = rad (W.g^[m + 1] τ₀) +
              ∑ a ∈ Finset.range (m + 1),
                (p : ℝ) ^ (m + 1 - 1 - a) * (if W.mark (W.g^[a + 1] τ₀) then 1 else 0) := by
            rw [← Function.iterate_succ_apply, Finset.sum_range_succ', add_assoc]
            congr 1
            refine congrArg₂ (· + ·) ?_ (by simp)
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            have ha' : a < m := Finset.mem_range.1 ha
            have he1 : m + 1 - 1 - (a + 1) = m - 1 - a := by omega
            rw [he1, ← Function.iterate_succ_apply]
  have hper_i : W.g^[h] (W.g^[i] σ) = W.g^[i] σ := by
    rw [← Function.iterate_add_apply, add_comm h i, Function.iterate_add_apply, hper]
  have hmul := hpow h (W.g^[i] σ)
  rw [hper_i] at hmul
  have hsub : ((p : ℝ) ^ h - 1) * rad (W.g^[i] σ) =
      ∑ a ∈ Finset.range h, (p : ℝ) ^ (h - 1 - a) * (b ((i + a + 1) % h) : ℝ) := by
    have hsum_eq :
        ∑ a ∈ Finset.range h, (p : ℝ) ^ (h - 1 - a) * (if W.mark (W.g^[a + 1] (W.g^[i] σ)) then 1 else 0) =
        ∑ a ∈ Finset.range h, (p : ℝ) ^ (h - 1 - a) * (b ((i + a + 1) % h) : ℝ) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hb (i + a + 1), ← Function.iterate_add_apply, add_comm (a + 1) i, add_assoc]
      congr 1
      split_ifs <;> simp
    linarith
  have hden_ne : (p : ℝ) ^ h - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) ^ h := one_lt_pow₀ hp1 hh.ne'
    linarith
  change rad (W.g^[i] σ) = (New.CarryWeight.radius p h b i : ℝ)
  unfold New.CarryWeight.radius
  push_cast
  exact (eq_div_iff hden_ne).2 (by linarith)

/-- **Exact `FirstExitRows` radius dictionary for `τ` and `P.partner s p e τ` (`hrad_eq`!):**
for any unramified prime `p ∤ P.q₁ s`, `p ∤ discr k`, `p ≠ P.d`, any `τ : P.Φ s`, and any positive
Frobenius period `h > 0` of `Φ τ` (`(cmFieldWord (P.E s) p).g^[h] (Φ τ) = Φ τ`), putting
`dbar n := if n ∉ P.frobExitSet s p τ then 1 else 0` and `d n := 1 - dbar n`:
1. `(cmFieldWord (P.E s) p).radius p ((cmFieldWord_markEquiv (P.E s) p).symm τ) = CarryWeight.radius p h (rowCost dbar 1) 0`
2. for every exit `e ∈ P.frobExitSet s p τ`,
   `(cmFieldWord (P.E s) p).radius p ((cmFieldWord_markEquiv (P.E s) p).symm (P.partner s p e τ)) = CarryWeight.radius p h (rowCost d 1) (e % h)`! -/
theorem cmFieldWord_radius_eq_carryWeight_rowCost {s p h : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hh : 0 < h) (hp_q1 : ¬p ∣ P.q₁ s) (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr kBase)
    (hp_d : p ≠ P.d) (τ : P.Φ s)
    (hper : (ERH.cmFieldWord (P.E s) p).g^[h] (Φ τ) = Φ τ) :
    let dbar : ℕ → ℕ := fun n ↦ if n ∉ P.frobExitSet s p τ then 1 else 0
    let d : ℕ → ℕ := fun n ↦ 1 - dbar n
    (ERH.cmFieldWord (P.E s) p).radius p ((ERH.cmFieldWord_markEquiv (P.E s) p).symm τ) =
      (New.CarryWeight.radius p h (rowCost dbar 1) 0 : ℝ) ∧
    ∀ e ∈ P.frobExitSet s p τ,
      (ERH.cmFieldWord (P.E s) p).radius p
          ((ERH.cmFieldWord_markEquiv (P.E s) p).symm (P.partner s p e τ)) =
        (New.CarryWeight.radius p h (rowCost d 1) (e % h) : ℝ) := by
  let W := ERH.cmFieldWord (P.E s) p
  let dbar : ℕ → ℕ := fun n ↦ if n ∉ P.frobExitSet s p τ then 1 else 0
  let d : ℕ → ℕ := fun n ↦ 1 - dbar n
  have hmod_iter : ∀ n : ℕ, W.g^[n % h] (Φ τ) = W.g^[n] (Φ τ) := by
    intro n
    have hdiv : n = h * (n / h) + n % h := (Nat.div_add_mod n h).symm
    have hmul_iter : ∀ q : ℕ, W.g^[h * q] (Φ τ) = Φ τ := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
    conv_rhs => rw [hdiv, add_comm, Function.iterate_add_apply, hmul_iter]
  have hmark_iff : ∀ n : ℕ, W.mark (W.g^[n] (Φ τ)) ↔ n ∉ P.frobExitSet s p τ := by
    intro n
    rw [← ERH.cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d τ]
    change W.mark (W.g^[n] (Φ τ)) ↔ ¬(0 < n ∧ ¬W.mark (W.g^[n] (Φ τ)))
    constructor
    · intro hm ⟨_, hnm⟩; exact hnm hm
    · intro h
      by_contra hnm
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact hnm ((ERH.cmFieldWord_markEquiv (P.E s) p).symm τ).2
      · exact h ⟨hpos, hnm⟩
  have hb_dbar : ∀ n : ℕ,
      rowCost dbar 1 (n % h) = if W.mark (W.g^[n] (Φ τ)) then 1 else 0 := by
    intro n
    simp only [rowCost, dbar, Nat.cast_one, div_one, ← hmark_iff (n % h), hmod_iter n]
    split_ifs <;> simp
  refine ⟨?_, fun e he ↦ ?_⟩
  · have h0 := word_radius_eq_carryWeight hh (Φ τ) hper (rowCost dbar 1) hb_dbar 0
    simp only [Function.iterate_zero, id_eq] at h0
    exact h0
  · have hper_c : W.g^[h] (W.c (Φ τ)) = W.c (Φ τ) := by
      rw [(W.comm.iterate_right h (Φ τ)).symm, hper]
    have hpartner_val : Φ (P.partner s p e τ) = W.g^[e] (W.c (Φ τ)) := by
      have he' : e ∈ W.exitTimes ((ERH.cmFieldWord_markEquiv (P.E s) p).symm τ) := by
        rw [ERH.cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d τ]; exact he
      rw [← ERH.cmFieldWord_partner_eq_partner_of_mem_frobExitSet P hp_d τ he]
      have h1 := ((W.partner e _).2).symm.trans (W.partner_val_of_mem_exitTimes he')
      exact h1.trans (W.comm.iterate_right e (Φ τ))
    have hb_d : ∀ n : ℕ,
        rowCost d 1 (n % h) = if W.mark (W.g^[n] (W.c (Φ τ))) then 1 else 0 := by
      intro n
      have hmc : W.mark (W.g^[n] (W.c (Φ τ))) ↔ ¬W.mark (W.g^[n] (Φ τ)) := by
        rw [(W.comm.iterate_right n (Φ τ)).symm, W.cm]
      simp only [rowCost, d, dbar, Nat.cast_one, div_one, hmc, ← hmark_iff (n % h), hmod_iter n]
      split_ifs <;> simp
    have hrad := word_radius_eq_carryWeight hh (W.c (Φ τ)) hper_c (rowCost d 1) hb_d e
    rw [← hpartner_val] at hrad
    change (∑' j : ℕ, if 0 < j ∧ W.mark (W.g^[j] (Φ (P.partner s p e τ))) then ((p : ℝ)⁻¹) ^ j else 0) = _
    rw [New.CarryWeight.radius_mod]
    exact hrad

/-- **Live proof-term caller of `StageTorsionPairing.exists_kernel_point_eval_ne_swap`:**
from ONE matched point of `C : SignedCharts σ M E` and a `p`-torsion vector `v` read at `ξv`,
produces the conjugate kernel point `w` read at `ξw` discharging Tate's pairing non-triviality
`Vu(ξw, ξv) ≠ Vu(ξv, ξw)` (`hN` of `UnramifiedTateFirstExitData`)! -/
theorem SignedCharts.exists_kernel_point_hN_of_singlePoint
    {X : Type} [Fintype X] [DecidableEq X] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {K E : Type} [Field K] [Field E] [CMType E] [WeilData E] {σ : K →+* ℂ}
    {M : ERH.VacuumDescent.CubicalFibreModel (AlgebraicGeometry.Spec (CommRingCat.of (𝓞 K)))}
    (C : ERH.VacuumDescent.CubicalFibreModel.SignedCharts σ M E)
    (hol : ∀ z : Fin 3 → (InfinitePlace E × Unit → ℂ), HolomorphicAt (fun w ↦ (C.lift₃ w).left) z)
    (par : M.line.picClass.ParallelogramLaw)
    (Z : X → MvPowerSeries X ℂ_[p]) (hZ : ∀ i, constantCoeff (Z i) = 0)
    (i : M.chart) (hi : New.LandsIn (C.point 0) (M.line.opens i))
    (A : (X → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ))
    (u : (MvPowerSeries X ℂ)ˣ)
    (hu : ∀ v, New.MarkedFrame.alongLine v u.val =
      New.taylorAtZero (fun c : ℂ ↦ C.basis (c • A v) i / C.basis 0 i))
    (q : AlgebraicGeometry.Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ M.X)
    (hq : New.MarkedFrame.IsTaylorPoint (fun w ↦ C.point (A w)) q)
    (β : AlgebraicGeometry.Spec (CommRingCat.of (valRingCp p)) ⟶
      AlgebraicGeometry.Spec (CommRingCat.of (𝓞 K)))
    (hβ : New.specMap (valRingCp p).subtype ≫ β = New.specMap ιₚ ≫
      ERH.VacuumDescent.CubicalFibreModel.complexBase σ)
    (t : CategoryTheory.Over.mk (New.specMap (MvPowerSeries.C (σ := X)) ≫ β) ⟶ M.group)
    (hzero : New.specMap (constantCoeff (σ := X)) ≫ t.left =
      (0 : CategoryTheory.Over.mk β ⟶ M.group).left)
    (hopen : New.LandsIn (0 : CategoryTheory.Over.mk β ⟶ M.group).left (M.line.opens i))
    (hmatch : New.specMap ((MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero hZ)).toRingHom.comp
      (MvPowerSeries.map ιₚ)) ≫ q = New.specMap New.seriesToCp ≫ t.left)
    {Xe Sp : X → MvPowerSeries X ℂ_[p]} {P' Vu : MvPowerSeries (X ⊕ X) ℂ_[p]}
    (hIs : Tate.LogDerivativeUnitOfCube.IsPoincare p (MvPowerSeries.map ιₚ u.val) Xe Sp P' Vu)
    (hXe0 : ∀ τ, constantCoeff (Xe τ) = 0)
    (hinv : ∃ y : X → MvPowerSeries X ℂ_[p], (∀ τ, constantCoeff (y τ) = 0) ∧
      (∀ τ, (Xe τ).subst y = MvPowerSeries.X τ) ∧ ∀ τ, (y τ).subst Xe = MvPowerSeries.X τ)
    (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hXp : ∀ i, (Sp i).subst Xe = rescale (fun _ : X ↦ (p : ℂ_[p])) (Xe i))
    (hZX : ∀ i, (Z i).subst Xe = MvPowerSeries.X i)
    (v : InfinitePlace E × Unit → ℂ) (hv : p • v ∈ New.realLattice E Unit)
    (hv' : v ∉ New.realLattice E Unit)
    (ξv : X → valRingCp p) (hξv : ∀ x, ‖(ξv x : ℂ_[p])‖ < 1)
    (hfv : New.specMap ιₚ ≫ C.point v =
      New.specMap ((valRingCp p).subtype.comp (New.MarkedFrame.evalInt ξv hξv)) ≫ t.left)
    (π e : 𝓞 E) (he : New.Space.cmActionFock E Unit (star e - 1) v ∈ New.realLattice E Unit)
    (hπ : ∃ c : 𝓞 E, π * e = (p : 𝓞 E) * c)
    (hker : ∀ w : InfinitePlace E × Unit → ℂ, p • w ∈ New.realLattice E Unit →
      New.Space.cmActionFock E Unit π w ∈ New.realLattice E Unit →
      ∃ (ξ : X → valRingCp p) (hξ : ∀ x, ‖(ξ x : ℂ_[p])‖ < 1),
        New.specMap ιₚ ≫ C.point w =
          New.specMap ((valRingCp p).subtype.comp (New.MarkedFrame.evalInt ξ hξ)) ≫ t.left) :
    ∃ (w : InfinitePlace E × Unit → ℂ) (ξw : X → valRingCp p) (hξw : ∀ x, ‖(ξw x : ℂ_[p])‖ < 1),
      p • w ∈ New.realLattice E Unit ∧
      New.Space.cmActionFock E Unit π w ∈ New.realLattice E Unit ∧
      New.specMap ιₚ ≫ C.point w =
        New.specMap ((valRingCp p).subtype.comp (New.MarkedFrame.evalInt ξw hξw)) ≫ t.left ∧
      Tate.Evaluation.eval (Sum.elim (fun x ↦ (ξw x : ℂ_[p])) fun x ↦ (ξv x : ℂ_[p])) Vu ≠
        Tate.Evaluation.eval (Sum.elim (fun x ↦ (ξv x : ℂ_[p])) fun x ↦ (ξw x : ℂ_[p])) Vu :=
  C.exists_kernel_point_eval_ne_swap hol par Z hZ i hi A u hu q hq β hβ t hzero hopen hmatch
    hIs hXe0 hinv hSp0 hXp hZX v hv hv' ξv hξv hfv π e he hπ hker

/-- **Live proof-term caller of `LeastDegUnitOfNorms.exists_family_isLeastDegUnitModMax_pow_one`:**
packages norm bounds on `scaledLogDeriv` directly into the exact `(Lg, N, hLg, hN, hunit)` witness
consumed by `DirectLargePrimeData.of_cubicalFrame` & `firstExit_of_cubicalFrame`. -/
theorem exists_scaledLogDeriv_family_of_norms {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (h1 : ∀ j a, ‖MvPowerSeries.coeff a
      (scaledLogDeriv TM hU0 (actualVarpi D p hcop hp_d) (actualKappa p) j)‖ ≤ 1)
    (h2 : ∀ τ ∈ D.bPlaces, ‖MvPowerSeries.coeff (Finsupp.single τ (p ^ 1))
      (scaledLogDeriv TM hU0 (actualVarpi D p hcop hp_d) (actualKappa p)
        (P.partner D.towerExp p 1 τ))‖ = 1)
    (h3 : ∀ τ ∈ D.bPlaces, ∀ β : D.Φ →₀ ℕ, β.degree ≤ (Finsupp.single τ (p ^ 1)).degree →
      β ≠ Finsupp.single τ (p ^ 1) →
      ‖MvPowerSeries.coeff β
        (scaledLogDeriv TM hU0 (actualVarpi D p hcop hp_d) (actualKappa p)
          (P.partner D.towerExp p 1 τ))‖ < 1) :
    ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
      (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
      (∀ j, Lg j * TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) =
        MvPowerSeries.pderiv j (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom))) ∧
      (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
        MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
          MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
            (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
      ∀ τ ∈ D.bPlaces,
        IsLeastDegUnitModMax (N (P.partner D.towerExp p 1 τ)) (Finsupp.single τ p) := by
  obtain ⟨N, hN, hunit⟩ := exists_family_isLeastDegUnitModMax_pow_one
    (fun j ↦ scaledLogDeriv TM hU0 (actualVarpi D p hcop hp_d) (actualKappa p) j) h1
    D.bPlaces (P.partner D.towerExp p 1) h2 h3
  exact ⟨canonicalLogDeriv TM hU0, N, canonicalLogDeriv_mul TM hU0, hN, hunit⟩

end FirstExitRowsAndPairingBridge

/-! ### 10. Live caller of `MarkedKernelSectionTower` at unramified primes (rewriting Raynaud radii to `rowCost dbar 1`) -/

section MarkedKernelSectionTowerTateBridge

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space
  New.Raynaud New.PointFn ERH.VacuumDescent.CubicalFibreModel Tate.CarryWeightMinimum
open Fin.NatCast
open scoped Classical

attribute [local instance] geometricChartAlgebra

/-- **Unramified arbitrary-nonzero-section division tower & exact `rowCost dbar 1` Raynaud radii**
(live caller of `erh-17`'s `MarkedKernelSectionTower.divisionRadiiAtKernelSections` combined with
`FirstExitRows` / `card_reducedCMEmbedding_eq_dbar`!):
fixes ONE tame lift family `(T, H)` BEFORE quantifying over arbitrary nonzero `w`-kernel sections `x`,
and proves `‖eval (v 1) (H i)‖ = p ^ (-CarryWeight.radius p r (rowCost dbar 1) i.val)` matching
`UnramifiedTateFirstExitData.hys` verbatim! -/
theorem IntegralCMStage.exists_unramified_tateDivisionRadii_at_mark
    {s : ℕ} {L : IntermediateField ℚ ℂ} [NumberField L]
    (G : IntegralCMStage P s L) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr kBase) (hp_d : p ≠ P.d)
    (τ : InfinitePlace (P.E s)) :
    letI := G.action
    let R := embValRing (p := p)
    let A := (Over.pullback (integralBase L.val.toRingHom p)).obj G.principal.group
    let w := placeOfEmb (ιₚ.comp (Φ τ))
    let dbar : ℕ → ℕ := fun n ↦ if n ∉ P.frobExitSet s p τ then 1 else 0
    ∀ (ι : Type) [Fintype ι] (U : A.left.Opens) (z : ι → Γ(A.left, U)),
      IsEtaleChart A.hom U z →
      ∀ (Y : specOver R (MvPowerSeries ι R) ⟶ A)
        (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
        let S (a : 𝓞 (P.E s)) i :=
          ((formalOrderPullback hY (valRingCp p) a) (MvPowerSeries.X i)).map (valRingCp p).subtype
        ∃ (r : ℕ+) (H : Fin r → MvPowerSeries ι (valRingCp p)),
          Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p ^ (r : ℕ) ∧
          ∀ (x : specOver R R ⟶ A), (∀ a ∈ w.asIdeal, a • x = 0) → x ≠ 0 →
            ∃ v : ℕ → ι → ℂ_[p], (∀ m i, ‖v m i‖ < 1) ∧ v 0 = 0 ∧
              (∀ m i, Tate.Evaluation.eval (v (m + 1)) (S p i) = v m i) ∧
              (∀ (a : 𝓞 (P.E s)), a ∈ w.asIdeal → ∀ i, Tate.Evaluation.eval (v 1) (S a i) = 0) ∧
              ∀ i : Fin r, ‖Tate.Evaluation.eval (v 1) ((H i).map (valRingCp p).subtype)‖ =
                (p : ℝ) ^ (-(New.CarryWeight.radius p r (rowCost dbar 1) i.val : ℝ)) := by
  let := G.action
  intro R A w dbar ι _ U z et Y hY S
  obtain ⟨B, j, grp, act, r, χ, t, δ, T, H, -, -, -, -, hsize, hsec⟩ :=
    G.divisionRadiiAtKernelSections p τ ι U z et Y hY
  have hram1 : w.asIdeal.ramificationIdx ℤ = 1 :=
    ERH.ramificationIdx_eq_one_E_of_not_dvd P hp_q1 hp_discr hp_d w (natCast_mem_placeOfEmb _)
  refine ⟨r, H, hsize, fun x hann hnz ↦ ?_⟩
  obtain ⟨v, hsmall, hv0, -, hlaw, hkill, hradii⟩ := hsec x hann hnz
  refine ⟨v, hsmall, hv0, hlaw, hkill, fun i ↦ ?_⟩
  rw [hradii i]
  congr 2
  have hfn : (fun n : ℕ ↦
      ((Finset.univ.filter fun l : P.Φ s ↦ ∀ a : 𝓞 (P.E s),
        reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p (Φ τ) a ^ p ^ (n : Fin r).val).card : ℚ) /
        (w.asIdeal.ramificationIdx ℤ : ℚ)) =
      fun n : ℕ ↦ rowCost dbar 1 (n % (r : ℕ)) := by
    funext n
    rw [hram1, card_reducedCMEmbedding_eq_dbar hp_q1 hp_discr hp_d τ (n : Fin r).val]
    rfl
  rw [hfn]
  congr 1
  unfold New.CarryWeight.radius
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only
  rw [Nat.mod_mod]

end MarkedKernelSectionTowerTateBridge

/-! ### 11. Shared Coordinate/Frame-Change & Field-Extension Transport + `ERH.canonicalCMStage` Callers (`EF-PLAN-002 C-LOWER-INVERSE` / `M0`) -/

section CoordFrameFieldTransport

private lemma intHom_range_le_of_coordChange {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {p : ℕ} [Fact p.Prime] {κ : Type*} [Finite κ]
    {X Y : Φ → MvPowerSeries Φ ℂ_[p]}
    (hX0 : ∀ i, MvPowerSeries.constantCoeff (X i) = 0)
    (hY0 : ∀ i, MvPowerSeries.constantCoeff (Y i) = 0)
    (H : Φ → MvPowerSeries Φ (New.valRingCp p))
    (hH0 : ∀ i, MvPowerSeries.constantCoeff (H i) = 0)
    (hYX : ∀ i, Y i = ((H i).map (New.valRingCp p).subtype).subst X) :
    (Cubical.intHom (New.valRingCp p) (Cubical.constantCoeff_copies hY0 κ)).range ≤
      (Cubical.intHom (New.valRingCp p) (Cubical.constantCoeff_copies hX0 κ)).range := by
  rintro _ ⟨g, rfl⟩
  let H_copy : Φ × κ → MvPowerSeries (Φ × κ) (New.valRingCp p) :=
    fun s ↦ MvPowerSeries.rename (fun τ : Φ ↦ (τ, s.2)) (H s.1)
  have hH_copy0 : ∀ s, MvPowerSeries.constantCoeff (H_copy s) = 0 := fun s ↦ by
    dsimp only [H_copy]
    rw [MvPowerSeries.constantCoeff_rename, hH0 s.1]
  refine ⟨g.subst H_copy, ?_⟩
  rw [Cubical.intHom_apply, Cubical.intHom_apply]
  have hmap_subst : (g.subst H_copy).map (New.valRingCp p).subtype =
      (g.map (New.valRingCp p).subtype).subst
        (fun s ↦ (H_copy s).map (New.valRingCp p).subtype) :=
    MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_copy0) g
  rw [hmap_subst, MvPowerSeries.subst_comp_subst_apply
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
      rw [MvPowerSeries.constantCoeff_map, hH_copy0 s, map_zero])
    (MvPowerSeries.hasSubst_of_constantCoeff_zero (Cubical.constantCoeff_copies hX0 κ))]
  congr 1
  funext s
  dsimp only [H_copy, Cubical.copies]
  rw [← MvPowerSeries.rename_map,
    Cubical.subst_rename (fun τ : Φ ↦ (τ, s.2))
      (MvPowerSeries.hasSubst_of_constantCoeff_zero (Cubical.constantCoeff_copies hX0 κ)),
    hYX s.1, Cubical.rename_subst (fun τ : Φ ↦ (τ, s.2))
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hX0)]
  rfl

/-- **Integral coordinate-change invariance of `Cubical.CubicalFrame`** (using the single shared
`TamePrincipalOffLevel.exists_formalInverse_of_isUnit_det_jacobian` — ZERO duplicate inverse!):
if `Y = H(X)` for a centred `valRingCp p`-series `H` with unit Jacobian determinant, then ANY
`Cubical.CubicalFrame (valRingCp p) θ Y` transfers directly to `Cubical.CubicalFrame (valRingCp p) θ X`! -/
theorem cubicalFrame_of_integralCoordChange {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {p : ℕ} [Fact p.Prime] {θ : MvPowerSeries Φ ℂ_[p]} {X Y : Φ → MvPowerSeries Φ ℂ_[p]}
    (hX0 : ∀ i, MvPowerSeries.constantCoeff (X i) = 0)
    (H_fr : Cubical.CubicalFrame (New.valRingCp p) θ Y)
    (H : Φ → MvPowerSeries Φ (New.valRingCp p))
    (hH0 : ∀ i, MvPowerSeries.constantCoeff (H i) = 0)
    (hH_det : IsUnit (jacobianMatrix H).det)
    (hYX : ∀ i, Y i = ((H i).map (New.valRingCp p).subtype).subst X) :
    Cubical.CubicalFrame (New.valRingCp p) θ X := by
  obtain ⟨H_inv, hH_inv0, hH_right, hH_left⟩ :=
    exists_formalInverse_of_isUnit_det_jacobian hH0 hH_det
  let H_Cp : Φ → MvPowerSeries Φ ℂ_[p] := fun i ↦ (H i).map (New.valRingCp p).subtype
  let H_inv_Cp : Φ → MvPowerSeries Φ ℂ_[p] := fun i ↦ (H_inv i).map (New.valRingCp p).subtype
  have hH_Cp0 : ∀ i, MvPowerSeries.constantCoeff (H_Cp i) = 0 := fun i ↦ by
    dsimp only [H_Cp]; rw [MvPowerSeries.constantCoeff_map, hH0 i, map_zero]
  have hH_inv_Cp0 : ∀ i, MvPowerSeries.constantCoeff (H_inv_Cp i) = 0 := fun i ↦ by
    dsimp only [H_inv_Cp]; rw [MvPowerSeries.constantCoeff_map, hH_inv0 i, map_zero]
  have hH_inv_H : ∀ i, (H_inv_Cp i).subst H_Cp = MvPowerSeries.X i := fun i ↦ by
    dsimp only [H_inv_Cp, H_Cp]
    rw [← MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hH0),
      hH_left i, MvPowerSeries.map_X]
  have hH_H_inv : ∀ i, (H_Cp i).subst H_inv_Cp = MvPowerSeries.X i := fun i ↦ by
    dsimp only [H_inv_Cp, H_Cp]
    rw [← MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_inv0),
      hH_right i, MvPowerSeries.map_X]
  have hXY : ∀ i, X i = (H_inv_Cp i).subst Y := fun i ↦ by
    rw [funext hYX, ← MvPowerSeries.subst_comp_subst_apply
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_Cp0)
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hX0),
      hH_inv_H i, MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hX0)]
  have hle_single : (Cubical.intHom (New.valRingCp p) H_fr.x_zero).range ≤
      (Cubical.intHom (New.valRingCp p) hX0).range := by
    rintro _ ⟨g, rfl⟩
    refine ⟨g.subst H, ?_⟩
    rw [Cubical.intHom_apply, Cubical.intHom_apply,
      MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hH0),
      MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_Cp0)
        (MvPowerSeries.hasSubst_of_constantCoeff_zero hX0)]
    congr 1
    funext i
    exact (hYX i).symm
  obtain ⟨y, hy0, hYy, hyY⟩ := H_fr.inverse
  refine
    { theta_one := H_fr.theta_one
      x_zero := hX0
      inverse := ⟨fun τ ↦ (y τ).subst H_Cp,
        fun τ ↦ Cubical.constantCoeff_subst_of_zero hH_Cp0 (y τ) |>.trans (hy0 τ),
        fun τ ↦ by
          rw [hXY τ, MvPowerSeries.subst_comp_subst_apply
            (MvPowerSeries.hasSubst_of_constantCoeff_zero H_fr.x_zero)
            (MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦
              (Cubical.constantCoeff_subst_of_zero hH_Cp0 (y j)).trans (hy0 j))]
          have h1 : (fun j ↦ (Y j).subst (fun k ↦ (y k).subst H_Cp)) = H_Cp := funext fun j ↦ by
            rw [← MvPowerSeries.subst_comp_subst_apply
              (MvPowerSeries.hasSubst_of_constantCoeff_zero hy0)
              (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_Cp0),
              hYy j, MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_Cp0)]
          rw [h1, hH_inv_H τ],
        fun τ ↦ by
          rw [MvPowerSeries.subst_comp_subst_apply
            (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_Cp0)
            (MvPowerSeries.hasSubst_of_constantCoeff_zero hX0),
            show (fun j ↦ (H_Cp j).subst X) = Y from funext fun j ↦ (hYX j).symm, hyY τ]⟩
      group := fun τ ↦ by
        let add2 : Φ → MvPowerSeries (Φ × Fin 2) ℂ_[p] :=
          fun τ' ↦ MvPowerSeries.X (τ', (0 : Fin 2)) + MvPowerSeries.X (τ', (1 : Fin 2))
        have hadd2_0 : ∀ τ', MvPowerSeries.constantCoeff (add2 τ') = 0 := fun τ' ↦ by
          simp [add2]
        change (X τ).subst add2 ∈ _
        rw [hXY τ, MvPowerSeries.subst_comp_subst_apply
          (MvPowerSeries.hasSubst_of_constantCoeff_zero H_fr.x_zero)
          (MvPowerSeries.hasSubst_of_constantCoeff_zero hadd2_0)]
        have hY_mem : ∀ σ : Φ, (Y σ).subst add2 ∈
            (Cubical.intHom (New.valRingCp p) (Cubical.constantCoeff_copies hX0 (Fin 2))).range :=
          fun σ ↦ intHom_range_le_of_coordChange hX0 H_fr.x_zero H hH0 hYX (H_fr.group σ)
        choose gY hgY using hY_mem
        have hgY0 : ∀ σ : Φ, MvPowerSeries.constantCoeff (gY σ) = 0 := fun σ ↦ by
          have h0 : MvPowerSeries.constantCoeff ((Y σ).subst add2) = 0 :=
            (Cubical.constantCoeff_subst_of_zero hadd2_0 (Y σ)).trans (H_fr.x_zero σ)
          rw [← hgY σ, Cubical.intHom_apply,
            Cubical.constantCoeff_subst_of_zero (Cubical.constantCoeff_copies hX0 (Fin 2)),
            MvPowerSeries.constantCoeff_map] at h0
          exact Subtype.ext h0
        refine ⟨(H_inv τ).subst gY, ?_⟩
        rw [Cubical.intHom_apply,
          MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hgY0),
          MvPowerSeries.subst_comp_subst_apply
            (MvPowerSeries.hasSubst_of_constantCoeff_zero fun σ ↦ by
              rw [MvPowerSeries.constantCoeff_map, hgY0 σ, map_zero])
            (MvPowerSeries.hasSubst_of_constantCoeff_zero (Cubical.constantCoeff_copies hX0 (Fin 2)))]
        congr 1
        funext σ
        rw [← Cubical.intHom_apply]
        exact hgY σ
      cube := by
        obtain ⟨u, hu, hcube⟩ := H_fr.cube
        exact ⟨u, intHom_range_le_of_coordChange hX0 H_fr.x_zero H hH0 hYX hu, hcube⟩
      symm := by
        obtain ⟨s, hs, hsymm⟩ := H_fr.symm
        exact ⟨s, hle_single hs, hsymm⟩
      closed := H_fr.closed
      neg_one := H_fr.neg_one }

/-- **Integral frame-change invariance of `Cubical.CubicalFrame`:**
multiplying `θ` by `v(X)` for ANY normalized integral unit `v : (MvPowerSeries Φ (valRingCp p))ˣ`
(`constantCoeff v.val = 1`) preserves `Cubical.CubicalFrame (valRingCp p) _ X`! -/
theorem cubicalFrame_mul_integralUnit {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {p : ℕ} [Fact p.Prime] {θ : MvPowerSeries Φ ℂ_[p]} {X : Φ → MvPowerSeries Φ ℂ_[p]}
    (H_fr : Cubical.CubicalFrame (New.valRingCp p) θ X)
    (v : (MvPowerSeries Φ (New.valRingCp p))ˣ) (hv0 : MvPowerSeries.constantCoeff v.val = 1) :
    Cubical.CubicalFrame (New.valRingCp p)
      (θ * (v.val.map (New.valRingCp p).subtype).subst X) X := by
  let V : MvPowerSeries Φ ℂ_[p] := (v.val.map (New.valRingCp p).subtype).subst X
  let V_inv : MvPowerSeries Φ ℂ_[p] := (v⁻¹.val.map (New.valRingCp p).subtype).subst X
  have hV_mem : V ∈ (Cubical.intHom (New.valRingCp p) H_fr.x_zero).range :=
    ⟨v.val, Cubical.intHom_apply (New.valRingCp p) H_fr.x_zero v.val⟩
  have hVinv_mem : V_inv ∈ (Cubical.intHom (New.valRingCp p) H_fr.x_zero).range :=
    ⟨v⁻¹.val, Cubical.intHom_apply (New.valRingCp p) H_fr.x_zero v⁻¹.val⟩
  have hV_mul : V * V_inv = 1 := by
    dsimp only [V, V_inv]
    rw [← MvPowerSeries.subst_mul (MvPowerSeries.hasSubst_of_constantCoeff_zero H_fr.x_zero),
      ← map_mul, Units.mul_inv, map_one, ← map_one (MvPowerSeries.C (σ := Φ) (R := ℂ_[p])),
      MvPowerSeries.subst_C, map_one]
  obtain ⟨y, hy0, hXy, -⟩ := H_fr.inverse
  have hV_lin_mem : ∀ (c : Fin 3 → ℂ_[p]), (∀ r, c r ∈ Cubical.natClosure ℂ_[p]) →
      V.subst (Cubical.lin c) ∈
        (Cubical.intHom (New.valRingCp p) (Cubical.constantCoeff_copies H_fr.x_zero (Fin 3))).range ∧
      V_inv.subst (Cubical.lin c) ∈
        (Cubical.intHom (New.valRingCp p) (Cubical.constantCoeff_copies H_fr.x_zero (Fin 3))).range := by
    intro c hc
    have hX_lin : ∀ τ : Φ, (X τ).subst (Cubical.lin c) ∈
        (Cubical.intHom (New.valRingCp p) (Cubical.constantCoeff_copies H_fr.x_zero (Fin 3))).range := by
      have h := Cubical.copies_subst_linMap_mem (New.valRingCp p) H_fr.x_zero H_fr.closed H_fr.group
        hy0 hXy (fun _ : Unit ↦ c) (fun _ r ↦ Cubical.mem_natClosure_iff.1 (hc r))
      intro τ
      have h' := h (τ, ())
      have hsub : (Cubical.copies X Unit (τ, ())).subst (Cubical.linMap (fun _ : Unit ↦ c)) =
          (X τ).subst (Cubical.lin c) := by
        dsimp only [Cubical.copies]
        rw [Cubical.subst_rename (fun σ : Φ ↦ (σ, ()))
          (MvPowerSeries.hasSubst_of_constantCoeff_zero (Cubical.constantCoeff_linMap _))]
        rfl
      rw [← hsub]
      exact h'
    exact
      ⟨Cubical.subst_mem_range_intHom (New.valRingCp p)
          (Cubical.constantCoeff_copies H_fr.x_zero (Fin 3)) H_fr.x_zero
          (Cubical.constantCoeff_lin c) hX_lin hV_mem,
       Cubical.subst_mem_range_intHom (New.valRingCp p)
          (Cubical.constantCoeff_copies H_fr.x_zero (Fin 3)) H_fr.x_zero
          (Cubical.constantCoeff_lin c) hX_lin hVinv_mem⟩
  have hV_lin_mul (c : Fin 3 → ℂ_[p]) : V.subst (Cubical.lin c) * V_inv.subst (Cubical.lin c) = 1 := by
    rw [← MvPowerSeries.subst_mul (MvPowerSeries.hasSubst_of_constantCoeff_zero (Cubical.constantCoeff_lin c)),
      hV_mul, ← map_one (MvPowerSeries.C (σ := Φ) (R := ℂ_[p])), MvPowerSeries.subst_C, map_one]
  have hc_bits : ∀ (a b c : ℂ_[p]), a ∈ Cubical.natClosure ℂ_[p] → b ∈ Cubical.natClosure ℂ_[p] →
      c ∈ Cubical.natClosure ℂ_[p] → ∀ r : Fin 3, (![a, b, c] : Fin 3 → ℂ_[p]) r ∈ Cubical.natClosure ℂ_[p] := by
    intro a b c ha hb hc r; fin_cases r <;> assumption
  have h0m : (0 : ℂ_[p]) ∈ Cubical.natClosure ℂ_[p] := by simp
  have h1m : (1 : ℂ_[p]) ∈ Cubical.natClosure ℂ_[p] := by simp
  refine
    { theta_one := by
        rw [map_mul, H_fr.theta_one, one_mul,
          Cubical.constantCoeff_subst_of_zero H_fr.x_zero, MvPowerSeries.constantCoeff_map, hv0, map_one]
      x_zero := H_fr.x_zero
      inverse := H_fr.inverse
      group := H_fr.group
      cube := by
        obtain ⟨u, hu, hcube⟩ := H_fr.cube
        let R3 := (Cubical.intHom (New.valRingCp p) (Cubical.constantCoeff_copies H_fr.x_zero (Fin 3))).range
        have h111 := hV_lin_mem ![1, 1, 1] (hc_bits _ _ _ h1m h1m h1m)
        have h100 := hV_lin_mem ![1, 0, 0] (hc_bits _ _ _ h1m h0m h0m)
        have h010 := hV_lin_mem ![0, 1, 0] (hc_bits _ _ _ h0m h1m h0m)
        have h001 := hV_lin_mem ![0, 0, 1] (hc_bits _ _ _ h0m h0m h1m)
        have h110 := hV_lin_mem ![1, 1, 0] (hc_bits _ _ _ h1m h1m h0m)
        have h101 := hV_lin_mem ![1, 0, 1] (hc_bits _ _ _ h1m h0m h1m)
        have h011 := hV_lin_mem ![0, 1, 1] (hc_bits _ _ _ h0m h1m h1m)
        refine ⟨u * (V.subst (Cubical.lin ![1, 1, 1]) * V.subst (Cubical.lin ![1, 0, 0]) *
            V.subst (Cubical.lin ![0, 1, 0]) * V.subst (Cubical.lin ![0, 0, 1]) *
            V_inv.subst (Cubical.lin ![1, 1, 0]) * V_inv.subst (Cubical.lin ![1, 0, 1]) *
            V_inv.subst (Cubical.lin ![0, 1, 1])),
          R3.mul_mem hu (R3.mul_mem (R3.mul_mem (R3.mul_mem (R3.mul_mem (R3.mul_mem
            (R3.mul_mem h111.1 h100.1) h010.1) h001.1) h110.2) h101.2) h011.2), ?_⟩
        simp only [MvPowerSeries.subst_mul
          (MvPowerSeries.hasSubst_of_constantCoeff_zero (Cubical.constantCoeff_lin _))]
        have hm110 := hV_lin_mul ![1, 1, 0]
        have hm101 := hV_lin_mul ![1, 0, 1]
        have hm011 := hV_lin_mul ![0, 1, 1]
        calc (θ.subst (Cubical.lin ![1, 1, 1]) * V.subst (Cubical.lin ![1, 1, 1])) *
              (θ.subst (Cubical.lin ![1, 0, 0]) * V.subst (Cubical.lin ![1, 0, 0])) *
              (θ.subst (Cubical.lin ![0, 1, 0]) * V.subst (Cubical.lin ![0, 1, 0])) *
              (θ.subst (Cubical.lin ![0, 0, 1]) * V.subst (Cubical.lin ![0, 0, 1]))
            = (θ.subst (Cubical.lin ![1, 1, 1]) * θ.subst (Cubical.lin ![1, 0, 0]) *
                θ.subst (Cubical.lin ![0, 1, 0]) * θ.subst (Cubical.lin ![0, 0, 1])) *
              (V.subst (Cubical.lin ![1, 1, 1]) * V.subst (Cubical.lin ![1, 0, 0]) *
                V.subst (Cubical.lin ![0, 1, 0]) * V.subst (Cubical.lin ![0, 0, 1])) := by ring
          _ = (θ.subst (Cubical.lin ![1, 1, 0]) * θ.subst (Cubical.lin ![1, 0, 1]) *
                θ.subst (Cubical.lin ![0, 1, 1]) * u) *
              (V.subst (Cubical.lin ![1, 1, 1]) * V.subst (Cubical.lin ![1, 0, 0]) *
                V.subst (Cubical.lin ![0, 1, 0]) * V.subst (Cubical.lin ![0, 0, 1])) := by rw [hcube]
          _ = (θ.subst (Cubical.lin ![1, 1, 0]) * V.subst (Cubical.lin ![1, 1, 0])) *
              (θ.subst (Cubical.lin ![1, 0, 1]) * V.subst (Cubical.lin ![1, 0, 1])) *
              (θ.subst (Cubical.lin ![0, 1, 1]) * V.subst (Cubical.lin ![0, 1, 1])) *
              (u * (V.subst (Cubical.lin ![1, 1, 1]) * V.subst (Cubical.lin ![1, 0, 0]) *
                V.subst (Cubical.lin ![0, 1, 0]) * V.subst (Cubical.lin ![0, 0, 1]) *
                V_inv.subst (Cubical.lin ![1, 1, 0]) * V_inv.subst (Cubical.lin ![1, 0, 1]) *
                V_inv.subst (Cubical.lin ![0, 1, 1]))) := by
              have hrearr :
                  (θ.subst (Cubical.lin ![1, 1, 0]) * V.subst (Cubical.lin ![1, 1, 0])) *
                  (θ.subst (Cubical.lin ![1, 0, 1]) * V.subst (Cubical.lin ![1, 0, 1])) *
                  (θ.subst (Cubical.lin ![0, 1, 1]) * V.subst (Cubical.lin ![0, 1, 1])) *
                  (u * (V.subst (Cubical.lin ![1, 1, 1]) * V.subst (Cubical.lin ![1, 0, 0]) *
                    V.subst (Cubical.lin ![0, 1, 0]) * V.subst (Cubical.lin ![0, 0, 1]) *
                    V_inv.subst (Cubical.lin ![1, 1, 0]) * V_inv.subst (Cubical.lin ![1, 0, 1]) *
                    V_inv.subst (Cubical.lin ![0, 1, 1]))) =
                  (θ.subst (Cubical.lin ![1, 1, 0]) * θ.subst (Cubical.lin ![1, 0, 1]) *
                    θ.subst (Cubical.lin ![0, 1, 1]) * u) *
                  (V.subst (Cubical.lin ![1, 1, 1]) * V.subst (Cubical.lin ![1, 0, 0]) *
                    V.subst (Cubical.lin ![0, 1, 0]) * V.subst (Cubical.lin ![0, 0, 1])) *
                  ((V.subst (Cubical.lin ![1, 1, 0]) * V_inv.subst (Cubical.lin ![1, 1, 0])) *
                   (V.subst (Cubical.lin ![1, 0, 1]) * V_inv.subst (Cubical.lin ![1, 0, 1])) *
                   (V.subst (Cubical.lin ![0, 1, 1]) * V_inv.subst (Cubical.lin ![0, 1, 1]))) := by
                ring
              rw [hrearr, hm110, hm101, hm011, one_mul, one_mul, mul_one]
      symm := by
        obtain ⟨s, hs, hsymm⟩ := H_fr.symm
        have hX_neg : ∀ τ : Φ,
            (X τ).subst (fun σ ↦ (-1 : ℂ_[p]) • MvPowerSeries.X σ) ∈
              (Cubical.intHom (New.valRingCp p) H_fr.x_zero).range := by
          have h := Cubical.copies_subst_linMap_mem (New.valRingCp p) H_fr.x_zero H_fr.closed
            H_fr.group hy0 hXy (fun _ : Unit ↦ fun _ : Unit ↦ (-1 : ℂ_[p]))
            (fun _ _ ↦ Cubical.mem_natClosure_iff.1 H_fr.neg_one)
          intro τ
          have h' := h (τ, ())
          obtain ⟨g, hg⟩ := h'
          refine ⟨MvPowerSeries.rename (fun s : Φ × Unit ↦ s.1) g, ?_⟩
          have hren := congrArg (MvPowerSeries.rename (fun s : Φ × Unit ↦ s.1)) hg
          rw [Cubical.intHom_apply] at hren ⊢
          rw [Cubical.rename_subst (fun s : Φ × Unit ↦ s.1)
              (MvPowerSeries.hasSubst_of_constantCoeff_zero (Cubical.constantCoeff_copies H_fr.x_zero Unit))] at hren
          rw [← MvPowerSeries.rename_map,
            Cubical.subst_rename (fun s : Φ × Unit ↦ s.1)
              (MvPowerSeries.hasSubst_of_constantCoeff_zero H_fr.x_zero)]
          have h1 : (fun s : Φ × Unit ↦ MvPowerSeries.rename (fun t : Φ × Unit ↦ t.1)
              (Cubical.copies X Unit s)) = fun s ↦ X s.1 := funext fun s ↦ by
            dsimp only [Cubical.copies]
            rw [MvPowerSeries.rename_eq_subst,
              Cubical.subst_rename (fun τ : Φ ↦ (τ, s.2)) (MvPowerSeries.HasSubst.X_comp _)]
            exact congrFun MvPowerSeries.subst_self (X s.1)
          rw [h1] at hren
          change ((g.map (New.valRingCp p).subtype).subst fun s : Φ × Unit ↦ X s.1) = _
          rw [hren]
          dsimp only [Cubical.copies]
          rw [Cubical.subst_rename (fun σ : Φ ↦ (σ, ()))
            (MvPowerSeries.hasSubst_of_constantCoeff_zero (Cubical.constantCoeff_linMap _)),
            Cubical.rename_subst (fun s : Φ × Unit ↦ s.1)
              (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp [Cubical.linMap, Cubical.lin])]
          congr 1
          funext σ
          simp [Cubical.linMap, Cubical.lin]
        have hV_neg_mem : V.subst (fun σ ↦ (-1 : ℂ_[p]) • MvPowerSeries.X σ) ∈
            (Cubical.intHom (New.valRingCp p) H_fr.x_zero).range :=
          Cubical.subst_mem_range_intHom (New.valRingCp p) H_fr.x_zero H_fr.x_zero
            (fun _ ↦ by simp) hX_neg hV_mem
        refine ⟨s * (V.subst (fun σ ↦ (-1 : ℂ_[p]) • MvPowerSeries.X σ) * V_inv),
          (Cubical.intHom (New.valRingCp p) H_fr.x_zero).range.mul_mem hs
            ((Cubical.intHom (New.valRingCp p) H_fr.x_zero).range.mul_mem hV_neg_mem hVinv_mem), ?_⟩
        rw [MvPowerSeries.subst_mul (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp),
          hsymm]
        have hrearr :
            θ * V * (s * (V.subst (fun σ ↦ (-1 : ℂ_[p]) • MvPowerSeries.X σ) * V_inv)) =
            θ * s * V.subst (fun σ ↦ (-1 : ℂ_[p]) • MvPowerSeries.X σ) * (V * V_inv) := by ring
        rw [hrearr, hV_mul, mul_one]
      closed := H_fr.closed
      neg_one := H_fr.neg_one }

/-- **Combined local-chart → `HasCubicalFrameAt TM p` transport (`C-LOWER-INVERSE` + `L2`):**
transfers a `Cubical.CubicalFrame (valRingCp p) θ_loc X_loc` on ANY local chart `(X_loc, θ_loc)`
differing from `(TM.X, TM.U)` by an integral coordinate change `H` (`IsUnit (jacobianMatrix H).det`)
and a normalized integral frame unit `v` directly to **`HasCubicalFrameAt TM p`**! -/
theorem hasCubicalFrameAt_of_localChart_coordAndFrameChange {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    {θ_loc : MvPowerSeries D.Φ ℂ_[p]} {X_loc : D.Φ → MvPowerSeries D.Φ ℂ_[p]}
    (H_loc : Cubical.CubicalFrame (New.valRingCp p) θ_loc X_loc)
    (H : D.Φ → MvPowerSeries D.Φ (New.valRingCp p))
    (hH0 : ∀ i, MvPowerSeries.constantCoeff (H i) = 0)
    (hH_det : IsUnit (jacobianMatrix H).det)
    (hX_eq : ∀ i, X_loc i = ((H i).map (New.valRingCp p).subtype).subst
      (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)))
    (v : (MvPowerSeries D.Φ (New.valRingCp p))ˣ) (hv0 : MvPowerSeries.constantCoeff v.val = 1)
    (hU_eq : MvPowerSeries.C (MvPowerSeries.constantCoeff
        (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
        TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) =
      θ_loc * (v.val.map (New.valRingCp p).subtype).subst
        (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))) :
    HasCubicalFrameAt TM p := by
  have h1 : Cubical.CubicalFrame (New.valRingCp p) θ_loc
      (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)) :=
    cubicalFrame_of_integralCoordChange (constantCoeff_coord_map TM) H_loc H hH0 hH_det hX_eq
  have h2 := cubicalFrame_mul_integralUnit h1 v hv0
  simpa only [HasCubicalFrameAt, ← hU_eq] using h2

/-- **Integral Cartier-character coordinate-change transport:** if `X_loc = H(TM.X)` with `H`
centred and integral over `valRingCp p`, then any integral series `G(X_loc)` equals
`integralCoordPullback TM (G.subst H)` with `G.subst H` integral over `valRingCp p`! -/
theorem integralCoordPullback_of_coordChange {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    {X_loc : D.Φ → MvPowerSeries D.Φ ℂ_[p]}
    (H : D.Φ → MvPowerSeries D.Φ (New.valRingCp p))
    (hH0 : ∀ i, MvPowerSeries.constantCoeff (H i) = 0)
    (hX_eq : ∀ i, X_loc i = ((H i).map (New.valRingCp p).subtype).subst
      (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)))
    (G : MvPowerSeries D.Φ (New.valRingCp p)) :
    integralCoordPullback TM (G.subst H) =
      (G.map (algebraMap (New.valRingCp p) ℂ_[p])).subst X_loc := by
  unfold integralCoordPullback
  rw [MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hH0),
    MvPowerSeries.subst_comp_subst_apply
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        rw [MvPowerSeries.constantCoeff_map, hH0 i, map_zero])
      (MvPowerSeries.hasSubst_of_constantCoeff_zero (constantCoeff_coord_map TM))]
  congr 1
  funext i
  exact (hX_eq i).symm

/-- **Field-extension invariance of `HasCubicalFrameAt` under `ERH.ThetaModel.extendField_of_v_eq_one`.** -/
theorem hasCubicalFrameAt_extendField_of_v_eq_one_iff {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) (hv : TM.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : TM.K ≤ F)
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p] :
    HasCubicalFrameAt (TM.extendField_of_v_eq_one hv F hKF) p ↔ HasCubicalFrameAt TM p := by
  have hU : (TM.extendField_of_v_eq_one hv F hKF).U.map (New.ιₚ.comp F.val.toRingHom) =
      TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) := by
    change (TM.U.map (IntermediateField.inclusion hKF).toRingHom).map (New.ιₚ.comp F.val.toRingHom) = _
    rw [MvPowerSeries.map_map]; rfl
  have hX : (fun τ : D.Φ ↦ ((TM.extendField_of_v_eq_one hv F hKF).X τ).map (New.ιₚ.comp F.val.toRingHom)) =
      fun τ : D.Φ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom) := funext fun τ ↦ by
    change ((TM.X τ).map (IntermediateField.inclusion hKF).toRingHom).map (New.ιₚ.comp F.val.toRingHom) = _
    rw [MvPowerSeries.map_map]; rfl
  simp only [HasCubicalFrameAt]
  change Cubical.CubicalFrame (New.valRingCp p)
      (MvPowerSeries.C (MvPowerSeries.constantCoeff
        ((TM.extendField_of_v_eq_one hv F hKF).U.map (New.ιₚ.comp F.val.toRingHom)))⁻¹ *
        (TM.extendField_of_v_eq_one hv F hKF).U.map (New.ιₚ.comp F.val.toRingHom))
      (fun τ ↦ ((TM.extendField_of_v_eq_one hv F hKF).X τ).map (New.ιₚ.comp F.val.toRingHom)) ↔ _
  rw [hU, hX]

/-- **Field-extension invariance of `AllDataH1LocalFormalModuleBound` under `extendField_of_v_eq_one`:**
enables pairing any `TM` (`v = 1`) with `ERH.canonicalCMStageOver P s (canonicalCMStageField P s ⊔ (TM s).K)`
with ZERO `TM_ext` leakage (companion to `fixedMarginalFiniteJetImageOffLevel_of_extendField_of_v_eq_one`)! -/
theorem allDataH1LocalFormalModuleBound_of_extendField_of_v_eq_one
    (TM : ∀ s : ℕ, ERH.ThetaModel P s) (hv : ∀ s : ℕ, (TM s).v = 1)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)] (hKF : ∀ s, (TM s).K ≤ F s)
    (h_ext : AllDataH1LocalFormalModuleBound
      (fun s ↦ (TM s).extendField_of_v_eq_one (hv s) (F s) (hKF s))) :
    AllDataH1LocalFormalModuleBound TM := by
  intro D l hl
  obtain ⟨B⟩ := h_ext D l hl
  have hP_eq : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      powerOneMarginalImage (D := D)
        ((TM D.towerExp).extendField_of_v_eq_one (hv D.towerExp) (F D.towerExp) (hKF D.towerExp)) l =
      powerOneMarginalImage (D := D) (TM D.towerExp) l := by
    intro p _ _
    have hU : ((TM D.towerExp).extendField_of_v_eq_one (hv D.towerExp) (F D.towerExp)
        (hKF D.towerExp)).U.map (New.ιₚ.comp (F D.towerExp).val.toRingHom) =
        (TM D.towerExp).U.map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom) := by
      change ((TM D.towerExp).U.map (IntermediateField.inclusion (hKF D.towerExp)).toRingHom).map
        (New.ιₚ.comp (F D.towerExp).val.toRingHom) = _
      rw [MvPowerSeries.map_map]; rfl
    have hX : ∀ τ : D.Φ, (((TM D.towerExp).extendField_of_v_eq_one (hv D.towerExp) (F D.towerExp)
        (hKF D.towerExp)).X τ).map (New.ιₚ.comp (F D.towerExp).val.toRingHom) =
        ((TM D.towerExp).X τ).map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom) := fun τ ↦ by
      change (((TM D.towerExp).X τ).map (IntermediateField.inclusion (hKF D.towerExp)).toRingHom).map
        (New.ιₚ.comp (F D.towerExp).val.toRingHom) = _
      rw [MvPowerSeries.map_map]; rfl
    have hframe : powerOneFrame (D := D) ((TM D.towerExp).extendField_of_v_eq_one (hv D.towerExp)
        (F D.towerExp) (hKF D.towerExp)) = powerOneFrame (D := D) (TM D.towerExp) := by
      unfold powerOneFrame
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      exact congrArg (MvPowerSeries.rename _) hU
    have hcoords : powerOneCoords (D := D) ((TM D.towerExp).extendField_of_v_eq_one (hv D.towerExp)
        (F D.towerExp) (hKF D.towerExp)) = powerOneCoords (D := D) (TM D.towerExp) := funext fun y ↦ by
      unfold powerOneCoords
      exact congrArg (MvPowerSeries.rename _) (hX y.1)
    unfold powerOneMarginalImage powerOneFormalModule
    simp only [hframe, hcoords]
  exact ⟨{
    F := B.F
    numberField_F := B.numberField_F
    h := B.h
    errSupp := B.errSupp
    errSupp_prime := B.errSupp_prime
    E_p := B.E_p
    E_p_nonneg := B.E_p_nonneg
    E_p_eq_zero_of_notMem := B.E_p_eq_zero_of_notMem
    attained := fun ι ↦ by
      let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
      obtain ⟨v, α, hv_mem, hnorm⟩ := B.attained ι
      exact ⟨v, α, hP_eq ι.prime ▸ hv_mem, hnorm⟩
    primeSum_le := B.primeSum_le
    errorBudget_le := B.errorBudget_le }⟩

/-! #### Direct Wave-31 (`EF-PLAN-002 M0`) `ERH.canonicalCMStage` / `ERH.canonicalCMStageOver` T8 Callers -/

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space
  New.Raynaud ERH.VacuumDescent.CubicalFibreModel Tate.CarryWeightMinimum
open scoped Classical

attribute [local instance] geometricChartAlgebra

/-- **Canonical-stage Tate division tower `(T)` on `ERH.canonicalCMStage P s` (`EF-PLAN-002 M0`).** -/
theorem canonicalCMStage_exists_tateDivisionTower_at_mark
    (s p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : InfinitePlace (P.E s)) :
    let G := (ERH.canonicalCMStage P s).toIntegralCMStage P s
    letI := G.action
    let R := embValRing (p := p)
    let A := (Over.pullback (integralBase (ERH.canonicalCMStageField P s).val.toRingHom p)).obj
      G.principal.group
    ∀ (ι : Type) [Fintype ι] (U : A.left.Opens) (z : ι → Γ(A.left, U)),
      IsEtaleChart A.hom U z →
      ∀ (Y : specOver R (MvPowerSeries ι R) ⟶ A)
        (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
        let Sp := fun i ↦ ((formalOrderPullback hY (valRingCp p) (p : 𝓞 (P.E s)))
          (MvPowerSeries.X i)).map (valRingCp p).subtype
        ∃ (F : MvPowerSeries ι (valRingCp p)) (ζ : ℂ) (y : ℕ → ι → ℂ_[p]),
          IsPrimitiveRoot ζ p ∧
          Tate.Evaluation.eval (y 1) (F.map (valRingCp p).subtype) = ιₚ ζ ∧
          (∀ m i, ‖y m i‖ < 1) ∧ y 0 = 0 ∧
          ∀ m i, Tate.Evaluation.eval (y (m + 1)) (Sp i) = y m i :=
  IntegralCMStage.exists_tateDivisionTower_at_mark
    ((ERH.canonicalCMStage P s).toIntegralCMStage P s) p τ

/-- **Canonical-stage unramified arbitrary-nonzero-section division tower & exact `rowCost dbar 1`
Raynaud radii on `ERH.canonicalCMStage P s` (`EF-PLAN-002 M0`).** -/
theorem canonicalCMStage_exists_unramified_tateDivisionRadii_at_mark
    (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr kBase) (hp_d : p ≠ P.d)
    (τ : InfinitePlace (P.E s)) :
    let G := (ERH.canonicalCMStage P s).toIntegralCMStage P s
    letI := G.action
    let R := embValRing (p := p)
    let A := (Over.pullback (integralBase (ERH.canonicalCMStageField P s).val.toRingHom p)).obj
      G.principal.group
    let w := placeOfEmb (ιₚ.comp (Φ τ))
    let dbar : ℕ → ℕ := fun n ↦ if n ∉ P.frobExitSet s p τ then 1 else 0
    ∀ (ι : Type) [Fintype ι] (U : A.left.Opens) (z : ι → Γ(A.left, U)),
      IsEtaleChart A.hom U z →
      ∀ (Y : specOver R (MvPowerSeries ι R) ⟶ A)
        (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
        let S (a : 𝓞 (P.E s)) i :=
          ((formalOrderPullback hY (valRingCp p) a) (MvPowerSeries.X i)).map (valRingCp p).subtype
        ∃ (r : ℕ+) (H : Fin r → MvPowerSeries ι (valRingCp p)),
          Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p ^ (r : ℕ) ∧
          ∀ (x : specOver R R ⟶ A), (∀ a ∈ w.asIdeal, a • x = 0) → x ≠ 0 →
            ∃ v : ℕ → ι → ℂ_[p], (∀ m i, ‖v m i‖ < 1) ∧ v 0 = 0 ∧
              (∀ m i, Tate.Evaluation.eval (v (m + 1)) (S p i) = v m i) ∧
              (∀ (a : 𝓞 (P.E s)), a ∈ w.asIdeal → ∀ i, Tate.Evaluation.eval (v 1) (S a i) = 0) ∧
              ∀ i : Fin r, ‖Tate.Evaluation.eval (v 1) ((H i).map (valRingCp p).subtype)‖ =
                (p : ℝ) ^ (-(New.CarryWeight.radius p r (rowCost dbar 1) i.val : ℝ)) :=
  IntegralCMStage.exists_unramified_tateDivisionRadii_at_mark
    ((ERH.canonicalCMStage P s).toIntegralCMStage P s) p hp_q1 hp_discr hp_d τ

/-- **Overfield canonical-stage unramified arbitrary-nonzero-section division tower & exact
`rowCost dbar 1` Raynaud radii on `ERH.canonicalCMStageOver P s M hM` (`EF-PLAN-002 M0`).** -/
theorem canonicalCMStageOver_exists_unramified_tateDivisionRadii_at_mark
    (s : ℕ) (M : IntermediateField ℚ ℂ) [NumberField M] (hM : ERH.canonicalCMStageField P s ≤ M)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr kBase) (hp_d : p ≠ P.d)
    (τ : InfinitePlace (P.E s)) :
    let G := (ERH.canonicalCMStageOver P s M hM).toIntegralCMStage P s
    letI := G.action
    let R := embValRing (p := p)
    let A := (Over.pullback (integralBase M.val.toRingHom p)).obj G.principal.group
    let w := placeOfEmb (ιₚ.comp (Φ τ))
    let dbar : ℕ → ℕ := fun n ↦ if n ∉ P.frobExitSet s p τ then 1 else 0
    ∀ (ι : Type) [Fintype ι] (U : A.left.Opens) (z : ι → Γ(A.left, U)),
      IsEtaleChart A.hom U z →
      ∀ (Y : specOver R (MvPowerSeries ι R) ⟶ A)
        (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
        let S (a : 𝓞 (P.E s)) i :=
          ((formalOrderPullback hY (valRingCp p) a) (MvPowerSeries.X i)).map (valRingCp p).subtype
        ∃ (r : ℕ+) (H : Fin r → MvPowerSeries ι (valRingCp p)),
          Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p ^ (r : ℕ) ∧
          ∀ (x : specOver R R ⟶ A), (∀ a ∈ w.asIdeal, a • x = 0) → x ≠ 0 →
            ∃ v : ℕ → ι → ℂ_[p], (∀ m i, ‖v m i‖ < 1) ∧ v 0 = 0 ∧
              (∀ m i, Tate.Evaluation.eval (v (m + 1)) (S p i) = v m i) ∧
              (∀ (a : 𝓞 (P.E s)), a ∈ w.asIdeal → ∀ i, Tate.Evaluation.eval (v 1) (S a i) = 0) ∧
              ∀ i : Fin r, ‖Tate.Evaluation.eval (v 1) ((H i).map (valRingCp p).subtype)‖ =
                (p : ℝ) ^ (-(New.CarryWeight.radius p r (rowCost dbar 1) i.val : ℝ)) :=
  IntegralCMStage.exists_unramified_tateDivisionRadii_at_mark
    ((ERH.canonicalCMStageOver P s M hM).toIntegralCMStage P s) p hp_q1 hp_discr hp_d τ

end CoordFrameFieldTransport

/-! ### 12. Direct `EF-PLAN-002 M1` (`ERH.JointStageRealization`) Discharge of `hU0_all`, `HasCMCartierBounds`, & `HasCubicalFrameAt` -/

section JointStageRealizationCubicalBridge

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space
  New.Variety New.MarkedFrame ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
  ERH.ThetaModel
open scoped Classical Topology MonoidalCategory

/-- **Unconditional `constantCoeff R.model.U = 1` on any frozen `M1` `ERH.JointStageRealization P s`**
(directly from `R.U_reads 0` and `R.origin_landsIn` + `R.originOpen_le_line`). -/
theorem JointStageRealization.constantCoeff_U_eq_one {s : ℕ}
    (R : ERH.JointStageRealization P s) :
    MvPowerSeries.constantCoeff R.model.U = 1 := by
  let G := ERH.canonicalCMStageOver P s R.chartField R.le_chartField
  have hi₀ : LandsIn (G.chart.point 0) (G.principal.line.opens R.originChartIdx) := by
    let : ModuleObj ℤ G.principal.group := New.instModuleObjInt
    have hH_c := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase R.chartField.val.toRingHom)
      (A := G.principal.group)
    have h0_eq : G.chart.point 0 =
        complexBase R.chartField.val.toRingHom ≫
          (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶ G.principal.group).left := by
      have h1 : G.chart.point 0 =
          (0 : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶
            (Over.pullback (complexBase R.chartField.val.toRingHom)).obj G.principal.group).left ≫
            ((Over.mapPullbackAdj (complexBase R.chartField.val.toRingHom)).counit.app
              G.principal.group).left := by
        have hpt := complexPointEquiv_left (M := G.principal.model G.parallelogram) hH_c
          (G.uniformisation.expMap 0)
        rw [map_zero] at hpt
        change ((complexPointEquiv (M := G.principal.model G.parallelogram) hH_c)
          (G.uniformisation.expMap 0)).left = _
        rw [map_zero]
        exact hpt
      have h2 := hH_c.pullSection_comp (0 : 𝟙_ _ ⟶ G.principal.group)
      rw [map_zero] at h2
      exact h1.trans h2
    exact (h0_eq ▸ R.origin_landsIn.comp _).mono R.originOpen_le_line
  have h2 : PowerSeries.constantCoeff
      (MvPowerSeries.rename (fun _ : P.Φ s ↦ ())
        (MvPowerSeries.rescale (0 : P.Φ s → ℂ) (R.model.U.map R.model.K.val.toRingHom))) =
      MvPowerSeries.constantCoeff (R.model.U.map R.model.K.val.toRingHom) := by
    simp [PowerSeries.constantCoeff]
  have he' := congrArg PowerSeries.constantCoeff (R.U_reads 0)
  rw [h2, MvPowerSeries.constantCoeff_map] at he'
  have hnz : G.chart.basis 0 R.originChartIdx ≠ 0 := G.chart.nonzero 0 R.originChartIdx hi₀
  have hU₀C : R.model.K.val (MvPowerSeries.constantCoeff R.model.U) = 1 := by
    change R.model.K.val.toRingHom (MvPowerSeries.constantCoeff R.model.U) = 1
    rw [he']
    have harg : (fun c : ℂ ↦
        G.chart.basis (fun y : P.Φ s × Unit ↦ R.model.s_upper y.1 * (c * (0 : P.Φ s → ℂ) y.1))
            R.originChartIdx /
          G.chart.basis 0 R.originChartIdx) =
        fun _ : ℂ ↦ (1 : ℂ) := funext fun c ↦ by
      have h0 : (fun y : P.Φ s × Unit ↦ R.model.s_upper y.1 * (c * (0 : P.Φ s → ℂ) y.1)) = 0 := by
        ext; simp
      rw [h0, div_self hnz]
    rw [harg, taylorAtZero_const, PowerSeries.constantCoeff_C]
  exact R.model.K.val.injective (hU₀C.trans (map_one _).symm)

/-- **Unconditional unit vacuum constant `hU0_all` on any frozen `M1` `ERH.JointStageRealization P s`
at EVERY prime `p` (including `p = 2` and ramified primes)!** -/
theorem JointStageRealization.norm_constantCoeff_U_eq_one {s : ℕ}
    (R : ERH.JointStageRealization P s) (p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    ‖(New.ιₚ (R.model.K.val (MvPowerSeries.constantCoeff R.model.U)) : ℂ_[p])‖ = 1 := by
  rw [JointStageRealization.constantCoeff_U_eq_one R, map_one, map_one, norm_one]

/-- **Prime-by-prime unramified-odd `HasCMCartierBounds` on a frozen `M1` `ERH.JointStageRealization P s`
(ZERO `[HasProjEmbedding]`!):** restricted strictly to a single odd prime `p ≥ 3` that is **unramified
in `P.E s`** (`hu`), where `(hX_int, hX_det)` holds and is supplied prime-by-prime by `carbon-8`'s
`R.norm_det_jacobian_eq_one_of_not_dvd_discr` (NEVER applied at ramified primes `p ∣ discr (P.E s)`
or `p = 2`, where `hX_det` fails by the stage discriminant identity). -/
theorem JointStageRealization.hasCMCartierBounds_of_unramified_odd {s p : ℕ}
    [Fact p.Prime] [New.PadicPlace p]
    (hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (hp3 : 3 ≤ p) (R : ERH.JointStageRealization P s)
    (hX_int : ∀ τ τ' : P.Φ s, ‖New.ιₚ (R.model.K.val (MvPowerSeries.coeff (Finsupp.single τ' 1)
      (R.model.X τ)))‖ ≤ 1)
    (hX_det : ‖New.ιₚ (R.model.K.val (Matrix.of fun τ τ' : P.Φ s ↦
      MvPowerSeries.coeff (Finsupp.single τ' 1) (R.model.X τ)).det)‖ = 1) :
    R.model.HasCMCartierBounds hu := by
  let S := ERH.canonicalCMStageOver P s R.chartField R.le_chartField
  let powers := S.hasMarkedThetaPowers P s
  let par := S.principal.parallelogramLaw_of_markedThetaPowers P s S.uniformisation S.lattice powers
  have hchart_eq := S.chart_eq_signedCharts_of_hasMarkedThetaPowers P s
  refine HasCMCartierBounds.of_markedStage_globalEtaleChart (hu := hu) R.model hp3 S par powers
    R.originChartIdx R.originOpen R.originOpen_isAffine R.originOpen_le_line
    R.originCoords R.originCoords_isEtale R.origin_landsIn ?_ ?_ hX_int hX_det
  · intro v
    rw [hchart_eq]
    simpa [alongLine, mul_left_comm] using R.U_reads v
  · intro j v
    rw [hchart_eq]
    simpa [alongLine, mul_left_comm] using R.X_reads j v

/-- **Prime-by-prime unramified-odd `HasCubicalFrameAt R.model p` on a frozen `M1`
`ERH.JointStageRealization P D.towerExp` (ZERO `[HasProjEmbedding]`!):** restricted strictly to a
single odd prime `p ≥ 3` that is **unramified in `P.E D.towerExp`** (`hu`, where `(hX_int, hX_det)`
is supplied prime-by-prime by `carbon-8`'s `R.norm_det_jacobian_eq_one_of_not_dvd_discr`).
At ramified/bad primes (`p ∈ insert P.d P.q₀.primeFactors`, incl. `p = 2`, `p = P.d`, `p ∣ discr (P.E s)`),
`hX_det` is FALSE and NEVER used: `HasCubicalFrameAt` at all primes comes with ZERO `(hX_int, hX_det)`
via `OffLevelPrincipalChart.JointStageRealization.exists_principalOffLevelLocalChart_of_projEmbedding_three`
+ `MarkedStageCubicalFrame.hasCubicalFrameAt_and_endomorphisms_of_principalOffLevelLocalChart`. -/
theorem JointStageRealization.hasCubicalFrameAt_of_unramified_odd {D : New.Data P} {p : ℕ}
    [Fact p.Prime] [New.PadicPlace p]
    (hu : ∀ w : FinPlace (P.E D.towerExp), (p : 𝓞 (P.E D.towerExp)) ∈ w.asIdeal →
      w.asIdeal.ramificationIdx ℤ = 1)
    (hp3 : 3 ≤ p) (R : ERH.JointStageRealization P D.towerExp)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))).det‖ = 1) :
    HasCubicalFrameAt (D := D) R.model p := by
  let S := ERH.canonicalCMStageOver P D.towerExp R.chartField R.le_chartField
  let K₀ := R.chartField
  let M := R.model
  let powers := S.hasMarkedThetaPowers P D.towerExp
  let par := S.principal.parallelogramLaw_of_markedThetaPowers P D.towerExp S.uniformisation
    S.lattice powers
  let D₀ := S.principal
  let G := D₀.model par
  let : ModuleObj ℤ D₀.group := New.instModuleObjInt
  let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj D₀.group
  let U := principalCartierUniformisation D₀ S.uniformisation p
  let β := New.Parameters.embValRingToValRingCp (p := p)
  have hβ := New.Parameters.embValRingToValRingCp_spec (p := p)
  let π_counit := (Over.mapPullbackAdj (integralBase K₀.val.toRingHom p)).counit.app D₀.group
  let π_int : A.left ⟶ D₀.group.left := π_counit.left
  have : IsAffineHom π_int :=
    MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback D₀.group.hom (integralBase K₀.val.toRingHom p)).flip
      inferInstance
  let V : A.left.Opens := π_int ⁻¹ᵁ R.originOpen
  have hV : IsAffineOpen V := R.originOpen_isAffine.preimage π_int
  let z : D.Φ → Γ(A.left, V) := pullChart π_counit R.originCoords
  have hH_c := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase K₀.val.toRingHom) (A := D₀.group)
  have hH_i := Variety.isGroupBaseChange_counit (O := ℤ) (integralBase K₀.val.toRingHom p) (A := D₀.group)
  have hz : IsEtaleChart A.hom V z := R.originCoords_isEtale.baseChange hH_i
  have hzero_pi : (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left ≫ π_int =
      integralBase K₀.val.toRingHom p ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ D₀.group).left := by
    have h := hH_i.pullSection_comp (0 : 𝟙_ _ ⟶ D₀.group)
    rw [map_zero] at h
    exact h
  have hzero : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V :=
    landsIn_preimage.mpr (hzero_pi ▸ R.origin_landsIn.comp _)
  have hi₀_int : LandsIn (integralZero (A := A) β ≫
      ((Over.mapPullbackAdj (integralBase K₀.val.toRingHom p)).counit.app D₀.group).left)
      (G.line.opens R.originChartIdx) :=
    (landsIn_preimage.mp (hzero.comp _)).mono R.originOpen_le_line
  -- Build the Taylor point `x` on `A` at scale `M.s_upper` and prove `chartParam z β x = M.X.map`.
  let lin_s : (D.Φ → ℂ) →L[ℂ] (D.Φ → ℂ) :=
    ContinuousLinearMap.pi fun τ ↦ M.s_upper τ • ContinuousLinearMap.proj (R := ℂ) τ
  have hhol_s : HolomorphicAt (fun w : D.Φ → ℂ ↦ atGeneric U.expMap (M.s_upper * w)) 0 := by
    have hfun : (fun w : D.Φ → ℂ ↦ atGeneric U.expMap (M.s_upper * w)) =
        fun w ↦ atGeneric U.expMap (lin_s w) := funext fun _ ↦ rfl
    rw [hfun]
    have h0 : lin_s 0 = 0 := map_zero lin_s
    have hU0 : HolomorphicAt (fun w ↦ atGeneric U.expMap w) (lin_s 0) := by
      rw [h0]; exact U.holomorphicAt 0
    exact hU0.comp (lin_s.analyticAt 0)
  obtain ⟨x, hx⟩ := exists_isTaylorPoint (fun w ↦ atGeneric U.expMap (M.s_upper * w)) hhol_s
  let c₀ (τ : D.Φ) : embValRing (p := p) :=
    PointFn.ofSection (z τ) (CommRingCat.of (embValRing (p := p)))
      (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left
  have hle_top : V ≤ A.hom ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
  let s_const (τ : D.Φ) : Γ(A.left, V) :=
    A.hom.appLE ⊤ V hle_top
      ((Scheme.ΓSpecIso (CommRingCat.of (embValRing (p := p)))).inv (c₀ τ))
  let z_c (τ : D.Φ) : Γ(A.left, V) := z τ - s_const τ
  let gX (τ : D.Φ) : PointFn A.left := PointFn.ofSection (z_c τ)
  have hgX_reg (τ : D.Φ) : (gX τ).IsRegularOn V := PointFn.isRegularOn_ofSection (z_c τ)
  have hofSec_sub {R' : CommRingCat} (s₁ s₂ : Γ(A.left, V)) {q : Spec R' ⟶ A.left} (hq : LandsIn q V) :
      PointFn.ofSection (s₁ - s₂) R' q = PointFn.ofSection s₁ R' q - PointFn.ofSection s₂ R' q := by
    have _ := hq; simp [PointFn.ofSection]
  obtain ⟨j_fc, _, hj_fc⟩ := IsGroupBaseChange.exists_factorThrough hH_i hH_c
    ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := p)) ≫
      integralBase K₀.val.toRingHom p = complexBase K₀.val.toRingHom)
  let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp) (σ := K₀.val.toRingHom)
    (M := G) S.uniformisation S.lattice D₀.isSection (powers.signedDivisor S.lattice par)
  have hchart_eq : C_sc = S.chart := S.chart_eq_signedCharts_of_hasMarkedThetaPowers P D.towerExp
  have hpt_eq (w : D.Φ → ℂ) : atGeneric U.expMap w ≫ π_int = C_sc.point (fun y ↦ w y.1) := by
    rw [principalCartierUniformisation_generic D₀ S.uniformisation hj_fc, Category.assoc]
    change (S.uniformisation.expMap fun i ↦ w i.1).left ≫
      (j_fc.left ≫ ((Over.mapPullbackAdj (integralBase K₀.val.toRingHom p)).counit.app D₀.group).left) = _
    rw [hj_fc]; rfl
  have h0V_at0 : LandsIn (atGeneric U.expMap 0) V := by
    rw [atGeneric_expMap_zero]; exact hzero.comp _
  have hconst_eval (τ : D.Φ) {R' : CommRingCat} (q : Spec R' ⟶ A.left) (hq : LandsIn q V)
      (φ : embValRing (p := p) →+* R') (hφ : q ≫ A.hom = Spec.map (CommRingCat.ofHom φ)) :
      PointFn.ofSection (s_const τ) R' q = φ (c₀ τ) := by
    dsimp only [s_const]
    have h1 := PointFn.ofSection_appLE A.hom hle_top
      ((Scheme.ΓSpecIso (CommRingCat.of (embValRing (p := p)))).inv (c₀ τ)) hq
    rw [h1, hφ]
    simp only [PointFn.ofSection, landsIn_top, ↓reduceDIte]
    exact congrArg (fun f : CommRingCat.of (embValRing (p := p)) ⟶ R' ↦ f (c₀ τ))
      (by simp :
        (Scheme.ΓSpecIso (CommRingCat.of (embValRing (p := p)))).inv ≫
          (Spec.map (CommRingCat.ofHom φ)).appTop ≫ (Scheme.ΓSpecIso R').hom = CommRingCat.ofHom φ)
  have hsec_at0 (τ : D.Φ) :
      algebraMap (embValRing (p := p)) ℂ (c₀ τ) =
        PointFn.ofSection (R.originCoords τ) (CommRingCat.of ℂ) (C_sc.point 0) := by
    have h1 := PointFn.isRegularOn_ofSection (z τ)
      (CommRingCat.ofHom (algebraMap (embValRing (p := p)) ℂ))
      (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left hzero
    have h0_eq : Spec.map (CommRingCat.ofHom (algebraMap (embValRing (p := p)) ℂ)) ≫
        (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left =
        atGeneric U.expMap 0 := (atGeneric_expMap_zero U).symm
    rw [h0_eq] at h1
    rw [show algebraMap (embValRing (p := p)) ℂ (c₀ τ) =
        PointFn.ofSection (z τ) (CommRingCat.of ℂ) (atGeneric U.expMap 0) from h1.symm]
    dsimp only [z]
    rw [ofSection_pull (p := π_counit) (R.originCoords τ) _ (atGeneric U.expMap 0), hpt_eq 0]
    rfl
  have hgX_eval (τ : D.Φ) (w : D.Φ → ℂ) (hw : LandsIn (atGeneric U.expMap w) V) :
      gX τ (CommRingCat.of ℂ) (atGeneric U.expMap w) =
        PointFn.ofSection (R.originCoords τ) (CommRingCat.of ℂ) (C_sc.point (fun y ↦ w y.1)) -
          PointFn.ofSection (R.originCoords τ) (CommRingCat.of ℂ) (C_sc.point 0) := by
    change PointFn.ofSection (z τ - s_const τ) (CommRingCat.of ℂ) (atGeneric U.expMap w) = _
    rw [hofSec_sub (z τ) (s_const τ) hw]
    have hz_w : PointFn.ofSection (z τ) (CommRingCat.of ℂ) (atGeneric U.expMap w) =
        PointFn.ofSection (R.originCoords τ) (CommRingCat.of ℂ) (C_sc.point (fun y ↦ w y.1)) := by
      dsimp only [z]
      rw [ofSection_pull (p := π_counit) (R.originCoords τ) _ (atGeneric U.expMap w), hpt_eq w]
    have hbase_w : atGeneric U.expMap w ≫ A.hom =
        Spec.map (CommRingCat.ofHom (algebraMap (embValRing (p := p)) ℂ)) :=
      Over.w (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫ U.expMap w)
    rw [hz_w, hconst_eval τ (atGeneric U.expMap w) hw (algebraMap (embValRing (p := p)) ℂ) hbase_w, hsec_at0]
  have h0V' : LandsIn (atGeneric U.expMap (M.s_upper * 0)) V := by rw [mul_zero]; exact h0V_at0
  have hgX_eq (τ : D.Φ) : (M.X τ).map M.K.val.toRingHom = gX τ _ x := by
    apply mvPowerSeries_eq_of_forall_line
    intro v
    change alongLine v ((M.X τ).map M.K.val.toRingHom) = alongLine v (gX τ _ x)
    have hX_line : alongLine v ((M.X τ).map M.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (R.originCoords τ) (CommRingCat.of ℂ)
              (C_sc.point (fun y ↦ c * (M.s_upper y.1 * v y.1))) -
            PointFn.ofSection (R.originCoords τ) (CommRingCat.of ℂ) (C_sc.point 0)) := by
      rw [hchart_eq]; simpa [alongLine, mul_left_comm] using R.X_reads τ v
    rw [hX_line, (hx h0V').2 (gX τ) (hgX_reg τ) v]
    apply taylorAtZero_eq_of_germ
    have hnear := (hhol_s (hgX_reg τ) h0V').1
    have hcont : Continuous (fun c : ℂ ↦ c • v) := continuous_id.smul continuous_const
    have ht : Filter.Tendsto (fun c : ℂ ↦ c • v) (𝓝 0) (𝓝 0) := by simpa using hcont.tendsto 0
    filter_upwards [ht.eventually hnear] with c hc
    rw [hgX_eval τ _ hc]
    congr 1
    exact congrArg (PointFn.ofSection (R.originCoords τ) (CommRingCat.of ℂ))
      (congrArg C_sc.point (funext fun ⟨y, ⟨⟩⟩ ↦ by simp [mul_left_comm]))
  have hx_hom : x ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := D.Φ) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ)) := by
    have hx_comp := hx.comp_hom A.hom
    have hconst (w : D.Φ → ℂ) :
        atGeneric U.expMap (M.s_upper * w) ≫ A.hom = ValuativeArc.genericPt (O := embValRing (p := p)) :=
      Over.w (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫ U.expMap (M.s_upper * w))
    have htriv : IsTaylorPoint (fun w : D.Φ → ℂ ↦ atGeneric U.expMap (M.s_upper * w) ≫ A.hom)
        (specMap ((MvPowerSeries.C (σ := D.Φ) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ))) := by
      intro U' hU'
      refine ⟨?_, fun g hg v ↦ ?_⟩
      · apply New.MarkedFrame.landsIn_of_constantCoeff
        have hc : specMap (MvPowerSeries.constantCoeff (σ := D.Φ) (R := ℂ)) ≫
            specMap ((MvPowerSeries.C (σ := D.Φ) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ)) =
            ValuativeArc.genericPt (O := embValRing (p := p)) := by
          change Spec.map _ ≫ Spec.map _ = Spec.map _
          rw [← Spec.map_comp]
          exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp))
        rw [hc]; exact (hconst 0) ▸ hU'
      · have h1 := hg (CommRingCat.ofHom (MvPowerSeries.C (σ := D.Φ) (R := ℂ)))
          (ValuativeArc.genericPt (O := embValRing (p := p))) ((hconst 0) ▸ hU')
        have heq_m : specMap ((MvPowerSeries.C (σ := D.Φ) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ)) =
            specMap (MvPowerSeries.C (σ := D.Φ) (R := ℂ)) ≫ ValuativeArc.genericPt (O := embValRing (p := p)) := by
          change Spec.map _ = Spec.map _ ≫ Spec.map _; rw [← Spec.map_comp]; rfl
        rw [heq_m, h1]
        simp_rw [hconst]
        change alongLine v (MvPowerSeries.C _) = taylorAtZero (fun _ ↦ _)
        rw [taylorAtZero_const]
        simp [alongLine, rescale_eq_subst, subst_C]
        rfl
    exact hx_comp.unique htriv
  have hchart_eq_X (τ : D.Φ) :
      chartParam z β x τ = (M.X τ).map (ιₚ.comp M.K.val.toRingHom) := by
    have hxV : LandsIn x V := (hx h0V').1
    have hgX_x : gX τ _ x = PointFn.ofSection (z τ) _ x -
        MvPowerSeries.C (algebraMap (embValRing (p := p)) ℂ (c₀ τ)) := by
      change PointFn.ofSection (z τ - s_const τ) _ x = _
      rw [hofSec_sub (z τ) (s_const τ) hxV,
        hconst_eval τ x hxV ((MvPowerSeries.C (σ := D.Φ) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ)) hx_hom]
      rfl
    have hc_beta : PointFn.ofSection (z τ) _ (integralZero (A := A) β) = β (c₀ τ) :=
      PointFn.isRegularOn_ofSection (z τ) (CommRingCat.ofHom β) _ hzero
    rw [← MvPowerSeries.map_map, hgX_eq τ, hgX_x, map_sub, map_C, ← hβ (c₀ τ)]
    dsimp only [chartParam]
    rw [hc_beta]
  have htan' (i j : D.Φ) : ‖coeff (Finsupp.single j 1) (chartParam z β x i)‖ ≤ 1 := by
    rw [hchart_eq_X i]; exact hX_int i j
  have hdet' : ‖(Matrix.of fun i j : D.Φ ↦ coeff (Finsupp.single j 1) (chartParam z β x i)).det‖ = 1 := by
    have hmat_eq : (Matrix.of fun i j : D.Φ ↦ coeff (Finsupp.single j 1) (chartParam z β x i)) =
        Matrix.of fun i j : D.Φ ↦ coeff (Finsupp.single j 1) ((M.X i).map (ιₚ.comp M.K.val.toRingHom)) := by
      ext i j; simp [hchart_eq_X i]
    rw [hmat_eq]; exact hX_det
  -- Step 1: Formal group (`HasIntegralAddition Z_T`) + linear change `L_J` + `hread`.
  obtain ⟨T, Z_T, Z₀, L_J, _, _, hT₀, _, hZ_T₀, hTZ, hZT, hZ₀_zero, hT₀Z₀, _,
    hLJ₀, _, hLJ_def, hX_eq_LJ_T, hZ_T_from_Z₀, hadd, _, _, _, hread⟩ :=
    exists_formalGroup_and_cartier_of_gl_etaleChart hu S M.s_upper hV hz hzero x hx htan' hdet'
  -- Step 2: Matched triple point `(q, t₃)` + `HasIntegralCube Z_T u`.
  obtain ⟨hi₀, q, t₃, hq, hqj, ht₃, hmatch⟩ :=
    exists_matchedTriplePoint_of_etaleChart S par powers M.s_upper hV hz hzero x hx
      R.originChartIdx hi₀_int
  have hU₀ : constantCoeff M.U = 1 := JointStageRealization.constantCoeff_U_eq_one R
  let uC : (MvPowerSeries D.Φ ℂ)ˣ :=
    (MvPowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [constantCoeff_map, hU₀, map_one]; exact isUnit_one) :
      IsUnit (M.U.map M.K.val.toRingHom)).unit
  have huC_val : uC.val = M.U.map M.K.val.toRingHom := IsUnit.unit_spec _
  let u : (MvPowerSeries D.Φ ℂ_[p])ˣ := Units.map (MvPowerSeries.map ιₚ).toMonoidHom uC
  have hu_val : u.val = M.U.map (ιₚ.comp M.K.val.toRingHom) := by
    change (uC.val).map ιₚ = _
    rw [huC_val, MvPowerSeries.map_map]
  have hu_norm : u.val =
      MvPowerSeries.C (MvPowerSeries.constantCoeff (M.U.map (ιₚ.comp M.K.val.toRingHom)))⁻¹ *
        M.U.map (ιₚ.comp M.K.val.toRingHom) := by
    rw [hu_val, MvPowerSeries.constantCoeff_map, hU₀, map_one, inv_one, map_one, one_mul]
  let A_lin : (D.Φ → ℂ) →ₗ[ℂ] (InfinitePlace (P.E D.towerExp) × Unit → ℂ) :=
    { toFun := fun v j ↦ M.s_upper j.1 * v j.1
      map_add' := fun v w ↦ by ext j; simp [mul_add]
      map_smul' := fun c v ↦ by ext j; simp [mul_left_comm] }
  have hU_line : ∀ v, alongLine v uC.val =
      taylorAtZero (fun c : ℂ ↦ C_sc.basis (c • A_lin v) R.originChartIdx /
        C_sc.basis 0 R.originChartIdx) := fun v ↦ by
    rw [huC_val, hchart_eq]
    have hsm : ∀ c : ℂ, c • A_lin v = fun y : D.Φ × Unit ↦ M.s_upper y.1 * (c * v y.1) := fun c ↦ by
      ext y; simp [A_lin, mul_left_comm]
    simp_rw [hsm]
    exact R.U_reads v
  have hcube₀ : ERH.CubicalMultiplication.HasIntegralCube Z₀ hZ₀_zero u :=
    C_sc.hasIntegralCube_of_markedPoints Z₀ hZ₀_zero hp3 par R.originChartIdx hi₀ A_lin uC
      hU_line q hq hqj t₃ ht₃ (hmatch Z₀ hZ₀_zero hT₀Z₀)
  have hcube : ERH.CubicalMultiplication.HasIntegralCube Z_T hZ_T₀ u :=
    ERH.hasIntegralCube_of_integralEquiv Z₀ Z_T hZ₀_zero hZ_T₀ L_J hLJ₀ hZ_T_from_Z₀ u hcube₀
  -- Step 3: Integral symmetry `(scalarFrame Z_T hZ_T₀ u (-1) / multipleFrame Z_T hZ_T₀ u 1).val ∈ seriesToCp.range`.
  obtain ⟨hu₀, ⟨h_sym, hh_sym0, hh_sym⟩, -⟩ :=
    exists_sym_and_rosati_of_markedStage S par powers M.s_upper x hx R.originChartIdx hi₀_int uC
      (fun v ↦ hU_line v) Z_T hZ_T₀ hread
  have hsym_mem : (ERH.CubicalMultiplication.scalarFrame Z_T hZ_T₀ u (-1) /
      ERH.CubicalMultiplication.multipleFrame Z_T hZ_T₀ u 1).val ∈
      (New.seriesToCp (p := p) (σ := D.Φ)).range := by
    have hh_sym_unit : IsUnit h_sym :=
      MvPowerSeries.isUnit_iff_constantCoeff.2 (hh_sym0 ▸ isUnit_one)
    refine ⟨hh_sym_unit.unit⁻¹.val, ?_⟩
    have hlog0 : MvPowerSeries.constantCoeff (mvLogOf u.val) = 0 := New.constantCoeff_mvLogOf hu₀
    have hL_one : MvPowerSeries.rescale (fun τ : D.Φ ↦ (ιₚ (Φ τ ((1 : 𝓞 (P.E D.towerExp)) : P.E D.towerExp)) : ℂ_[p]))
        (mvLogOf u.val) = mvLogOf u.val := by
      have h1 : (fun τ : D.Φ ↦ (ιₚ (Φ τ ((1 : 𝓞 (P.E D.towerExp)) : P.E D.towerExp)) : ℂ_[p])) = 1 := by
        ext τ; simp
      rw [h1]
      ext a
      rw [MvPowerSeries.coeff_rescale]
      simp
    have hL_neg : MvPowerSeries.rescale (fun τ : D.Φ ↦ (ιₚ (Φ τ ((-1 : 𝓞 (P.E D.towerExp)) : P.E D.towerExp)) : ℂ_[p]))
        (mvLogOf u.val) = MvPowerSeries.rescale (fun _ : D.Φ ↦ (-1 : ℂ_[p])) (mvLogOf u.val) := by
      congr 1; ext τ; simp
    have hneg0 : MvPowerSeries.constantCoeff
        (MvPowerSeries.rescale (fun _ : D.Φ ↦ (-1 : ℂ_[p])) (mvLogOf u.val)) = 0 := by
      rw [New.Raynaud.constantCoeff_rescale_mv, hlog0]
    have hsub0 : MvPowerSeries.constantCoeff
        (mvLogOf u.val - MvPowerSeries.rescale (fun _ : D.Φ ↦ (-1 : ℂ_[p])) (mvLogOf u.val)) = 0 := by
      rw [map_sub, hlog0, hneg0, sub_zero]
    have hexp_mul :
        New.expSubst (mvLogOf u.val - MvPowerSeries.rescale (fun _ : D.Φ ↦ (-1 : ℂ_[p])) (mvLogOf u.val)) *
          New.expSubst (MvPowerSeries.rescale (fun _ : D.Φ ↦ (-1 : ℂ_[p])) (mvLogOf u.val)) =
        u.val := by
      rw [← New.expSubst_add _ hsub0 hneg0, sub_add_cancel, New.expSubst_mvLogOf hu₀]
    have hexp_neg : New.expSubst (MvPowerSeries.rescale (fun _ : D.Φ ↦ (-1 : ℂ_[p])) (mvLogOf u.val)) =
        MvPowerSeries.rescale (fun _ : D.Φ ↦ (-1 : ℂ_[p])) u.val := by
      rw [← New.Raynaud.rescale_expSubst _ hlog0, New.expSubst_mvLogOf hu₀]
    have hZ_sub := congrArg (MvPowerSeries.subst Z_T) hexp_mul
    rw [MvPowerSeries.subst_mul (MvPowerSeries.hasSubst_of_constantCoeff_zero hZ_T₀), hexp_neg] at hZ_sub
    dsimp only at hh_sym
    rw [hL_one, hL_neg] at hh_sym
    rw [hh_sym] at hZ_sub
    have hsc_eq : (MvPowerSeries.rescale (fun _ : D.Φ ↦ (-1 : ℂ_[p])) u.val).subst Z_T =
        (ERH.CubicalMultiplication.scalarFrame Z_T hZ_T₀ u (-1)).val := by
      rw [ERH.CubicalMultiplication.scalarFrame_val, MvPowerSeries.rescale_eq_subst,
        MvPowerSeries.subst_comp_subst_apply
          (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp)
          (MvPowerSeries.hasSubst_of_constantCoeff_zero hZ_T₀)]
      congr 1
      funext i
      change ((-1 : ℂ_[p]) • MvPowerSeries.X i).subst Z_T = (-1 : ℂ_[p]) • Z_T i
      rw [MvPowerSeries.subst_smul (MvPowerSeries.hasSubst_of_constantCoeff_zero hZ_T₀),
        MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hZ_T₀)]
    have hmul_eq : u.val.subst Z_T = (ERH.CubicalMultiplication.multipleFrame Z_T hZ_T₀ u 1).val := by
      rw [ERH.CubicalMultiplication.multipleFrame_val]
      simp
    rw [hsc_eq, hmul_eq] at hZ_sub
    have hinv_sym : New.seriesToCp hh_sym_unit.unit⁻¹.val * New.seriesToCp h_sym = 1 := by
      have h1 : hh_sym_unit.unit⁻¹.val * h_sym = 1 := by simp
      rw [← map_mul, h1, map_one]
    have hstep := congrArg (fun w ↦ New.seriesToCp hh_sym_unit.unit⁻¹.val * w *
      (ERH.CubicalMultiplication.multipleFrame Z_T hZ_T₀ u 1)⁻¹.val) hZ_sub
    rw [← mul_assoc (New.seriesToCp hh_sym_unit.unit⁻¹.val), hinv_sym, one_mul,
      mul_assoc (New.seriesToCp hh_sym_unit.unit⁻¹.val), Units.mul_inv, mul_one] at hstep
    simpa [div_eq_mul_inv] using hstep.symm
  -- Step 4: `Cubical.CubicalFrame (valRingCp p) u.val T` via `cubicalFrame_of_chart`.
  have hfr_T : Cubical.CubicalFrame (New.valRingCp p) u.val T :=
    ERH.CubicalMultiplication.cubicalFrame_of_chart Z_T T hZ_T₀ hT₀ hZT hTZ u hu₀ hadd hcube hsym_mem
  -- Step 5: Transport from `T` to `X := (M.X τ).map _` via `L_J_inv` & `cubicalFrame_of_integralCoordChange`!
  have hLJ_det : IsUnit (jacobianMatrix L_J).det := by
    have hmat_LJ : (jacobianMatrix L_J).map (New.valRingCp p).subtype =
        Matrix.of fun i j : D.Φ ↦ coeff (Finsupp.single j 1) (chartParam z β x i) := by
      ext i j
      simp only [Matrix.map_apply, jacobianMatrix, Matrix.of_apply, hLJ_def i, map_sum,
        MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff,
        and_true, mul_ite, mul_one, mul_zero]
      rw [← map_sum, Finset.sum_eq_single j (fun k _ hk ↦ by simp [Ne.symm hk])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
      rfl
    have hdet_norm : ‖((jacobianMatrix L_J).det : ℂ_[p])‖ = 1 := by
      change ‖(New.valRingCp p).subtype (jacobianMatrix L_J).det‖ = 1
      rw [RingHom.map_det]
      change ‖((jacobianMatrix L_J).map (New.valRingCp p).subtype).det‖ = 1
      rw [hmat_LJ]
      exact hdet'
    exact New.isUnit_integer_iff_norm_eq_one.2 hdet_norm
  obtain ⟨L_J_inv, hLJ_inv0, hLJ_right, hLJ_left⟩ :=
    exists_formalInverse_of_isUnit_det_jacobian hLJ₀ hLJ_det
  have hLJ_inv_det : IsUnit (jacobianMatrix L_J_inv).det := by
    have hprod : jacobianMatrix L_J * jacobianMatrix L_J_inv = 1 := by
      rw [← jacobianMatrix_subst hLJ_inv0, funext hLJ_right, jacobianMatrix_X]
    exact IsUnit.of_mul_eq_one (jacobianMatrix L_J).det
      (by rw [mul_comm, ← Matrix.det_mul, hprod, Matrix.det_one])
  have hT_from_X : ∀ i : D.Φ,
      T i = ((L_J_inv i).map (New.valRingCp p).subtype).subst
        (fun τ ↦ (M.X τ).map (New.ιₚ.comp M.K.val.toRingHom)) := fun i ↦ by
    have h1 : ∀ τ : D.Φ, (M.X τ).map (New.ιₚ.comp M.K.val.toRingHom) =
        ((L_J τ).map (New.valRingCp p).subtype).subst T := fun τ ↦ by
      rw [← hchart_eq_X τ]
      exact hX_eq_LJ_T τ
    rw [funext h1, ← MvPowerSeries.subst_comp_subst_apply
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun τ ↦ by
        rw [MvPowerSeries.constantCoeff_map, hLJ₀ τ, map_zero])
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hT₀),
      ← MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hLJ₀),
      hLJ_left i, MvPowerSeries.map_X,
      MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hT₀)]
  have hfr_X := cubicalFrame_of_integralCoordChange (constantCoeff_coord_map M) hfr_T
    L_J_inv hLJ_inv0 hLJ_inv_det hT_from_X
  rw [HasCubicalFrameAt, ← hu_norm]
  exact hfr_X

/-- Zero-`hu`, zero-`[HasProjEmbedding]` specialization of
`JointStageRealization.hasCMCartierBounds_of_unramified_odd` at a single unramified odd prime
`p ≥ 3` (`p.Coprime (P.q₁ s)`, `p ≠ P.d`, hence `¬ (p : ℤ) ∣ discr (P.E s)`). -/
theorem JointStageRealization.hasCMCartierBounds_of_coprime_ne_d
    {s p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (hp3 : 3 ≤ p) (hcop : p.Coprime (P.q₁ s)) (hp_d : p ≠ P.d)
    (R : ERH.JointStageRealization P s)
    (hX_int : ∀ τ τ' : P.Φ s, ‖New.ιₚ (R.model.K.val (MvPowerSeries.coeff (Finsupp.single τ' 1)
      (R.model.X τ)))‖ ≤ 1)
    (hX_det : ‖New.ιₚ (R.model.K.val (Matrix.of fun τ τ' : P.Φ s ↦
      MvPowerSeries.coeff (Finsupp.single τ' 1) (R.model.X τ)).det)‖ = 1) :
    R.model.HasCMCartierBounds
      (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P
        (fun h ↦ hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h)) hp_d) :=
  JointStageRealization.hasCMCartierBounds_of_unramified_odd
    (hu := ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P
      (fun h ↦ hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h)) hp_d)
    hp3 R hX_int hX_det

/-- Zero-`hu`, zero-`[HasProjEmbedding]` specialization of
`JointStageRealization.hasCubicalFrameAt_of_unramified_odd` at a single unramified odd prime
`p ≥ 3` (`p.Coprime (P.q₁ D.towerExp)`, `p ≠ P.d`, hence `¬ (p : ℤ) ∣ discr (P.E D.towerExp)`). -/
theorem JointStageRealization.hasCubicalFrameAt_of_coprime_ne_d
    {D : New.Data P} {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (hp3 : 3 ≤ p) (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (R : ERH.JointStageRealization P D.towerExp)
    (hX_int : ∀ τ τ' : D.Φ,
      ‖coeff (Finsupp.single τ' 1) ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦
      coeff (Finsupp.single τ' 1)
        ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))).det‖ = 1) :
    HasCubicalFrameAt (D := D) R.model p :=
  JointStageRealization.hasCubicalFrameAt_of_unramified_odd
    (hu := ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P
      (fun h ↦ hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h)) hp_d)
    hp3 R hX_int hX_det

/-- **Live caller of `erh-10` `FirstExitScaledExponential.norm_coeff_rescale_actualVarpi_X_le_one`
(`hXt` of `UnramifiedTateFirstExitData`, ZERO `[HasProjEmbedding]`!):**
strictly prime-by-prime at an unramified odd prime `p ≥ 3` (`p.Coprime (P.q₁ D.towerExp)`,
`p ≠ P.d`, hence `¬ (p : ℤ) ∣ discr (P.E D.towerExp)` — the exact good-prime regime
`p ∉ insert P.d P.q₀.primeFactors` used by `DirectSmallPrimeData` and `DirectLargePrimeData`). -/
theorem JointStageRealization.norm_coeff_rescale_actualVarpi_X_le_one
    {D : New.Data P} {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (hp3 : 3 ≤ p) (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (R : ERH.JointStageRealization P D.towerExp)
    (hX_int : ∀ τ τ' : D.Φ, ‖New.ιₚ (R.model.K.val (MvPowerSeries.coeff (Finsupp.single τ' 1)
      (R.model.X τ)))‖ ≤ 1)
    (hX_det : ‖New.ιₚ (R.model.K.val (Matrix.of fun τ τ' : D.Φ ↦
      MvPowerSeries.coeff (Finsupp.single τ' 1) (R.model.X τ)).det)‖ = 1)
    (i : D.Φ) (a : D.Φ →₀ ℕ) :
    ‖coeff a (rescale (actualVarpi D p hcop hp_d)
      ((R.model.X i).map (New.ιₚ.comp R.model.K.val.toRingHom)))‖ ≤ 1 :=
  ERH.GeometricSuppliers.norm_coeff_rescale_actualVarpi_X_le_one R.model hcop hp_d
    (JointStageRealization.hasCMCartierBounds_of_coprime_ne_d hp3 hcop hp_d R hX_int hX_det) i a

/-- **ZERO-`hX_int`, ZERO-`hX_det`, ZERO-`[HasProjEmbedding]` unramified-odd `HasCMCartierBounds`**
on any `R : ERH.JointStageRealization P s` with `ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper`:
discharges `(hX_int, hX_det)` strictly at unramified odd primes `p` (`p.Coprime (P.q₁ s)`, `p ≠ P.d`,
hence `¬ (p : ℤ) ∣ discr (P.E s)`) via `carbon-8`'s `R.coeff_linear_X_integral_of_hasPrimitiveMarkedAxes`
and `R.norm_det_jacobian_eq_one_of_not_dvd_discr`! -/
theorem JointStageRealization.hasCMCartierBounds_of_hasPrimitiveMarkedAxes
    {s p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (hp3 : 3 ≤ p) (hcop : p.Coprime (P.q₁ s)) (hp_d : p ≠ P.d)
    (R : ERH.JointStageRealization P s)
    (hprim : ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper) :
    R.model.HasCMCartierBounds
      (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P
        (fun h ↦ hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h)) hp_d) := by
  have hp_q1 : ¬p ∣ P.q₁ s := fun h ↦ hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h)
  have hndvd : ¬((p : ℕ) : ℤ) ∣ NumberField.discr (P.E s) :=
    not_dvd_discr_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d
  exact JointStageRealization.hasCMCartierBounds_of_coprime_ne_d hp3 hcop hp_d R
    (R.coeff_linear_X_integral_of_hasPrimitiveMarkedAxes hprim p)
    (R.norm_det_jacobian_eq_one_of_not_dvd_discr hprim p hndvd)

/-- **ZERO-`hX_int`, ZERO-`hX_det`, ZERO-`[HasProjEmbedding]` unramified-odd `HasCubicalFrameAt`**
on `R : ERH.JointStageRealization P D.towerExp` with `ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper`:
restricted strictly to unramified odd primes `p` (`p.Coprime (P.q₁ D.towerExp)`, `p ≠ P.d`,
`¬ (p : ℤ) ∣ discr (P.E D.towerExp)`), consuming `carbon-8`'s
`R.norm_det_jacobian_eq_one_of_not_dvd_discr`! -/
theorem JointStageRealization.hasCubicalFrameAt_of_hasPrimitiveMarkedAxes
    {D : New.Data P} {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (hp3 : 3 ≤ p) (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (R : ERH.JointStageRealization P D.towerExp)
    (hprim : ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper) :
    HasCubicalFrameAt (D := D) R.model p := by
  have hp_q1 : ¬p ∣ P.q₁ D.towerExp :=
    fun h ↦ hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h)
  have hndvd : ¬((p : ℕ) : ℤ) ∣ NumberField.discr (P.E D.towerExp) :=
    not_dvd_discr_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d
  have hX_int : ∀ τ τ' : D.Φ,
      ‖coeff (Finsupp.single τ' 1) ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))‖ ≤ 1 := by
    intro τ τ'
    rw [MvPowerSeries.coeff_map]
    exact R.coeff_linear_X_integral_of_hasPrimitiveMarkedAxes hprim p τ τ'
  have hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦
      coeff (Finsupp.single τ' 1)
        ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))).det‖ = 1 := by
    have hmat : (Matrix.of fun τ τ' : D.Φ ↦ coeff (Finsupp.single τ' 1)
          ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))) =
        (New.ιₚ.comp R.model.K.val.toRingHom).mapMatrix
          (Matrix.of fun τ τ' : D.Φ ↦ coeff (Finsupp.single τ' 1) (R.model.X τ)) := by
      ext τ τ'
      exact MvPowerSeries.coeff_map (New.ιₚ.comp R.model.K.val.toRingHom)
        (Finsupp.single τ' 1) (R.model.X τ)
    rw [hmat, ← RingHom.map_det]
    exact R.norm_det_jacobian_eq_one_of_not_dvd_discr hprim p hndvd
  exact JointStageRealization.hasCubicalFrameAt_of_coprime_ne_d hp3 hcop hp_d R hX_int hX_det

/-- **ZERO-`hX_int`, ZERO-`hX_det`, ZERO-`[HasProjEmbedding]` unramified-odd `hXt`**
(`UnramifiedTateFirstExitData.hXt` at EVERY good/unramified odd prime `p ∉ insert P.d P.q₀.primeFactors`):
directly composes `erh-10`'s `FirstExitScaledExponential.norm_coeff_rescale_actualVarpi_X_le_one`
with `carbon-8`'s `R.norm_det_jacobian_eq_one_of_not_dvd_discr` and `carbon-2`'s
`not_dvd_discr_E_of_not_dvd_q₁_ne_d` from `ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper`! -/
theorem JointStageRealization.norm_coeff_rescale_actualVarpi_X_le_one_of_hasPrimitiveMarkedAxes
    {D : New.Data P} {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (hp3 : 3 ≤ p) (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (R : ERH.JointStageRealization P D.towerExp)
    (hprim : ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper)
    (i : D.Φ) (a : D.Φ →₀ ℕ) :
    ‖coeff a (rescale (actualVarpi D p hcop hp_d)
      ((R.model.X i).map (New.ιₚ.comp R.model.K.val.toRingHom)))‖ ≤ 1 :=
  ERH.GeometricSuppliers.norm_coeff_rescale_actualVarpi_X_le_one R.model hcop hp_d
    (JointStageRealization.hasCMCartierBounds_of_hasPrimitiveMarkedAxes hp3 hcop hp_d R hprim) i a

attribute [local instance] geometricChartAlgebra

open New.Raynaud Tate.Evaluation Tate.LogDerivativeUnitOfCube in
/-- At a first exit the cubical frame supplies an actual Poincaré series. The unit has
distinct values at the two ordered tuples, and both of its arguments carry the
marked tangent and quotient tests for their own prime kernel. -/
theorem JointStageRealization.exists_pairedFirstExitWitness
    {D : New.Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (J : ERH.JointStageRealization P D.towerExp) (hcop : p.Coprime (P.q₁ D.towerExp)) (hd : p ≠ P.d)
    (frame : HasCubicalFrameAt (D := D) J.model p) (τ : D.Φ) {distance : ℕ} (exit : distance ∈ P.frobExitSet D.towerExp p τ) :
    let G := J.chartStage.toIntegralCMStage P D.towerExp
    letI := G.action
    let R := embValRing (p := p)
    let V := valRingCp p
    let b := integralBase J.chartField.val.toRingHom p
    let A := (Over.pullback b).obj G.principal.group
    let z := pullChart ((Over.mapPullbackAdj b).counit.app G.principal.group) J.originCoords
    let Xe := fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)
    let U := J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)
    ∃ (Y : specOver R (MvPowerSeries D.Φ R) ⟶ A) (hY : IsFormalScalarChart (O := 𝓞 D.E) z Y)
      (ξ : D.Φ → ℂ_[p]) (y : ℕ → D.Φ → ℂ_[p]) (F : MvPowerSeries D.Φ V)
      (P' Vu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p]),
      let S i := formalOrderPullback hY V (p : 𝓞 D.E) (MvPowerSeries.X i)
      let Sp i := (S i).map V.subtype
      let order (a : 𝓞 D.E) (i : D.Φ) := ((formalOrderPullback hY V a) (MvPowerSeries.X i)).map V.subtype
      J.HasMarkedFirstExitReading p hY ((ERH.cmFieldWord D.E p).c (Φ τ)) ξ ∧
      J.HasMarkedFirstExitReading p hY (Φ τ) (y 1) ∧
      ((p.Coprime J.exists_modelJacobian_clearer.choose ∨
          (∀ i j, ‖Tate.FormalInverse.jac Xe i j‖ ≤ 1) ∧ ‖(Tate.FormalInverse.jac Xe).det‖ = 1) →
        J.HasModelJacobianQuotient p hY ((ERH.cmFieldWord D.E p).c (Φ τ)) ξ ∧
        J.HasModelJacobianQuotient p hY (Φ τ) (y 1)) ∧
      (∀ a : 𝓞 D.E, (∀ i, (order a i).subst Xe = rescale (fun l ↦ ιₚ (Φ l (a : D.E))) (Xe i)) ∧
        ∃ W : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p], constantCoeff W = 1 ∧
        (∀ d, ‖coeff d W‖ ≤ 1) ∧ ∀ Q V', IsPoincare p (C (constantCoeff U)⁻¹ * U) Xe Sp Q V' →
          W * Q.subst (Sum.elim (fun i ↦ rename Sum.inl (order (star a) i)) (fun i ↦ MvPowerSeries.X (Sum.inr i))) =
            Q.subst (Sum.elim (fun i ↦ MvPowerSeries.X (Sum.inl i)) (fun i ↦ rename Sum.inr (order a i)))) ∧
      (∀ i, eval ξ (Sp i) = 0) ∧ (∀ i, ‖ξ i‖ < 1) ∧ (∀ m i, ‖y m i‖ < 1) ∧ y 0 = 0 ∧
      (∀ m i, eval (y (m+1)) (Sp i) = y m i) ∧
      constantCoeff F = 1 ∧ F.subst S = F ^ p ∧ IsPrimitiveRoot (eval (y 1) (F.map (algebraMap V ℂ_[p]))) p ∧
      (∀ Q W, IsPoincare p (C (constantCoeff U)⁻¹ * U) Xe Sp Q W →
        eval (Sum.elim ξ (y 1)) W ≠ eval (Sum.elim (y 1) ξ) W) ∧
      IsPoincare p (C (constantCoeff U)⁻¹ * U) Xe Sp P' Vu ∧
      eval (Sum.elim ξ (y 1)) Vu ≠ eval (Sum.elim (y 1) ξ) Vu := by
  intro G
  let := G.action
  intro R V b A z Xe U
  have hq := hp.out.coprime_iff_not_dvd.mp hcop
  have disc := ERH.not_dvd_discr_of_not_dvd_q₁ P hq
  let β := P.partner D.towerExp p distance τ
  have dual := ERH.placeOfEmb_partner_of_mem_frobExitSet P hq disc hd τ exit
  obtain ⟨Y,hY,w,v,x,y,F,_,_,smallX,smallY,zeroX,zero,lawX,law,one,power,root,qx,qy,nontrivial⟩ :=
    J.exists_poincareDivisionPair p hq hd τ β dual
  let S i := formalOrderPullback hY V (p : 𝓞 D.E) (MvPowerSeries.X i)
  let Sp i := (S i).map V.subtype
  have center (i) : constantCoeff (Sp i) = 0 := by
    change constantCoeff ((formalOrderPullback hY V (p : 𝓞 D.E) (MvPowerSeries.X i)).map V.subtype) = 0
    rw [constantCoeff_map,formalOrderPullback_center,map_zero]
  have scaled (i) : (Xe i).subst (fun j ↦ (p : ℂ_[p]) • (MvPowerSeries.X j : MvPowerSeries D.Φ ℂ_[p])) =
      (Sp i).subst Xe := by
    have h := J.orderChart_dilates_modelX p Y hY (p : 𝓞 D.E) i
    have weight : (fun j : D.Φ ↦ ιₚ (Φ j ((p : 𝓞 D.E) : D.E))) = fun _ : D.Φ ↦ (p : ℂ_[p]) := by
      funext j
      simp
    rw [weight,rescale_eq_subst] at h
    exact h.symm
  obtain ⟨P',Vu,h1,h2,h3,h4,h5⟩ := Cubical.CubicalFrame.exists_poincareSeries frame p Sp center scaled
  have poin : IsPoincare p (C (constantCoeff U)⁻¹ * U) Xe Sp P' Vu := ⟨h1,h2,h3,h4,h5⟩
  have first := qx _ (ERH.placeOfEmb_partner_eq_conjugate_reference P hq hd disc τ exit)
  have second := qy _ rfl
  exact ⟨Y,hY,x 1,y,F,P',Vu,first,second,fun good ↦ by
    obtain ⟨hint,hdet⟩ := good.elim (J.exists_modelJacobian_clearer.choose_spec.2 p) id
    exact ⟨first.modelJacobianQuotient J p hint hdet, second.modelJacobianQuotient J p hint hdet⟩,
    fun a ↦ by
      obtain ⟨W,cW,bW,adj⟩ := J.orderChart_poincareAdjoint p Y hY a
      exact ⟨J.orderChart_dilates_modelX p Y hY a,W,cW,bW,adj Sp⟩,
    (fun i ↦ (lawX 0 i).trans (congrFun zeroX i)),smallX 1,smallY,zero,law,one,power,root,nontrivial,poin,nontrivial P' Vu poin⟩

end JointStageRealizationCubicalBridge

end ERH.GeometricSuppliers
