import Lib.CM.Colmez.FaltingsHeightReindex
import New.Derivatives.Vacuum.IntegralCMStage
import New.Derivatives.Divisibility.EtaleMultiplication
import New.Derivatives.Divisibility.SplitWildCubicalDisk

/-! # Closed exit disks on a supplied integral CM stage -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Space
open scoped Classical MonoidalCategory nonZeroDivisors
open New.Variety
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
variable {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]

/-- The boundary tuple is selected from the stage-prime residue rows. Its disk is
chosen at that fixed tuple, so any two proofs that the prescribed disks exist
give definitionally the same disk. -/
def residuePeriodOriginDisk
    (S : MarkedPrincipalCMStage P s K) (scale : P.Φ s → ℂ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (disks : ∀ r : P.Φ s → ℂ,
      (∀ i, ‖ιₚ (p := p) (r i)‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p i : ℝ)))) →
      Nonempty (IntegralMarkedDisk p (fun v : P.Φ s × Unit → ℂ ↦
        (S.chart.integralChartPoint (p := p) (fun j ↦ (r j.1 * scale j.1) * v j)).left))) :
    let r := (P.exists_complex_residuePeriodExitScale s p).choose
    IntegralMarkedDisk p (fun v : P.Φ s × Unit → ℂ ↦
      (S.chart.integralChartPoint (p := p) (fun j ↦ (r j.1 * scale j.1) * v j)).left) :=
  Classical.choice (disks _ (P.exists_complex_residuePeriodExitScale s p).choose_spec.2)

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

namespace ERH.VacuumDescent.CubicalFibreModel.IntegralCMStage

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
variable {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K] (G : IntegralCMStage P s K)

/-- The group of the marked stage pulled back to the chosen valuation ring. -/
abbrev placeGroup (p : ℕ) [Fact p.Prime] [PadicPlace p] :=
  (Over.pullback (integralBase K.val.toRingHom p)).obj G.principal.group

/-- Both projections identify the physical pointed exponential with the
marked point of the signed analytic chart over the valuation ring. -/
theorem pointedExp_eq_integralChartPoint (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (z : P.Φ s × Unit → ℂ) :
    atGeneric (G.overPlace p).choose.expMap z =
      (G.chart.integralChartPoint (p := p) z).left := by
  apply pullback.hom_ext
  · exact ((G.overPlace p).choose_spec.2.1 z).trans
      (pullback.lift_fst _ _ _).symm
  · refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
    let U := (G.overPlace p).choose
    have h := (CartesianMonoidalCategory.toUnit (Over.mk (ValuativeArc.genericPt (O := embValRing (p := p)))) ≫
      U.expMap z).w
    exact h.trans (by rfl)

open MvPowerSeries New.MarkedFrame PointFn CommRingCat in
/-- In one affine chart the Taylor point at the given Lie scales agrees with
the integral universal point in étale coordinates. Every tuple dominated by
the exit radii lifts the corresponding rescaling of this same Taylor point. -/
def HasSignedExitChart (p : ℕ) [Fact p.Prime] [PadicPlace p] (scale : P.Φ s → ℂ) : Prop :=
    let A := (placeGroup G p)
    let β := New.Parameters.embValRingToValRingCp (p := p)
    let X := P.Φ s × Unit
    ∃ (V : A.left.Opens) (z : X → Γ(A.left, V))
      (I : Spec (of (MvPowerSeries X (valRingCp p))) ⟶ A.left),
      IsAffineOpen V ∧ IsEtaleChart A.hom V z ∧ LandsIn (0 : 𝟙_ _ ⟶ A).left V ∧
      LandsIn I V ∧ I ≫ A.hom = specMap (MvPowerSeries.C.comp β) ∧
      (∀ j, ofSection (z j) _ I = MvPowerSeries.C (ofSection (z j) _ (integralZero (A := A) β)) + MvPowerSeries.X j) ∧
      specMap (constantCoeff (σ := X) (R := valRingCp p)) ≫ I = integralZero (A := A) β ∧
      ∃ x : Spec (of (MvPowerSeries X ℂ)) ⟶ A.left,
        IsTaylorPoint (fun v ↦ atGeneric (G.overPlace p).choose.expMap ((fun j : X ↦ scale j.1) * v)) x ∧
        (∃ hT : ∀ j, constantCoeff (chartParam z β x j) = 0,
          specMap (MvPowerSeries.map (σ := X) ιₚ) ≫ x =
            specMap (coordinatePullback (chartParam z β x) hT) ≫ I) ∧
        ∀ r : P.Φ s → ℂ, (∀ i, ‖ιₚ (r i)‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖) →
          ∃ D : IntegralMarkedDisk p (fun v : X → ℂ ↦
            (G.chart.integralChartPoint (p := p) (fun j ↦ (r j.1 * scale j.1) * v j)).left),
            LandsIn D.point V ∧
              specMap (MvPowerSeries.map (σ := X) (embValRing (p := p)).subtype) ≫ D.point =
                specMap (rescale (fun j : X ↦ r j.1)) ≫ x

open MvPowerSeries New.MarkedFrame PointFn CommRingCat Matrix in
/-- Marked integral Lie vectors suffice for the exact closed exit radii.
The CM action, geometric determinant and higher coefficient bounds are
computed on the same pointed stage. -/
theorem exists_signedExitDisk_of_integralLieVectors (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (scale : P.Φ s → ℂ) (hne : ∀ i, scale i ≠ 0)
    (hLie : ∀ i : P.Φ s × Unit, IsIntegralLieVector (G.overPlace p).choose
      (Pi.single i (scale i.1)))
    (hd : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) (placeGroup G p).hom) :
    G.HasSignedExitChart p scale := by
  classical
  dsimp only [HasSignedExitChart]
  let A := (placeGroup G p)
  let β := New.Parameters.embValRingToValRingCp (p := p)
  let := G.action
  let U := (G.overPlace p).choose
  let t (i : P.Φ s × Unit) := scale i.1
  have dim : SmoothOfRelativeDimension (Fintype.card (P.Φ s × Unit)) A.hom := by
    simpa only [Fintype.card_prod, Fintype.card_unit, mul_one] using hd
  obtain ⟨V, coords, hV, etale, h₀⟩ := exists_isAffineOpen_isEtaleChart_zero dim
  let e := Fintype.equivFin (P.Φ s × Unit)
  let z := coords ∘ e
  have hz : IsEtaleChart A.hom V z := etale.reindex e
  obtain ⟨x,I,hx,hI,hi,hcoord,hi₀,hT,hcmp,-⟩ :=
    exists_chartParam_multiplication U t hV hz h₀ (β := β) (fun _ ↦ rfl)
  have hcenter : LandsIn (atGeneric U.expMap 0) V := by rw [atGeneric_expMap_zero]; exact h₀.comp _
  have hxV := (hx (by simpa using hcenter)).1
  refine ⟨V,z,I,hV,hz,h₀,hi,hI,hcoord,hi₀,x,hx,⟨hT,hcmp⟩,?_⟩
  have htan (x') (hx' : IsTaylorPoint (fun v ↦ atGeneric U.expMap (t * v)) x') (i j) :
      ‖constantCoeff (pderiv i (chartParam z β x' j))‖ ≤ 1 := by
    obtain ⟨v,-,hv⟩ := hLie i
    rw [constantCoeff_pderiv_chartParam_eq_deriv β h₀ hx', ← hv V h₀ (z j)]
    exact (ofSection (z j) _ v.left).snd.property
  obtain ⟨N,hNx,hN⟩ := exists_matchedFormalPoint U t hV hz h₀ (β := β) (fun _ ↦ rfl) htan
  rw [hNx.unique hx] at hN
  have hcm (b : 𝓞 (P.E s)) (y) :
      rescale (fun j : P.Φ s × Unit ↦ ιₚ (PlaceEmbedding.Φ j.1 (b : P.E s))) (N.param y) =
        coordinatePullback N.param N.centered (etaleEnd z β I (b • 𝟙 A) y) := by
    have hfix : integralZero (A := A) β ≫ (b • 𝟙 A).left = integralZero β := by
      unfold integralZero
      rw [Category.assoc, ← Over.comp_left, ModuleObj.comp_smul, Category.comp_id, smul_zero]
    have fend : LandsIn (I ≫ (b • 𝟙 A).left) V := by
      apply landsIn_of_constantCoeff
      rw [← Category.assoc, hi₀, hfix]
      exact h₀.comp _
    have heq : ∀ v, atGeneric U.expMap (t * v) ≫ (b • 𝟙 A).left =
        atGeneric U.expMap (t * ((fun j : P.Φ s × Unit ↦ PlaceEmbedding.Φ j.1 (b : P.E s)) * v)) := by
      intro v
      have h : t * ((fun j : P.Φ s × Unit ↦ PlaceEmbedding.Φ j.1 (b : P.E s)) * v) =
          cmActionFock (P.E s) Unit b (t * v) := by ext i; simp [cmActionFock_apply, mul_left_comm]
      have hU : U.expMap (cmActionFock (P.E s) Unit b (t * v)) = b • U.expMap (t * v) :=
        (G.overPlace p).choose_spec.2.2.1 b _
      rw [h, atGeneric, atGeneric, hU, ← Over.comp_left, ModuleObj.comp_smul,
        Category.comp_id, ModuleObj.comp_smul]
    simpa only [hN, Function.comp_def] using chartParam_end _ (b • 𝟙 A) hxV fend hT hcmp (taylorPoint_rescale_end U t _ _ heq hx) y
  have hJ : (Matrix.of (fun j i ↦ constantCoeff (pderiv i (N.param j)))).det ≠ 0 := by
    simpa only [hN, Function.comp_def] using chartParam_det_ne_zero U hz h₀ β t (fun j ↦ hne j.1) hx
  obtain ⟨R,hR0,hmono,ha,hstep⟩ := P.exists_partialExitScales s p
  intro r hr
  have hint (j) : WildThetaDisc.IntegralCoeffs ((N.param j).rescale (fun i : P.Φ s × Unit ↦ ιₚ (r i.1))) := by
    apply integralParams_of_endDetRadii N _ (fun i ↦ R i.1) (fun i k ↦ (hr i.1).trans (ha i.1 k))
      (fun i ↦ (hR0 i.1).le) (fun i ↦ hmono i.1) _ j
    intro i k
    obtain ⟨b,hb⟩ := P.exists_markedProduct_exitFraction s p i.1
    refine ⟨fun j ↦ ⟨ιₚ (PlaceEmbedding.Φ j.1 (b : P.E s)), norm_ringOfIntegers_le (ιₚ.comp (PlaceEmbedding.Φ j.1)) b⟩,
      etaleEnd z β I (b • 𝟙 A), hcm b, ?_⟩
    dsimp only
    rw [hstep, det_etaleEnd_eq_markedProduct N.param N.centered _ _ (hcm b) hJ]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [Subring.coe_pow, Fintype.prod_prod_type, Fintype.prod_unique, RingHom.comp_apply] using hb k
  obtain ⟨D,hDV,hDx⟩ := integralDisk_of_matchedParameters (holomorphicAt_expMap_mul U t) hx hV hxV hi
    _ hT hcmp (fun j ↦ r j.1) (fun y ↦ by simpa only [hN, Function.comp_def] using hint y)
  have heq (v : P.Φ s × Unit → ℂ) :
      atGeneric U.expMap (t * ((fun j : P.Φ s × Unit ↦ r j.1) * v)) ≫ 𝟙 _ =
        (G.chart.integralChartPoint (p := p) (fun j ↦ (r j.1 * scale j.1) * v j)).left := by
    rw [Category.comp_id, G.pointedExp_eq_integralChartPoint p]
    congr 1
    apply congrArg (fun a ↦ G.chart.integralChartPoint (p := p) a)
    funext j
    change scale j.1 * (r j.1 * v j) = (r j.1 * scale j.1) * v j
    ring
  refine ⟨D.mapOfEq (𝟙 _) heq, ?_, ?_⟩
  · change LandsIn (D.point ≫ 𝟙 _) V
    simpa only [Category.comp_id] using hDV
  · change specMap (MvPowerSeries.map (σ := P.Φ s × Unit) (embValRing (p := p)).subtype) ≫ (D.point ≫ 𝟙 _) =
      specMap (rescale (fun j : P.Φ s × Unit ↦ r j.1)) ≫ x
    simpa only [Category.comp_id] using hDx

/-- One affine étale chart contains the signed disk for every tuple of radii
bounded by the exit scales of this reading. Its open is chosen before the radii. -/
theorem HasSignedExitChart.prescribedDisks {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {scale : P.Φ s → ℂ} (H : G.HasSignedExitChart p scale) :
    ∃ (V : (G.placeGroup p).left.Opens)
      (z : P.Φ s × Unit → Γ((G.placeGroup p).left, V)),
      IsAffineOpen V ∧ IsEtaleChart (G.placeGroup p).hom V z ∧
      LandsIn (0 : 𝟙_ _ ⟶ G.placeGroup p).left V ∧
      ∀ (r : P.Φ s → ℂ), (∀ i, ‖ιₚ (r i)‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖) →
        ∃ D : IntegralMarkedDisk p (fun v : P.Φ s × Unit → ℂ ↦
          (G.chart.integralChartPoint (p := p) (fun j ↦ (r j.1 * scale j.1) * v j)).left),
          LandsIn D.point V := by
  obtain ⟨V, z, _, hV, hz, ho, _, _, _, _, _, _, _, disks⟩ := H
  refine ⟨V, z, hV, hz, ho, fun r hr ↦ ?_⟩
  obtain ⟨D, hD, _⟩ := disks r hr
  exact ⟨D, hD⟩

/-- Choose the exact initial scales of the fixed-prime Schur bound in the
same affine chart as its prescribed subdisks. -/
theorem HasSignedExitChart.splitWildOriginDisk {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {scale : P.Φ s → ℂ} (H : G.HasSignedExitChart p scale) :
    G.toMarkedPrincipalCMStage.HasSplitWildOriginDisk scale p := by
  obtain ⟨_, _, _, _, _, disks⟩ :=
    HasSignedExitChart.prescribedDisks G H
  let cert := P.exists_complex_residuePeriodExitScale s p
  refine ⟨cert.choose, cert.choose_spec.2,
    ⟨G.toMarkedPrincipalCMStage.residuePeriodOriginDisk scale (fun r hr ↦ ?_)⟩⟩
  obtain ⟨D, _⟩ := disks r (fun i ↦ ((hr i).trans (P.exists_splitWildExitScale s p i).choose_spec.symm).le)
  exact ⟨D⟩

end ERH.VacuumDescent.CubicalFibreModel.IntegralCMStage

namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

/-- A marked Cartesian projection carries the signed origin disk to the
specified overfield stage with the same scales and the same reading. -/
theorem HasSplitWildOriginDisk.of_markedBaseChange
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s p : ℕ}
    [Fact p.Prime] [PadicPlace p] {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (G : MarkedPrincipalCMStage P s K) (W : MarkedPrincipalCMStage P s L)
    (j : K ≤ L) (π : W.principal.group.left ⟶ G.principal.group.left)
    (pb : IsPullback π W.principal.group.hom G.principal.group.hom (specMap (ringOfIntegersIncl j)))
    (mark : ∀ z, W.chart.point z ≫ π = G.chart.point z)
    {scale : P.Φ s → ℂ} (disk : G.HasSplitWildOriginDisk scale p) :
    W.HasSplitWildOriginDisk scale p := by
  let a := integralBase K.val.toRingHom p
  let b := integralBase L.val.toRingHom p
  have comp : b ≫ specMap (ringOfIntegersIncl j) = a := by
    unfold a b integralBase specMap
    rw [← Spec.map_comp]
    rfl
  have sq := (IsPullback.of_hasPullback W.principal.group.hom b).paste_horiz pb
  rw [comp] at sq
  have points (z) : (G.chart.integralChartPoint (p := p) z).left ≫ sq.isoPullback.inv =
      (W.chart.integralChartPoint (p := p) z).left := by
    change (_ : _ ⟶ pullback G.principal.group.hom a) ≫ sq.isoPullback.inv = (_ : _ ⟶ pullback W.principal.group.hom b)
    apply (cancel_mono sq.isoPullback.hom).mp
    erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply pullback.hom_ext
    · erw [Category.assoc, sq.isoPullback_hom_fst, ← Category.assoc]
      exact (pullback.lift_fst _ _ _).trans
        ((mark z).symm.trans (congrArg (fun t ↦ t ≫ π) (pullback.lift_fst _ _ _).symm))
    · erw [Category.assoc, sq.isoPullback_hom_snd]
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  obtain ⟨r, hr, ⟨D⟩⟩ := disk
  exact ⟨r, hr, ⟨D.mapOfEq sq.isoPullback.inv (fun z ↦ points _)⟩⟩

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage
