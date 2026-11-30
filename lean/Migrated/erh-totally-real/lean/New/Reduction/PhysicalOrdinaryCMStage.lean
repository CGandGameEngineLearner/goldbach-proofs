import New.Reduction.PhysicalPrimitiveJetDescent
import New.Reduction.PhysicalMarkedThetaPowers
import New.Derivatives.Divisibility.DivisibilityAssembly

/-! # Ordinary theta coordinates on the marked CM model -/

noncomputable section

open AlgebraicGeometry New New.Variety New.Space NumberField MvPowerSeries
open ERH.IntrinsicWeil

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

/-- Fix the same origin trivialization for the split-place chart and the upper
factorization. Its coefficient-field unit is normalized at the identity. -/
def physicalOriginChart (P : Parameters k) (s : ℕ) :
    let G := (physicalIntegralModel P s).stage
    {i : G.principal.chart // LandsIn (G.chart.point 0) (G.principal.line.opens i)} :=
  let G := (physicalIntegralModel P s).stage
  ⟨_, (G.principal.line.exists_landsIn (G.chart.point 0)).choose_spec⟩

/-- The coefficient-field series for the fixed origin trivialization. -/
def physicalPrimitiveFrame (P : Parameters k) (s : ℕ) :
    MvPowerSeries (P.Φ s) (physicalIntegralModel P s).F :=
  (physicalIntegralModel_primitiveFrameCoordinates P s _ (physicalOriginChart P s).property).choose

/-- Read the chosen series in the analytic trivialization used for the signed section. -/
theorem physicalPrimitiveFrame_spec (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let U := physicalPrimitiveFrame P s
    constantCoeff U = 1 ∧
      (U.map M.F.val.toRingHom).rename (fun j ↦ (j, ())) =
        (normalizedOriginFrameUnit M.stage.chart (physicalPrimitiveCoordinates P s).scale
          (physicalOriginChart P s).property).val :=
  (physicalIntegralModel_primitiveFrameCoordinates P s _ (physicalOriginChart P s).property).choose_spec

/-- Construct the theta stage from the split-place charts, the split sections
and the integral upper factorization. The model supplies its normalized frame,
coordinate series, and rank-one vacuum over the same coefficient field. -/
def physicalCMStageOfSplitUnits (P : Parameters k) (s : ℕ) :=
  let U := physicalPrimitiveFrame P s
  have unit : constantCoeff U ≠ 0 := (physicalPrimitiveFrame_spec P s).1.trans_ne one_ne_zero
  fun splitUnit sections upper ↦ physicalThetaStageOfPrimitiveSplitUnits P s U unit splitUnit sections
    (by rw [physicalIntegralModel_scalar]; exact physicalIntegralModel_primitiveRankOne P s) (@upper)

/-- The three outstanding local statements on the chosen field, primitive scales,
normalized frame and marked parameters. -/
structure PhysicalThetaReadings (P : Parameters k) (s : ℕ) : Prop where
  splitUnit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
    ERH.SplitUnitAt (ιₚ.comp (physicalIntegralModel P s).F.val.toRingHom)
      (physicalPrimitiveFrame P s) (physicalPrimitiveSeries P s)
  sections : let G := (physicalIntegralModel P s).stage
    HasPrincipalSplitSections (P := P) G.principal G.parallelogram G.signedScalar.val
      (physicalPrimitiveCoordinates P s).scale
  upper : (physicalIntegralModel P s).stage.HasRankOneUpper (physicalPrimitiveCoordinates P s).scale
    (physicalPrimitiveFrame P s) (physicalPrimitiveSeries P s)

/-- The arithmetic stage determined by the three local comparison statements. -/
def PhysicalThetaReadings.thetaStage {P : Parameters k} {s : ℕ} (r : PhysicalThetaReadings P s) :=
  physicalCMStageOfSplitUnits P s r.splitUnit r.sections (@r.upper)

/-- The theta model on the actual normalized stage. -/
abbrev PhysicalThetaReadings.thetaModel {P : Parameters k} {s : ℕ} (r : PhysicalThetaReadings P s) :=
  r.thetaStage.1

/-- The receiver reads the vacuum and content of the same signed section. -/
theorem PhysicalThetaReadings.vacuum_content {P : Parameters k} {s : ℕ} (r : PhysicalThetaReadings P s) :
    (physicalIntegralModel_markedPowerChart P s).sectionFunction (physicalIntegralModel P s).stage.principal.section =
      r.thetaModel.F_vac ∧ r.thetaModel.v = 1 :=
  ⟨r.thetaStage.2.vacuum, r.thetaStage.2.primitiveContent⟩

/-- Every tame projective reading requested by the divisibility consumer is supplied
by the polarization on the full valuation-ring model. -/
theorem physicalIntegralModel_tameProjectiveReading (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] : (physicalIntegralModel P s).stage.principal.HasTameProjectiveReading p := by
  obtain ⟨q, _, hq, I, _, H, emb, cls⟩ :=
    physicalIntegralModel_projectiveAtPlace P s (physicalIntegralModel P s).F.val.toRingHom p
  exact ⟨I, inferInstance, q, hq, H, emb, cls⟩

open CategoryTheory New.Arakelov in
/-- The global tangent vectors on the signed model satisfy the divisibility receiver's
jet contract on its own marked stage and upper scales. -/
theorem PhysicalThetaReadings.integralMarkedTangents {P : Parameters k} {s : ℕ} (r : PhysicalThetaReadings P s) :
    (physicalIntegralModel P s).stage.toMarkedPrincipalCMStage.HasIntegralMarkedTangents (T := r.thetaModel) := by
  rintro ⟨τ, ⟨⟩⟩
  obtain ⟨y, hy, _, jet⟩ := physicalPrimitiveCoordinates_jets P s τ
  refine ⟨y, hy, ?_⟩
  let F := (physicalIntegralModel P s).F
  change IsJet _ _ _ (specMap (dualMap (F.val.toRingHom.comp (algebraMap (𝓞 F) F))) ≫ y.left)
  have comp : specMap (dualMap (F.val.toRingHom.comp (algebraMap (𝓞 F) F))) =
      specMap (dualMap F.val.toRingHom) ≫ specMap (dualIncl F) := by
    have inc : dualIncl F = dualMap (algebraMap (𝓞 F) F) := RingHom.ext fun _ ↦ rfl
    simp only [inc, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← dualMap_comp]
  rw [comp, Category.assoc]
  exact jet

/-- A geometric ordinary chart supplies the split-unit bounds for the very same
series in the coefficient-field constructor. -/
def physicalOrdinaryCMStage (P : Parameters k) (s : ℕ) :=
  let M := physicalIntegralModel P s
  let U := physicalPrimitiveFrame P s
  let X := physicalPrimitiveSeries P s
  fun (charts : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
    Nonempty (VacuumDescent.OrdinaryFrameChart (M.stage.principal.model M.stage.parallelogram)
      (U.map (ιₚ.comp M.F.val.toRingHom)) (fun j ↦ (X j).map (ιₚ.comp M.F.val.toRingHom)))) ↦
    physicalCMStageOfSplitUnits P s (fun p _ _ hs ↦ (charts p hs).elim fun A ↦
      A.splitUnitAt _ U X (VacuumDescent.ne_two_of_splitsCompletely P s hs))

/-- The normalized stage has marked endpoint sections at every finite reading.
The equality of upper scales used to identify the marked formal points is definitional. -/
theorem physicalOrdinaryCMStage_markedSections (P : Parameters k) (s : ℕ)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∀ charts sections upper (δ : 𝓞 (P.E s)), δ ≠ 0 →
      (physicalOrdinaryCMStage P s charts sections (@upper)).1.HasMarkedEndpointSections (p := p) δ :=
  fun charts sections upper ↦ physicalIntegralModel_markedSections P s p
    (physicalOrdinaryCMStage P s charts sections (@upper)).1 rfl

/-- The stage just constructed supplies the marked endpoint sections away
from a finite set independent of the remaining ordinary hypotheses. -/
theorem physicalOrdinaryCMStage_cofiniteMarkedSections (P : Parameters k) (s : ℕ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ N →
      ∀ charts sections upper (δ : 𝓞 (P.E s)), δ ≠ 0 →
        (physicalOrdinaryCMStage P s charts sections (@upper)).1.HasMarkedEndpointSections (p := p) δ := by
  exact ⟨1,one_ne_zero,fun p _ _ _ ↦ physicalOrdinaryCMStage_markedSections P s p⟩

end ERH.VacuumDescent.CubicalFibreModel
