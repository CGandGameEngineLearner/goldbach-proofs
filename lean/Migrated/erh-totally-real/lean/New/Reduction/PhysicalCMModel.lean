import New.Derivatives.Vacuum.IntegralCMStageCyclicLie
import Lib.CM.Colmez.EigenChart
import Lib.CM.Colmez.FaltingsHeightReindex
import New.Derivatives.Vacuum.PrimitiveChartExists
import New.Derivatives.Vacuum.PhysicalSignedLocalBasis
import Mathlib.LinearAlgebra.Basis.SMul
import New.Derivatives.Divisibility.CubicalOrigin
import New.Derivatives.Divisibility.SplitWildLines
import New.Derivatives.Vacuum.CubicalHeightDivisor
import New.Derivatives.Vacuum.VacuumFromOneStage
import New.Derivatives.Vacuum.StageConjugateBound
import New.Derivatives.Vacuum.YuanZhangFaltingsHeight
import New.Derivatives.Vacuum.BottomCMModelConstruction
import New.Derivatives.Vacuum.PhysicalCMInertiaField
import New.Derivatives.Vacuum.PhysicalCMArithmeticModel
import New.Derivatives.Vacuum.PhysicalCMSignedClass
import New.Derivatives.Vacuum.PhysicalHalfIdealSignedStage
import New.Derivatives.Vacuum.GeneralThetaModel
import New.Derivatives.Vacuum.RankOneThetaUpper
import New.Derivatives.Vacuum.DivisionLatticeMarking
import New.Derivatives.Vacuum.PhysicalRosatiEndpoint
import New.Derivatives.Vacuum.PhysicalSignedFrame
import New.Derivatives.Sharpness.TameVacuumChart
import New.Derivatives.Sharpness.PrincipalSectionLowerWitness

/-! # Markings of a common integral CM theta model -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Space
open scoped Classical MonoidalCategory nonZeroDivisors
open New.Variety
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

namespace ERH

attribute [local instance] ThetaModel.PointedCMBase.abelian

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}

/-- The pointed presentation is a reading of the selected global group, line and exponential. -/
structure PointedCMComparison {s p : ℕ} [Fact p.Prime] [PadicPlace p] {M : ThetaModel P s}
    (D : PrincipalThetaModel M.K) (par : D.line.picClass.ParallelogramLaw)
    (u : Uniformisation ((Over.pullback (complexBase M.K.val.toRingHom)).obj D.group) (P.Φ s × Unit → ℂ))
    (C : M.PointedCMPresentation p) where
  projection : C.base.scheme.left ⟶ D.group.left
  cartesian : IsPullback projection C.base.scheme.hom D.group.hom (integralBase M.K.val.toRingHom p)
  line : C.base.line.IsIsomorphic (D.line.pull projection)
  marked : ∀ z, atGeneric C.base.uniformisation.expMap z ≫ projection =
    (markedExpMap (σ := M.K.val.toRingHom) (M := D.model par) u z).left

/-- Projection of the specified product decomposition to a factor of the original abelian scheme. -/
abbrev tameFactor {B R : Type} [CommRing B] [CommRing R]
    {A : Over (Spec (CommRingCat.of B))} {X : Over (Spec (CommRingCat.of R))}
    (ι : B →+* R) (e : X ≅ ∏ᶜ fun _ : Fin 12 ↦ (Over.pullback (specMap ι)).obj A)
    (j : Fin 12) : X.left ⟶ A.left :=
  (e.hom ≫ Pi.π _ j).left ≫ pullback.fst A.hom (specMap ι)

/-- The twelve marked factors of the tame model, with a single integral comparison
of the half-level vacuum with the tensor product of the selected sections. -/
structure TameCMComparison {A : New.Data P} {M : ThetaModel P A.towerExp}
    (D : PrincipalThetaModel M.K) (par : D.line.picClass.ParallelogramLaw)
    (u : Uniformisation ((Over.pullback (complexBase M.K.val.toRingHom)).obj D.group) (A.Φ × Unit → ℂ))
    {l : A.Φ → ℕ} {𝔪 : Modulus A.E} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (C : GeometricSuppliers.TameVacuumChart M l 𝔪 p) where
  coeff : 𝓞 M.K →+* C.R
  coeff_complex : (algebraMap C.R ℂ).comp coeff = M.K.val.toRingHom.comp (algebraMap (𝓞 M.K) M.K)
  product : C.G.A ≅ ∏ᶜ fun _ : Fin 12 ↦ (Over.pullback (specMap coeff)).obj D.group
  marked : ∀ j (z : A.Φ × Fin 12 × Unit → ℂ), atGeneric C.unif.expMap z ≫ tameFactor coeff product j =
    (markedExpMap (σ := M.K.val.toRingHom) (M := D.model par) u (fun y ↦ z (y.1, j, y.2))).left
  levelMap : C.G.A ⟶ C.G.A
  level_marked : ∀ z, C.unif.expMap z ≫ levelMap = C.unif.expMap
    (fun y ↦ New.Φ y.1 (star (algebraMap P.F A.E (A.piMBar : P.F))) * z y)
  frame : C.G.I × (Fin 12 → D.chart) → PointFn C.G.A.left
  unit_frame : (C.G.L.mul (LineBundle.pi (fun j ↦ D.line.pull (levelMap.left ≫ tameFactor coeff product j))).inv).IsFrame frame
  vacuum : ∀ (i : C.G.I) (a : Fin 12 → D.chart) (B : CommRingCat) (t : Spec B ⟶ C.G.A.left),
    LandsIn t (C.G.L.opens i) → (∀ j, LandsIn (t ≫ levelMap.left ≫ tameFactor coeff product j) (D.line.opens (a j))) →
    C.vacuum.val i B t = frame (i, a) B t * ∏ j, D.section (a j) B (t ≫ levelMap.left ≫ tameFactor coeff product j)

/-- The analytic function and the fractional ideal of a theta model read from
one integral generator. -/
structure PhysicalThetaStage {s : ℕ} (M : ThetaModel P s) where
  geometry : IntegralCMStage P s M.K
  vacuum : geometry.chart.sectionFunction geometry.principal.section = M.F_vac
  primitiveContent : M.v = 1

/-- T5 for a fixed marked T7 variety. A single theta model and its integral
generator display the specified physical fibre and supply both endpoint inputs. -/
def HasPrimitiveMarkedThetaModelOn (P : Parameters k) (s : ℕ)
    (Q : Over (Spec (CommRingCat.of ℂ))) [IsAbelianScheme Q] [ModuleObj (𝓞 (P.E s)) Q]
    (u₀ : Uniformisation Q (P.Φ s × Unit → ℂ)) : Prop :=
  ∃ (TM : ThetaModel P s) (S : PhysicalThetaStage TM)
    (i : (Over.pullback (complexBase TM.K.val.toRingHom)).obj S.geometry.principal.group ≅ Q),
    (∀ z, S.geometry.uniformisation.expMap z ≫ i.hom = u₀.expMap z) ∧
    (letI := S.geometry.action; IsLinear (R := 𝓞 (P.E s)) i.hom) ∧
    (∀ (a : 𝓞 (P.E s)) z, u₀.expMap (cmActionFock (P.E s) Unit a z) = a • u₀.expMap z) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ TM.F_vac 0)‖ = 1) ∧
    GeometricSuppliers.IsPrimitiveSection TM

namespace VacuumDescent.CubicalFibreModel.IntegralCMStage

variable {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K] (G : IntegralCMStage P s K)

/-- Construct the pointed base at a prime using the proper extension of
the graph's actual marked exponential and the pullback of its own line. -/
def pointedBase (p : ℕ) [Fact p.Prime] [PadicPlace p] : ThetaModel.PointedCMBase P s p := by
  let := G.action
  let f := integralBase K.val.toRingHom p
  let A := (Over.pullback f).obj G.principal.group
  let π := ((Over.mapPullbackAdj f).counit.app G.principal.group).left
  let mark := G.overPlace p
  refine { scheme := A, action := inferInstanceAs (ModuleObj (𝓞 (P.E s)) A)
           uniformisation := mark.choose, lineIndex := G.principal.chart, line := G.principal.line.pull π
           lattice_eq := mark.choose_spec.1, cube := mark.choose_spec.2.2.2
           equivariant := fun i ↦ mark.choose_spec.2.2.1 (RingOfIntegers.basis (P.E s) i)
           symmetric := ?_ }
  let h := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group) f
  have sym : G.principal.line.picClass.IsSymmetric (A := G.principal.group) :=
    Pic.isSymmetric_of_pull_neg (LineBundle.picClass_eq_iff.mpr G.principal.symmetric)
  change Pic.atPoint (A := A) (G.principal.line.pull π).picClass (-𝟙 A) = _
  rw [← Pic.pull_picClass, h.atPoint_pull, map_neg, sym]
  rfl

/-- The Rosati chart equality on the actual pointed base at every prime. The
two pairings are the evaluations of the integral pairing on the corresponding
points of the same principal group. -/
theorem pointedBase_rosati (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ P.cmVariety s)
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation s).expMap z) :
    let B := G.pointedBase p
    letI := B.action
    ∀ (a : 𝓞 (P.E s)) {T : Over (Spec (CommRingCat.of (embValRing (p := p))))} (x y : T ⟶ B.scheme),
      B.line.picClass.pairing (a • x) y = B.line.picClass.pairing x (star a • y) := by
  let := G.action
  let f := integralBase K.val.toRingHom p
  let A := (Over.pullback f).obj G.principal.group
  let h := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group) f
  dsimp only
  intro a T x y
  change T ⟶ A at x y
  let π := ((Over.mapPullbackAdj f).counit.app G.principal.group).left
  change (G.principal.line.picClass.pull π).pairing (A := A) (a • x) y =
    (G.principal.line.picClass.pull π).pairing (A := A) x (star a • y)
  rw [h.pairing_pull, h.pairing_pull, map_smul, map_smul]
  exact G.rosati_of_markedIso P s i mark a _ _

/-- The reduced theta structures on the primitive graph basis, including the
prime two, from the section-space bound in prime-to-characteristic degree. -/
theorem reducedTheta
    (dimension : G.HasPowerDimension)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    Nonempty ((G.chart.torsionCharts G.principal.isSection).ReducedThetaStructure p (if p = 2 then 3 else 2)) :=
  TorsionCharts.reducedThetaStructure_of_weilPairing G.chart G.principal.isSection G.parallelogram
    (G.principal.reduced_ne_zero K.val.toRingHom G.parallelogram p) (G.weilComparison_of_dimension dimension p)

/-- The integral generator attains a unit at a rational division point at every place. -/
theorem unitOnDivision (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (G.chart.sectionFunction G.principal.section) 0)‖ = 1 := by
  obtain ⟨γ, _, h⟩ := G.chart.exists_unit_ratShift_of_markedUniformisation G.principal.isSection
    G.parallelogram (Variety.isGroupBaseChange_counit (O := ℤ) (A := G.principal.group) (complexBase K.val.toRingHom))
    G.uniformisation rfl (G.principal.reduced_ne_zero K.val.toRingHom G.parallelogram p)
  exact ⟨γ, h⟩

/-- Rigidified scalar of the primitive integral generator on its signed complex line. -/
def signedScalar : {a : ℂ // a ≠ 0 ∧ a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem =
    G.chart.sectionFunction G.principal.section} := by
  let : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  let : PadicPlace 2 := ⟨complexToCp (exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
    (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2)) (algebraMap ℚ ℂ).injective
    (algebraMap ℚ (PadicAlgCl 2)).injective).choose⟩
  have hn : G.chart.sectionFunction G.principal.section ≠ 0 := by
    intro hz
    obtain ⟨γ, h⟩ := G.unitOnDivision 2
    rw [hz, map_zero] at h
    exact zero_ne_one (by simpa only [Pi.zero_apply, map_zero, norm_zero] using h)
  let h := (existsUnique_vacuumScalar_of_isThetaFunction hn (G.chart.isThetaFunction G.principal.isSection)).exists
  exact ⟨h.choose, h.choose_spec⟩

/-- The signed integral basis at every stage supplies the two reading conditions in the
primitive-vacuum theorem. No choice of ordinary chart is needed to read this basis. -/
theorem _root_.New.Parameters.hasIntegralVacuum_of_integralCMStages (P : Parameters k)
    (K : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (K s)] (G : ∀ s, IntegralCMStage P s (K s)) :
    P.HasIntegralVacuum := by
  apply P.hasIntegralVacuum_of_primitive_torsionReadings (fun s ↦ (G s).signedScalar.val)
    (fun s ↦ (G s).signedScalar.property.1)
  · intro s p _ _ γ
    exact torsion_readings P s (G s).signedScalar.val (G s).principal.isSection
      ((G s).chart.torsionCharts (G s).principal.isSection) (G s).signedScalar.property.2.symm p γ
  · intro s p _ _
    rw [(G s).signedScalar.property.2]
    exact (G s).unitOnDivision p

/-- Apply the ordinary-section supplier to the marked integral graph. The
selected section gives both the analytic vacuum and the unit content of the
constructed model, with its ordinary frame and its full half-level readings. -/
def physicalStageOfSplitUnits
    (t : P.Φ s → ℂ) (ht : ∀ i, t i ≠ 0)
    (U : MvPowerSeries (P.Φ s) K) (hU : MvPowerSeries.constantCoeff U ≠ 0)
    (X : P.Φ s → MvPowerSeries (P.Φ s) K) (hX : ∀ i, MvPowerSeries.constantCoeff (X i) = 0)
    (hJ : IsUnit (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (X i)).det)
    (splitUnit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ERH.SplitUnitAt (ιₚ.comp K.val.toRingHom) U X)
    (sections : HasPrincipalSplitSections (P := P) (s := s) G.principal G.parallelogram
      G.signedScalar.val t) := fun frame upper ↦
  let TM := (G.principal.sectionModelOfSplitUnits G.parallelogram G.chart G.signedScalar
    (G.unitOnDivision) t ht U hU X hX hJ splitUnit sections frame @upper).val
  show Σ M : ThetaModel P s, PhysicalThetaStage M from by
    refine ⟨TM, G, G.signedScalar.property.2.symm, ?_⟩
    change (descendedSectionContent (M := G.principal.model G.parallelogram) (RingHom.id (𝓞 K)) (G.principal.basis ()) :
        FractionalIdeal (𝓞 K)⁰ K) = 1
    rw [descendedSectionContent_eq_top K.val.toRingHom K.val.toRingHom (RingHom.id _)
      (fun _ ↦ rfl) (G.principal.model G.parallelogram) (G.principal.basis ())
      (G.principal.reduced_ne_zero K.val.toRingHom G.parallelogram), FractionalIdeal.coeIdeal_top]

/-- A geometric ordinary chart supplies the coefficient bounds on the selected readings. -/
def ordinaryPhysicalStage
    (t : P.Φ s → ℂ) (ht : ∀ i, t i ≠ 0)
    (U : MvPowerSeries (P.Φ s) K) (hU : MvPowerSeries.constantCoeff U ≠ 0)
    (X : P.Φ s → MvPowerSeries (P.Φ s) K) (hX : ∀ i, MvPowerSeries.constantCoeff (X i) = 0)
    (hJ : IsUnit (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (X i)).det)
    (ordinary : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      Nonempty (OrdinaryFrameChart (G.principal.model G.parallelogram) (U.map (ιₚ.comp K.val.toRingHom))
        (fun j ↦ (X j).map (ιₚ.comp K.val.toRingHom))))
    (sections : HasPrincipalSplitSections (P := P) (s := s) G.principal G.parallelogram
      G.signedScalar.val t) :=
  G.physicalStageOfSplitUnits t ht U hU X hX hJ
    (fun p _ _ hs ↦ (ordinary p hs).elim fun C ↦ C.splitUnitAt _ U X (ne_two_of_splitsCompletely P s hs)) sections

end VacuumDescent.CubicalFibreModel.IntegralCMStage

/-- The reduced action on the selected integral basis realizes the two primitive
hypotheses for the very theta model read from it. -/
theorem PhysicalThetaStage.primitiveInputs {s : ℕ} {TM : ThetaModel P s} (S : PhysicalThetaStage TM) :
    GeometricSuppliers.IsPrimitiveSection TM ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ TM.F_vac 0)‖ = 1 := by
  exact ⟨GeometricSuppliers.isPrimitiveSection_of_v_eq_one S.primitiveContent,
    fun p _ _ ↦ S.vacuum ▸ S.geometry.unitOnDivision p⟩

/-- Retain the specified T7 exponential and both primitive conclusions when
the ordinary stage is viewed over its geometric complex fibre. -/
theorem PhysicalThetaStage.onVariety {s : ℕ} {TM : ThetaModel P s} (S : PhysicalThetaStage TM)
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 (P.E s)) Q]
    (u₀ : Uniformisation Q (P.Φ s × Unit → ℂ))
    (i : (Over.pullback (complexBase TM.K.val.toRingHom)).obj S.geometry.principal.group ≅ Q)
    (mark : ∀ z, S.geometry.uniformisation.expMap z ≫ i.hom = u₀.expMap z)
    (cm : ∀ (a : 𝓞 (P.E s)) z, u₀.expMap (cmActionFock (P.E s) Unit a z) = a • u₀.expMap z) :
    HasPrimitiveMarkedThetaModelOn P s Q u₀ :=
  ⟨TM, S, i, mark, S.geometry.isLinear_of_markedExponential u₀ i.hom mark cm, cm,
    S.primitiveInputs.2, S.primitiveInputs.1⟩

namespace VacuumDescent.CubicalFibreModel.IntegralCMStage

variable {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K] (G : IntegralCMStage P s K)

/-- Factorization of the translated rank-one vacuum in the specified local frame and parameters. -/
abbrev HasRankOneUpperAt (p : ℕ) [Fact p.Prime] [PadicPlace p] (t : P.Φ s → ℂ) (U : MvPowerSeries (P.Φ s) K)
    (X : P.Φ s → MvPowerSeries (P.Φ s) K) : Prop :=
      ∀ {δ : 𝓞 P.F} {M : ℕ}, M ≠ 0 → δ * star δ = (M : 𝓞 P.F) →
      ¬ p ∣ M → ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k →
      ∀ {x : Unit → 𝔸f (P.E s)},
        (∀ (i : Unit) (w : FinPlace (P.E s)), ↑p ∈ w.asIdeal →
          Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s))
            (algebraMap P.F (P.E s) (δ : P.F)) * x i)) ≤ 1) →
        ∃ H : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
          (((G.signedScalar.val) ^ Fintype.card Unit • (stdSpace (P.E s) Unit).jetSeriesPi
              (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * t τ)
              ((stdSpace (P.E s) Unit).finHeisenbergOp x (stdSpace (P.E s) Unit).vacElem)).map ιₚ) =
            (∏ u : Unit, (MvPowerSeries.rename (fun τ ↦ (τ, u))
              (U.map (ιₚ.comp K.val.toRingHom))) ^ M) *
            (H.map (valRingCp p).subtype).subst
              (fun y : P.Φ s × Unit ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2))
                ((X y.1).map (ιₚ.comp K.val.toRingHom)))

/-- The receiver requires the factorization at each admissible reading. -/
abbrev HasRankOneUpper (t : P.Φ s → ℂ) (U : MvPowerSeries (P.Φ s) K)
    (X : P.Φ s → MvPowerSeries (P.Φ s) K) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p], G.HasRankOneUpperAt p t U X

/-- Ordinary comparisons on the chosen graph. Rank one suffices for the analytic
frame and upper estimate. The signed integral section fixes its scalar. -/
structure ThetaCoordinateReadings where
  t : P.Φ s → ℂ
  ht : ∀ i, t i ≠ 0
  U : MvPowerSeries (P.Φ s) K
  hU : MvPowerSeries.constantCoeff U ≠ 0
  X : P.Φ s → MvPowerSeries (P.Φ s) K
  hX : ∀ i, MvPowerSeries.constantCoeff (X i) = 0
  hJ : IsUnit (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (X i)).det
  sections : HasPrincipalSplitSections (P := P) (s := s) G.principal G.parallelogram (G.signedScalar.val) t
  rankOne : ∃ F : MvPowerSeries (P.Φ s × Unit) K, F.map K.val.toRingHom =
    G.signedScalar.val • (stdSpace (P.E s) Unit).jetSeriesPi t (stdSpace (P.E s) Unit).vacElem
  upper : G.HasRankOneUpper t U X

/-- Split-prime coefficient estimates on the marked series. -/
structure SplitThetaCoordinates extends G.ThetaCoordinateReadings where
  splitUnit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
    ERH.SplitUnitAt (ιₚ.comp K.val.toRingHom) U X

/-- Geometric ordinary charts on each split fibre. -/
structure OrdinaryThetaCoordinates extends G.ThetaCoordinateReadings where
  charts : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
    Nonempty (OrdinaryFrameChart (G.principal.model G.parallelogram) (U.map (ιₚ.comp K.val.toRingHom))
      (fun j ↦ (X j).map (ιₚ.comp K.val.toRingHom)))

/-- The host constructor reads the common integral generator at every rank and prime.
Two-division comes from this stage's field, and each split-level scalar comes from
the pullback of the same generator on the integral level fibre. -/
theorem hostPrimitiveModelOn
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 (P.E s)) Q]
    (u₀ : Uniformisation Q (P.Φ s × Unit → ℂ))
    (i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ Q)
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = u₀.expMap z)
    (cm : ∀ (a : 𝓞 (P.E s)) z, u₀.expMap (cmActionFock (P.E s) Unit a z) = a • u₀.expMap z)
    (H : HostTheta P) (t : P.Φ s → ℂ)
    (unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p → ∀ τ, ‖ιₚ (t τ)‖ = 1) :
    let models := G.exists_overfield_with_halfReadings
    letI : NumberField models.choose := models.choose_spec.choose
    let fields := P.exists_field_of_splitProfile s t unit models.choose
    ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (h : fields.choose ≤ T),
      let stage := models.choose_spec.choose_spec.2 T (fields.choose_spec.2.1.trans h)
      let W := stage.choose
      ∀ (U₀ : MvPowerSeries (InfinitePlace k) T) (_hU₀ : U₀.map T.val.toRingHom = H.U)
        (Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) T) (_hY₀ : ∀ i, (Y₀ i).map T.val.toRingHom = H.Y i)
        (_integral : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ p ∣ P.q₁ s → p ≠ P.d →
          ¬ (p : ℤ) ∣ NumberField.discr k → H.IsIntegralAt p)
        (_split : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p → H.HasSplitUnitAt p),
        let a := W.signedScalar.val
        let weight := fun τ ↦ t τ * H.σ (P.placeRow s τ)
        HasPrincipalSplitSections (P := P) (s := s) W.principal W.parallelogram a weight →
        (∃ f : MvPowerSeries (P.Φ s × Unit) T, f.map T.val.toRingHom =
          a • (stdSpace (P.E s) Unit).jetSeriesPi weight (stdSpace (P.E s) Unit).vacElem) →
        HasPrimitiveMarkedThetaModelOn P s Q u₀ := by
  intro models fields T _ h stage W U₀ hU₀ Y₀ hY₀ integral split a weight sections jet
  obtain ⟨profile, roots⟩ := fields.choose_spec.2.2
  have ht := fun τ ↦ (profile τ).1
  have htK := fun τ ↦ h (profile τ).2
  have hζ := fun τ j ↦ h (roots τ j)
  obtain ⟨half, j, hmark⟩ := stage.choose_spec
  have ha := W.signedScalar.property.2.symm
  have tor := torsion_readings P s a W.principal.isSection (W.chart.torsionCharts W.principal.isSection) ha
  let TM := ThetaModel.ofHostThetaAndReadings H t ht T U₀ hU₀ Y₀ hY₀ htK hζ unit integral split
    a W.signedScalar.property.1 tor (fun p _ _ x ↦ by
      obtain ⟨γ, hγ⟩ := (finiteVacuumReadings_eq_ratShifts P s a).subset ⟨x, rfl⟩
      dsimp only at hγ
      rw [← hγ]
      exact tor p γ)
    (fun h₀ h₁ ne level s₀ s₁ norm coprime m hm d hd ↦
      (sections h₀ h₁ ne level s₀ s₁ norm coprime m hm d hd).imp
        fun _ h ↦ h.integralVacuum.norm_eq_one)
    jet (fun γ hγ ↦ ha ▸ half γ hγ)
  let S : PhysicalThetaStage TM := ⟨W, ha, rfl⟩
  apply S.onVariety u₀ (j ≪≫ i) _ cm
  intro z
  change W.uniformisation.expMap z ≫ j.hom ≫ i.hom = _
  rw [← Category.assoc, hmark, mark]

/-- The theta model read from these coordinates uses the given integral group
and its primitive section. The all-rank factorization is the product of the
rank-one factors. -/
def splitMarkedStage (D : G.SplitThetaCoordinates) (half : G.HasHalfReadings) :
    Σ TM : ThetaModel P s, PhysicalThetaStage TM := by
  let upper := fun {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
      (V : Space (P.E s) n ε) [V.IsStd] {p : ℕ} [Fact p.Prime] [PadicPlace p]
      {δ : 𝓞 P.F} {m : ℕ} (hm : m ≠ 0) (hδ : δ * star δ = (m : 𝓞 P.F))
      (hp : ¬p ∣ m) (hq : ¬p ∣ P.q₁ s) (hd : p ≠ P.d) (hdisc : ¬(p : ℤ) ∣ NumberField.discr k)
      {x : n → 𝔸f (P.E s)} (hx : ∀ (i : n) (w : FinPlace (P.E s)), ↑p ∈ w.asIdeal →
        Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) (δ : P.F)) * x i)) ≤ 1) ↦
    New.exists_upper_factorization_of_rankOne V (G.signedScalar.val)
      (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * D.t τ)
      (D.U.map (ιₚ.comp K.val.toRingHom)) (fun τ ↦ (D.X τ).map (ιₚ.comp K.val.toRingHom))
      (fun τ ↦ by rw [MvPowerSeries.constantCoeff_map, D.hX, map_zero]) m x
      (fun i ↦ D.upper hm hδ hp hq hd hdisc (fun _ w hw ↦ hx i w hw))
  have hscalar := G.signedScalar.property.2
  exact G.physicalStageOfSplitUnits D.t D.ht D.U D.hU D.X D.hX D.hJ D.splitUnit D.sections
    ⟨fun V _ ↦ Parameters.exists_jetSeriesPi_vacElem_of_rank_one V D.t _ K D.rankOne, fun γ hγ ↦ hscalar.symm ▸ half γ hγ,
      fun V _ x α ↦ Parameters.isAlgebraic_coeff_finHeisenbergOp_of_upper P s K _ D.t D.U D.X D.hX @upper
        (fun {p} _ _ hs ↦ D.splitUnit p hs)
        (P.exists_gt_prime_splitsCompletely_E s) V x α⟩ @upper

/-- Read split coefficients from the geometric ordinary charts. -/
def ordinaryMarkedStage (D : G.OrdinaryThetaCoordinates) (half : G.HasHalfReadings) :
    Σ TM : ThetaModel P s, PhysicalThetaStage TM :=
  G.splitMarkedStage { D.toThetaCoordinateReadings with
    splitUnit := fun p _ _ hs ↦ (D.charts p hs).elim fun C ↦
      C.splitUnitAt _ D.U D.X (ne_two_of_splitsCompletely P s hs) } half

/-- The given marking transports the two primitive inputs to the specified variety. -/
theorem ordinaryPrimitiveModelOn (D : G.OrdinaryThetaCoordinates) (half : G.HasHalfReadings)
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 (P.E s)) Q]
    (u₀ : Uniformisation Q (P.Φ s × Unit → ℂ))
    (i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ Q)
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = u₀.expMap z)
    (cm : ∀ (a : 𝓞 (P.E s)) z, u₀.expMap (cmActionFock (P.E s) Unit a z) = a • u₀.expMap z) :
    HasPrimitiveMarkedThetaModelOn P s Q u₀ :=
  (G.ordinaryMarkedStage D half).2.onVariety u₀ i mark cm

end VacuumDescent.CubicalFibreModel.IntegralCMStage

/-- From the descended T7 group, a marked reference power and rank-one
ordinary comparisons in a sufficiently large field, construct the registered
T5 witness. The coefficient field is free to grow beyond principalization. -/
theorem hasPrimitiveMarkedThetaModelOn_of_referencePower
    {K : IntermediateField ℚ ℂ} [NumberField K] {P : Parameters k} {s : ℕ}
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E s)) A]
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 (P.E s)) Q]
    (u₀ : Uniformisation Q (P.Φ s × Unit → ℂ)) (lat : u₀.lattice = realLattice (P.E s) Unit)
    (cm : ∀ (a : 𝓞 (P.E s)) z, u₀.expMap (cmActionFock (P.E s) Unit a z) = a • u₀.expMap z)
    (e : Q ≅ (Over.pullback (complexBase K.val.toRingHom)).obj A) [IsLinear (R := 𝓞 (P.E s)) e.hom]
    {I J : Type} (L : LineBundle Q.left I) (R : LineBundle A.left J) (cube : R.picClass.CubeLaw)
    (ref : ∃ x : ComplexPoint ((Over.pullback (complexBase K.val.toRingHom)).obj A),
      (L.pull e.inv.left).picClass =
        ((R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left).pull (translation x).left).picClass) {d : ℕ} (hd : d ≠ 0)
    (power : HasPolarizedProjectivePower (E := P.E s) L (atGeneric (O := ℂ) u₀.expMap) d)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff]
    : let stages := cofinal_halfReadings_on_markedVariety u₀
        (exists_integralCMStage_on_translatedMarkedVariety A u₀ lat cm e L R cube ref hd power coeff)
      let F := stages.choose
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (h : F ≤ T),
        let stage := stages.choose_spec.choose_spec.2.2 T h
        Nonempty stage.choose.OrdinaryThetaCoordinates → HasPrimitiveMarkedThetaModelOn P s Q u₀ := by
  intro stages F T _ h stage coords
  obtain ⟨half, i, mark⟩ := stage.choose_spec
  exact stage.choose.ordinaryPrimitiveModelOn coords.some half u₀ i mark cm

/-- One selected family carries all local comparisons. The divisor, Weil
action, section content and metric refer to its actual integral generator. -/
structure PhysicalCMModel (P : Parameters k) (M : ∀ s, ThetaModel P s) where
  localStage (s : ℕ) : PhysicalThetaStage (M s)
  good (s p : ℕ) [Fact p.Prime] [PadicPlace p] : ¬SplitsCompletely P.F p →
    (hq : ¬p ∣ P.q₁ s) → (hd : p ≠ P.d) →
    ‖ιₚ ((M s).K.val (MvPowerSeries.constantCoeff (M s).U))‖ ≤ 1 ∧
      (M s).HasGoodPrimeCubicalChart (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hq hd)
  pointedCharts (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    (M s).PointedCMCharts p ((localStage s).geometry.pointedBase p)
  tame (A : New.Data P) (l : A.Φ → ℕ) :
    (∀ τ, (A.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (A.weight τ : ℝ) + A.x ^ 42) →
    ∀ 𝔪 : Modulus A.E, 𝔪.ideal = .span {A.piM} →
    ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ A.M →
      let s := A.towerExp
      let D := (localStage s).geometry.principal
      let par := (localStage s).geometry.parallelogram
      ∃ C : GeometricSuppliers.TameVacuumChart (M s) l 𝔪 p,
        Nonempty (TameCMComparison D par (localStage s).geometry.uniformisation C)

namespace PhysicalCMModel

variable {M : ∀ s, ThetaModel P s} (G : PhysicalCMModel P M)

abbrev stage (s : ℕ) := (G.localStage s).geometry

/-- The selected group's base and the pointed formal data form the local presentation. -/
def pointed (s p : ℕ) [Fact p.Prime] [PadicPlace p] : (M s).PointedCMPresentation p :=
  ⟨(G.stage s).pointedBase p, G.pointedCharts s p⟩

/-- The comparison to the global line and exponential is part of the construction
of the local base. -/
def pointed_comparison (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    PointedCMComparison (G.stage s).principal (G.stage s).parallelogram (G.stage s).uniformisation (G.pointed s p) :=
  { projection := ((Over.mapPullbackAdj (integralBase (M s).K.val.toRingHom p)).counit.app (G.stage s).principal.group).left
    cartesian := IsPullback.of_hasPullback _ _
    line := LineBundle.IsIsomorphic.refl _
    marked := ((G.stage s).overPlace p).choose_spec.2.1 }

abbrev model (s : ℕ) := (G.stage s).principal.model (G.stage s).parallelogram

abbrev signedChart (s : ℕ) := signedChartsOfMarkedUniformisation (P := P) (n := s)
  (σ := (M s).K.val.toRingHom) (M := G.model s) (G.stage s).uniformisation (G.stage s).lattice
  (G.stage s).principal.isSection (G.stage s).divisor

theorem hasCMUniformisation (s : ℕ) : HasCMUniformisation (M s).K.val.toRingHom (G.model s) P s :=
  ⟨(G.stage s).uniformisation, (G.stage s).lattice⟩

/-- The height hypotheses concern the generator in the chosen basis at the
conjugate embeddings of the same coefficient field. -/
structure HeightComparison (H : SerreTensorHeight P.F) where
  fibres (s : ℕ) (w : InfinitePlace (M s).K) : ActualClassDivisor P s (M s).K.val.toRingHom
    w.embedding (G.model s) (G.stage s).principal.section (BottomCMTransport.canonical P _)
  degree (s : ℕ) : -(H.height (ModuleCat.of (𝓞 P.F) (halfIdealModule P s)) / 2 +
      (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi)) ≤
    (vacuumMetric (M := G.model s) (G.stage s).principal.basis (fun w ↦
      actualClassUniformization ((fibres s w).toFibreChart (G.stage s).principal.isSection))).normalizedDegree

/-- Construct all fields used by the cubical-section endpoint from the marked
model, the Weil comparison and the height formula on its conjugate fibres. -/
def thetaModelSection {H : SerreTensorHeight P.F} (B : G.HeightComparison H) (s : ℕ)
    (dimension : (G.stage s).HasPowerDimension) :
    ThetaModelSection P s (M s) H :=
  ThetaModelSection.ofPrincipalThetaModel_of_par (G.stage s).principal (G.stage s).parallelogram
    (G.stage s).uniformisation (G.stage s).lattice
    (G.stage s).divisor (G.localStage s).vacuum ((G.stage s).weilComparison_of_dimension dimension) (B.fibres s) (G.localStage s).primitiveContent (B.degree s)

include G in
theorem offLevelFiniteJetImage :
    GeometricSuppliers.FixedMarginalFiniteJetImageOffLevel M :=
  GeometricSuppliers.fixedMarginalFiniteJetImageOffLevel_of_tameVacuumCharts M
    (fun s ↦ (G.localStage s).primitiveInputs.1)
    (fun A l hl 𝔪 h𝔪 p _ _ hp ↦ (G.tame A l hl 𝔪 h𝔪 p hp).elim fun C _ ↦ ⟨C⟩)

end PhysicalCMModel

/-- The marked complex fibre determines the relative dimension everywhere on the good
arithmetic group. Every smooth chart meets the complex fibre, on which the dimension is
the dimension of the domain of the physical exponential. -/
theorem smoothOfRelativeDimension_of_cmVariety {T : IntermediateField ℚ ℂ} [NumberField T]
    (P : Parameters k) (s : ℕ) (B : Over (Spec (CommRingCat.of (𝓞 T)))) [IsAbelianScheme B]
    (i : (Over.pullback (complexBase T.val.toRingHom)).obj B ≅ P.cmVariety s) :
    SmoothOfRelativeDimension (Fintype.card (P.Φ s)) B.hom := by
  let b := complexBase T.val.toRingHom
  let f := T.val.toRingHom.comp (algebraMap (𝓞 T) T)
  have : IsDominant b :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).2 (by
      rw [(RingHom.injective_iff_ker_eq_bot f).mp
        (T.val.injective.comp (IsFractionRing.injective (𝓞 T) T))]
      exact bot_le)⟩
  have hb : IsDenseFamily (fun _ : Spec (CommRingCat.of ℂ) ↦ b) := by
    convert b.denseRange
    exact congrArg _ (by subsingleton)
  let pts := Over.mk b ⟶ B
  have dense : IsDenseFamily (fun y : pts ↦ y.left) :=
    hb.of_fibres B.hom (fun _ y hy ↦ ⟨Over.homMk y hy, rfl⟩)
  refine New.AddObj.smoothOfRelativeDimension_of_fibres (η := fun _ : pts ↦ b)
    (y := fun y ↦ y) dense (fun _ d hd ↦ ?_)
  have dim : SmoothOfRelativeDimension d (P.cmVariety s).hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback
      (IsPullback.of_horiz_isIso (fst := i.inv.left) (g := 𝟙 _)
        ⟨(Over.w i.inv).trans (Category.comp_id _).symm⟩) hd
  obtain ⟨v⟩ := (P.isProjEmbedding_cmVarietyBundle s).nonempty_uniformisation dim
  let u := P.cmVarietyUniformisation s
  obtain ⟨e, _⟩ := v.exists_linearEquiv_of_exponential u.expMap (u.immersive 0).1
    u.surjective u.lattice (fun z ↦ (u.eq_zero_iff z).symm)
  simpa using e.toLinearEquiv.finrank_eq.symm

/-- The normalized section on the arithmetic half-ideal at stage zero
supplies the integral vacuum for all stages over every totally real field. -/
theorem _root_.New.Parameters.hasIntegralVacuum_of_physicalCMFibre (P : Parameters k) : P.HasIntegralVacuum := by
  let D := physicalCMFibre P 0
  obtain ⟨c, hc⟩ := D.existsUnique_vacuumCoefficient.exists
  exact New.Parameters.hasIntegralVacuum_of_oneStage_isAlgebraic (s₀ := 0) c.ne_zero
    (D.isAlgebraic_vacuumReading hc)

/-- At every nonzero CM level, the tame projective system and integral
marked Lie directions on the actual stage supply the endpoint sections.
The relative dimension comes from the specified complex marking. -/
theorem VacuumDescent.CubicalFibreModel.IntegralCMStage.markedEndpointSections_of_physicalLie
    {K : IntermediateField ℚ ℂ} [NumberField K] {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (G : IntegralCMStage P s K) {M : ThetaModel P s}
    (i : (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group ≅ P.cmVariety s)
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation s).expMap z)
    (coordinates : M.PointedCMCharts p (G.pointedBase p))
    {δ : 𝓞 (P.E s)} (hδ : δ ≠ 0) : M.HasMarkedEndpointSections (p := p) δ := by
  let C : M.PointedCMPresentation p := ⟨G.pointedBase p, coordinates⟩
  have dim := smoothOfRelativeDimension_of_cmVariety P s G.principal.group i
  have localDim := (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
    (IsPullback.of_hasPullback G.principal.group.hom (integralBase K.val.toRingHom p)) dim
  exact (C.integralLiePresentation localDim (fun a x y ↦ G.pointedBase_rosati p i mark a x y)).hasMarkedEndpointSections
    P.hasIntegralVacuum_of_physicalCMFibre hδ

/-- Principalizing and then adjoining the half readings preserves the geometric
height of the specified arithmetic group whenever it has a projective embedding. -/
theorem VacuumDescent.CubicalFibreModel.IntegralCMStage.faltingsHeight_eq_of_baseChange
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T] {s : ℕ} (G : IntegralCMStage P s T)
    (B : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme B] [ModuleObj (𝓞 (P.E s)) B]
    (arithmetic : G.IsBaseChangeOf B) (e : P.cmVariety s ≅ (Over.pullback (complexBase K.val.toRingHom)).obj B)
    {J : Type} [Finite J] {N : LineBundle B.left J} (emb : N.IsProjEmbedding B.hom) :
    Arakelov.faltingsHeight G.principal.group = Arakelov.faltingsHeight B := by
  let := G.action
  obtain ⟨j, π, hπ⟩ := arithmetic
  have cart := hπ.isPullback
  let points (U : Over (Spec (CommRingCat.of (𝓞 T)))) :=
    (hπ.pointEquiv (T := U)).toLinearMap.toAddMonoidHom
  let : ModuleObj ℤ B := ⟨by simp [AddGrpObj.comp_zsmul]⟩
  let : ModuleObj ℤ G.principal.group := ⟨by simp [AddGrpObj.comp_zsmul]⟩
  have hz : IsGroupBaseChange (R := ℤ) (specMap (ringOfIntegersIncl j)) π :=
    ⟨cart, fun {U} ↦ (points U).toIntLinearMap.isLinear⟩
  exact Arakelov.faltingsHeight_ringHom (IntermediateField.inclusion j).toRingHom emb
    (smoothOfRelativeDimension_of_cmVariety P s B e.symm) hz

/-- All sufficiently large coefficient fields carry the primitive stage, with its
CM-linear marking and the normalized section on the named signed line. -/
def HasCofinalPhysicalThetaStages (P : Parameters k) (s : ℕ) {K₁ : IntermediateField ℚ ℂ} [NumberField K₁]
    (B : Over (Spec (CommRingCat.of (𝓞 K₁)))) [IsAbelianScheme B] [ModuleObj (𝓞 (P.E s)) B] : Prop :=
  let Q := P.cmVariety s
  let u := P.cmVarietyUniformisation s
  let L := (physicalSignedModel P s).line
  ∀ (coeff : IntermediateField ℚ ℂ) [NumberField coeff],
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K₁ ≤ F ∧ coeff ≤ F ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F ≤ T → ∃ G : IntegralCMStage P s T,
        G.IsBaseChangeOf B ∧ G.HasHalfReadings ∧ SmoothOfRelativeDimension (Fintype.card (P.Φ s)) G.principal.group.hom ∧
        (∀ {J : Type} [Finite J] (N : LineBundle B.left J), N.IsProjEmbedding B.hom →
          Arakelov.faltingsHeight G.principal.group = Arakelov.faltingsHeight B) ∧
        (∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ Q,
          (∀ z, G.uniformisation.expMap z ≫ i.hom = u.expMap z) ∧
          (letI := G.action; IsLinear (R := 𝓞 (P.E s)) i.hom) ∧
          let X := (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group
          let π : X.left ⟶ G.principal.group.left :=
            ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app G.principal.group).left
          (G.principal.line.pull (i.inv.left ≫ π)).picClass = L.picClass ∧
          ∃! φ : (G.principal.line.pull π).H0 ℂ ≃ₗ[ℂ] L.H0 ℂ,
            IsSectionLift L (G.principal.line.pull π) i.inv.left φ ∧
            φ (G.toMarkedPrincipalCMStage.complexGenerator P s) = (physicalSignedLine P s).basis ()) ∧
        (Nonempty G.OrdinaryThetaCoordinates → HasPrimitiveMarkedThetaModelOn P s Q u)

/-- Principalize on a supplied marked integral CM group. This accepts the output of
either good-open gluing or the Serre tensor of a marked bottom model. -/
theorem exists_physicalHalfIdeal_primitiveModel_of_markedGroup (P : Parameters k) (s : ℕ)
    {K₁ : IntermediateField ℚ ℂ} [NumberField K₁]
    (B : Over (Spec (CommRingCat.of (𝓞 K₁)))) [IsAbelianScheme B] [ModuleObj (𝓞 (P.E s)) B]
    (e : P.cmVariety s ≅ (Over.pullback (complexBase K₁.val.toRingHom)).obj B)
    [IsLinear (R := 𝓞 (P.E s)) e.hom] :
    ∀ c : Pic ((Over.pullback (specMap (algebraMap (𝓞 K₁) K₁))).obj B).left,
      ∃ (J' : Type) (R : LineBundle B.left J'),
        Pic.pull (pullback.fst B.hom (specMap (algebraMap (𝓞 K₁) K₁))) R.picClass = c ∧
        R.picClass.atPoint (0 : 𝟙_ _ ⟶ B) = 0 ∧
        ((∃ q : ComplexPoint ((Over.pullback (complexBase K₁.val.toRingHom)).obj B),
          ((physicalSignedModel P s).line.pull e.inv.left).picClass = Pic.pull (translation q).left (Pic.pull (complexToNumberFieldFibre B) c)) →
          HasCofinalPhysicalThetaStages P s B) := by
  intro c
  obtain ⟨J, R, generic, zero, complex⟩ := exists_integralReference_of_numberFieldClass B c
  refine ⟨J, R, generic, zero, ?_⟩
  intro ref coeff _
  obtain ⟨q, hq⟩ := ref
  obtain ⟨F, nf, kF, cF, family⟩ := exists_integralCMStage_over_physicalSignedLine P s B e R
    ⟨q, hq.trans (congrArg (Pic.pull (translation q).left) complex.symm)⟩ coeff
  refine ⟨F, nf, kF, cF, fun T _ ext ↦ ?_⟩
  obtain ⟨G, arithmetic, half, i, mark⟩ := family T ext
  have cm := P.cmVarietyUniformisation_smul s
  exact ⟨G, arithmetic, half, smoothOfRelativeDimension_of_cmVariety P s G.principal.group i,
    fun _ emb ↦ G.faltingsHeight_eq_of_baseChange B arithmetic e emb,
    ⟨i, mark, G.isLinear_of_markedExponential (P.cmVarietyUniformisation s) i.hom mark cm,
      G.toMarkedPrincipalCMStage.line_on_cmVariety P s i mark,
      G.toMarkedPrincipalCMStage.existsUnique_normalizedSectionIso P s i mark⟩,
    fun coords ↦ G.ordinaryPrimitiveModelOn coords.some half (P.cmVarietyUniformisation s) i mark cm⟩

/-- On the named half-ideal variety, compatible arithmetic opens and a number-field
polarization give a rigidified integral reference. Its cube law principalizes the
signed line, and ordinary coordinates yield the primitive model on that same fibre. -/
theorem exists_physicalHalfIdeal_primitiveModel (P : Parameters k) (s : ℕ) :
    let Q := P.cmVariety s
    ∀ {K : Type} [Field K] [NumberField K] {K₁ : IntermediateField ℚ ℂ} [NumberField K₁] [Algebra K K₁] [IsGalois K K₁]
      (U₀ : (Spec (CommRingCat.of (𝓞 K))).Opens)
      (hU₀ : (U₀ : Set (Spec (CommRingCat.of (𝓞 K)))).Nonempty)
      (A₀ : Over (U₀ : Scheme.{0})) [IsAbelianScheme A₀] [ModuleObj (𝓞 (P.E s)) A₀]
      (_models : HasGaloisGoodOpens K₁ (𝓞 (P.E s)) U₀ A₀)
      (π : (Over.map (specMap (K₁.val.toRingHom.comp (algebraMap K K₁)) ≫ genericInclOfNonempty (K := K) U₀ hU₀)).obj Q ⟶ A₀)
      (_hQ : IsGroupBaseChange (R := 𝓞 (P.E s)) _ π),
    ∃ (B : Over (Spec (CommRingCat.of (𝓞 K₁)))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B)
      (e : Q ≅ (Over.pullback (complexBase K₁.val.toRingHom)).obj B), IsLinear (R := 𝓞 (P.E s)) e.hom ∧
    ∀ c : Pic ((Over.pullback (specMap (algebraMap (𝓞 K₁) K₁))).obj B).left,
      ∃ (J' : Type) (R : LineBundle B.left J'),
        Pic.pull (pullback.fst B.hom (specMap (algebraMap (𝓞 K₁) K₁))) R.picClass = c ∧
        R.picClass.atPoint (0 : 𝟙_ _ ⟶ B) = 0 ∧
        ((∃ q : ComplexPoint ((Over.pullback (complexBase K₁.val.toRingHom)).obj B),
          ((physicalSignedModel P s).line.pull e.inv.left).picClass = Pic.pull (translation q).left (Pic.pull (complexToNumberFieldFibre B) c)) →
          HasCofinalPhysicalThetaStages P s B) := by
  intro Q K _ _ K₁ _ _ _ U₀ hU₀ A₀ _ _ models π hQ
  obtain ⟨B, abB, actB, e, he⟩ := exists_markedGroup_of_galoisGoodOpens (P := P) (s := s)
    U₀ hU₀ A₀ models π hQ
  let : IsLinear (R := 𝓞 (P.E s)) e.hom := he
  exact ⟨B, abB, actB, e, he, exists_physicalHalfIdeal_primitiveModel_of_markedGroup P s B e⟩

/-- A polarization on the original marked number-field fibre, compared up to
translation with the signed complex line, extends to the integral group
constructed from the completed local models. Every cofinal primitive stage
lies over that group. -/
theorem exists_physicalHalfIdeal_primitiveModel_of_completedModels (P : Parameters k) (s : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (X : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {π : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (mark : IsGroupBaseChange (R := 𝓞 (P.E s)) _ π)
    (good : ∀ v, ModelDescent.HasCompleteGoodModelAt X v) (c : Pic X.left)
    (ref : ∃ x : ComplexPoint (P.cmVariety s),
      (physicalSignedModel P s).line.picClass = Pic.pull (translation x).left (Pic.pull π.left c)) :
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (incl : K ≤ T)
      (B : Over (Spec (CommRingCat.of (𝓞 T)))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B)
      (e : P.cmVariety s ≅ (Over.pullback (complexBase T.val.toRingHom)).obj B)
      (ψ : (Over.map (specMap (IntermediateField.inclusion incl).toRingHom)).obj
        ((Over.pullback (specMap (algebraMap (𝓞 T) T))).obj B) ⟶ X),
      IsLinear (R := 𝓞 (P.E s)) e.hom ∧ IsGroupBaseChange (R := 𝓞 (P.E s)) _ ψ ∧
      e.hom.left ≫ complexToNumberFieldFibre B ≫ ψ.left = π.left ∧ HasCofinalPhysicalThetaStages P s B := by
  obtain ⟨T, nf, hK, B, ab, act, e, lin, ψ, hψ, square⟩ :=
    exists_cmVariety_integral_group_over_genericModel P s X mark good
  let : IsLinear (R := 𝓞 (P.E s)) e.hom := lin
  obtain ⟨x, hx⟩ := ref
  obtain ⟨_, _, _, _, stages⟩ :=
    exists_physicalHalfIdeal_primitiveModel_of_markedGroup P s B e (Pic.pull ψ.left c)
  refine ⟨T, nf, hK, B, ab, act, e, ψ, lin, hψ, square, stages ⟨x ≫ e.hom, ?_⟩⟩
  let : IsAddMonHom e.hom := lin.toIsAddMonHom
  have trans : (e.inv ≫ translation x ≫ e.hom) = translation (x ≫ e.hom) := by
    unfold translation
    rw [AddMonObj.add_comp, AddMonObj.comp_add]
    simp [← Category.assoc]
    exact congrArg (· + _) e.inv_hom_id
  change Pic.pull e.inv.left (physicalSignedLine P s).line.picClass = _
  change (physicalSignedLine P s).line.picClass = _ at hx
  rw [hx, ← square]
  simp only [← Pic.pull_comp]
  apply congrArg (fun f ↦ Pic.pull f c)
  simpa only [Over.comp_left, Category.assoc] using
    congrArg (fun f ↦ f.left ≫ complexToNumberFieldFibre B ≫ ψ.left) trans

/-- A cofinal family over an extension of the coefficient integers is still
a family over the specified original group, with the height of that group. -/
private theorem cofinalPhysicalThetaStages_of_baseChange {K T : IntermediateField ℚ ℂ}
    [NumberField K] [NumberField T] (P : Parameters k) (s : ℕ) (inc : K ≤ T)
    (B : Over (Spec (.of (𝓞 K)))) [IsAbelianScheme B] [ModuleObj (𝓞 (P.E s)) B]
    (e : P.cmVariety s ≅ (Over.pullback (complexBase K.val.toRingHom)).obj B)
    (family : HasCofinalPhysicalThetaStages P s ((Over.pullback (specMap (ringOfIntegersIncl inc))).obj B)) :
    HasCofinalPhysicalThetaStages P s B := by
  intro coeff _
  obtain ⟨F, nf, tF, cF, stages⟩ := family coeff
  refine ⟨F, nf, inc.trans tF, cF, fun U _ hU ↦ ?_⟩
  obtain ⟨G, model, half, dim, _, signed, ordinary⟩ := stages U hU
  let := G.action
  obtain ⟨j, π, hπ⟩ := model
  have comp : specMap (ringOfIntegersIncl j) ≫ specMap (ringOfIntegersIncl inc) =
      specMap (ringOfIntegersIncl (inc.trans j)) := ModelDescent.spMap_comp_eq rfl
  obtain ⟨v, hv, _⟩ := ModelDescent.compose_linear_base_changes comp hπ
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := B) _)
  have orig : G.IsBaseChangeOf B := ⟨inc.trans j, v, hv⟩
  exact ⟨G, orig, half, dim, fun _ emb ↦ G.faltingsHeight_eq_of_baseChange B orig e emb, signed, ordinary⟩

/-- On any specified good integral group with the physical complex marking,
the signed reference and the normalized primitive stages exist after extending
coefficients. All later stages are Cartesian over this very group. -/
theorem hasCofinalPhysicalThetaStages_of_markedIntegralGroup
    {K : IntermediateField ℚ ℂ} [NumberField K] (P : Parameters k) (s : ℕ)
    (B : Over (Spec (.of (𝓞 K)))) [IsAbelianScheme B] [ModuleObj (𝓞 (P.E s)) B]
    (e : P.cmVariety s ≅ (Over.pullback (complexBase K.val.toRingHom)).obj B)
    [IsLinear (R := 𝓞 (P.E s)) e.hom] : HasCofinalPhysicalThetaStages P s B := by
  let η := specMap (algebraMap (𝓞 K) K)
  let X := (Over.pullback η).obj B
  have hB := ModelDescent.change_source_by_iso
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := B) (complexBase K.val.toRingHom)) e
  obtain ⟨p, hp, fp⟩ := ModelDescent.factor_linear_base_change (specMap K.val.toRingHom) η
    (ModelDescent.spMap_comp_eq rfl) hB
  obtain ⟨T, nf, inc, c, j, fj, sj, signed⟩ := exists_cmVariety_numberField_signedClass P s X hp
  let := (IntermediateField.inclusion inc).toRingHom.toAlgebra
  let g := specMap (ringOfIntegersIncl inc)
  let C := (Over.pullback g).obj B
  let t := specMap (algebraMap (𝓞 T) T)
  let Y := (Over.pullback t).obj C
  let Z := (Over.pullback (complexBase T.val.toRingHom)).obj C
  let f := specMap (algebraMap K T)
  have sq : t ≫ g = f ≫ η :=
    (ModelDescent.spMap_comp_eq (f := ringOfIntegersIncl inc) (g := algebraMap (𝓞 T) T) rfl).trans
      (ModelDescent.spMap_comp_eq (f := algebraMap (𝓞 K) K) (g := algebraMap K T)
        (h := (algebraMap (𝓞 T) T).comp (ringOfIntegersIncl inc)) rfl).symm
  obtain ⟨a, ha, fa⟩ := ModelDescent.compose_linear_base_changes sq
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := C) t)
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := B) g)
  obtain ⟨u, hu, fu⟩ := ModelDescent.factor_linear_base_change f η rfl ha
  let v : Y.left ⟶ (ThetaPushforward.schemeOver (S := T) X).left :=
    pullback.lift u.left Y.hom (Over.w u)
  obtain ⟨z, hz, fz⟩ := ModelDescent.factor_linear_base_change (specMap T.val.toRingHom) t
    (ModelDescent.spMap_comp_eq rfl)
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := C) (complexBase T.val.toRingHom))
  have zleft : z.left = complexToNumberFieldFibre C := by
    apply pullback.hom_ext
    · exact fz.trans (pullback.lift_fst ..).symm
    · exact (Over.w z).trans (pullback.lift_snd ..).symm
  obtain ⟨w, hw, fw⟩ := ModelDescent.compose_linear_base_changes (d := specMap K.val.toRingHom)
    (ModelDescent.spMap_comp_eq rfl) hz hu
  obtain ⟨i, lin, fi⟩ := ModelDescent.exists_linearIso_over_model hp hw
  have fi' : i.hom.left ≫ (complexToNumberFieldFibre C ≫ u.left) = p.left := by
    rw [← zleft, ← fw]
    exact congrArg (fun m ↦ m.left) fi
  have comm : (i.hom.left ≫ complexToNumberFieldFibre C) ≫ v = j := by
    apply pullback.hom_ext
    · rw [Category.assoc, show v ≫ pullback.fst _ _ = u.left from pullback.lift_fst .., Category.assoc, fi', fj]
    · rw [Category.assoc, show v ≫ pullback.snd _ _ = Y.hom from pullback.lift_snd .., Category.assoc,
        show complexToNumberFieldFibre C ≫ Y.hom = Z.hom ≫ specMap T.val.toRingHom from pullback.lift_snd ..,
        ← Category.assoc, Over.w i.hom, sj]
  apply cofinalPhysicalThetaStages_of_baseChange P s inc B e
  obtain ⟨_, _, _, _, stages⟩ := exists_physicalHalfIdeal_primitiveModel_of_markedGroup P s C i (Pic.pull v c)
  apply stages
  refine ⟨0, ?_⟩
  rw [show translation (0 : ComplexPoint Z) = 𝟙 Z by simp [translation, AddMonObj.comp_zero],
    Over.id_left, Pic.pull_id]
  change Pic.pull i.inv.left (physicalSignedLine P s).line.picClass = _
  rw [← signed, ← comm, Pic.pull_comp, Pic.pull_comp, ← Pic.pull_comp i.hom.left i.inv.left,
    ← Over.comp_left, i.inv_hom_id, Over.id_left, Pic.pull_id]

/-- The number-field class of the signed theta line and the good integral
group are brought to one coefficient field. Its generic projection and the
original complex marking give exactly the normalized physical class. -/
theorem exists_cofinalPhysicalThetaStages_of_markedCompletedModel
    (P : Parameters k) (s : ℕ) {K : IntermediateField ℚ ℂ} [NumberField K]
    (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p) (good : ∀ v, ModelDescent.HasCompleteGoodModelAt X v) :
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (B : Over (Spec (.of (𝓞 T))))
      (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B), HasCofinalPhysicalThetaStages P s B := by
  obtain ⟨T, nf, _, B, ab, act, e, lin⟩ := exists_cmVariety_integral_group_of_completed_models P s X hp good
  exact ⟨T, nf, B, ab, act, hasCofinalPhysicalThetaStages_of_markedIntegralGroup P s B e⟩

/-- Every place in the good open already has a completed model on the
selected signed arithmetic fibre. Supplying the other places produces a
global group whose generic projection recovers this fibre's marking. -/
theorem _root_.ERH.VacuumDescent.CubicalFibreModel.PhysicalCMFibre.cofinal_of_remaining_places
    {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) :
    ∃ W : (Spec (.of (𝓞 D.K))).Opens, (W : Set (Spec (.of (𝓞 D.K))))ᶜ.Finite ∧
        (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.K),
          (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 D.K)) ∈ W → ModelDescent.HasCompleteGoodModelAt D.group v) ∧
        ((∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.K),
          (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 D.K)) ∉ W → ModelDescent.HasCompleteGoodModelAt D.group v) →
          ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (inc : D.K ≤ T)
            (B : Over (Spec (.of (𝓞 T)))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B)
            (e : P.cmVariety s ≅ (Over.pullback (complexBase T.val.toRingHom)).obj B)
            (v : (Over.map (specMap (IntermediateField.inclusion inc).toRingHom)).obj
              ((Over.pullback (specMap (algebraMap (𝓞 T) T))).obj B) ⟶ D.group),
            IsLinear (R := 𝓞 (P.E s)) e.hom ∧ IsGroupBaseChange (R := 𝓞 (P.E s)) _ v ∧
            e.hom.left ≫ complexToNumberFieldFibre B ≫ v.left = D.projection.left ∧ HasCofinalPhysicalThetaStages P s B ∧
            ∃ (I : Type) (L : LineBundle B.left I) (r : I → PointFn (Spec (.of (𝓞 T))))
              (frame : (L.pull (0 : 𝟙_ _ ⟶ B).left).IsFrame r)
              (symm : (L.pull (-𝟙 B).left).IsIsomorphic L) (_ : L.picClass.CubeLaw)
              (par : L.picClass.ParallelogramLaw),
              Pic.pull (pullback.fst B.hom (specMap (algebraMap (𝓞 T) T))) L.picClass = Pic.pull v.left D.line.picClass ∧
              Pic.pull (e.hom.left ≫ pullback.fst B.hom (complexBase T.val.toRingHom)) L.picClass =
                (physicalSignedLine P s).line.picClass ∧
              ∃ u : Uniformisation ((Over.pullback (complexBase T.val.toRingHom)).obj B) (P.Φ s × Unit → ℂ),
                (∀ z, u.expMap z = (P.cmVarietyUniformisation s).expMap z ≫ e.hom) ∧
                HasMarkedPrincipalization (P := P) (n := s) (M := ofParallelogram B L r frame par) u symm) := by
  obtain ⟨r, _, U, loc, _, B₀, _, _, p₀, hp₀, _⟩ := D.exists_signedPrincipalOpen
  let b := specMap (algebraMap (𝓞 D.K) U)
  have : IsOpenImmersion b := IsOpenImmersion.of_isLocalization r
  let W := b.opensRange
  have ne : (W : Set (Spec (.of (𝓞 D.K)))).Nonempty :=
    ⟨_, specMap U.val.toRingHom (IsLocalRing.closedPoint D.K), rfl⟩
  let η := genericInclOfNonempty (K := D.K) W ne
  have eqn : η ≫ b.isoOpensRange.inv = specMap U.val.toRingHom := by
    apply (cancel_mono b).mp
    rw [Category.assoc, b.isoOpensRange_inv_comp]
    exact (genericInclOfNonempty_comp W ne).trans (ModelDescent.spMap_comp_eq U.val.comp_algebraMap).symm
  obtain ⟨v, hv, _⟩ := ModelDescent.factor_linear_base_change η b.isoOpensRange.inv eqn hp₀
  have good := ModelDescent.hasCompleteGoodModelAt_of_mem_open D.group _ hv
  refine ⟨W,
    (DedekindSpec.finite_compl_and_closed_of_isOpen_nonempty W ne).1, good, fun bad ↦ ?_⟩
  have all (v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.K)) : ModelDescent.HasCompleteGoodModelAt D.group v :=
    if h : (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 D.K)) ∈ W then good v h else bad v h
  have zero : translation (0 : ComplexPoint (P.cmVariety s)) = 𝟙 _ := by simp [translation, AddMonObj.comp_zero]
  obtain ⟨T, nf, inc, B, ab, act, e, v, lin, hv, sq, stages⟩ :=
    exists_physicalHalfIdeal_primitiveModel_of_completedModels P s D.group D.cartesian all D.line.picClass
      ⟨0, by rw [zero, Over.id_left, Pic.pull_id, D.signed]; rfl⟩
  obtain ⟨I, L, r, frame, symm, cube, par, gen⟩ := D.exists_integralLine inc B hv
  have fst : complexToNumberFieldFibre B ≫ pullback.fst B.hom (specMap (algebraMap (𝓞 T) T)) =
      pullback.fst B.hom (complexBase T.val.toRingHom) := pullback.lift_fst ..
  have signed : Pic.pull (e.hom.left ≫ pullback.fst B.hom (complexBase T.val.toRingHom)) L.picClass =
      (physicalSignedLine P s).line.picClass := by
    rw [← fst, Pic.pull_comp, Pic.pull_comp, gen, ← Pic.pull_comp, ← Pic.pull_comp, Category.assoc, sq, D.signed]
  refine ⟨T, nf, inc, B, ab, act, e, v, lin, hv, sq, stages, I, L, r, frame, symm, cube, par, gen, signed,
    (P.cmVarietyUniformisation s).ofIso e (fun x y ↦ add_comp x y e.hom), fun _ ↦ rfl, ?_⟩
  exact markedPrincipalization_of_signedClass P s (ofParallelogram B L r frame par) e (additive := inferInstanceAs (IsAdditive e.hom)) par symm signed

/-- The selected basis has its intrinsic rigidified Weil coefficient and the
signed line has perfect division pairing before any condition on the
remaining places. On an everywhere-good lift the extended integral line
realizes the same perfect pairing at every level. -/
theorem _root_.ERH.VacuumDescent.CubicalFibreModel.PhysicalCMFibre.cofinal_polarized_models
    {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) :
    (∃! c : ℂˣ, D.IsVacuumCoefficient c) ∧
    (∀ m : ℕ, m ≠ 0 → HasPhysicalDivisionPairing P s (D.line.pull D.projection.left) m) ∧
    ∃ W : (Spec (.of (𝓞 D.K))).Opens, (W : Set (Spec (.of (𝓞 D.K))))ᶜ.Finite ∧
        (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.K),
          (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 D.K)) ∈ W → ModelDescent.HasCompleteGoodModelAt D.group v) ∧
        ((∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.K),
          (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 D.K)) ∉ W → ModelDescent.HasCompleteGoodModelAt D.group v) →
          ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (inc : D.K ≤ T)
            (B : Over (Spec (.of (𝓞 T)))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B)
            (e : P.cmVariety s ≅ (Over.pullback (complexBase T.val.toRingHom)).obj B)
            (v : (Over.map (specMap (IntermediateField.inclusion inc).toRingHom)).obj
              ((Over.pullback (specMap (algebraMap (𝓞 T) T))).obj B) ⟶ D.group),
            IsLinear (R := 𝓞 (P.E s)) e.hom ∧ IsGroupBaseChange (R := 𝓞 (P.E s)) _ v ∧
            e.hom.left ≫ complexToNumberFieldFibre B ≫ v.left = D.projection.left ∧ HasCofinalPhysicalThetaStages P s B ∧
            ∃ (I : Type) (L : LineBundle B.left I) (r : I → PointFn (Spec (.of (𝓞 T)))),
              (L.pull (0 : 𝟙_ _ ⟶ B).left).IsFrame r ∧ (L.pull (-𝟙 B).left).IsIsomorphic L ∧
              L.picClass.CubeLaw ∧ L.picClass.ParallelogramLaw ∧
              Pic.pull (pullback.fst B.hom (specMap (algebraMap (𝓞 T) T))) L.picClass = Pic.pull v.left D.line.picClass ∧
              Pic.pull (e.hom.left ≫ pullback.fst B.hom (complexBase T.val.toRingHom)) L.picClass =
                (physicalSignedLine P s).line.picClass ∧
              ∀ m : ℕ, m ≠ 0 → HasPhysicalDivisionPairing P s
                (L.pull (e.hom.left ≫ pullback.fst B.hom (complexBase T.val.toRingHom))) m) := by
  obtain ⟨W, finite, good, finish⟩ := D.cofinal_of_remaining_places
  refine ⟨D.existsUnique_vacuumCoefficient, fun m hm ↦ D.markedDivisionPairing hm, W, finite, good, fun bad ↦ ?_⟩
  obtain ⟨T, nf, inc, B, ab, act, e, v, linear, cart, square, stages, I, L, r, frame, symm, cube, par, gen, _⟩ := finish bad
  have fst : complexToNumberFieldFibre B ≫ pullback.fst B.hom (specMap (algebraMap (𝓞 T) T)) =
      pullback.fst B.hom (complexBase T.val.toRingHom) := pullback.lift_fst ..
  have cls : Pic.pull (e.hom.left ≫ pullback.fst B.hom (complexBase T.val.toRingHom)) L.picClass =
      (physicalSignedLine P s).line.picClass := by
    rw [← fst, Pic.pull_comp, Pic.pull_comp, gen, ← Pic.pull_comp, ← Pic.pull_comp, Category.assoc, square, D.signed]
  refine ⟨T, nf, inc, B, ab, act, e, v, linear, cart, square, stages, I, L, r, frame, symm, cube, par, gen, cls, ?_⟩
  exact fun m hm ↦ physicalDivisionPairing_of_signedClass P s _ cls hm

/-- Choose the group and the signed generic class together before selecting
its integral good open. Only the finitely many omitted places require
potential good reduction to construct the full cofinal family. -/
theorem exists_physicalHalfIdeal_cofinal_of_remaining_places (P : Parameters k) (s : ℕ) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (X : Over (Spec (.of K)))
      (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 (P.E s)) X)
      (p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X)
      (_ : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p) (c : Pic X.left),
      Pic.pull p.left c = (physicalSignedLine P s).line.picClass ∧
      ∃ W : (Spec (.of (𝓞 K))).Opens, (W : Set (Spec (.of (𝓞 K))))ᶜ.Finite ∧
        (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 K)) ∈ W → ModelDescent.HasCompleteGoodModelAt X v) ∧
        ((∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 K)) ∉ W → ModelDescent.HasCompleteGoodModelAt X v) →
          ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (inc : K ≤ T)
            (B : Over (Spec (.of (𝓞 T)))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B)
            (e : P.cmVariety s ≅ (Over.pullback (complexBase T.val.toRingHom)).obj B)
            (v : (Over.map (specMap (IntermediateField.inclusion inc).toRingHom)).obj
              ((Over.pullback (specMap (algebraMap (𝓞 T) T))).obj B) ⟶ X),
            IsLinear (R := 𝓞 (P.E s)) e.hom ∧ IsGroupBaseChange (R := 𝓞 (P.E s)) _ v ∧
            e.hom.left ≫ complexToNumberFieldFibre B ≫ v.left = p.left ∧ HasCofinalPhysicalThetaStages P s B) := by
  let D := physicalCMFibre P s
  obtain ⟨_, _, W, finite, good, finish⟩ := D.cofinal_polarized_models
  refine ⟨D.K, D.numberField, D.group, D.abelian, D.action, D.projection, D.cartesian,
    D.line.picClass, D.signed, W, finite, good, fun missing ↦ ?_⟩
  obtain ⟨T, nf, inc, B, ab, act, e, v, lin, hv, square, stages, _⟩ := finish missing
  exact ⟨T, nf, inc, B, ab, act, e, v, lin, hv, square, stages⟩

/-- **100% UNCONDITIONAL completed good model at EVERY finite place `v`** of ANY number-field
model `X / K` of `P.cmVariety s` (Serre–Tate potential good reduction via `WeakNeron` +
`physicalDivision_potentially_unramified`). -/
theorem _root_.ERH.VacuumDescent.CubicalFibreModel.physicalCM_completedModel (P : Parameters k) (s : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (CommRingCat.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p) (v : FinPlace K) :
    ModelDescent.HasCompleteGoodModelAt X v := by
  have : IsSchemeTheoreticallyDominant (specMap K.val.toRingHom) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ K.val.injective
  have dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) X.hom :=
    ModelDescent.relativeDimension_of_complex_fibre X hp.isPullback
      (P.smoothOfRelativeDimension_cmVariety s)
  exact ERH.BottomCMModel.completedModel_of_potentiallyUnramified_torsion hp
    (P.cmVarietyBundle s) (P.isProjEmbedding_cmVarietyBundle s) dim
    (fun m hm ↦ ERH.CMReduction.card_geometric_division P s hp dim New.Ω m hm)
    (fun hv ℓ hℓ unit ↦ ERH.CMReduction.physicalDivision_potentially_unramified P s hp dim hv ℓ hℓ unit)
    v

/-- The prime-to-characteristic torsion bound supplies the missing places of
the selected signed fibre and yields cofinal integral stages on one group. -/
theorem _root_.ERH.VacuumDescent.CubicalFibreModel.PhysicalCMFibre.cofinal_integral_stages
    {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) :
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (inc : D.K ≤ T)
      (B : Over (Spec (.of (𝓞 T)))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B)
      (e : P.cmVariety s ≅ (Over.pullback (complexBase T.val.toRingHom)).obj B)
      (v : (Over.map (specMap (IntermediateField.inclusion inc).toRingHom)).obj
        ((Over.pullback (specMap (algebraMap (𝓞 T) T))).obj B) ⟶ D.group),
      IsLinear (R := 𝓞 (P.E s)) e.hom ∧ IsGroupBaseChange (R := 𝓞 (P.E s)) _ v ∧
      e.hom.left ≫ complexToNumberFieldFibre B ≫ v.left = D.projection.left ∧ HasCofinalPhysicalThetaStages P s B := by
  obtain ⟨_, _, _, _, _, finish⟩ := D.cofinal_polarized_models
  obtain ⟨T, nf, inc, B, ab, act, e, v, linear, cart, mark, family, _⟩ :=
    finish (fun w _ ↦ VacuumDescent.CubicalFibreModel.physicalCM_completedModel P s D.cartesian w)
  exact ⟨T, nf, inc, B, ab, act, e, v, linear, cart, mark, family⟩

/-- Compatibility with the torsion-degree form of the cofinal-stage theorem. -/
abbrev _root_.ERH.VacuumDescent.CubicalFibreModel.PhysicalCMFibre.cofinal_of_torsionDegree
    {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) (_degree : WeakNeron.ProperTorsion.AbelianTorsionDegree) :=
  D.cofinal_integral_stages

namespace VacuumDescent.CubicalFibreModel

/-- An integral realization of the specified arithmetic fibre. The primitive section
is the generator of `stage.principal`; its complex comparison uses the same marking
as the CM action and the half-ideal lattice. -/
structure PhysicalCMFibre.IntegralModel {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) where
  K : IntermediateField ℚ ℂ
  [numberField : NumberField K]
  inclusion : D.K ≤ K
  group : Over (Spec (.of (𝓞 K)))
  [abelian : IsAbelianScheme group]
  [action : ModuleObj (𝓞 (P.E s)) group]
  complexIso : P.cmVariety s ≅ (Over.pullback (complexBase K.val.toRingHom)).obj group
  linear : IsLinear (R := 𝓞 (P.E s)) complexIso.hom
  projection : (Over.map (specMap (IntermediateField.inclusion inclusion).toRingHom)).obj
    ((Over.pullback (specMap (algebraMap (𝓞 K) K))).obj group) ⟶ D.group
  cartesian : IsGroupBaseChange (R := 𝓞 (P.E s)) _ projection
  projection_eq : complexIso.hom.left ≫ complexToNumberFieldFibre group ≫ projection.left = D.projection.left
  cofinal : HasCofinalPhysicalThetaStages P s group
  F : IntermediateField ℚ ℂ
  [stageField : NumberField F]
  typeField : ∀ τ : P.Φ s, (Φ τ).toRatAlgHom.fieldRange ≤ F
  stage : IntegralCMStage P s F
  baseChange : stage.IsBaseChangeOf group
  half : stage.HasHalfReadings
  dimension : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) stage.principal.group.hom
  marking : (Over.pullback (complexBase F.val.toRingHom)).obj stage.principal.group ≅ P.cmVariety s
  marked : ∀ z, stage.uniformisation.expMap z ≫ marking.hom = (P.cmVarietyUniformisation s).expMap z
  cmLinear : letI := stage.action; IsLinear (R := 𝓞 (P.E s)) marking.hom
  signed : let X := (Over.pullback (complexBase F.val.toRingHom)).obj stage.principal.group
    let π : X.left ⟶ stage.principal.group.left := ((Over.mapPullbackAdj (complexBase F.val.toRingHom)).counit.app stage.principal.group).left
    (stage.principal.line.pull (marking.inv.left ≫ π)).picClass = (physicalSignedLine P s).line.picClass
  normalized : let X := (Over.pullback (complexBase F.val.toRingHom)).obj stage.principal.group
    let π : X.left ⟶ stage.principal.group.left := ((Over.mapPullbackAdj (complexBase F.val.toRingHom)).counit.app stage.principal.group).left
    ∃! φ : (stage.principal.line.pull π).H0 ℂ ≃ₗ[ℂ] (physicalSignedLine P s).line.H0 ℂ,
      IsSectionLift (physicalSignedLine P s).line (stage.principal.line.pull π) marking.inv.left φ ∧
      φ (stage.toMarkedPrincipalCMStage.complexGenerator P s) = (physicalSignedLine P s).basis ()

attribute [instance] PhysicalCMFibre.IntegralModel.numberField PhysicalCMFibre.IntegralModel.abelian
  PhysicalCMFibre.IntegralModel.action PhysicalCMFibre.IntegralModel.stageField

/-- The completed CM good-reduction theorem fills every exceptional place of this
fibre. Principalization and the marked half readings then choose one integral stage. -/
private def PhysicalCMFibre.initialIntegralModel {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) : D.IntegralModel :=
  Classical.choice (by
    obtain ⟨K, nf, inc, B, ab, act, e, v, lin, cart, square, models⟩ := D.cofinal_integral_stages
    let eigen (τ : P.Φ s) := (Φ τ).toRatAlgHom
    let E := ⨆ τ, (eigen τ).fieldRange
    have (τ : P.Φ s) : FiniteDimensional ℚ (eigen τ).fieldRange :=
      Module.Finite.equiv (eigen τ).equivFieldRange.toLinearEquiv
    have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_iSup_of_finite
    let : NumberField E := ⟨⟩
    obtain ⟨F, nF, _, incE, stages⟩ := models E
    obtain ⟨G, bc, half, dim, _, ⟨i, mark, cm, signed, normalized⟩, _⟩ := stages F le_rfl
    exact ⟨{ K := K, numberField := nf, inclusion := inc, group := B, abelian := ab, action := act,
             complexIso := e, linear := lin, projection := v, cartesian := cart, projection_eq := square,
             cofinal := models, F := F, stageField := nF,
             typeField := fun τ ↦ (le_iSup (fun j ↦ (eigen j).fieldRange) τ).trans incE,
             stage := G, baseChange := bc, half := half,
             dimension := dim, marking := i, marked := mark, cmLinear := cm, signed := signed,
             normalized := normalized }⟩)

/-- The selected complex CM type takes its values in the coefficient field of
the integral section, with its prescribed embedding in the complex numbers. -/
def PhysicalCMFibre.IntegralModel.typeEmbedding {P : Parameters k} {s : ℕ}
    {D : PhysicalCMFibre P s} (M : D.IntegralModel) (τ : P.Φ s) : P.E s →ₐ[ℚ] M.F :=
  (Φ τ).toRatAlgHom.codRestrict M.F.toSubalgebra (fun x ↦ M.typeField τ ⟨x, rfl⟩)

@[simp] theorem PhysicalCMFibre.IntegralModel.typeEmbedding_apply {P : Parameters k} {s : ℕ}
    {D : PhysicalCMFibre P s} (M : D.IntegralModel) (τ : P.Φ s) (x : P.E s) :
    ((M.typeEmbedding τ x : M.F) : ℂ) = Φ τ x := rfl

open New.Arakelov in
/-- Distinct marked CM embeddings differ on an integer of the CM field. -/
theorem exists_distinguishing_integer {P : Parameters k} {s : ℕ} {i j : P.Φ s} (h : i ≠ j) :
    ∃ a : 𝓞 (P.E s), Φ i (a : P.E s) ≠ Φ j (a : P.E s) := by
  by_contra! e
  apply h
  have eq : Φ i = Φ j := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 (P.E s)))
    exact RingHom.ext e
  rw [← PlaceEmbedding.mk_Φ i, ← PlaceEmbedding.mk_Φ j, eq]

open New.Arakelov in
/-- On the marked integral group there is a generic chart whose differential
is diagonal in the actual CM embedding coordinates. -/
theorem PhysicalCMFibre.IntegralModel.exists_markedEigenChart {P : Parameters k} {s : ℕ} {D : PhysicalCMFibre P s}
    (M : D.IntegralModel) :
    let G := M.stage
    letI := G.action
    let e : (P.Φ s × Unit → ℂ) →+ (Over.mk (complexBase M.F.val.toRingHom) ⟶ G.principal.group) :=
      markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation
    ∃ (V : G.principal.group.left.Opens) (z : P.Φ s × Unit → Γ(G.principal.group.left,V))
      (t : P.Φ s × Unit → ℂ), (∀ i, t i ≠ 0) ∧
      IsLieChart G.principal.group (genericBase M.F) V z
        (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal (fun i ↦ M.typeEmbedding i.1 (a : P.E s))) ∧
      ∀ i j, fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (.of ℂ) (e v).left) 0 (Pi.single j 1) =
        if i = j then (t j)⁻¹ else 0 := by
  classical
  intro G e
  let := G.action
  let χ (a : 𝓞 (P.E s)) (i : P.Φ s × Unit) : M.F := M.typeEmbedding i.1 (a : P.E s)
  obtain ⟨V, z, m, charts⟩ := exists_isLieChart (O := 𝓞 (P.E s)) M.dimension (genericBase M.F)
  have hz : IsLieChart G.principal.group (genericBase M.F) V z m := by
    simpa using (charts (φ := 𝟙 _) (t := genericBase M.F) (by simp))
  let j : P.Φ s × Unit ≃ Fin (Fintype.card (P.Φ s)) := (Equiv.prodUnique (P.Φ s) Unit).trans (Fintype.equivFin _)
  have hi : IsHolomorphicImmersionAt (fun v ↦ (e v).left) 0 :=
    G.uniformisation.isHolomorphicImmersionAt_of_isPullback
      (IsPullback.of_hasPullback G.principal.group.hom (complexBase M.F.val.toRingHom)) 0
  have act (a : 𝓞 (P.E s)) (v : P.Φ s × Unit → ℂ) :
      e ((Matrix.diagonal (fun i ↦ M.F.val.toRingHom (χ a i))).mulVec v) = a • e v := by
    refine (congrArg e ?_).trans (G.cm_marked a v)
    funext i
    rw [Matrix.mulVec_diagonal]
    rfl
  have sep (i j : P.Φ s × Unit) (h : i ≠ j) : ∃ a, χ a i ≠ χ a j := by
    obtain ⟨a, ha⟩ := exists_distinguishing_integer (P := P) (s := s)
      (i := i.1) (j := j.1) (fun eq ↦ h (Prod.ext eq (Subsingleton.elim _ _)))
    exact ⟨a, fun eq ↦ ha (congrArg (fun x : M.F ↦ (x : ℂ)) eq)⟩
  obtain ⟨V', sub, w, t, ht, chart, diag⟩ := exists_eigenChart (hz.reindex j) M.F.val.toRingHom e hi χ act sep
  exact ⟨V', linearChart sub w (z ∘ j), t, ht, chart, diag⟩

/-- On a finite extension of the selected stage field, an integral basis of
the pulled-back section line reads the endpoint's prescribed vacuum at every
complex argument. The change of basis is a unit of that field's integers. -/
theorem PhysicalCMFibre.IntegralModel.exists_endpointBasis_above {P : Parameters k} {s : ℕ}
    {D : PhysicalCMFibre P s} (M : D.IntegralModel) (L : IntermediateField ℚ ℂ) [NumberField L] (hFL : M.F ≤ L) :
    letI := M.stage.action
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (_ : L ≤ T) (G : IntegralCMStage P s T),
      G.IsBaseChangeOf M.stage.principal.group ∧
      (∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ P.cmVariety s,
        ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation s).expMap z) ∧
      G.HasHalfReadings ∧ ∃ u : (𝓞 T)ˣ, G.chart.sectionFunction ((G.principal.basis.unitsSMul (fun _ ↦ u) ()).val) =
        P.vacuumScale s • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem := by
  let G := M.stage
  let := G.action
  let c := G.signedScalar.val
  let a := P.vacuumScale s
  have hs := P.isVacuumScale_vacuumScale P.hasIntegralVacuum_of_physicalCMFibre s
  have readings := finiteVacuumReadings_eq_ratShifts P s c
  have comparison := hs.norm_div_eq_one_and_isUnit (c := c) G.signedScalar.property.1
    (fun p _ _ x ↦ by
      obtain ⟨γ, hγ⟩ := readings.subset ⟨x, rfl⟩
      dsimp only at hγ
      rw [← hγ]
      exact torsion_readings P s c G.principal.isSection (G.chart.torsionCharts G.principal.isSection)
        G.signedScalar.property.2.symm p γ)
    (fun p _ _ ↦ by
      obtain ⟨γ, hγ⟩ := G.unitOnDivision p
      obtain ⟨x, hx⟩ := readings.symm.subset ⟨γ, rfl⟩
      dsimp only at hx
      refine ⟨x, ?_⟩
      rw [hx, show c • _ = _ from G.signedScalar.property.2]
      exact hγ)
  let r := a / c
  have alg : IsAlgebraic ℚ r := (comparison.2.2.2.1.tower_top (A := ℚ)).isAlgebraic
  let S : Finset ℂ := {r}
  let T := L ⊔ IntermediateField.adjoin ℚ (S : Set ℂ)
  let : NumberField T := New.numberField_sup_adjoin_finset S (by simpa [S] using alg)
  have mem : r ∈ T := (le_sup_right : IntermediateField.adjoin ℚ (S : Set ℂ) ≤ T)
    (IntermediateField.subset_adjoin ℚ _ (by simp [S]))
  obtain ⟨u, hu⟩ := New.isUnit_ringOfIntegers_of_forall_padicPlace_norm_eq_one (u := ⟨r, mem⟩) comparison.2.1
  have coe : ((u.val : T) : ℂ) = r := congrArg Subtype.val hu
  obtain ⟨W, bc, same, j, mark⟩ := G.exists_overfield_with_same_section_over (T := T) (hFL.trans le_sup_left)
  refine ⟨T, inferInstance, le_sup_left, W, bc, ⟨j ≪≫ M.marking, fun z ↦ ?_⟩, ?_, u, ?_⟩
  · change W.uniformisation.expMap z ≫ j.hom ≫ M.marking.hom = _
    rw [← Category.assoc, mark, M.marked]
  · intro γ hγ
    change ratShift γ (W.chart.sectionFunction W.principal.section) 0 ∈ T
    rw [← same]
    exact (hFL.trans (le_sup_left : L ≤ T)) (M.half γ hγ)
  · rw [Module.Basis.unitsSMul_apply]
    change W.chart.sectionFunction (((u : 𝓞 T) • W.principal.basis ()).val) = _
    refine (W.chart.sectionFunction_smul (u : 𝓞 T) (W.principal.basis ())).trans ?_
    change (((u : 𝓞 T) : T) : ℂ) • W.chart.sectionFunction W.principal.section = _
    rw [coe, ← same, ← G.signedScalar.property.2, ← mul_smul]
    exact congrArg (· • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem)
      (div_mul_cancel₀ a G.signedScalar.property.1)

/-- On a finite extension of the selected stage field, an integral basis of
the pulled-back section line reads the endpoint's prescribed vacuum at every
complex argument. The change of basis is a unit of that field's integers. -/
theorem PhysicalCMFibre.IntegralModel.exists_endpointBasis_with_halfReadings {P : Parameters k} {s : ℕ}
    {D : PhysicalCMFibre P s} (M : D.IntegralModel) :
    letI := M.stage.action
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (_ : M.F ≤ T) (G : IntegralCMStage P s T),
      G.IsBaseChangeOf M.stage.principal.group ∧
      (∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ P.cmVariety s,
        ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation s).expMap z) ∧
      G.HasHalfReadings ∧ ∃ u : (𝓞 T)ˣ, G.chart.sectionFunction ((G.principal.basis.unitsSMul (fun _ ↦ u) ()).val) =
        P.vacuumScale s • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem :=
  M.exists_endpointBasis_above M.F le_rfl

/-- The unit change of basis comparing the two normalizations. -/
theorem PhysicalCMFibre.IntegralModel.exists_endpointBasis {P : Parameters k} {s : ℕ}
    {D : PhysicalCMFibre P s} (M : D.IntegralModel) :
    letI := M.stage.action
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (_ : M.F ≤ T) (G : IntegralCMStage P s T),
      G.IsBaseChangeOf M.stage.principal.group ∧
      (∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ P.cmVariety s,
        ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation s).expMap z) ∧
      ∃ u : (𝓞 T)ˣ, G.chart.sectionFunction ((G.principal.basis.unitsSMul (fun _ ↦ u) ()).val) =
        P.vacuumScale s • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem := by
  obtain ⟨T, nf, inc, G, bc, mark, _, basis⟩ := M.exists_endpointBasis_with_halfReadings
  exact ⟨T, nf, inc, G, bc, mark, basis⟩

/-- Replace the integral generator by a unit multiple on the very same group,
line, rigidification, and exponential. The divisor of the new section follows
from its nonvanishing as a vector of the rank-one pushforward. -/
private def IntegralCMStage.withGenerator {K : IntermediateField ℚ ℂ} [NumberField K]
    {P : Parameters k} {s : ℕ} (G : IntegralCMStage P s K) (u : (𝓞 K)ˣ) : IntegralCMStage P s K :=
  let b := G.principal.basis.unitsSMul (fun _ ↦ u)
  { principal := { G.principal with basis := b }
    action := G.action
    parallelogram := G.parallelogram
    uniformisation := G.uniformisation
    lattice := G.lattice
    cm_marked := G.cm_marked
    divisor := G.chart.hasSignedThetaDivisor_of_nonzeroSection
      (markedExpMapOfBaseChange_spec (Variety.isGroupBaseChange_counit (complexBase K.val.toRingHom)
        (A := G.principal.group)) G.uniformisation).2.2 (b ()) (b.ne_zero ())
    cube := G.cube }

/-- The integral stage itself has exactly the prescribed vacuum scalar and
contains all its half-division readings. Its normalized basis is the one used
by the ordinary theta-model constructor. -/
theorem PhysicalCMFibre.IntegralModel.exists_endpointStage_above {P : Parameters k} {s : ℕ}
    {D : PhysicalCMFibre P s} (M : D.IntegralModel) (L : IntermediateField ℚ ℂ) [NumberField L] (hFL : M.F ≤ L) :
    letI := M.stage.action
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (_ : L ≤ T) (G : IntegralCMStage P s T),
      G.IsBaseChangeOf M.stage.principal.group ∧
      (∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ P.cmVariety s,
        ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation s).expMap z) ∧
      G.HasHalfReadings ∧ G.signedScalar.val = P.vacuumScale s := by
  obtain ⟨T, nf, hT, W, bc, mark, half, u, normalized⟩ := M.exists_endpointBasis_above L hFL
  let G := W.withGenerator u
  have read : G.chart.sectionFunction G.principal.section = W.chart.sectionFunction G.principal.section :=
    G.chart.sectionFunction_eq_of_expMap_eq W.chart rfl G.principal.isSection
  refine ⟨T, nf, hT, G, bc, mark, ?_, ?_⟩
  · intro γ hγ
    change ratShift γ (G.chart.sectionFunction G.principal.section) 0 ∈ T
    rw [read]
    have fun_eq : W.chart.sectionFunction G.principal.section =
        ((u : 𝓞 T) : ℂ) • W.chart.sectionFunction W.principal.section := by
      change W.chart.sectionFunction ((W.principal.basis.unitsSMul (fun _ ↦ u) ()).val) = _
      rw [Module.Basis.unitsSMul_apply]
      exact W.chart.sectionFunction_smul u (W.principal.basis ())
    rw [fun_eq, map_smul, Pi.smul_apply, smul_eq_mul]
    exact T.mul_mem ((u : 𝓞 T) : T).property (half γ hγ)
  · apply smul_left_injective ℂ (stdSpace (P.E s) Unit).entireTheta_vacElem_ne_zero
    exact G.signedScalar.property.2.trans (read.trans normalized)

/-- The integral stage itself has exactly the prescribed vacuum scalar and
contains all its half-division readings. Its normalized basis is the one used
by the ordinary theta-model constructor. -/
theorem PhysicalCMFibre.IntegralModel.exists_endpointStage {P : Parameters k} {s : ℕ}
    {D : PhysicalCMFibre P s} (M : D.IntegralModel) :
    letI := M.stage.action
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (_ : M.F ≤ T) (G : IntegralCMStage P s T),
      G.IsBaseChangeOf M.stage.principal.group ∧
      (∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ P.cmVariety s,
        ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation s).expMap z) ∧
      G.HasHalfReadings ∧ G.signedScalar.val = P.vacuumScale s :=
  M.exists_endpointStage_above M.F le_rfl

/-- The endpoint-normalized stage also supplies the primitive signed section at
every finite place for the original exponential. -/
theorem PhysicalCMFibre.IntegralModel.exists_endpointStage_allPlaces_above {P : Parameters k} {s : ℕ}
    {D : PhysicalCMFibre P s} (M : D.IntegralModel) (L : IntermediateField ℚ ℂ) [NumberField L] (hFL : M.F ≤ L) :
    letI := M.stage.action
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (_ : L ≤ T) (G : IntegralCMStage P s T),
      G.IsBaseChangeOf M.stage.principal.group ∧
      (∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ P.cmVariety s,
        ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation s).expMap z) ∧
      G.HasHalfReadings ∧ G.signedScalar.val = P.vacuumScale s ∧
      G.toMarkedPrincipalCMStage.HasPrimitivePlaceVacua (P.vacuumScale s) := by
  obtain ⟨T, nf, inc, G, bc, ⟨i, mark⟩, half, coeff⟩ := M.exists_endpointStage_above L hFL
  refine ⟨T, nf, inc, G, bc, ⟨i, mark⟩, half, coeff, ?_⟩
  rw [← coeff]
  exact G.toMarkedPrincipalCMStage.hasPrimitivePlaceVacua i mark
    (G.isLinear_of_markedExponential (P.cmVarietyUniformisation s) i.hom mark (P.cmVarietyUniformisation_smul s))
    G.signedScalar.property.1 G.signedScalar.property.2

/-- The endpoint-normalized stage also supplies the primitive signed section at
every finite place for the original exponential. -/
theorem PhysicalCMFibre.IntegralModel.exists_endpointStage_allPlaces {P : Parameters k} {s : ℕ}
    {D : PhysicalCMFibre P s} (M : D.IntegralModel) :
    letI := M.stage.action
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (_ : M.F ≤ T) (G : IntegralCMStage P s T),
      G.IsBaseChangeOf M.stage.principal.group ∧
      (∃ i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ P.cmVariety s,
        ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation s).expMap z) ∧
      G.HasHalfReadings ∧ G.signedScalar.val = P.vacuumScale s ∧
      G.toMarkedPrincipalCMStage.HasPrimitivePlaceVacua (P.vacuumScale s) :=
  M.exists_endpointStage_allPlaces_above M.F le_rfl

open New.Arakelov in
/-- In this chart the CM action is diagonal and each marked coordinate line
meets the integral Lie lattice exactly in its ring of integers. -/
def PhysicalCMFibre.IntegralModel.HasPrimitiveEigenChart {P : Parameters k} {s : ℕ}
    {D : PhysicalCMFibre P s} (M : D.IntegralModel) : Prop :=
  let G := M.stage
  letI := G.action
  ∃ (V : G.principal.group.left.Opens) (z : P.Φ s × Unit → Γ(G.principal.group.left,V)),
    IsLieChart G.principal.group (genericBase M.F) V z
      (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal (fun i ↦ M.typeEmbedding i.1 (a : P.E s))) ∧
    ∀ (i : P.Φ s × Unit) (c : M.F),
      c • (Pi.single i 1 : _ → M.F) ∈ lieLattice G.principal.group z ↔ IsIntegral ℤ c

/-- Install the marked extension stage on the existing arithmetic fibre, preserving
its comparison to the named CM variety and its normalized complex generator. -/
private def PhysicalCMFibre.IntegralModel.withMarkedStage {P : Parameters k} {s : ℕ}
    {D : PhysicalCMFibre P s} (M : D.IntegralModel) {T : IntermediateField ℚ ℂ} [NumberField T]
    (inc : M.F ≤ T) (G : IntegralCMStage P s T) (bc : G.IsBaseChangeOf M.group)
    (i : (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group ≅ P.cmVariety s)
    (mark : ∀ z, G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation s).expMap z)
    (half : G.HasHalfReadings) : D.IntegralModel := by
  let := G.action
  exact { M with
      F := T
      stageField := inferInstance
      typeField := fun τ ↦ (M.typeField τ).trans inc
      stage := G, baseChange := bc, half := half,
      dimension := smoothOfRelativeDimension_of_cmVariety P s G.principal.group i,
      marking := i, marked := mark,
      cmLinear := G.isLinear_of_markedExponential (P.cmVarietyUniformisation s) i.hom mark
        (P.cmVarietyUniformisation_smul s),
      signed := G.toMarkedPrincipalCMStage.line_on_cmVariety P s i mark,
      normalized := G.toMarkedPrincipalCMStage.existsUnique_normalizedSectionIso P s i mark }

section ArithmeticOrigin

open scoped Classical nonZeroDivisors

/-- In every degree at least two, a single global section of the signed
line on the principal model restricts to its specified rigidification along
the entire arithmetic identity, including residue characteristics dividing
the degree. -/
theorem _root_.ERH.VacuumDescent.PrincipalThetaModel.rigidifiedPowerSection
    {K : IntermediateField ℚ ℂ} [NumberField K] (D : PrincipalThetaModel K)
    (par : D.line.picClass.ParallelogramLaw) (N : ℕ) (hN : 2 ≤ N) :
    let M := D.model par
    ∃ t : (D.line.pow N).H0 (𝓞 K),
      ∀ i (B : CommRingCat) (a : 𝓞 K →+* B),
        LandsIn (specMap a ≫ M.origin) ((D.line.pow N).opens i) →
        t.val i B (specMap a ≫ M.origin) = ∏ j, D.rigidification (i j) B (specMap a) := by
  intro M
  let L := D.line.pow N
  have based : M.origin ≫ D.group.hom = 𝟙 _ := (0 : Over.mk (𝟙 _) ⟶ D.group).w
  apply CubePerf.DedekindUniq.exists_section_extending_frame D.group M.origin based L
    (origin_power_frame D.line D.rigidified N)
  intro Q max
  have hQ0 : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField max (RingOfIntegers.not_isField K)
  obtain ⟨p,hp,hpQ⟩ := ERH.MarkedCotangent.exists_prime_natCast_mem max.isPrime (Ideal.absNorm Q)
    (mt Ideal.absNorm_eq_zero_iff.1 hQ0) (Ideal.absNorm_mem Q)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨pl,hpl⟩ := IntegralCMStage.exists_padicPlace_of_prime p Q hpQ
  let : PadicPlace p := pl
  let := geometricChartAlgebra p
  let V := embValRing (p := p)
  let κ := IsLocalRing.ResidueField (valRingCp p)
  let g : 𝓞 K →+* V := (K.val.toRingHom.comp (algebraMap (𝓞 K) K)).codRestrict embValRing.toSubring
    (norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom))
  let f : V →+* κ := (IsLocalRing.residue (valRingCp p)).comp (algebraMap V (valRingCp p))
  have ker : RingHom.ker (f.comp g) = Q := by
    ext x
    rw [RingHom.mem_ker,hpl x]
    change IsLocalRing.residue (valRingCp p) (algebraMap V (valRingCp p) (g x)) = 0 ↔ _
    rw [IsLocalRing.residue_eq_zero_iff,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,New.isUnit_integer_iff_norm_eq_one]
    have le : ‖((algebraMap V (valRingCp p) (g x) : valRingCp p) : ℂ_[p])‖ ≤ 1 :=
      (algebraMap V (valRingCp p) (g x)).2
    change ¬ ‖pl.ιₚ ((x : K) : ℂ)‖ = 1 ↔ ‖pl.ιₚ ((x : K) : ℂ)‖ < 1
    exact ⟨fun h ↦ lt_of_le_of_ne le h,fun h ↦ h.ne⟩
  have flat : g.Flat := by
    let := g.toAlgebra
    have inj : Function.Injective g := fun x y h ↦ Subtype.ext (K.val.injective (congrArg (fun t : V ↦ (t : ℂ)) h))
    let : Module.IsTorsionFree (𝓞 K) V := Module.IsTorsionFree.of_smul_eq_zero fun r v hv ↦ by
      change g r * v = 0 at hv
      exact (mul_eq_zero.mp hv).imp_left fun h ↦ inj (h.trans (map_zero g).symm)
    exact inferInstanceAs (Module.Flat (𝓞 K) V)
  let A := arcGroup K.val.toRingHom M p
  let π := arcProjection K.val.toRingHom M p
  have square : IsPullback π A.hom D.group.hom (specMap g) := IsPullback.of_hasPullback _ _
  let o : Spec (.of (𝓞 K)) ⟶ D.group.left := (0 : Over.mk (𝟙 _) ⟶ D.group).left
  have ob : o ≫ D.group.hom = 𝟙 _ := based
  let z := specMap (f.comp g) ≫ o
  have compat : z ≫ D.group.hom = specMap f ≫ specMap g := by
    rw [show z = specMap (f.comp g) ≫ o from rfl, Category.assoc,ob,Category.comp_id]
    exact Spec.map_comp (CommRingCat.ofHom g) (CommRingCat.ofHom f)
  let x : Spec (.of κ) ⟶ A.left := pullback.lift z (specMap f) compat
  have hx : x ≫ π = z := pullback.lift_fst ..
  have line : arcPower K.val.toRingHom M p N = L.pull π := by
    exact (LineBundle.pull_pi ..).symm
  have gen := exists_generators_arcPower D.isSection par hN
    (D.reduced_ne_zero K.val.toRingHom par p)
  rw [line] at gen
  obtain ⟨T,_,v,hv⟩ := gen
  obtain ⟨i,hi⟩ := (L.pull π).exists_landsIn x
  obtain ⟨j,hj⟩ := hv i κ x hi
  have : CompactSpace D.group.left := QuasiCompact.compactSpace_of_compactSpace D.group.hom
  have : QuasiSeparatedSpace D.group.left := (quasiSeparated_iff_quasiSeparatedSpace D.group.hom).mp inferInstance
  obtain ⟨n,c,u,hu⟩ := CubePerf.DedekindUniq.exists_sum_sections_of_flat g flat D.group A π square L (v j)
  have equality := hu i (.of κ) x hi
  have chosen : ∃ h : Fin n, (u h).val i (.of κ) (x ≫ π) ≠ 0 := by
    by_contra! none
    exact hj (equality.trans (Finset.sum_eq_zero fun h _ ↦ by rw [none h,mul_zero]))
  obtain ⟨h,nonzero⟩ := chosen
  refine ⟨κ,inferInstance,f.comp g,ker,u h,i,?_,?_⟩
  · change LandsIn z (L.opens i)
    exact hx ▸ landsIn_preimage.mp hi
  · change (u h).val i (.of κ) z ≠ 0
    exact hx ▸ nonzero

/-- One algebraic trivialization of the signed theta line contains
the entire arithmetic identity. Its regular vacuum coefficient evaluates the
selected integral section in this same frame on every test algebra. -/
theorem _root_.ERH.VacuumDescent.PrincipalThetaModel.arithmeticOriginFrame
    {K : IntermediateField ℚ ℂ} [NumberField K] (D : PrincipalThetaModel K)
    (par : D.line.picClass.ParallelogramLaw) :
    let M := D.model par
    ∃ (U : D.group.left.Opens) (z : Spec (.of (𝓞 K)) ⟶ U),
      z ≫ U.ι = M.origin ∧ ∃ (w : D.chart → PointFn U) (c : Γ(U,⊤)),
        (D.line.pull U.ι).IsFrame w ∧
        (∀ i (B : CommRingCat) (t : Spec B ⟶ Spec (.of (𝓞 K))),
          LandsIn (t ≫ M.origin) (D.line.opens i) → w i B (t ≫ z) = D.rigidification i B t) ∧
        ∀ i (B : CommRingCat) (t : Spec B ⟶ U), LandsIn (t ≫ U.ι) (D.line.opens i) →
          D.section i B (t ≫ U.ι) = PointFn.ofSection c B t * w i B t := by
  intro M
  have based : M.origin ≫ D.group.hom = 𝟙 _ := (0 : Over.mk (𝟙 _) ⟶ D.group).w
  obtain ⟨U,z,fac,w,hw,norm⟩ := exists_rigidified_open_of_power_sections based D.line D.rigidified
    (fun n hn ↦ by
      obtain ⟨v,hv⟩ := D.rigidifiedPowerSection par n hn
      refine ⟨v.val,v.property.1,v.property.1.pull M.origin,?_⟩
      intro i B t ht
      let a := (Spec.preimage t).hom
      have eqt : specMap a = t := Spec.map_preimage t
      change IsUnit (v.val i B (t ≫ M.origin))
      have ev := hv i B a (eqt ▸ landsIn_preimage.mp ht)
      rw [eqt] at ev
      rw [ev]
      exact (origin_power_frame D.line D.rigidified n).2 i B t ht)
  obtain ⟨c,hc⟩ := hw.exists_eq_mul (D.isSection.pull U.ι)
  exact ⟨U,z,fac,w,c,hw,norm,fun i B t ht ↦ hc i B t (landsIn_preimage.mpr ht)⟩

end ArithmeticOrigin

/-- Install the normalized arithmetic origin chart before choosing the physical model.
The same marked group and integral generator continue to give the endpoint
scalar, the primitive vacuum at every place, and the primitive CM axes. -/
private theorem PhysicalCMFibre.IntegralModel.exists_normalizedOriginPresentation
    {P : Parameters k} {s : ℕ} {D₀ : PhysicalCMFibre P s} (M : D₀.IntegralModel)
    (scalar : M.stage.signedScalar.val = P.vacuumScale s) (axes : M.HasPrimitiveEigenChart) :
    ∃ N : D₀.IntegralModel, N.stage.signedScalar.val = P.vacuumScale s ∧
      N.stage.toMarkedPrincipalCMStage.HasPrimitivePlaceVacua (P.vacuumScale s) ∧ N.HasPrimitiveEigenChart ∧
      ∃ i : N.stage.principal.chart, LandsIn (0 : Over.mk (𝟙 _) ⟶ N.stage.principal.group).left
        (N.stage.principal.line.opens i) ∧ N.stage.chart.basis 0 i = 1 := by
  classical
  let K := M.F
  let G := M.stage.toMarkedPrincipalCMStage
  obtain ⟨U,z,fac,w,_,hw,norm,_⟩ := G.principal.arithmeticOriginFrame G.parallelogram
  let D := G.principal
  let A := D.group
  let L := D.line
  let o : Spec (CommRingCat.of (𝓞 K)) ⟶ A.left :=
    (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ A).left
  change z ≫ U.ι = o at fac
  let liftU {B : CommRingCat} (x : Spec B ⟶ A.left) (hx : LandsIn x U) : Spec B ⟶ U :=
    IsOpenImmersion.lift U.ι x (by
      rw [U.range_ι]
      rintro _ ⟨b, rfl⟩
      exact hx (TopologicalSpace.Opens.mem_top b))
  have liftU_fac {B : CommRingCat} (x : Spec B ⟶ A.left) (hx : LandsIn x U) :
      liftU x hx ≫ U.ι = x := IsOpenImmersion.lift_fac ..
  have liftU_comp {B C : CommRingCat} (φ : B ⟶ C) (x : Spec B ⟶ A.left) (hx : LandsIn x U) :
      liftU (Spec.map φ ≫ x) (hx.comp _) = Spec.map φ ≫ liftU x hx := by
    apply (cancel_mono U.ι).mp
    rw [liftU_fac (Spec.map φ ≫ x) (hx.comp _), Category.assoc, liftU_fac x hx]
  have liftU_lands {B : CommRingCat} {x : Spec B ⟶ A.left} (hx : LandsIn x U)
      {V : A.left.Opens} (hV : LandsIn x V) : LandsIn (liftU x hx) (U.ι ⁻¹ᵁ V) :=
    landsIn_preimage.mpr (by rw [liftU_fac x hx]; exact hV)
  let v (i : D.chart) : PointFn A.left := fun B x ↦ if hx : LandsIn x U then w i B (liftU x hx) else 0
  let vInv (i : D.chart) : PointFn A.left :=
    fun B x ↦ if hx : LandsIn x U then Ring.inverse (w i B (liftU x hx)) else 0
  have hv_unit (i : D.chart) {B : CommRingCat} {x : Spec B ⟶ A.left}
      (hx : LandsIn x U) (hi : LandsIn x (L.opens i)) : IsUnit (v i B x) := by
    simp only [v, dite_eq_left hx]
    exact hw.2 i B (liftU x hx) (liftU_lands hx hi)
  have hv_mul_vInv (i : D.chart) {B : CommRingCat} {x : Spec B ⟶ A.left}
      (hx : LandsIn x U) (hi : LandsIn x (L.opens i)) : v i B x * vInv i B x = 1 := by
    have hu : IsUnit (w i B (liftU x hx)) := hw.2 i B (liftU x hx) (liftU_lands hx hi)
    simp only [v, vInv, dite_eq_left hx]
    exact Ring.mul_inverse_cancel _ hu
  have hvInv_mul_v (i : D.chart) {B : CommRingCat} {x : Spec B ⟶ A.left}
      (hx : LandsIn x U) (hi : LandsIn x (L.opens i)) : vInv i B x * v i B x = 1 := by
    rw [mul_comm]
    exact hv_mul_vInv i hx hi
  have hv_trans (i j : D.chart) {B : CommRingCat} {x : Spec B ⟶ A.left}
      (hi : LandsIn x (L.opens i)) (hj : LandsIn x (L.opens j)) (hx : LandsIn x U) :
      L.transition i j B x * v j B x = v i B x := by
    simp only [v, dite_eq_left hx]
    have htr := hw.1.2 i j B (liftU x hx) (liftU_lands hx hi) (liftU_lands hx hj)
    change w i B (liftU x hx) = L.transition i j B (liftU x hx ≫ U.ι) * w j B (liftU x hx) at htr
    rw [liftU_fac x hx] at htr
    exact htr.symm
  have hv_reg (i : D.chart) : (v i).IsRegularOn (L.opens i ⊓ U) := by
    intro B C φ x hit
    obtain ⟨hi, hx⟩ := landsIn_inf.mp hit
    simp only [v, dite_eq_left hx, dite_eq_left (hx.comp _)]
    rw [liftU_comp φ x hx]
    exact hw.1.1 i φ (liftU x hx) (liftU_lands hx hi)
  have hvInv_reg (i : D.chart) : (vInv i).IsRegularOn (U ⊓ L.opens i) := by
    intro B C φ x hit
    obtain ⟨hx, hi⟩ := landsIn_inf.mp hit
    have hu : IsUnit (v i B x) := hv_unit i hx hi
    have hmap : v i C (Spec.map φ ≫ x) = φ.hom (v i B x) := hv_reg i φ x (landsIn_inf.mpr ⟨hi, hx⟩)
    apply (hu.map φ.hom).mul_left_cancel
    calc φ.hom (v i B x) * vInv i C (Spec.map φ ≫ x)
        = v i C (Spec.map φ ≫ x) * vInv i C (Spec.map φ ≫ x) := by rw [hmap]
      _ = 1 := hv_mul_vInv i (hx.comp _) (hi.comp _)
      _ = φ.hom (v i B x * vInv i B x) := by rw [hv_mul_vInv i hx hi, map_one]
      _ = φ.hom (v i B x) * φ.hom (vInv i B x) := map_mul φ.hom _ _
  let opens' : Option D.chart → A.left.Opens
    | none => U
    | some i => L.opens i
  let trans' : Option D.chart → Option D.chart → PointFn A.left
    | none, none => 1
    | some i, some j => L.transition i j
    | some i, none => v i
    | none, some j => vInv j
  let L' : LineBundle A.left (Option D.chart) :=
    { opens := opens'
      transition := trans'
      cover := top_le_iff.mp (L.cover ▸ iSup_le fun i ↦ le_iSup opens' (some i))
      regular := fun a b ↦ by
        cases a with
        | none =>
          cases b with
          | none => intro _ _ _ _ _; exact (map_one _).symm
          | some j => exact hvInv_reg j
        | some i =>
          cases b with
          | none => exact hv_reg i
          | some j => exact L.regular i j
      transition_self := fun a B x ha ↦ by
        cases a with
        | none => rfl
        | some i => exact L.transition_self i B x ha
      transition_trans := fun a b c B x ha hb hc ↦ by
        cases a with
        | none =>
          cases b with
          | none =>
            cases c with
            | none => exact mul_one 1
            | some k => exact one_mul _
          | some j =>
            cases c with
            | none => exact hvInv_mul_v j ha hb
            | some k =>
              apply (hv_unit j ha hb).mul_left_cancel
              calc v j B x * (vInv j B x * L.transition j k B x)
                  = (v j B x * vInv j B x) * L.transition j k B x := by rw [mul_assoc]
                _ = L.transition j k B x := by rw [hv_mul_vInv j ha hb, one_mul]
                _ = v j B x * vInv k B x := by
                    apply (hv_unit k ha hc).mul_right_cancel
                    rw [mul_assoc, hvInv_mul_v k ha hc, mul_one, hv_trans j k hb hc ha]
        | some i =>
          cases b with
          | none =>
            cases c with
            | none => exact mul_one _
            | some k =>
              apply (hv_unit k hb hc).mul_right_cancel
              rw [mul_assoc, hvInv_mul_v k hb hc, mul_one, hv_trans i k ha hc hb]
          | some j =>
            cases c with
            | none => exact hv_trans i j ha hb hc
            | some k => exact L.transition_trans i j k B x ha hb hc }
  have hiso : L'.IsIsomorphic L := by
    refine ⟨fun p ↦ L'.transition p.1 (some p.2), ⟨fun p ↦ L'.regular p.1 (some p.2),
      fun p q B x hp hq ↦ ?_⟩, fun p B x hp ↦ ?_⟩
    · obtain ⟨hp1, hp2⟩ := landsIn_inf.mp hp
      obtain ⟨hq1, hq2⟩ := landsIn_inf.mp hq
      change L'.transition p.1 (some p.2) B x =
        (L'.transition p.1 q.1 B x * L.transition q.2 p.2 B x) * L'.transition q.1 (some q.2) B x
      have h1 := L'.transition_trans p.1 q.1 (some q.2) B x hp1 hq1 hq2
      have h2 := L'.transition_trans p.1 (some q.2) (some p.2) B x hp1 hq2 hp2
      calc L'.transition p.1 (some p.2) B x
          = L'.transition p.1 (some q.2) B x * L.transition q.2 p.2 B x := h2.symm
        _ = (L'.transition p.1 q.1 B x * L'.transition q.1 (some q.2) B x) * L.transition q.2 p.2 B x := by
            rw [h1]
        _ = (L'.transition p.1 q.1 B x * L.transition q.2 p.2 B x) * L'.transition q.1 (some q.2) B x := by
            ring
    · obtain ⟨hp1, hp2⟩ := landsIn_inf.mp hp
      exact L'.isUnit_transition hp1 hp2
  have hpic : L'.picClass = L.picClass := LineBundle.picClass_eq_iff.mpr hiso
  have hsymm' : (L'.pull (-𝟙 A).left).IsIsomorphic L' := by
    apply LineBundle.picClass_eq_iff.mp
    rw [← Pic.pull_picClass, hpic, Pic.pull_picClass]
    exact LineBundle.picClass_eq_iff.mpr D.symmetric
  have ho_U : LandsIn o U := fac ▸ landsIn_comp_incl (t := z)
  have liftU_o {B : CommRingCat} (t : Spec B ⟶ Spec (CommRingCat.of (𝓞 K))) :
      liftU (t ≫ o) (ho_U.comp t) = t ≫ z := by
    apply (cancel_mono U.ι).mp
    exact (liftU_fac (t ≫ o) (ho_U.comp t)).trans
      ((congrArg (t ≫ ·) fac.symm).trans (Category.assoc t z U.ι).symm)
  have hv_o (i : D.chart) {B : CommRingCat} (t : Spec B ⟶ Spec (CommRingCat.of (𝓞 K)))
      (hi : LandsIn (t ≫ o) (L.opens i)) : v i B (t ≫ o) = D.rigidification i B t := by
    simp only [v, dite_eq_left (ho_U.comp t), liftU_o]
    exact norm i B t hi
  let r' : Option D.chart → PointFn (Spec (CommRingCat.of (𝓞 K)))
    | none => 1
    | some i => D.rigidification i
  have hr' : (L'.pull o).IsFrame r' := by
    refine ⟨⟨fun a ↦ ?_, fun a b B t ha hb ↦ ?_⟩, fun a B t ha ↦ ?_⟩
    · cases a with
      | none => intro _ _ _ _ _; exact (map_one _).symm
      | some i => exact D.rigidified.1.1 i
    · cases a with
      | none =>
        cases b with
        | none => exact (mul_one 1).symm
        | some j =>
          have hj : LandsIn (t ≫ o) (L.opens j) := landsIn_preimage.mp hb
          change (1 : B) = vInv j B (t ≫ o) * D.rigidification j B t
          rw [← hv_o j t hj, hvInv_mul_v j (ho_U.comp t) hj]
      | some i =>
        cases b with
        | none =>
          have hi : LandsIn (t ≫ o) (L.opens i) := landsIn_preimage.mp ha
          change D.rigidification i B t = v i B (t ≫ o) * 1
          rw [mul_one, hv_o i t hi]
        | some j => exact D.rigidified.1.2 i j B t ha hb
    · cases a with
      | none => exact isUnit_one
      | some i => exact D.rigidified.2 i B t ha
  let restrict : L'.H0 (𝓞 K) →ₗ[𝓞 K] L.H0 (𝓞 K) :=
    { toFun := fun f ↦ ⟨fun i ↦ f.val (some i),
        ⟨⟨fun i ↦ f.property.1.1 (some i), fun i j ↦ f.property.1.2 (some i) (some j)⟩,
          fun i ↦ f.property.2 (some i)⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrestrict_inj : Function.Injective restrict := by
    intro f₁ f₂ hEq
    have hsome (i : D.chart) : f₁.val (some i) = f₂.val (some i) :=
      congrArg (fun t : L.H0 (𝓞 K) ↦ t.val i) hEq
    apply Subtype.ext
    funext a
    cases a with
    | some i => exact hsome i
    | none =>
      funext B x
      by_cases hx : LandsIn x U
      · have hreg1 : (f₁.val none).IsRegularOn U := f₁.property.1.1 none
        have hreg2 : (f₂.val none).IsRegularOn U := f₂.property.1.1 none
        exact hreg1.ext_of_dominant_of_isOpenCover (𝟙 A.left) hreg2 L.isOpenCover
          (fun i C y hyU hyi ↦ by
            have hyU' : LandsIn y U := by simpa using hyU
            have h1 := f₁.property.1.2 none (some i) C y hyU' hyi
            have h2 := f₂.property.1.2 none (some i) C y hyU' hyi
            rw [hsome i] at h1
            simpa only [Category.comp_id] using h1.trans h2.symm)
          B x hx
      · rw [f₁.property.2 none B x hx, f₂.property.2 none B x hx]
  have hrestrict_surj : Function.Surjective restrict := by
    intro f
    obtain ⟨c, hc⟩ := hw.exists_eq_mul (f.property.1.pull U.ι)
    let f0 : PointFn A.left := fun B x ↦ if hx : LandsIn x U then PointFn.ofSection c B (liftU x hx) else 0
    have hf0_reg : f0.IsRegularOn U := by
      intro B C φ x hx
      simp only [f0, dite_eq_left hx, dite_eq_left (hx.comp _)]
      rw [liftU_comp φ x hx]
      exact PointFn.isRegularOn_ofSection c φ (liftU x hx) landsIn_top
    have hf0_eq (i : D.chart) (B : CommRingCat) (x : Spec B ⟶ A.left)
        (hx : LandsIn x U) (hi : LandsIn x (L.opens i)) :
        f.val i B x = v i B x * f0 B x := by
      have hci := hc i B (liftU x hx) (liftU_lands hx hi)
      change f.val i B (liftU x hx ≫ U.ι) = PointFn.ofSection c B (liftU x hx) * w i B (liftU x hx) at hci
      rw [liftU_fac x hx] at hci
      simp only [v, f0, dite_eq_left hx]
      rw [hci, mul_comm]
    let g : Option D.chart → PointFn A.left
      | none => f0
      | some i => f.val i
    have hg : g ∈ L'.H0 (𝓞 K) := by
      refine ⟨⟨fun a ↦ ?_, fun a b B x ha hb ↦ ?_⟩, fun a B x ha ↦ ?_⟩
      · cases a with
        | none => exact hf0_reg
        | some i => exact f.property.1.1 i
      · cases a with
        | none =>
          cases b with
          | none => exact (one_mul _).symm
          | some j =>
            change f0 B x = vInv j B x * f.val j B x
            rw [hf0_eq j B x ha hb, ← mul_assoc, hvInv_mul_v j ha hb, one_mul]
        | some i =>
          cases b with
          | none => exact hf0_eq i B x hb ha
          | some j => exact f.property.1.2 i j B x ha hb
      · cases a with
        | none => exact dite_eq_right_iff.mpr fun h ↦ (ha h).elim
        | some i => exact f.property.2 i B x ha
    exact ⟨⟨g, hg⟩, rfl⟩
  let eH0 : L.H0 (𝓞 K) ≃ₗ[𝓞 K] L'.H0 (𝓞 K) :=
    (LinearEquiv.ofBijective restrict ⟨hrestrict_inj, hrestrict_surj⟩).symm
  let D' : PrincipalThetaModel K :=
    { group := A
      abelian := D.abelian
      chart := Option D.chart
      line := L'
      rigidification := r'
      rigidified := hr'
      symmetric := hsymm'
      basis := D.basis.map eH0 }
  have hsec_some (i : D.chart) : D'.section (some i) = G.principal.section i :=
    congrArg (fun t : L.H0 (𝓞 K) ↦ t.val i)
      ((LinearEquiv.ofBijective restrict ⟨hrestrict_inj, hrestrict_surj⟩).apply_symm_apply (D.basis ()))
  have hpar' : D'.line.picClass.ParallelogramLaw := hpic.symm ▸ G.parallelogram
  have hexp_eq : markedExpMap (M := D'.model hpar') G.uniformisation =
      markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation := by
    let hbase := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase K.val.toRingHom) (A := A)
    refine AddMonoidHom.ext fun w ↦ Over.OverMorphism.ext ?_
    exact (complexPointEquiv_left (M := D'.model hpar') hbase (G.uniformisation.expMap w)).trans
      (complexPointEquiv_left (M := G.principal.model G.parallelogram) hbase
        (G.uniformisation.expMap w)).symm
  have hexp_pt (w : P.Φ s × Unit → ℂ) :
      markedExpMap (M := D'.model hpar') G.uniformisation w =
        markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation w :=
    congrFun (congrArg DFunLike.coe hexp_eq) w
  have hdiv' : HasSignedThetaDivisor (P := P) (n := s) (M := D'.model hpar')
      (markedExpMap (M := D'.model hpar') G.uniformisation) D'.section := by
    intro w₀
    obtain ⟨i, hi, a, b, ha, hb, heq⟩ := G.divisor w₀
    refine ⟨some i, ?_, a, b, ha, hb, ?_⟩
    · change LandsIn (markedExpMap (M := D'.model hpar') G.uniformisation w₀).left (L.opens i)
      rw [hexp_pt w₀]
      exact hi
    · filter_upwards [heq] with w hw
      change entireTheta (stdSpace (P.E s) Unit).vacElem w =
          a w * D'.section (some i) (CommRingCat.of ℂ)
            (markedExpMap (M := D'.model hpar') G.uniformisation w).left ∧
        D'.section (some i) (CommRingCat.of ℂ)
            (markedExpMap (M := D'.model hpar') G.uniformisation w).left =
          b w * entireTheta (stdSpace (P.E s) Unit).vacElem w
      rw [hexp_pt w, hsec_some i]
      exact hw
  let G' : MarkedPrincipalCMStage P s K :=
    { principal := D'
      action := G.action
      parallelogram := hpar'
      uniformisation := G.uniformisation
      lattice := G.lattice
      cm_marked := by
        let _ := G.action
        dsimp only
        intro a z
        exact (hexp_pt _).trans ((G.cm_marked a z).trans (congrArg (a • ·) (hexp_pt z).symm))
      divisor := hdiv' }
  have readings : G'.chart.sectionFunction G'.principal.section = G.chart.sectionFunction G.principal.section ∧
      G'.chart.basis 0 none = 1 ∧
      ∀ a i (x : Spec (CommRingCat.of ℂ) ⟶ U), x ≫ U.ι = G.chart.point a →
        LandsIn (G.chart.point a) (G.principal.line.opens i) →
        G'.chart.basis a none = G.chart.basis a i * w i _ x := by
    obtain ⟨H, hH_an, hH_val, -⟩ := analyticBasis_on_framed_open G.chart U hw
    have hH_v (a : P.Φ s × Unit → ℂ) (i : D.chart)
        (ho : LandsIn (G.chart.point a) U) (hi : LandsIn (G.chart.point a) (L.opens i)) :
        H a = G.chart.basis a i * v i (CommRingCat.of ℂ) (G.chart.point a) := by
      change H a = G.chart.basis a i * (if hx : LandsIn (G.chart.point a) U then w i _ (liftU _ hx) else 0)
      rw [dite_eq_left ho]
      exact hH_val a i (liftU (G.chart.point a) ho) (liftU_fac _ ho) hi
    let basis' (a : P.Φ s × Unit → ℂ) : Option D.chart → ℂ
      | none => H a
      | some i => G.chart.basis a i
    let C' : SignedCharts K.val.toRingHom (D'.model hpar') (P.E s) :=
      { expMap := G.chart.expMap
        holomorphic := G.chart.holomorphic
        period := G.chart.period
        basis := basis'
        nonzero := fun a o' ho' ↦ by
          cases o' with
          | none => exact (hH_an a ho').2
          | some i => exact G.chart.nonzero a i ho'
        analytic := fun a o' ho' ↦ by
          cases o' with
          | none => exact (hH_an a ho').1
          | some i => exact G.chart.analytic a i ho'
        transition := fun a o₁ o₂ h1 h2 ↦ by
          cases o₁ with
          | none =>
            cases o₂ with
            | none => exact mul_one _
            | some j =>
              change H a * vInv j (CommRingCat.of ℂ) (G.chart.point a) = G.chart.basis a j
              rw [hH_v a j h1 h2, mul_assoc]
              exact (congrArg (G.chart.basis a j * ·) (hv_mul_vInv j h1 h2)).trans (mul_one _)
          | some i =>
            cases o₂ with
            | none => exact (hH_v a i h2 h1).symm
            | some j => exact G.chart.transition a i j h1 h2
        automorphy := fun l hl a o' ho' ↦ by
          cases o' with
          | none =>
            have hper : G.chart.point (a + realImage l) = G.chart.point a := G.chart.point_period l hl a
            obtain ⟨i, hi⟩ := L.exists_landsIn (G.chart.point a)
            change H (a + realImage l) = ahMultiplier l a * H a
            rw [hH_v (a + realImage l) i (hper.symm ▸ ho') (hper.symm ▸ hi), hH_v a i ho' hi,
              hper, G.chart.automorphy l hl a i hi, mul_assoc]
          | some i => exact G.chart.automorphy l hl a i ho'
        rigidified := fun o' ho' ↦ by
          cases o' with
          | none =>
            obtain ⟨i, hi⟩ := L.exists_landsIn (G.chart.point 0)
            have hz0 : G.chart.point 0 = complexBase K.val.toRingHom ≫ o := G.chart.point_zero
            have hi' : LandsIn (complexBase K.val.toRingHom ≫ o) (L.opens i) := hz0 ▸ hi
            change H 0 * 1 = 1
            rw [mul_one, hH_v 0 i (hz0.symm ▸ ho_U.comp _) hi, hz0, hv_o i (complexBase K.val.toRingHom) hi']
            exact G.chart.rigidified i (landsIn_preimage.mpr hi')
          | some i => exact G.chart.rigidified i ho' }
    have hC'_exp : G'.chart.expMap = C'.expMap := hexp_eq
    refine ⟨?_, ?_, ?_⟩
    · rw [SignedCharts.sectionFunction_eq_of_expMap_eq G'.chart C' hC'_exp D'.isSection]
      funext a
      obtain ⟨i, hi⟩ := L.exists_landsIn (G.chart.point a)
      have h1 := C'.sectionFunction_eq D'.isSection (i := some i) hi
      have h2 := G.chart.sectionFunction_eq D.isSection hi
      change C'.sectionFunction D'.section a = G.chart.sectionFunction D.section a
      rw [h1, h2]
      dsimp only [C', basis', SignedCharts.point]
      rw [hsec_some i]
      rfl
    · have hit : LandsIn (complexBase K.val.toRingHom ≫ o) (L'.opens none) := ho_U.comp _
      have eqn := G'.chart.rigidified none (landsIn_preimage.mpr hit)
      change G'.chart.basis 0 none * 1 = 1 at eqn
      exact (mul_one _).symm.trans eqn
    · intro a i x fac hi
      have inside : LandsIn (G.chart.point a) U := fac ▸ landsIn_comp_incl
      have hit : LandsIn (G'.chart.point a) (L'.opens none) := by
        change LandsIn (markedExpMap (M := D'.model hpar') G.uniformisation a).left U
        rw [hexp_pt]
        exact inside
      exact (G'.chart.basis_eq_of_expMap_eq C' hC'_exp a none hit).trans (hH_val a i x fac hi)
  let T : IntegralCMStage P s K := { toMarkedPrincipalCMStage := G', cube := hpic.symm ▸ M.stage.cube }
  let N : D₀.IntegralModel := {
    M with
    stage := T
    baseChange := M.baseChange
    half := fun γ hγ ↦ (congrArg (fun f ↦ ratShift γ f 0 ∈ K) readings.1).mpr (M.half γ hγ)
    dimension := M.dimension
    marking := M.marking
    marked := M.marked
    cmLinear := M.cmLinear
    signed := G'.line_on_cmVariety P s M.marking M.marked
    normalized := G'.existsUnique_normalizedSectionIso P s M.marking M.marked }
  have same : T.signedScalar.val = P.vacuumScale s := by
    apply smul_left_injective ℂ (stdSpace (P.E s) Unit).entireTheta_vacElem_ne_zero
    exact T.signedScalar.property.2.trans (readings.1.trans (scalar ▸ M.stage.signedScalar.property.2.symm))
  refine ⟨N,same,?_,axes,none,ho_U,readings.2.1⟩
  rw [← same]
  exact G'.hasPrimitivePlaceVacua M.marking M.marked M.cmLinear T.signedScalar.property.1 T.signedScalar.property.2

open New.Arakelov in
/-- Choose the single arithmetic model with its endpoint normalization already
installed on the basis of the integral section module. -/
private def PhysicalCMFibre.normalizedIntegralModel {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) :
    {M : D.IntegralModel // M.stage.signedScalar.val = P.vacuumScale s ∧
      M.stage.toMarkedPrincipalCMStage.HasPrimitivePlaceVacua (P.vacuumScale s) ∧ M.HasPrimitiveEigenChart ∧
      ∃ i : M.stage.principal.chart, LandsIn (0 : Over.mk (𝟙 _) ⟶ M.stage.principal.group).left
        (M.stage.principal.line.opens i) ∧ M.stage.chart.basis 0 i = 1} :=
  Classical.choice (by
    let M := D.initialIntegralModel
    let := M.stage.action
    obtain ⟨V, z, t, _, hz, _⟩ := M.exists_markedEigenChart
    obtain ⟨L, nfL, hFL, primitive⟩ := ERH.exists_primitive_chart M.dimension hz
    obtain ⟨T, nf, hLT, G, overStage, ⟨i, mark⟩, half, exactScalar, -⟩ := M.exists_endpointStage_allPlaces_above L hFL
    let inc := hFL.trans hLT
    let := G.action
    obtain ⟨j, p, hp⟩ := overStage
    obtain ⟨h, q, hq⟩ := M.baseChange
    have comp : specMap (ringOfIntegersIncl j) ≫ specMap (ringOfIntegersIncl h) =
        specMap (ringOfIntegersIncl (h.trans j)) := ModelDescent.spMap_comp_eq rfl
    obtain ⟨v, hv, _⟩ := ModelDescent.compose_linear_base_changes comp hp hq
    let N := M.withMarkedStage inc G ⟨h.trans j, v, hv⟩ i mark half
    let := (IntermediateField.inclusion inc).toAlgebra
    obtain ⟨β, V', sub, u, _, _, _, _, _, chart, _, axes⟩ :=
      primitive T hLT G.principal.group p hp
    have eigen : N.HasPrimitiveEigenChart := by
      refine ⟨V', scaleChart sub u (pullChart p z), chart _ ?_, axes⟩
      intro a
      rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal]
      change Matrix.diagonal (fun l : P.Φ s × Unit ↦ algebraMap M.F T (M.typeEmbedding l.1 a)) *
        Matrix.diagonal (fun l ↦ (β l)⁻¹) = _
      rw [Matrix.diagonal_mul_diagonal]
      apply congrArg Matrix.diagonal
      funext τ
      exact mul_comm _ _
    obtain ⟨B,props⟩ := N.exists_normalizedOriginPresentation exactScalar eigen
    exact ⟨B,props⟩)

/-- Integral realization of the named arithmetic fibre, with the primitive
generator normalized to the endpoint's own vacuum scalar. -/
def PhysicalCMFibre.integralModel {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s) : D.IntegralModel :=
  D.normalizedIntegralModel.val

/-- The shared stage for the theta-model and marked-section consumers. -/
def physicalIntegralModel (P : Parameters k) (s : ℕ) : (physicalCMFibre P s).IntegralModel :=
  (physicalCMFibre P s).integralModel

/-- One chart of the selected physical line contains the full integral origin and has basis one there. -/
theorem physicalIntegralModel_normalizedOriginIdx (P : Parameters k) (s : ℕ) :
    let G := (physicalIntegralModel P s).stage
    ∃ i : G.principal.chart, LandsIn (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left (G.principal.line.opens i) ∧
      G.chart.basis 0 i = 1 :=
  (physicalCMFibre P s).normalizedIntegralModel.property.2.2.2

/-- In every degree at least two, a single global section of the signed
line on the selected model restricts to its specified rigidification along
the entire arithmetic identity, including residue characteristics dividing
the degree. -/
theorem physicalIntegralModel_rigidifiedPowerSection (P : Parameters k) (s N : ℕ) (hN : 2 ≤ N) :
    let G := (physicalIntegralModel P s).stage
    let D := G.principal
    let M := D.model G.parallelogram
    ∃ t : (D.line.pow N).H0 (𝓞 (physicalIntegralModel P s).F),
      ∀ i (B : CommRingCat) (a : 𝓞 (physicalIntegralModel P s).F →+* B),
        LandsIn (specMap a ≫ M.origin) ((D.line.pow N).opens i) →
        t.val i B (specMap a ≫ M.origin) = ∏ j, D.rigidification (i j) B (specMap a) :=
  (physicalIntegralModel P s).stage.principal.rigidifiedPowerSection
    (physicalIntegralModel P s).stage.parallelogram N hN

/-- One algebraic trivialization of the physical signed theta line contains
the entire arithmetic identity. Its regular vacuum coefficient evaluates the
selected integral section in this same frame on every test algebra. -/
theorem physicalIntegralModel_arithmeticOriginFrame (P : Parameters k) (s : ℕ) :
    let G := (physicalIntegralModel P s).stage
    let D := G.principal
    let M := D.model G.parallelogram
    ∃ (U : D.group.left.Opens) (z : Spec (.of (𝓞 (physicalIntegralModel P s).F)) ⟶ U),
      z ≫ U.ι = M.origin ∧ ∃ (w : D.chart → PointFn U) (c : Γ(U,⊤)),
        (D.line.pull U.ι).IsFrame w ∧
        (∀ i (B : CommRingCat) (t : Spec B ⟶ Spec (.of (𝓞 (physicalIntegralModel P s).F))),
          LandsIn (t ≫ M.origin) (D.line.opens i) → w i B (t ≫ z) = D.rigidification i B t) ∧
        ∀ i (B : CommRingCat) (t : Spec B ⟶ U), LandsIn (t ≫ U.ι) (D.line.opens i) →
          D.section i B (t ≫ U.ι) = PointFn.ofSection c B t * w i B t :=
  (physicalIntegralModel P s).stage.principal.arithmeticOriginFrame (physicalIntegralModel P s).stage.parallelogram

/-- The regular coefficient in the arithmetic origin frame reads the actual
endpoint vacuum, with one normalized analytic factor and its signed period
law. Every based integral formal point at every place lands in this open. -/
theorem physicalIntegralModel_arithmeticOriginVacuum (P : Parameters k) (s : ℕ) :
    let G := (physicalIntegralModel P s).stage
    let D := G.principal
    let M := D.model G.parallelogram
    ∃ (U : D.group.left.Opens) (z : Spec (.of (𝓞 (physicalIntegralModel P s).F)) ⟶ U)
      (w : D.chart → PointFn U) (c : Γ(U,⊤)) (F : (P.Φ s × Unit → ℂ) → ℂ),
      z ≫ U.ι = M.origin ∧ (D.line.pull U.ι).IsFrame w ∧ F 0 = 1 ∧
      (∀ i (B : CommRingCat) (t : Spec B ⟶ Spec (.of (𝓞 (physicalIntegralModel P s).F))),
        LandsIn (t ≫ M.origin) (D.line.opens i) → w i B (t ≫ z) = D.rigidification i B t) ∧
      (∀ i (B : CommRingCat) (x : Spec B ⟶ U), LandsIn (x ≫ U.ι) (D.line.opens i) →
        D.section i B (x ≫ U.ι) = PointFn.ofSection c B x * w i B x) ∧
      (∀ a, LandsIn (G.chart.point a) U → AnalyticAt ℂ F a ∧ F a ≠ 0) ∧
      (∀ a i (x : Spec (.of ℂ) ⟶ U), x ≫ U.ι = G.chart.point a → LandsIn (G.chart.point a) (D.line.opens i) →
        F a = G.chart.basis a i * w i _ x) ∧
      (∀ i, ∃ v : PointFn D.group.left, v.IsRegularOn (U ⊓ D.line.opens i) ∧
        (∀ (A : CommRingCat) (x : Spec A ⟶ U), v A (x ≫ U.ι) = w i A x) ∧
        ∀ a, LandsIn (G.chart.point a) U → LandsIn (G.chart.point a) (D.line.opens i) →
          F a = G.chart.basis a i * v _ (G.chart.point a)) ∧
      (∀ l ∈ idealLattice (P.E s) Unit, ∀ a, LandsIn (G.chart.point a) U →
        F (a + realImage l) = ahMultiplier l a * F a) ∧
      (∀ a (x : Spec (.of ℂ) ⟶ U), x ≫ U.ι = G.chart.point a →
        F a * PointFn.ofSection c _ x = P.vacuumScale s * entireTheta (stdSpace (P.E s) Unit).vacElem a) ∧
      ∀ (τ R : Type) [CommRing R] [IsLocalRing R] (b : 𝓞 (physicalIntegralModel P s).F →+* R)
        (x : Spec (.of (MvPowerSeries τ R)) ⟶ D.group.left),
        specMap MvPowerSeries.constantCoeff ≫ x = specMap b ≫ M.origin → LandsIn x U := by
  intro G D M
  obtain ⟨U,z,fac,w,c,frame,norm,read⟩ := physicalIntegralModel_arithmeticOriginFrame P s
  obtain ⟨F,analytic,coords,regular⟩ := analyticBasis_on_framed_open G.chart U frame
  let b := complexBase (physicalIntegralModel P s).F.val.toRingHom
  have origin : G.chart.point 0 = b ≫ M.origin := G.chart.point_zero
  obtain ⟨i,hi⟩ := D.line.exists_landsIn (G.chart.point 0)
  change z ≫ U.ι = M.origin at fac
  have atZero : (b ≫ z) ≫ U.ι = G.chart.point 0 :=
    (Category.assoc ..).trans ((congrArg (b ≫ ·) fac).trans origin.symm)
  have hi' : LandsIn (b ≫ M.origin) (D.line.opens i) := origin ▸ hi
  have one : F 0 = 1 := by
    exact (coords 0 i (b ≫ z) atZero hi).trans
      ((congrArg (G.chart.basis 0 i * ·) (norm i _ b hi')).trans (G.chart.rigidified i (landsIn_preimage.mpr hi')))
  refine ⟨U,z,w,c,F,fac,frame,one,norm,read,analytic,coords,regular,?_,?_,?_⟩
  · intro l hl a hit
    let t := G.chart.point a
    have per := G.chart.point_period l hl a
    obtain ⟨j,hj⟩ := D.line.exists_landsIn t
    let x := IsOpenImmersion.lift U.ι t (by rw [U.range_ι]; rintro _ ⟨y,rfl⟩; exact hit (TopologicalSpace.Opens.mem_top y))
    have xf : x ≫ U.ι = t := IsOpenImmersion.lift_fac ..
    rw [coords _ j x (xf.trans per.symm) (per ▸ hj),coords a j x xf hj,G.chart.automorphy l hl a j hj,mul_assoc]
  · intro a x xf
    obtain ⟨j,hj⟩ := D.line.exists_landsIn (G.chart.point a)
    have ev := read j _ x (xf.symm ▸ hj)
    rw [xf] at ev
    have eqn := (congrFun G.signedScalar.property.2 a).trans (G.chart.sectionFunction_eq D.isSection hj)
    have scalar : G.signedScalar.val = P.vacuumScale s := (physicalCMFibre P s).normalizedIntegralModel.property.1
    change G.signedScalar.val * _ = _ at eqn
    rw [scalar,ev] at eqn
    rw [coords a j x xf hj,eqn]
    ring
  · intro τ R _ _ coeff x hx
    apply New.MarkedFrame.landsIn_of_constantCoeff
    have through : LandsIn M.origin U := fac ▸ (landsIn_comp_incl (t := z))
    exact hx.symm ▸ through.comp (specMap coeff)

/-- Select the actual arithmetic stage together with its signed pullback, using
only the compositum with the requested field. -/
private def physicalSignedModelAbove (P : Parameters k) (s : ℕ) (coeff : IntermediateField ℚ ℂ)
    [NumberField coeff] :
    let M := physicalIntegralModel P s
    {N : (physicalCMFibre P s).IntegralModel // coeff ≤ N.F ∧
      N.stage.signedScalar.val = P.vacuumScale s ∧
      N.stage.toMarkedPrincipalCMStage.HasPrimitivePlaceVacua (P.vacuumScale s) ∧
      N.F = M.F ⊔ coeff ∧ ∃ j : M.F ≤ N.F, M.stage.IsSignedPullback j N.stage} := by
  intro M
  classical
  have norm := (physicalCMFibre P s).normalizedIntegralModel.property
  by_cases contained : coeff ≤ M.F
  · exact ⟨M, contained, norm.1, norm.2.1, (sup_eq_left.mpr contained).symm, le_rfl, M.stage.isSignedPullback_self⟩
  · let L := M.F ⊔ coeff
    let : NumberField L := { to_finiteDimensional := IntermediateField.finiteDimensional_sup M.F coeff }
    let j : M.F ≤ L := le_sup_left
    let := M.stage.action
    apply Classical.choice
    obtain ⟨G, signed, same, iso, exp⟩ := M.stage.exists_signedPullback_overfield j
    let := G.action
    have cart := signed.choose_spec.1
    obtain ⟨h, q, hq⟩ := M.baseChange
    have comp : specMap (ringOfIntegersIncl j) ≫ specMap (ringOfIntegersIncl h) =
        specMap (ringOfIntegersIncl (h.trans j)) := ModelDescent.spMap_comp_eq rfl
    obtain ⟨v, hv, _⟩ := ModelDescent.compose_linear_base_changes comp cart hq
    let i := iso ≪≫ M.marking
    have mark z : G.uniformisation.expMap z ≫ i.hom = (P.cmVarietyUniformisation s).expMap z := by
      change G.uniformisation.expMap z ≫ iso.hom ≫ M.marking.hom = _
      rw [← Category.assoc, exp, M.marked]
    have half : G.HasHalfReadings := by
      intro γ hγ
      change ratShift γ (G.chart.sectionFunction G.principal.section) 0 ∈ L
      rw [← same]
      exact j (M.half γ hγ)
    have scalar : G.signedScalar.val = P.vacuumScale s := by
      apply smul_left_injective ℂ (stdSpace (P.E s) Unit).entireTheta_vacElem_ne_zero
      exact G.signedScalar.property.2.trans (same.symm.trans (norm.1 ▸ M.stage.signedScalar.property.2.symm))
    have places := G.toMarkedPrincipalCMStage.hasPrimitivePlaceVacua i mark
      (G.isLinear_of_markedExponential (P.cmVarietyUniformisation s) i.hom mark (P.cmVarietyUniformisation_smul s))
      G.signedScalar.property.1 G.signedScalar.property.2
    exact ⟨M.withMarkedStage j G ⟨h.trans j, v, hv⟩ i mark half, le_sup_right, scalar,
      scalar ▸ places, rfl, j, signed⟩

/-- The public physical model above arbitrary coefficients, with the original
projections to its field inclusion, scale, and integral vacuum readings. -/
def physicalIntegralModelAbove (P : Parameters k) (s : ℕ) (coeff : IntermediateField ℚ ℂ)
    [NumberField coeff] : {N : (physicalCMFibre P s).IntegralModel // coeff ≤ N.F ∧
      N.stage.signedScalar.val = P.vacuumScale s ∧
      N.stage.toMarkedPrincipalCMStage.HasPrimitivePlaceVacua (P.vacuumScale s)} :=
  let X := physicalSignedModelAbove P s coeff
  ⟨X.val, X.property.1, X.property.2.1, X.property.2.2.1⟩

/-- On the actual returned group, the extension field is precisely the compositum.
The cartesian CM projection pulls back the signed line, all transition functions,
the marked exponential and the normalized integral generator on every test ring. -/
theorem physicalIntegralModelAbove_joint (P : Parameters k) (s : ℕ) (coeff : IntermediateField ℚ ℂ)
    [NumberField coeff] :
    let M := physicalIntegralModel P s
    let N := (physicalIntegralModelAbove P s coeff).val
    N.F = M.F ⊔ coeff ∧ (∃ j : M.F ≤ N.F, M.stage.IsSignedPullback j N.stage) ∧
      N.stage.chart.sectionFunction N.stage.principal.section =
        M.stage.chart.sectionFunction M.stage.principal.section := by
  intro M N
  have joint := (physicalSignedModelAbove P s coeff).property.2.2.2
  refine ⟨joint.1, joint.2, N.stage.signedScalar.property.2.symm.trans ?_⟩
  rw [show N.stage.signedScalar.val = P.vacuumScale s from (physicalIntegralModelAbove P s coeff).property.2.1,
    ← show M.stage.signedScalar.val = P.vacuumScale s from (physicalCMFibre P s).normalizedIntegralModel.property.1]
  exact M.stage.signedScalar.property.2

/-- Extending by coefficients already present makes no change to the group,
the period field or the chosen generator. -/
theorem physicalIntegralModelAbove_of_le (P : Parameters k) (s : ℕ) (coeff : IntermediateField ℚ ℂ)
    [NumberField coeff] (h : coeff ≤ (physicalIntegralModel P s).F) :
    (physicalIntegralModelAbove P s coeff).val = physicalIntegralModel P s := by
  simp only [physicalIntegralModelAbove, physicalSignedModelAbove, h, dite_eq_left]

/-- The common model, as chosen, reads exactly the endpoint scalar. -/
theorem physicalIntegralModel_scalar (P : Parameters k) (s : ℕ) :
    (physicalIntegralModel P s).stage.signedScalar.val = P.vacuumScale s :=
  (physicalCMFibre P s).normalizedIntegralModel.property.1

/-- At every finite place the chosen physical stage has a primitive section with
the endpoint scalar, the marked division pairing, and the Weil divisor in its
given analytic frame. The group and generator are those of the shared model. -/
theorem physicalIntegralModel_endpointPlaceVacua (P : Parameters k) (s : ℕ) :
    (physicalIntegralModel P s).stage.toMarkedPrincipalCMStage.HasPrimitivePlaceVacua (P.vacuumScale s) :=
  (physicalCMFibre P s).normalizedIntegralModel.property.2.1

/-- The endpoint's own group has primitive integral axes for its marked CM type. -/
theorem physicalIntegralModel_primitiveEigenChart (P : Parameters k) (s : ℕ) :
    (physicalIntegralModel P s).HasPrimitiveEigenChart :=
  (physicalCMFibre P s).normalizedIntegralModel.property.2.2.1

/-- The chosen normalized integral stage has exactly the principal rank of
liftable sections at every tame level. The reductions of its division labels
are distinct and their translations give the full endomorphism algebra. -/
theorem physicalIntegralModel_liftableDivisionBasis (P : Parameters k) (s p N : ℕ)
    [Fact p.Prime] [PadicPlace p] (hN : 2 ≤ N) (tame : p.Coprime N) :
    let G := (physicalIntegralModel P s).stage
    G.chart.HasLiftableDivisionBasis G.principal.isSection p N hN := by
  intro G
  exact G.chart.exists_liftableDivisionBasis G.principal.isSection G.parallelogram
    (Variety.isGroupBaseChange_counit (O := ℤ) (A := G.principal.group) (complexBase _))
    G.uniformisation rfl hN tame (G.principal.reduced_ne_zero _ G.parallelogram p)

/-- On the shared stage these integral power sections form a basis both of
their reductions and, in the marked frame, of all complex theta functions. -/
theorem physicalIntegralModel_integralPowerBasis (P : Parameters k) (s p N : ℕ)
    [Fact p.Prime] [PadicPlace p] (hN : 2 ≤ N) (tame : p.Coprime N) :
    (physicalIntegralModel P s).stage.chart.HasIntegralPowerBasis p N := by
  let G := (physicalIntegralModel P s).stage
  exact G.chart.integralPowerBasis_of_divisionBasis G.principal.isSection
    (Variety.isGroupBaseChange_counit (O := ℤ) (A := G.principal.group) (complexBase _))
    G.uniformisation rfl (physicalIntegralModel_liftableDivisionBasis P s p N hN tame)

open scoped Pointwise in
/-- Membership in the integral theta lattice of the selected stage is detected
by normalized values on its tame division points at the chosen place. -/
theorem physicalIntegralModel_integralThetaPower_iff (P : Parameters k) (s p N : ℕ)
    [Fact p.Prime] [PadicPlace p] (hN : 2 ≤ N) (tame : p.Coprime N) (f : signedThetaPowerSpace (P.E s) N) :
    let G := (physicalIntegralModel P s).stage
    G.chart.IsIntegralThetaPower p f ↔ ∀ q : DivisionClasses (P.E s) N,
      let t := (G.chart.torsionCharts G.principal.isSection).divisionPoint p q.out.val q.out.property
      f.val (realImage t.label) / G.chart.basis (realImage t.label) t.chart ^ N ∈ embValRing (p := p) := by
  intro G
  exact G.chart.integralThetaPower_iff_divisionValues G.principal.isSection
    (Variety.isGroupBaseChange_counit (O := ℤ) (A := G.principal.group) (complexBase _))
    G.uniformisation rfl (physicalIntegralModel_liftableDivisionBasis P s p N hN tame)
    (exists_liftable_origin_of_nonzero_reduction G.principal.isSection G.parallelogram hN
      (G.principal.reduced_ne_zero _ G.parallelogram p)) f

/-- Exactly N^g division points give simultaneous integral and complex
coordinates on the endpoint-normalized stage. Every special-fibre section
lifts precisely when their evaluations separate all special-fibre sections. -/
theorem physicalIntegralModel_divisionInterpolation (P : Parameters k) (s p N : ℕ)
    [Fact p.Prime] [PadicPlace p] (hN : 2 ≤ N) (tame : p.Coprime N) :
    let G := (physicalIntegralModel P s).stage
    G.chart.HasDivisionInterpolation G.principal.isSection p N := by
  intro G
  exact G.chart.divisionInterpolation_of_markedUniformisation G.principal.isSection
    (Variety.isGroupBaseChange_counit (O := ℤ) (A := G.principal.group) (complexBase _))
    G.uniformisation rfl (physicalIntegralModel_liftableDivisionBasis P s p N hN tame)
    (exists_liftable_origin_of_nonzero_reduction G.principal.isSection G.parallelogram hN
      (G.principal.reduced_ne_zero _ G.parallelogram p))

/-- The complete integral linear system of this tame power has a basis
whose projective coordinates at the chosen division sections are the
standard coordinate vectors. -/
theorem physicalIntegralModel_interpolationCoordinates (P : Parameters k) (s p N : ℕ)
    [Fact p.Prime] [PadicPlace p] (hN : 2 ≤ N) (tame : p.Coprime N) :
    let G := (physicalIntegralModel P s).stage
    G.chart.HasInterpolationCoordinates G.principal.isSection p N := by
  intro G
  exact G.chart.interpolationCoordinates_of_divisionInterpolation G.principal.isSection hN
    G.parallelogram (G.principal.reduced_ne_zero _ G.parallelogram p)
    (physicalIntegralModel_divisionInterpolation P s p N hN tame)

/-- Read the theta model on the selected integral stage using its ordinary
coordinates. The coefficient field, upper scales and primitive basis come
from that stage and those coordinates. -/
def PhysicalCMFibre.IntegralModel.thetaStage {P : Parameters k} {s : ℕ}
    {D : PhysicalCMFibre P s} (M : D.IntegralModel) (coords : M.stage.OrdinaryThetaCoordinates) :
    Σ TM : ThetaModel P s, PhysicalThetaStage TM :=
  M.stage.ordinaryMarkedStage coords M.half

@[simp] theorem PhysicalCMFibre.IntegralModel.thetaStage_upper {P : Parameters k} {s : ℕ}
    {D : PhysicalCMFibre P s} (M : D.IntegralModel) (coords : M.stage.OrdinaryThetaCoordinates) :
    (M.thetaStage coords).1.s_upper = coords.t := rfl

@[simp] theorem PhysicalCMFibre.IntegralModel.thetaStage_scalar {P : Parameters k} {s : ℕ}
    {D : PhysicalCMFibre P s} (M : D.IntegralModel) (coords : M.stage.OrdinaryThetaCoordinates) :
    (M.thetaStage coords).1.a = M.stage.signedScalar.val := rfl

/-- On the one physical family, the ordinary theta-model constructor takes
the section coefficient from the endpoint-normalized integral basis. -/
theorem physicalIntegralModel_thetaStage_scalar (P : Parameters k) (s : ℕ)
    (coords : (physicalIntegralModel P s).stage.OrdinaryThetaCoordinates) :
    ((physicalIntegralModel P s).thetaStage coords).1.a = P.vacuumScale s :=
  ((physicalIntegralModel P s).thetaStage_scalar coords).trans (physicalIntegralModel_scalar P s)

/-- The marked integral stage supplies its own half readings, CM-linear comparison
and exact exponential. -/
theorem PhysicalCMFibre.IntegralModel.primitiveThetaModel {P : Parameters k} {s : ℕ}
    {D : PhysicalCMFibre P s} (M : D.IntegralModel) (coords : M.stage.OrdinaryThetaCoordinates) :
    HasPrimitiveMarkedThetaModelOn P s (P.cmVariety s) (P.cmVarietyUniformisation s) :=
  (M.thetaStage coords).2.onVariety (P.cmVarietyUniformisation s) M.marking M.marked
    (P.cmVarietyUniformisation_smul s)

end VacuumDescent.CubicalFibreModel

/-- The cofinal stages of the named physical family already supply the integral
vacuum, before choosing any local coordinates to build a full theta model. -/
theorem hasIntegralVacuum_of_cofinalPhysicalThetaStages (P : Parameters k)
    (models : ∀ s, ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
      (B : Over (Spec (CommRingCat.of (𝓞 K)))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B),
      HasCofinalPhysicalThetaStages P s B) : P.HasIntegralVacuum := by
  have stages (s : ℕ) : ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), Nonempty (IntegralCMStage P s F) := by
    obtain ⟨K, _, B, _, _, family⟩ := models s
    obtain ⟨F, nf, _, _, nextField⟩ := family K
    obtain ⟨G, _⟩ := nextField F le_rfl
    exact ⟨F, nf, ⟨G⟩⟩
  choose F nf G using stages
  exact P.hasIntegralVacuum_of_integralCMStages F (fun s ↦ (G s).some)

/-- Completed good models on the marked number-field fibres supply the primitive
integral vacuum using the descended signed classes. -/
theorem hasIntegralVacuum_of_markedCompletedModels (P : Parameters k)
    (models : ∀ s, ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
      (X : Over (Spec (CommRingCat.of K))) (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 (P.E s)) X)
      (π : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X),
      IsGroupBaseChange (R := 𝓞 (P.E s)) _ π ∧ (∀ v, ModelDescent.HasCompleteGoodModelAt X v)) :
    P.HasIntegralVacuum := by
  apply hasIntegralVacuum_of_cofinalPhysicalThetaStages P
  intro s
  obtain ⟨K, _, X, _, _, π, hπ, good⟩ := models s
  exact exists_cofinalPhysicalThetaStages_of_markedCompletedModel P s X hπ good

end ERH
