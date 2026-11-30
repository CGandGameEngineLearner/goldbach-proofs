import Lib.Shimura.AbelianScheme.CubeLaw
import New.Derivatives.Vacuum.CubicalConjugateHeight
import New.Derivatives.Vacuum.CubicalSectionDegree
import New.Derivatives.Vacuum.DivisionLatticeMarking
import New.Derivatives.Vacuum.PrincipalThetaModel
import New.Derivatives.Vacuum.SignedThetaDivisor

/-! # The signed divisor of the integral section on the actual-class complex fibres -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {L : Type} [Field L] {η : L →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
  {E : Type} [Field E] [CMType E] [WeilData E] {S : M.chart → PointFn M.X}

/-- The integral section has the signed vacuum divisor on a specified complex
uniformization with the actual Weil lattice. The exponential is the map to the
fixed integral model induced by that uniformization. -/
structure GeometricFibreDivisor (η : L →+* ℂ) (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L))))
    (E : Type) [Field E] [CMType E] [WeilData E] (S : M.chart → PointFn M.X) where
  uniformization : Uniformisation ((Over.pullback (complexBase η)).obj M.group) (InfinitePlace E × Unit → ℂ)
  lattice_eq : uniformization.lattice = realLattice E Unit
  divisor : HasVacuumThetaDivisor (M := M) (E := E) (markedExpMap (σ := η) (M := M) uniformization) S

/-- The signed chart on the very exponential where the Cartier divisor was compared. -/
def GeometricFibreDivisor.toFibreChart (D : GeometricFibreDivisor η M E S) (hS : M.line.IsSection S) :
    GeometricFibreChart η M E := by
  let h := Variety.isGroupBaseChange_counit (complexBase η) (A := M.group)
  obtain ⟨holomorphic, kernel, -⟩ := markedExpMapOfBaseChange_spec h D.uniformization
  have period (l : Unit → E) (hl : l ∈ idealLattice E Unit) :
      markedExpMap (σ := η) (M := M) D.uniformization (realImage l) = 0 :=
    (kernel _).2 (D.lattice_eq.symm ▸ mem_realLattice.2 ⟨l, hl, rfl⟩)
  exact ⟨D.uniformization, D.lattice_eq,
    SignedCharts.ofVacuumThetaDivisor holomorphic period hS D.divisor, rfl⟩

/-- Any signed chart on this marked uniformization computes the same torus norm
of every integral section. This also identifies the metric in the Bost formula. -/
theorem GeometricFibreDivisor.torusNormSq_eq (D : GeometricFibreDivisor η M E S)
    (hS : M.line.IsSection S) (C : GeometricFibreChart η M E)
    (hu : C.uniformization = D.uniformization) (t : M.line.H0 (𝓞 L)) :
    (D.toFibreChart hS).chart.torusNormSq t = C.chart.torusNormSq t := by
  have he : (D.toFibreChart hS).chart.expMap = C.chart.expMap := by rw [C.exp_eq, hu]; rfl
  simp only [SignedCharts.torusNormSq, SignedCharts.sectionFunction_eq_of_expMap_eq _ _ he t.property.1]

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

/-- Geometric data for the actual conjugate Weil field, with its own polarizer
and lattice fixed by the bottom reciprocity pair. -/
abbrev ActualClassDivisor [NumberField L] (P : Parameters k) (n : ℕ) (ι η : L →+* ℂ)
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))) (S : M.chart → PointFn M.X)
    (B : BottomCMTransport P (liftToEmbedding ι η)) :=
  let E' := WithPlaceEmbedding (P.E n) (CMType.conjBy (E := P.E n) (liftToEmbedding ι η)).toPlaceEmbedding
  letI : WeilData E' := (B.presentation n).val
  GeometricFibreDivisor η M E' S

/-- The geometric chart required by the Colmez calculation, from the divisor
of the very section used there and the marked uniformization of its complex fibre. -/
def ActualClassDivisor.toFibreChart [NumberField L] {n : ℕ} {ι η : L →+* ℂ}
    {B : BottomCMTransport P (liftToEmbedding ι η)} (D : ActualClassDivisor P n ι η M S B)
    (hS : M.line.IsSection S) : ActualClassChart P n ι η M B := by
  letI := (B.presentation n).val
  exact GeometricFibreDivisor.toFibreChart D hS

open scoped nonZeroDivisors in
/-- **Physical assembly of `ThetaModelSection` from `PrincipalThetaModel` and its parallelogram law
`par : D.line.picClass.ParallelogramLaw`** (no global `TheoremOfTheCube` premise required; accepts
`par` directly from Route A's `PrincipalThetaModel.parallelogramLaw_of_complexFibre` /
`parallelogramLaw_of_iso_cmVariety`). -/
def ThetaModelSection.ofPrincipalThetaModel_of_par {s : ℕ} {T : ERH.ThetaModel P s}
    {H : SerreTensorHeight P.F}
    (D : PrincipalThetaModel T.K)
    (par : D.line.picClass.ParallelogramLaw)
    (u : Uniformisation
      ((Over.pullback (complexBase T.K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (divisor : HasSignedThetaDivisor (P := P) (n := s) (M := D.model par)
      (markedExpMap (σ := T.K.val.toRingHom) (M := D.model par) u) D.section)
    (vacuum_eq :
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := T.K.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor).sectionFunction D.section = T.F_vac)
    (pairing : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := T.K.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor).torsionCharts
        D.isSection).PrincipalWeilComparison q (if q = 2 then 3 else 2))
    (fibres : ∀ w : InfinitePlace T.K,
      ActualClassDivisor P s T.K.val.toRingHom w.embedding (D.model par) D.section
        (BottomCMTransport.canonical P _))
    (hv : T.v = 1)
    (degree :
      -(H.height (ModuleCat.of (𝓞 P.F) (halfIdealModule P s)) / 2 +
        (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi)) ≤
        (vacuumMetric (M := D.model par) D.basis
          (fun w ↦ actualClassUniformization ((fibres w).toFibreChart D.isSection))).normalizedDegree) :
    ThetaModelSection P s T H :=
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := T.K.val.toRingHom)
    (M := D.model par) u lat D.isSection divisor
  let theta (q : ℕ) [Fact q.Prime] [PadicPlace q] :=
    TorsionCharts.reducedThetaStructure_of_weilPairing chart D.isSection par
      (D.reduced_ne_zero T.K.val.toRingHom par q) (pairing q)
  let metric := vacuumMetric (M := D.model par) D.basis
    (fun w ↦ actualClassUniformization ((fibres w).toFibreChart D.isSection))
  { model := D.model par
    S := D.section
    section_mem := D.isSection
    chart := chart
    vacuum_eq := vacuum_eq
    theta := theta
    parallelogram := par
    primitive := fun q _ _ ↦ D.reduced_ne_zero T.K.val.toRingHom par q
    metric := metric
    content := by
      have hsurv : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
          (D.model par).NonzeroOnSpecialFibre T.K.val.toRingHom D.section q := fun q _ _ ↦
        (chart.torsionCharts D.isSection).nonzeroOnSpecialFibre D.isSection
          ((theta q).some.ofNonzeroReduction D.isSection par (by split <;> decide)
            (D.reduced_ne_zero T.K.val.toRingHom par q)) (by split <;> decide)
      rw [hv, sectionContent_eq_top metric T.K.val D.isSection hsurv,
        FractionalIdeal.coeIdeal_top]
    degree := degree
    arch := fun σ γ ↦ by
      rw [← vacuum_eq]
      exact norm_conjugate_ratShift_le_actualClassMetric chart D.basis D.isSection
        (fun w ↦ (fibres w).toFibreChart D.isSection) σ γ }

/-- **Physical assembly of `ThetaModelSection` from the shared ORDER-0009 `PrincipalThetaModel`:**
discharges `model`, `S`, `section_mem`, `chart`, `theta`, `parallelogram`, `primitive`, `metric`,
`content` (from `T.v = 1`), `arch`, AND `BottomCMTransport` (unconditionally via
`BottomCMTransport.canonical P` from `PhysicalThetaTransport`) simultaneously, connecting
`PrincipalThetaModel`, `CubeLaw`, `SignedThetaDivisor`, `DivisionLatticeMarking`,
`CubicalConjugateHeight`, and `CubicalHeightDivisor` directly into
`ERH.main_of_thetaModel_cubicalSections` (ZERO `h_a`, ZERO `h_prim`, ZERO `h_vmean`,
ZERO `h_prim_sec`, ZERO `BottomCMTransport` hypothesis!). -/
def ThetaModelSection.ofPrincipalThetaModel {s : ℕ} {T : ERH.ThetaModel P s}
    {H : SerreTensorHeight P.F}
    (D : PrincipalThetaModel T.K)
    (cube : TheoremOfTheCube (Spec (CommRingCat.of (𝓞 T.K))))
    (u : Uniformisation
      ((Over.pullback (complexBase T.K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (divisor :
      let par := cube.parallelogramLaw_of_isIsomorphic_pull_neg D.line D.symmetric;
      HasSignedThetaDivisor (P := P) (n := s) (M := D.model par)
        (markedExpMap (σ := T.K.val.toRingHom) (M := D.model par) u) D.section)
    (vacuum_eq :
      let par := cube.parallelogramLaw_of_isIsomorphic_pull_neg D.line D.symmetric;
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := T.K.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor).sectionFunction D.section = T.F_vac)
    (pairing : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      let par := cube.parallelogramLaw_of_isIsomorphic_pull_neg D.line D.symmetric;
      ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := T.K.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor).torsionCharts
        D.isSection).PrincipalWeilComparison q (if q = 2 then 3 else 2))
    (fibres : ∀ w : InfinitePlace T.K,
      let par := cube.parallelogramLaw_of_isIsomorphic_pull_neg D.line D.symmetric;
      ActualClassDivisor P s T.K.val.toRingHom w.embedding (D.model par) D.section
        (BottomCMTransport.canonical P _))
    (hv : T.v = 1)
    (degree :
      let par := cube.parallelogramLaw_of_isIsomorphic_pull_neg D.line D.symmetric;
      -(H.height (ModuleCat.of (𝓞 P.F) (halfIdealModule P s)) / 2 +
        (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi)) ≤
        (vacuumMetric (M := D.model par) D.basis
          (fun w ↦ actualClassUniformization ((fibres w).toFibreChart D.isSection))).normalizedDegree) :
    ThetaModelSection P s T H :=
  ThetaModelSection.ofPrincipalThetaModel_of_par D
    (cube.parallelogramLaw_of_isIsomorphic_pull_neg D.line D.symmetric) u lat divisor vacuum_eq
    pairing fibres hv degree

end ERH.VacuumDescent.CubicalFibreModel
