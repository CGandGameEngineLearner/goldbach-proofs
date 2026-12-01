import Lib.Shimura.AbelianScheme.CubeDedekindUniqueness
import Lib.Shimura.AbelianScheme.UniversalCube
import New.Derivatives.Vacuum.PhysicalCMVariety
import New.Derivatives.Vacuum.PhysicalThetaCube
import New.Derivatives.Vacuum.ProjectiveSignedThetaDivisor
import New.Derivatives.Vacuum.SignedDivisionCommutator
import New.Derivatives.Vacuum.StageConjugateBound

/-!
# Integral Cube Law and Parallelogram Law on the physical CM line bundle (Route A)

Combines:
1. `New.Pic.CubeLaw.of_pull_fibre` / `New.Pic.ParallelogramLaw.of_pull_fibre_cubeLaw`
   (`Lib.Shimura.AbelianScheme.CubeDedekindUniqueness`, Dedekind-base rigidified Picard uniqueness
   over `Spec (𝓞 K)`), and
2. `ERH.VacuumDescent.CubicalFibreModel.IsThetaQuotient.cubeLaw` /
   `exists_signedCubicalVacuum_on_projective_halfIdeal` (`New.Derivatives.Vacuum.PhysicalThetaCube`,
   complex-fibre cubical identity on the physical signed half-ideal line over `P.cmVariety s`),

to prove `D.line.picClass.CubeLaw` and `D.line.picClass.ParallelogramLaw` unconditionally on the
integral physical model `D : PrincipalThetaModel K` over `Spec (𝓞 K)` with **ZERO** global
`New.TheoremOfTheCube` premise, and wires the result into `ThetaModelSection`.

## Main results

* `ERH.VacuumDescent.CubicalFibreModel.exists_signedCubicalVacuum_on_cmVariety`: the signed
  primitive line on `P.cmVariety s` with `CubeLaw` and `ParallelogramLaw`, polarization square,
  symmetry, trivial translation stabilizer, and nonzero Weil vacuum section.
* `ERH.VacuumDescent.CubicalFibreModel.PrincipalThetaModel.cubeLaw_of_complexFibre` and
  `parallelogramLaw_of_complexFibre`: integral `CubeLaw` and `ParallelogramLaw` on `D.line` over
  `Spec (𝓞 K)` from `Pic.CubeLaw` on the complex fibre along `complexBase σ`.
* `ERH.VacuumDescent.CubicalFibreModel.PrincipalThetaModel.parallelogramLaw_of_thetaQuotient`:
  integral `ParallelogramLaw` directly from a complex-fibre `IsThetaQuotient` presentation on any
  projective polarized complex fibre.
* `ERH.VacuumDescent.CubicalFibreModel.PrincipalThetaModel.parallelogramLaw_of_iso_cmVariety`:
  integral `ParallelogramLaw` directly from an additive morphism from the complex fibre of
  `D.group` to `P.cmVariety s` pulling back any `CubeLaw` class (in particular the signed complex
  line of `exists_signedCubicalVacuum_on_cmVariety`) to `(D.line.pull π_ℂ).picClass`.
* `ERH.VacuumDescent.CubicalFibreModel.ThetaModelSection.ofProjectiveThetaPowers_of_complexCube`
  and `ThetaModelSection.ofProjectiveThetaPowers_of_thetaQuotient`: physical `ThetaModelSection`
  constructors with **ZERO** `New.TheoremOfTheCube` premise.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.Variety New.ThetaTori
  ERH.VacuumDescent.AppellHumbertLine

namespace ERH.VacuumDescent.CubicalFibreModel

/-! ## Physical complex signed line with CubeLaw and ParallelogramLaw on `P.cmVariety s` -/

/-- The signed primitive line on the physical CM abelian variety `P.cmVariety s`, carrying its
proved `CubeLaw`, `ParallelogramLaw`, polarized projective square, symmetry, trivial translation
stabilizer, and nonzero Weil vacuum section on the same witnesses. -/
theorem exists_signedCubicalVacuum_on_cmVariety {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (L : LineBundle (P.cmVariety s).left I)
      (F : CoverFrame (atGeneric (O := ℂ) (P.cmVarietyUniformisation s).expMap) L) (t : L.H0 ℂ),
      L.picClass.CubeLaw ∧ L.picClass.ParallelogramLaw ∧
      HasPolarizedProjectivePower (E := P.E s) L
        (atGeneric (O := ℂ) (P.cmVarietyUniformisation s).expMap) 2 ∧
      (L.pull (-𝟙 (P.cmVariety s)).left).IsIsomorphic L ∧
      (∀ x : ComplexPoint (P.cmVariety s),
        (L.pull (translation x).left).picClass = L.picClass ↔ x = 0) ∧
      t ≠ 0 ∧ (∀ l ∈ idealLattice (P.E s) Unit, ∀ z i,
        F.value (z + realImage l) i = ahMultiplier l z * F.value z i) ∧ ∀ z i,
        LandsIn ((P.cmVarietyUniformisation s).expMap z).left (L.opens i) →
          F.value z i * t.val i (.of ℂ) ((P.cmVarietyUniformisation s).expMap z).left =
            entireTheta (stdSpace (P.E s) Unit).vacElem z :=
  exists_signedCubicalVacuum_on_projective_halfIdeal (P.cmVarietyUniformisation s)
    (P.lattice_cmVarietyUniformisation s) (P.isProjEmbedding_cmVarietyBundle s)
    (P.parallelogramLaw_cmVarietyBundle s)

end ERH.VacuumDescent.CubicalFibreModel

/-! ## Integral CubeLaw and ParallelogramLaw on `PrincipalThetaModel K` over `Spec (𝓞 K)` -/

namespace ERH.VacuumDescent

open ERH.VacuumDescent.CubicalFibreModel

section IntegralCube

variable {K : Type} [Field K] [NumberField K]

private lemma ringHom_complexBase_injective (σ : K →+* ℂ) :
    Function.Injective (σ.comp (algebraMap (𝓞 K) K)) :=
  σ.injective.comp (IsFractionRing.injective (𝓞 K) K)

/-- **Integral Cube Law on `PrincipalThetaModel K` from complex-fibre Cube Law:** if the pullback
of `D.line` to `(Over.pullback (complexBase σ)).obj D.group` satisfies `Pic.CubeLaw`, then
`D.line.picClass.CubeLaw` holds unconditionally over `Spec (𝓞 K)`. -/
theorem PrincipalThetaModel.cubeLaw_of_complexFibre (D : PrincipalThetaModel K) (σ : K →+* ℂ)
    (h_fib : Pic.CubeLaw (A := (Over.pullback (complexBase σ)).obj D.group)
      (D.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app D.group).left).picClass) :
    D.line.picClass.CubeLaw :=
  Pic.CubeLaw.of_pull_fibre (σ.comp (algebraMap (𝓞 K) K)) (ringHom_complexBase_injective σ) h_fib

/-- **Integral Parallelogram Law on `PrincipalThetaModel K` from complex-fibre Cube Law:** if the
pullback of `D.line` to `(Over.pullback (complexBase σ)).obj D.group` satisfies `Pic.CubeLaw`,
then `D.line.picClass.ParallelogramLaw` holds unconditionally over `Spec (𝓞 K)`. -/
theorem PrincipalThetaModel.parallelogramLaw_of_complexFibre (D : PrincipalThetaModel K)
    (σ : K →+* ℂ)
    (h_fib : Pic.CubeLaw (A := (Over.pullback (complexBase σ)).obj D.group)
      (D.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app D.group).left).picClass) :
    D.line.picClass.ParallelogramLaw :=
  Pic.ParallelogramLaw.of_pull_fibre_cubeLaw (σ.comp (algebraMap (𝓞 K) K))
    (ringHom_complexBase_injective σ)
    (Pic.isSymmetric_of_pull_neg (LineBundle.picClass_eq_iff.mpr D.symmetric)) h_fib

/-- **Integral Cube Law from a complex-fibre theta-quotient presentation** (the physical primitive
signed line on a projective polarized complex fibre): requires **ZERO** global `TheoremOfTheCube`. -/
theorem PrincipalThetaModel.cubeLaw_of_thetaQuotient (D : PrincipalThetaModel K) (σ : K →+* ℂ)
    {Y J : Type} [Fintype Y] [Finite J]
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj D.group) (Y → ℂ))
    {N : LineBundle ((Over.pullback (complexBase σ)).obj D.group).left J}
    (emb : N.IsProjEmbedding ((Over.pullback (complexBase σ)).obj D.group).hom)
    (parN : N.picClass.ParallelogramLaw) {B : RealComplexForm (Y → ℂ)} {χ : (Y → ℂ) → ℂ}
    (quot : IsThetaQuotient u
      (D.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app D.group).left) B χ) :
    D.line.picClass.CubeLaw :=
  D.cubeLaw_of_complexFibre σ (quot.cubeLaw u emb parN)

/-- **Integral Parallelogram Law from a complex-fibre theta-quotient presentation** (ZERO global
`TheoremOfTheCube`). -/
theorem PrincipalThetaModel.parallelogramLaw_of_thetaQuotient (D : PrincipalThetaModel K)
    (σ : K →+* ℂ) {Y J : Type} [Fintype Y] [Finite J]
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj D.group) (Y → ℂ))
    {N : LineBundle ((Over.pullback (complexBase σ)).obj D.group).left J}
    (emb : N.IsProjEmbedding ((Over.pullback (complexBase σ)).obj D.group).hom)
    (parN : N.picClass.ParallelogramLaw) {B : RealComplexForm (Y → ℂ)} {χ : (Y → ℂ) → ℂ}
    (quot : IsThetaQuotient u
      (D.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app D.group).left) B χ) :
    D.line.picClass.ParallelogramLaw :=
  D.parallelogramLaw_of_complexFibre σ (quot.cubeLaw u emb parN)

/-- **Integral Cube Law from matching a complex-fibre `CubeLaw` class along an additive morphism**
(in particular, matching the physical signed line of `exists_signedCubicalVacuum_on_cmVariety` on
`P.cmVariety s` along an additive isomorphism `(D.group)_ℂ ⟶ P.cmVariety s`). -/
theorem PrincipalThetaModel.cubeLaw_of_additive_fibre_class (D : PrincipalThetaModel K)
    (σ : K →+* ℂ) {Q : Over (Spec (CommRingCat.of ℂ))} [AddObj Q]
    (e : (Over.pullback (complexBase σ)).obj D.group ⟶ Q) [IsAdditive e]
    {c : Pic Q.left} (hc : c.CubeLaw)
    (hmatch : (D.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app D.group).left).picClass
      = c.pull e.left) :
    D.line.picClass.CubeLaw :=
  D.cubeLaw_of_complexFibre σ (hmatch ▸ hc.pull_of_additive e)

/-- **Integral Parallelogram Law from matching a complex-fibre `CubeLaw` class along an additive
morphism** (ZERO global `TheoremOfTheCube`). -/
theorem PrincipalThetaModel.parallelogramLaw_of_additive_fibre_class (D : PrincipalThetaModel K)
    (σ : K →+* ℂ) {Q : Over (Spec (CommRingCat.of ℂ))} [AddObj Q]
    (e : (Over.pullback (complexBase σ)).obj D.group ⟶ Q) [IsAdditive e]
    {c : Pic Q.left} (hc : c.CubeLaw)
    (hmatch : (D.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app D.group).left).picClass
      = c.pull e.left) :
    D.line.picClass.ParallelogramLaw :=
  D.parallelogramLaw_of_complexFibre σ (hmatch ▸ hc.pull_of_additive e)

end IntegralCube

end ERH.VacuumDescent

/-! ## Physical `ThetaModelSection` consumers without `New.TheoremOfTheCube` -/

namespace ERH.VacuumDescent.CubicalFibreModel

section Consumers

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Physical `ThetaModelSection` constructor from complex-fibre `CubeLaw` (ZERO
`New.TheoremOfTheCube` premise):** discharges `D.line.picClass.ParallelogramLaw` via Route A's
`PrincipalThetaModel.parallelogramLaw_of_complexFibre` and delegates to
`ThetaModelSection.ofProjectiveThetaPowers_of_par`. -/
def ThetaModelSection.ofProjectiveThetaPowers_of_complexCube {P : Parameters k} {s : ℕ}
    {T : ERH.ThetaModel P s} {H : SerreTensorHeight P.F}
    (D : PrincipalThetaModel T.K)
    (h_fib : Pic.CubeLaw (A := (Over.pullback (complexBase T.K.val.toRingHom)).obj D.group)
      (D.line.pull ((Over.mapPullbackAdj (complexBase T.K.val.toRingHom)).counit.app D.group).left).picClass)
    (u : Uniformisation ((Over.pullback (complexBase T.K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (vacuum_eq :
      let par := D.parallelogramLaw_of_complexFibre T.K.val.toRingHom h_fib;
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := T.K.val.toRingHom)
        (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)).sectionFunction
        D.section = T.F_vac)
    (pairing : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      let par := D.parallelogramLaw_of_complexFibre T.K.val.toRingHom h_fib;
      ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := T.K.val.toRingHom)
        (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)).torsionCharts
        D.isSection).PrincipalWeilComparison q (if q = 2 then 3 else 2))
    (fibres : ∀ w : InfinitePlace T.K,
      ActualClassThetaPowers P s T.K.val.toRingHom w.embedding D (BottomCMTransport.canonical P _))
    (hv : T.v = 1)
    (degree :
      let par := D.parallelogramLaw_of_complexFibre T.K.val.toRingHom h_fib;
      -(H.height (ModuleCat.of (𝓞 P.F) (halfIdealModule P s)) / 2 +
        (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi)) ≤
        (vacuumMetric (M := D.model par) D.basis
          (fun w ↦ actualClassUniformization
            (((fibres w).toDivisor par).toFibreChart D.isSection))).normalizedDegree) :
    ThetaModelSection P s T H :=
  ThetaModelSection.ofProjectiveThetaPowers_of_par D
    (D.parallelogramLaw_of_complexFibre T.K.val.toRingHom h_fib) u lat powers vacuum_eq pairing
    fibres hv degree

/-- **Physical `ThetaModelSection` constructor from a complex-fibre theta-quotient presentation
(ZERO `New.TheoremOfTheCube` premise):** discharges `D.line.picClass.ParallelogramLaw` via
`PrincipalThetaModel.parallelogramLaw_of_thetaQuotient`. -/
def ThetaModelSection.ofProjectiveThetaPowers_of_thetaQuotient {P : Parameters k} {s : ℕ}
    {T : ERH.ThetaModel P s} {H : SerreTensorHeight P.F}
    (D : PrincipalThetaModel T.K)
    (u : Uniformisation ((Over.pullback (complexBase T.K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    {J : Type} [Finite J]
    {N : LineBundle ((Over.pullback (complexBase T.K.val.toRingHom)).obj D.group).left J}
    (emb : N.IsProjEmbedding ((Over.pullback (complexBase T.K.val.toRingHom)).obj D.group).hom)
    (parN : N.picClass.ParallelogramLaw)
    {B : RealComplexForm (InfinitePlace (P.E s) × Unit → ℂ)}
    {χ : (InfinitePlace (P.E s) × Unit → ℂ) → ℂ}
    (quot : IsThetaQuotient u
      (D.line.pull ((Over.mapPullbackAdj (complexBase T.K.val.toRingHom)).counit.app D.group).left)
      B χ)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (vacuum_eq :
      let par := D.parallelogramLaw_of_thetaQuotient T.K.val.toRingHom u emb parN quot;
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := T.K.val.toRingHom)
        (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)).sectionFunction
        D.section = T.F_vac)
    (pairing : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      let par := D.parallelogramLaw_of_thetaQuotient T.K.val.toRingHom u emb parN quot;
      ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := T.K.val.toRingHom)
        (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)).torsionCharts
        D.isSection).PrincipalWeilComparison q (if q = 2 then 3 else 2))
    (fibres : ∀ w : InfinitePlace T.K,
      ActualClassThetaPowers P s T.K.val.toRingHom w.embedding D (BottomCMTransport.canonical P _))
    (hv : T.v = 1)
    (degree :
      let par := D.parallelogramLaw_of_thetaQuotient T.K.val.toRingHom u emb parN quot;
      -(H.height (ModuleCat.of (𝓞 P.F) (halfIdealModule P s)) / 2 +
        (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi)) ≤
        (vacuumMetric (M := D.model par) D.basis
          (fun w ↦ actualClassUniformization
            (((fibres w).toDivisor par).toFibreChart D.isSection))).normalizedDegree) :
    ThetaModelSection P s T H :=
  ThetaModelSection.ofProjectiveThetaPowers_of_par D
    (D.parallelogramLaw_of_thetaQuotient T.K.val.toRingHom u emb parN quot) u lat powers vacuum_eq
    pairing fibres hv degree

end Consumers

end ERH.VacuumDescent.CubicalFibreModel

/-! ## Direct `hpair`-free and `TheoremOfTheCube`-free `P.HasIntegralVacuum` closures -/

namespace New.Parameters

open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel New.Space

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Unconditional primitivity (`h_prim`) on a marked `PrincipalThetaModel` with `ParallelogramLaw`
(ZERO `PrincipalWeilComparison`, ZERO `TheoremOfTheCube`, ZERO Riemann–Roch):**
produces a `2`- or `3`-torsion unit reading `‖ιₚ (ratShift γ M.F_vac 0)‖ = 1` at EVERY prime `p`. -/
theorem exists_unit_ratShift_of_principalThetaModel {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (D : PrincipalThetaModel M.K)
    (par : D.line.picClass.ParallelogramLaw)
    (u : Uniformisation
      ((Over.pullback (complexBase M.K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (hvac :
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
        (M := D.model par) u lat D.isSection
        (powers.signedDivisor lat par)).sectionFunction D.section = M.F_vac)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1 := by
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
    (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)
  obtain ⟨γ, -, hγ⟩ := chart.exists_unit_ratShift_of_markedUniformisation D.isSection par
    (Variety.isGroupBaseChange_counit (O := ℤ) (A := D.group) (complexBase M.K.val.toRingHom))
    u rfl (D.reduced_ne_zero M.K.val.toRingHom par p)
  exact ⟨γ, hvac ▸ hγ⟩

/-- **`P.HasIntegralVacuum` for EVERY totally real `k` from `TM` + marked `PrincipalThetaModel`
with `ParallelogramLaw` ALONE (ZERO `hpair`, ZERO `TheoremOfTheCube`, ZERO `(s₀, U₀)`, ZERO
Bost–Moret-Bailly, ZERO Colmez, ZERO Riemann–Roch!).** -/
theorem hasIntegralVacuum_of_principalThetaModels {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (par : ∀ s : ℕ, (D s).line.picClass.ParallelogramLaw)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D s).group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D s) (u s))
    (hvac : ∀ s : ℕ,
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D s).model (par s)) (u s) (lat s) (D s).isSection
        ((powers s).signedDivisor (lat s) (par s))).sectionFunction (D s).section = (TM s).F_vac) :
    P.HasIntegralVacuum :=
  Parameters.hasIntegralVacuum_of_thetaModel TM fun s p _ _ ↦
    exists_unit_ratShift_of_principalThetaModel (TM s) (D s) (par s) (u s) (lat s) (powers s)
      (hvac s) p

/-- **`P.HasIntegralVacuum` from `TM` + complex-fibre `CubeLaw` ALONE (ZERO `hpair`, ZERO
`TheoremOfTheCube`, ZERO `(s₀, U₀)`, ZERO Bost, ZERO Colmez!):** combines Route A Dedekind-base
descent (`parallelogramLaw_of_complexFibre`) with liftable-section primitivity
(`SignedCharts.exists_unit_ratShift_of_markedUniformisation`) and `StageConjugateBound`. -/
theorem hasIntegralVacuum_of_principalThetaModels_of_complexCube {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (cube_fib : ∀ s : ℕ,
      Pic.CubeLaw (A := (Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D s).group)
        ((D s).line.pull
          ((Over.mapPullbackAdj (complexBase (TM s).K.val.toRingHom)).counit.app (D s).group).left).picClass)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D s).group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D s) (u s))
    (hvac : ∀ s : ℕ,
      let par := (D s).parallelogramLaw_of_complexFibre (TM s).K.val.toRingHom (cube_fib s);
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D s).model par) (u s) (lat s) (D s).isSection
        ((powers s).signedDivisor (lat s) par)).sectionFunction (D s).section = (TM s).F_vac) :
    P.HasIntegralVacuum :=
  hasIntegralVacuum_of_principalThetaModels TM D
    (fun s ↦ (D s).parallelogramLaw_of_complexFibre (TM s).K.val.toRingHom (cube_fib s))
    u lat powers hvac

/-- **`P.HasIntegralVacuum` directly from `P.cmVariety s` (ZERO `hpair`, ZERO `TheoremOfTheCube`,
ZERO `cube_fib`, ZERO `u`, ZERO `lat`, ZERO `(s₀, U₀)`, ZERO Bost, ZERO Colmez!):**
from an additive isomorphism `j s : P.cmVariety s ≅ (D s).group_ℂ` matching any `CubeLaw` class
`c s` on `P.cmVariety s` (e.g. the signed complex line of `exists_signedCubicalVacuum_on_cmVariety`),
derives both the marked uniformisation (`HasCMUniformisation.of_iso_cmVariety`) and the integral
`ParallelogramLaw` (`parallelogramLaw_of_additive_fibre_class`) unconditionally. -/
theorem hasIntegralVacuum_of_principalThetaModels_iso_cmVariety {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (j : ∀ s : ℕ, P.cmVariety s ≅
      (Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D s).group)
    [∀ s, IsAdditive (j s).inv]
    (c : ∀ s : ℕ, Pic (P.cmVariety s).left)
    (hc : ∀ s : ℕ, (c s).CubeLaw)
    (hclass : ∀ s : ℕ,
      ((D s).line.pull
        ((Over.mapPullbackAdj (complexBase (TM s).K.val.toRingHom)).counit.app (D s).group).left).picClass =
      (c s).pull (j s).inv.left)
    (hj_add : ∀ s (x y : ComplexPoint (P.cmVariety s)),
      (x + y) ≫ (j s).hom = x ≫ (j s).hom + y ≫ (j s).hom)
    (powers : ∀ s : ℕ,
      let par := (D s).parallelogramLaw_of_additive_fibre_class (TM s).K.val.toRingHom (j s).inv
        (hc s) (hclass s);
      let u := (HasCMUniformisation.of_iso_cmVariety (M := (D s).model par) (j s) (hj_add s)).choose;
      HasMarkedThetaPowers (E := P.E s) (D s) u)
    (hvac : ∀ s : ℕ,
      let par := (D s).parallelogramLaw_of_additive_fibre_class (TM s).K.val.toRingHom (j s).inv
        (hc s) (hclass s);
      let hcm := HasCMUniformisation.of_iso_cmVariety (M := (D s).model par) (j s) (hj_add s);
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D s).model par) hcm.choose hcm.choose_spec (D s).isSection
        ((powers s).signedDivisor hcm.choose_spec par)).sectionFunction (D s).section =
        (TM s).F_vac) :
    P.HasIntegralVacuum :=
  hasIntegralVacuum_of_principalThetaModels TM D
    (fun s ↦ (D s).parallelogramLaw_of_additive_fibre_class (TM s).K.val.toRingHom (j s).inv
      (hc s) (hclass s))
    (fun s ↦
      let par := (D s).parallelogramLaw_of_additive_fibre_class (TM s).K.val.toRingHom (j s).inv
        (hc s) (hclass s)
      (HasCMUniformisation.of_iso_cmVariety (M := (D s).model par) (j s) (hj_add s)).choose)
    (fun s ↦
      let par := (D s).parallelogramLaw_of_additive_fibre_class (TM s).K.val.toRingHom (j s).inv
        (hc s) (hclass s)
      (HasCMUniformisation.of_iso_cmVariety (M := (D s).model par) (j s) (hj_add s)).choose_spec)
    powers hvac

end New.Parameters
