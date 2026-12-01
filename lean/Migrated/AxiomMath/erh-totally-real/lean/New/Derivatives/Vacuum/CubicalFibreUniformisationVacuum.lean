import Lib.Shimura.AbelianScheme.CubeLaw
import New.Derivatives.Vacuum.CubicalFibreUniformisation
import New.Derivatives.Vacuum.CubicalSectionDegree

/-!
# The integral vacuum from the complex uniformisation with half-ideal periods

The caller `hasIntegralVacuum_of_halfIdeal_translationLifts` (`CubicalSectionDegree.lean`), which
the endpoint `ERH.main_of_thetaModel_cubicalVacuum` uses, takes the uniformising map of each stage
model as three arguments `expMap`, `holomorphic`, `period`. Here they are supplied by
`CubicalFibreModel.cmExpMap` from the single hypothesis `HasCMUniformisation` at each stage (and
`parallelogram` is additionally supplied from `New.TheoremOfTheCube` + `Pic.IsSymmetric` in
`hasIntegralVacuum_of_cmUniformisation_and_cubeLaw`), with the averaged-Colmez mean from
`CubicalSteinitz` + `CubicalVacuumMean`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space

open scoped nonZeroDivisors

namespace ERH.VacuumDescent.CubicalFibreModel

/-- **The integral vacuum from the complex uniformisation with half-ideal periods.** The form of
`hasIntegralVacuum_of_halfIdeal_translationLifts` in which the arguments `expMap`, `holomorphic`,
`period` are replaced by the hypothesis `HasCMUniformisation` at each stage: the uniformising map
is `cmExpMap`, and the analytic bases, the reduced theta structure and the averaged-Colmez height
bounds are stated along it. -/
theorem hasIntegralVacuum_of_cmUniformisation {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k)
    (L : ℕ → Type) [∀ n, Field (L n)] [∀ n, NumberField (L n)]
    (ι : ∀ n, L n →ₐ[ℚ] ℂ) (model : ∀ n, CubicalFibreModel (Spec (CommRingCat.of (𝓞 (L n)))))
    (S : ∀ n, (model n).chart → PointFn (model n).X) (hS : ∀ n, (model n).line.IsSection (S n))
    (hcm : ∀ n, HasCMUniformisation (ι n).toRingHom (model n) P n)
    (basis : ∀ n, (InfinitePlace (P.E n) × Unit → ℂ) → (model n).chart → ℂ)
    (nonzero : ∀ n z i, LandsIn (cmExpMap (hcm n) z).left ((model n).line.opens i) →
      basis n z i ≠ 0)
    (analytic : ∀ n z i, LandsIn (cmExpMap (hcm n) z).left ((model n).line.opens i) →
      AnalyticAt ℂ (basis n · i) z)
    (transition : ∀ n z i j, LandsIn (cmExpMap (hcm n) z).left ((model n).line.opens i) →
      LandsIn (cmExpMap (hcm n) z).left ((model n).line.opens j) →
      basis n z i * (model n).line.transition i j _ (cmExpMap (hcm n) z).left = basis n z j)
    (automorphy : ∀ n (l : Unit → P.E n),
      l () ∈ ((((P.bottomHalfIdealDenom).map (algebraMap (𝓞 P.F) (𝓞 (P.E n))) *
        P.relHalfIdealDenom n : Ideal (𝓞 (P.E n))) :
        FractionalIdeal (𝓞 (P.E n))⁰ (P.E n)))⁻¹ →
        ∀ z i, LandsIn (cmExpMap (hcm n) z).left ((model n).line.opens i) →
          basis n (z + realImage l) i = ahMultiplier l z * basis n z i)
    (rigidified : ∀ n j,
      LandsIn (complexBase (ι n).toRingHom) (((model n).line.pull (model n).origin).opens j) →
      basis n 0 j * (model n).rigidification j _ (complexBase (ι n).toRingHom) = 1)
    (theta : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q],
      let chart := SignedCharts.ofHalfIdeal (P := P) (s := n) (cmExpMap (hcm n))
        (holomorphicAt_cmExpMap (hcm n))
        (fun l hl ↦ cmExpMap_period (hcm n) l
          (P.halfIdealDenom_eq_map_bottom_mul_rel (s := n) ▸ hl))
        (basis n) (nonzero n) (analytic n) (transition n)
        (fun l hl ↦ automorphy n l (P.halfIdealDenom_eq_map_bottom_mul_rel (s := n) ▸ hl))
        (rigidified n)
      Nonempty ((chart.torsionCharts (hS n)).ReducedThetaStructure q (if q = 2 then 3 else 2)))
    (parallelogram : ∀ n, (model n).line.picClass.ParallelogramLaw)
    (primitive : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q],
      reducedPowerSection (σ := (ι n).toRingHom) (p := q) (N := 1) (hS n) ≠ 0)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (H : P.BottomCMType → SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (height : ∀ n, InfinitePlace (L n) → ℝ)
    (keyFormula : ∀ n, (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      (model n).NonzeroOnSpecialFibre (ι n).toRingHom (S n) p) →
      (∑ w : InfinitePlace (L n), (w.mult : ℝ) * height n w) /
      Module.finrank ℚ (L n) ≤
        (H P.vacuumBottomCMType).height (ModuleCat.of (𝓞 P.F) (halfIdealModule P n)) / 2 +
        (Core.numInfPlaces (P.E n) : ℝ) / 4 * Real.log (2 * Real.pi))
    (arch : ∀ n (τ : ℂ ≃+* ℂ) (γ : Unit → P.E n),
      let chart := SignedCharts.ofHalfIdeal (P := P) (s := n) (cmExpMap (hcm n))
        (holomorphicAt_cmExpMap (hcm n))
        (fun l hl ↦ cmExpMap_period (hcm n) l
          (P.halfIdealDenom_eq_map_bottom_mul_rel (s := n) ▸ hl))
        (basis n) (nonzero n) (analytic n) (transition n)
        (fun l hl ↦ automorphy n l (P.halfIdealDenom_eq_map_bottom_mul_rel (s := n) ▸ hl))
        (rigidified n)
      ‖τ (ratShift γ (chart.sectionFunction (S n)) 0)‖ ≤
        Real.exp (height n (InfinitePlace.mk (τ.toRingHom.comp (ι n).toRingHom)) +
          ((Core.numInfPlaces (P.E n) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))))) : P.HasIntegralVacuum :=
  hasIntegralVacuum_of_halfIdeal_translationLifts P L ι model S hS
    (fun n ↦ cmExpMap (hcm n)) (fun n ↦ holomorphicAt_cmExpMap (hcm n))
    (fun n ↦ cmExpMap_period (hcm n)) basis nonzero analytic transition automorphy rigidified
    theta parallelogram primitive J hJ H hAvg height keyFormula arch

/-- **The integral vacuum from complex CM uniformisation + Theorem of the Cube + line symmetry +
averaged Colmez:** composes `erh-12`'s `HasCMUniformisation` (`CubicalFibreUniformisation.lean`),
`erh-10`'s `New.TheoremOfTheCube.parallelogramLaw` (`CubeLaw.lean`), and `erh-1`'s averaged-Colmez
`hasIntegralVacuum_of_halfIdeal_translationLifts` (`CubicalSectionDegree.lean`). -/
theorem hasIntegralVacuum_of_cmUniformisation_and_cubeLaw {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k)
    (L : ℕ → Type) [∀ n, Field (L n)] [∀ n, NumberField (L n)]
    (ι : ∀ n, L n →ₐ[ℚ] ℂ) (model : ∀ n, CubicalFibreModel (Spec (CommRingCat.of (𝓞 (L n)))))
    (S : ∀ n, (model n).chart → PointFn (model n).X) (hS : ∀ n, (model n).line.IsSection (S n))
    (hcm : ∀ n, HasCMUniformisation (ι n).toRingHom (model n) P n)
    (basis : ∀ n, (InfinitePlace (P.E n) × Unit → ℂ) → (model n).chart → ℂ)
    (nonzero : ∀ n z i, LandsIn (cmExpMap (hcm n) z).left ((model n).line.opens i) →
      basis n z i ≠ 0)
    (analytic : ∀ n z i, LandsIn (cmExpMap (hcm n) z).left ((model n).line.opens i) →
      AnalyticAt ℂ (basis n · i) z)
    (transition : ∀ n z i j, LandsIn (cmExpMap (hcm n) z).left ((model n).line.opens i) →
      LandsIn (cmExpMap (hcm n) z).left ((model n).line.opens j) →
      basis n z i * (model n).line.transition i j _ (cmExpMap (hcm n) z).left = basis n z j)
    (automorphy : ∀ n (l : Unit → P.E n),
      l () ∈ ((((P.bottomHalfIdealDenom).map (algebraMap (𝓞 P.F) (𝓞 (P.E n))) *
        P.relHalfIdealDenom n : Ideal (𝓞 (P.E n))) :
        FractionalIdeal (𝓞 (P.E n))⁰ (P.E n)))⁻¹ →
        ∀ z i, LandsIn (cmExpMap (hcm n) z).left ((model n).line.opens i) →
          basis n (z + realImage l) i = ahMultiplier l z * basis n z i)
    (rigidified : ∀ n j,
      LandsIn (complexBase (ι n).toRingHom) (((model n).line.pull (model n).origin).opens j) →
      basis n 0 j * (model n).rigidification j _ (complexBase (ι n).toRingHom) = 1)
    (theta : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q],
      let chart := SignedCharts.ofHalfIdeal (P := P) (s := n) (cmExpMap (hcm n))
        (holomorphicAt_cmExpMap (hcm n))
        (fun l hl ↦ cmExpMap_period (hcm n) l
          (P.halfIdealDenom_eq_map_bottom_mul_rel (s := n) ▸ hl))
        (basis n) (nonzero n) (analytic n) (transition n)
        (fun l hl ↦ automorphy n l (P.halfIdealDenom_eq_map_bottom_mul_rel (s := n) ▸ hl))
        (rigidified n)
      Nonempty ((chart.torsionCharts (hS n)).ReducedThetaStructure q (if q = 2 then 3 else 2)))
    (hcube : ∀ n, New.TheoremOfTheCube (Spec (CommRingCat.of (𝓞 (L n)))))
    (hsym : ∀ n, (model n).line.picClass.IsSymmetric)
    (primitive : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q],
      reducedPowerSection (σ := (ι n).toRingHom) (p := q) (N := 1) (hS n) ≠ 0)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (H : P.BottomCMType → SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (height : ∀ n, InfinitePlace (L n) → ℝ)
    (keyFormula : ∀ n, (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      (model n).NonzeroOnSpecialFibre (ι n).toRingHom (S n) p) →
      (∑ w : InfinitePlace (L n), (w.mult : ℝ) * height n w) /
      Module.finrank ℚ (L n) ≤
        (H P.vacuumBottomCMType).height (ModuleCat.of (𝓞 P.F) (halfIdealModule P n)) / 2 +
        (Core.numInfPlaces (P.E n) : ℝ) / 4 * Real.log (2 * Real.pi))
    (arch : ∀ n (τ : ℂ ≃+* ℂ) (γ : Unit → P.E n),
      let chart := SignedCharts.ofHalfIdeal (P := P) (s := n) (cmExpMap (hcm n))
        (holomorphicAt_cmExpMap (hcm n))
        (fun l hl ↦ cmExpMap_period (hcm n) l
          (P.halfIdealDenom_eq_map_bottom_mul_rel (s := n) ▸ hl))
        (basis n) (nonzero n) (analytic n) (transition n)
        (fun l hl ↦ automorphy n l (P.halfIdealDenom_eq_map_bottom_mul_rel (s := n) ▸ hl))
        (rigidified n)
      ‖τ (ratShift γ (chart.sectionFunction (S n)) 0)‖ ≤
        Real.exp (height n (InfinitePlace.mk (τ.toRingHom.comp (ι n).toRingHom)) +
          ((Core.numInfPlaces (P.E n) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))))) : P.HasIntegralVacuum :=
  hasIntegralVacuum_of_cmUniformisation P L ι model S hS hcm basis nonzero analytic transition
    automorphy rigidified theta (fun n ↦ (hcube n).parallelogramLaw (hsym n)) primitive J hJ H hAvg
    height keyFormula arch

end ERH.VacuumDescent.CubicalFibreModel
