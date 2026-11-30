import Lib.CM.IntegralKernelFibre
import New.Derivatives.Vacuum.MarkedStageIdealKernel
import New.Reduction.PhysicalCMModel

/-! # All ideal levels on the normalized stage and over its completed valuation rings -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Variety New.Raynaud
open scoped TensorProduct

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)

/-- All CM scalar isogenies on the actual stage exist over its original ring of integers. -/
theorem physicalIntegralModel_scalarIsogeny (a : 𝓞 (P.E s)) (ha : a ≠ 0) :
    let G := (physicalIntegralModel P s).stage
    letI := G.action
    IsIsogeny (a • 𝟙 G.principal.group) := by
  let G := (physicalIntegralModel P s).stage
  let := G.action
  exact isIsogeny_globalOrderScalar G.principal.group a ha

/-- The ideal-level group on the normalized physical stage and its completions.
The same finite flat algebra gives the completed group at every place, with
its rank and its Cartesian map to the prescribed global inclusion. -/
theorem physicalIntegralModel_completedIdealKernels (I : Ideal (𝓞 (P.E s))) (hI : I ≠ ⊥) :
    let M := physicalIntegralModel P s
    let R := 𝓞 M.F
    let A := M.stage.principal.group
    letI := M.stage.action
    ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A)
      (_ : AddObj (specOver R B)) (_ : ModuleObj (𝓞 (P.E s) ⧸ I) (specOver R B)),
      Module.Finite R B ∧ Module.Flat R B ∧ IsClosedImmersion j.left ∧
      IsAdditive j ∧ RepresentsIdealKernel I j ∧
      (∀ (T : Over (Spec (.of R))) (a : 𝓞 (P.E s)) (y : T ⟶ specOver R B),
        (Ideal.Quotient.mk I a • y) ≫ j = a • (y ≫ j)) ∧
      (∀ v : PrimeSpectrum R, Module.rankAtStalk (R := R) B v = I.absNorm) ∧
      ∀ w : FinPlace M.F,
        let V := w.adicCompletionIntegers M.F
        let b := specMap (algebraMap R V)
        let Z := (Over.pullback b).obj A
        let C := V ⊗[R] B
        ∃ i : specOver V C ⟶ Z, IsClosedImmersion i.left ∧
          RepresentsIdealKernel (C := .of V C) I i ∧ Module.Finite V C ∧ Module.Free V C ∧
          Module.finrank V C = I.absNorm ∧ IsPullback i.left
            (specMap (Algebra.TensorProduct.includeRight : B →ₐ[R] C).toRingHom) (pullback.fst A.hom b) j.left :=
  (physicalIntegralModel P s).stage.toMarkedPrincipalCMStage.completedIdealKernels I hI

/-- For a principal level, the completed integral kernel algebra is the input of the
scalar-specialization theorem. Its tensor product with the residue field is the
kernel there, even when the residue characteristic divides the degree. -/
theorem physicalIntegralModel_scalarKernelSpecialFibre (a : 𝓞 (P.E s)) (ha : a ≠ 0) :
    let M := physicalIntegralModel P s
    let R := 𝓞 M.F
    let A := M.stage.principal.group
    letI := M.stage.action
    ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A), IsFiniteKernelRing (a • 𝟙 A) B j ∧
      ∀ w : FinPlace M.F,
        let V := w.adicCompletionIntegers M.F
        let κ := IsLocalRing.ResidueField V
        let C := V ⊗[R] B
        let H := (Over.pullback (specMap (algebraMap R V))).obj A
        let b := specMap (algebraMap V κ)
        let H₀ := (Over.pullback b).obj H
        ∃ (i : specOver V C ⟶ H) (j₀ : specOver κ (κ ⊗[V] C) ⟶ H₀),
          IsFiniteKernelRing (a • 𝟙 H) (.of V C) i ∧
          IsFiniteKernelRing (a • 𝟙 H₀) (.of κ (κ ⊗[V] C)) j₀ ∧
          Module.finrank κ (κ ⊗[V] C) = (Ideal.span {a}).absNorm ∧
          IsPullback j₀.left (specMap (Algebra.TensorProduct.includeRight : C →ₐ[V] κ ⊗[V] C).toRingHom)
            (pullback.fst H.hom b) i.left := by
  let M := physicalIntegralModel P s
  let R := 𝓞 M.F
  let A := M.stage.principal.group
  let := M.stage.action
  obtain ⟨B, j, _, _, fin, flat, closed, _, rep, _, _, loc⟩ :=
    physicalIntegralModel_completedIdealKernels P s (Ideal.span {a}) (by simpa using ha)
  refine ⟨B, j, rep.finiteKernelRing_of_span, fun w ↦ ?_⟩
  let V := w.adicCompletionIntegers M.F
  let κ := IsLocalRing.ResidueField V
  let H := (Over.pullback (specMap (algebraMap R V))).obj A
  let b := specMap (algebraMap V κ)
  obtain ⟨i, hi, mem, finC, free, rank, _⟩ := loc w
  let C := V ⊗[R] B
  have ker := mem.finiteKernelRing_of_span
  obtain ⟨j₀, k₀, square⟩ := CMGoodReduction.scalar_kernel_baseChange
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := H) b) a ker
  have degree := Module.rankAtStalk_baseChange (R := V) (M := C) (⊥ : PrimeSpectrum κ)
  simp only [Module.rankAtStalk_eq_finrank_of_free] at degree
  exact ⟨i, j₀, ker, k₀, degree.trans rank, square⟩

end ERH.VacuumDescent.CubicalFibreModel
