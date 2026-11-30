import New.Reduction.PhysicalCMIdealKernels

/-! # Ideal quotients of the normalized physical stage and their actual completions -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Variety New.Raynaud
open scoped TensorProduct
namespace ERH.VacuumDescent.CubicalFibreModel

/-- On the selected physical group, the global isogeny is the quotient by the finite
flat integral ideal kernel and specializes to that same quotient on every completed DVR. -/
theorem physicalIntegralModel_idealQuotients {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (I : Ideal (𝓞 (P.E s))) (hI : I ≠ ⊥) :
    let M := physicalIntegralModel P s
    let R := 𝓞 M.F
    let A := M.stage.principal.group
    letI := M.stage.action
    ∃ (Y : Over (Spec (.of R))) (_ : IsAbelianScheme Y) (_ : ModuleObj (𝓞 (P.E s)) Y) (q : A ⟶ Y) (r : Y ⟶ A)
      (B : CommAlgCat R) (j : specOver R B ⟶ A),
      IsLinear (R := 𝓞 (P.E s)) q ∧ IsLinear (R := 𝓞 (P.E s)) r ∧ IsIsogeny q ∧ IsIsogeny r ∧
      q ≫ r = I.absNorm • 𝟙 A ∧ r ≫ q = I.absNorm • 𝟙 Y ∧ Module.Finite R B ∧ Module.Flat R B ∧
      IsClosedImmersion j.left ∧ RepresentsIdealKernel I j ∧
      (∀ {T : Over (Spec (.of R))} (x : T ⟶ A), x ≫ q = 0 ↔ ∃ y, y ≫ j = x) ∧
      (∀ (Z : Over (Spec (.of R))) [AddObj Z] [ModuleObj (𝓞 (P.E s)) Z]
        (f : A ⟶ Z) [IsLinear (R := 𝓞 (P.E s)) f], j ≫ f = 0 →
          ∃! t : Y ⟶ Z, IsLinear (R := 𝓞 (P.E s)) t ∧ q ≫ t = f) ∧
      ∀ w : FinPlace M.F,
        let V := w.adicCompletionIntegers M.F
        let C := V ⊗[R] B
        let b := specMap (algebraMap R V)
        let q' := (Over.pullback b).map q
        ∃ i : specOver V C ⟶ (Over.pullback b).obj A, IsClosedImmersion i.left ∧ IsLinear (R := 𝓞 (P.E s)) q' ∧ IsIsogeny q' ∧
          RepresentsIdealKernel (C := .of V C) I i ∧ Module.Free V C ∧ Module.finrank V C = I.absNorm ∧
          (∀ {T : Over (Spec (.of V))} (x : T ⟶ (Over.pullback b).obj A), x ≫ q' = 0 ↔ ∃ y, y ≫ i = x) ∧
          (∀ (Z : Over (Spec (.of V))) [AddObj Z] [ModuleObj (𝓞 (P.E s)) Z]
            (f : (Over.pullback b).obj A ⟶ Z) [IsLinear (R := 𝓞 (P.E s)) f], i ≫ f = 0 →
              ∃! t : (Over.pullback b).obj Y ⟶ Z, IsLinear (R := 𝓞 (P.E s)) t ∧ q' ≫ t = f) ∧
          IsPullback i.left (specMap (Algebra.TensorProduct.includeRight : B →ₐ[R] C).toRingHom)
            (pullback.fst A.hom b) j.left :=
  (physicalIntegralModel P s).stage.toMarkedPrincipalCMStage.integralIdealQuotients I hI

end ERH.VacuumDescent.CubicalFibreModel
