import Mathlib

namespace DG

theorem resBij (F : Type) [Field F] :
    Function.Bijective (AlgEquiv.restrictNormalHom (F := F) (K₁ := AlgebraicClosure F)
      (separableClosure F (AlgebraicClosure F))) := by
  refine ⟨?_, AlgEquiv.restrictNormalHom_surjective _⟩
  intro g h he
  let S := separableClosure F (AlgebraicClosure F)
  apply AlgEquiv.coe_toAlgHom_injective
  apply IsPurelyInseparable.injective_restrictDomain S (AlgebraicClosure F) F (AlgebraicClosure F)
  apply AlgHom.ext
  intro x
  change g (x : AlgebraicClosure F) = h (x : AlgebraicClosure F)
  rw [← AlgEquiv.restrictNormalHom_apply S g x, ← AlgEquiv.restrictNormalHom_apply S h x]
  exact congrArg (fun a : S ≃ₐ[F] S => (a x : AlgebraicClosure F)) he

theorem resCont (F : Type) [Field F] :
    Continuous (AlgEquiv.restrictNormalHom (F := F) (K₁ := AlgebraicClosure F)
      (separableClosure F (AlgebraicClosure F))) :=
  InfiniteGalois.restrictNormalHom_continuous _

end DG
