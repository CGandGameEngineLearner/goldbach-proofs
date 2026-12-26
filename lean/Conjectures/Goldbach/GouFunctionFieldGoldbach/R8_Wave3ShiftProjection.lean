import Mathlib.CategoryTheory.Shift.CommShiftTwo
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3ShiftProjection
section
section
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Functor
namespace R8.Wave3
noncomputable section
universe u v
def shiftedLeftUnit (C : Type u) [Category.{v} C] [MonoidalCategory C] [HasShift C ℤ]
    [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [(curriedTensor C).CommShift₂Int] (t : ℤ) :
    (curriedTensor C).obj ((𝟙_ C)⟦t⟧) ≅ shiftFunctor C t := by
  letI (M : C) : ((curriedTensor C).flip.obj M).CommShift ℤ :=
    Functor.CommShift₂.commShiftFlipObj (h := .int) M
  let u : (curriedTensor C).obj (𝟙_ C) ≅ 𝟭 C :=
    NatIso.ofComponents (fun M => λ_ M) (fun f => leftUnitor_naturality f)
  let e : (curriedTensor C).obj ((𝟙_ C)⟦t⟧) ≅
      (curriedTensor C).obj (𝟙_ C) ⋙ shiftFunctor C t :=
    NatIso.ofComponents (fun M => (((curriedTensor C).flip.obj M).commShiftIso t).app (𝟙_ C))
      (fun f =>
        have : NatTrans.CommShift ((curriedTensor C).flip.map f) ℤ :=
          Functor.CommShift₂.commShift_flip_map (h := .int) (G := curriedTensor C) f
        (NatTrans.shift_app_comm ((curriedTensor C).flip.map f) t (𝟙_ C)).symm)
  exact e ≪≫ Functor.isoWhiskerRight u _ ≪≫ Functor.leftUnitor _

end
end R8.Wave3


end
end
