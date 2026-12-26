import Mathlib
import Conjectures.EmberEdisonNumberTheory.ChenrayGrayTailTransfer.Decay

/-
https://github.com/Visio-Vanitas/buchstab-switching/blob/ac3ddfb89ad29579bfb398e213a45e9999dfe493/k2/ChenRay/GRay/Decay.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.ChenrayGrayTailTransfer :
    (∀ (ι : Type) (s : Finset ι) (E a k g : ι → ℝ) (l : ℝ),
  1 ≤ l →
  (∀ j ∈ s, 0 ≤ E j ∧ 0 ≤ k j ∧ k j ≤ a j ∧
    g j ≤ Real.exp (-a j * (l - 1)) * l ^ k j) →
  ∑ j ∈ s, E j * g j ≤ ∑ j ∈ s, E j) := by
  intro ι s E a k g l hl h
  exact ChenRay.GRay.sum_terms_le s E a k g hl h
