import Mathlib

theorem Conjectures.CenterManuscripts.SectionDistinctRatios : (by
  classical
  exact ∀ (K : Type) [Field K] (n : ℕ) (u w : Fin n → K), (∀ i, u i ≠ 0) → (Function.Injective (fun i => w i / u i) ↔ (∀ i j, i ≠ j → w i * u j - w j * u i ≠ 0))) := by
  intro K _ n u w hu
  constructor
  · intro h i j hij he
    apply hij
    apply h
    exact (div_eq_div_iff (hu i) (hu j)).mpr (sub_eq_zero.mp he)
  · intro h i j he
    by_contra hij
    exact h i j hij (sub_eq_zero.mpr ((div_eq_div_iff (hu i) (hu j)).mp he))
