import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

-- Volume IV, C3. Restriction to an affine coordinate ray preserves square summability.
theorem Conjectures.GeneralizedRamanujan.ConeSliceSquare : (by
  classical
  exact ∀ (d : ℕ) (f : (Fin d → ℕ) → ℂ), Summable (fun n => ‖f n‖^2) → ∀ (i : Fin d) (x : (Fin d → ℕ)), Summable (fun n : ℕ => ‖f (x+Pi.single i n)‖^2)) := by
  intro d f hf i x
  let r : ℕ → Fin d → ℕ := fun n => x + Pi.single i n
  have hr : Function.Injective r := by
    intro a b h
    simpa [r] using congrFun h i
  exact hf.comp_injective hr
