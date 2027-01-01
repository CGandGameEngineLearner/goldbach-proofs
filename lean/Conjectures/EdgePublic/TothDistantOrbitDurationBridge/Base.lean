import Mathlib
noncomputable section
namespace DistantBridge
open MeasureTheory
abbrev Y (d : ℕ) := Fin d → ℝ
abbrev Q := Set.Icc (0:ℚ) 1
abbrev W (d : ℕ) := Fin 1 → Q → Y d
abbrev Paths (d : ℕ) := ℚ → Y d
def rescale {d : ℕ} (k : ℕ) (w : W d) (q : ℚ) (i : Fin d) : ℝ :=
  Real.sqrt k * w 0 ⟨min 1 (max 0 (q/k)), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩ i
def IsBridge {d : ℕ} (κ : Measure (W d)) : Prop :=
  ∀ (n : ℕ) (t : Fin n → Q) (u : Fin n → Fin 1 → Y d),
  (∫ w, Complex.exp (Complex.I*((∑ j, ∑ i, ∑ a, u j i a * w i (t j) a : ℝ):ℂ)) ∂κ) =
  ((Real.exp (-(∑ j, ∑ l, ∑ i, ∑ a, u j i a*u l i a*
    (min ((t j).val:ℝ) ((t l).val:ℝ)-((t j).val:ℝ)*((t l).val:ℝ))))):ℂ)
end DistantBridge
end
