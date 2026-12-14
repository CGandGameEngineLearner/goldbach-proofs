import Mathlib

namespace F8Direct.CorridorGrid
noncomputable section

def midpoint (j : Fin 32) : ℝ := 1/2 + (2*(j.val:ℝ)+1)*(3/256)

theorem midpoint_mem (j : Fin 32) : midpoint j ∈ Set.Icc (1/2:ℝ) (5/4:ℝ) := by
  have hlo : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
  have hhi : (j.val:ℝ) ≤ 31 := by exact_mod_cast (show j.val ≤ 31 by omega)
  unfold midpoint
  constructor <;> linarith

theorem cover {σ : ℝ} (hσ : σ ∈ Set.Icc (1/2:ℝ) (5/4:ℝ)) :
    ∃ j : Fin 32, |σ-midpoint j| ≤ 3/256 := by
  let u : ℝ := (σ-1/2)*(128/3)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith [hσ.1]
  have hu32 : u ≤ 32 := by dsimp [u]; linarith [hσ.2]
  have hflo : (⌊u⌋₊:ℝ) ≤ u := Nat.floor_le hu0
  have hfhi : u < (⌊u⌋₊:ℝ)+1 := Nat.lt_floor_add_one u
  by_cases h : ⌊u⌋₊ ≤ 31
  · let j : Fin 32 := ⟨⌊u⌋₊,by omega⟩
    refine ⟨j,?_⟩
    rw [abs_le]
    dsimp [midpoint,j,u] at *
    constructor <;> linarith
  · have hfloor : 32 ≤ ⌊u⌋₊ := by omega
    have hf : (32:ℝ) ≤ (⌊u⌋₊:ℝ) := by exact_mod_cast hfloor
    refine ⟨⟨31,by decide⟩,?_⟩
    rw [abs_le]
    dsimp [midpoint,u] at *
    constructor <;> linarith

end
end F8Direct.CorridorGrid
