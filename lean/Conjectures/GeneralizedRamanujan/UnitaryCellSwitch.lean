import Mathlib

theorem Conjectures.GeneralizedRamanujan.UnitaryCellSwitch : (by
  classical
  exact ∀ (K : Type) [Field K] (s : K ≃+* K), Function.Involutive s → ∀ x z : K, z ≠ 0 → z+s z=x*s x → let y := -x/z; let w := 1/z; w ≠ 0 ∧ w+s w=y*s y ∧ -y/w=x ∧ 1/w=z) := by
  intro K _ s hs x z hz hxz
  dsimp only
  have hsz : s z ≠ 0 := by
    intro h
    exact hz (s.injective (by rw [h, map_zero]))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact div_ne_zero one_ne_zero hz
  · simp only [map_div₀, map_one, map_neg]
    field_simp
    rw [add_comm]
    exact hxz
  · field_simp
  · rw [one_div, one_div, inv_inv]
