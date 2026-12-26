import Mathlib

theorem Conjectures.GeneralizedRamanujan.UnitaryRootGroup : (by
  classical
  exact ∀ (K : Type) [Field K] (s : K ≃+* K), Function.Involutive s → ∀ x z y w : K, z+s z=x*s x → w+s w=y*s y → let p := z+w+x*s y; p+s p=(x+y)*s (x+y) ∧ s z+s (s z)=(-x)*s (-x) ∧ z+s z+x*s (-x)=0) := by
  intro K _ s hs x z y w h1 h2
  have hs' : ∀ a : K, s (s a) = a := hs
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_add, map_mul, hs', mul_add, add_mul]
    linear_combination h1 + h2
  · rw [hs' z, map_neg]
    linear_combination h1
  · rw [map_neg]
    linear_combination h1
