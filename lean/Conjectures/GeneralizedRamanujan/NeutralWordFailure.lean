import Mathlib

theorem Conjectures.GeneralizedRamanujan.NeutralWordFailure : (by
  classical
  exact ∀ (G : Type) [Group G] (K : Subgroup G) (a : G), a ∉ K → let P := fun (f : G → ℂ) (x : G) => if x ∈ K then f x else 0; let T := fun (b : G) (f : G → ℂ) (x : G) => f (x*b); (P ∘ T a ∘ T a⁻¹ ∘ P) ≠ (P ∘ T a ∘ P ∘ T a⁻¹ ∘ P)) := by
  classical
  intro G _ K a ha
  dsimp only
  intro heq
  let f : G → ℂ := fun x => if x = 1 then 1 else 0
  have h1 := congrFun (congrFun heq f) 1
  simp only [Function.comp_apply, one_mul, mul_inv_cancel, K.one_mem, ↓reduceIte, ha, f] at h1
  norm_num at h1
