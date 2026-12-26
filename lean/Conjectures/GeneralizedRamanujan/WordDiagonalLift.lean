import Mathlib

theorem Conjectures.GeneralizedRamanujan.WordDiagonalLift : (by
  classical
  exact ∀ (G : Type) [Group G] (I X : Type) (f : (I → G) → X), (∀ g x, f (fun i => g*x i*g⁻¹)=f x) → let F := fun (a : G) (x : I → G) => f (fun i => a⁻¹*x i); (∀ l r a x, F (l*a*r) (fun i => l*x i*r)=F a x) ∧ (∀ x, F 1 x=f x)) := by
  intro G _ I X f h F
  refine ⟨?_,fun x => by simp [F]⟩
  intro l r a x
  unfold F
  rw [← h r⁻¹ (fun i => a⁻¹ * x i)]
  congr 1
  funext i
  group
