import FreeAct123
namespace ResearchSupport.Defs.Ramanujan.C3
open Module WordComparison
noncomputable section
variable {W Δ : Type} [Group W] [Group Δ] {n : ℕ}
  {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}

def kernelLeg (K : Coefficient G J n → (Fin n → W) → End ℂ V)
    (h : ∀ C D, Arrow C D → ∀ g, K C g = K D g) : LegMaps V W G J n where
  M _ := (Fin n → W) →₀ V
  add _ := inferInstance
  linear _ := inferInstance
  create _ := Finsupp.lsingle 1
  act _ := freeAction
  annihilate C := Finsupp.lsum ℂ (K C)
  natural C D a := by
    refine ⟨LinearMap.id,fun _ => rfl,fun _ _ => rfl,?_⟩
    intro y
    rw [funext (h C D a)]
    rfl

theorem kernel_result (K : Coefficient G J n → (Fin n → W) → End ℂ V)
    (h : ∀ C D, Arrow C D → ∀ g, K C g = K D g) (C : Coefficient G J n) (g : Fin n → W) (x : V) :
    threeSteps (kernelLeg K h) g C x = K C g x := by
  change Finsupp.lsum ℂ (K C) (freeAction g (Finsupp.single 1 x)) = _
  rw [free_single,mul_one,Finsupp.lsum_single]

#print axioms kernel_result
