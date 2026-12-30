import WindowIff123
namespace ResearchSupport.Defs.Ramanujan.C3
open Module WordComparison
noncomputable section
variable {W Δ : Type} [Group W] [Group Δ] {n : ℕ}
  {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
attribute [local instance] SmoothModule.add SmoothModule.linear
variable {H : Type} [Group H] [TopologicalSpace H]

structure CenterKernel (H W : Type) [Group H] [TopologicalSpace H] [Group W] (G J : Subgroup Aˣ) where
  value : ∀ n, Coefficient G J n → (Fin n → W) → BernsteinOperator H
  arrow : ∀ n C D, Arrow C D → ∀ g M, (value n C g).op M = (value n D g).op M

namespace CenterKernel
variable (Z : CenterKernel H W G J)

def level (M : SmoothModule H) (n : ℕ) : LegMaps M.V W G J n :=
  kernelLeg (fun C g => (Z.value n C g).op M) (fun C D a g => Z.arrow n C D a g M)

theorem eval (M : SmoothModule H) (C : Coefficient G J n) (g : Fin n → W) (x : M.V) :
    threeSteps (Z.level M n) g C x = (Z.value n C g).op M x :=
  kernel_result _ (fun C D a g => Z.arrow n C D a g M) C g x

theorem compare (M N : SmoothModule H) (f : M.V →ₗ[ℂ] N.V)
    (hf : ∀ n C g x, (Z.value n C g).op N (f x) = f ((Z.value n C g).op M x)) (n : ℕ) :
    LegComparison (MonoidHom.id _) f (Z.level M n) (Z.level N n) := by
  apply kernel_comparison
  intro C g x
  exact (Z.eval N C g (f x)).trans (hf n C g x)

def smooth : SmoothLegs H W G J where
  legs := Z.level
  action M a := Z.compare M M (M.π a) (fun n C g x => (Z.value n C g).equivariant M a x)
  maps M N f hf := Z.compare M N f (fun n C g x => ((Z.value n C g).naturality M N f hf x).symm)

#print axioms smooth
