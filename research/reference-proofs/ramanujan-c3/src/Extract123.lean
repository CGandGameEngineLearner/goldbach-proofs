import CenterKernel123
namespace ResearchSupport.Defs.Ramanujan.C3
open Module WordComparison
noncomputable section
variable {W Δ : Type} [Group W] [Group Δ] {n : ℕ}
  {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
attribute [local instance] SmoothModule.add SmoothModule.linear
variable {H : Type} [Group H] [TopologicalSpace H]

def extractKernel (S : SmoothLegs H W G J) : CenterKernel H W G J where
  value n C g :=
    { op := fun M => threeSteps (S.legs M n) g C
      equivariant := fun M a x => transport_three_steps (S.action M a n) C g x
      naturality := fun M N f hf x => (transport_three_steps (S.maps M N f hf n) C g x).symm }
  arrow n C D h g M := threeSteps_arrow (S.legs M n) g C D h

theorem CenterKernel.recover [Module.Finite ℂ A] (Z : CenterKernel H W G J)
    (b : ExcursionWord W G J) (M : SmoothModule H) (x : M.V) :
    (Z.smooth.center b).op M x = (Z.value b.arity (canonical b) b.legs).op M x :=
  Z.eval M (canonical b) b.legs x

theorem extract_center [Module.Finite ℂ A] (S : SmoothLegs H W G J)
    (b : ExcursionWord W G J) (M : SmoothModule H) (x : M.V) :
    ((extractKernel S).smooth.center b).op M x = (S.center b).op M x :=
  (extractKernel S).recover b M x
#print axioms extract_center
