import UnitCoset123
namespace ResearchSupport.Defs.Ramanujan.C3
open Module WordComparison
noncomputable section
variable {W Δ : Type} [Group W] [Group Δ] {n : ℕ}
  {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
attribute [local instance] SmoothModule.add SmoothModule.linear
variable {H : Type} [Group H] [TopologicalSpace H]
variable [IsTopologicalGroup H] (K : Subgroup H) (ho : IsOpen (K : Set H))
    (N : SmoothModule H) (f : (cosetModule K ho).V →ₗ[ℂ] N.V)
    (hf : ∀ a x, f ((cosetModule K ho).π a x) = N.π a (f x))
    (Z : CenterKernel H W G J) [TopologicalSpace W] (D : WeilFrame W)
    (φ : W →* Δ) (T : LegMaps N.V Δ G J n)
    (ht : ∀ a, LegComparison (MonoidHom.id _) (N.π a) T T)

include hf ht in
theorem unit_window_iff :
    WindowComparison D φ f (Z.level (cosetModule K ho) n) T ↔
    ∀ C g, threeSteps T (φ ∘ g) C (f (unitCoset K ho)) =
       f ((Z.value n C g).op (cosetModule K ho) (unitCoset K ho)) := by
  unfold CenterKernel.level
  rw [kernel_window_iff]
  refine ⟨fun h C g => h C g _,?_⟩
  intro h C g x
  let A := threeSteps T (φ ∘ g) C
  let P := Z.value n C g
  have eq : A.comp f = f.comp (P.op (cosetModule K ho)) := by
    apply cyclic_compare K ho N _ _ _ _ (h C g)
    · intro a y
      change A (f ((cosetModule K ho).π a y)) = N.π a (A (f y))
      rw [hf]
      exact transport_three_steps (ht a) C (φ ∘ g) (f y)
    · intro a y
      change f (P.op (cosetModule K ho) ((cosetModule K ho).π a y)) =
        N.π a (f (P.op (cosetModule K ho) y))
      rw [P.equivariant,hf]
  exact DFunLike.congr_fun eq x

#print axioms unit_window_iff
