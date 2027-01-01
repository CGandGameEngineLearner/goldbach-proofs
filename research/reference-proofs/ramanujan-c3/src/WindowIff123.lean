import KernelComparison123
namespace ResearchSupport.Defs.Ramanujan.C3
open Module WordComparison
noncomputable section
variable {W Δ : Type} [Group W] [Group Δ] {n : ℕ}
  {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}

variable (K : Coefficient G J n → (Fin n → W) → End ℂ V)
    (h : ∀ C D, Arrow C D → ∀ g, K C g = K D g)
    (φ : W →* Δ) (f : V →ₗ[ℂ] U) (T : LegMaps U Δ G J n)
local instance (L : LegMaps U Δ G J n) (C : Coefficient G J n) : AddCommGroup (L.M C) := L.add C
local instance (L : LegMaps U Δ G J n) (C : Coefficient G J n) : Module ℂ (L.M C) := L.linear C

variable [TopologicalSpace W] (D : WeilFrame W)

theorem comparison_window (S : LegMaps V W G J n) (hc : LegComparison φ f S T) :
    WindowComparison D φ f S T := by
  intro C
  obtain ⟨t,hc,ha,hd⟩ := hc C
  have hs (j : Fin n) (w : W) (y : S.M C) :
      t (S.act C (atSlot j w) y) = T.act C (atSlot j (φ w)) (t y) := by
    rw [ha,← tuple_slot]; rfl
  let c : SlotWindow D φ (S.act C) (T.act C) :=
    { X := Unit
      diagonal := ()
      overlap := Eq
      matrix := fun _ => t
      constant := fun _ _ _ _ _ => rfl
      inertia := fun j a => ⟨(),Relation.EqvGen.refl _,hs j a.val⟩
      rotation := fun j => ⟨(),Relation.EqvGen.refl _,hs j D.frob⟩ }
  exact ⟨c,hc,hd⟩

theorem kernel_window_iff :
    WindowComparison D φ f (kernelLeg K h) T ↔
    ∀ C g x, threeSteps T (φ ∘ g) C (f x) = f (K C g x) := by
  constructor
  · intro hw C g x
    rw [transport_three_steps (window_comparison _ _ _ _ _ hw),kernel_result]
  exact fun he => comparison_window φ f T D _ (kernel_comparison K h φ f T he)

#print axioms kernel_window_iff
