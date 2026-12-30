import OrbitLeg122
namespace ResearchSupport.Defs.Ramanujan.C3.WordComparison
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
  {U V Γ : Type} [AddCommGroup U] [Module ℂ U] [Group Γ]
  [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] U) (T : LegMaps U Γ G J n)
  (C : Coefficient G J n)

local instance (L : LegMaps U Γ G J n) (D : Coefficient G J n) : AddCommGroup (L.M D) := L.add D
local instance (L : LegMaps U Γ G J n) (D : Coefficient G J n) : Module ℂ (L.M D) := L.linear D

def LevelStable : Prop :=
  ∀ (D : Coefficient G J n) g x, threeSteps T g D (f x) ∈ LinearMap.range f

def legStart : V →ₗ[ℂ] legOrbit f T C :=
  ((T.create C).comp f).codRestrict _ (fun x => by
    simpa using leg_mem f T C 1 x)

theorem leg_returns (hs : LevelStable f T) (y : legOrbit f T C) :
    T.annihilate C y.val ∈ LinearMap.range f := by
  obtain ⟨y,hy⟩ := y
  change T.annihilate C y ∈ LinearMap.range f
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨g,x,rfl⟩ := h
    exact hs C g x
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

def legReturn (hf : Function.Injective f) (hs : LevelStable f T) :
    legOrbit f T C →ₗ[ℂ] V :=
  (LinearEquiv.ofInjective f hf).symm.toLinearMap.comp
    (((T.annihilate C).comp (legOrbit f T C).subtype).codRestrict _ (leg_returns f T C hs))

theorem leg_return_eq (hf : Function.Injective f) (hs : LevelStable f T) (y : legOrbit f T C) :
    f (legReturn f T C hf hs y) = T.annihilate C y.val :=
  congrArg Subtype.val ((LinearEquiv.ofInjective f hf).apply_symm_apply
    ⟨_,leg_returns f T C hs y⟩)

#print axioms leg_return_eq
