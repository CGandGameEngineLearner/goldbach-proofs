import LocalChoiceUnique121
namespace ResearchSupport.Defs.Ramanujan.C3.WordComparison
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
  {U V Γ : Type} [AddCommGroup U] [Module ℂ U] [Group Γ]
  [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] U) (T : LegMaps U Γ G J n)
  (C : Coefficient G J n)

local instance (L : LegMaps U Γ G J n) (D : Coefficient G J n) : AddCommGroup (L.M D) := L.add D
local instance (L : LegMaps U Γ G J n) (D : Coefficient G J n) : Module ℂ (L.M D) := L.linear D

def legOrbit : Submodule ℂ (T.M C) :=
  Submodule.span ℂ {y | ∃ (g : Fin n → Γ) (x : V), y = T.act C g (T.create C (f x))}

theorem leg_mem (g : Fin n → Γ) (x : V) :
    T.act C g (T.create C (f x)) ∈ legOrbit f T C := Submodule.subset_span ⟨g,x,rfl⟩

theorem leg_stable (a : Fin n → Γ) : ∀ y ∈ legOrbit f T C, T.act C a y ∈ legOrbit f T C := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨g,x,rfl⟩ := h
    simpa only [map_mul,mul_apply_eq_comp] using leg_mem f T C (a*g) x
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

def legOrbitAction : (Fin n → Γ) →* Module.End ℂ (legOrbit f T C) where
  toFun g := (T.act C g).restrict (leg_stable f T C g)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change T.act C 1 x.val = x.val
    rw [map_one]; rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change T.act C (a*b) x.val = T.act C a (T.act C b x.val)
    rw [map_mul]; rfl

#print axioms legOrbitAction
